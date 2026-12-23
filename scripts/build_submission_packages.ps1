$ErrorActionPreference = "Stop"
Set-Location (Split-Path -Parent $PSScriptRoot)

New-Item -ItemType Directory -Force -Path dist | Out-Null

# 1. Generate double-blind anonymized paper (for CPP / ITP review)
$paperTex = Get-Content -Raw -Encoding UTF8 "paper\paper.tex"
$anonTex = $paperTex `
  -replace '\\textit\{Nimo Liu\}\\thanks\{(?:[^{}]|\{[^{}]*\})*\}', '\textit{Anonymous Author(s)}\thanks{Double-blind review version.}' `
  -replace 'https://github\.com/nimoliu321/SSHBulkBoundary', 'https://anonymous.4open.science/r/SSHBulkBoundary-XXXX' `
  -replace 'https://doi\.org/10\.5281/zenodo\.25578140', 'https://doi.org/10.5281/zenodo.XXXXXXX' `
  -replace '10\.5281/zenodo\.25578140', '10.5281/zenodo.XXXXXXX' `
  -replace 'Nimo Liu', 'Anonymous Author(s)' `
  -replace 'nimoliu321', 'anonymous'
[System.IO.File]::WriteAllText((Join-Path (Get-Location) "paper\paper_anonymous.tex"), $anonTex, [System.Text.UTF8Encoding]::new($false))

# Compile anonymized paper PDF if pdflatex is available
if (Get-Command pdflatex -ErrorAction SilentlyContinue) {
  Push-Location paper
  pdflatex -interaction=nonstopmode paper_anonymous.tex | Out-Null
  pdflatex -interaction=nonstopmode paper_anonymous.tex | Out-Null
  Pop-Location
}

# 2. Build clean arXiv source archive (paper.tex + references.bib)
$arxivDir = Join-Path (Get-Location) "dist\_arxiv_stage"
Remove-Item -Recurse -Force $arxivDir -ErrorAction SilentlyContinue
New-Item -ItemType Directory -Force -Path $arxivDir | Out-Null
Copy-Item "paper\paper.tex" $arxivDir
Copy-Item "paper\references.bib" $arxivDir
$arxivZip = Join-Path (Get-Location) "dist\arxiv-submission.zip"
Remove-Item -Force $arxivZip -ErrorAction SilentlyContinue
Compress-Archive -Path "$arxivDir\*" -DestinationPath $arxivZip
Remove-Item -Recurse -Force $arxivDir

# 3. Build 100% double-blind anonymized artifact ZIP (for CPP / ITP AEC)
$anonDir = Join-Path (Get-Location) "dist\_anon_stage"
Remove-Item -Recurse -Force $anonDir -ErrorAction SilentlyContinue
New-Item -ItemType Directory -Force -Path "$anonDir\SSHBulkBoundary", "$anonDir\scripts", "$anonDir\paper" | Out-Null
Copy-Item "lean-toolchain", "lakefile.toml", "lake-manifest.json", "SSHBulkBoundary.lean", "ARTIFACT.md" $anonDir
Copy-Item "SSHBulkBoundary\*.lean" "$anonDir\SSHBulkBoundary\"
Copy-Item "scripts\axiom_audit.lean" "$anonDir\scripts\"
Copy-Item "paper\paper_anonymous.tex" "$anonDir\paper\paper.tex"
Copy-Item "paper\references.bib" "$anonDir\paper\"
if (Test-Path "paper\paper_anonymous.pdf") {
  Copy-Item "paper\paper_anonymous.pdf" "$anonDir\paper\paper.pdf"
}

# Sanity check: ensure zero personal identifiers leaked into anonymized artifact
$leaks = Get-ChildItem -Path $anonDir -Recurse -File -Include *.lean,*.tex,*.md,*.toml,*.json,*.bib |
  Select-String -Pattern "Nimo|nimoliu321|nimoliu|25578140"
if ($leaks) {
  Write-Error "ANONYMIZATION LEAK DETECTED:`n$($leaks | Out-String)"
  exit 1
}

$anonZip = Join-Path (Get-Location) "dist\SSHBulkBoundary-anonymous-artifact.zip"
Remove-Item -Force $anonZip -ErrorAction SilentlyContinue
Compress-Archive -Path "$anonDir\*" -DestinationPath $anonZip
Remove-Item -Recurse -Force $anonDir

Write-Host "Generated:"
Write-Host "  - paper\paper_anonymous.tex (+ PDF)"
Write-Host "  - dist\arxiv-submission.zip"
Write-Host "  - dist\SSHBulkBoundary-anonymous-artifact.zip (0 identity leaks verified)"
