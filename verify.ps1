$ErrorActionPreference = "Stop"
Set-Location $PSScriptRoot
New-Item -ItemType Directory -Force -Path .lake\build\lib\lean\SSHBulkBoundary | Out-Null
$env:LEAN_PATH = ".lake\build\lib\lean;.lake\packages\mathlib\.lake\build\lib\lean;.lake\packages\aesop\.lake\build\lib\lean;.lake\packages\batteries\.lake\build\lib\lean;.lake\packages\Qq\.lake\build\lib\lean;.lake\packages\proofwidgets\.lake\build\lib\lean;.lake\packages\plausible\.lake\build\lib\lean;.lake\packages\importGraph\.lake\build\lib\lean;.lake\packages\LeanSearchClient\.lake\build\lib\lean"
$lean = "$env:USERPROFILE\.elan\toolchains\leanprover--lean4---v4.37.1\bin\lean.exe"

$modules = @(
  @{ Src = "SSHBulkBoundary\Basic.lean"; Out = ".lake\build\lib\lean\SSHBulkBoundary\Basic.olean" },
  @{ Src = "SSHBulkBoundary\Bulk.lean"; Out = ".lake\build\lib\lean\SSHBulkBoundary\Bulk.olean" },
  @{ Src = "SSHBulkBoundary\Boundary.lean"; Out = ".lake\build\lib\lean\SSHBulkBoundary\Boundary.olean" },
  @{ Src = "SSHBulkBoundary\BulkBoundary.lean"; Out = ".lake\build\lib\lean\SSHBulkBoundary\BulkBoundary.olean" },
  @{ Src = "SSHBulkBoundary\FiniteChain.lean"; Out = ".lake\build\lib\lean\SSHBulkBoundary\FiniteChain.olean" },
  @{ Src = "SSHBulkBoundary\Examples.lean"; Out = ".lake\build\lib\lean\SSHBulkBoundary\Examples.olean" },
  @{ Src = "SSHBulkBoundary.lean"; Out = ".lake\build\lib\lean\SSHBulkBoundary.olean" }
)

foreach ($m in $modules) {
  Write-Host "Verifying $($m.Src)..."
  & $lean -R . -o $m.Out $m.Src
  if ($LASTEXITCODE -ne 0) { exit $LASTEXITCODE }
}

Write-Host "Running programmatic axiom audit..."
& $lean scripts\axiom_audit.lean
if ($LASTEXITCODE -ne 0) { exit $LASTEXITCODE }

Write-Host "All modules and axiom audit verified with 0 errors!"
