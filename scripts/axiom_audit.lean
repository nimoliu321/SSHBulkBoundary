import SSHBulkBoundary
import SSHBulkBoundary.Examples
import Lean

/-!
# Automated Axiom Audit Script

Run via `lake env lean scripts/axiom_audit.lean`.
Prints the exact axioms of every headline theorem AND fails with a Lean error if ANY theorem
depends on an axiom outside the three standard Lean/Mathlib classical axioms
`{propext, Classical.choice, Quot.sound}` (in particular rejecting `sorryAx` or custom axioms).
-/

open Lean

private def allowedAxioms : List Name :=
  [``propext, ``Classical.choice, ``Quot.sound]

private def headlineTheorems : List Name :=
  [ ``SSHBulkBoundary.disorderedHamiltonian_isSymmetric
  , ``SSHBulkBoundary.chiral_anticommute
  , ``SSHBulkBoundary.chiral_conjugation
  , ``SSHBulkBoundary.spectral_symmetry
  , ``SSHBulkBoundary.sshHamiltonian_trivial_norm_ge
  , ``SSHBulkBoundary.sshHamiltonian_trivial_spectral_gap
  , ``SSHBulkBoundary.sshHamiltonian_bulk_gap_of_ampA_zero
  , ``SSHBulkBoundary.blochHamiltonian_chiral
  , ``SSHBulkBoundary.blochHamiltonian_sq
  , ``SSHBulkBoundary.bloch_plane_wave_relation
  , ``SSHBulkBoundary.spectral_gap_pos
  , ``SSHBulkBoundary.star_windingIntegral_eq_circleIntegral
  , ``SSHBulkBoundary.windingNumber_of_lt
  , ``SSHBulkBoundary.windingNumber_of_gt
  , ``SSHBulkBoundary.normalizedEdgeZeroMode_norm
  , ``SSHBulkBoundary.edgeZeroMode_exp_decay
  , ``SSHBulkBoundary.ker_eq_span_of_lt
  , ``SSHBulkBoundary.finrank_ker_of_lt
  , ``SSHBulkBoundary.ker_eq_bot_of_gt
  , ``SSHBulkBoundary.finrank_ker_of_gt
  , ``SSHBulkBoundary.bulk_boundary_correspondence
  , ``SSHBulkBoundary.bulk_boundary_correspondence_real
  , ``SSHBulkBoundary.bulk_boundary_correspondence_chiral_index
  , ``SSHBulkBoundary.disorder_stability_uniform
  , ``SSHBulkBoundary.disorder_stability_perturbation
  , ``SSHBulkBoundary.disorder_stability_lyapunov
  , ``SSHBulkBoundary.disorder_trivial_lyapunov
  , ``SSHBulkBoundary.finiteSSHOp_isSymmetric
  , ``SSHBulkBoundary.finiteChiral_conjugation
  , ``SSHBulkBoundary.finite_ker_eq_bot_of_v_ne_zero
  , ``SSHBulkBoundary.finite_finrank_ker_dimerized
  , ``SSHBulkBoundary.norm_hybridization_coupling
  , ``SSHBulkBoundary.exists_hybridized_eigenpair_exp_small
  , ``SSHBulkBoundary.finite_trivial_spectral_gap
  , ``SSHBulkBoundary.Examples.alternatingDisorder_finrank_eq_one
  , ``SSHBulkBoundary.Examples.counterexample_two_zero_modes
  ]

#eval show CoreM Unit from do
  for decl in headlineTheorems do
    let axioms ← Lean.collectAxioms decl
    let unexpected := axioms.toList.filter (fun ax => !allowedAxioms.contains ax)
    if !unexpected.isEmpty then
      throwError "AUDIT FAILED: `{decl}` uses disallowed axioms: {unexpected}"
    IO.println s!"OK {decl}: {axioms.toList}"
  IO.println s!"Axiom audit PASSED for all {headlineTheorems.length} headline theorems."
