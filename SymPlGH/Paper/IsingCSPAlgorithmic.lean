module

public import SymPlGH.Paper.Standalone.CubeDichotomy

/-!
# The algorithmic half of the Ising #CSP theorem for every signature set

Theorem 27.1 of the paper, first sentence, for every signature set on `𝔽₂ᵉ`: if, for some
partition of the bits into groups, every nonzero member with at least one leg is a tied product
of transformed matchgates over the groups, then the planar #CSP of the set is in FP. No closure
under conjugate mirror images, no Ising gadget and no bound on `e` is assumed.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Paper.CubeFP

open SymPlGH.Paper.Standalone
open PlanarCounting.Statement (ExactFieldPresentation)
open PlanarHom.Boolean (Cube)

/-- **Theorem 27.1, the FP half, for every signature set on `𝔽₂ᵉ`.** If for some partition
`grp` of the bits into groups every nonzero member of positive arity has a Walsh transform that
is a tied product of matchgate signatures over the groups, then the planar #CSP of the
signature set is in FP. -/
theorem cubeCSP_fp_of_atoms {e d : ℕ} (F : ExactFieldPresentation) (cube : Fin d ≃ Cube e)
    (atoms : List (SymPlGH.Statement.Signature F.K d))
    (h : ∃ (m : ℕ) (grp : Fin e → Fin m), AtomMatchgateProducts grp F cube atoms) :
    SymPlGH.Statement.HasPolynomialTimeAlgorithm (CSPHard.cspPresentation F atoms) := by
  obtain ⟨m, grp, hg⟩ := h
  exact cspPresentation_hasPolynomialTimeAlgorithm_of_atoms F cube grp atoms hg

end SymPlGH.Paper.CubeFP
