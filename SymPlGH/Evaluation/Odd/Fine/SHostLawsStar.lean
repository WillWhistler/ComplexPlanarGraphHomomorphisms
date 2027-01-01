module

public import SymPlGH.Evaluation.Odd.Fine.SHostLaws

/-!
# The matrix laws of the S-host under entrywise conjugation (Section 15)

Section 15 (the same construction on the other shore, where `O_L` passes `W` by
the genuine mate), Lemma 15.16 (the construction for the core `H^*`).

The laws of the S-host (`SHostMatrixLaws`) are polynomial identities in the matrices, the products, units and
structural matrices of which are real. Entrywise conjugation is a ring homomorphism commuting with products, Kronecker
products and adjoints, so it carries laws to laws (`SHostMatrixLaws.map_star`). On the mirror shore the S-host is the
conjugate of the S-host of the T-form: conjugation exchanges the four-cycle and the transit of a chart
(`fourCycleS = transitS.map star`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Fine

open Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily
  SymPlGH.Evaluation.Odd
open scoped Kronecker

/-- The reassociation matrix is fixed by entrywise conjugation. -/
theorem assocMat_map_star (X Y Z : Type) [DecidableEq X] [DecidableEq Y] [DecidableEq Z] :
    (Carrier.assocMat X Y Z).map star = Carrier.assocMat X Y Z := by
  ext a b
  simp [Carrier.assocMat]

/-- The left unitor matrix is fixed by entrywise conjugation. -/
theorem leftUnitorMat_map_star (X : Type) [DecidableEq X] :
    (Carrier.leftUnitorMat X).map star = Carrier.leftUnitorMat X := by
  ext a b
  simp [Carrier.leftUnitorMat]

/-- The right unitor matrix is fixed by entrywise conjugation. -/
theorem rightUnitorMat_map_star (X : Type) [DecidableEq X] :
    (Carrier.rightUnitorMat X).map star = Carrier.rightUnitorMat X := by
  ext a b
  simp [Carrier.rightUnitorMat]

variable {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]

/-- **The laws of the S-host are carried by entrywise conjugation**, for real products and units. -/
theorem SHostMatrixLaws.map_star {μD : Matrix X (X × X) ℂ} {μA : Matrix Y (Y × Y) ℂ} {uD : Matrix X Unit ℂ}
    {uA : Matrix Y Unit ℂ} {r : Matrix (X × X) (X × X) ℂ} {s : Matrix (Y × X) (X × Y) ℂ}
    {u : Matrix (X × Y) (Y × X) ℂ} (h : SHostMatrixLaws μD μA uD uA r s u) (hμD : μD.map star = μD)
    (hμA : μA.map star = μA) (huD : uD.map star = uD) (huA : uA.map star = uA) :
    SHostMatrixLaws μD μA uD uA (r.map star) (s.map star) (u.map star) := by
  have c : ∀ {a b : Type} {A B : Matrix a b ℂ}, A = B → A.map star = B.map star := fun e => by rw [e]
  have h1 := c h.r_iso
  have h2 := c h.r_coiso
  have h3 := c h.s_iso
  have h4 := c h.s_coiso
  have h5 := c h.r_mul
  have h6 := c h.r_through
  have h7 := c h.s_mul
  have h8 := c h.s_through
  have h9 := c h.r_unit
  have h10 := c h.r_unitThrough
  have h11 := c h.s_unit
  have h12 := c h.s_unitThrough
  have h13 := c h.braid
  simp only [starMap_mul, starMap_conjTranspose, kron_map_star, one_map_star, assocMat_map_star,
    leftUnitorMat_map_star, rightUnitorMat_map_star, hμD, hμA, huD, huA] at h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩

end SymPlGH.Evaluation.Odd.Fine
