module

public import SymPlGH.Evaluation.Odd.Fine.CodeCross
public import SymPlGH.Evaluation.Frames.CodeOpeningFamily
public import SymPlGH.Literature.CodeDiagramNativeVacuum
public import SymPlGH.Core.Physical.PhysicalRegularTwoCarrierOpening

/-!
# The crossings of the fine codes are magic arrays with unit flips (Lemma 15.16)

Lemma 15.16, in the atom coordinates of the fine codes.

* `pass_copy`, `pass_unit`, `pass_vacuum`: the passage of a fine code through a fine strand is
  natural for the coordinate product, the unit and the vacuum atom of the code
  (`fineMixedCode_natural`).
* `pass_magic`: it is a magic array.
* `cross_copy`, `cross_rowSum`, `cross_magic`: the crossing of two fine codes is natural for the
  product of the passing code, has unit row sums, and is a magic array (the cable over the pair and
  the compression to the atoms keep the naturality).
* `cross_unitFlip`: the unit of the passed code flips, from the column sums of the opposite crossing
  and `cross_opposite`.
* `cross_vacuum`: the vacuum atom of the passing code passes as a transparent point.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Fine

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.TwoSorted MarkedRectangularOperator
open scoped Classical Matrix Kronecker

variable {q : ℕ} {H : Matrix (Fin q) (Fin q) ℂ} {S T : Finset (Fin q)}
  {X : SupportFinePalette H S T}
  {CR : MaskedHadamardClassNumbering H S} {CL : MaskedHadamardClassNumbering Hᵀ T}

namespace FineCodeData

variable (d : FineCodeData X CR CL)

set_option maxHeartbeats 2000000 in
/-- The passages of the fine codes are natural for the COPY multiplication. -/
theorem pass_natural (c p : Bool) :
    MatrixPassNatural (successiveCablePassage (d.pass c p) (d.pass c p)) (d.pass c p)
        (coordinateCopy (C := Fin (d.s c)))ᴴ ∧
      MatrixPassNatural unitCarrierPassage (d.pass c p)
        (Matrix.of fun (_ : Fin (d.s c)) (_ : Unit) => (1 : ℂ)) ∧
      MatrixPassNatural unitCarrierPassage (d.pass c p) (Matrix.single (d.root c) () (1 : ℂ)) := by
  have := d.nonempty
  obtain ⟨copy, _, unit, _, vacuum⟩ := d.F.fineMixedCode_natural p c (d.D c) (d.root c) (d.one c)
    (fun a => d.sizes c a (d.root c)) (d.code c) X.mirror X.conj X.keep X.edge X.left X.right
    (d.finite_word c)
  exact ⟨copy, unit, vacuum (d.line c)⟩

/-- The rows of the code passage blocks sum to one. -/
theorem pass_rowSum (c p : Bool) (a : Fin (d.s c)) : ∑ b, passageBlock (d.pass c p) a b = 1 :=
  Frames.passageBlock_rowSum_of_unitNatural _ (d.pass_natural c p).2.1 a

/-- The passages of the fine codes have checkerboard block projections. -/
theorem pass_magic (c p : Bool) : CheckerboardBlockProjections (d.pass c p) :=
  checkerboardBlockProjections_of_copyNatural _ (d.pass_unitary c p).1 (d.pass_unitary c p).2
    (d.pass_natural c p).1 (d.pass_rowSum c p)

/-- The code crossing blocks preserve the range of the commutant isometry. -/
theorem cross_keeps (s t : Bool) (a b : Fin (d.s s)) (v : Fin (d.s t) → ℂ) :
    ∃ w : Fin (d.s t) → ℂ, passageBlock (successiveCarrierPassage (d.pass s t) (d.pass s t)) a b *ᵥ
      (d.B t *ᵥ v) = d.B t *ᵥ w :=
  ⟨passageBlock (d.cross s t) a b *ᵥ v, by
    rw [Matrix.mulVec_mulVec, d.pass_block_slide, ← Matrix.mulVec_mulVec]⟩

/-- The crossing of two fine codes is natural for the product of the passing code. -/
theorem cross_copy (s t : Bool) :
    MatrixPassNatural (successiveCablePassage (d.cross s t) (d.cross s t)) (d.cross s t)
      (coordinateCopy (C := Fin (d.s s)))ᴴ := by
  have one := (d.pass_natural s t).1
  have cabled := one.successiveCarrier one
  rw [successiveCarrierPassage_successiveCablePassage] at cabled
  exact cabled.restrict_probe_product (d.B t) (d.B_isometry t) (d.cross_keeps s t)

/-- The rows of the code crossing blocks sum to one. -/
theorem cross_rowSum (s t : Bool) (a : Fin (d.s s)) : ∑ b, passageBlock (d.cross s t) a b = 1 := by
  have one := (d.pass_natural s t).2.1
  have cabled := MatrixPassNatural.successive_carrier_point one one
  exact restrictProbePassage_probeUnit (d.B t) (d.B_isometry t) _
    (Frames.passageBlock_rowSum_of_unitNatural _ cabled) a

/-- **The crossing of two fine codes is a magic array.** -/
theorem cross_magic (s t : Bool) : CheckerboardBlockProjections (d.cross s t) :=
  checkerboardBlockProjections_of_copyNatural _ (d.cross_unitary s t).1 (d.cross_unitary s t).2
    (d.cross_copy s t) (d.cross_rowSum s t)

/-- **The unit of the passed code flips.** -/
theorem cross_unitFlip (s t : Bool) (a b : Fin (d.s s)) :
    passageBlock (d.cross s t) a b *ᵥ (fun _ : Fin (d.s t) => (1 : ℂ)) =
      if a = b then (fun _ : Fin (d.s t) => (1 : ℂ)) else 0 := by
  funext y
  have col := congrFun (congrFun ((d.cross_magic t s).columnSum y) b) a
  simp only [Matrix.sum_apply, passageBlock] at col
  have adj (z : Fin (d.s t)) : d.cross s t (y, a) (b, z) = star (d.cross t s (b, z) (y, a)) := by
    rw [d.cross_opposite s t, Matrix.conjTranspose_apply, star_star]
  have sum : ∑ z, d.cross s t (y, a) (b, z) = if a = b then 1 else 0 := by
    simp only [adj, ← star_sum, col, Matrix.one_apply]
    by_cases h : a = b
    · simp [h]
    · simp [h, Ne.symm h]
  simp only [Matrix.mulVec, dotProduct, mul_one, passageBlock]
  rw [sum]
  split_ifs <;> rfl

end FineCodeData

end SymPlGH.Evaluation.Odd.Fine
