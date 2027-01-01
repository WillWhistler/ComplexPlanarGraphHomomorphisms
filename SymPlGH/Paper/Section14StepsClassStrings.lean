module

public import SymPlGH.Paper.Section14StepsFiveWireCrossing
public import SymPlGH.Paper.Section14StepsRealisable

@[expose] public section

attribute [local simp] Function.swap

/-!
# The passage of a label wire through dual factors and strings (Lemma 14.24 (C), Step C (iii))

For a passage `f` of a self-dual label wire `𝔻` through a wire `X` whose entries are an array of orthogonal
projections with sum `1` in every row and column:

* `realisablePassage_dualFactor`, `mateMat_blocks`: a dual factor `X^∨` receives the transposed array
  `(L_{xz})^T` (the mate of `f`), a realisable passage between label wires.
* `compositePass`, `realisablePassage_composite`, `compositePass_blocks`: on a string `X Y` the passage is the
  composite, `𝔻` passing `X` by `f` and then `Y` by `g`; its entries are `∑_y L^f_{yx} ⊗ L^g_{zy}`, again an array
  of orthogonal projections with sum `1` in every row and column, and it is realisable.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.StepsClassStrings

open Matrix SymPlGH.CopyPartition SymPlGH.Paper.StepsRuns SymPlGH.Paper.StepsFiveWire SymPlGH.TwoSorted
  MarkedRectangularOperator
open scoped Kronecker

variable {Λ X Y : Type} [Fintype Λ] [DecidableEq Λ] [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]

/-! ### Dual factors -/

/-- **The transposed array is again an array of orthogonal projections.** -/
theorem mateMat_blocks {f : Matrix (X × Λ) (Λ × X) ℂ} (hb : CheckerboardBlockProjections f) :
    CheckerboardBlockProjections (mateMat f) := by
  have herm : ∀ a b, (passageBlock f a b)ᴴ = passageBlock f a b := fun a b => hb.hermitian a b
  refine ⟨fun z x => ?_, fun z x x' => ?_, fun x z z' => ?_, fun z => ?_, fun x => ?_⟩
  · rw [passageBlock_mateMat]
    unfold IsHermitian
    ext i j
    have := congrFun (congrFun (herm x z) j) i
    simp only [conjTranspose_apply, transpose_apply] at this ⊢
    exact this
  · rw [passageBlock_mateMat, passageBlock_mateMat, ← transpose_mul, hb.columnProduct z x' x]
    by_cases h : x = x'
    · subst h; simp
    · simp [h, Ne.symm h]
  · rw [passageBlock_mateMat, passageBlock_mateMat, ← transpose_mul, hb.rowProduct x z' z]
    by_cases h : z = z'
    · subst h; simp
    · simp [h, Ne.symm h]
  · simp_rw [passageBlock_mateMat]
    rw [← transpose_sum, hb.columnSum, transpose_one]
  · simp_rw [passageBlock_mateMat]
    rw [← transpose_sum, hb.rowSum, transpose_one]

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P} {D : FramedProductData P R}

/-- **A dual factor receives the transposed array**: for a passage `f` of a self-dual wire `𝔻` through `X`, the
mate of `f` is a realisable passage of `𝔻` through `X^∨`. -/
theorem realisablePassage_dualFactor {V : FramedWire D Λ} {W : FramedWire D X} (selfV : V.dualWord = V.word)
    (selfVc : V.dualChart = V.chart) {f : Matrix (X × Λ) (Λ × X) ℂ} (h : RealisablePassage V W f) :
    RealisablePassage V W.dual (mateMat f) := by
  have g := realisablePassage_mate h
  unfold RealisablePassage at g ⊢
  change mateMat f ∈ D.neutralCodeMapBank (Fin.append V.dualWord W.dualWord) (Fin.append W.dualWord V.dualWord)
    (orderedProductChart V.dualChart W.dualChart) (orderedProductChart W.dualChart V.dualChart) at g
  rw [selfV, selfVc] at g
  exact g

/-! ### Strings -/

theorem sum_kron_left_class {κ X' : Type} [Fintype κ] (F : κ → Matrix X X ℂ) (B : Matrix X' X' ℂ) :
    ∑ k, F k ⊗ₖ B = (∑ k, F k) ⊗ₖ B := by
  ext a b; simp [kronecker_apply, Matrix.sum_apply, Finset.sum_mul]

theorem sum_kron_right_class {κ X' : Type} [Fintype κ] (A : Matrix X X ℂ) (F : κ → Matrix X' X' ℂ) :
    ∑ k, A ⊗ₖ F k = A ⊗ₖ ∑ k, F k := by
  ext a b; simp [kronecker_apply, Matrix.sum_apply, Finset.mul_sum]

/-- **The composite passage** of `Λ` through `X ⊗ Y`: through `X` by `f`, then through `Y` by `g`. -/
def compositePass (f : Matrix (X × Λ) (Λ × X) ℂ) (g : Matrix (Y × Λ) (Λ × Y) ℂ) :
    Matrix ((X × Y) × Λ) (Λ × (X × Y)) ℂ :=
  (((1 : Matrix X X ℂ) ⊗ₖ g) * (f ⊗ₖ (1 : Matrix Y Y ℂ)).submatrix (Equiv.prodAssoc X Λ Y).symm
    (Equiv.prodAssoc Λ X Y).symm).submatrix (Equiv.prodAssoc X Y Λ) id

theorem passageBlock_compositePass (f : Matrix (X × Λ) (Λ × X) ℂ) (g : Matrix (Y × Λ) (Λ × Y) ℂ) (z x : Λ) :
    passageBlock (compositePass f g) z x = ∑ y, passageBlock f y x ⊗ₖ passageBlock g z y := by
  ext ⟨ξ, η⟩ ⟨ξ', η'⟩
  simp only [compositePass, passageBlock, submatrix_apply, Matrix.mul_apply, Fintype.sum_prod_type,
    kronecker_apply, Matrix.one_apply, Equiv.prodAssoc_apply, Equiv.prodAssoc_symm_apply, id, Matrix.sum_apply,
    ite_mul, one_mul, zero_mul, mul_ite, mul_one, mul_zero]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [Finset.sum_comm]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

/-- **The composite passage is a passage**: its entries are orthogonal projections with sum `1` in every row and
column. -/
theorem compositePass_blocks {f : Matrix (X × Λ) (Λ × X) ℂ} {g : Matrix (Y × Λ) (Λ × Y) ℂ}
    (hf : CheckerboardBlockProjections f) (hg : CheckerboardBlockProjections g) :
    CheckerboardBlockProjections (compositePass f g) := by
  have pb := passageBlock_compositePass f g
  refine ⟨fun z x => ?_, fun z x x' => ?_, fun x z z' => ?_, fun z => ?_, fun x => ?_⟩
  · rw [pb]
    unfold IsHermitian
    rw [conjTranspose_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [conjTranspose_kronecker, (hf.hermitian a x).eq, (hg.hermitian z a).eq]
  · rw [pb, pb, Finset.sum_mul_sum]
    simp_rw [← mul_kronecker_mul]
    have e : ∀ a b, (passageBlock f a x * passageBlock f b x') ⊗ₖ (passageBlock g z a * passageBlock g z b) =
        if a = b then (if x = x' then passageBlock f a x ⊗ₖ passageBlock g z a else 0) else 0 := fun a b => by
      rw [hg.rowProduct z a b]
      by_cases h : a = b
      · subst h; simp only [ite_true]; rw [hf.rowProduct]; split_ifs <;> simp
      · simp [h]
    simp_rw [e]
    simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    split_ifs <;> simp
  · rw [pb, pb, Finset.sum_mul_sum]
    simp_rw [← mul_kronecker_mul]
    have e : ∀ a b, (passageBlock f a x * passageBlock f b x) ⊗ₖ (passageBlock g z a * passageBlock g z' b) =
        if a = b then (if z = z' then passageBlock f a x ⊗ₖ passageBlock g z a else 0) else 0 := fun a b => by
      rw [hf.columnProduct x a b]
      by_cases h : a = b
      · subst h
        simp only [ite_true]
        rw [hg.columnProduct a z z']
        split_ifs <;> simp
      · simp [h]
    simp_rw [e]
    simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    split_ifs <;> simp
  · simp_rw [pb]
    rw [Finset.sum_comm]
    simp_rw [sum_kron_left_class, hf.rowSum]
    rw [sum_kron_right_class, hg.rowSum, one_kronecker_one]
  · simp_rw [pb]
    rw [Finset.sum_comm]
    simp_rw [sum_kron_right_class, hg.columnSum]
    rw [sum_kron_left_class, hf.columnSum, one_kronecker_one]

/-- **On a string the passage is the composite**: if `𝔻` passes `X` and `Y` by realisable passages, it passes the
string `X Y` by the realisable composite. -/
theorem realisablePassage_composite {V : FramedWire D Λ} {Wx : FramedWire D X} {Wy : FramedWire D Y}
    {f : Matrix (X × Λ) (Λ × X) ℂ} {g : Matrix (Y × Λ) (Λ × Y) ℂ} (hf : RealisablePassage V Wx f)
    (hg : RealisablePassage V Wy g) : RealisablePassage V (Wx.prodWire Wy) (compositePass f g) := by
  unfold RealisablePassage at hf hg
  have p1 := D.neutralCodeMapBank_parallel hf Wy.unit
  have p2 := D.neutralCodeMapBank_assocOutputRight (D.neutralCodeMapBank_assocInputRight p1)
  have q1 := D.neutralCodeMapBank_parallel Wx.unit hg
  have s1 := D.neutralCodeMapBank_series
    (by convert orderedProductChart_isometry _ _ Wx.iso (orderedProductChart_isometry _ _ V.iso Wy.iso)) p2 q1
  have s2 := bank_assocOutputLeft s1
  unfold RealisablePassage compositePass
  convert s2 using 2
  all_goals rfl

end SymPlGH.Paper.StepsClassStrings
