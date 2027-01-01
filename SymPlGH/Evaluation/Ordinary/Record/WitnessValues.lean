module

public import SymPlGH.Evaluation.Ordinary.Record.WitnessTemplates
public import SymPlGH.Evaluation.Ordinary.Record.StrandEval
public import SymPlGH.Evaluation.Ordinary.Record.Strands.WitnessValues

@[expose] public section

attribute [local simp] Function.swap

/-!
# Values of the witness templates

The strand value computed by `strandValueProgram` of a closed template read at tuples, whose moves are
in range and homogeneous, is the value of its strand program (`strandValue_of_valid`). With the
instantiation lemmas of `WitnessTemplates` this gives the values of the test and comparison templates
of the witness steps (`templateValue_test`, `templateValue_compare`).
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

open Strand Matrix PlanarCounting.Statement

variable {m : ℕ} (L : ExactFieldPresentation) {d : ℕ} [NeZero d] (par : Fin d → ZMod 2)
  (T : Fin m → Matrix (Fin d) (Fin d) L.K)

set_option backward.isDefEq.respectTransparency false in
/-- **The strand value of valid closed move codes** is the value of their strand program. -/
alias strandValue_of_valid := SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.strandValue_of_valid

/-! ## Homogeneity of templates -/

section Homog

variable {R D : ℕ} [NeZero R] [NeZero D] (tagLetter : Fin R → Fin D → Fin m)
  (idLetter : Fin m) (adjLetter conjLetter : Fin m → Fin m) (adjKind conjKind : Fin R → Fin R)

/-- Shifting preserves homogeneity of moves. -/
alias moveHomog_shiftMove := SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.moveHomog_shiftMove

/-- The identity is homogeneous of degree zero. -/
theorem homogMat_one : HomogMat par (1 : Matrix (Fin d) (Fin d) L.K) 0 := by
  intro x y h
  rw [Matrix.one_apply] at h
  split_ifs at h with hxy
  · rw [hxy, add_zero]
  · exact absurd rfl h

/-- Adjoints of homogeneous matrices are homogeneous. -/
theorem homogMat_adj (σ : L.K →+* L.K) {A : Matrix (Fin d) (Fin d) L.K} {s : ZMod 2} (h : HomogMat par A s) :
    HomogMat par ((A.map σ)ᵀ) s := by
  intro x y hxy
  simp only [Matrix.transpose_apply, Matrix.map_apply] at hxy
  have h1 : A x y ≠ 0 := fun h0 => hxy (by rw [h0, map_zero])
  have := h y x h1
  rw [this, add_assoc, ZModModule.add_self, add_zero]

/-- Conjugates of homogeneous matrices are homogeneous. -/
theorem homogMat_conj (σ : L.K →+* L.K) {A : Matrix (Fin d) (Fin d) L.K} {s : ZMod 2} (h : HomogMat par A s) :
    HomogMat par (A.map σ) s := by
  intro x y hxy
  simp only [Matrix.map_apply] at hxy
  exact h x y fun h0 => hxy (by rw [h0, map_zero])

/-! ## Values of the test and comparison templates -/

end Homog

end SymPlGH.Evaluation.Ordinary.TypedRecord
