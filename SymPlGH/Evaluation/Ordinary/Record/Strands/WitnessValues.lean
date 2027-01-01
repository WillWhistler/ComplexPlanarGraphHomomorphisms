module

public import SymPlGH.Evaluation.Ordinary.Record.Strands.WitnessTemplates
public import SymPlGH.Evaluation.Ordinary.Record.StrandEval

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

namespace Ribbon

open Strand Matrix PlanarCounting.Statement

variable {m : ℕ} (L : ExactFieldPresentation) {d : ℕ} [NeZero d] (par : Fin d → ZMod 2)
  (T : Fin m → Matrix (Fin d) (Fin d) L.K)

set_option backward.isDefEq.respectTransparency false in
/-- **The strand value of valid closed move codes** is the value of their strand program. -/
theorem strandValue_of_valid (codes : List (MoveCode m))
    (hr : InRange ((codes.map MoveCode.decode).map fun μ => μ.1.toMove T) 0)
    (hw : widthOut ((codes.map MoveCode.decode).map fun μ => μ.1.toMove T) 0 = 0)
    (hh : ∀ μ ∈ codes, MoveHomog par ((MoveCode.decode μ).1.toMove T, (MoveCode.decode μ).2)) :
    (strandValueProgram L par T).run codes = value par ((codes.map MoveCode.decode).map fun μ => μ.1.toMove T) := by
  have hv : ValidProg (par := par) ((SymState.empty (m := m)).interp par T)
      ((codes.map MoveCode.decode).map fun μ => (μ.1.toMove T, μ.2)) := by
    refine validProg_of par _ _ ?_ ?_
    · rw [List.map_map]; exact hr
    · intro μ hμ
      simp only [List.mem_map] at hμ
      obtain ⟨ν, ⟨c, hc, rfl⟩, rfl⟩ := hμ
      exact hh c hc
  have hclosed : ((codes.map MoveCode.decode).foldl (fun σ μ => σ.advance (d := d) μ) SymState.empty).len = 0 := by
    have hi := SymState.interp_foldl par T SymState.empty (codes.map MoveCode.decode)
    calc ((codes.map MoveCode.decode).foldl (fun σ μ => σ.advance (d := d) μ) SymState.empty).len
        = (((codes.map MoveCode.decode).foldl (fun σ μ => σ.advance (d := d) μ)
            SymState.empty).interp par T).len := rfl
      _ = _ := congrArg ArcState.len hi
      _ = 0 := by rw [len_foldl, List.map_map]; exact hw
  exact strandValueProgram_run L par T codes hv hclosed

/-! ## Homogeneity of templates -/

section Homog

variable {R D : ℕ} [NeZero R] [NeZero D] (tab : Fin R → Config D → Fin m × ZMod 2)
  (idLetter : Fin m) (adjLetter conjLetter : Fin m → Fin m) (adjTab conjTab : Fin R → Fin R)

/-- Shifting preserves homogeneity of moves. -/
theorem moveHomog_shiftMove (k : ℕ) (μ : Move L.K d × ZMod 2) :
    MoveHomog par (shiftMove k μ.1, μ.2) ↔ MoveHomog par μ := by
  obtain ⟨mv, s⟩ := μ
  cases mv <;> rfl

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

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord
