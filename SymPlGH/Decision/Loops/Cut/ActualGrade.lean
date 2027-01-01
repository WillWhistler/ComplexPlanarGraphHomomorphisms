module

public import SymPlGH.Decision.Loops.Cut.Actual

/-!
# Counts of the labels of nonzero maps between cut paths at the actual graph (Section 44)

Section 44 (the integer matrix of the listed relators is formed by signed counts of these generators) with
Theorem 44.3 (if two paths `X`, `Y` have a nonzero map `X → Y`, their simple ends match, and bending gives a
nonzero map `a → Y Xᵛ` at their left unit `a`): the label of `Y Xᵛ` is a realized loop, so a relator of the
actual graph when `|X| + |Y| ≤ ℓ`.

* `LetterData.inL_cnt_of_ne_zero`: **the count of the label of `Y Xᵛ` in a spanning tree at the class of the left
  unit lies in the lattice of the relator rows** when there is a nonzero map `X → Y`.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Loops.Cut

open CategoryTheory MonoidalCategory Idempotents
open SymPlGH.CompactOpening SymPlGH.ComplexDagger SymPlGH.IdempotentCompletion
open SymPlGH.Decision.Spaces.Pair SymPlGH.Decision.Spaces.Words SymPlGH.Tensor.Symmetry

attribute [local instance] karoubiLinear
attribute [local instance] IdempotentCompletion.monoidal
attribute [local instance] CompactOpening.karoubi_monoidal_preadditive
attribute [local instance] CompactOpening.karoubi_monoidal_linear

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C}

namespace LetterData

variable {hL hR : ℕ} (L : LetterData d hL hR) (Us : UnitSplit d) (ℓ : ℕ)

/-- **The count of the label of a bent nonzero map lies in the lattice of the relator rows** (Section 44 and
Theorem 44.3): a nonzero map between cut paths `X`, `Y` from `o_a` to `o_b` with `|X| + |Y| ≤ ℓ` bends to a nonzero
map
out of the unit into `Y Xᵛ`, so the label of `Y Xᵛ`, when not empty, is a realized loop at `o_a`, a relator of the
actual graph at the base vertex. -/
theorem inL_cnt_of_ne_zero {a b : Fin Us.m} (T : LoopGraph.SpanTree (L.graph Us ℓ) (L.cls Us a))
    {X Y : List (Tok Us.m L.Γ)} (hX : (L.setting Us ℓ).FitsFrom a b X) (hY : (L.setting Us ℓ).FitsFrom a b Y)
    (hl : X.length + Y.length ≤ ℓ) {f : (L.setting Us ℓ).path X ⟶ (L.setting Us ℓ).path Y} (hf : f ≠ 0) :
    T.InL (T.cnt (edgeStr (L.setting Us ℓ).lab (Y ++ dualW Tok.dual X))) := by
  set S := L.setting Us ℓ with hS
  let D := DaggerKaroubi.monoidalDagger d
  let _ := CutSetting.pathPairing (L.duals Us ℓ) X
  obtain ⟨g0, hg0⟩ := exists_ne_zero_bend (A := S.path X) (A' := S.path (dualW Tok.dual X)) (B := S.path Y) hf
  have hZ : ∃ f' : 𝟙_ (TargetRanges d) ⟶ (L.settingR Us []).path (Y ++ dualW Tok.dual X), f' ≠ 0 := by
    rw [L.path_settingR' Us [] (L.rels Us ℓ)]
    exact ⟨g0 ≫ D.adjoint (listObjAppend S.obj Y (dualW Tok.dual X)),
      comp_iso_ne_zero (dD := D) (listObjAppend_adj_iso _ _ _) hg0⟩
  have hfit : S.FitsFrom a a (Y ++ dualW Tok.dual X) :=
    (S.fits_append _ _).2 ⟨b, hY, CutSetting.fits_dualW (S := S) X hX⟩
  have hlen : (Y ++ dualW Tok.dual X).length ≤ ℓ := by
    rw [List.length_append, length_dualW]
    omega
  by_cases h0 : edgeStr S.lab (Y ++ dualW Tok.dual X) = []
  · rw [h0]
    exact (LoopGraph.SpanTree.InL.zero T).congr fun e => (T.cnt_nil e).symm
  · have hr : edgeStr S.lab (Y ++ dualW Tok.dual X) ∈ (L.graph Us ℓ).rels :=
      (L.mem_rels Us ℓ).2 ⟨(S.length_edgeStr_le _).trans hlen, h0, a, Y ++ dualW Tok.dual X,
        (L.fits_settingR Us (L.rels Us ℓ) [] _).1 hfit, hlen, L.edgeStr_settingR Us [] (L.rels Us ℓ) _, hZ⟩
    exact LoopGraph.SpanTree.InL.row T hr ⟨L.cls Us a, T.b_mem, S.vertex _ hfit⟩

end LetterData

end SymPlGH.Decision.Loops.Cut
