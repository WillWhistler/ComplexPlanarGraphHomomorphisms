module

public import SymPlGH.Paper.Section14PlusDiscTSide
public import SymPlGH.Paper.Section14PlusDiscFamilyNodeLocBands
public import SymPlGH.Paper.Section14PlusDiscFamilyNodeLocLeaves
public import SymPlGH.Paper.Section14PlusDiscFamilyNodeBands
public import SymPlGH.Paper.Section14RecordPlusEntryPrivIslandOrigPub

/-!
# A part written alike in two texts at different lifts (Section 14.10, Lemma 14.47)

A part whose bands carry no move (`BandsOne`: every band of it has move `1` at every lift and tuple, as for a part
without local tensors, `bandsOne_of_occFree`, and for a local tensor with its legs, `bandsOne_wrapOcc`) is matched
with the same part written in the second text, at any lift, when the letter map takes each of its letters to the letter
at the same place of the copy (`TSideSim.copy`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H]
  (T : LiftedLetters RT R₀.letters H) {d : ℕ} (code : RT.Perms ↪ Fin d) (act : H → RT.Perms → RT.Perms)
  (inProgram outP : CExpr R₀.signature → H) (X : CompressedExpansion R₀.signature) (ws : WordProgram)

/-- **The bands of a part carry no move**, at every right lift, first variable and tuple. -/
def BandsOne (e : CExpr R₀.signature) : Prop :=
  ∀ (l : H) (vb : ℕ) (y : List (Fin d)) (i k : ℕ),
    movesPerm (((compMoves T code act inProgram outP X ws l e vb y).getD i fun _ => []) k) = 1

variable {T code act inProgram outP X ws}

theorem bandsOne_leaf {e : CExpr R₀.signature} (h : ∀ f g, e ≠ .comp f g) (h' : ∀ f g, e ≠ .tensor f g) :
    BandsOne T code act inProgram outP X ws e := by
  intro l vb y i k
  cases e with
  | comp f g => exact (h f g rfl).elim
  | tensor f g => exact (h' f g rfl).elim
  | _ => simp [compMoves, movesPerm]

theorem BandsOne.tensor {f g : CExpr R₀.signature} (hf : BandsOne T code act inProgram outP X ws f)
    (hg : BandsOne T code act inProgram outP X ws g) : BandsOne T code act inProgram outP X ws (.tensor f g) := by
  intro l vb y i k
  rw [compMoves]
  by_cases h : i < (compMoves T code act inProgram outP X ws (permLift (outP g) l) f vb y).length
  · rw [List.getD_append _ _ _ _ h]; exact hf _ _ _ _ _
  · rw [List.getD_append_right _ _ _ _ (by omega)]; exact hg _ _ _ _ _

theorem BandsOne.comp {f g : CExpr R₀.signature} (hf : BandsOne T code act inProgram outP X ws f)
    (hg : BandsOne T code act inProgram outP X ws g)
    (hs : ∀ (l : H) (vb : ℕ) (y : List (Fin d)) (k : ℕ),
      movesPerm (srcMoves T code act inProgram outP X ws l g vb y k) = 1) :
    BandsOne T code act inProgram outP X ws (.comp f g) := by
  intro l vb y i k
  rw [compMoves]
  cases i with
  | zero => exact hs _ _ _ _
  | succ i =>
    rw [List.getD_cons_succ]
    by_cases h : i < (compMoves T code act inProgram outP X ws l f vb y).length
    · rw [List.getD_append _ _ _ _ h]; exact hf _ _ _ _ _
    · rw [List.getD_append_right _ _ _ _ (by omega)]; exact hg _ _ _ _ _

/-- **A part without local tensors has no moves on its bands.** -/
theorem bandsOne_of_occFree (hactOne : ∀ t, act t 1 = 1) :
    ∀ (e : CExpr R₀.signature), OccFree e = true → BandsOne T code act inProgram outP X ws e
  | .comp f g, h => by
      simp only [OccFree, Bool.and_eq_true] at h
      exact (bandsOne_of_occFree hactOne f h.1).comp (bandsOne_of_occFree hactOne g h.2)
        fun l vb y k => movesPerm_srcMoves_occFree T code act inProgram outP X ws hactOne g h.2 l vb y k
  | .tensor f g, h => by
      simp only [OccFree, Bool.and_eq_true] at h
      exact (bandsOne_of_occFree hactOne f h.1).tensor (bandsOne_of_occFree hactOne g h.2)
  | .occ _, h => by simp [OccFree] at h
  | .read _, _ => bandsOne_leaf (by simp) (by simp)
  | .select _, _ => bandsOne_leaf (by simp) (by simp)
  | .table _ _ _, _ => bandsOne_leaf (by simp) (by simp)
  | .identity _, _ => bandsOne_leaf (by simp) (by simp)
  | .cup _, _ => bandsOne_leaf (by simp) (by simp)
  | .cap _, _ => bandsOne_leaf (by simp) (by simp)

/-- **A local tensor with its legs** `A ; (k ; B)`, the legs without local tensors, has no moves on its bands. -/
theorem bandsOne_wrapOcc (hactOne : ∀ t, act t 1 = 1) {A B : CExpr R₀.signature} (k : Fin R₀.signature.coupons)
    (hA : OccFree A = true) (hB : OccFree B = true) :
    BandsOne T code act inProgram outP X ws (.comp A (.comp (.occ k) B)) := by
  refine (bandsOne_of_occFree hactOne A hA).comp ?_ ?_
  · exact (bandsOne_leaf (by simp) (by simp)).comp (bandsOne_of_occFree hactOne B hB)
      fun l vb y k => movesPerm_srcMoves_occFree T code act inProgram outP X ws hactOne B hB l vb y k
  · intro l vb y j
    simp [srcMoves, movesPerm]

variable {passes : ℕ → ℕ × Bool → ℕ × Bool → ℕ → Prop} {lm : ℕ × ℕ → ℕ × ℕ} {U : ℕ × ℕ → Prop}
  {cT cD e : CExpr R₀.signature} {yT yD : List (Fin d)} {oT oD iT iD vbT vbD : ℕ} {lT lD : H}

/-- **A part matched with its copy in the second text**, at any two lifts, when its bands carry no move. -/
theorem TSideSim.copy (ht : PosAt cT e oT iT vbT) (hd : PosAtL outP 1 cD e oD iD vbD lD)
    (hone : BandsOne T code act inProgram outP X ws e)
    (hlm : ∀ x : ℕ × ℕ, oT ≤ x.1 → x.1 < oT + leafCount e → U x → lm x = (oD + (x.1 - oT), x.2))
    (hsel : ∀ f, selAfterOcc f e = false) :
    TSideSim T code act inProgram outP X ws passes lm U cT cD yT yD e oT vbT lT where
  bands i A B k a b hi ha hb hua hub := by
    have h := wireLoc_bands (T := T) (code := code) (act := act) (inProgram := inProgram) (outP := outP) (X := X)
      (ws := ws) (passes := passes) (lm := lm) (U := U) (cD := cD) (e := e) (yT := yD) (yD := yD) (oT := oT)
      (oD := oD) (vbT := vbD) (vbD := vbD) (l := lD) hd.wireBands rfl hlm i A B k a b hi ha hb hua hub
    rw [hone lD vbD yD i k] at h
    rw [hone lT vbT yT i k]
    exact h
  leaves := wireLoc_leaves ht hd.posAt hlm (hd.posAt.freeSelects_visible hsel)

end SymPlGH.Paper.Section14Record
