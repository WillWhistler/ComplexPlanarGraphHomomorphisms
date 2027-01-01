module

public import SymPlGH.Paper.Section14RecordPlusEntryFlowChain

/-!
# The positions carried by the letters of a compressed expression at a lift (Section 14.10,
Lemma 14.46; Lemma 14.37)

At a reading at a right lift every letter of every leaf of a compressed expression (`runSrc`, `runTgt`) carries a
position: a letter of the source of a leaf the position of the input of the leaf, a letter of its target the position
of its output (`letterVals`). The input of a leaf is the input of the expression moved along the way to the leaf
(`srcMoves`): the position at the letter `k` of the source of the expression is `movesPerm (srcMoves k)` of the
position `k` of the input (`srcVal_mem`); the position at the letter `k` of the target is the position `k` of the
output (`tgtVal_mem`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

section Letters

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H]
  (T : LiftedLetters RT R₀.letters H) (hreaders : ∀ l a, RT.readerCount (T.lo l a) = R₀.readerCount a)
  {d : ℕ} (code : RT.Perms ↪ Fin d) (act : H → RT.Perms → RT.Perms) (inProgram outP : CExpr R₀.signature → H)
  (X : CompressedExpansion R₀.signature) (ws : WordProgram)
  (letterCup : ∀ a : Letter, OExpr R₀.signature [] [X.letterOf a, X.letterOf (dualLetter a)])
  (couponOutL : H → Fin R₀.signature.coupons → RT.Perms → TSel R₀.readerCount → TSel R₀.readerCount)
  (tabF : ℕ → (ℕ × Bool) → (ℕ × Bool) → H → List (Fin d) → TSel R₀.readerCount → TSel R₀.readerCount)

/-- The default letter of a list of letters with flags. -/
def letDflt : (ℕ × ℕ) × Bool := ((0, 0), false)

/-- **The positions at the letters of a leaf**: its source letters at the positions of its input, its target letters
at the positions of its output. -/
def leafVals (ρ : H) (c : CExpr R₀.signature) (vb tb o : ℕ) (y t : List (Fin d)) (σ : TSel R₀.readerCount) :
    List ((ℕ × ℕ) × ℕ) :=
  (List.range (runSrc ws c o).length).map (fun k => (((runSrc ws c o).getD k letDflt).1, σ.pos k)) ++
    (List.range (runTgt ws c o).length).map (fun k => (((runTgt ws c o).getD k letDflt).1,
      (flowAt T hreaders code act inProgram outP X ws letterCup couponOutL tabF ρ c vb tb y t σ).pos k))

/-- **The positions at the letters of a compressed expression** at the right lift `ρ`, whose variables start at `vb`,
whose turn slots start at `tb` and whose first leaf is `o`, read on the input `σ`. -/
def letterVals : H → CExpr R₀.signature → ℕ → ℕ → ℕ → List (Fin d) → List (Fin d) → TSel R₀.readerCount →
    List ((ℕ × ℕ) × ℕ)
  | ρ, .comp f g, vb, tb, o, y, t, σ => letterVals ρ f vb tb o y t σ ++
      letterVals ρ g (vb + nVars f) (tb + nTurns X ws letterCup f) (o + leafCount f) y t
        (flowAt T hreaders code act inProgram outP X ws letterCup couponOutL tabF ρ f vb tb y t σ)
  | ρ, .tensor f g, vb, tb, o, y, t, σ =>
      letterVals (permLift (outP g) ρ) f vb tb o y t
          (T.moveSel R₀.readerCount hreaders (topCL code act inProgram outP g ((y.drop (vb + nVars f)).take (nVars g)) ρ)
            (permLift (inProgram f) (permLift (outP g) ρ)) (σ.take (inLen ws f))) ++
        letterVals ρ g (vb + nVars f) (tb + nTurns X ws letterCup f) (o + leafCount f) y t (σ.drop (inLen ws f))
  | ρ, .occ k, vb, tb, o, y, t, σ => leafVals T hreaders code act inProgram outP X ws letterCup couponOutL tabF ρ (.occ k)
      vb tb o y t σ
  | ρ, .read a, vb, tb, o, y, t, σ => leafVals T hreaders code act inProgram outP X ws letterCup couponOutL tabF ρ (.read a)
      vb tb o y t σ
  | ρ, .select ls, vb, tb, o, y, t, σ => leafVals T hreaders code act inProgram outP X ws letterCup couponOutL tabF ρ
      (.select ls) vb tb o y t σ
  | ρ, .identity q, vb, tb, o, y, t, σ => leafVals T hreaders code act inProgram outP X ws letterCup couponOutL tabF ρ
      (.identity q) vb tb o y t σ
  | ρ, .cup q, vb, tb, o, y, t, σ => leafVals T hreaders code act inProgram outP X ws letterCup couponOutL tabF ρ (.cup q)
      vb tb o y t σ
  | ρ, .cap q, vb, tb, o, y, t, σ => leafVals T hreaders code act inProgram outP X ws letterCup couponOutL tabF ρ (.cap q)
      vb tb o y t σ
  | ρ, .table l s t', vb, tb, o, y, t, σ => leafVals T hreaders code act inProgram outP X ws letterCup couponOutL tabF ρ
      (.table l s t') vb tb o y t σ

variable {T hreaders code act inProgram outP X ws letterCup couponOutL tabF}

theorem flowAt_comp (ρ : H) (f g : CExpr R₀.signature) (vb tb : ℕ) (y t : List (Fin d)) (σ : TSel R₀.readerCount) :
    flowAt T hreaders code act inProgram outP X ws letterCup couponOutL tabF ρ (.comp f g) vb tb y t σ =
      flowAt T hreaders code act inProgram outP X ws letterCup couponOutL tabF ρ g (vb + nVars f)
        (tb + nTurns X ws letterCup f) y t
        (flowAt T hreaders code act inProgram outP X ws letterCup couponOutL tabF ρ f vb tb y t σ) := by
  have hnv := nVars_comp f g
  have hnt := nTurns_comp X ws letterCup f g
  have et : ((t.drop tb).take (nTurns X ws letterCup (.comp f g))).take
      (nTurns X ws letterCup f) = (t.drop tb).take (nTurns X ws letterCup f) := by rw [hnt, take_loc]
  have et2 : ((t.drop tb).take (nTurns X ws letterCup (.comp f g))).drop
      (nTurns X ws letterCup f) = (t.drop (tb + nTurns X ws letterCup f)).take (nTurns X ws letterCup g) := by
    rw [hnt, drop_loc]
  unfold flowAt
  simp only [LiftedLetters.flowCL]
  rw [loc_take y vb f g _ hnv, loc_drop y vb f g _ hnv, et, et2]

theorem flowAt_tensor (ρ : H) (f g : CExpr R₀.signature) (vb tb : ℕ) (y t : List (Fin d))
    (σ : TSel R₀.readerCount) :
    flowAt T hreaders code act inProgram outP X ws letterCup couponOutL tabF ρ (.tensor f g) vb tb y t σ =
      flowAt T hreaders code act inProgram outP X ws letterCup couponOutL tabF (permLift (outP g) ρ) f vb tb y t
          (T.moveSel R₀.readerCount hreaders (topCL code act inProgram outP g ((y.drop (vb + nVars f)).take (nVars g)) ρ)
            (permLift (inProgram f) (permLift (outP g) ρ)) (σ.take (inLen ws f))) ++
        flowAt T hreaders code act inProgram outP X ws letterCup couponOutL tabF ρ g (vb + nVars f)
          (tb + nTurns X ws letterCup f) y t (σ.drop (inLen ws f)) := by
  have hnv := nVars_tensor f g
  have hnt := nTurns_tensor X ws letterCup f g
  have et : ((t.drop tb).take (nTurns X ws letterCup (.tensor f g))).take
      (nTurns X ws letterCup f) = (t.drop tb).take (nTurns X ws letterCup f) := by rw [hnt, take_loc]
  have et2 : ((t.drop tb).take (nTurns X ws letterCup (.tensor f g))).drop
      (nTurns X ws letterCup f) = (t.drop (tb + nTurns X ws letterCup f)).take (nTurns X ws letterCup g) := by
    rw [hnt, drop_loc]
  unfold flowAt
  simp only [LiftedLetters.flowCL]
  rw [loc_take y vb f g _ hnv, loc_drop y vb f g _ hnv, et, et2]

/-- **The input of the first arm of a tensor product is moved by `armMove`.** -/
theorem pos_moveSel_armMove (ρ : H) (f g : CExpr R₀.signature) (vb : ℕ) (y : List (Fin d)) (σ : TSel R₀.readerCount)
    (hσ : TSel.letters (σ.take (inLen ws f)) = inLettersC X ws f) (j : ℕ) (hj : j < inLen ws f) :
    (T.moveSel R₀.readerCount hreaders (topCL code act inProgram outP g ((y.drop (vb + nVars f)).take (nVars g)) ρ)
      (permLift (inProgram f) (permLift (outP g) ρ)) (σ.take (inLen ws f))).pos j =
        armMove T code act inProgram outP X ws f g ρ y vb j (σ.pos j) := by
  have hn : (inLettersC X ws f).length = inLen ws f := length_inLettersC X ws f
  have hwl : j < (T.word (inLettersC X ws f) (permLift (inProgram f) (permLift (outP g) ρ))).length := by
    rw [T.length_word, hn]; exact hj
  rw [T.pos_moveSel R₀.readerCount hreaders _ _ _ hσ, movePos_getElem _ _ _ j hwl, TSel.pos_take' σ hj]
  unfold armMove
  rw [List.getElem?_eq_getElem hwl]
  rfl

theorem mem_leafVals_src (ρ : H) (c : CExpr R₀.signature) (vb tb o : ℕ) (y t : List (Fin d))
    (σ : TSel R₀.readerCount) (k : ℕ) (hk : k < (runSrc ws c o).length) :
    (((runSrc ws c o).getD k letDflt).1, σ.pos k) ∈
      leafVals T hreaders code act inProgram outP X ws letterCup couponOutL tabF ρ c vb tb o y t σ :=
  List.mem_append_left _ (List.mem_map.mpr ⟨k, List.mem_range.mpr hk, rfl⟩)

theorem mem_leafVals_tgt (ρ : H) (c : CExpr R₀.signature) (vb tb o : ℕ) (y t : List (Fin d))
    (σ : TSel R₀.readerCount) (k : ℕ) (hk : k < (runTgt ws c o).length) :
    (((runTgt ws c o).getD k letDflt).1,
      (flowAt T hreaders code act inProgram outP X ws letterCup couponOutL tabF ρ c vb tb y t σ).pos k) ∈
      leafVals T hreaders code act inProgram outP X ws letterCup couponOutL tabF ρ c vb tb o y t σ :=
  List.mem_append_right _ (List.mem_map.mpr ⟨k, List.mem_range.mpr hk, rfl⟩)

/-- **The position at a letter of the source** is the position of the input moved along the way to its leaf. -/
theorem srcVal_mem : ∀ (ρ : H) (c : CExpr R₀.signature) (vb tb o : ℕ) (y t : List (Fin d)) (σ : TSel R₀.readerCount),
    TSel.letters (σ.take (inLen ws c)) = inLettersC X ws c → ∀ k < inLen ws c,
    (((runSrc ws c o).getD k letDflt).1,
      movesPerm (srcMoves T code act inProgram outP X ws ρ c vb y k) (σ.pos k)) ∈
      letterVals T hreaders code act inProgram outP X ws letterCup couponOutL tabF ρ c vb tb o y t σ
  | ρ, .comp f g, vb, tb, o, y, t, σ, hσ, k, hk =>
      List.mem_append_left _ (srcVal_mem ρ f vb tb o y t σ hσ k hk)
  | ρ, .tensor f g, vb, tb, o, y, t, σ, hσ, k, hk => by
      have hn : (inLettersC X ws f).length = inLen ws f := length_inLettersC X ws f
      have hlen : inLen ws (CExpr.tensor (S := R₀.signature) f g) = inLen ws f + inLen ws g := rfl
      have hlf := length_runSrc (R := R₀) ws f o
      have hlt : TSel.letters (σ.take (inLen ws f + inLen ws g)) = inLettersC X ws f ++ inLettersC X ws g := hσ
      have e1 : TSel.letters (σ.take (inLen ws f)) = inLettersC X ws f := by
        have := congrArg (List.take (inLen ws f)) hlt
        rw [← TSel.letters_take, List.take_take, Nat.min_eq_left (by omega)] at this
        rw [this, ← hn, List.take_left' rfl]
      by_cases h1 : k < inLen ws f
      · have hm : TSel.letters (T.moveSel R₀.readerCount hreaders
            (topCL code act inProgram outP g ((y.drop (vb + nVars f)).take (nVars g)) ρ)
            (permLift (inProgram f) (permLift (outP g) ρ)) (σ.take (inLen ws f))) = inLettersC X ws f := by
          rw [T.letters_moveSel, e1]
        have hml : (T.moveSel R₀.readerCount hreaders
            (topCL code act inProgram outP g ((y.drop (vb + nVars f)).take (nVars g)) ρ)
            (permLift (inProgram f) (permLift (outP g) ρ)) (σ.take (inLen ws f))).length = inLen ws f := by
          have := congrArg List.length hm
          simp only [TSel.letters, List.length_map] at this
          rw [this, hn]
        have ih := srcVal_mem (permLift (outP g) ρ) f vb tb o y t _ (by rw [List.take_of_length_le (le_of_eq hml)]; exact hm) k h1
        rw [pos_moveSel_armMove ρ f g vb y σ e1 k h1] at ih
        have hg : (runSrc ws (.tensor f g) o).getD k letDflt = (runSrc ws f o).getD k letDflt := by
          simp only [runSrc, List.getD_eq_getElem?_getD]
          rw [List.getElem?_append_left (by omega)]
        rw [hg, movesPerm_srcMoves_tensor T code act inProgram outP X ws ρ f g vb y k h1]
        exact List.mem_append_left _ ih
      · have e2 : TSel.letters ((σ.drop (inLen ws f)).take (inLen ws g)) = inLettersC X ws g := by
          have := congrArg (List.drop (inLen ws f)) hlt
          rw [← TSel.letters_drop, List.drop_take, Nat.add_sub_cancel_left] at this
          rw [this, ← hn, List.drop_left' rfl]
        have ih := srcVal_mem ρ g (vb + nVars f) (tb + nTurns X ws letterCup f) (o + leafCount f) y t
          (σ.drop (inLen ws f)) e2 (k - inLen ws f) (by omega)
        have hg : (runSrc ws (.tensor f g) o).getD k letDflt =
            (runSrc ws g (o + leafCount f)).getD (k - inLen ws f) letDflt := by
          simp only [runSrc, List.getD_eq_getElem?_getD]
          rw [List.getElem?_append_right (by omega), hlf]
        have hp : TSel.pos (σ.drop (inLen ws f)) (k - inLen ws f) = σ.pos k := by
          rw [← posOf_eq_pos, SymPlGH.Evaluation.Odd.Record.posOf_drop', posOf_eq_pos]
          congr 1; omega
        rw [hp] at ih
        rw [hg]
        simp only [srcMoves, h1, ite_false]
        exact List.mem_append_right _ ih
  | ρ, .occ k', vb, tb, o, y, t, σ, _, k, hk =>
      mem_leafVals_src ρ (.occ k') vb tb o y t σ k (by rw [length_runSrc]; exact hk)
  | ρ, .read a, vb, tb, o, y, t, σ, _, k, hk =>
      mem_leafVals_src ρ (.read a) vb tb o y t σ k (by rw [length_runSrc]; exact hk)
  | ρ, .select ls, vb, tb, o, y, t, σ, _, k, hk =>
      mem_leafVals_src ρ (.select ls) vb tb o y t σ k (by rw [length_runSrc]; exact hk)
  | ρ, .identity q, vb, tb, o, y, t, σ, _, k, hk =>
      mem_leafVals_src ρ (.identity q) vb tb o y t σ k (by rw [length_runSrc]; exact hk)
  | ρ, .cup q, vb, tb, o, y, t, σ, _, k, hk =>
      mem_leafVals_src ρ (.cup q) vb tb o y t σ k (by rw [length_runSrc]; exact hk)
  | ρ, .cap q, vb, tb, o, y, t, σ, _, k, hk =>
      mem_leafVals_src ρ (.cap q) vb tb o y t σ k (by rw [length_runSrc]; exact hk)
  | ρ, .table l s t', vb, tb, o, y, t, σ, _, k, hk =>
      mem_leafVals_src ρ (.table l s t') vb tb o y t σ k (by rw [length_runSrc]; exact hk)

end Letters

end SymPlGH.Paper.Section14Record
