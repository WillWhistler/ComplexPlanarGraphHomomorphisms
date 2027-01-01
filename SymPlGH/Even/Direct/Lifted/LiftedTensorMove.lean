module

public import SymPlGH.Even.Direct.Lifted.LiftedElimMove
public import SymPlGH.Even.Direct.Lifted.LiftedRecipeFlow
public import SymPlGH.Even.Direct.RecipeLettersCut
public import SymPlGH.Even.Direct.Lifted.LiftedRecipeAtoms
public import SymPlGH.Even.Direct.Lifted.LiftedOwnerOut

/-!
# The move of the first arm of a tensor product at the lifts

Lemmas 14.34 and 14.37, read at the lifts (Lemma 14.24).

The members of the source of the first arm of a tensor product are those of the source multiplied on the left by the
list of the second arm, its top label followed by its twist (`ι a * mk h`). The top label moves the slots of the words
read under them (`sideDenL_mul_root`), and the twist moves the lifts they are read from (`TwistReads`), so the words
read at a right lift under the twisted members have the slots of the words read at the lift moved by the twist
(`slots_sideDenL_mk`, `posOf_sideDenL_twist`). With the lift of the output of the second arm moved by its twist the
lift of its input, a selected word agreeing with the source read before the source of the second arm, moved by the
top label at the lifts of the typed letters of the first arm, agrees with the source of the first arm read at its own
right lift (`selAgreeL_moveSel_twist`, `tensorMoveL_of_twist`): the tensor clause of `RecipeFlowsL`. The typed
letters of the words of a side come from those of its ports (`letters_sideDenL`), and the input permutation of a
compiled recipe typed by segments is that of its source ports (`inProgram_recipeC_srcPorts`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

variable {L : ExactFieldPresentation}

/-! ## Twisted and moved members read at the lifts -/

section TwistSides

variable {R₀ RT : RecordDatum L} {H : Type} [Group H] {mr : MemberReading R₀ RT} {mk : H →* mr.M}
  {sh : mr.Lift → H → mr.Lift} (P : DecoProgram) (outP : CExpr R₀.signature → H) (pl : H → ℕ × Bool → mr.Lift)
  (segs : ℕ → List (ℕ × Bool × Bool × ℕ)) (ev : AccTerm → mr.M)

/-- The lift after a word moves with the lift it starts from. -/
theorem after_twist (hT : TwistReads mr mk sh) (h : H) : ∀ (l : mr.Lift) (u : List (Fin R₀.letters)),
    mr.after (sh l h) u = sh (mr.after l u) h
  | _, [] => rfl
  | l, a :: u => by
      simp only [MemberReading.after]
      rw [hT.2, after_twist hT h _ u]

/-- A decorated word read under a twisted member has the slots of the word read at the moved lift. -/
theorem slots_readWord_mk (hT : TwistReads mr mk sh) (h : H) (l : mr.Lift) (x : mr.M) (w : DecoWord) :
    (mr.readWord l (mk h * x) w).map (fun s => (s.2 : ℕ)) = (mr.readWord (sh l h) x w).map (fun s => (s.2 : ℕ)) := by
  rw [mr.readWord_eq_readTagged, mr.readWord_eq_readTagged]
  have e : (w.map fun t => (t, mk h * x)) = (w.map fun t => (t, x)).map fun a => (a.1, mk h * a.2) := by
    simp [List.map_map, Function.comp_def]
  rw [e, slots_readTagged_mk hT]

/-- A segment list read under twisted members has the slots of the list read at the moved lift. -/
theorem slots_den_segSel_mk (hT : TwistReads mr mk sh) (h : H) :
    ∀ (l0 : mr.Lift) (l : List (ℕ × Bool × Bool × ℕ)) (ms : List AccTerm),
      (mr.den P l0 ((segSel (R := R₀) l ms).map fun m => mk h * ev m)).map (fun s => (s.2 : ℕ)) =
        (mr.den P (sh l0 h) ((segSel (R := R₀) l ms).map ev)).map (fun s => (s.2 : ℕ))
  | _, [], _ => rfl
  | _, _ :: _, [] => rfl
  | l0, s :: l, m :: ms => by
      rw [mr.den_segSel_cons P l0 s l m ms _, mr.den_segSel_cons P (sh l0 h) s l m ms _, List.map_append,
        List.map_append]
      rw [slots_readWord_mk hT, after_twist hT, slots_den_segSel_mk hT h _ l ms]

/-- A segment list read under members multiplied by a label followed by a twist is the list read under the twisted
members, moved by the label. -/
theorem den_segSel_mul_root (a : RT.Perms) (h : H) (t : AccTerm)
    (hev : ∀ m, ev (AccTerm.mul t m) = mr.ι a * (mk h * ev m)) :
    ∀ (l0 : mr.Lift) (l : List (ℕ × Bool × Bool × ℕ)) (ms : List AccTerm),
      mr.den P l0 ((segSel (R := R₀) l (ms.map (AccTerm.mul t))).map ev) =
        SelWord.move a (mr.den P l0 ((segSel (R := R₀) l ms).map fun m => mk h * ev m))
  | _, [], _ => rfl
  | _, _ :: _, [] => rfl
  | l0, s :: l, m :: ms => by
      rw [List.map_cons, mr.den_segSel_cons P l0 s l _ _ _, mr.den_segSel_cons P l0 s l m ms _, SelWord.move_append,
        den_segSel_mul_root a h t hev _ l ms, hev, mr.readWord_ι_mul]

/-- **A list of words read at a right lift under members multiplied by a label followed by a twist** is the list read
under the twisted members, moved by the label. -/
theorem sideDenL_mul_root (a : RT.Perms) (h : H) (t : AccTerm)
    (hev : ∀ m, ev (AccTerm.mul t m) = mr.ι a * (mk h * ev m)) (ρ : H) :
    ∀ (qs : List (ℕ × Bool)) (ms : List AccTerm),
      sideDenL mr P outP pl segs ρ qs (ms.map (AccTerm.mul t)) ev =
        SelWord.move a (sideDenL mr P outP pl segs ρ qs ms fun m => mk h * ev m)
  | [], _ => rfl
  | q :: qs, ms => by
      simp only [sideDenL]
      rw [SelWord.move_append, ← List.map_take, ← List.map_drop, sideDenL_mul_root a h t hev ρ qs,
        den_segSel_mul_root P ev a h t hev]

/-- **A list of words read at a right lift under twisted members** has the slots of the list read at the right lift
moved by the twist, when moving a lift by the twist moves the left lifts of the words. -/
theorem slots_sideDenL_mk (hT : TwistReads mr mk sh) (h : H) (hpl : ∀ lam q, sh (pl lam q) h = pl (lam * h) q)
    (ρ : H) : ∀ (qs : List (ℕ × Bool)) (ms : List AccTerm),
      (sideDenL mr P outP pl segs ρ qs ms fun m => mk h * ev m).map (fun s => (s.2 : ℕ)) =
        (sideDenL mr P outP pl segs (ρ * h) qs ms ev).map (fun s => (s.2 : ℕ))
  | [], _ => rfl
  | q :: qs, ms => by
      simp only [sideDenL, List.map_append]
      rw [slots_den_segSel_mk P ev hT h, slots_sideDenL_mk hT h hpl ρ qs, hpl]
      simp only [permLift, mul_assoc]

/-- **The positions of the source of the first arm of a tensor product** read at a right lift are the positions of
the source read at the lift moved by the twist of the second arm, moved by its top label along the letters read. -/
theorem posOf_sideDenL_twist (hT : TwistReads mr mk sh) (a : RT.Perms) (h : H) (t : AccTerm)
    (hev : ∀ m, ev (AccTerm.mul t m) = mr.ι a * (mk h * ev m)) (hpl : ∀ lam q, sh (pl lam q) h = pl (lam * h) q)
    (ρ : H) (qs : List (ℕ × Bool)) (ms : List AccTerm) :
    RT.posOf (sideDenL mr P outP pl segs ρ qs (ms.map (AccTerm.mul t)) ev) =
      RT.movePos a (SelWord.letters (sideDenL mr P outP pl segs ρ qs (ms.map (AccTerm.mul t)) ev))
        (RT.posOf (sideDenL mr P outP pl segs (ρ * h) qs ms ev)) := by
  rw [sideDenL_mul_root P outP pl segs ev a h t hev, posOf_move, SelWord.letters_move,
    posOf_eq_of_vals (slots_sideDenL_mk P outP pl segs ev hT h hpl ρ qs ms)]

end TwistSides

/-! ## The letters of a side and the input permutation -/

section SideLetters

variable {R₀ RT : RecordDatum L} {H : Type} [Group H] (T : LiftedLetters RT R₀.letters H)
  {mr : MemberReading R₀ RT} (P : DecoProgram) (outP : CExpr R₀.signature → H) (pl : H → ℕ × Bool → mr.Lift)
  (segs : ℕ → List (ℕ × Bool × Bool × ℕ)) (ev : AccTerm → mr.M) (X : CompressedExpansion R₀.signature)
  (ws : WordProgram) (PW : ℕ → DecoWord)

/-- **A list of words read at a right lift has the typed letters of its words**, from the left lift of the list, when
every word has its typed letters at the left lift of its right end (`SegLettersL`). -/
theorem letters_sideDenL (hout : ∀ c, outP c = wordPerm T.σ (outLettersC X ws c))
    (hWL : SegLettersL T mr P outP pl ws X segs PW) (ρ : H) :
    ∀ (qs : List (ℕ × Bool)) (ms : List AccTerm), (∀ q ∈ qs, segDecoWord P (segs q.1) = PW q.1) →
      (qs.flatMap (portSegsAt segs id)).length = ms.length →
      SelWord.letters (sideDenL mr P outP pl segs ρ qs ms ev) =
        T.word (sideLetters X ws qs) (permLift (rowPermL outP id qs) ρ)
  | [], _, _, _ => by simp [sideDenL, SelWord.letters, sideLetters, LiftedLetters.word]
  | q :: qs, ms, hPW, hl => by
      simp only [List.flatMap_cons, List.length_append] at hl
      have e : ∀ a b : SelWord RT, SelWord.letters (a ++ b) = a.letters ++ b.letters := fun a b => by
        simp [SelWord.letters]
      have hq : portPermL outP id q = wordPerm T.σ ((portWordAt ws q).map X.letterOf) :=
        portPermL_eq (T := T) id hout q
      have hsl : sideLetters X ws (q :: qs) = (portWordAt ws q).map X.letterOf ++ sideLetters X ws qs := by
        simp [sideLetters, List.flatMap_cons]
      simp only [sideDenL]
      rw [e, hWL _ q _ ev (hPW q List.mem_cons_self) (by rw [List.length_take]; omega),
        letters_sideDenL hout hWL ρ qs _ (fun q' hq' => hPW q' (List.mem_cons_of_mem _ hq'))
          (by rw [List.length_drop]; omega), hsl, LiftedLetters.word_append, rowPermL]
      congr 2
      · simp only [permLift, mul_inv_rev, mul_assoc]
        rfl
      · rw [← hq]
        simp only [permLift, mul_inv_rev, ← mul_assoc, mul_inv_cancel, one_mul]

/-- The letters of the decorated word of the segments of a list of ports are the letters of its words. -/
theorem letters_segDecoWord_ports (hPW : ∀ a, (segDecoWord P (segs a)).map Prod.fst = ws.word a) :
    ∀ qs : List (ℕ × Bool),
      (segDecoWord P (qs.flatMap (portSegsAt segs id))).map (fun t => X.letterOf t.1) = sideLetters X ws qs
  | [] => rfl
  | q :: qs => by
      rw [List.flatMap_cons, segDecoWord_append, List.map_append, letters_segDecoWord_ports hPW qs,
        show sideLetters X ws (q :: qs) = (portWordAt ws q).map X.letterOf ++ sideLetters X ws qs by
          simp [sideLetters, List.flatMap_cons]]
      congr 1
      cases hq : q.2
      · simp only [portSegsAt, hq, portWordAt, Bool.false_eq_true, ↓reduceIte, id]
        rw [← hPW, List.map_map]
        rfl
      · simp only [portSegsAt, hq, portWordAt, ↓reduceIte, id]
        rw [letters_segDecoWord_dualSegs, hPW]

variable (NT : NodeTables R₀.signature) (ra : ℕ → ℕ) (cutsAt : ℕ → List (ℕ × ℕ × ℕ × ℕ))
  (carries : Fin R₀.signature.coupons → Bool)

/-- **The input permutation of a compiled recipe typed by segments is that of its source ports.** -/
theorem inProgram_recipeC_srcPorts (inProgram : CExpr R₀.signature → H) (hin : ∀ c, inProgram c = wordPerm T.σ (inLettersC X ws c))
    (hout : ∀ c, outP c = wordPerm T.σ (outLettersC X ws c)) (hws : ∀ a, (P.word a).map Prod.fst = ws.word a)
    (hrl : ∀ a, NT.readLetter a = X.letterOf a)
    (hPW : ∀ a, (segDecoWord P (segs a)).map Prod.fst = ws.word a) (r : Expr)
    (hW : WordsOK NT ws ra cutsAt segs P X carries r) :
    inProgram (recipeC NT ws ra cutsAt r) = rowPermL outP id (srcPorts ra r) := by
  rw [hin, (letters_recipeC_cuts NT ws ra cutsAt segs P X carries hws hrl r hW).1, segSrc_eq_flatMap ra segs r,
    letters_segDecoWord_ports P segs X ws hPW, rowPermL_wordPerm T.σ outP X ws id hout]
  rfl

end SideLetters

/-! ## The tensor clause -/

section TensorMove

variable {R₀ RT : RecordDatum L} {H : Type} [Group H]
  (T : LiftedLetters RT R₀.letters H) (hreaders : ∀ l a, RT.readerCount (T.lo l a) = R₀.readerCount a)
  {mr : MemberReading R₀ RT} {mk : H →* mr.M} {sh : mr.Lift → H → mr.Lift} (sm : Fin R₀.letters → Bool)
  (P : DecoProgram) (outP : CExpr R₀.signature → H) (pl : H → ℕ × Bool → mr.Lift)
  (segs : ℕ → List (ℕ × Bool × Bool × ℕ)) (ev : AccTerm → mr.M)

/-- **A selected word moved by the top label of the second arm agrees with the source of the first arm** (Lemma 14.24):
when the members of the first arm are those of the source multiplied by the top label `a` followed by the twist `h`, and
the words read under them have the typed letters at the lifts from `lam`, a selected word agreeing with the source read
at the right lift moved by `h`, moved by `a` at the lifts from `lam`, agrees with the source read at the right lift. -/
theorem selAgreeL_moveSel_twist (hT : TwistReads mr mk sh) (a : RT.Perms) (h : H) (t : AccTerm)
    (hev : ∀ m, ev (AccTerm.mul t m) = mr.ι a * (mk h * ev m)) (hpl : ∀ lam q, sh (pl lam q) h = pl (lam * h) q)
    (ρ lam : H) (qs : List (ℕ × Bool)) (ms : List AccTerm) (u : List (Fin R₀.letters))
    (hlet : SelWord.letters (sideDenL mr P outP pl segs ρ qs (ms.map (AccTerm.mul t)) ev) = T.word u lam)
    (τ : TSel R₀.readerCount) (hτ : SelAgreeL sm u τ (sideDenL mr P outP pl segs (ρ * h) qs ms ev)) :
    SelAgreeL sm u (T.moveSel R₀.readerCount hreaders a lam τ)
      (sideDenL mr P outP pl segs ρ qs (ms.map (AccTerm.mul t)) ev) := by
  have hDl : (sideDenL mr P outP pl segs ρ qs (ms.map (AccTerm.mul t)) ev).length = u.length := by
    have := congrArg List.length hlet
    simpa [SelWord.letters, LiftedLetters.length_word] using this
  refine ⟨by rw [T.letters_moveSel]; exact hτ.1, hDl, fun i b hi hs => ?_⟩
  have hiu : i < u.length := (List.getElem?_eq_some_iff.mp hi).1
  have hiw : i < (T.word u lam).length := by rw [LiftedLetters.length_word]; exact hiu
  rw [T.pos_moveSel R₀.readerCount hreaders a lam τ hτ.1, posOf_sideDenL_twist P outP pl segs ev hT a h t hev hpl,
    hlet, movePos_getElem _ _ _ _ hiw, movePos_getElem _ _ _ _ hiw, hτ.2.2 i b hi hs]

variable {d : ℕ} (code : RT.Perms ↪ Fin d) (act : H → RT.Perms → RT.Perms) (inProgram : CExpr R₀.signature → H)
  (X : CompressedExpansion R₀.signature) (ws : WordProgram) (NT : NodeTables R₀.signature) (ra : ℕ → ℕ)
  (cutsAt : ℕ → List (ℕ × ℕ × ℕ × ℕ)) (y : List (Fin d))

/-- **The tensor clause of `RecipeFlowsL`** (Lemmas 14.24 and 14.37): when the list of the second arm
is its top label followed by its twist, a twist multiplied into a member moves its lift (`TwistReads`) and the left
lifts of the words with it, the input permutation of the second arm is that of its source ports, and the source of
the first arm read at the lift of the output of the second has the typed letters from the left lift of its input, the
move by the top label of the second arm carries words agreeing with the source of the first arm read before the
source of the second to words agreeing with the source of the first arm read at its own right lift. -/
theorem tensorMoveL_of_twist (hT : TwistReads mr mk sh) (f g : Expr) (offV : ℕ) (ms : List AccTerm) (ρ : H)
    (hev : ∀ m, ev (AccTerm.mul (rootTerm (recipeC NT ws ra cutsAt g) (offV + nVars (recipeC NT ws ra cutsAt f))) m) =
      mr.ι (topCL code act inProgram outP (recipeC NT ws ra cutsAt g)
        ((y.drop (offV + nVars (recipeC NT ws ra cutsAt f))).take (nVars (recipeC NT ws ra cutsAt g))) ρ) *
        (mk (permTwist (inProgram (recipeC NT ws ra cutsAt g)) (outP (recipeC NT ws ra cutsAt g)) ρ) * ev m))
    (hpl : ∀ lam q h, sh (pl lam q) h = pl (lam * h) q)
    (hinP : inProgram (recipeC NT ws ra cutsAt g) = rowPermL outP id (srcPorts ra g))
    (hlet : SelWord.letters (sideDenL mr P outP pl segs (permLift (outP (recipeC NT ws ra cutsAt g)) ρ) (srcPorts ra f)
        (armIn NT ws ra cutsAt segs f g offV ms) ev) =
      T.word (sideLetters X ws (srcPorts ra f))
        (permLift (inProgram (recipeC NT ws ra cutsAt f)) (permLift (outP (recipeC NT ws ra cutsAt g)) ρ))) :
    ∀ τ : TSel R₀.readerCount, SelAgreeL sm (sideLetters X ws (srcPorts ra f)) τ
        (sideDenL mr P outP pl segs (permLift (rowPermL outP id (srcPorts ra g)) ρ) (srcPorts ra f)
          (ms.take (f.segSrc segs ra).length) ev) →
      SelAgreeL sm (sideLetters X ws (srcPorts ra f))
        (T.moveSel R₀.readerCount hreaders
          (topCL code act inProgram outP (recipeC NT ws ra cutsAt g)
            ((y.drop (offV + nVars (recipeC NT ws ra cutsAt f))).take (nVars (recipeC NT ws ra cutsAt g))) ρ)
          (permLift (inProgram (recipeC NT ws ra cutsAt f)) (permLift (outP (recipeC NT ws ra cutsAt g)) ρ)) τ)
        (sideDenL mr P outP pl segs (permLift (outP (recipeC NT ws ra cutsAt g)) ρ) (srcPorts ra f)
          (armIn NT ws ra cutsAt segs f g offV ms) ev) := by
  intro τ hτ
  have hρ : permLift (outP (recipeC NT ws ra cutsAt g)) ρ *
      permTwist (inProgram (recipeC NT ws ra cutsAt g)) (outP (recipeC NT ws ra cutsAt g)) ρ =
      permLift (rowPermL outP id (srcPorts ra g)) ρ := by
    rw [permTwist, mul_inv_cancel_left, hinP]
  rw [← hρ] at hτ
  exact selAgreeL_moveSel_twist T hreaders sm P outP pl segs ev hT _ _ _ hev (fun lam q => hpl lam q _) _ _ _ _ _
    hlet τ hτ

end TensorMove

end SymPlGH.Record.Direct
