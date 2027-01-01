module

public import SymPlGH.Even.Direct.Elim.ElimBase

/-!
# Ports whose letters start their strands

Lemma 14.34 (every strand has a chosen start) with Lemma 14.37 (at the bounded entrance every start and every circle
has the sort given by its local index and its lift).

A port of a program without decoration nodes is typed at a lift (`typesPort_of_startsAt`) when every letter of its
decorated word, read from that lift at the lift after the letters before it (`letterLift`), is the start reader of its
label (`StartsAt`): a letter read forward is then typed outright, and a letter read through a dual by the dual law of
the sorts, the sort of the dual of a letter at the permutation of the letter being the sort of the letter at the unit.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Record.EvenProg
open PlanarCounting.Statement (ExactFieldPresentation)

section Starts

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H]
  (T : LiftedLetters RT R₀.letters H) (lo : Letter → Fin R₀.letters) (st : ℕ × ℕ → H × Fin R₀.letters)
  (tw : ℕ → H)

/-- **The lift of the letter `t` of a decorated word read from the lift `u`**: the permutation of the letters before
it times `u`. -/
def letterLift (w : DecoWord) (t : ℕ) (u : H) : H := wordPerm T.σ ((w.take t).map fun d => lo d.1) * u

/-- **Every letter of a decorated word read from a lift starts its strand there**: its label has the start reader of
the lift of the letter and its letter. -/
def StartsAt (w : DecoWord) (u : H) : Prop :=
  ∀ t (ht : t < w.length), st (w[t]).2.1 = (letterLift T lo w t u, lo (w[t]).1)

variable {T lo st}

/-- Starting at a concatenation gives starting at the first part. -/
theorem startsAt_append_left {w₁ w₂ : DecoWord} {u : H} (h : StartsAt T lo st (w₁ ++ w₂) u) :
    StartsAt T lo st w₁ u := by
  intro t ht
  have e := h t (by rw [List.length_append]; omega)
  rw [List.getElem_append_left ht] at e
  rw [e]
  unfold letterLift
  rw [List.take_append_of_le_length (by omega)]

/-- Starting at a concatenation gives starting at the second part with the lift of the first. -/
theorem startsAt_append_right {w₁ w₂ : DecoWord} {u : H} (h : StartsAt T lo st (w₁ ++ w₂) u) :
    StartsAt T lo st w₂ (wordPerm T.σ (w₁.map fun d => lo d.1) * u) := by
  intro t ht
  have e := h (w₁.length + t) (by rw [List.length_append]; omega)
  rw [List.getElem_append_right (by omega)] at e
  simp only [Nat.add_sub_cancel_left] at e
  rw [e]
  unfold letterLift
  simp only [List.take_append, List.take_of_length_le (show w₁.length ≤ w₁.length + t by omega),
    Nat.add_sub_cancel_left, List.map_append, wordPerm_append, mul_assoc]

variable (T lo) in
/-- **The reversed dual of a decorated word inverts its permutation** (the mate law). -/
theorem wordPerm_decoDual (hmate : ∀ x : Letter, T.σ (lo (dualLetter x)) = (T.σ (lo x))⁻¹) :
    ∀ w : DecoWord, wordPerm T.σ ((w.reverse.map DecoLetter.dual).map fun d => lo d.1) =
      (wordPerm T.σ (w.map fun d => lo d.1))⁻¹
  | [] => by simp
  | d :: w => by
      rw [List.reverse_cons, List.map_append, List.map_append, wordPerm_append, wordPerm_decoDual hmate w]
      simp only [List.map_cons, List.map_nil, wordPerm_cons, wordPerm_nil, one_mul, _root_.mul_inv_rev]
      exact congrArg (· * _) (hmate d.1)

/-- Dualizing and reversing twice gives the word back. -/
theorem decoDual_decoDual (w : DecoWord) :
    (w.reverse.map DecoLetter.dual).reverse.map DecoLetter.dual = w := by
  rw [← List.map_reverse, List.reverse_reverse, List.map_map]
  conv_rhs => rw [← List.map_id w]
  congr 1
  funext d
  simp [DecoLetter.dual]

variable (T lo st) in
/-- **A port whose letters start their strands at their places is typed** Lemma 14.37, over a program
without decoration nodes: every letter of the decorated word of the port read from `u`, at the lift after the letters
before it, is the start reader of its label. A letter read forward is typed outright; a letter read through a dual is
typed by the dual law of the sorts. -/
theorem typesPort_of_startsAt (hmate : ∀ x : Letter, T.σ (lo (dualLetter x)) = (T.σ (lo x))⁻¹)
    (hdual : ∀ x : Letter, RT.letterSort (T.lo (T.σ (lo x)) (lo (dualLetter x))) = RT.letterSort (T.lo 1 (lo x)))
    (P : DecoProgram) (hP : P.Plain) :
    ∀ (i : ℕ) (b : Bool) (u : H), StartsAt T lo st (decoWordAt P i b) u → TypesPort T lo st tw P (i, b) u := by
  intro i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    intro b u h
    have hw := DecoProgram.word_eq_node P i
    have hdw : ∀ j, j < i → decoWordAt P j true = P.word j := fun j _ => rfl
    unfold TypesPort
    cases hn : P.node i with
    | empty => cases b <;> (simp only [Bool.false_eq_true, ↓reduceIte]; rw [TypesNode, hn]; trivial)
    | deco g j =>
        exfalso
        unfold DecoProgram.node at hn
        by_cases hi : i < P.length
        · rw [List.getD_eq_getElem _ _ hi] at hn
          exact hP _ (List.getElem_mem hi) g j hn
        · rw [List.getD_eq_default _ _ (by omega)] at hn
          cases hn
    | letter p =>
        rw [hn] at hw
        simp only [DecoNode.read] at hw
        cases b with
        | true =>
            have e := h 0 (by simp [decoWordAt, hw])
            simp only [decoWordAt, ↓reduceIte, hw, List.getElem_cons_zero, letterLift, List.take_zero,
              List.map_nil, wordPerm_nil, one_mul] at e
            simp only [↓reduceIte]
            rw [TypesNode, hn]
            simp only [e, mul_inv_cancel]
        | false =>
            have e := h 0 (by simp [decoWordAt, hw])
            simp only [decoWordAt, Bool.false_eq_true, ↓reduceIte, hw, List.reverse_cons, List.reverse_nil,
              List.nil_append, List.map_cons, List.map_nil, List.getElem_cons_zero, letterLift, List.take_zero,
              wordPerm_nil, one_mul, DecoLetter.dual] at e
            simp only [Bool.false_eq_true, ↓reduceIte]
            rw [TypesNode, hn]
            dsimp only
            rw [e, hw]
            simp only [List.map_cons, List.map_nil, wordPerm_cons, wordPerm_nil, one_mul, _root_.mul_inv_rev,
              inv_inv, mul_inv_cancel_left]
            exact hdual p.1
    | cat j k =>
        rw [hn] at hw
        simp only [DecoNode.read] at hw
        set wj : DecoWord := if j < i then P.word j else [] with hwj
        set wk : DecoWord := if k < i then P.word k else [] with hwk
        have hbefore : (decoWordBefore P i j).map lo = wj.map fun d => lo d.1 := by
          simp only [decoWordBefore, hwj]
          split_ifs <;> simp [List.map_map, Function.comp_def]
        cases b with
        | true =>
            have h' : StartsAt T lo st (wj ++ wk) u := by simpa [decoWordAt, hw] using h
            have hj := startsAt_append_left h'
            have hk := startsAt_append_right h'
            simp only [↓reduceIte]
            rw [TypesNode, hn]
            dsimp only
            refine ⟨?_, ?_⟩
            · by_cases hji : j < i
              · simp only [hji, ↓reduceDIte]
                have := ih j hji true u (by simpa [decoWordAt, hwj, hji] using hj)
                simpa [TypesPort] using this
              · simp only [hji, ↓reduceDIte]
            · by_cases hki : k < i
              · simp only [hki, ↓reduceDIte]
                rw [hbefore]
                have := ih k hki true _ (by simpa [decoWordAt, hwk, hki] using hk)
                simpa [TypesPort] using this
              · simp only [hki, ↓reduceDIte]
        | false =>
            have h' : StartsAt T lo st ((wk.reverse.map DecoLetter.dual) ++ (wj.reverse.map DecoLetter.dual)) u := by
              simpa [decoWordAt, hw, List.reverse_append, List.map_append] using h
            have hk := startsAt_append_left h'
            have hj := startsAt_append_right h'
            rw [wordPerm_decoDual T lo hmate] at hj
            simp only [Bool.false_eq_true, ↓reduceIte]
            have hperm : wordPerm T.σ (((P.word i).map Prod.fst).map lo) =
                wordPerm T.σ (wk.map fun d => lo d.1) * wordPerm T.σ (wj.map fun d => lo d.1) := by
              rw [hw, List.map_map, List.map_append, wordPerm_append]
              rfl
            rw [TypesNode, hn]
            dsimp only
            refine ⟨?_, ?_⟩
            · by_cases hji : j < i
              · simp only [hji, ↓reduceDIte]
                have := ih j hji false _ (by simpa [decoWordAt, hwj, hji] using hj)
                simp only [TypesPort, Bool.false_eq_true, ↓reduceIte] at this
                rw [hperm, _root_.mul_inv_rev, mul_assoc]
                have e : wordPerm T.σ (((P.word j).map Prod.fst).map lo) =
                    wordPerm T.σ (wj.map fun d => lo d.1) := by
                  simp [hwj, hji, List.map_map, Function.comp_def]
                rwa [e] at this
              · simp only [hji, ↓reduceDIte]
            · by_cases hki : k < i
              · simp only [hki, ↓reduceDIte]
                rw [hbefore, hperm, _root_.mul_inv_rev, ← mul_assoc, ← mul_assoc, mul_inv_cancel, one_mul]
                have := ih k hki false u (by simpa [decoWordAt, hwk, hki] using hk)
                simp only [TypesPort, Bool.false_eq_true, ↓reduceIte] at this
                have e : wordPerm T.σ (((P.word k).map Prod.fst).map lo) =
                    wordPerm T.σ (wk.map fun d => lo d.1) := by
                  simp [hwk, hki, List.map_map, Function.comp_def]
                rwa [e] at this
              · simp only [hki, ↓reduceDIte]
    | dual j =>
        rw [hn] at hw
        simp only [DecoNode.read] at hw
        cases b with
        | true =>
            simp only [↓reduceIte]
            rw [TypesNode, hn]
            dsimp only
            by_cases hji : j < i
            · simp only [hji, ↓reduceDIte]
              have := ih j hji false u (by simpa [decoWordAt, hw, hji] using h)
              simpa [TypesPort] using this
            · simp only [hji, ↓reduceDIte]
        | false =>
            simp only [Bool.false_eq_true, ↓reduceIte]
            rw [TypesNode, hn]
            dsimp only
            by_cases hji : j < i
            · simp only [hji, ↓reduceDIte]
              have hwi : P.word i = (P.word j).reverse.map DecoLetter.dual := by simp [hw, hji]
              have hperm : wordPerm T.σ (((P.word i).map Prod.fst).map lo) =
                  (wordPerm T.σ (((P.word j).map Prod.fst).map lo))⁻¹ := by
                have e := wordPerm_decoDual T lo hmate (P.word j)
                rw [hwi]
                simpa only [List.map_map, Function.comp_def] using e
              rw [hperm, inv_inv, ← mul_assoc, inv_mul_cancel, one_mul]
              have h' : StartsAt T lo st (P.word j) u := by
                have := h
                simp only [decoWordAt, Bool.false_eq_true, ↓reduceIte, hwi, decoDual_decoDual] at this
                exact this
              have := ih j hji true u (by simpa [decoWordAt] using h')
              simpa [TypesPort] using this
            · simp only [hji, ↓reduceDIte]

end Starts

end SymPlGH.Record.Direct
