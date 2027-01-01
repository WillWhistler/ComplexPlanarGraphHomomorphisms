module

public import SymPlGH.Evaluation.Odd.Record.LiftedStrandAgree
public import SymPlGH.Even.Direct.NodeStrandLinks

/-!
# The invariant of a node at the lifts with the links of its strands

Section 12 (every strand has a start; the positions along a strand are functions of one another and of its start),
Section 14, read in the labelled frame of Section 14: the nodes are read at a right lift, twisted or not.

At one right lift, two compatible readings of a node reading no input at one text tuple agree along its strands
(`LiftedLetters.agree_flowL`). So a turn slot joined to an output letter is a bijective function, depending only on the
lift and the text tuple, of the position at that letter (`slots_of_agreeL`); a turn slot joined to a text variable is a
function of the lift and the text tuple alone, a slot read by the text (`slots_of_turnsL`). The positions at two output
letters joined in the strand graph agree exactly together (`agree_row_iffL`) and are related by a bijection depending
only on the lift and the tuple (`pairPermL`); the position
at a letter joined to a text variable is a function of the lift and the tuple (`startPosL`), and two such letters are
related by the transposition of their positions (`pairMoveL`). A node whose turn slots follow its outputs at every lift
then satisfies the invariant of the elimination at the lifts with a link between the pieces of every pair of related
letters of its row and a start at every letter joined to a text variable (`nodeOKL_of_slots_links`); with all such pairs
and letters its links and starts are those of its strands (`nodeOKL_of_slots_strands`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.NativeOwner
open SymPlGH.Record.Direct (CExpr CompressedExpansion WordProgram OExpr Letter Word dualLetter PosSrc outLettersC
  LetTyped StrandLink AgreeNode PairJoined nodeLinks nodeStarts mem_joinedPairs mem_varJoined exists_perm_of_agree
  posOf_lt_sup length_inLettersC)

namespace LiftedLetters

section LinksL

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H]
  (T : LiftedLetters RT R₀.letters H) (hreaders : ∀ l a, RT.readerCount (T.lo l a) = R₀.readerCount a)
  {d : ℕ} (code : RT.Perms ↪ Fin d) (act : H → RT.Perms → RT.Perms) (inProgram outP : CExpr R₀.signature → H)
  (X : CompressedExpansion R₀.signature) (ws : WordProgram)
  (letterCup : ∀ a : Letter, OExpr R₀.signature [] [X.letterOf a, X.letterOf (dualLetter a)])
  (couponOutL : H → Fin R₀.signature.coupons → RT.Perms → TSel R₀.readerCount → TSel R₀.readerCount)
  (carries : Fin R₀.signature.coupons → Bool)
  (tabC : ℕ → (ℕ × Bool) → (ℕ × Bool) → H → List (Fin d) → TSel R₀.readerCount → Prop)
  (tabF : ℕ → (ℕ × Bool) → (ℕ × Bool) → H → List (Fin d) → TSel R₀.readerCount → TSel R₀.readerCount)
  (tabOrig : ℕ → ℕ × Bool → ℕ × Bool → List PosSrc)
  (tabSteps : ℕ → ℕ × Bool → ℕ × Bool → List (PosSrc × PosSrc)) (len : ℕ → ℕ)

/-- **The turn slots of a node expression follow its output positions at the lifts** (Lemma 14.34 in the labelled
frame): the expression reads no input; at every right lift and every tuple compatible at the lift whose reader
variables are slots of their letters its carried output at the lift carries the letters of `outWord`, and every turn
slot is a bijective function, depending only on the lift and the text tuple, of the position at one output letter, or
(the slots `fix`, read by the text: the slots of an internal circle or of a decoder cap) a function of the lift and the
text tuple alone. -/
def SlotsFollowOutputsL (c : CExpr R₀.signature) (outWord : Word) : Prop :=
  inLen ws c = 0 ∧ ∃ (fix : ℕ → Bool) (src : ℕ → ℕ) (sm : H → List (Fin d) → ℕ → ℕ ≃ ℕ)
    (fv : H → List (Fin d) → ℕ → ℕ),
    (∀ k < nTurns X ws letterCup c, fix k = false → src k < outWord.length) ∧
    ∀ (ρ : H) (y t : List (Fin d)), t.length = nTurns X ws letterCup c → ReadsRange c y →
      T.StrandCompatibleCL hreaders code act inProgram outP X ws letterCup couponOutL carries tabC tabF ρ c y t [] →
      TSel.letters (T.flowCL hreaders code act inProgram outP X ws letterCup couponOutL tabF ρ c y t []) =
          outWord.map X.letterOf ∧
        ∀ k < t.length, slotVal t k = if fix k then fv ρ y k else sm ρ y k
          (R₀.posOf (T.flowCL hreaders code act inProgram outP X ws letterCup couponOutL tabF ρ c y t []) (src k))

/-- **A compatible reading of a node at a right lift** at the text tuple `y`: a turn tuple of the length of its turn
slots, reader values in range, and compatibility at the lift. -/
def GoodReadingL (ρ : H) (c : CExpr R₀.signature) (y t : List (Fin d)) : Prop :=
  t.length = nTurns X ws letterCup c ∧ ReadsRange c y ∧
    T.StrandCompatibleCL hreaders code act inProgram outP X ws letterCup couponOutL carries tabC tabF ρ c y t []

open Classical in
/-- **The position at a letter as a function of the lift and the text tuple**: its position at a compatible reading at
the lift and the tuple (at no compatible reading, `0`). -/
def startPosL (ρ : H) (c : CExpr R₀.signature) (y : List (Fin d)) (j : ℕ) : ℕ :=
  if h : ∃ t, T.GoodReadingL hreaders code act inProgram outP X ws letterCup couponOutL carries tabC tabF ρ c y t then
    R₀.posOf (T.flowCL hreaders code act inProgram outP X ws letterCup couponOutL tabF ρ c y h.choose []) j
  else 0

variable {T hreaders code act inProgram outP X ws letterCup couponOutL carries tabC tabF tabOrig tabSteps}

/-- **A compatible reading at a lift of a node reading no input satisfies the hypotheses of `agree_flowL`**, with the
values of its own text tuple at the occurrences. -/
theorem flowHypsL_self (ρ : H) (c : CExpr R₀.signature) (hin : inLen ws c = 0) {y t : List (Fin d)}
    (hR : ReadsRange c y) (ht : t.length = nTurns X ws letterCup c)
    (hc : T.StrandCompatibleCL hreaders code act inProgram outP X ws letterCup couponOutL carries tabC tabF ρ c y t []) :
    T.FlowHypsL hreaders code act inProgram outP X ws letterCup couponOutL carries tabC tabF
      (fun i => (y[i]?).getD (code 1)) ρ c 0 0 y t [] := by
  have ey : (y.drop 0).take (nVars c) = y := by rw [List.drop_zero, List.take_of_length_le (le_of_eq hR.1)]
  have et : (t.drop 0).take (nTurns X ws letterCup c) = t := by
    rw [List.drop_zero, List.take_of_length_le (le_of_eq ht)]
  refine ⟨?_, by rw [hR.1]; omega, fun i a h => by rw [Nat.zero_add]; exact hR.2 i a h, fun i h => ?_, by omega,
    by rw [ey, et]; exact hc⟩
  · have h0 := length_inLettersC X ws c
    rw [hin] at h0
    rw [List.eq_nil_of_length_eq_zero h0]
    rfl
  · have hi : 0 + i < y.length := by rw [hR.1, Nat.zero_add]; exact (List.getElem?_eq_some_iff.mp h).1
    show y[0 + i]? = some ((y[0 + i]?).getD (code 1))
    rw [List.getElem?_eq_getElem hi]
    rfl

/-- **Turn slots that agree with output positions follow the outputs at the lifts** (Lemma 14.34): a node reading
no input, carrying the letters of `outWord` at every lift, whose turn slot `i` agrees at two compatible readings at
one
lift and one text tuple exactly where the position at its output letter `src i` does, or (the slots `fix`) agrees at
any two of them. At a fixed lift and text tuple the slot is an injective function of
the position, extended to a bijection of `ℕ`, or a function of the lift and the tuple. -/
theorem slots_of_agreeL (c : CExpr R₀.signature) (outWord : Word) (hin : inLen ws c = 0)
    (hletters : ∀ ρ y t,
      T.GoodReadingL hreaders code act inProgram outP X ws letterCup couponOutL carries tabC tabF ρ c y t →
      TSel.letters (T.flowCL hreaders code act inProgram outP X ws letterCup couponOutL tabF ρ c y t []) =
        outWord.map X.letterOf)
    (fix : ℕ → Bool) (src : ℕ → ℕ) (hsrc : ∀ i < nTurns X ws letterCup c, fix i = false → src i < outWord.length)
    (hag : ∀ ρ y t t',
      T.GoodReadingL hreaders code act inProgram outP X ws letterCup couponOutL carries tabC tabF ρ c y t →
      T.GoodReadingL hreaders code act inProgram outP X ws letterCup couponOutL carries tabC tabF ρ c y t' →
      ∀ i < nTurns X ws letterCup c, fix i = false →
        (R₀.posOf (T.flowCL hreaders code act inProgram outP X ws letterCup couponOutL tabF ρ c y t []) (src i) =
          R₀.posOf (T.flowCL hreaders code act inProgram outP X ws letterCup couponOutL tabF ρ c y t' []) (src i) ↔
            slotVal t i = slotVal t' i))
    (hfix : ∀ ρ y t t',
      T.GoodReadingL hreaders code act inProgram outP X ws letterCup couponOutL carries tabC tabF ρ c y t →
      T.GoodReadingL hreaders code act inProgram outP X ws letterCup couponOutL carries tabC tabF ρ c y t' →
      ∀ i < nTurns X ws letterCup c, fix i = true → slotVal t i = slotVal t' i) :
    T.SlotsFollowOutputsL hreaders code act inProgram outP X ws letterCup couponOutL carries tabC tabF c outWord := by
  classical
  have key : ∀ (ρ : H) (y : List (Fin d)) (i : ℕ), i < nTurns X ws letterCup c → fix i = false → ∃ e : ℕ ≃ ℕ,
      ∀ t, T.GoodReadingL hreaders code act inProgram outP X ws letterCup couponOutL carries tabC tabF ρ c y t →
        slotVal t i =
          e (R₀.posOf (T.flowCL hreaders code act inProgram outP X ws letterCup couponOutL tabF ρ c y t []) (src i)) :=
    fun ρ y i hi hf => exists_perm_of_agree
      (fun t => T.GoodReadingL hreaders code act inProgram outP X ws letterCup couponOutL carries tabC tabF ρ c y t)
      (fun t => R₀.posOf (T.flowCL hreaders code act inProgram outP X ws letterCup couponOutL tabF ρ c y t []) (src i))
      (fun t => slotVal t i)
      ((Set.finite_Iio (Finset.univ.sup R₀.readerCount + 1)).subset fun x hx => by
        obtain ⟨t, -, rfl⟩ := hx
        exact posOf_lt_sup _ _)
      fun t t' ht ht' => hag ρ y t t' ht ht' i hi hf
  choose! sm hsm using key
  refine ⟨hin, fix, src, sm, fun ρ y i => if h : ∃ t, T.GoodReadingL hreaders code act inProgram outP X ws letterCup
      couponOutL carries tabC tabF ρ c y t then slotVal h.choose i else 0,
    hsrc, fun ρ y t ht hR hc => ⟨hletters ρ y t ⟨ht, hR, hc⟩, fun k hk => ?_⟩⟩
  have hg : T.GoodReadingL hreaders code act inProgram outP X ws letterCup couponOutL carries tabC tabF ρ c y t :=
    ⟨ht, hR, hc⟩
  cases hfk : fix k
  · simp only [Bool.false_eq_true, ↓reduceIte]
    exact hsm ρ y k (ht ▸ hk) hfk t hg
  · have hex : ∃ t, T.GoodReadingL hreaders code act inProgram outP X ws letterCup couponOutL carries tabC tabF ρ c y t :=
      ⟨t, hg⟩
    simp only [↓reduceIte, dite_eq_left hex]
    exact hfix ρ y t _ hg hex.choose_spec k (ht ▸ hk) hfk

/-- **The turn slots of a node joined to its outputs or to text variables follow its outputs at the lifts**
(Lemma 14.34): a node reading no input, carrying the letters of `outWord`, typed by letters, whose tables satisfy
their links at every lift, whose every turn slot `i` is joined in the strand graph to the output letter `src i`, or to
a text variable while `src i` is, or to a text variable alone (a slot read by the text). -/
theorem slots_of_turnsL (couponLettersL : ∀ (ρ : H) k (g : RT.Perms) (tu : TSel R₀.readerCount),
      tu.letters = R₀.signature.input k → (couponOutL ρ k g tu).letters = R₀.signature.output k)
    (c : CExpr R₀.signature) (outWord : Word) (hin : inLen ws c = 0)
    (hout : outLettersC X ws c = outWord.map X.letterOf) (htyp : LetTyped X ws c)
    (htabs : TablesOKL X ws letterCup tabC tabF tabOrig tabSteps c)
    (src : ℕ → ℕ)
    (hlink : ∀ i < nTurns X ws letterCup c,
      (src i < outWord.length ∧
        (Relation.EqvGen (StrandLink X ws letterCup carries tabOrig tabSteps c) (.inl (.turn i)) (.inr (src i)) ∨
          (∃ v, Relation.EqvGen (StrandLink X ws letterCup carries tabOrig tabSteps c) (.inl (.turn i))
            (.inl (.var v))) ∧
          ∃ v, Relation.EqvGen (StrandLink X ws letterCup carries tabOrig tabSteps c) (.inr (src i)) (.inl (.var v)))) ∨
      ∃ v, Relation.EqvGen (StrandLink X ws letterCup carries tabOrig tabSteps c) (.inl (.turn i)) (.inl (.var v))) :
    T.SlotsFollowOutputsL hreaders code act inProgram outP X ws letterCup couponOutL carries tabC tabF c outWord := by
  classical
  let J : ℕ → Prop := fun i => src i < outWord.length ∧
    (Relation.EqvGen (StrandLink X ws letterCup carries tabOrig tabSteps c) (.inl (.turn i)) (.inr (src i)) ∨
      (∃ v, Relation.EqvGen (StrandLink X ws letterCup carries tabOrig tabSteps c) (.inl (.turn i)) (.inl (.var v))) ∧
      ∃ v, Relation.EqvGen (StrandLink X ws letterCup carries tabOrig tabSteps c) (.inr (src i)) (.inl (.var v)))
  have hJ : ∀ i, (!decide (J i)) = false → J i := fun i h => by simpa using h
  have hnJ : ∀ i, (!decide (J i)) = true → ¬ J i := fun i h => by simpa using h
  refine slots_of_agreeL c outWord hin (fun ρ y t ⟨ht, hR, hc⟩ => ?_) (fun i => !decide (J i)) src
    (fun i _ hf => (hJ i hf).1)
    (fun ρ y t t' ⟨ht, hR, hc⟩ ⟨ht', _, hc'⟩ i hi hf => ?_) (fun ρ y t t' ⟨ht, hR, hc⟩ ⟨ht', _, hc'⟩ i hi hf => ?_)
  · have h1 := (agree_flowL couponLettersL y t y t c ρ 0 0 [] [] htyp htabs
      (flowHypsL_self ρ c hin hR ht hc) (flowHypsL_self ρ c hin hR ht hc)).1
    rw [List.drop_zero, List.take_of_length_le (le_of_eq hR.1), List.drop_zero,
      List.take_of_length_le (le_of_eq ht), hout] at h1
    exact h1
  · have HA := agree_flowL couponLettersL y t y t' c ρ 0 0 [] [] htyp htabs
      (flowHypsL_self ρ c hin hR ht hc) (flowHypsL_self ρ c hin hR ht' hc')
    have ey : (y.drop 0).take (nVars c) = y := by rw [List.drop_zero, List.take_of_length_le (le_of_eq hR.1)]
    have et : (t.drop 0).take (nTurns X ws letterCup c) = t := by
      rw [List.drop_zero, List.take_of_length_le (le_of_eq ht)]
    have et' : (t'.drop 0).take (nTurns X ws letterCup c) = t' := by
      rw [List.drop_zero, List.take_of_length_le (le_of_eq ht')]
    rcases (hJ i hf).2 with hl | ⟨⟨v, hv⟩, ⟨v', hv'⟩⟩
    · have h := agreeNodeL_eqvGen ρ c HA hl
      simp only [AgreeNode, PosSrc.Agree, PosSrc.val, ne_eq, reduceCtorEq, not_false_eq_true, true_and] at h
      rw [ey, et, et'] at h
      exact h.symm
    · have h₁ := (agreeNodeL_eqvGen ρ c HA hv).mpr ⟨by simp, rfl⟩
      have h₂ := (agreeNodeL_eqvGen ρ c HA hv').mpr ⟨by simp, rfl⟩
      simp only [AgreeNode, PosSrc.Agree, PosSrc.val, ne_eq, reduceCtorEq, not_false_eq_true, true_and] at h₁ h₂
      rw [ey, et, et'] at h₂
      exact ⟨fun _ => h₁, fun _ => h₂⟩
  · have HA := agree_flowL couponLettersL y t y t' c ρ 0 0 [] [] htyp htabs
      (flowHypsL_self ρ c hin hR ht hc) (flowHypsL_self ρ c hin hR ht' hc')
    obtain ⟨v, hv⟩ := (hlink i hi).resolve_left (hnJ i hf)
    have hag : PosSrc.Agree y t ([] : TSel R₀.readerCount) y t' [] (.turn i) :=
      (agreeNodeL_eqvGen ρ c HA hv).mpr ⟨by simp, rfl⟩
    exact hag.2

/-- **Two output letters on one strand agree together at a lift** (Lemma 14.34): at two compatible readings at one lift
of a node reading no input at one text tuple, typed by letters and satisfying the links of its tables, the positions at
two output letters joined in the strand graph agree exactly together. -/
theorem agree_row_iffL (couponLettersL : ∀ (ρ : H) k (g : RT.Perms) (tu : TSel R₀.readerCount),
      tu.letters = R₀.signature.input k → (couponOutL ρ k g tu).letters = R₀.signature.output k)
    (ρ : H) (c : CExpr R₀.signature) (hin : inLen ws c = 0) (htyp : LetTyped X ws c)
    (htabs : TablesOKL X ws letterCup tabC tabF tabOrig tabSteps c) {y t t' : List (Fin d)}
    (h : T.GoodReadingL hreaders code act inProgram outP X ws letterCup couponOutL carries tabC tabF ρ c y t)
    (h' : T.GoodReadingL hreaders code act inProgram outP X ws letterCup couponOutL carries tabC tabF ρ c y t') {j j' : ℕ}
    (hj : Relation.EqvGen (StrandLink X ws letterCup carries tabOrig tabSteps c) (.inr j) (.inr j')) :
    R₀.posOf (T.flowCL hreaders code act inProgram outP X ws letterCup couponOutL tabF ρ c y t []) j =
        R₀.posOf (T.flowCL hreaders code act inProgram outP X ws letterCup couponOutL tabF ρ c y t' []) j ↔
      R₀.posOf (T.flowCL hreaders code act inProgram outP X ws letterCup couponOutL tabF ρ c y t []) j' =
        R₀.posOf (T.flowCL hreaders code act inProgram outP X ws letterCup couponOutL tabF ρ c y t' []) j' := by
  obtain ⟨ht, hR, hc⟩ := h
  obtain ⟨ht', _, hc'⟩ := h'
  have HA := agree_flowL couponLettersL y t y t' c ρ 0 0 [] [] htyp htabs (flowHypsL_self ρ c hin hR ht hc)
    (flowHypsL_self ρ c hin hR ht' hc')
  have ey : (y.drop 0).take (nVars c) = y := by rw [List.drop_zero, List.take_of_length_le (le_of_eq hR.1)]
  have et : (t.drop 0).take (nTurns X ws letterCup c) = t := by
    rw [List.drop_zero, List.take_of_length_le (le_of_eq ht)]
  have et' : (t'.drop 0).take (nTurns X ws letterCup c) = t' := by
    rw [List.drop_zero, List.take_of_length_le (le_of_eq ht')]
  have hag := agreeNodeL_eqvGen ρ c HA hj
  simp only [AgreeNode] at hag
  rw [ey, et, et'] at hag
  exact hag

/-- **The position at a letter joined to a text variable is fixed by the lift and the text tuple** (Lemma 14.34): at two
compatible readings at one lift of a node reading no input at one text tuple, typed by letters and satisfying the links
of its tables, the positions at an output letter joined to a text variable in the strand graph are equal. -/
theorem pos_eq_of_varJoinedL (couponLettersL : ∀ (ρ : H) k (g : RT.Perms) (tu : TSel R₀.readerCount),
      tu.letters = R₀.signature.input k → (couponOutL ρ k g tu).letters = R₀.signature.output k)
    (ρ : H) (c : CExpr R₀.signature) (hin : inLen ws c = 0) (htyp : LetTyped X ws c)
    (htabs : TablesOKL X ws letterCup tabC tabF tabOrig tabSteps c) {y t t' : List (Fin d)}
    (h : T.GoodReadingL hreaders code act inProgram outP X ws letterCup couponOutL carries tabC tabF ρ c y t)
    (h' : T.GoodReadingL hreaders code act inProgram outP X ws letterCup couponOutL carries tabC tabF ρ c y t') {j v : ℕ}
    (hj : Relation.EqvGen (StrandLink X ws letterCup carries tabOrig tabSteps c) (.inr j) (.inl (.var v))) :
    R₀.posOf (T.flowCL hreaders code act inProgram outP X ws letterCup couponOutL tabF ρ c y t []) j =
      R₀.posOf (T.flowCL hreaders code act inProgram outP X ws letterCup couponOutL tabF ρ c y t' []) j := by
  obtain ⟨ht, hR, hc⟩ := h
  obtain ⟨ht', _, hc'⟩ := h'
  have HA := agree_flowL couponLettersL y t y t' c ρ 0 0 [] [] htyp htabs (flowHypsL_self ρ c hin hR ht hc)
    (flowHypsL_self ρ c hin hR ht' hc')
  have ey : (y.drop 0).take (nVars c) = y := by rw [List.drop_zero, List.take_of_length_le (le_of_eq hR.1)]
  have et : (t.drop 0).take (nTurns X ws letterCup c) = t := by
    rw [List.drop_zero, List.take_of_length_le (le_of_eq ht)]
  have et' : (t'.drop 0).take (nTurns X ws letterCup c) = t' := by
    rw [List.drop_zero, List.take_of_length_le (le_of_eq ht')]
  have hag := agreeNodeL_eqvGen ρ c HA hj
  simp only [AgreeNode] at hag
  rw [ey, et, et'] at hag
  exact hag.mpr ⟨by simp, rfl⟩

/-- For a good reading, the carried position of a strand linked to a variable is its start position. -/
theorem startPosL_spec (couponLettersL : ∀ (ρ : H) k (g : RT.Perms) (tu : TSel R₀.readerCount),
      tu.letters = R₀.signature.input k → (couponOutL ρ k g tu).letters = R₀.signature.output k)
    (ρ : H) (c : CExpr R₀.signature) (hin : inLen ws c = 0) (htyp : LetTyped X ws c)
    (htabs : TablesOKL X ws letterCup tabC tabF tabOrig tabSteps c) {y t : List (Fin d)}
    (h : T.GoodReadingL hreaders code act inProgram outP X ws letterCup couponOutL carries tabC tabF ρ c y t) {j v : ℕ}
    (hj : Relation.EqvGen (StrandLink X ws letterCup carries tabOrig tabSteps c) (.inr j) (.inl (.var v))) :
    R₀.posOf (T.flowCL hreaders code act inProgram outP X ws letterCup couponOutL tabF ρ c y t []) j =
      T.startPosL hreaders code act inProgram outP X ws letterCup couponOutL carries tabC tabF ρ c y j := by
  have hex : ∃ t, T.GoodReadingL hreaders code act inProgram outP X ws letterCup couponOutL carries tabC tabF ρ c y t :=
    ⟨t, h⟩
  unfold startPosL
  rw [dite_eq_left hex]
  exact pos_eq_of_varJoinedL couponLettersL ρ c hin htyp htabs h hex.choose_spec hj

/-- The positions at two letters joined in the strand graph are related by a bijection over the compatible readings
at a lift and a text tuple. -/
theorem exists_pairPermL (couponLettersL : ∀ (ρ : H) k (g : RT.Perms) (tu : TSel R₀.readerCount),
      tu.letters = R₀.signature.input k → (couponOutL ρ k g tu).letters = R₀.signature.output k)
    (c : CExpr R₀.signature) (hin : inLen ws c = 0) (htyp : LetTyped X ws c)
    (htabs : TablesOKL X ws letterCup tabC tabF tabOrig tabSteps c) (ρ : H) (y : List (Fin d)) {j j' : ℕ}
    (hj : Relation.EqvGen (StrandLink X ws letterCup carries tabOrig tabSteps c) (.inr j) (.inr j')) :
    ∃ e : ℕ ≃ ℕ, ∀ t,
      T.GoodReadingL hreaders code act inProgram outP X ws letterCup couponOutL carries tabC tabF ρ c y t →
      R₀.posOf (T.flowCL hreaders code act inProgram outP X ws letterCup couponOutL tabF ρ c y t []) j' =
        e (R₀.posOf (T.flowCL hreaders code act inProgram outP X ws letterCup couponOutL tabF ρ c y t []) j) :=
  exists_perm_of_agree
    (fun t => T.GoodReadingL hreaders code act inProgram outP X ws letterCup couponOutL carries tabC tabF ρ c y t)
    (fun t => R₀.posOf (T.flowCL hreaders code act inProgram outP X ws letterCup couponOutL tabF ρ c y t []) j)
    (fun t => R₀.posOf (T.flowCL hreaders code act inProgram outP X ws letterCup couponOutL tabF ρ c y t []) j')
    ((Set.finite_Iio (Finset.univ.sup R₀.readerCount + 1)).subset fun x hx => by
      obtain ⟨t, -, rfl⟩ := hx
      exact posOf_lt_sup _ _)
    fun _ _ ht ht' => agree_row_iffL couponLettersL ρ c hin htyp htabs ht ht' hj

variable (T hreaders code act inProgram outP X ws letterCup couponOutL carries tabC tabF tabOrig tabSteps)

open Classical in
/-- The joined pairs as moves at a lift and a text tuple: the bijection carrying the position at the first letter to
the position at the second over the compatible readings (the identity off the joined pairs). -/
def pairPermL (couponLettersL : ∀ (ρ : H) k (g : RT.Perms) (tu : TSel R₀.readerCount),
      tu.letters = R₀.signature.input k → (couponOutL ρ k g tu).letters = R₀.signature.output k)
    (c : CExpr R₀.signature) (hin : inLen ws c = 0) (htyp : LetTyped X ws c)
    (htabs : TablesOKL X ws letterCup tabC tabF tabOrig tabSteps c) (ρ : H) (y : List (Fin d)) (pr : ℕ × ℕ) :
    ℕ ≃ ℕ :=
  if hpr : Relation.EqvGen (StrandLink X ws letterCup carries tabOrig tabSteps c) (.inr pr.1) (.inr pr.2) then
    (exists_pairPermL (T := T) (hreaders := hreaders) (code := code) (act := act) (inProgram := inProgram) (outP := outP)
      couponLettersL c hin htyp htabs ρ y hpr).choose
  else Equiv.refl ℕ

open Classical in
/-- **The move between two related letters** at a lift and a text tuple: the bijection of their positions over the
compatible readings when they are joined (`pairPermL`), otherwise the transposition of their positions as functions of
the lift and the tuple (`startPosL`). -/
def pairMoveL (couponLettersL : ∀ (ρ : H) k (g : RT.Perms) (tu : TSel R₀.readerCount),
      tu.letters = R₀.signature.input k → (couponOutL ρ k g tu).letters = R₀.signature.output k)
    (c : CExpr R₀.signature) (hin : inLen ws c = 0) (htyp : LetTyped X ws c)
    (htabs : TablesOKL X ws letterCup tabC tabF tabOrig tabSteps c) (ρ : H) (y : List (Fin d)) (pr : ℕ × ℕ) :
    ℕ ≃ ℕ :=
  if Relation.EqvGen (StrandLink X ws letterCup carries tabOrig tabSteps c) (.inr pr.1) (.inr pr.2) then
    T.pairPermL hreaders code act inProgram outP X ws letterCup couponOutL carries tabC tabF tabOrig tabSteps couponLettersL
      c hin htyp htabs ρ y pr
  else Equiv.swap (T.startPosL hreaders code act inProgram outP X ws letterCup couponOutL carries tabC tabF ρ c y pr.1)
    (T.startPosL hreaders code act inProgram outP X ws letterCup couponOutL carries tabC tabF ρ c y pr.2)

variable {T hreaders code act inProgram outP X ws letterCup couponOutL carries tabC tabF tabOrig tabSteps}

/-- For a good reading, the carried position at the second end of a linked pair is the pair permutation applied to the
position at the first end. -/
theorem pairPermL_spec (couponLettersL : ∀ (ρ : H) k (g : RT.Perms) (tu : TSel R₀.readerCount),
      tu.letters = R₀.signature.input k → (couponOutL ρ k g tu).letters = R₀.signature.output k)
    (c : CExpr R₀.signature) (hin : inLen ws c = 0) (htyp : LetTyped X ws c)
    (htabs : TablesOKL X ws letterCup tabC tabF tabOrig tabSteps c) (ρ : H) {y t : List (Fin d)}
    (ht : T.GoodReadingL hreaders code act inProgram outP X ws letterCup couponOutL carries tabC tabF ρ c y t)
    {pr : ℕ × ℕ}
    (hpr : Relation.EqvGen (StrandLink X ws letterCup carries tabOrig tabSteps c) (.inr pr.1) (.inr pr.2)) :
    R₀.posOf (T.flowCL hreaders code act inProgram outP X ws letterCup couponOutL tabF ρ c y t []) pr.2 =
      T.pairPermL hreaders code act inProgram outP X ws letterCup couponOutL carries tabC tabF tabOrig tabSteps
        couponLettersL c hin htyp htabs ρ y pr
        (R₀.posOf (T.flowCL hreaders code act inProgram outP X ws letterCup couponOutL tabF ρ c y t []) pr.1) := by
  unfold pairPermL
  rw [dite_eq_left hpr]
  exact (exists_pairPermL couponLettersL c hin htyp htabs ρ y hpr).choose_spec t ht

/-- For a good reading, the carried position at the second end of a joined pair is the pair move applied to the
position at the first end. -/
theorem pairMoveL_spec (couponLettersL : ∀ (ρ : H) k (g : RT.Perms) (tu : TSel R₀.readerCount),
      tu.letters = R₀.signature.input k → (couponOutL ρ k g tu).letters = R₀.signature.output k)
    (c : CExpr R₀.signature) (hin : inLen ws c = 0) (htyp : LetTyped X ws c)
    (htabs : TablesOKL X ws letterCup tabC tabF tabOrig tabSteps c) (ρ : H) {y t : List (Fin d)}
    (ht : T.GoodReadingL hreaders code act inProgram outP X ws letterCup couponOutL carries tabC tabF ρ c y t)
    {pr : ℕ × ℕ} (hpr : PairJoined (StrandLink X ws letterCup carries tabOrig tabSteps c) pr.1 pr.2) :
    R₀.posOf (T.flowCL hreaders code act inProgram outP X ws letterCup couponOutL tabF ρ c y t []) pr.2 =
      T.pairMoveL hreaders code act inProgram outP X ws letterCup couponOutL carries tabC tabF tabOrig tabSteps
        couponLettersL c hin htyp htabs ρ y pr
        (R₀.posOf (T.flowCL hreaders code act inProgram outP X ws letterCup couponOutL tabF ρ c y t []) pr.1) := by
  unfold pairMoveL
  by_cases hj : Relation.EqvGen (StrandLink X ws letterCup carries tabOrig tabSteps c) (.inr pr.1) (.inr pr.2)
  · simp only [hj, ↓reduceIte]
    exact pairPermL_spec couponLettersL c hin htyp htabs ρ ht hj
  · simp only [hj, ↓reduceIte]
    obtain ⟨⟨v, hv⟩, ⟨v', hv'⟩⟩ := hpr.resolve_left hj
    rw [startPosL_spec couponLettersL ρ c hin htyp htabs ht hv,
      startPosL_spec couponLettersL ρ c hin htyp htabs ht hv', Equiv.swap_apply_left]

/-- **The start of the slots read by the text** at a row: the piece of the side of its first port at the length of its
ribbon, off the pieces of the row. -/
def fixStarts (len : ℕ → ℕ) : List (ℕ × Bool) → List (Bool × ℕ × ℕ)
  | [] => []
  | q :: _ => [(q.2, q.1, len q.1)]

/-- The start of the slots read by the text lies off the pieces of the row (`pieceOf_ne_of_le`). -/
theorem not_pieceOf_of_mem_fixStarts (len : ℕ → ℕ) {row : List (ℕ × Bool)} {s : Bool × ℕ × ℕ}
    (hs : s ∈ fixStarts len row) : ¬ ∃ j, j < rowLen len row ∧ pieceOf len row j = s := by
  rintro ⟨j, hj, he⟩
  cases row with
  | nil => simp [fixStarts] at hs
  | cons q row =>
      simp only [fixStarts, List.mem_singleton] at hs
      exact pieceOf_ne_of_le len (q :: row) (q := s) (by rw [hs]) hj he

/-- **A node whose turn slots follow its output positions at the lifts satisfies the invariant at the lifts with the
links of its strands** (Lemma 14.34): with the sides of its ports, a link between the pieces of every listed pair of
related output letters, moved at each lift by `pairMoveL`, a start at the piece of every listed letter joined to a
text variable, valued at each lift by its position as a function of the tuple (`startPosL`), and the start of the slots
read by the text (`fixStarts`), valued `0`, from which each such slot is read by a transposition. -/
theorem nodeOKL_of_slots_links (couponLettersL : ∀ (ρ : H) k (g : RT.Perms) (tu : TSel R₀.readerCount),
      tu.letters = R₀.signature.input k → (couponOutL ρ k g tu).letters = R₀.signature.output k)
    (row : List (ℕ × Bool)) (nd : row.Nodup) (c : CExpr R₀.signature) (outWord : Word)
    (hlen : outWord.length = rowLen len row) (htyp : LetTyped X ws c)
    (htabs : TablesOKL X ws letterCup tabC tabF tabOrig tabSteps c)
    (h : T.SlotsFollowOutputsL hreaders code act inProgram outP X ws letterCup couponOutL carries tabC tabF c outWord)
    (hrow0 : nTurns X ws letterCup c = 0 ∨ row ≠ []) (pairs : List (ℕ × ℕ))
    (hpairs : ∀ pr ∈ pairs, pr.1 < rowLen len row ∧ pr.2 < rowLen len row ∧
      PairJoined (StrandLink X ws letterCup carries tabOrig tabSteps c) pr.1 pr.2)
    (sts : List ℕ) (hsts : ∀ j ∈ sts, j < rowLen len row ∧
      ∃ v, Relation.EqvGen (StrandLink X ws letterCup carries tabOrig tabSteps c) (.inr j) (.inl (.var v))) :
    T.NodeOKL hreaders code act inProgram outP X ws letterCup couponOutL carries tabC tabF len (row.map fun q => (q.2, q.1))
      (pairs.map fun pr => (pieceOf len row pr.1, pieceOf len row pr.2))
      (sts.map (pieceOf len row) ++ fixStarts len row) (row, c) := by
  classical
  have hin : inLen ws c = 0 := h.1
  obtain ⟨_, fix, src, sm, fv, hsrc, HS⟩ := h
  have hrow : ∀ k < nTurns X ws letterCup c, fix k = true → ∃ q rest, row = q :: rest := fun k hk _ => by
    cases row with
    | nil => exact absurd (hrow0.resolve_right (fun h => h rfl)) (by omega)
    | cons q rest => exact ⟨q, rest, rfl⟩
  let fp : Bool × ℕ × ℕ := ((row.headD (0, false)).2, (row.headD (0, false)).1, len (row.headD (0, false)).1)
  have hfp : ∀ q rest, row = q :: rest → fp ∈ fixStarts len row ∧ (fp.1, fp.2.1) ∈ row.map fun q => (q.2, q.1) :=
    fun q rest e => by subst e; simp [fp, fixStarts]
  let D : H → NodeData d := fun ρ =>
    { nd := fun k => if fix k then fp else pieceOf len row (src k)
      sm := fun y k => if fix k then Equiv.swap 0 (fv ρ y k) else sm ρ y k
      pm := fun _ _ => Equiv.refl ℕ
      links := pairs.map fun pr => (pieceOf len row pr.1, pieceOf len row pr.2)
      mv := fun y p q => if hq : ∃ pr ∈ pairs, pieceOf len row pr.1 = p ∧ pieceOf len row pr.2 = q then
        T.pairMoveL hreaders code act inProgram outP X ws letterCup couponOutL carries tabC tabF tabOrig tabSteps
          couponLettersL c hin htyp htabs ρ y hq.choose else Equiv.refl ℕ
      starts := sts.map (pieceOf len row) ++ fixStarts len row
      startVal := fun y s => if hs : ∃ j, j < rowLen len row ∧ pieceOf len row j = s then
        T.startPosL hreaders code act inProgram outP X ws letterCup couponOutL carries tabC tabF ρ c y
          (Classical.choose hs) else 0 }
  have hsides : ∀ s ∈ fixStarts len row, sideOf s ∈ row.map fun q => (q.2, q.1) := by
    intro s hs
    cases row with
    | nil => simp [fixStarts] at hs
    | cons q rest =>
        simp only [fixStarts, List.mem_singleton] at hs
        subst hs
        simp [sideOf]
  refine ⟨D, fun _ => rfl, fun _ => rfl, ⟨hin, fun ρ y t ht hrg hc => ?_⟩,
    fun _ => ⟨fun q hq => List.mem_map_of_mem hq, fun k hk => ?_, fun pq hpq => ?_, fun s hs => ?_⟩,
    fun _ k hk => ?_⟩
  rotate_left
  · show sideOf (if fix k then fp else pieceOf len row (src k)) ∈ _
    cases hfk : fix k
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact sideOf_pieceOf_mem len (fun q hq => List.mem_map_of_mem hq) (by rw [← hlen]; exact hsrc k hk hfk)
    · obtain ⟨q, rest, e⟩ := hrow k hk hfk
      simp only [↓reduceIte]
      exact (hfp q rest e).2
  · obtain ⟨pr, hpr, rfl⟩ := List.mem_map.mp hpq
    obtain ⟨h1, h2, -⟩ := hpairs pr hpr
    exact ⟨sideOf_pieceOf_mem len (fun q hq => List.mem_map_of_mem hq) h1,
      sideOf_pieceOf_mem len (fun q hq => List.mem_map_of_mem hq) h2⟩
  · rcases List.mem_append.mp hs with hs | hs
    · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hs
      exact sideOf_pieceOf_mem len (fun q hq => List.mem_map_of_mem hq) (hsts j hj).1
    · exact hsides s hs
  · show (if fix k then fp else pieceOf len row (src k)).2.2 < len (if fix k then fp else pieceOf len row (src k)).2.1 ∨
      (if fix k then fp else pieceOf len row (src k)) ∈ sts.map (pieceOf len row) ++ fixStarts len row
    cases hfk : fix k
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact Or.inl (pieceOf_pos_lt len row (src k) (by rw [← hlen]; exact hsrc k hk hfk))
    · obtain ⟨q, rest, e⟩ := hrow k hk hfk
      simp only [↓reduceIte]
      exact Or.inr (List.mem_append_right _ (hfp q rest e).1)
  obtain ⟨hl, hs⟩ := HS ρ y t ht hrg hc
  set F := T.flowCL hreaders code act inProgram outP X ws letterCup couponOutL tabF ρ c y t [] with hF
  have hFlen : F.length = rowLen len row := by
    rw [← hlen, ← List.length_map (f := X.letterOf), ← hl]
    simp [TSel.letters]
  let val : Bool × ℕ × ℕ → ℕ := fun q =>
    if hq : ∃ j, j < rowLen len row ∧ pieceOf len row j = q then R₀.posOf F (Classical.choose hq) else 0
  have hval : ∀ j < rowLen len row, val (pieceOf len row j) = R₀.posOf F j := by
    intro j hj
    have hq : ∃ j', j' < rowLen len row ∧ pieceOf len row j' = pieceOf len row j := ⟨j, hj, rfl⟩
    have spec := Classical.choose_spec hq
    have e : val (pieceOf len row j) = R₀.posOf F (Classical.choose hq) := dite_eq_left_of_eq_true (eq_true hq)
    rw [e, pieceOf_injective len row nd spec.1 hj spec.2]
  have hval0 : ∀ s ∈ fixStarts len row, val s = 0 := fun s hs =>
    dite_eq_right (not_pieceOf_of_mem_fixStarts len hs)
  refine ⟨hFlen, val, fun j hj => (hval j hj).symm, fun k hk => ?_, fun pq hpq => ?_, fun s hs' => ?_⟩
  · show slotVal t k = (if fix k then Equiv.swap 0 (fv ρ y k) else sm ρ y k)
      (val (if fix k then fp else pieceOf len row (src k)))
    have hk' := hs k hk
    cases hfk : fix k
    · simp only [hfk, Bool.false_eq_true, ↓reduceIte] at hk' ⊢
      rw [hval _ (by rw [← hlen]; exact hsrc k (ht ▸ hk) hfk)]
      exact hk'
    · simp only [hfk, ↓reduceIte] at hk' ⊢
      obtain ⟨q, rest, e⟩ := hrow k (ht ▸ hk) hfk
      rw [hval0 fp (hfp q rest e).1, Equiv.swap_apply_left]
      exact hk'
  · obtain ⟨pr, hpr, rfl⟩ := List.mem_map.mp hpq
    obtain ⟨h1, h2, hj⟩ := hpairs pr hpr
    have hex : ∃ pr' ∈ pairs, pieceOf len row pr'.1 = pieceOf len row pr.1 ∧
        pieceOf len row pr'.2 = pieceOf len row pr.2 := ⟨pr, hpr, rfl, rfl⟩
    have spec := Classical.choose_spec hex
    obtain ⟨h1', h2', -⟩ := hpairs _ spec.1
    have e1 : (Classical.choose hex).1 = pr.1 := pieceOf_injective len row nd h1' h1 spec.2.1
    have e2 : (Classical.choose hex).2 = pr.2 := pieceOf_injective len row nd h2' h2 spec.2.2
    have ech : Classical.choose hex = pr := Prod.ext e1 e2
    have emv : (D ρ).mv y (pieceOf len row pr.1) (pieceOf len row pr.2) =
        T.pairMoveL hreaders code act inProgram outP X ws letterCup couponOutL carries tabC tabF tabOrig tabSteps
          couponLettersL c hin htyp htabs ρ y (Classical.choose hex) := dite_eq_left_of_eq_true (eq_true hex)
    show val (pieceOf len row pr.2) =
      (D ρ).mv y (pieceOf len row pr.1) (pieceOf len row pr.2) (val (pieceOf len row pr.1))
    rw [emv, ech, hval _ h1, hval _ h2]
    exact pairMoveL_spec couponLettersL c hin htyp htabs ρ ⟨ht, hrg, hc⟩ hj
  · rcases List.mem_append.mp hs' with hs' | hs'
    · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hs'
      obtain ⟨hjr, v, hv⟩ := hsts j hj
      have hex : ∃ j', j' < rowLen len row ∧ pieceOf len row j' = pieceOf len row j := ⟨j, hjr, rfl⟩
      have spec := Classical.choose_spec hex
      have e : (D ρ).startVal y (pieceOf len row j) =
          T.startPosL hreaders code act inProgram outP X ws letterCup couponOutL carries tabC tabF ρ c y
            (Classical.choose hex) := dite_eq_left_of_eq_true (eq_true hex)
      rw [e, hval _ hjr, pieceOf_injective len row nd spec.1 hjr spec.2]
      exact startPosL_spec couponLettersL ρ c hin htyp htabs ⟨ht, hrg, hc⟩ hv
    · rw [hval0 s hs']
      show 0 = if hs : ∃ j, j < rowLen len row ∧ pieceOf len row j = s then
        T.startPosL hreaders code act inProgram outP X ws letterCup couponOutL carries tabC tabF ρ c y
          (Classical.choose hs) else 0
      split_ifs with h
      · exact absurd h (not_pieceOf_of_mem_fixStarts len hs')
      · rfl

/-- **A node whose turn slots follow its outputs at the lifts satisfies the invariant at the lifts with the links and
starts of its strands** (Lemma 14.34): a link between the pieces of every two related letters of its row, a start at the
piece of every letter joined to a text variable, and the start of the slots read by the text. -/
theorem nodeOKL_of_slots_strands (couponLettersL : ∀ (ρ : H) k (g : RT.Perms) (tu : TSel R₀.readerCount),
      tu.letters = R₀.signature.input k → (couponOutL ρ k g tu).letters = R₀.signature.output k)
    (row : List (ℕ × Bool)) (nd : row.Nodup) (c : CExpr R₀.signature) (outWord : Word)
    (hlen : outWord.length = rowLen len row) (htyp : LetTyped X ws c)
    (htabs : TablesOKL X ws letterCup tabC tabF tabOrig tabSteps c)
    (h : T.SlotsFollowOutputsL hreaders code act inProgram outP X ws letterCup couponOutL carries tabC tabF c outWord)
    (hrow0 : nTurns X ws letterCup c = 0 ∨ row ≠ []) :
    T.NodeOKL hreaders code act inProgram outP X ws letterCup couponOutL carries tabC tabF len (row.map fun q => (q.2, q.1))
      (nodeLinks len row (StrandLink X ws letterCup carries tabOrig tabSteps c))
      (nodeStarts len row (StrandLink X ws letterCup carries tabOrig tabSteps c) ++ fixStarts len row) (row, c) :=
  nodeOKL_of_slots_links len couponLettersL row nd c outWord hlen htyp htabs h hrow0 _
    (fun ⟨_, _⟩ hpr => mem_joinedPairs.mp hpr) _ (fun _ hj => mem_varJoined.mp hj)

end LinksL

end LiftedLetters

end SymPlGH.Evaluation.Odd.Record
