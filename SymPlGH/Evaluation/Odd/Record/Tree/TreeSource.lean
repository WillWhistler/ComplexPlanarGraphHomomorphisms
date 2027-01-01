module

public import SymPlGH.Evaluation.Odd.Record.Tree.TreeKeys

/-!
# The tree of a record expression as local steps

Lemmas 12.7, 12.8, 15.18, 15.23 and 15.24 and Theorem 15.20.

Before its caps the record expression `m ; c` (`m` a flat tree state, `c` a cap system) is read by local steps
(`treeSource`): the steps of `m` (`TreeSteps`), then a check at the root (`rootMove`), which moves the identity of the
empty word at the left end when the root label, the top label of `m` and the top label of `c` are `1`. Before the
`j`-th step the state is the partial tree of `m` applied to a column of `L_h`. The keyed operator (`rootMKat`) is the
sum over the columns of the reduced operators of these states passed through the left part of the window of the
move, in the block of the key; the test (`rootG`) is the table over the keys of the squares of the maps of the move at
labels of the key, under the conditions of the move; the kernel (`rootK0at`) is that of the passed states. The key of
a step (`rootKey`) reads the blocks of legs of its key positions (`rootKeyList`) in eight slots, and the labels read
before a step are those of the keys of the earlier steps. A step kills what its move kills (`stepKill_of_flat`), a
move reads only its key (`treeMove_local`) and a partial tree only the keys of the earlier steps (`treePart_local`),
which are the laws of a step source.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix SymPlGH.Evaluation.Odd.States SymPlGH.Evaluation.Odd.Overlap
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Problem.CaiChen SymPlGH.Record SymPlGH.Evaluation.Summation
open scoped ComplexOrder

namespace RecordDatum

variable {L : ExactFieldPresentation} (R : RecordDatum L)

variable {R} in
/-- **The keys of the steps of a tree on legs**: eight slots, each empty or the kind and the block of legs of a
position. -/
abbrev TreeKeyT {laws : R.Laws} {q : ℕ} (CL : RecordCodeLegs R laws q) : Type :=
  Fin 8 → Option (Σ κ : Fin (R.letters + 1), Fin (CL.kindWidth κ) → Fin q)

/-! ### The steps at the labels of the record expression -/

section Steps

variable {w : List (Fin R.letters)} (m : Expr R.signature [] w) (c : Expr R.signature w [])

/-- **The key positions of the `j`-th step** of the tree of a record expression `m ; c`: the keys of the steps of `m`
after the root label, then the root label, the top label of `m` and the top label of `c`. -/
def rootKeyList (j : ℕ) : List ℕ :=
  if j < R.treeStepCount m then (R.treeKeyList m j).map (· + 1) else [0, 1, 1 + Expr.arity m]

/-- **The partial tree before the `j`-th step**, at the labels of the record expression. -/
def rootPart (j : ℕ) : R.TreePart [] (Expr.Labels R.Perms R.readerCount (Expr.comp m c)) :=
  (R.treePart m j).relabel fun ℓ => ℓ.2.1

/-- **The condition at the root**: the root label, the top label of `m` and the top label of `c` are `1`. -/
def rootCond (ℓ : Expr.Labels R.Perms R.readerCount (Expr.comp m c)) : Prop :=
  ℓ.1 = 1 ∧ R.topLabel c ℓ.2.2 = 1 ∧ R.topLabel m ℓ.2.1 = 1

/-- **The move of the `j`-th step**: a step of `m`, then the check at the root, which moves the identity of the
empty word at the left end under the condition at the root. -/
def rootMove (j : ℕ) : R.TreeMove (Expr.Labels R.Perms R.readerCount (Expr.comp m c)) :=
  if j < R.treeStepCount m then (R.treeMove m j).relabel fun ℓ => ℓ.2.1
  else ⟨[], w, [], [], .id [], fun _ => (1 : R.Perms), R.rootCond m c⟩

/-- **The key positions of the `j`-th step**: the positions in the eight slots of its key list. -/
def RootKeyPos (j : ℕ) (p : Fin (Expr.arity (Expr.comp m c))) : Prop :=
  ∃ i : Fin 8, (R.rootKeyList m j)[i.val]? = some p.val

/-- Within the steps, the root key list is the tree key list shifted by one. -/
theorem rootKeyList_of_lt {j : ℕ} (h : j < R.treeStepCount m) :
    R.rootKeyList m j = (R.treeKeyList m j).map (· + 1) := by
  simp only [rootKeyList, h, ↓reduceIte]

/-- Past the steps, the root key list is `[0, 1, 1 + arity m]`. -/
theorem rootKeyList_of_ge {j : ℕ} (h : R.treeStepCount m ≤ j) :
    R.rootKeyList m j = [0, 1, 1 + Expr.arity m] := by
  simp only [rootKeyList, show ¬ j < R.treeStepCount m by omega, ↓reduceIte]

/-- Within the steps, the root move is the tree move relabelled. -/
theorem rootMove_of_lt {j : ℕ} (h : j < R.treeStepCount m) :
    R.rootMove m c j = (R.treeMove m j).relabel fun ℓ => ℓ.2.1 := by
  simp only [rootMove, h, ↓reduceIte]

/-- Past the steps, the root move is the root condition on the empty word. -/
theorem rootMove_of_ge {j : ℕ} (h : R.treeStepCount m ≤ j) :
    R.rootMove m c j = ⟨[], w, [], [], .id [], fun _ => (1 : R.Perms), R.rootCond m c⟩ := by
  simp only [rootMove, show ¬ j < R.treeStepCount m by omega, ↓reduceIte]

/-- The key positions lie in the word of codes of the record expression. -/
theorem rootKeyList_lt (j p : ℕ) (hp : p ∈ R.rootKeyList m j) : p < Expr.arity (Expr.comp m c) := by
  have h1 := R.arity_pos m
  have h2 := R.arity_pos c
  simp only [Expr.arity]
  unfold rootKeyList at hp
  split_ifs at hp
  · obtain ⟨p', hp', rfl⟩ := List.mem_map.mp hp
    have := R.treeKeyList_lt m j p' hp'
    omega
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    omega

open Bend

/-- Every root key list of a flat tree state has at most eight entries. -/
theorem length_rootKeyList_le (hm : IsFlatTreeState m) (j : ℕ) : (R.rootKeyList m j).length ≤ 8 := by
  unfold rootKeyList
  split_ifs
  · rw [List.length_map]
    exact R.length_treeKeyList_le hm j
  · simp

/-- **The window of a step** is empty or one letter. -/
theorem rootMove_window (hm : IsFlatTreeState m) (j : ℕ) :
    (R.rootMove m c j).x = [] ∨ ∃ a, (R.rootMove m c j).x = [a] := by
  rcases Nat.lt_or_ge j (R.treeStepCount m) with hlt | hge
  · rw [R.rootMove_of_lt m c hlt]
    exact R.treeMove_window hm j hlt
  · rw [R.rootMove_of_ge m c hge]
    exact Or.inl rfl

section Laws

variable (laws : R.Laws)

/-- **A step of the tree kills what its move kills.** -/
theorem root_step_kill (hm : IsFlatTreeState m) {j : ℕ} (hj : j < R.treeStepCount m) :
    R.StepKillAt laws (R.rootPart m c j) (R.rootPart m c (j + 1)) (R.rootMove m c j) := by
  rw [R.rootMove_of_lt m c hj]
  exact (R.stepKill_of_flat laws hm j hj).relabel _

include laws in
/-- **The word of the partial tree before a step is the window of its move.** -/
theorem root_window (hm : IsFlatTreeState m) {j : ℕ} (hj : j ≤ R.treeStepCount m) :
    (R.rootPart m c j).w = ((R.rootMove m c j).l ++ (R.rootMove m c j).x) ++ (R.rootMove m c j).r := by
  rcases Nat.lt_or_ge j (R.treeStepCount m) with hlt | hge
  · obtain ⟨hw, -⟩ := R.root_step_kill m c laws hm hlt
    exact hw
  · have hj' : j = R.treeStepCount m := le_antisymm hj hge
    subst hj'
    rw [R.rootMove_of_ge m c le_rfl]
    show (R.treePart m (R.treeStepCount m)).w = ([] ++ []) ++ w
    rw [R.treePart_count]
    rfl

/-- **The state before the `j`-th step** at labels of the partial tree, applied to the column `s` of `L_h` and passed
through the left part of the window of the move. -/
def rootPassed (j : ℕ) (lab : Expr.Labels R.Perms R.readerCount (R.rootPart m c j).P) (s : R.Reg) :
    WordIdx R.letterDim (R.rootMove m c j).l × (R.Reg × WordIdx R.letterDim (R.rootMove m c j).x) ×
      WordIdx R.letterDim (R.rootMove m c j).r → ℂ :=
  if hw : (R.rootPart m c j).w = ((R.rootMove m c j).l ++ (R.rootMove m c j).x) ++ (R.rootMove m c j).r then
    R.passedState laws _ _ _ (castState hw (R.termX laws (R.rootPart m c j).P lab *ᵥ R.rootStart s))
  else 0

/-- **The keyed operator before the `j`-th step** at labels of the partial tree: the sum over the columns of `L_h`
of the reduced operators of the passed states on the window, in the block of the key, padded into `Fin N`. -/
def rootMKat {Λ : Type} [Fintype Λ] [DecidableEq Λ] (N j : ℕ) (κ : Λ)
    (lab : Expr.Labels R.Perms R.readerCount (R.rootPart m c j).P) : Matrix (Fin N) (Fin N) ℂ :=
  ∑ s, if hN : Fintype.card (Unit × Λ × (R.Reg × WordIdx R.letterDim (R.rootMove m c j).x)) ≤ N then
    reducedOperator (padState (embFin hN) (keyState () κ (R.rootPassed m c laws j lab s))) else 0

/-- **The kernel of the passed states before the `j`-th step.** -/
def rootK0at (j : ℕ) (lab lab' : Expr.Labels R.Perms R.readerCount (R.rootPart m c j).P) : ℂ :=
  ∑ s, ∑ s', (reducedOperator (R.rootPassed m c laws j lab s) *
    reducedOperator (R.rootPassed m c laws j lab' s')).trace

/-- The passed root part vanishes exactly when the root part applied to the start vanishes. -/
theorem rootPassed_eq_zero_iff {j : ℕ}
    (hw : (R.rootPart m c j).w = ((R.rootMove m c j).l ++ (R.rootMove m c j).x) ++ (R.rootMove m c j).r)
    (lab : Expr.Labels R.Perms R.readerCount (R.rootPart m c j).P) (s : R.Reg) :
    R.rootPassed m c laws j lab s = 0 ↔ R.termX laws (R.rootPart m c j).P lab *ᵥ R.rootStart s = 0 := by
  unfold rootPassed
  rw [dite_eq_left hw, R.passedState_eq_zero_iff laws, castState_eq_zero_iff]

/-- The root matrix of kernels is a Gram matrix. -/
theorem isGram_rootMKat {Λ : Type} [Fintype Λ] [DecidableEq Λ] (N j : ℕ) (κ : Λ)
    (lab : Expr.Labels R.Perms R.readerCount (R.rootPart m c j).P) : IsGram (R.rootMKat m c laws N j κ lab) :=
  CapBlocks.isGram_sum _ _ fun s _ => by
    split
    · exact isGram_reducedOperator _
    · exact IsGram.zero

/-- **The keyed operator is nonzero** exactly when the partial tree does not kill some column of `L_h`. -/
theorem rootMKat_ne_zero_iff {Λ : Type} [Fintype Λ] [DecidableEq Λ] (N : ℕ) {j : ℕ} (κ : Λ)
    (hN : Fintype.card (Unit × Λ × (R.Reg × WordIdx R.letterDim (R.rootMove m c j).x)) ≤ N)
    (hw : (R.rootPart m c j).w = ((R.rootMove m c j).l ++ (R.rootMove m c j).x) ++ (R.rootMove m c j).r)
    (lab : Expr.Labels R.Perms R.readerCount (R.rootPart m c j).P) :
    R.rootMKat m c laws N j κ lab ≠ 0 ↔ ∃ s, R.termX laws (R.rootPart m c j).P lab *ᵥ R.rootStart s ≠ 0 := by
  unfold rootMKat
  simp only [hN, dite_true]
  rw [sum_isGram_ne_zero_iff _ fun s => isGram_reducedOperator _]
  refine exists_congr fun s => ?_
  rw [Ne, Ne, reducedOperator_eq_zero_iff, padState_eq_zero_iff, keyState_eq_zero_iff,
    R.rootPassed_eq_zero_iff m c laws hw]

/-- **The kernel of the keyed operators** is the kernel of the passed states on equal keys, zero otherwise. -/
theorem trace_rootMKat_mul {Λ : Type} [Fintype Λ] [DecidableEq Λ] (N : ℕ) {j : ℕ}
    (hN : Fintype.card (Unit × Λ × (R.Reg × WordIdx R.letterDim (R.rootMove m c j).x)) ≤ N) (κ κ' : Λ)
    (lab lab' : Expr.Labels R.Perms R.readerCount (R.rootPart m c j).P) :
    (R.rootMKat m c laws N j κ lab * R.rootMKat m c laws N j κ' lab').trace =
      if κ = κ' then R.rootK0at m c laws j lab lab' else 0 := by
  unfold rootMKat rootK0at
  simp only [hN, dite_true]
  rw [Finset.sum_mul]
  simp only [Finset.mul_sum, Matrix.trace_sum, trace_reducedOperator_padState, trace_reducedOperator_keyState,
    true_and]
  by_cases h : κ = κ'
  · simp only [h, ↓reduceIte]
  · simp only [h, ↓reduceIte, Finset.sum_const_zero]

/-- The root kernel entry is nonnegative. -/
theorem rootK0at_nonneg (j : ℕ) (lab lab' : Expr.Labels R.Perms R.readerCount (R.rootPart m c j).P) :
    0 ≤ R.rootK0at m c laws j lab lab' :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
    IsGram.trace_mul_nonneg (isGram_reducedOperator _) (isGram_reducedOperator _)

end Laws

/-! ### Locality -/

section Local

variable {d : ℕ} (code : R.Perms ↪ Fin d) (hr : ∀ a, R.readerCount a ≤ d)

/-- Labellings with the same codes at the key positions of a step agree at its key list. -/
theorem agreeAt_of_rootKeyPos (hm : IsFlatTreeState m) (j : ℕ)
    {ℓ ℓ' : Expr.Labels R.Perms R.readerCount (Expr.comp m c)}
    (h : ∀ i, R.RootKeyPos m c j i →
      Expr.codeTuple code hr (Expr.comp m c) ℓ i = Expr.codeTuple code hr (Expr.comp m c) ℓ' i) :
    R.AgreeAt code hr (Expr.comp m c) ℓ ℓ' (R.rootKeyList m j) := by
  intro p hp
  have hlt := R.rootKeyList_lt m c j p hp
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hp
  have hi8 : i < 8 := lt_of_lt_of_le (List.getElem?_eq_some_iff.mp hi).1 (R.length_rootKeyList_le m hm j)
  have e1 : (Expr.encode code hr (Expr.comp m c) ℓ).getD p (code 1) =
      Expr.codeTuple code hr (Expr.comp m c) ℓ ⟨p, hlt⟩ := R.getD_encode_eq_codeTuple code hr _ ℓ ⟨p, hlt⟩
  have e2 : (Expr.encode code hr (Expr.comp m c) ℓ').getD p (code 1) =
      Expr.codeTuple code hr (Expr.comp m c) ℓ' ⟨p, hlt⟩ := R.getD_encode_eq_codeTuple code hr _ ℓ' ⟨p, hlt⟩
  rw [e1, e2]
  exact h ⟨p, hlt⟩ ⟨⟨i, hi8⟩, hi⟩

/-- **The partial tree before a step reads only the labels read before it**: the key positions of the earlier
steps. -/
theorem rootPart_lab_eq (hm : IsFlatTreeState m) (j : ℕ) (ℓ ℓ' : Expr.Labels R.Perms R.readerCount (Expr.comp m c))
    (h : ∀ i, (∃ j' < j, R.RootKeyPos m c j' i) →
      Expr.codeTuple code hr (Expr.comp m c) ℓ i = Expr.codeTuple code hr (Expr.comp m c) ℓ' i) :
    (R.rootPart m c j).lab ℓ = (R.rootPart m c j).lab ℓ' := by
  show (R.treePart m j).lab ℓ.2.1 = (R.treePart m j).lab ℓ'.2.1
  refine R.treePart_local code hr hm j ℓ.2.1 ℓ'.2.1 fun j' hj' hj'm => ?_
  have hA := R.agreeAt_of_rootKeyPos m c code hr hm j' fun i hi => h i ⟨j', hj', hi⟩
  rw [R.rootKeyList_of_lt m hj'm] at hA
  exact R.agreeAt_comp_left code hr (fun p hp => R.treeKeyList_lt m j' p hp) hA

/-- **The condition at the root reads only the root label, the top label of `m` and the top label of `c`.** -/
theorem rootCond_local {ℓ ℓ' : Expr.Labels R.Perms R.readerCount (Expr.comp m c)}
    (h : R.AgreeAt code hr (Expr.comp m c) ℓ ℓ' [0, 1, 1 + Expr.arity m]) :
    R.rootCond m c ℓ ↔ R.rootCond m c ℓ' := by
  have h0 : ℓ.1 = ℓ'.1 := R.topLabel_eq_of_agreeAt code hr h (by simp)
  have h1 : R.topLabel m ℓ.2.1 = R.topLabel m ℓ'.2.1 := R.topLabel_left_eq_of_agreeAt code hr h (by simp)
  have h2 : R.topLabel c ℓ.2.2 = R.topLabel c ℓ'.2.2 := R.topLabel_right_eq_of_agreeAt code hr h (by simp)
  unfold rootCond
  rw [h0, h1, h2]

/-- **A move reads only its key**: labellings agreeing at the key list of a step have the same labels of the map of
the move and the same conditions. -/
theorem rootMove_local (hm : IsFlatTreeState m) (j : ℕ)
    (ℓ ℓ' : Expr.Labels R.Perms R.readerCount (Expr.comp m c))
    (h : R.AgreeAt code hr (Expr.comp m c) ℓ ℓ' (R.rootKeyList m j)) :
    (R.rootMove m c j).labX ℓ = (R.rootMove m c j).labX ℓ' ∧
      ((R.rootMove m c j).cond ℓ ↔ (R.rootMove m c j).cond ℓ') := by
  rcases Nat.lt_or_ge j (R.treeStepCount m) with hlt | hge
  · rw [R.rootKeyList_of_lt m hlt] at h
    rw [R.rootMove_of_lt m c hlt]
    exact R.treeMove_local code hr hm j hlt ℓ.2.1 ℓ'.2.1
      (R.agreeAt_comp_left code hr (fun p hp => R.treeKeyList_lt m j p hp) h)
  · rw [R.rootKeyList_of_ge m hge] at h
    rw [R.rootMove_of_ge m c hge]
    exact ⟨rfl, R.rootCond_local m c code hr h⟩

end Local

end Steps

/-! ### The steps on legs -/

section Legs

variable {laws : R.Laws} {d q : ℕ} (code : R.Perms ↪ Fin d) (hr : ∀ a, R.readerCount a ≤ d)
  (CL : RecordCodeLegs R laws q)

/-- **The bound on the reduced operators of the steps of a tree**: a key and a window of at most one letter. -/
def treeBound : ℕ := Fintype.card (TreeKeyT CL) * (Fintype.card R.Reg * (1 + ∑ a, R.letterDim a))

/-- The empty word has one index. -/
theorem card_wordIdx_nil : Fintype.card (WordIdx R.letterDim ([] : List (Fin R.letters))) = 1 :=
  Fintype.card_unique

/-- A one-letter word has the letter dimension many indices. -/
theorem card_wordIdx_single (a : Fin R.letters) : Fintype.card (WordIdx R.letterDim [a]) = R.letterDim a := by
  change Fintype.card (Fin (R.letterDim a) × WordIdx R.letterDim ([] : List (Fin R.letters))) = _
  rw [Fintype.card_prod, Fintype.card_fin, R.card_wordIdx_nil, mul_one]

/-- A key and a window of at most one letter fit the bound. -/
theorem card_window_le (x : List (Fin R.letters)) (hx : x = [] ∨ ∃ a, x = [a]) :
    Fintype.card (Unit × TreeKeyT CL × (R.Reg × WordIdx R.letterDim x)) ≤ R.treeBound CL := by
  unfold treeBound
  rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_prod, Fintype.card_unit, one_mul]
  refine Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ ?_)
  rcases hx with rfl | ⟨a, rfl⟩
  · rw [R.card_wordIdx_nil]
    omega
  · rw [R.card_wordIdx_single]
    have := Finset.single_le_sum (f := R.letterDim) (fun _ _ => Nat.zero_le _) (Finset.mem_univ a)
    omega

variable {w : List (Fin R.letters)} (m : Expr R.signature [] w) (c : Expr R.signature w [])

open Bend in
/-- The root move fits the tree bound. -/
theorem root_fit (hm : IsFlatTreeState m) (j : ℕ) :
    Fintype.card (Unit × TreeKeyT CL × (R.Reg × WordIdx R.letterDim (R.rootMove m c j).x)) ≤ R.treeBound CL :=
  R.card_window_le CL _ (R.rootMove_window m c hm j)

/-- **The key of the `j`-th step on legs**: in each of the eight slots of its key list the kind and the block of legs
of the position. -/
def rootKey (j : ℕ) (t : Fin (R.legArity laws CL (Expr.comp m c)) → Fin q) : TreeKeyT CL := fun i =>
  match (R.rootKeyList m j)[i.val]? with
  | some p => if h : p < Expr.arity (Expr.comp m c) then
      some ⟨Expr.kindAt (Expr.comp m c) ⟨p, h⟩, blocksOf (CL.termWidth (Expr.comp m c)) t ⟨p, h⟩⟩ else none
  | none => none

/-- **The key reads exactly the blocks of the key positions.** -/
theorem rootKey_eq_iff (j : ℕ) (a b : Fin (R.legArity laws CL (Expr.comp m c)) → Fin q) :
    R.rootKey CL m c j a = R.rootKey CL m c j b ↔
      ∀ p, R.RootKeyPos m c j p →
        blocksOf (CL.termWidth (Expr.comp m c)) a p = blocksOf (CL.termWidth (Expr.comp m c)) b p := by
  constructor
  · rintro H ⟨pv, hpv⟩ ⟨i, hi⟩
    have e := congrFun H i
    simp only [rootKey, hi, hpv, dite_true, Option.some.injEq] at e
    exact eq_of_heq (Sigma.mk.inj e).2
  · intro H
    funext i
    unfold rootKey
    rcases hi : (R.rootKeyList m j)[i.val]? with _ | p
    · rfl
    · dsimp only
      split_ifs with h
      · rw [H ⟨p, h⟩ ⟨i, hi⟩]
      · rfl

open Bend in
/-- Labellings of equal keys agree at the key list. -/
theorem agreeAt_of_rootKey_eq (hm : IsFlatTreeState m) (j : ℕ)
    {ℓ₁ ℓ₂ : Expr.Labels R.Perms R.readerCount (Expr.comp m c)}
    (h : R.rootKey CL m c j (CL.legTuple code hr _ ℓ₁) = R.rootKey CL m c j (CL.legTuple code hr _ ℓ₂)) :
    R.AgreeAt code hr _ ℓ₁ ℓ₂ (R.rootKeyList m j) :=
  R.agreeAt_of_rootKeyPos m c code hr hm j fun i hi => by
    have hb := (R.rootKey_eq_iff CL m c j _ _).mp h i hi
    have e1 := CL.decodes_legTuple code hr _ ℓ₁ i
    have e2 := CL.decodes_legTuple code hr _ ℓ₂ i
    rw [hb] at e1
    exact CL.termBlocks_injective code _ i _ _ _ e1 e2

open Classical in
/-- **The map of the `j`-th move at a key**: the map of the move at labels of the key, under its conditions, read in
`ℂ`; zero at keys of no labels. -/
def rootXmap (j : ℕ) (κ : TreeKeyT CL) :
    Matrix (R.Reg × WordIdx R.letterDim (R.rootMove m c j).y) (R.Reg × WordIdx R.letterDim (R.rootMove m c j).x) ℂ :=
  if h : ∃ ℓ, R.rootKey CL m c j (CL.legTuple code hr (Expr.comp m c) ℓ) = κ then
    if (R.rootMove m c j).cond (Classical.choose h) then
      R.capMaps laws (R.rootMove m c j).X ((R.rootMove m c j).labX (Classical.choose h)) else 0
  else 0

open Classical in
/-- **The positive matrix of the `j`-th test**: the table over the keys of the squares of the maps of the move. -/
def rootG (j : ℕ) : Matrix (Fin (R.treeBound CL)) (Fin (R.treeBound CL)) ℂ :=
  if hN : Fintype.card (Unit × TreeKeyT CL × (R.Reg × WordIdx R.letterDim (R.rootMove m c j).x)) ≤
      R.treeBound CL then
    (padMap (embFin hN) (keyMap (Κ := Unit) (fun _ => true) (R.rootXmap code hr CL m c j)))ᴴ *
      padMap (embFin hN) (keyMap (Κ := Unit) (fun _ => true) (R.rootXmap code hr CL m c j))
  else 0

open Bend Classical in
/-- At the key of labels the map of the move is that of the labels, under their conditions. -/
theorem rootXmap_key (hm : IsFlatTreeState m) (j : ℕ)
    (ℓ : Expr.Labels R.Perms R.readerCount (Expr.comp m c)) :
    R.rootXmap code hr CL m c j (R.rootKey CL m c j (CL.legTuple code hr _ ℓ)) =
      if (R.rootMove m c j).cond ℓ then R.capMaps laws (R.rootMove m c j).X ((R.rootMove m c j).labX ℓ) else 0 := by
  have hex : ∃ ℓ', R.rootKey CL m c j (CL.legTuple code hr _ ℓ') =
      R.rootKey CL m c j (CL.legTuple code hr _ ℓ) := ⟨ℓ, rfl⟩
  unfold rootXmap
  rw [dite_eq_left hex]
  obtain ⟨hlab, hcond⟩ := R.rootMove_local m c code hr hm j _ ℓ
    (R.agreeAt_of_rootKey_eq code hr CL m c hm j (Classical.choose_spec hex))
  rw [hlab]
  by_cases hc : (R.rootMove m c j).cond ℓ
  · rw [ite_eq_left (hcond.mpr hc), ite_eq_left hc]
  · rw [ite_eq_right (fun h => hc (hcond.mp h)), ite_eq_right hc]

/-- **The trace test of the keyed operator** vanishes exactly when the map of the move at the key kills every passed
state. -/
theorem trace_rootMKat_rootG_eq_zero_iff {j : ℕ} (κ : TreeKeyT CL)
    (hN : Fintype.card (Unit × TreeKeyT CL × (R.Reg × WordIdx R.letterDim (R.rootMove m c j).x)) ≤ R.treeBound CL)
    (lab : Expr.Labels R.Perms R.readerCount (R.rootPart m c j).P) :
    (R.rootMKat m c laws (R.treeBound CL) j κ lab * R.rootG code hr CL m c j).trace = 0 ↔
      ∀ s, midApply (R.rootXmap code hr CL m c j κ) (R.rootPassed m c laws j lab s) = 0 := by
  unfold rootMKat rootG
  simp only [hN, dite_true, Finset.sum_mul, Matrix.trace_sum]
  rw [Finset.sum_eq_zero_iff_of_nonneg fun s _ => trace_mul_nonneg_of_conjTranspose (isGram_reducedOperator _) _]
  simp only [Finset.mem_univ, true_implies]
  refine forall_congr' fun s => ?_
  rw [← midApply_eq_zero_iff_pad, midApply_keyMap_eq_zero_iff]
  simp only [forall_const]

/-- **The tree of a record expression `m; c` as local steps** (Lemmas 12.7 and 12.8 and
Theorem 15.20 and Lemmas 15.23 and 15.24): the steps of `m`
and the check at the root; before each step the labels of the keys of the earlier steps are read and the key is read
on the eight slots of its key list; no further conditions; the keyed operator is the sum over the columns of `L_h`
of the reduced operators of the passed states; the test is the table of the squares of the maps of the move; the
kernel is that of the passed states. -/
def rootData : StepData code hr CL (Expr.comp m c) (TreeKeyT CL) (R.treeBound CL) where
  steps := R.treeStepCount m + 1
  pre j i := ∃ j' < j, R.RootKeyPos m c j' i
  keyPos j := R.RootKeyPos m c j
  key j := R.rootKey CL m c j
  cond _ _ := True
  MK j κ ℓ := R.rootMKat m c laws (R.treeBound CL) j κ ((R.rootPart m c j).lab ℓ)
  G j := R.rootG code hr CL m c j
  K0 j ℓ ℓ' := R.rootK0at m c laws j ((R.rootPart m c j).lab ℓ) ((R.rootPart m c j).lab ℓ')

open Bend in
/-- **One step of the tree at the labels**: the keyed operator after the `j`-th step is nonzero exactly when the test
of the step at the key of the labels passes. -/
theorem rootStep_labels (hm : IsFlatTreeState m) {j : ℕ} (hj : j < R.treeStepCount m)
    (ℓ : Expr.Labels R.Perms R.readerCount (Expr.comp m c)) (κ : TreeKeyT CL) :
    R.rootMKat m c laws (R.treeBound CL) (j + 1) κ ((R.rootPart m c (j + 1)).lab ℓ) ≠ 0 ↔
      (R.rootMKat m c laws (R.treeBound CL) j (R.rootKey CL m c j (CL.legTuple code hr _ ℓ))
        ((R.rootPart m c j).lab ℓ) * R.rootG code hr CL m c j).trace ≠ 0 := by
  obtain ⟨hw, H⟩ := R.root_step_kill m c laws hm hj
  rw [R.rootMKat_ne_zero_iff m c laws _ κ (R.root_fit CL m c hm (j + 1))
      (R.root_window m c laws hm (j := j + 1) (by omega)),
    Ne, R.trace_rootMKat_rootG_eq_zero_iff code hr CL m c _ (R.root_fit CL m c hm j),
    R.rootXmap_key code hr CL m c hm j ℓ]
  simp only [not_forall]
  refine exists_congr fun s => ?_
  rw [Ne, H ℓ (R.rootStart s)]
  unfold rootPassed
  rw [dite_eq_left hw]
  by_cases hc : (R.rootMove m c j).cond ℓ
  · rw [ite_eq_left hc]
    simp only [capMaps]
    rw [← R.growOp_mulVec_eq_zero_iff laws]
    exact ⟨fun h h' => h fun _ => h', fun h h' => h (h' hc)⟩
  · rw [ite_eq_right hc]
    constructor
    · intro h
      exact absurd (fun h' => absurd h' hc) h
    · intro h
      exact absurd (by funext p; simp [midApply]) h

open Bend in
/-- **The tree of a record expression `m; c` as a step source** (Lemmas 12.7 and 12.8 and
Theorem 15.20 and Lemmas 15.23 and 15.24). -/
def treeSource (hm : IsFlatTreeState m) :
    StepSource code hr CL (Expr.comp m c) (TreeKeyT CL) (R.treeBound CL) where
  toStepData := R.rootData code hr CL m c
  key_eq_iff j a b := R.rootKey_eq_iff CL m c j a b
  gram j κ ℓ := R.isGram_rootMKat m c laws _ j κ _
  local_ j ℓ ℓ' h := ⟨Iff.rfl, fun κ =>
    congrArg (R.rootMKat m c laws (R.treeBound CL) j κ) (R.rootPart_lab_eq m c code hr hm j ℓ ℓ' h)⟩
  pre_succ j _ i := by
    show (∃ j' < j + 1, R.RootKeyPos m c j' i) ↔ (∃ j' < j, R.RootKeyPos m c j' i) ∨ R.RootKeyPos m c j i
    constructor
    · rintro ⟨j', hj', hk⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hj' with h | rfl
      · exact Or.inl ⟨j', h, hk⟩
      · exact Or.inr hk
    · rintro (⟨j', hj', hk⟩ | hk)
      · exact ⟨j', Nat.lt_succ_of_lt hj', hk⟩
      · exact ⟨j, Nat.lt_succ_self j, hk⟩
  test_key j _ κ ℓ h := by
    by_contra hne
    apply h
    change (R.rootMKat m c laws (R.treeBound CL) j κ ((R.rootPart m c j).lab ℓ) *
      R.rootG code hr CL m c j).trace = 0
    rw [R.trace_rootMKat_rootG_eq_zero_iff code hr CL m c κ
      (R.root_fit CL m c hm j)]
    intro s
    have h0 : R.rootXmap code hr CL m c j κ = 0 := by
      unfold rootXmap
      rw [dite_eq_right fun ⟨ℓk, hk⟩ => hne ⟨ℓk, hk.symm⟩]
    rw [h0]
    funext p
    simp [midApply]
  step j hj ℓ κ := by
    show (True ∧ _) ↔ (True ∧ _)
    rw [true_and, true_and]
    exact R.rootStep_labels code hr CL m c hm (by change j + 1 < R.treeStepCount m + 1 at hj; omega) ℓ κ
  kernel j _ κ κ' ℓ ℓ' :=
    R.trace_rootMKat_mul m c laws _ (R.root_fit CL m c hm j) κ κ' _ _
  K0_nonneg j ℓ ℓ' := R.rootK0at_nonneg m c laws j _ _

end Legs

end RecordDatum

end SymPlGH.Evaluation.Odd.Record
