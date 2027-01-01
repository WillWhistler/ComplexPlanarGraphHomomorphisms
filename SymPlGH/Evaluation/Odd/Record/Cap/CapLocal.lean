module

public import SymPlGH.Evaluation.Odd.Record.Cap.CapBlockStates
public import SymPlGH.Evaluation.Odd.Record.Cap.CapRootNorms
public import SymPlGH.Evaluation.Odd.Record.Cap.CapRuleData
public import SymPlGH.Evaluation.Odd.Record.LabelDecode
public import SymPlGH.Evaluation.Odd.Record.LocalSteps

/-!
# The local cap order at the root on blocks of code legs

See Section 15.

Before the `j`-th cap the state of the record depends on the labels of the prefix of the record expression
(`capPre`: the labels of the first `j + 1` nodes and the comp label after them). The reduced operator of the
`j`-th cap is read on the blocks of these labels and on the raw legs of the next bounded interval: the labels
of the cap layer and of the next comp node (`capKey`). It does not read any later block, so the supports along
the cap order are cylinders over the unread blocks. The labels of the prefix are decoded from the legs, and
the later positions are filled by fixed labels (`capLabels`). The state is the spine state at these labels when
the last label of the prefix is `1` and the root carries `1` (`capMLoc`: the states start with `h` and `σ = π_1^*` at
the root, Lemma 15.23). It is placed in the block of the raw key, so equal operators
have equal keys, and the kernel `Tr(M_a M_b)` is the kernel of the passed states on the agreement of the keys
(`trace_capMLoc_mul`). The spine state depends only on the labels of the prefix (`spineMK_local`).

The local cap order is a record read as local steps (`capData`, `LocalSteps`): its labels, raw keys, local operators,
kernels and windows are those of the step data (`capLabels_eq_data`, `capKey_eq_data`, `capMLoc_eq_data`,
`capK0Loc_eq_data`, `capWindowLoc_eq_data`), and its facts on legs are the facts of the step data.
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

variable {L : ExactFieldPresentation} (R : RecordDatum L) (laws : R.Laws)

/-! ### The spine with a given key -/

section Spine

variable {Λ : Type} [Fintype Λ] [DecidableEq Λ]

open Classical in
/-- **The reduced operator of a cap layer with a given key**: the reduced operator on `R × Y_u` of the state
passed through `l`, placed in the block of the key, padded into `Fin N`. -/
def layerMK (N : ℕ) (κ : Λ) : ∀ {u v : List (Fin R.letters)} (_m : Expr R.signature u v),
    (R.Reg × WordIdx R.letterDim u → L.K) → Matrix (Fin N) (Fin N) ℂ
  | _, _, .tensor (.tensor (.id l) (u' := u₀) _) (.id r), x =>
      if h : Fintype.card (Unit × Λ × (R.Reg × WordIdx R.letterDim u₀)) ≤ N then
        reducedOperator (padState (embFin h) (keyState () κ (R.passedState laws l u₀ r x)))
      else 0
  | _, _, _, _ => 0

/-- **The reduced operator before the `j`-th layer of the spine, with a given key.** -/
def spineMK (N : ℕ) (κ : Λ) : ∀ {u v : List (Fin R.letters)} (c : Expr R.signature u v),
    Expr.Labels R.Perms R.readerCount c → (R.Reg × WordIdx R.letterDim u → L.K) → ℕ →
      Matrix (Fin N) (Fin N) ℂ
  | _, _, .comp m _, _, x, 0 => gramPart (R.layerMK laws N κ m x)
  | _, _, .comp m rest, ℓ, x, j + 1 => spineMK N κ rest ℓ.2.2 (R.spineNext laws m rest ℓ x) j
  | _, _, _, _, _, _ => 0

/-- The spine matrices are Gram matrices. -/
theorem isGram_spineMK (N : ℕ) (κ : Λ) : ∀ {u v : List (Fin R.letters)} (c : Expr R.signature u v)
    (ℓ : Expr.Labels R.Perms R.readerCount c) (x : R.Reg × WordIdx R.letterDim u → L.K) (j : ℕ),
    IsGram (R.spineMK laws N κ c ℓ x j)
  | _, _, .comp _ _, _, _, 0 => isGram_gramPart _
  | _, _, .comp _ rest, ℓ, _, j + 1 => isGram_spineMK N κ rest ℓ.2.2 _ j
  | _, _, .coupon _, _, _, _ => IsGram.zero
  | _, _, .id _, _, _, _ => IsGram.zero
  | _, _, .read _, _, _, _ => IsGram.zero
  | _, _, .tensor _ _, _, _, _ => IsGram.zero

end Spine


section Local

variable {d : ℕ} (code : R.Perms ↪ Fin d) (hr : ∀ a, R.readerCount a ≤ d)

open Classical in
/-- The next spine state depends only on the labels of the coupons read. -/
theorem spineNext_congr {u v w : List (Fin R.letters)} (m : Expr R.signature u v) (rest : Expr R.signature v w)
    (ℓ ℓ' : Expr.Labels R.Perms R.readerCount (Expr.comp m rest))
    (h : R.layerCodes code hr m rest ℓ = R.layerCodes code hr m rest ℓ') (x : R.Reg × WordIdx R.letterDim u → L.K) :
    R.spineNext laws m rest ℓ x = R.spineNext laws m rest ℓ' x := by
  obtain ⟨h1, h2, h3⟩ := R.labels_of_layerCodes code hr m rest ℓ ℓ' h
  have hc : R.LayerCond m rest ℓ ↔ R.LayerCond m rest ℓ' := by
    unfold LayerCond
    rw [h1, h2, h3, R.restCond_congr rest ℓ.2.2 ℓ'.2.2 h3]
  unfold spineNext
  rw [h2]
  simp only [hc]

/-- **The spine before the `j`-th layer depends only on the labels up to the comp label of that node.** -/
theorem spineMK_local {Λ : Type} [Fintype Λ] [DecidableEq Λ] (N : ℕ) (κ : Λ) :
    ∀ {u v : List (Fin R.letters)} (c : Expr R.signature u v) (ℓ ℓ' : Expr.Labels R.Perms R.readerCount c)
      (x : R.Reg × WordIdx R.letterDim u → L.K) (j : ℕ),
      (∀ i ≤ R.spineOffset c j, (Expr.encode code hr c ℓ).getD i (code 1) =
        (Expr.encode code hr c ℓ').getD i (code 1)) →
      R.spineMK laws N κ c ℓ x j = R.spineMK laws N κ c ℓ' x j
  | _, _, .comp _ _, _, _, _, 0, _ => rfl
  | _, _, .comp m rest, ℓ, ℓ', x, j + 1, h => by
    have hL : R.layerCodes code hr m rest ℓ = R.layerCodes code hr m rest ℓ' := by
      funext i
      unfold layerCodes
      exact h i.val (by simp only [spineOffset]; have := i.isLt; omega)
    simp only [spineMK]
    rw [R.spineNext_congr laws code hr m rest ℓ ℓ' hL x]
    refine spineMK_local N κ rest ℓ.2.2 ℓ'.2.2 _ j fun i hi => ?_
    have := h (Expr.arity m + i + 1) (by simp only [spineOffset]; omega)
    rw [R.encode_comp_getD_succ code hr, R.encode_comp_getD_succ code hr,
      List.getD_append_right _ _ _ _ (by rw [Expr.length_encode]; omega),
      List.getD_append_right _ _ _ _ (by rw [Expr.length_encode]; omega), Expr.length_encode,
      Expr.length_encode, Nat.add_sub_cancel_left] at this
    exact this
  | _, _, .coupon _, _, _, _, _, _ => rfl
  | _, _, .id _, _, _, _, _, _ => rfl
  | _, _, .read _, _, _, _, _, _ => rfl
  | _, _, .tensor _ _, _, _, _, _, _ => rfl

end Local

/-! ### The local operators on a cap system -/

section CapSystem

variable {Λ : Type} [Fintype Λ] [DecidableEq Λ]

omit [DecidableEq Λ] in
/-- The cards of the blocks of a cap layer with a key fit the bound. -/
theorem card_capLayerK_le (N : ℕ) (k : Fin R.signature.coupons)
    (hN : Fintype.card Λ * Finset.univ.sup (fun k : Fin R.signature.coupons =>
      Fintype.card (R.Reg × WordIdx R.letterDim (R.signature.input k))) ≤ N) :
    Fintype.card (Unit × Λ × (R.Reg × WordIdx R.letterDim (R.signature.input k))) ≤ N := by
  refine le_trans ?_ hN
  rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_unit, one_mul]
  exact Nat.mul_le_mul_left _ (Finset.le_sup (f := fun k : Fin R.signature.coupons =>
    Fintype.card (R.Reg × WordIdx R.letterDim (R.signature.input k))) (Finset.mem_univ k))

variable {N : ℕ} (hN : Fintype.card Λ * Finset.univ.sup (fun k : Fin R.signature.coupons =>
  Fintype.card (R.Reg × WordIdx R.letterDim (R.signature.input k))) ≤ N)

open Classical in
include hN in
/-- The spine matrix at a cap coupon at step `0` is the reduced operator of the padded keyed passed
    state. -/
theorem spineMK_cap_zero (κ : Λ) {l r : List (Fin R.letters)} (k : Fin R.signature.coupons)
    (hk : R.signature.output k = []) (rest : Expr R.signature (l ++ [] ++ r) [])
    (ℓ : Expr.Labels R.Perms R.readerCount (Expr.comp (Expr.tensor (Expr.tensor (Expr.id l)
      (hk ▸ Expr.coupon k : Expr R.signature (R.signature.input k) [])) (Expr.id r)) rest))
    (x : R.Reg × WordIdx R.letterDim ((l ++ R.signature.input k) ++ r) → L.K) :
    R.spineMK laws N κ _ ℓ x 0 = reducedOperator (padState (embFin (R.card_capLayerK_le N k hN))
      (keyState () κ (R.passedState laws l (R.signature.input k) r x))) := by
  have hfit := R.card_capLayerK_le N k hN
  simp only [spineMK, layerMK, hfit, dite_true]
  exact gramPart_of_isGram (isGram_reducedOperator _)

open Classical in
include hN in
/-- **The kernel along a cap system with keys**: `Tr(M M')` is the kernel of the passed states when the keys
agree, zero otherwise. -/
theorem trace_spineMK_mul {w : List (Fin R.letters)} {c : Expr R.signature w []} (hc : IsCapSystem c) :
    ∀ j < R.capCount c, ∀ (κ κ' : Λ) (ℓ ℓ' : Expr.Labels R.Perms R.readerCount c)
      (x x' : R.Reg × WordIdx R.letterDim w → L.K),
      (R.spineMK laws N κ c ℓ x j * R.spineMK laws N κ' c ℓ' x' j).trace =
        if κ = κ' then R.spineK0 laws c ℓ x ℓ' x' j else 0 := by
  induction hc with
  | done => intro j hj; simp [capCount] at hj
  | @cap l r k hk rest _ ih =>
    intro j hj κ κ' ℓ ℓ' x x'
    cases j with
    | zero =>
      rw [R.spineMK_cap_zero laws hN κ k hk rest ℓ x, R.spineMK_cap_zero laws hN κ' k hk rest ℓ' x',
        trace_reducedOperator_padState, trace_reducedOperator_keyState]
      simp only [spineK0, layerK0, true_and]
      rw [nnPart_of_nonneg (IsGram.trace_mul_nonneg (isGram_reducedOperator _) (isGram_reducedOperator _))]
    | succ j =>
      simp only [spineMK, spineK0]
      exact ih j (by simpa [capCount] using hj) κ κ' _ _ _ _

include hN in
/-- **The trace of the reduced operator with a key is the squared norm of the state.** -/
theorem trace_spineMK {w : List (Fin R.letters)} {c : Expr R.signature w []} (hc : IsCapSystem c) :
    ∀ j < R.capCount c, ∀ (κ : Λ) (ℓ : Expr.Labels R.Perms R.readerCount c)
      (x : R.Reg × WordIdx R.letterDim w → L.K),
      (R.spineMK laws N κ c ℓ x j).trace = L.complexEmbedding (R.normSqL (R.spineState laws c ℓ x j).2) := by
  induction hc with
  | done => intro j hj; simp [capCount] at hj
  | @cap l r k hk rest _ ih =>
    intro j hj κ ℓ x
    cases j with
    | zero =>
      rw [R.spineMK_cap_zero laws hN κ k hk rest ℓ x, trace_reducedOperator_padState_self,
        trace_reducedOperator_keyState_self, trace_reducedOperator_passedState]
      simp only [spineState]
      unfold normSqL
      congr 2
    | succ j =>
      simp only [spineMK, spineState]
      exact ih j (by simpa [capCount] using hj) κ _ _

end CapSystem

/-! ### The key and the positive matrix of a cap test -/

section Keys

variable {Λ : Type} [Fintype Λ] [DecidableEq Λ]

open Classical in
/-- **The positive matrix of the cap test of a cap layer**: on the block of the key `κ₁`, the square of the cap
coupon at its labels. -/
def layerGK (N : ℕ) (κ₁ : Λ) : ∀ {u v : List (Fin R.letters)} (m : Expr R.signature u v),
    Expr.Labels R.Perms R.readerCount m → Matrix (Fin N) (Fin N) ℂ
  | _, _, .tensor (.tensor (.id _) (u' := u₀) X) (.id _), lab =>
      if h : Fintype.card (Unit × Λ × (R.Reg × WordIdx R.letterDim u₀)) ≤ N then
        (padMap (embFin h) (keyMap (Κ := Unit) (fun _ => true)
          (fun κ : Λ => if κ = κ₁ then R.capMaps laws X lab.2.1.2.2 else 0)))ᴴ *
        padMap (embFin h) (keyMap (Κ := Unit) (fun _ => true)
          (fun κ : Λ => if κ = κ₁ then R.capMaps laws X lab.2.1.2.2 else 0))
      else 0
  | _, _, _, _ => 0

/-- The positive matrix of the `j`-th cap test of the spine. -/
def spineGK (N : ℕ) (κ₁ : Λ) : ∀ {u v : List (Fin R.letters)} (c : Expr R.signature u v),
    Expr.Labels R.Perms R.readerCount c → ℕ → Matrix (Fin N) (Fin N) ℂ
  | _, _, .comp m _, ℓ, 0 => R.layerGK laws N κ₁ m ℓ.2.1
  | _, _, .comp _ rest, ℓ, j + 1 => spineGK N κ₁ rest ℓ.2.2 j
  | _, _, _, _, _ => 0

end Keys

variable {R laws} in
/-- The raw keys of the next bounded interval: six blocks of legs of the width of a slot permutation. -/
abbrev CapKeyT {q : ℕ} (CL : RecordCodeLegs R laws q) : Type :=
  Fin 6 → Option (Fin CL.resWord.length → Fin q)

section Legs

variable {laws}
variable {d q : ℕ} (code : R.Perms ↪ Fin d) (hr : ∀ a, R.readerCount a ≤ d) (CL : RecordCodeLegs R laws q)

/-- **The number of labels of the prefix before the `j`-th cap**: the labels of the first `j + 1` nodes and the
comp label after them. -/
def capPre (e : Expr R.signature [] []) (j : ℕ) : ℕ := R.spineOffset e (j + 1) + 1

open Classical in
/-- **The raw key of the next bounded interval**: the legs of the six positions after the prefix, each read when
it has the width of a slot permutation. -/
def capKey (e : Expr R.signature [] []) (j : ℕ) (t : Fin (R.legArity laws CL e) → Fin q) : CapKeyT CL :=
  fun i => if h : R.capPre e j + i < Expr.arity e then
    if h' : CL.termWidth e ⟨_, h⟩ = CL.resWord.length then
      some fun k => blocksOf (CL.termWidth e) t ⟨_, h⟩ (Fin.cast h'.symm k) else none
    else none

open Classical in
/-- **The labels read before the `j`-th cap**: labels whose codes on the prefix are the blocks of the tuple and
whose later codes are those of fixed labels. -/
def capLabels (e : Expr R.signature [] []) (j : ℕ) (t : Fin (R.legArity laws CL e) → Fin q) :
    Option (Expr.Labels R.Perms R.readerCount e) :=
  if hn : Nonempty (Expr.Labels R.Perms R.readerCount e) then
    if h : ∃ ℓ : Expr.Labels R.Perms R.readerCount e,
        (∀ i : Fin (Expr.arity e), i.val < R.capPre e j →
          CL.termBlocks code e i (Expr.codeTuple code hr e ℓ i) = some (blocksOf (CL.termWidth e) t i)) ∧
        ∀ i : Fin (Expr.arity e), R.capPre e j ≤ i.val →
          Expr.codeTuple code hr e ℓ i = Expr.codeTuple code hr e (Classical.choice hn) i
    then some (Classical.choose h) else none
  else none

/-- The bound on the reduced operators of the local caps. -/
def capBoundL : ℕ :=
  Fintype.card (CapKeyT CL) * Finset.univ.sup fun k : Fin R.signature.coupons =>
    Fintype.card (R.Reg × WordIdx R.letterDim (R.signature.input k))

open Classical in
/-- **The reduced operator before the `j`-th cap, read locally on legs**: at the labels read before the cap, when
the last label of the prefix is `1` and the root carries `1` (`σ = π_1^*` at the root), the sum over the columns of
`L_h` of the reduced operators of the passed spine states, in the block of the raw key; zero when the prefix is not
read. -/
def capMLoc (e : Expr R.signature [] []) (j : ℕ) (t : Fin (R.legArity laws CL e) → Fin q) :
    Matrix (Fin (R.capBoundL CL)) (Fin (R.capBoundL CL)) ℂ :=
  match R.capLabels code hr CL e j t with
  | some ℓ => if (Expr.encode code hr e ℓ)[R.spineOffset e (j + 1)]? = some (code 1) ∧ R.topLabel e ℓ = 1 then
      ∑ s, R.spineMK laws (R.capBoundL CL) (R.capKey CL e j t) e ℓ (R.rootStart s) (j + 1) else 0
  | none => 0

open Classical in
/-- Labels whose codes at the node of the `j`-th cap (the last comp label of the prefix and the next bounded
interval) are `code 1`. -/
def capOnes (e : Expr R.signature [] []) (j : ℕ) : Option (Expr.Labels R.Perms R.readerCount e) :=
  if h : ∃ ℓ : Expr.Labels R.Perms R.readerCount e, ∀ i : Fin (Expr.arity e),
      R.capPre e j ≤ i.val + 1 → i.val < R.capPre e j + 6 → Expr.codeTuple code hr e ℓ i = code 1
  then some (Classical.choose h) else none

/-- **The positive matrix of the `j`-th local cap test**: the square of the cap coupon at the label `1` on the
block of the key of the labels `1`. -/
def capGLoc (e : Expr R.signature [] []) (j : ℕ) : Matrix (Fin (R.capBoundL CL)) (Fin (R.capBoundL CL)) ℂ :=
  match R.capOnes code hr e j with
  | some ℓ => R.spineGK laws (R.capBoundL CL) (R.capKey CL e j (CL.legTuple code hr e ℓ)) e ℓ (j + 1)
  | none => 0

open Classical in
/-- **The kernel of the passed states before the `j`-th cap on doubled tuples of legs.** -/
def capK0Loc (e : Expr R.signature [] []) (j : ℕ)
    (u : Fin (R.legArity laws CL e + R.legArity laws CL e) → Fin q) : ℂ :=
  match R.capLabels code hr CL e j (fun i => u (Fin.castAdd _ i)),
      R.capLabels code hr CL e j (fun i => u (Fin.natAdd _ i)) with
  | some ℓ, some ℓ' =>
      if ((Expr.encode code hr e ℓ)[R.spineOffset e (j + 1)]? = some (code 1) ∧ R.topLabel e ℓ = 1) ∧
          ((Expr.encode code hr e ℓ')[R.spineOffset e (j + 1)]? = some (code 1) ∧ R.topLabel e ℓ' = 1) then
        ∑ s, ∑ s', R.spineK0 laws e ℓ (R.rootStart s) ℓ' (R.rootStart s') (j + 1) else 0
  | _, _ => 0

/-- **The window of the `j`-th local cap**: the raw keys agree. -/
def CapWindowLoc (e : Expr R.signature [] []) (j : ℕ) (a b : Fin (R.legArity laws CL e) → Fin q) : Prop :=
  R.capKey CL e j a = R.capKey CL e j b

/-- **The key positions of the `j`-th cap**: the positions among the six after the prefix that have the width of a
slot permutation. -/
def CapKeyPos (e : Expr R.signature [] []) (j : ℕ) (p : Fin (Expr.arity e)) : Prop :=
  ∃ i : Fin 6, p.val = R.capPre e j + i ∧ CL.termWidth e p = CL.resWord.length

open Classical in
/-- **The local cap order as local steps** (for Lemma 15.23): before the `j`-th cap the positions of the prefix are
read and the raw key is read on the six positions after it; the conditions are the last label of the prefix and the
root label `1`; the keyed operator is the sum over the columns of `L_h` of the reduced operators of the passed spine
states; the test is the square of the cap coupon at the labels `1`; the kernel is that of the passed spine states. -/
def capData (e : Expr R.signature [] []) : StepData code hr CL e (CapKeyT CL) (R.capBoundL CL) where
  steps := R.capSteps e
  pre j i := i.val < R.capPre e j
  keyPos j := R.CapKeyPos CL e j
  key j := R.capKey CL e j
  cond j ℓ := (Expr.encode code hr e ℓ)[R.spineOffset e (j + 1)]? = some (code 1) ∧ R.topLabel e ℓ = 1
  MK j κ ℓ := ∑ s, R.spineMK laws (R.capBoundL CL) κ e ℓ (R.rootStart s) (j + 1)
  G j := R.capGLoc code hr CL e j
  K0 j ℓ ℓ' := ∑ s, ∑ s', R.spineK0 laws e ℓ (R.rootStart s) ℓ' (R.rootStart s') (j + 1)

/-- The cap labels are those of the cap data. -/
theorem capLabels_eq_data (e : Expr R.signature [] []) (j : ℕ) (t : Fin (R.legArity laws CL e) → Fin q) :
    R.capLabels code hr CL e j t = (R.capData code hr CL e).labels j t := by
  unfold capLabels StepData.labels
  simp only [capData, not_lt]

/-- The cap key is that of the cap data. -/
theorem capKey_eq_data (e : Expr R.signature [] []) (j : ℕ) (t : Fin (R.legArity laws CL e) → Fin q) :
    R.capKey CL e j t = (R.capData code hr CL e).key j t :=
  rfl

/-- The local cap matrices are those of the cap data. -/
theorem capMLoc_eq_data (e : Expr R.signature [] []) :
    R.capMLoc code hr CL e = (R.capData code hr CL e).mLoc := by
  funext j t
  unfold capMLoc StepData.mLoc
  rw [R.capLabels_eq_data code hr CL, R.capKey_eq_data code hr CL]
  rcases hℓ : (R.capData code hr CL e).labels j t with _ | ℓ
  · rfl
  · dsimp only
    by_cases h : (R.capData code hr CL e).cond j ℓ
    · rw [ite_eq_left h, ite_eq_left (show (Expr.encode code hr e ℓ)[R.spineOffset e (j + 1)]? = some (code 1) ∧
        R.topLabel e ℓ = 1 from h)]
      rfl
    · rw [ite_eq_right h, ite_eq_right (show ¬ ((Expr.encode code hr e ℓ)[R.spineOffset e (j + 1)]? = some (code 1) ∧
        R.topLabel e ℓ = 1) from h)]

/-- The local cap constants are those of the cap data. -/
theorem capK0Loc_eq_data (e : Expr R.signature [] []) :
    R.capK0Loc code hr CL e = (R.capData code hr CL e).k0Loc := by
  funext j u
  unfold capK0Loc StepData.k0Loc
  rw [R.capLabels_eq_data code hr CL, R.capLabels_eq_data code hr CL]
  rcases h1 : (R.capData code hr CL e).labels j (fun i => u (Fin.castAdd _ i)) with _ | ℓ <;>
    rcases h2 : (R.capData code hr CL e).labels j (fun i => u (Fin.natAdd _ i)) with _ | ℓ'
  · rfl
  · rfl
  · rfl
  · dsimp only
    by_cases h : (R.capData code hr CL e).cond j ℓ ∧ (R.capData code hr CL e).cond j ℓ'
    · rw [ite_eq_left h, ite_eq_left (show ((Expr.encode code hr e ℓ)[R.spineOffset e (j + 1)]? = some (code 1) ∧
        R.topLabel e ℓ = 1) ∧ ((Expr.encode code hr e ℓ')[R.spineOffset e (j + 1)]? = some (code 1) ∧
        R.topLabel e ℓ' = 1) from h)]
      rfl
    · rw [ite_eq_right h, ite_eq_right (show ¬ (((Expr.encode code hr e ℓ)[R.spineOffset e (j + 1)]? = some (code 1) ∧
        R.topLabel e ℓ = 1) ∧ ((Expr.encode code hr e ℓ')[R.spineOffset e (j + 1)]? = some (code 1) ∧
        R.topLabel e ℓ' = 1)) from h)]

/-- The local cap window is that of the cap data. -/
theorem capWindowLoc_eq_data (e : Expr R.signature [] []) (j : ℕ) (a b : Fin (R.legArity laws CL e) → Fin q) :
    R.CapWindowLoc CL e j a b ↔ (R.capData code hr CL e).WindowLoc j a b := by
  unfold CapWindowLoc StepData.WindowLoc
  rw [R.capKey_eq_data code hr CL, R.capKey_eq_data code hr CL]

end Legs

section LegFacts

variable {laws}
variable {d q : ℕ} (code : R.Perms ↪ Fin d) (hr : ∀ a, R.readerCount a ≤ d) (CL : RecordCodeLegs R laws q)

/-- A bound on the local cap bound. -/
theorem capBoundL_le : Fintype.card (CapKeyT CL) * Finset.univ.sup (fun k : Fin R.signature.coupons =>
    Fintype.card (R.Reg × WordIdx R.letterDim (R.signature.input k))) ≤ R.capBoundL CL := le_rfl

/-- The local cap matrices are Gram matrices. -/
theorem isGram_capMLoc (e : Expr R.signature [] []) (j : ℕ) (t : Fin (R.legArity laws CL e) → Fin q) :
    IsGram (R.capMLoc code hr CL e j t) := by
  rw [capMLoc_eq_data]
  exact (R.capData code hr CL e).isGram_mLoc j (fun κ ℓ => by
    show IsGram (∑ s, R.spineMK laws (R.capBoundL CL) κ e ℓ (R.rootStart s) (j + 1))
    exact CapBlocks.isGram_sum _ _ fun s _ => R.isGram_spineMK laws _ _ _ _ _ _) t

open Classical in
/-- **The keyed operators before a cap of a cap system** have the kernel of the passed spine states on equal keys. -/
theorem trace_capData_MK_mul {w : List (Fin R.letters)} (m : Expr R.signature [] w) {c : Expr R.signature w []}
    (hc : IsCapSystem c) {j : ℕ} (hj : j < R.capCount c) (κ κ' : CapKeyT CL)
    (ℓ ℓ' : Expr.Labels R.Perms R.readerCount (Expr.comp m c)) :
    ((R.capData code hr CL (Expr.comp m c)).MK j κ ℓ * (R.capData code hr CL (Expr.comp m c)).MK j κ' ℓ').trace =
      if κ = κ' then (R.capData code hr CL (Expr.comp m c)).K0 j ℓ ℓ' else 0 := by
  simp only [capData, Finset.sum_mul, Finset.mul_sum, Matrix.trace_sum]
  split_ifs with hw
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun s' _ => ?_
    simp only [spineMK, spineK0]
    rw [R.trace_spineMK_mul laws (R.capBoundL_le CL) hc j hj]
    simp only [hw, ↓reduceIte]
  · refine (Finset.sum_eq_zero fun s _ => Finset.sum_eq_zero fun s' _ => ?_)
    simp only [spineMK]
    rw [R.trace_spineMK_mul laws (R.capBoundL_le CL) hc j hj]
    simp only [hw, ↓reduceIte]

open Classical in
/-- **The kernel of the local reduced operators** (for Lemma 15.23): `Tr(M_a M_b)` is the kernel of the passed states
on the agreement of the raw keys, zero otherwise. -/
theorem trace_capMLoc_mul {e : Expr R.signature [] []} (he : Bend.ReadRecordShape e) (j : ℕ)
    (hj : j < R.capSteps e) (a b : Fin (R.legArity laws CL e) → Fin q) :
    (R.capMLoc code hr CL e j a * R.capMLoc code hr CL e j b).trace =
      if R.CapWindowLoc CL e j a b then R.capK0Loc code hr CL e j (Fin.append a b) else 0 := by
  obtain ⟨w, t, c, rfl, hc, hcount⟩ := R.capCount_of_shape he
  rw [hcount] at hj
  rw [capMLoc_eq_data, capK0Loc_eq_data,
    (R.capData code hr CL _).trace_mLoc_mul j (R.trace_capData_MK_mul code hr CL _ hc hj) a b]
  by_cases hw : R.CapWindowLoc CL _ j a b
  · rw [ite_eq_left hw, ite_eq_left ((R.capWindowLoc_eq_data code hr CL _ j a b).mp hw)]
  · rw [ite_eq_right hw, ite_eq_right fun h => hw ((R.capWindowLoc_eq_data code hr CL _ j a b).mpr h)]

/-- The local cap constants are nonnegative. -/
theorem capK0Loc_nonneg (e : Expr R.signature [] []) (j : ℕ)
    (u : Fin (R.legArity laws CL e + R.legArity laws CL e) → Fin q) : 0 ≤ R.capK0Loc code hr CL e j u := by
  rw [capK0Loc_eq_data]
  exact (R.capData code hr CL e).k0Loc_nonneg j (fun ℓ ℓ' => by
    show 0 ≤ ∑ s, ∑ s', R.spineK0 laws e ℓ (R.rootStart s) ℓ' (R.rootStart s') (j + 1)
    exact Finset.sum_nonneg fun s _ => Finset.sum_nonneg fun s' _ => R.spineK0_nonneg laws _ _ _ _ _ _) u

/-- Two cap keys agree exactly when the tuples agree on every block of the six coupons after the
    cap prefix whose width is that of the result word. -/
theorem capKey_eq_iff (e : Expr R.signature [] []) (j : ℕ) (a b : Fin (R.legArity laws CL e) → Fin q) :
    R.capKey CL e j a = R.capKey CL e j b ↔
      ∀ (i : Fin 6) (h : R.capPre e j + i < Expr.arity e) (k : Fin (CL.termWidth e ⟨_, h⟩)),
        CL.termWidth e ⟨_, h⟩ = CL.resWord.length →
          a (finSigmaFinEquiv ⟨⟨_, h⟩, k⟩) = b (finSigmaFinEquiv ⟨⟨_, h⟩, k⟩) := by
  constructor
  · intro hab i h k hw
    have := congrFun hab i
    simp only [capKey, h, hw, dite_true, Option.some.injEq] at this
    have := congrFun this (Fin.cast hw k)
    simpa [blocksOf] using this
  · intro hab
    funext i
    unfold capKey
    split_ifs with h hw
    · congr 1
      funext k
      exact hab i h _ hw
    · rfl
    · rfl

/-- **The raw key reads exactly the blocks of the key positions.** -/
theorem capKey_eq_iff_keyPos (e : Expr R.signature [] []) (j : ℕ) (a b : Fin (R.legArity laws CL e) → Fin q) :
    R.capKey CL e j a = R.capKey CL e j b ↔
      ∀ p, R.CapKeyPos CL e j p → blocksOf (CL.termWidth e) a p = blocksOf (CL.termWidth e) b p := by
  rw [capKey_eq_iff]
  constructor
  · rintro H ⟨pv, hpv⟩ ⟨i, hp, hw⟩
    simp only at hp
    subst hp
    funext k
    exact H i hpv k hw
  · intro H i h k hw
    exact congrFun (H ⟨_, h⟩ ⟨i, rfl, hw⟩) k

/-- **Agreement of the raw keys is preserved by every operation** acting coordinatewise. -/
theorem preserves_capWindowLoc (e : Expr R.signature [] []) (j : ℕ) (op : Fin q → Fin q → Fin q → Fin q) :
    PreservesRelation op fun u : Fin (R.legArity laws CL e + R.legArity laws CL e) → Fin q =>
      R.CapWindowLoc CL e j (fun i => u (Fin.castAdd _ i)) (fun i => u (Fin.natAdd _ i)) := by
  have h := preserves_blocks_agree CL (R.CapKeyPos CL e j) op
  intro u v w hu hv hw
  unfold CapWindowLoc at hu hv hw ⊢
  rw [capKey_eq_iff_keyPos] at hu hv hw ⊢
  exact h u v w hu hv hw

end LegFacts

end RecordDatum

end SymPlGH.Evaluation.Odd.Record
