module

public import SymPlGH.Evaluation.Odd.Record.Cap.CapBlockStates
public import SymPlGH.Evaluation.Odd.Record.Cap.CapRuleData
public import SymPlGH.Evaluation.Odd.Record.Cap.CapLocalMix

/-!
# A record read as a sequence of local steps

Section 12 (the local step, including the cap rule: a step applies a map `b_{κ(z)}` to a bounded interval `B` of the
current state `t_j(z) : 1 → A B C`; the key `κ` is a fixed projection onto boundedly many label positions; one can
start at the unit with all labels already present and unused labels free), Lemma 15.23.

The data of a sequence of local steps of a record expression (`StepData`): before each step, the positions of the
labels read so far, the key positions of the step with the key read on their legs, the conditions read before it, the
keyed positive operator of the state before it at given labels, the positive matrix of its test and the kernel of the
states. On legs the labels read so far are decoded from their blocks and the later positions carry fixed labels
(`StepData.labels`); the local operator is the keyed operator at these labels when the conditions hold
(`StepData.mLoc`), and its kernel lives on the agreement of the keys (`StepData.k0Loc`, `StepData.WindowLoc`).
Agreement on the blocks of a set of positions is preserved by every coordinatewise operation
(`preserves_blocks_agree`), and so is the agreement of keys that read exactly these blocks.

The laws of a step source (`StepSource`): two tuples have the same key exactly when they agree on the blocks of the key
positions; the operators are Gram matrices read only on the labels before the step; the labels read before the next
step are those read before this one and the key positions; at given labels the operator after a step is nonzero with
its conditions, at every key, exactly when the conditions before the step hold and its test at the key of the labels
passes; a passing test reads the key of some labels; the kernel lives on equal keys. Then the local operator after a
step is nonzero exactly when the one before it is and its test passes (`StepSource.mLoc_succ_ne_zero_iff`), and the
local operators make a cap order (`StepSource.rule`).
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

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}
variable {d q : ℕ} (code : R.Perms ↪ Fin d) (hr : ∀ a, R.readerCount a ≤ d) (CL : RecordCodeLegs R laws q)

variable (R) in
/-- Two labellings reading the same blocks have the same codes there. -/
theorem codeTuple_eq_of_blocks {e : Expr R.signature [] []} {t : Fin (R.legArity laws CL e) → Fin q}
    {ℓ ℓ' : Expr.Labels R.Perms R.readerCount e} (i : Fin (Expr.arity e))
    (h : CL.termBlocks code e i (Expr.codeTuple code hr e ℓ i) = some (blocksOf (CL.termWidth e) t i))
    (h' : CL.termBlocks code e i (Expr.codeTuple code hr e ℓ' i) = some (blocksOf (CL.termWidth e) t i)) :
    Expr.codeTuple code hr e ℓ i = Expr.codeTuple code hr e ℓ' i :=
  CL.termBlocks_injective code e i _ _ _ h h'

/-- **Agreement on the blocks of a set of positions is preserved by every operation** acting coordinatewise. -/
theorem preserves_blocks_agree {e : Expr R.signature [] []} (P : Fin (Expr.arity e) → Prop)
    (op : Fin q → Fin q → Fin q → Fin q) :
    PreservesRelation op fun u : Fin (R.legArity laws CL e + R.legArity laws CL e) → Fin q =>
      ∀ p, P p → blocksOf (CL.termWidth e) (fun i => u (Fin.castAdd _ i)) p =
        blocksOf (CL.termWidth e) (fun i => u (Fin.natAdd _ i)) p := by
  intro u v w hu hv hw p hp
  funext k
  have e1 := congrFun (hu p hp) k
  have e2 := congrFun (hv p hp) k
  have e3 := congrFun (hw p hp) k
  simp only [blocksOf] at e1 e2 e3 ⊢
  rw [e1, e2, e3]

/-- **Survival along local operators**: when the support before a step is where the local operator is nonzero, the
support after it is where the test of the step passes. -/
theorem capSupport_succ_iff_trace {n N : ℕ} {start : (Fin n → Fin q) → Prop}
    {M : ℕ → (Fin n → Fin q) → Matrix (Fin N) (Fin N) ℂ} {G : ℕ → Matrix (Fin N) (Fin N) ℂ} {j : ℕ}
    {z : Fin n → Fin q} (h : capSupport start (fun j z => (M j z * G j).trace ≠ 0) j z ↔ M j z ≠ 0) :
    capSupport start (fun j z => (M j z * G j).trace ≠ 0) (j + 1) z ↔ (M j z * G j).trace ≠ 0 := by
  rw [capSupport_succ]
  simp only
  rw [h]
  refine ⟨fun h' => h'.2, fun h' => ⟨fun h0 => h' ?_, h'⟩⟩
  rw [h0, Matrix.zero_mul, Matrix.trace_zero]

/-- **The data of a record read as local steps**: the positions read before each step, the key positions of the step
with the key read on their legs, the conditions read before it, the keyed positive operator before it, the positive
matrix of its test and the kernel of the states before it. The labels are coded by `code` and read on the legs of
`CL`. -/
structure StepData (code : R.Perms ↪ Fin d) (hr : ∀ a, R.readerCount a ≤ d) (CL : RecordCodeLegs R laws q)
    (e : Expr R.signature [] []) (Κ : Type) (N : ℕ) where
  steps : ℕ
  pre : ℕ → Fin (Expr.arity e) → Prop
  keyPos : ℕ → Fin (Expr.arity e) → Prop
  key : ℕ → (Fin (R.legArity laws CL e) → Fin q) → Κ
  cond : ℕ → Expr.Labels R.Perms R.readerCount e → Prop
  MK : ℕ → Κ → Expr.Labels R.Perms R.readerCount e → Matrix (Fin N) (Fin N) ℂ
  G : ℕ → Matrix (Fin N) (Fin N) ℂ
  K0 : ℕ → Expr.Labels R.Perms R.readerCount e → Expr.Labels R.Perms R.readerCount e → ℂ

namespace StepData

variable {code hr CL}
variable {e : Expr R.signature [] []} {Κ : Type} {N : ℕ} (D : StepData code hr CL e Κ N)

open Classical in
/-- **The labels read before the `j`-th step**: labels whose codes on the positions read so far are the blocks of
the tuple and whose later codes are those of fixed labels. -/
def labels (j : ℕ) (t : Fin (R.legArity laws CL e) → Fin q) : Option (Expr.Labels R.Perms R.readerCount e) :=
  if hn : Nonempty (Expr.Labels R.Perms R.readerCount e) then
    if h : ∃ ℓ : Expr.Labels R.Perms R.readerCount e,
        (∀ i, D.pre j i →
          CL.termBlocks code e i (Expr.codeTuple code hr e ℓ i) = some (blocksOf (CL.termWidth e) t i)) ∧
        ∀ i, ¬ D.pre j i → Expr.codeTuple code hr e ℓ i = Expr.codeTuple code hr e (Classical.choice hn) i
    then some (Classical.choose h) else none
  else none

open Classical in
/-- **The local operator before the `j`-th step**: the keyed operator at the labels read so far, in the block of the
key, when the conditions hold; zero when the labels are not read. -/
def mLoc (j : ℕ) (t : Fin (R.legArity laws CL e) → Fin q) : Matrix (Fin N) (Fin N) ℂ :=
  match D.labels j t with
  | some ℓ => if D.cond j ℓ then D.MK j (D.key j t) ℓ else 0
  | none => 0

open Classical in
/-- **The kernel before the `j`-th step on doubled tuples of legs.** -/
def k0Loc (j : ℕ) (u : Fin (R.legArity laws CL e + R.legArity laws CL e) → Fin q) : ℂ :=
  match D.labels j (fun i => u (Fin.castAdd _ i)),
      D.labels j (fun i => u (Fin.natAdd _ i)) with
  | some ℓ, some ℓ' => if D.cond j ℓ ∧ D.cond j ℓ' then D.K0 j ℓ ℓ' else 0
  | _, _ => 0

/-- **The window of the `j`-th step**: the keys agree. -/
def WindowLoc (j : ℕ) (a b : Fin (R.legArity laws CL e) → Fin q) : Prop := D.key j a = D.key j b

/-- A labelling returned by step `j` matches the leg blocks on the read terms and agrees with the default labelling
elsewhere. -/
theorem labels_spec {j : ℕ} {t : Fin (R.legArity laws CL e) → Fin q} {ℓ : Expr.Labels R.Perms R.readerCount e}
    (h : D.labels j t = some ℓ) :
    ∃ hn : Nonempty (Expr.Labels R.Perms R.readerCount e),
      (∀ i, D.pre j i →
        CL.termBlocks code e i (Expr.codeTuple code hr e ℓ i) = some (blocksOf (CL.termWidth e) t i)) ∧
      ∀ i, ¬ D.pre j i → Expr.codeTuple code hr e ℓ i = Expr.codeTuple code hr e (Classical.choice hn) i := by
  unfold labels at h
  split_ifs at h with hn hex
  cases h
  exact ⟨hn, Classical.choose_spec hex⟩

/-- Step `j` returns a labelling when some labelling matches the leg blocks on the read terms and agrees with the
default elsewhere. -/
theorem labels_isSome {j : ℕ} {t : Fin (R.legArity laws CL e) → Fin q}
    (hn : Nonempty (Expr.Labels R.Perms R.readerCount e)) (ℓ : Expr.Labels R.Perms R.readerCount e)
    (h1 : ∀ i, D.pre j i →
      CL.termBlocks code e i (Expr.codeTuple code hr e ℓ i) = some (blocksOf (CL.termWidth e) t i))
    (h2 : ∀ i, ¬ D.pre j i → Expr.codeTuple code hr e ℓ i = Expr.codeTuple code hr e (Classical.choice hn) i) :
    ∃ ℓ', D.labels j t = some ℓ' := by
  unfold labels
  have hex : ∃ ℓ : Expr.Labels R.Perms R.readerCount e,
      (∀ i, D.pre j i →
        CL.termBlocks code e i (Expr.codeTuple code hr e ℓ i) = some (blocksOf (CL.termWidth e) t i)) ∧
      ∀ i, ¬ D.pre j i → Expr.codeTuple code hr e ℓ i = Expr.codeTuple code hr e (Classical.choice hn) i :=
    ⟨ℓ, h1, h2⟩
  simp only [hn, hex, dite_true]
  exact ⟨_, rfl⟩

/-- **The local operator is nonzero** exactly when the labels before the step are read, the conditions hold and the
keyed operator at the key is nonzero. -/
theorem mLoc_ne_zero_iff (j : ℕ) (t : Fin (R.legArity laws CL e) → Fin q) :
    D.mLoc j t ≠ 0 ↔
      ∃ ℓ, D.labels j t = some ℓ ∧ D.cond j ℓ ∧ D.MK j (D.key j t) ℓ ≠ 0 := by
  classical
  unfold mLoc
  rcases hℓ : D.labels j t with _ | ℓ
  · simp
  · simp only [Option.some.injEq, exists_eq_left']
    by_cases hc : D.cond j ℓ
    · simp only [hc, ↓reduceIte, true_and]
    · simp [hc]

/-- **The test of the local operator** is nonzero exactly when the labels before the step are read, the conditions
hold and the test of the keyed operator at the key is nonzero. -/
theorem trace_mLoc_G_ne_zero_iff (j : ℕ) (t : Fin (R.legArity laws CL e) → Fin q) :
    (D.mLoc j t * D.G j).trace ≠ 0 ↔
      ∃ ℓ, D.labels j t = some ℓ ∧ D.cond j ℓ ∧
        (D.MK j (D.key j t) ℓ * D.G j).trace ≠ 0 := by
  classical
  unfold mLoc
  rcases hℓ : D.labels j t with _ | ℓ
  · simp
  · simp only [Option.some.injEq, exists_eq_left']
    by_cases hc : D.cond j ℓ
    · simp only [hc, ↓reduceIte, true_and]
    · simp [hc]

/-- **Agreement of the keys is preserved by every operation** acting coordinatewise, when the key of the step reads
exactly the blocks of its key positions. -/
theorem preserves_windowLoc (j : ℕ)
    (hkey : ∀ a b, D.key j a = D.key j b ↔
      ∀ p, D.keyPos j p → blocksOf (CL.termWidth e) a p = blocksOf (CL.termWidth e) b p)
    (op : Fin q → Fin q → Fin q → Fin q) :
    PreservesRelation op fun u : Fin (R.legArity laws CL e + R.legArity laws CL e) → Fin q =>
      D.WindowLoc j (fun i => u (Fin.castAdd _ i)) (fun i => u (Fin.natAdd _ i)) := by
  have h := preserves_blocks_agree CL (D.keyPos j) op
  intro u v w hu hv hw
  unfold WindowLoc at hu hv hw ⊢
  rw [hkey] at hu hv hw ⊢
  exact h u v w hu hv hw

/-- The local matrix of step `j` is a Gram matrix when all its blocks are. -/
theorem isGram_mLoc (j : ℕ) (hgram : ∀ κ ℓ, IsGram (D.MK j κ ℓ)) (t : Fin (R.legArity laws CL e) → Fin q) :
    IsGram (D.mLoc j t) := by
  unfold mLoc
  split
  · split_ifs
    · exact hgram _ _
    · exact IsGram.zero
  · exact IsGram.zero

open Classical in
/-- **The kernel of the local operators** (Section 15): when the keyed operators have the kernel `K0` on equal keys,
`Tr(M_a M_b)` is the kernel of the states on the agreement of the keys, zero otherwise. -/
theorem trace_mLoc_mul [DecidableEq Κ] (j : ℕ)
    (hker : ∀ κ κ' ℓ ℓ', (D.MK j κ ℓ * D.MK j κ' ℓ').trace = if κ = κ' then D.K0 j ℓ ℓ' else 0)
    (a b : Fin (R.legArity laws CL e) → Fin q) :
    (D.mLoc j a * D.mLoc j b).trace = if D.WindowLoc j a b then D.k0Loc j (Fin.append a b) else 0 := by
  have hl : (fun i => Fin.append a b (Fin.castAdd _ i)) = a := funext fun i => Fin.append_left a b i
  have hr' : (fun i => Fin.append a b (Fin.natAdd _ i)) = b := funext fun i => Fin.append_right a b i
  unfold k0Loc WindowLoc
  simp only [hl, hr']
  unfold mLoc
  rcases D.labels j a with _ | ℓ
  · simp
  rcases D.labels j b with _ | ℓ'
  · simp
  simp only
  by_cases h1 : D.cond j ℓ
  · by_cases h2 : D.cond j ℓ'
    · simp only [h1, h2, and_self, ↓reduceIte]
      exact hker _ _ ℓ ℓ'
    · simp [h1, h2]
  · simp [h1]

/-- The local kernel of step `j` is nonnegative when all its values are. -/
theorem k0Loc_nonneg (j : ℕ) (hK : ∀ ℓ ℓ', 0 ≤ D.K0 j ℓ ℓ')
    (u : Fin (R.legArity laws CL e + R.legArity laws CL e) → Fin q) : 0 ≤ D.k0Loc j u := by
  unfold k0Loc
  split
  · split_ifs
    · exact hK _ _
    · exact le_rfl
  · exact le_rfl

end StepData

/-- **A step source**: the data of a record read as local steps with the laws of the local steps
(Section 12 and Lemma 15.23). -/
structure StepSource (code : R.Perms ↪ Fin d) (hr : ∀ a, R.readerCount a ≤ d) (CL : RecordCodeLegs R laws q)
    (e : Expr R.signature [] []) (Κ : Type) [DecidableEq Κ] (N : ℕ) extends StepData code hr CL e Κ N where
  key_eq_iff : ∀ j a b, key j a = key j b ↔
    ∀ p, keyPos j p → blocksOf (CL.termWidth e) a p = blocksOf (CL.termWidth e) b p
  gram : ∀ j κ ℓ, IsGram (MK j κ ℓ)
  local_ : ∀ j (ℓ ℓ' : Expr.Labels R.Perms R.readerCount e),
    (∀ i, pre j i → Expr.codeTuple code hr e ℓ i = Expr.codeTuple code hr e ℓ' i) →
      (cond j ℓ ↔ cond j ℓ') ∧ ∀ κ, MK j κ ℓ = MK j κ ℓ'
  pre_succ : ∀ j, j + 1 < steps → ∀ i, pre (j + 1) i ↔ pre j i ∨ keyPos j i
  test_key : ∀ j, j < steps → ∀ κ ℓ, (MK j κ ℓ * G j).trace ≠ 0 →
    ∃ ℓk : Expr.Labels R.Perms R.readerCount e, κ = key j (CL.legTuple code hr e ℓk)
  step : ∀ j, j + 1 < steps → ∀ (ℓ : Expr.Labels R.Perms R.readerCount e) κ,
    (cond (j + 1) ℓ ∧ MK (j + 1) κ ℓ ≠ 0) ↔
      (cond j ℓ ∧ (MK j (key j (CL.legTuple code hr e ℓ)) ℓ * G j).trace ≠ 0)
  kernel : ∀ j, j < steps → ∀ κ κ' ℓ ℓ', (MK j κ ℓ * MK j κ' ℓ').trace = if κ = κ' then K0 j ℓ ℓ' else 0
  K0_nonneg : ∀ j ℓ ℓ', 0 ≤ K0 j ℓ ℓ'

namespace StepSource

variable {code hr CL}
variable {e : Expr R.signature [] []} {Κ : Type} [DecidableEq Κ] {N : ℕ} (S : StepSource code hr CL e Κ N)

/-- **The key of labels reading the blocks of a tuple at the key positions is the key of the tuple.** -/
theorem key_eq_legTuple {j : ℕ} {t : Fin (R.legArity laws CL e) → Fin q}
    {ℓ : Expr.Labels R.Perms R.readerCount e}
    (h : ∀ p, S.keyPos j p →
      CL.termBlocks code e p (Expr.codeTuple code hr e ℓ p) = some (blocksOf (CL.termWidth e) t p)) :
    S.key j t = S.key j (CL.legTuple code hr e ℓ) :=
  (S.key_eq_iff j _ _).mpr fun p hp =>
    Option.some.inj ((h p hp).symm.trans (CL.decodes_legTuple code hr e ℓ p))

/-- **One local step** (Lemma 15.23 and Section 12): the local operator after the `j`-th step is nonzero exactly
when the one before it is and the test of the step passes. -/
theorem mLoc_succ_ne_zero_iff (j : ℕ) (hj : j + 1 < S.steps) (t : Fin (R.legArity laws CL e) → Fin q) :
    S.mLoc (j + 1) t ≠ 0 ↔
      S.mLoc j t ≠ 0 ∧ (S.mLoc j t * S.G j).trace ≠ 0 := by
  classical
  have hpre : ∀ i, S.pre j i → S.pre (j + 1) i := fun i hi => (S.pre_succ j hj i).mpr (Or.inl hi)
  constructor
  · intro h
    obtain ⟨ℓ', hℓ', hc', hM'⟩ := (S.mLoc_ne_zero_iff (j + 1) t).mp h
    obtain ⟨hcj, htr'⟩ := (S.step j hj ℓ' _).mp ⟨hc', hM'⟩
    obtain ⟨hn, hdec', -⟩ := S.labels_spec hℓ'
    have hkey : S.key j t = S.key j (CL.legTuple code hr e ℓ') :=
      S.key_eq_legTuple fun p hp => hdec' p ((S.pre_succ j hj p).mpr (Or.inr hp))
    -- the labels before the step: those of `ℓ'` on the positions read so far
    obtain ⟨ℓm, hm⟩ := exists_codeTuple_mix code hr e
      (fun i => if S.pre j i then ℓ' else Classical.choice hn)
    obtain ⟨ℓ, hℓ⟩ := S.labels_isSome (j := j) (t := t) hn ℓm
      (fun i hi => by rw [hm]; simp only [hi, ↓reduceIte]; exact hdec' i (hpre i hi))
      (fun i hi => by rw [hm]; simp only [hi, ↓reduceIte])
    obtain ⟨_, hdec, -⟩ := S.labels_spec hℓ
    obtain ⟨hcond, hMK⟩ := S.local_ j ℓ ℓ' fun i hi =>
      R.codeTuple_eq_of_blocks code hr CL i (hdec i hi) (hdec' i (hpre i hi))
    have htr : (S.MK j (S.key j t) ℓ * S.G j).trace ≠ 0 := by rw [hMK, hkey]; exact htr'
    refine ⟨(S.mLoc_ne_zero_iff j t).mpr ⟨ℓ, hℓ, hcond.mpr hcj, fun h0 => htr (by rw [h0]; simp)⟩,
      (S.trace_mLoc_G_ne_zero_iff j t).mpr ⟨ℓ, hℓ, hcond.mpr hcj, htr⟩⟩
  · rintro ⟨-, h⟩
    obtain ⟨ℓ, hℓ, hc, htr⟩ := (S.trace_mLoc_G_ne_zero_iff j t).mp h
    obtain ⟨ℓk, hk⟩ := S.test_key j (by omega) _ ℓ htr
    obtain ⟨hn, hdec, -⟩ := S.labels_spec hℓ
    -- at the key positions the tuple reads the codes of `ℓk`
    have hkdec : ∀ p, S.keyPos j p →
        CL.termBlocks code e p (Expr.codeTuple code hr e ℓk p) = some (blocksOf (CL.termWidth e) t p) := by
      intro p hp
      rw [(S.key_eq_iff j _ _).mp hk p hp]
      exact CL.decodes_legTuple code hr e ℓk p
    -- the labels after the step: `ℓ` before it, `ℓk` at the key positions
    obtain ⟨ℓm, hm⟩ := exists_codeTuple_mix code hr e
      (fun i => if S.pre j i then ℓ else if S.keyPos j i then ℓk else Classical.choice hn)
    obtain ⟨ℓ'', hℓ''⟩ := S.labels_isSome (j := j + 1) (t := t) hn ℓm
      (fun i hi => by
        rw [hm]
        by_cases h0 : S.pre j i
        · simp only [h0, ↓reduceIte]
          exact hdec i h0
        · have hk' := ((S.pre_succ j hj i).mp hi).resolve_left h0
          simp only [h0, hk', ↓reduceIte]
          exact hkdec i hk')
      (fun i hi => by
        rw [hm]
        have h0 : ¬ S.pre j i := fun h => hi ((S.pre_succ j hj i).mpr (Or.inl h))
        have h1 : ¬ S.keyPos j i := fun h => hi ((S.pre_succ j hj i).mpr (Or.inr h))
        simp only [h0, h1, ↓reduceIte])
    obtain ⟨_, hdec'', -⟩ := S.labels_spec hℓ''
    obtain ⟨hcond, hMK⟩ := S.local_ j ℓ'' ℓ fun i hi =>
      R.codeTuple_eq_of_blocks code hr CL i (hdec'' i (hpre i hi)) (hdec i hi)
    have hkey'' : S.key j t = S.key j (CL.legTuple code hr e ℓ'') :=
      S.key_eq_legTuple fun p hp => hdec'' p ((S.pre_succ j hj p).mpr (Or.inr hp))
    obtain ⟨hc'', hM''⟩ := (S.step j hj ℓ'' (S.key (j + 1) t)).mpr
      ⟨hcond.mpr hc, by rw [← hkey'', hMK]; exact htr⟩
    exact (S.mLoc_ne_zero_iff (j + 1) t).mpr ⟨ℓ'', hℓ'', hc'', hM''⟩

/-- **The supports along the local steps**: from a start which before the first step is where the first local
operator is nonzero, the support before the `j`-th step is where the local operator is nonzero. -/
theorem capSupport_mLoc (start : (Fin (R.legArity laws CL e) → Fin q) → Prop)
    (hstart : 0 < S.steps → ∀ t, start t ↔ S.mLoc 0 t ≠ 0) :
    ∀ j < S.steps, ∀ t, capSupport start
        (fun j t => (S.mLoc j t * S.G j).trace ≠ 0) j t ↔
      S.mLoc j t ≠ 0
  | 0, hj, t => hstart hj t
  | j + 1, hj, t => by
    rw [capSupport_succ]
    simp only
    rw [capSupport_mLoc start hstart j (by omega) t]
    exact (S.mLoc_succ_ne_zero_iff j hj t).symm

open Classical in
/-- **The cap order of a step source** (Section 12 and Lemma 15.23): positive local operators read only on the
blocks seen before each step, from a start which before the first step is where the first local operator is nonzero. -/
def rule (start : (Fin (R.legArity laws CL e) → Fin q) → Prop)
    (hstart : 0 < S.steps → ∀ t, start t ↔ S.mLoc 0 t ≠ 0) :
    CapRuleData (R.legArity laws CL e) q N where
  tree := start
  pass j t := (S.mLoc j t * S.G j).trace ≠ 0
  steps := S.steps
  M := S.mLoc
  G := S.G
  K0 := S.k0Loc
  window := S.WindowLoc
  gram j t := S.toStepData.isGram_mLoc j (S.gram j) t
  supported j hj t := S.capSupport_mLoc start hstart j hj t
  survive j hj t := capSupport_succ_iff_trace (S.capSupport_mLoc start hstart j hj t)
  passConst j _ a b _ _ hab := by
    change (S.mLoc j a * _).trace ≠ 0 ↔
      (S.mLoc j b * _).trace ≠ 0
    rw [hab]
  kernel j hj a b := S.toStepData.trace_mLoc_mul j (S.kernel j hj) a b
  K0_nonneg j u := S.toStepData.k0Loc_nonneg j (S.K0_nonneg j) u
  window_pres j op := S.toStepData.preserves_windowLoc j (S.key_eq_iff j) op

end StepSource

end RecordDatum

end SymPlGH.Evaluation.Odd.Record
