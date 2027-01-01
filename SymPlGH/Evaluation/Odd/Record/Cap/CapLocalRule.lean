module

public import SymPlGH.Evaluation.Odd.Record.Cap.CapLocalPos

/-!
# The local cap order is a cap rule

See Section 15. The local cap
order of a natural cap system is a record read as local steps (`capSource`): at the labels, the state after the
`j`-th cap is nonzero with the next comp label `1` exactly when the last label before the cap is `1`, the raw key of
the node of the cap is that of the labels `1`, and the cap coupon at these labels does not kill the state
(`capStep_labels`: a natural cap at labels other than `1` vanishes). So the local reduced operator after the `j`-th
cap is nonzero exactly when the one before it is and the cap test passes (`capMLoc_succ_ne_zero_iff`), the step of
every step source. The root label is read on every prefix, so its condition (`σ = π_1^*` at the root) is the same
before and after the cap. With the kernel of the passed states on the agreement of the raw keys
(`trace_capMLoc_mul`), the local cap order is a `CapRuleData` (`capRuleL`).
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

variable {L : ExactFieldPresentation} (R : RecordDatum L) {laws : R.Laws}
variable {d q : ℕ} (code : R.Perms ↪ Fin d) (hr : ∀ a, R.readerCount a ≤ d) (CL : RecordCodeLegs R laws q)

/-! ### Codes and positions -/

/-- The encoded labels at a coupon are its code tuple. -/
theorem getD_encode_eq_codeTuple (e : Expr R.signature [] []) (ℓ : Expr.Labels R.Perms R.readerCount e)
    (i : Fin (Expr.arity e)) : (Expr.encode code hr e ℓ).getD i (code 1) = Expr.codeTuple code hr e ℓ i := by
  simp only [Expr.codeTuple, List.get_eq_getElem]
  exact List.getD_eq_getElem _ _ _

/-- The entries of the encoded labels. -/
theorem getElem?_encode_eq_some (e : Expr R.signature [] []) (ℓ : Expr.Labels R.Perms R.readerCount e)
    (p : ℕ) (hp : p < Expr.arity e) (c : Fin d) :
    (Expr.encode code hr e ℓ)[p]? = some c ↔ (Expr.encode code hr e ℓ).getD p (code 1) = c := by
  have hl : p < (Expr.encode code hr e ℓ).length := by rw [Expr.length_encode]; exact hp
  rw [List.getElem?_eq_getElem hl, List.getD_eq_getElem _ _ hl, Option.some.injEq]

/-- The encoded labels of a composite `m ≫ c`, read on `c`, are shifted by the coupons of `m`. -/
theorem encode_comp_getD_shift {v : List (Fin R.letters)} (m : Expr R.signature [] v) (c : Expr R.signature v [])
    (ℓ : Expr.Labels R.Perms R.readerCount (Expr.comp m c)) (p : ℕ) :
    (Expr.encode code hr _ ℓ).getD (1 + Expr.arity m + p) (code 1) = (Expr.encode code hr c ℓ.2.2).getD p (code 1) := by
  rw [show 1 + Expr.arity m + p = (Expr.arity m + p) + 1 by omega, R.encode_comp_getD_succ code hr,
    List.getD_append_right _ _ _ _ (by rw [Expr.length_encode]; omega), Expr.length_encode,
    Nat.add_sub_cancel_left]

/-- **The first code of the labels is the code of the top label.** -/
theorem getD_encode_zero {u v : List (Fin R.letters)} (e : Expr R.signature u v)
    (ℓ : Expr.Labels R.Perms R.readerCount e) : (Expr.encode code hr e ℓ).getD 0 (code 1) = code (R.topLabel e ℓ) := by
  cases e <;> rfl

/-- Two labellings with the same first code have the same top label. -/
theorem topLabel_eq_of_getD_zero {u v : List (Fin R.letters)} {e : Expr R.signature u v}
    {ℓ ℓ' : Expr.Labels R.Perms R.readerCount e}
    (h : (Expr.encode code hr e ℓ).getD 0 (code 1) = (Expr.encode code hr e ℓ').getD 0 (code 1)) :
    R.topLabel e ℓ = R.topLabel e ℓ' := by
  rw [R.getD_encode_zero code hr, R.getD_encode_zero code hr] at h
  exact code.injective h

omit hr in
/-- The width of a position of the kind of a slot permutation. -/
theorem termWidth_of_kind (e : Expr R.signature [] []) (p : Fin (Expr.arity e)) (hp : Expr.kindAt e p = 0) :
    CL.termWidth e p = CL.resWord.length := by
  simp only [RecordCodeLegs.termWidth, RecordCodeLegs.termKind, RecordCodeLegs.termIdx, hp, Expr.kindShape_zero]
  rfl

/-! ### The labels read before a cap -/

/-- The labels returned by the cap label decoder encode the given legs. -/
theorem capLabels_spec {e : Expr R.signature [] []} {j : ℕ} {t : Fin (R.legArity laws CL e) → Fin q}
    {ℓ : Expr.Labels R.Perms R.readerCount e} (h : R.capLabels code hr CL e j t = some ℓ) :
    ∃ hn : Nonempty (Expr.Labels R.Perms R.readerCount e),
      (∀ i : Fin (Expr.arity e), i.val < R.capPre e j →
        CL.termBlocks code e i (Expr.codeTuple code hr e ℓ i) = some (blocksOf (CL.termWidth e) t i)) ∧
      ∀ i : Fin (Expr.arity e), R.capPre e j ≤ i.val →
        Expr.codeTuple code hr e ℓ i = Expr.codeTuple code hr e (Classical.choice hn) i := by
  rw [capLabels_eq_data] at h
  obtain ⟨hn, h1, h2⟩ := (R.capData code hr CL e).labels_spec h
  exact ⟨hn, h1, fun i hi => h2 i (not_lt.mpr hi)⟩

/-- The cap label decoder succeeds on legs that are the encoding of labels. -/
theorem capLabels_isSome {e : Expr R.signature [] []} {j : ℕ} {t : Fin (R.legArity laws CL e) → Fin q}
    (hn : Nonempty (Expr.Labels R.Perms R.readerCount e)) (ℓ : Expr.Labels R.Perms R.readerCount e)
    (h1 : ∀ i : Fin (Expr.arity e), i.val < R.capPre e j →
      CL.termBlocks code e i (Expr.codeTuple code hr e ℓ i) = some (blocksOf (CL.termWidth e) t i))
    (h2 : ∀ i : Fin (Expr.arity e), R.capPre e j ≤ i.val →
      Expr.codeTuple code hr e ℓ i = Expr.codeTuple code hr e (Classical.choice hn) i) :
    ∃ ℓ', R.capLabels code hr CL e j t = some ℓ' := by
  rw [capLabels_eq_data]
  exact (R.capData code hr CL e).labels_isSome hn ℓ h1 fun i hi => h2 i (not_lt.mp hi)

/-- The labels returned by the cap unit decoder. -/
theorem capOnes_spec {e : Expr R.signature [] []} {j : ℕ} {ℓ₁ : Expr.Labels R.Perms R.readerCount e}
    (h : R.capOnes code hr e j = some ℓ₁) : ∀ i : Fin (Expr.arity e),
      R.capPre e j ≤ i.val + 1 → i.val < R.capPre e j + 6 → Expr.codeTuple code hr e ℓ₁ i = code 1 := by
  unfold capOnes at h
  split_ifs at h with hex
  cases h
  exact Classical.choose_spec hex

/-- The cap unit decoder succeeds when every coupon in the window of the `j`-th cap step has the
    code of the unit. -/
theorem capOnes_isSome {e : Expr R.signature [] []} {j : ℕ} (ℓ : Expr.Labels R.Perms R.readerCount e)
    (h : ∀ i : Fin (Expr.arity e),
      R.capPre e j ≤ i.val + 1 → i.val < R.capPre e j + 6 → Expr.codeTuple code hr e ℓ i = code 1) :
    ∃ ℓ₁, R.capOnes code hr e j = some ℓ₁ := by
  unfold capOnes
  simp only [show ∃ ℓ : Expr.Labels R.Perms R.readerCount e, ∀ i : Fin (Expr.arity e),
    R.capPre e j ≤ i.val + 1 → i.val < R.capPre e j + 6 → Expr.codeTuple code hr e ℓ i = code 1 from ⟨ℓ, h⟩,
    dite_true]
  exact ⟨_, rfl⟩

/-- If the `p`-th kind index of `c` is `0`, then the coupon at position `1 + arity m + p` of the
    composite `m ≫ c` has kind `0`. -/
theorem kindAt_comp_shift {v : List (Fin R.letters)} (m : Expr R.signature [] v) (c : Expr R.signature v [])
    (p : ℕ) (h : 1 + Expr.arity m + p < Expr.arity (Expr.comp m c)) (hk : (Expr.kindIdx c)[p]? = some 0) :
    Expr.kindAt (Expr.comp m c) ⟨1 + Expr.arity m + p, h⟩ = 0 := by
  have hl : (Expr.kindIdx m).length = Expr.arity m := Expr.length_kindIdx m
  have e1 : (Expr.kindIdx (Expr.comp m c))[1 + Expr.arity m + p]? = some 0 := by
    simp only [Expr.kindIdx]
    rw [show 1 + Expr.arity m + p = (Expr.arity m + p) + 1 by omega, List.getElem?_cons_succ,
      List.getElem?_append_right (by omega), hl, Nat.add_sub_cancel_left]
    exact hk
  unfold Expr.kindAt
  simp only [List.get_eq_getElem, Fin.val_cast]
  rw [List.getElem?_eq_getElem (by rw [Expr.length_kindIdx]; exact h)] at e1
  exact Option.some.inj e1

omit hr in
/-- Legs with equal blocks have equal cap keys. -/
theorem capKey_eq_of_blocks {e : Expr R.signature [] []} {j : ℕ} {a b : Fin (R.legArity laws CL e) → Fin q}
    (h : ∀ (i : ℕ), i < 6 → ∀ hi : R.capPre e j + i < Expr.arity e,
      blocksOf (CL.termWidth e) a ⟨_, hi⟩ = blocksOf (CL.termWidth e) b ⟨_, hi⟩) :
    R.capKey CL e j a = R.capKey CL e j b := by
  rw [capKey_eq_iff]
  intro i hi k _
  exact congrFun (h i.val i.isLt hi) k

omit hr in
/-- Legs with equal cap keys have equal blocks. -/
theorem blocks_eq_of_capKey {e : Expr R.signature [] []} {j : ℕ} {a b : Fin (R.legArity laws CL e) → Fin q}
    (h : R.capKey CL e j a = R.capKey CL e j b) (i : ℕ) (hi6 : i < 6) (hi : R.capPre e j + i < Expr.arity e)
    (hw : CL.termWidth e ⟨_, hi⟩ = CL.resWord.length) :
    blocksOf (CL.termWidth e) a ⟨_, hi⟩ = blocksOf (CL.termWidth e) b ⟨_, hi⟩ := by
  rw [capKey_eq_iff] at h
  funext k
  exact h ⟨i, hi6⟩ hi k hw

/-! ### The local operators on the record expression -/

section Record

variable {w : List (Fin R.letters)} (m : Expr R.signature [] w) {c : Expr R.signature w []}

/-- **The node of the `j`-th cap** (the comp label after the prefix and the six positions after it) has positions of
the kind of a slot permutation. -/
theorem kindAt_capNode (hc : IsCapSystem c) {j : ℕ} (hj : j < R.capCount c) (i : ℕ) (hi : i < 7)
    (p : Fin (Expr.arity (Expr.comp m c))) (hp : p.val = 1 + Expr.arity m + R.spineOffset c j + i) :
    Expr.kindAt (Expr.comp m c) p = 0 := by
  obtain ⟨pv, hpv⟩ := p
  simp only at hp
  subst hp
  have hkind := (R.capSystem_positions hc j hj).2.2.2
  have := R.kindAt_comp_shift m c (R.spineOffset c j + i) (by simpa only [Nat.add_assoc] using hpv) (hkind i hi)
  simpa only [Nat.add_assoc] using this

/-- **The conditions before the `j`-th cap**: the last label of the prefix and the root label are `1`. -/
theorem capData_cond_iff (hc : IsCapSystem c) {j : ℕ} (hj : j < R.capCount c)
    (ℓ : Expr.Labels R.Perms R.readerCount (Expr.comp m c)) :
    (R.capData code hr CL (Expr.comp m c)).cond j ℓ ↔
      (Expr.encode code hr _ ℓ).getD (1 + Expr.arity m + R.spineOffset c j) (code 1) = code 1 ∧
        R.topLabel _ ℓ = 1 := by
  have hpos := (R.capSystem_positions hc j hj).2.2.1
  show (Expr.encode code hr _ ℓ)[1 + Expr.arity m + R.spineOffset c j]? = some (code 1) ∧ _ ↔ _
  rw [R.getElem?_encode_eq_some code hr _ ℓ _ (by simp only [Expr.arity]; omega)]

open Classical in
/-- **The keyed operator before the `j`-th cap is nonzero** exactly when some spine state started at a column of
`L_h` is nonzero before the node of the cap, at every key. -/
theorem capData_MK_ne_zero_iff (hc : IsCapSystem c) (j : ℕ) (hj : j < R.capCount c) (κ : CapKeyT CL)
    (ℓ : Expr.Labels R.Perms R.readerCount (Expr.comp m c)) :
    (R.capData code hr CL (Expr.comp m c)).MK j κ ℓ ≠ 0 ↔ ∃ s, R.spineNZ laws (Expr.comp m c) ℓ (R.rootStart s) (j + 1) := by
  show ∑ s, R.spineMK laws (R.capBoundL CL) κ (Expr.comp m c) ℓ (R.rootStart s) (j + 1) ≠ 0 ↔ _
  rw [sum_isGram_ne_zero_iff _ fun s => R.isGram_spineMK laws _ _ _ _ _ _]
  refine exists_congr fun s => ?_
  simp only [spineMK, spineNZ]
  exact R.spineMK_ne_zero_iff laws (R.capBoundL_le CL) hc j hj _ _ _

open Classical in
/-- **The test of the `j`-th cap at the keyed operator** is nonzero exactly when the key is the raw key of the
labels `1` at the node of the cap and the cap coupon at these labels does not kill some spine state. -/
theorem trace_capData_MK_G_ne_zero_iff (hc : IsCapSystem c) (j : ℕ) (hj : j < R.capCount c) (κ : CapKeyT CL)
    (ℓ : Expr.Labels R.Perms R.readerCount (Expr.comp m c)) :
    ((R.capData code hr CL (Expr.comp m c)).MK j κ ℓ * (R.capData code hr CL (Expr.comp m c)).G j).trace ≠ 0 ↔
      ∃ ℓ₁, R.capOnes code hr (Expr.comp m c) j = some ℓ₁ ∧
        κ = R.capKey CL (Expr.comp m c) j (CL.legTuple code hr _ ℓ₁) ∧
        ∃ s, R.spineCapTest laws (Expr.comp m c) ℓ ℓ₁ (R.rootStart s) (j + 1) := by
  show ((∑ s, R.spineMK laws (R.capBoundL CL) κ (Expr.comp m c) ℓ (R.rootStart s) (j + 1)) *
    R.capGLoc code hr CL (Expr.comp m c) j).trace ≠ 0 ↔ _
  unfold capGLoc
  rcases hℓ₁ : R.capOnes code hr (Expr.comp m c) j with _ | ℓ₁
  · simp
  simp only [Option.some.injEq, exists_eq_left']
  rw [Finset.sum_mul, Matrix.trace_sum, sum_nonneg_ne_zero_iff _ fun s => by
    simp only [spineMK, spineGK]
    exact (R.trace_spineMK_spineGK laws (R.capBoundL_le CL) hc j hj _ _ _ _ _).1]
  simp only [spineMK, spineGK]
  constructor
  · rintro ⟨s, hs⟩
    obtain ⟨hk, ht⟩ := (R.trace_spineMK_spineGK laws (R.capBoundL_le CL) hc j hj _ _ _ _ _).2.mp hs
    exact ⟨hk, s, ht⟩
  · rintro ⟨hk, s, ht⟩
    exact ⟨s, (R.trace_spineMK_spineGK laws (R.capBoundL_le CL) hc j hj _ _ _ _ _).2.mpr ⟨hk, ht⟩⟩

/-- **The local reduced operator before the `j`-th cap is nonzero** exactly when the prefix is read, its last label
is `1`, the root carries `1`, and some spine state started at a column of `L_h` is nonzero
(`StepData.mLoc_ne_zero_iff` at `capData`). -/
theorem capMLoc_ne_zero_iff (hc : IsCapSystem c) (j : ℕ) (hj : j < R.capCount c)
    (t : Fin (R.legArity laws CL (Expr.comp m c)) → Fin q) :
    R.capMLoc code hr CL (Expr.comp m c) j t ≠ 0 ↔
      ∃ ℓ, R.capLabels code hr CL (Expr.comp m c) j t = some ℓ ∧
        (Expr.encode code hr _ ℓ).getD (1 + Expr.arity m + R.spineOffset c j) (code 1) = code 1 ∧
        R.topLabel _ ℓ = 1 ∧ ∃ s, R.spineNZ laws (Expr.comp m c) ℓ (R.rootStart s) (j + 1) := by
  rw [capMLoc_eq_data, (R.capData code hr CL _).mLoc_ne_zero_iff j t]
  refine exists_congr fun ℓ => ?_
  rw [← capLabels_eq_data, R.capData_cond_iff code hr CL m hc hj, R.capData_MK_ne_zero_iff code hr CL m hc j hj]
  simp only [and_assoc]

/-- **The trace test of the `j`-th local cap** is nonzero exactly when the prefix is read with last label `1` and
the root carrying `1`, the raw key is that of the labels `1`, and the cap coupon at the labels `1` does not kill some
spine state (`StepData.trace_mLoc_G_ne_zero_iff` at `capData`). -/
theorem trace_capMLoc_capGLoc_ne_zero_iff (hc : IsCapSystem c) (j : ℕ) (hj : j < R.capCount c)
    (t : Fin (R.legArity laws CL (Expr.comp m c)) → Fin q) :
    (R.capMLoc code hr CL (Expr.comp m c) j t * R.capGLoc code hr CL (Expr.comp m c) j).trace ≠ 0 ↔
      ∃ ℓ ℓ₁, R.capLabels code hr CL (Expr.comp m c) j t = some ℓ ∧
        (Expr.encode code hr _ ℓ).getD (1 + Expr.arity m + R.spineOffset c j) (code 1) = code 1 ∧
        R.topLabel _ ℓ = 1 ∧ R.capOnes code hr (Expr.comp m c) j = some ℓ₁ ∧
        R.capKey CL (Expr.comp m c) j t = R.capKey CL (Expr.comp m c) j (CL.legTuple code hr _ ℓ₁) ∧
        ∃ s, R.spineCapTest laws (Expr.comp m c) ℓ ℓ₁ (R.rootStart s) (j + 1) := by
  rw [capMLoc_eq_data]
  change ((R.capData code hr CL _).mLoc j t * (R.capData code hr CL _).G j).trace ≠ 0 ↔ _
  rw [(R.capData code hr CL _).trace_mLoc_G_ne_zero_iff j t]
  constructor
  · rintro ⟨ℓ, hℓ, hc', htr⟩
    obtain ⟨ℓ₁, h₁, hk, hct⟩ := (R.trace_capData_MK_G_ne_zero_iff code hr CL m hc j hj _ ℓ).mp htr
    obtain ⟨h1, h0⟩ := (R.capData_cond_iff code hr CL m hc hj ℓ).mp hc'
    exact ⟨ℓ, ℓ₁, (capLabels_eq_data ..).trans hℓ, h1, h0, h₁, (R.capKey_eq_data code hr CL _ j t).trans hk, hct⟩
  · rintro ⟨ℓ, ℓ₁, hℓ, h1, h0, h₁, hk, hct⟩
    refine ⟨ℓ, (capLabels_eq_data ..).symm.trans hℓ, (R.capData_cond_iff code hr CL m hc hj ℓ).mpr ⟨h1, h0⟩,
      (R.trace_capData_MK_G_ne_zero_iff code hr CL m hc j hj _ ℓ).mpr ⟨ℓ₁, h₁, ?_, hct⟩⟩
    exact (R.capKey_eq_data code hr CL _ j t).symm.trans hk

open Classical in
/-- **One cap at the labels** (natural caps, Lemma 15.23): the state after the `j`-th cap is nonzero with the
next comp label `1` exactly when the last label before the cap is `1`, the raw key of the labels is that of the
labels `1` at the node of the cap, and the cap coupon at these labels does not kill some spine state. -/
theorem capStep_labels (hc : IsCapSystem c) (hnat : R.CapsNatural laws c) (j : ℕ) (hj : j + 1 < R.capCount c)
    (ℓ : Expr.Labels R.Perms R.readerCount (Expr.comp m c)) (κ : CapKeyT CL) :
    (R.capData code hr CL (Expr.comp m c)).cond (j + 1) ℓ ∧ (R.capData code hr CL (Expr.comp m c)).MK (j + 1) κ ℓ ≠ 0 ↔
      (R.capData code hr CL (Expr.comp m c)).cond j ℓ ∧
        ((R.capData code hr CL (Expr.comp m c)).MK j (R.capKey CL (Expr.comp m c) j (CL.legTuple code hr _ ℓ)) ℓ *
          (R.capData code hr CL (Expr.comp m c)).G j).trace ≠ 0 := by
  have hj0 : j < R.capCount c := by omega
  obtain ⟨hwidth, hoff6, hle, hkind⟩ := R.capSystem_positions hc j hj0
  have hshift := R.encode_comp_getD_shift code hr m c
  have hlen : ∀ i < 7, 1 + Expr.arity m + (R.spineOffset c j + i) < Expr.arity (Expr.comp m c) := fun i hi => by
    simp only [Expr.arity]; omega
  -- the conditions before and after the cap, on the codes of the cap system
  have hcond : ∀ (ℓ' : Expr.Labels R.Perms R.readerCount (Expr.comp m c)),
      (R.capData code hr CL (Expr.comp m c)).cond j ℓ' ↔
        (Expr.encode code hr c ℓ'.2.2).getD (R.spineOffset c j) (code 1) = code 1 ∧ R.topLabel _ ℓ' = 1 :=
    fun ℓ' => by rw [R.capData_cond_iff code hr CL m hc hj0, hshift]
  have hcond' : ∀ (ℓ' : Expr.Labels R.Perms R.readerCount (Expr.comp m c)),
      (R.capData code hr CL (Expr.comp m c)).cond (j + 1) ℓ' ↔ R.nextTopOne c ℓ'.2.2 j ∧ R.topLabel _ ℓ' = 1 :=
    fun ℓ' => by rw [R.capData_cond_iff code hr CL m hc hj, hshift, hoff6, R.nextTopOne_iff code hr hc j hj0]
  -- the key positions of the cap: the six positions after the prefix, of the width of a slot permutation
  have hpre : R.capPre (Expr.comp m c) j = 1 + Expr.arity m + R.spineOffset c j + 1 := rfl
  have hwid : ∀ (i : ℕ) (hi6 : i < 6) (hi : R.capPre (Expr.comp m c) j + i < Expr.arity (Expr.comp m c)),
      CL.termWidth (Expr.comp m c) ⟨_, hi⟩ = CL.resWord.length := fun i hi6 hi =>
    R.termWidth_of_kind CL _ _ (R.kindAt_capNode m hc hj0 (i + 1) (by omega) _ (by simp only [hpre]; omega))
  rw [hcond', hcond, R.capData_MK_ne_zero_iff code hr CL m hc (j + 1) hj,
    R.trace_capData_MK_G_ne_zero_iff code hr CL m hc j hj0]
  constructor
  · rintro ⟨⟨htop, htop1⟩, s, hnz⟩
    obtain ⟨hnz1, hpass⟩ := (R.spineNZ_succ laws _ ℓ _ (j + 1)).mp hnz
    have hpassC : R.spinePass laws c ℓ.2.2 (R.spineNext laws m c ℓ (R.rootStart s)) j := hpass
    have hones := R.nodeOnes_of_spinePass laws code hr hc hnat j hj0 ℓ.2.2 _ hpassC htop
    have hones' := (R.nodeOnes_iff code hr hc j hj0 _).mp hones
    obtain ⟨ℓ₁, hℓ₁⟩ := R.capOnes_isSome code hr ℓ (fun i h1 h2 => by
      rw [hpre] at h1 h2
      rw [← R.getD_encode_eq_codeTuple code hr _ ℓ i, show i.val = 1 + Expr.arity m + (R.spineOffset c j + (i.val -
        (1 + Expr.arity m + R.spineOffset c j))) by omega, hshift]
      exact hones' _ (by omega))
    have h1spec := R.capOnes_spec code hr hℓ₁
    have hones1 : R.nodeOnes code hr c ℓ₁.2.2 j := (R.nodeOnes_iff code hr hc j hj0 _).mpr fun i hi => by
      rw [← hshift, R.getD_encode_eq_codeTuple code hr _ ℓ₁ ⟨_, hlen i hi⟩]
      exact h1spec _ (by rw [hpre]; simp only; omega) (by rw [hpre]; simp only; omega)
    refine ⟨⟨by simpa using hones' 0 (by omega), htop1⟩, ℓ₁, hℓ₁, ?_, s, ?_⟩
    · refine R.capKey_eq_of_blocks CL fun i hi6 hi => ?_
      have hc1 : Expr.codeTuple code hr _ ℓ ⟨_, hi⟩ = Expr.codeTuple code hr _ ℓ₁ ⟨_, hi⟩ := by
        rw [h1spec ⟨_, hi⟩ (by simp only; omega) (by simp only; omega), ← R.getD_encode_eq_codeTuple code hr _ ℓ]
        show (Expr.encode code hr _ ℓ).getD (R.capPre (Expr.comp m c) j + i) (code 1) = code 1
        rw [show R.capPre (Expr.comp m c) j + i = 1 + Expr.arity m + (R.spineOffset c j + (i + 1)) by rw [hpre]; omega,
          hshift]
        exact hones' _ (by omega)
      have e1 := CL.decodes_legTuple code hr _ ℓ ⟨_, hi⟩
      have e2 := CL.decodes_legTuple code hr _ ℓ₁ ⟨_, hi⟩
      rw [hc1] at e1
      exact Option.some.inj (e1.symm.trans e2)
    · exact ((R.spinePass_iff_capTest laws code hr hc hnat j hj0 ℓ.2.2 ℓ₁.2.2
        (R.spineNext laws m c ℓ (R.rootStart s)) (R.spineNext laws m c ℓ₁ (R.rootStart s)) hones1).mp
        ⟨hpassC, htop⟩).2
  · rintro ⟨⟨h1, htop1⟩, ℓ₁, hℓ₁, hk, s, hct⟩
    have h1spec := R.capOnes_spec code hr hℓ₁
    -- the codes at the key positions are those of the labels `1`
    have hkey1 : ∀ (i : ℕ) (hi6 : i < 6) (hi : R.capPre (Expr.comp m c) j + i < Expr.arity (Expr.comp m c)),
        Expr.codeTuple code hr _ ℓ ⟨_, hi⟩ = code 1 := by
      intro i hi6 hi
      have hb := R.blocks_eq_of_capKey CL hk i hi6 hi (hwid i hi6 hi)
      have e1 := CL.decodes_legTuple code hr _ ℓ ⟨_, hi⟩
      have e2 := CL.decodes_legTuple code hr _ ℓ₁ ⟨_, hi⟩
      rw [hb] at e1
      rw [CL.termBlocks_injective code _ _ _ _ _ e1 e2]
      exact h1spec _ (by simp only; omega) (by simp only; omega)
    have hones : R.nodeOnes code hr c ℓ.2.2 j := (R.nodeOnes_iff code hr hc j hj0 _).mpr fun i hi => by
      rcases Nat.eq_zero_or_pos i with rfl | hpos
      · simpa using h1
      · rw [← hshift, R.getD_encode_eq_codeTuple code hr _ ℓ ⟨_, hlen i hi⟩]
        have := hkey1 (i - 1) (by omega) (by rw [hpre]; have := hlen i hi; omega)
        simp only [show R.capPre (Expr.comp m c) j + (i - 1) = 1 + Expr.arity m + (R.spineOffset c j + i) by
          rw [hpre]; omega] at this
        exact this
    have hones1 : R.nodeOnes code hr c ℓ₁.2.2 j := (R.nodeOnes_iff code hr hc j hj0 _).mpr fun i hi => by
      rw [← hshift, R.getD_encode_eq_codeTuple code hr _ ℓ₁ ⟨_, hlen i hi⟩]
      exact h1spec _ (by rw [hpre]; simp only; omega) (by rw [hpre]; simp only; omega)
    have hcodes : R.spineCodesEq laws code hr c ℓ.2.2 (R.spineNext laws m c ℓ (R.rootStart s)) ℓ₁.2.2
        (R.spineNext laws m c ℓ₁ (R.rootStart s)) j := by
      rw [R.spineCodesEq_iff, hwidth]
      intro i hi
      rw [(R.nodeOnes_iff code hr hc j hj0 _).mp hones i hi, (R.nodeOnes_iff code hr hc j hj0 _).mp hones1 i hi]
    obtain ⟨hpass, htop⟩ := (R.spinePass_iff_capTest laws code hr hc hnat j hj0 ℓ.2.2 ℓ₁.2.2
      (R.spineNext laws m c ℓ (R.rootStart s)) (R.spineNext laws m c ℓ₁ (R.rootStart s)) hones1).mpr ⟨hcodes, hct⟩
    have hnz1 : R.spineNZ laws (Expr.comp m c) ℓ (R.rootStart s) (j + 1) :=
      R.spineNZ_of_spineCapTest laws hc j ℓ.2.2 ℓ₁.2.2 (R.spineNext laws m c ℓ (R.rootStart s)) hct
    exact ⟨⟨htop, htop1⟩, s, (R.spineNZ_succ laws _ ℓ _ (j + 1)).mpr ⟨hnz1, hpass⟩⟩

/-- The steps of the local cap order of a record expression `m ; c` are the caps of `c`. -/
theorem capData_steps : (R.capData code hr CL (Expr.comp m c)).steps = R.capCount c := by
  simp only [capData, capSteps, capCount, Nat.add_sub_cancel]

/-- **The local cap order of a natural cap system as local steps** (for Lemma 15.23): the step data of
the cap order (`capData`) with the laws of local steps. -/
def capSource (hc : IsCapSystem c) (hnat : R.CapsNatural laws c) :
    StepSource code hr CL (Expr.comp m c) (CapKeyT CL) (R.capBoundL CL) where
  toStepData := R.capData code hr CL (Expr.comp m c)
  key_eq_iff j a b := R.capKey_eq_iff_keyPos CL _ j a b
  gram j κ ℓ := by
    show IsGram (∑ s, R.spineMK laws (R.capBoundL CL) κ (Expr.comp m c) ℓ (R.rootStart s) (j + 1))
    exact CapBlocks.isGram_sum _ _ fun _ _ => R.isGram_spineMK laws _ _ _ _ _ _
  local_ j ℓ ℓ' h := by
    have hagree : ∀ i ≤ R.spineOffset (Expr.comp m c) (j + 1),
        (Expr.encode code hr _ ℓ).getD i (code 1) = (Expr.encode code hr _ ℓ').getD i (code 1) := by
      intro i hi
      by_cases hia : i < Expr.arity (Expr.comp m c)
      · rw [R.getD_encode_eq_codeTuple code hr _ ℓ ⟨i, hia⟩, R.getD_encode_eq_codeTuple code hr _ ℓ' ⟨i, hia⟩]
        exact h ⟨i, hia⟩ (show i < R.capPre _ j by unfold capPre; omega)
      · rw [List.getD_eq_default _ _ (by rw [Expr.length_encode]; omega),
          List.getD_eq_default _ _ (by rw [Expr.length_encode]; omega)]
    have hget : (Expr.encode code hr _ ℓ)[R.spineOffset (Expr.comp m c) (j + 1)]? =
        (Expr.encode code hr _ ℓ')[R.spineOffset (Expr.comp m c) (j + 1)]? := by
      by_cases hia : R.spineOffset (Expr.comp m c) (j + 1) < Expr.arity (Expr.comp m c)
      · have hl : R.spineOffset (Expr.comp m c) (j + 1) < (Expr.encode code hr _ ℓ).length := by
          rw [Expr.length_encode]; exact hia
        have hl' : R.spineOffset (Expr.comp m c) (j + 1) < (Expr.encode code hr _ ℓ').length := by
          rw [Expr.length_encode]; exact hia
        have := hagree _ le_rfl
        rw [List.getD_eq_getElem _ _ hl, List.getD_eq_getElem _ _ hl'] at this
        rw [List.getElem?_eq_getElem hl, List.getElem?_eq_getElem hl', this]
      · rw [List.getElem?_eq_none (by rw [Expr.length_encode]; omega),
          List.getElem?_eq_none (by rw [Expr.length_encode]; omega)]
    refine ⟨?_, fun κ => ?_⟩
    · show (_ ∧ R.topLabel _ ℓ = 1) ↔ (_ ∧ R.topLabel _ ℓ' = 1)
      rw [hget, R.topLabel_eq_of_getD_zero code hr (hagree 0 (Nat.zero_le _))]
    · show ∑ s, R.spineMK laws (R.capBoundL CL) κ _ ℓ (R.rootStart s) (j + 1) =
        ∑ s, R.spineMK laws (R.capBoundL CL) κ _ ℓ' (R.rootStart s) (j + 1)
      exact Finset.sum_congr rfl fun s _ => R.spineMK_local laws code hr _ κ _ ℓ ℓ' _ (j + 1) hagree
  pre_succ j hj i := by
    have hj0 : j < R.capCount c := by rw [R.capData_steps code hr CL m] at hj; omega
    have hoff6 := (R.capSystem_positions hc j hj0).2.1
    have hpre : R.capPre (Expr.comp m c) j = 1 + Expr.arity m + R.spineOffset c j + 1 := rfl
    have hpre1 : R.capPre (Expr.comp m c) (j + 1) = R.capPre (Expr.comp m c) j + 6 := by
      show 1 + Expr.arity m + R.spineOffset c (j + 1) + 1 = 1 + Expr.arity m + R.spineOffset c j + 1 + 6
      rw [hoff6]; omega
    show i.val < R.capPre _ (j + 1) ↔ i.val < R.capPre _ j ∨ R.CapKeyPos CL _ j i
    rw [hpre1]
    constructor
    · intro h
      by_cases h0 : i.val < R.capPre (Expr.comp m c) j
      · exact Or.inl h0
      · refine Or.inr ⟨⟨i.val - R.capPre (Expr.comp m c) j, by omega⟩,
          show i.val = R.capPre (Expr.comp m c) j + (i.val - R.capPre (Expr.comp m c) j) by omega, ?_⟩
        exact R.termWidth_of_kind CL _ _ (R.kindAt_capNode m hc hj0 (i.val - R.capPre (Expr.comp m c) j + 1)
          (by omega) _ (by omega))
    · rintro (h | ⟨k, hk, -⟩)
      · omega
      · omega
  test_key j hj κ ℓ h := by
    have hj0 : j < R.capCount c := by rw [R.capData_steps code hr CL m] at hj; exact hj
    obtain ⟨ℓ₁, -, hk, -⟩ := (R.trace_capData_MK_G_ne_zero_iff code hr CL m hc j hj0 κ ℓ).mp h
    exact ⟨ℓ₁, hk⟩
  step j hj ℓ κ :=
    R.capStep_labels code hr CL m hc hnat j (by rw [R.capData_steps code hr CL m] at hj; exact hj) ℓ κ
  kernel j hj κ κ' ℓ ℓ' :=
    R.trace_capData_MK_mul code hr CL m hc (by rw [R.capData_steps code hr CL m] at hj; exact hj) κ κ' ℓ ℓ'
  K0_nonneg j ℓ ℓ' := by
    show 0 ≤ ∑ s, ∑ s', R.spineK0 laws (Expr.comp m c) ℓ (R.rootStart s) ℓ' (R.rootStart s') (j + 1)
    exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => R.spineK0_nonneg laws _ _ _ _ _ _

open Classical in
/-- **One step of the local cap order** (Lemma 15.23): on the record expression of a natural cap system, the
local reduced operator after the `j`-th cap is nonzero exactly when the one before it is and the cap test passes
(`StepSource.mLoc_succ_ne_zero_iff` at `capSource`). -/
theorem capMLoc_succ_ne_zero_iff (hc : IsCapSystem c) (hnat : R.CapsNatural laws c) (j : ℕ)
    (hj : j + 1 < R.capCount c) (t : Fin (R.legArity laws CL (Expr.comp m c)) → Fin q) :
    R.capMLoc code hr CL (Expr.comp m c) (j + 1) t ≠ 0 ↔
      R.capMLoc code hr CL (Expr.comp m c) j t ≠ 0 ∧
        (R.capMLoc code hr CL (Expr.comp m c) j t * R.capGLoc code hr CL (Expr.comp m c) j).trace ≠ 0 := by
  rw [capMLoc_eq_data]
  exact (R.capSource code hr CL m hc hnat).mLoc_succ_ne_zero_iff j
    (by show j + 1 < (R.capData code hr CL (Expr.comp m c)).steps; rw [R.capData_steps code hr CL m]; exact hj) t

end Record

/-! ### The local cap rule -/

/-- **The cap coupons of the cap system of a record expression are natural.** -/
def CapsNaturalE (laws : R.Laws) : Expr R.signature [] [] → Prop
  | .comp _ c => R.CapsNatural laws c
  | _ => True

/-- **The supports along the local cap order**: the support before the `j`-th cap is where the local reduced
operator is nonzero. -/
theorem capSupport_capMLoc {e : Expr R.signature [] []} (he : Bend.ReadRecordShape e)
    (hnat : R.CapsNaturalE laws e) :
    ∀ j < R.capSteps e, ∀ t : Fin (R.legArity laws CL e) → Fin q,
      capSupport (fun t => if R.capSteps e = 0 then
          blockRecord (CL.termWidth e) (CL.termBlocks code e) (Expr.tupleRecord code (R.recordOf laws e)) t ≠ 0
          else R.capMLoc code hr CL e 0 t ≠ 0)
        (fun j t => (R.capMLoc code hr CL e j t * R.capGLoc code hr CL e j).trace ≠ 0) j t ↔
        R.capMLoc code hr CL e j t ≠ 0 := by
  obtain ⟨w, tr, c, rfl, hc, -⟩ := R.capCount_of_shape he
  rw [capMLoc_eq_data]
  exact (R.capSource code hr CL _ hc (show R.CapsNatural laws c from hnat)).capSupport_mLoc _ fun h0 t => by
    have h0' : R.capSteps (Expr.comp (Bend.readAll tr) c) ≠ 0 := Nat.pos_iff_ne_zero.mp h0
    show (if R.capSteps (Expr.comp (Bend.readAll tr) c) = 0 then _ else _) ↔ _
    rw [ite_eq_right h0']
    exact Iff.rfl

open Classical in
/-- **The local cap order at the root on blocks of code legs** (Lemma 15.23): a cap order with
positive reduced operators, read only on the blocks seen before each cap. Without caps the tree support is the
support of the block record. -/
def capRuleL {e : Expr R.signature [] []} (he : Bend.ReadRecordShape e) (hnat : R.CapsNaturalE laws e) :
    CapRuleData (R.legArity laws CL e) q (R.capBoundL CL) where
  tree t := if R.capSteps e = 0 then
      blockRecord (CL.termWidth e) (CL.termBlocks code e) (Expr.tupleRecord code (R.recordOf laws e)) t ≠ 0
    else R.capMLoc code hr CL e 0 t ≠ 0
  pass j t := (R.capMLoc code hr CL e j t * R.capGLoc code hr CL e j).trace ≠ 0
  steps := R.capSteps e
  M := R.capMLoc code hr CL e
  G := R.capGLoc code hr CL e
  K0 := R.capK0Loc code hr CL e
  window := R.CapWindowLoc CL e
  gram j t := R.isGram_capMLoc code hr CL e j t
  supported j hj t := R.capSupport_capMLoc code hr CL he hnat j hj t
  survive j hj t := capSupport_succ_iff_trace (R.capSupport_capMLoc code hr CL he hnat j hj t)
  passConst j _ a b _ _ hab := by
    change (R.capMLoc code hr CL e j a * _).trace ≠ 0 ↔ (R.capMLoc code hr CL e j b * _).trace ≠ 0
    rw [hab]
  kernel j hj a b := R.trace_capMLoc_mul code hr CL he j hj a b
  K0_nonneg j u := R.capK0Loc_nonneg code hr CL e j u
  window_pres j op := R.preserves_capWindowLoc CL e j op

end RecordDatum

end SymPlGH.Evaluation.Odd.Record
