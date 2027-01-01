module

public import SymPlGH.Evaluation.Odd.Overlap.Programs.ResolutionCorners
public import SymPlGH.Evaluation.Odd.Overlap.Programs.CompressedDensity

/-!
# Full marginals of the compressed spinors

See Lemma 12.7.

The one-site marginal of a compressed spinor `χ = (⊗ V_{ζ_i}^*) ψ` at a slot `j` is `V_j^* m_z V_j`, where
`m_z` is the conditioned marginal of `ψ` at the points `z_i` of the corners `ζ_i` (`condMarginal`).
When `m_z` is a multiple of `r_{z_j} = V_j V_j^*`, the marginal of `χ` is the same multiple of the
identity (`fullMarginals_compressed`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Overlap

namespace ResCorners

open Matrix Factor
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped BigOperators

variable {S : SiteAlphabet}

/-- The dimension at a position of a list of site types (`0` beyond the end). -/
def spinAt (ts : List (Fin S.types)) (i : ℕ) : ℕ := (ts.map S.spin).getD i 0

/-- **Sums of products over valid index lists factor.** -/
theorem sum_validLists_prod {K : Type} [CommRing K] :
    ∀ (ts : List (Fin S.types)) (g : ℕ → ℕ → K),
      ∑ ℓ ∈ validLists ts, ∏ i ∈ Finset.range ts.length, g i (ℓ.getD i 0) =
        ∏ i ∈ Finset.range ts.length, ∑ x ∈ Finset.range (spinAt ts i), g i x
  | [], g => by simp [validLists, blockMarginal.validLists]
  | t :: ts, g => by
    simp only [validLists, blockMarginal.validLists]
    rw [Finset.sum_image (fun p _ q _ h => by
      simp only [List.cons.injEq] at h; exact Prod.ext h.1 h.2)]
    rw [Finset.sum_product]
    simp only [List.length_cons, Finset.prod_range_succ', List.getD_cons_succ, List.getD_cons_zero,
      spinAt, List.map_cons]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← Finset.sum_mul, sum_validLists_prod ts (fun i y => g (i + 1) y)]
    rfl

/-- The double version: sums over pairs of valid index lists of slotwise products. -/
theorem sum_validLists_prod₂ {K : Type} [CommRing K] (ts : List (Fin S.types))
    (F : ℕ → ℕ → ℕ → K) :
    ∑ ℓ ∈ validLists ts, ∑ ℓ' ∈ validLists ts,
        ∏ i ∈ Finset.range ts.length, F i (ℓ.getD i 0) (ℓ'.getD i 0) =
      ∏ i ∈ Finset.range ts.length, ∑ x ∈ Finset.range (spinAt ts i),
        ∑ y ∈ Finset.range (spinAt ts i), F i x y := by
  have h1 : ∀ ℓ : List ℕ, ∑ ℓ' ∈ validLists ts, ∏ i ∈ Finset.range ts.length, F i (ℓ.getD i 0) (ℓ'.getD i 0) =
      ∏ i ∈ Finset.range ts.length, ∑ y ∈ Finset.range (spinAt ts i), F i (ℓ.getD i 0) y :=
    fun ℓ => sum_validLists_prod ts (fun i y => F i (ℓ.getD i 0) y)
  simp_rw [h1]
  exact sum_validLists_prod ts (fun i x => ∑ y ∈ Finset.range (spinAt ts i), F i x y)

/-- Valid assignments of a word have its length. -/
theorem length_of_mem {ts : List (Fin S.types)} {ℓ : List ℕ} (h : ℓ ∈ validLists ts) :
    ℓ.length = ts.length :=
  ((mem_validLists ts ℓ).mp h).1

/-- The slot condition of a one-site marginal, as a product over the slots. -/
def SlotCond (j a a' i x y : ℕ) : Prop := (i = j → x = a ∧ y = a') ∧ (i ≠ j → x = y)

instance (j a a' i x y : ℕ) : Decidable (SlotCond j a a' i x y) := by
  unfold SlotCond; infer_instance

/-- Two assignments differ only at slot `j` with values `a`, `a'` exactly when the slot conditions
    hold. -/
theorem cond_iff {n : ℕ} {ℓ ℓ' : List ℕ} (h : ℓ.length = n) (h' : ℓ'.length = n) {j : ℕ} (hj : j < n)
    (a a' : ℕ) :
    (ℓ[j]? = some a ∧ ℓ'[j]? = some a' ∧ ∀ i, i ≠ j → ℓ[i]? = ℓ'[i]?) ↔
      ∀ i ∈ Finset.range n, SlotCond j a a' i (ℓ.getD i 0) (ℓ'.getD i 0) := by
  have key : ∀ (l : List ℕ), l.length = n → ∀ i < n, l[i]? = some (l.getD i 0) := by
    intro l hl i hi
    rw [List.getD_eq_getElem _ _ (by omega), List.getElem?_eq_getElem (by omega)]
  constructor
  · rintro ⟨h1, h2, h3⟩ i hi
    have hi' := Finset.mem_range.mp hi
    refine ⟨fun hij => ?_, fun hij => ?_⟩
    · subst hij
      rw [key ℓ h i hi'] at h1
      rw [key ℓ' h' i hi'] at h2
      exact ⟨Option.some_injective _ h1, Option.some_injective _ h2⟩
    · have := h3 i hij
      rw [key ℓ h i hi', key ℓ' h' i hi'] at this
      exact Option.some_injective _ this
  · intro hall
    have hj' := hall j (Finset.mem_range.mpr hj)
    refine ⟨?_, ?_, fun i hij => ?_⟩
    · rw [key ℓ h j hj, (hj'.1 rfl).1]
    · rw [key ℓ' h' j hj, (hj'.1 rfl).2]
    · by_cases hi : i < n
      · rw [key ℓ h i hi, key ℓ' h' i hi, (hall i (Finset.mem_range.mpr hi)).2 hij]
      · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]

section Abstract

variable {K : Type} [Field K] (σ : K →+* K)

/-- A compression `χ(ℓ') = ∑_ℓ ∏_i σ W_i(ℓ_i, ℓ'_i) ψ(ℓ)`. -/
def compressAbs (ts : List (Fin S.types)) (W : ℕ → ℕ → ℕ → K) (ψ : List ℕ → K) (ℓ' : List ℕ) : K :=
  ∑ ℓ ∈ validLists ts, (∏ i ∈ Finset.range ts.length, σ (W i (ℓ.getD i 0) (ℓ'.getD i 0))) * ψ ℓ

open Classical in
/-- **The marginal of a compression.** -/
theorem marginal_compressAbs (hσ : ∀ z, σ (σ z) = z) {S₂ : SiteAlphabet} (ts : List (Fin S.types)) (ts' : List (Fin S₂.types))
    (hlen : ts'.length = ts.length) (W : ℕ → ℕ → ℕ → K) (ψ : List ℕ → K) {j : ℕ} (hj : j < ts.length)
    (a a' : ℕ) :
    ∑ ℓ' ∈ validLists ts', ∑ ℓ'' ∈ validLists ts',
        (if ℓ'[j]? = some a ∧ ℓ''[j]? = some a' ∧ (∀ i, i ≠ j → ℓ'[i]? = ℓ''[i]?) then
          compressAbs σ ts W ψ ℓ' * σ (compressAbs σ ts W ψ ℓ'') else 0) =
      ∑ ℓ ∈ validLists ts, ∑ ℓ₂ ∈ validLists ts, ψ ℓ * σ (ψ ℓ₂) *
        ∏ i ∈ Finset.range ts.length, ∑ y ∈ Finset.range (spinAt ts' i), ∑ y' ∈ Finset.range (spinAt ts' i),
          (if SlotCond j a a' i y y' then (1 : K) else 0) *
            (σ (W i (ℓ.getD i 0) y) * W i (ℓ₂.getD i 0) y') := by
  have hcond : ∀ ℓ' ∈ validLists ts', ∀ ℓ'' ∈ validLists ts',
      (if ℓ'[j]? = some a ∧ ℓ''[j]? = some a' ∧ (∀ i, i ≠ j → ℓ'[i]? = ℓ''[i]?) then
        compressAbs σ ts W ψ ℓ' * σ (compressAbs σ ts W ψ ℓ'') else 0) =
      (∏ i ∈ Finset.range ts.length, if SlotCond j a a' i (ℓ'.getD i 0) (ℓ''.getD i 0) then (1 : K) else 0) *
        (compressAbs σ ts W ψ ℓ' * σ (compressAbs σ ts W ψ ℓ'')) := by
    intro ℓ' h1 ℓ'' h2
    rw [Finset.prod_boole]
    rw [← hlen] at hj ⊢
    simp only [cond_iff (length_of_mem h1) (length_of_mem h2) hj a a']
    split_ifs <;> simp
  rw [Finset.sum_congr rfl fun ℓ' h1 => Finset.sum_congr rfl fun ℓ'' h2 => hcond ℓ' h1 ℓ'' h2]
  have hexp : ∀ ℓ' ℓ'' : List ℕ,
      (∏ i ∈ Finset.range ts.length, if SlotCond j a a' i (ℓ'.getD i 0) (ℓ''.getD i 0) then (1 : K) else 0) *
        (compressAbs σ ts W ψ ℓ' * σ (compressAbs σ ts W ψ ℓ'')) =
      ∑ ℓ ∈ validLists ts, ∑ ℓ₂ ∈ validLists ts, ψ ℓ * σ (ψ ℓ₂) *
        ∏ i ∈ Finset.range ts.length, ((if SlotCond j a a' i (ℓ'.getD i 0) (ℓ''.getD i 0) then (1 : K) else 0) *
          (σ (W i (ℓ.getD i 0) (ℓ'.getD i 0)) * W i (ℓ₂.getD i 0) (ℓ''.getD i 0))) := by
    intro ℓ' ℓ''
    unfold compressAbs
    rw [map_sum, Finset.sum_mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun ℓ _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun ℓ₂ _ => ?_
    simp only [map_mul, map_prod, hσ]
    rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib]
    ring
  simp_rw [hexp]
  rw [Finset.sum_congr rfl fun ℓ' _ => Finset.sum_comm, Finset.sum_comm]
  refine Finset.sum_congr rfl fun ℓ _ => ?_
  rw [Finset.sum_congr rfl fun ℓ' _ => Finset.sum_comm, Finset.sum_comm]
  refine Finset.sum_congr rfl fun ℓ₂ _ => ?_
  simp_rw [← Finset.mul_sum]
  first | refine congrArg (HMul.hMul _) ?_ | refine congrArg (HSMul.hSMul _) ?_ | refine congrArg (fun t => t * _) ?_ | congr 1
  rw [← hlen]
  exact sum_validLists_prod₂ ts' (fun i y y' => (if SlotCond j a a' i y y' then (1 : K) else 0) *
    (σ (W i (ℓ.getD i 0) y) * W i (ℓ₂.getD i 0) y'))

/-- The double sum against the slot condition at the varying slot picks the values `a`, `a'`. -/
theorem slot_eq (W : ℕ → ℕ → ℕ → K) {j a a' : ℕ} (k : ℕ) (ha : a < k) (ha' : a' < k) (x x₂ : ℕ) :
    ∑ y ∈ Finset.range k, ∑ y' ∈ Finset.range k,
      (if SlotCond j a a' j y y' then (1 : K) else 0) * (σ (W j x y) * W j x₂ y') =
        σ (W j x a) * W j x₂ a' := by
  rw [Finset.sum_eq_single a, Finset.sum_eq_single a']
  · simp [SlotCond]
  · intro y' _ hy'
    simp [SlotCond, hy']
  · intro h; exact absurd (Finset.mem_range.mpr ha') h
  · intro y _ hy
    refine Finset.sum_eq_zero fun y' _ => ?_
    simp [SlotCond, hy]
  · intro h; exact absurd (Finset.mem_range.mpr ha) h

/-- The double sum against the slot condition at another slot is the diagonal sum. -/
theorem slot_ne (W : ℕ → ℕ → ℕ → K) {j a a' i : ℕ} (hij : i ≠ j) (k : ℕ) (x x₂ : ℕ) :
    ∑ y ∈ Finset.range k, ∑ y' ∈ Finset.range k,
      (if SlotCond j a a' i y y' then (1 : K) else 0) * (σ (W i x y) * W i x₂ y') =
        ∑ y ∈ Finset.range k, σ (W i x y) * W i x₂ y := by
  refine Finset.sum_congr rfl fun y hy => ?_
  rw [Finset.sum_eq_single y]
  · simp [SlotCond, hij]
  · intro y' _ hy'
    simp [SlotCond, hij, Ne.symm hy']
  · intro h; exact absurd hy h

/-- The conditioned marginal in slot form. -/
def condAbs (ts : List (Fin S.types)) (R : ℕ → ℕ → ℕ → K) (ψ : List ℕ → K) (j s s' : ℕ) : K :=
  ∑ ℓ ∈ validLists ts, ∑ ℓ₂ ∈ validLists ts, ψ ℓ * σ (ψ ℓ₂) *
    (R j s (ℓ.getD j 0) * R j (ℓ₂.getD j 0) s') *
      ∏ i ∈ (Finset.range ts.length).erase j, R i (ℓ₂.getD i 0) (ℓ.getD i 0)

/-- The laws of orthonormal columns `W_i` with `R_i = W_i W_i^*`, on natural indices. -/
structure ColumnLaws (W : ℕ → ℕ → ℕ → K) (R : ℕ → ℕ → ℕ → K) (sp k : ℕ → ℕ) : Prop where
  orth : ∀ i a b, a < k i → b < k i →
    ∑ s ∈ Finset.range (sp i), σ (W i s a) * W i s b = if a = b then 1 else 0
  vanish_left : ∀ i s b, sp i ≤ s → W i s b = 0
  vanish_right : ∀ i s b, k i ≤ b → W i s b = 0
  proj : ∀ i x y, R i x y = ∑ b ∈ Finset.range (k i), W i x b * σ (W i y b)

variable {σ}

/-- Under the column laws, `∑ s, σ (W i s a) * R i s x = σ (W i x a)`. -/
theorem ColumnLaws.left {W R : ℕ → ℕ → ℕ → K} {sp k : ℕ → ℕ} (h : ColumnLaws σ W R sp k)
    (i a x : ℕ) (ha : a < k i) :
    ∑ s ∈ Finset.range (sp i), σ (W i s a) * R i s x = σ (W i x a) := by
  simp_rw [h.proj, Finset.mul_sum]
  rw [Finset.sum_comm]
  have : ∀ b ∈ Finset.range (k i), ∑ s ∈ Finset.range (sp i), σ (W i s a) * (W i s b * σ (W i x b)) =
      (if a = b then 1 else 0) * σ (W i x b) := by
    intro b hb
    rw [← h.orth i a b ha (Finset.mem_range.mp hb), Finset.sum_mul]
    exact Finset.sum_congr rfl fun s _ => by ring
  rw [Finset.sum_congr rfl this]
  simp [Finset.mem_range.mpr ha]

/-- Under the column laws, `∑ s, R i y s * W i s a = W i y a`. -/
theorem ColumnLaws.right {W R : ℕ → ℕ → ℕ → K} {sp k : ℕ → ℕ} (h : ColumnLaws σ W R sp k)
    (i a y : ℕ) (ha : a < k i) :
    ∑ s ∈ Finset.range (sp i), R i y s * W i s a = W i y a := by
  simp_rw [h.proj, Finset.sum_mul]
  rw [Finset.sum_comm]
  have : ∀ b ∈ Finset.range (k i), ∑ s ∈ Finset.range (sp i), W i y b * σ (W i s b) * W i s a =
      W i y b * (if b = a then 1 else 0) := by
    intro b hb
    rw [← h.orth i b a (Finset.mem_range.mp hb) ha, Finset.mul_sum]
    exact Finset.sum_congr rfl fun s _ => by ring
  rw [Finset.sum_congr rfl this]
  simp [Finset.mem_range.mpr ha]

/-- Under the column laws, the conditional absolute values satisfy the stated conjugation identity. -/
theorem conj_condAbs {W R : ℕ → ℕ → ℕ → K} {sp k : ℕ → ℕ} (h : ColumnLaws σ W R sp k)
    (ts : List (Fin S.types)) (ψ : List ℕ → K) (j a a' : ℕ) (ha : a < k j) (ha' : a' < k j) :
    ∑ s ∈ Finset.range (sp j), ∑ s' ∈ Finset.range (sp j),
        σ (W j s a) * condAbs σ ts R ψ j s s' * W j s' a' =
      ∑ ℓ ∈ validLists ts, ∑ ℓ₂ ∈ validLists ts, ψ ℓ * σ (ψ ℓ₂) *
        (σ (W j (ℓ.getD j 0) a) * W j (ℓ₂.getD j 0) a') *
          ∏ i ∈ (Finset.range ts.length).erase j, R i (ℓ₂.getD i 0) (ℓ.getD i 0) := by
  unfold condAbs
  simp_rw [Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_congr rfl fun s _ => Finset.sum_comm, Finset.sum_comm]
  refine Finset.sum_congr rfl fun ℓ _ => ?_
  rw [Finset.sum_congr rfl fun s _ => Finset.sum_comm, Finset.sum_comm]
  refine Finset.sum_congr rfl fun ℓ₂ _ => ?_
  rw [← h.left j a (ℓ.getD j 0) ha, ← h.right j a' (ℓ₂.getD j 0) ha', Finset.sum_mul_sum,
    Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun s' _ => ?_
  ring

open Classical in
/-- **The marginal of a compression is the compressed conditioned marginal.** -/
theorem marginal_eq_conj (hσ : ∀ z, σ (σ z) = z) {W R : ℕ → ℕ → ℕ → K} {sp k : ℕ → ℕ}
    (h : ColumnLaws σ W R sp k) {S₂ : SiteAlphabet} (ts : List (Fin S.types)) (ts' : List (Fin S₂.types)) (hlen : ts'.length = ts.length)
    (hk : ∀ i < ts.length, spinAt ts' i = k i) (ψ : List ℕ → K) {j : ℕ} (hj : j < ts.length)
    (a a' : ℕ) (ha : a < k j) (ha' : a' < k j) :
    ∑ ℓ' ∈ validLists ts', ∑ ℓ'' ∈ validLists ts',
        (if ℓ'[j]? = some a ∧ ℓ''[j]? = some a' ∧ (∀ i, i ≠ j → ℓ'[i]? = ℓ''[i]?) then
          compressAbs σ ts W ψ ℓ' * σ (compressAbs σ ts W ψ ℓ'') else 0) =
      ∑ s ∈ Finset.range (sp j), ∑ s' ∈ Finset.range (sp j),
        σ (W j s a) * condAbs σ ts R ψ j s s' * W j s' a' := by
  rw [marginal_compressAbs σ hσ ts ts' hlen W ψ hj a a', conj_condAbs h ts ψ j a a' ha ha']
  refine Finset.sum_congr rfl fun ℓ _ => Finset.sum_congr rfl fun ℓ₂ _ => ?_
  have hprod : ∏ i ∈ Finset.range ts.length, ∑ y ∈ Finset.range (spinAt ts' i),
      ∑ y' ∈ Finset.range (spinAt ts' i), (if SlotCond j a a' i y y' then (1 : K) else 0) *
        (σ (W i (ℓ.getD i 0) y) * W i (ℓ₂.getD i 0) y') =
      (σ (W j (ℓ.getD j 0) a) * W j (ℓ₂.getD j 0) a') *
        ∏ i ∈ (Finset.range ts.length).erase j, R i (ℓ₂.getD i 0) (ℓ.getD i 0) := by
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_range.mpr hj), hk j hj, slot_eq σ W (k j) ha ha']
    first | refine congrArg (HMul.hMul _) ?_ | refine congrArg (HSMul.hSMul _) ?_ | congr 1
    refine Finset.prod_congr rfl fun i hi => ?_
    have hij := Finset.ne_of_mem_erase hi
    have hi' := Finset.mem_range.mp (Finset.mem_of_mem_erase hi)
    rw [hk i hi', slot_ne σ W hij (k i), h.proj]
    exact Finset.sum_congr rfl fun y _ => mul_comm _ _
  rw [hprod]
  ring

/-- With a conditioned marginal proportional to the projection, the marginal of the compression is
a multiple of the identity. -/
theorem conj_condAbs_smul {W R : ℕ → ℕ → ℕ → K} {sp k : ℕ → ℕ} (h : ColumnLaws σ W R sp k)
    (ts : List (Fin S.types)) (ψ : List ℕ → K) (j : ℕ) (c : K)
    (hc : ∀ s < sp j, ∀ s' < sp j, condAbs σ ts R ψ j s s' = c * R j s s') (a a' : ℕ) (ha : a < k j)
    (ha' : a' < k j) :
    ∑ s ∈ Finset.range (sp j), ∑ s' ∈ Finset.range (sp j),
        σ (W j s a) * condAbs σ ts R ψ j s s' * W j s' a' = c * (if a = a' then 1 else 0) := by
  have e1 : ∀ s ∈ Finset.range (sp j), ∑ s' ∈ Finset.range (sp j),
      σ (W j s a) * condAbs σ ts R ψ j s s' * W j s' a' = c * (σ (W j s a) * W j s a') := by
    intro s hs
    rw [← h.right j a' s ha']
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun s' hs' => ?_
    rw [hc s (Finset.mem_range.mp hs) s' (Finset.mem_range.mp hs')]
    ring
  rw [Finset.sum_congr rfl e1, ← Finset.mul_sum, h.orth j a a' ha ha']

end Abstract

section Concrete

variable {L : ExactFieldPresentation} {conj : L.K →+* L.K}
  {D : ActualCollection L S conj} {m : Fin S.types → ℕ}
  {r : (t : Fin S.types) → Fin (m t) → SiteTensor L S [] [t]}

/-- The spin at position `i` of a word is the spin of its `i`-th site. -/
theorem spinAt_eq (ts : List (Fin S.types)) (i : ℕ) (h : i < ts.length) :
    spinAt ts i = S.spin ts[i] := by
  unfold spinAt
  rw [List.getD_eq_getElem _ _ (by simpa using h), List.getElem_map]

/-- The spin at a position beyond the word is zero. -/
theorem spinAt_ge (ts : List (Fin S.types)) (i : ℕ) (h : ts.length ≤ i) : spinAt ts i = 0 := by
  unfold spinAt
  rw [List.getD_eq_default _ _ (by simpa using h)]

/-- Site entries are unchanged by casting along an equality of types. -/
theorem siteEntry_cast {t t' : Fin S.types} (h : t = t') (d : Fin (m t)) (x y : ℕ) :
    siteEntry (r t' (Fin.cast (congrArg m h) d)) x y = siteEntry (r t d) x y := by
  subst h
  rfl

/-- Erasing `j` from `Fin n` and mapping to values gives the range with `j` erased. -/
theorem map_erase_val {n : ℕ} (j : Fin n) :
    (Finset.univ.erase j).map Fin.valEmbedding = (Finset.range n).erase j.val := by
  ext x
  simp only [Finset.mem_map, Finset.mem_erase, Finset.mem_univ, and_true, Fin.valEmbedding_apply,
    Finset.mem_range]
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact ⟨fun h => hy (Fin.ext h), y.2⟩
  · rintro ⟨hx, hlt⟩
    exact ⟨⟨x, hlt⟩, fun h => hx (by rw [← h]), rfl⟩

variable (K : ResCorners.Corners D m r) (spinors : SpinorList L S) (k : Fin spinors.size)
  (ζ : Fin (spinors.sites k).length → Fin K.S'.types)

/-- The columns at the slots of a block, on natural indices. -/
def Wn (i x y : ℕ) : K.E.K :=
  if h : i < (spinors.sites k).length then Compress.Vn K.data (ζ ⟨i, h⟩) x y else 0

/-- The points of the corners of a compatible tuple. -/
def zfun (hζ : Compress.Compat K.data (spinors.map K.ι) k ζ) (j : Fin (spinors.sites k).length) :
    Fin (m (spinors.sites k)[j]) :=
  Fin.cast (congrArg m (hζ j)) (K.point (ζ j))

/-- The points at the slots of a block, on natural indices. -/
def Rn (hζ : Compress.Compat K.data (spinors.map K.ι) k ζ) (i x y : ℕ) : K.E.K :=
  if h : i < (spinors.sites k).length then
    K.ι (siteEntry (r _ (zfun K spinors k ζ hζ ⟨i, h⟩)) x y) else 0

/-- The spin at a position of a relabelled word is the spin of the relabel. -/
theorem spinAt_ofFn (i : ℕ) (h : i < (spinors.sites k).length) :
    spinAt (List.ofFn ζ) i = K.S'.spin (ζ ⟨i, h⟩) := by
  rw [spinAt_eq _ _ (by simpa using h), List.getElem_ofFn]

/-- For a compatible relabelling, the spin at a position of the site word is the spin of the base
    type. -/
theorem spinAt_base (hζ : Compress.Compat K.data (spinors.map K.ι) k ζ) (i : ℕ)
    (h : i < (spinors.sites k).length) :
    spinAt (spinors.sites k) i = S.spin (K.data.base (ζ ⟨i, h⟩)) := by
  rw [spinAt_eq _ _ h, hζ ⟨i, h⟩]
  rfl

/-- For a compatible relabelling, the compression data satisfy the column laws. -/
theorem column_laws (hζ : Compress.Compat K.data (spinors.map K.ι) k ζ) :
    ColumnLaws K.conjE (Wn K spinors k ζ) (Rn K spinors k ζ hζ) (spinAt (spinors.sites k))
      (spinAt (List.ofFn ζ)) where
  orth i a b ha hb := by
    by_cases h : i < (spinors.sites k).length
    · rw [spinAt_ofFn K spinors k ζ i h] at ha hb
      rw [spinAt_base K spinors k ζ hζ i h, Finset.sum_range]
      have := K.laws.orth (ζ ⟨i, h⟩) ⟨a, ha⟩ ⟨b, hb⟩
      simp only [Fin.mk.injEq] at this
      simp only [Wn, h, ↓reduceDIte]
      rw [← this]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [Vn_of_lt K.data _ s.val a s.2 ha, Vn_of_lt K.data _ s.val b s.2 hb]
    · rw [spinAt_ge _ _ (by simpa using not_lt.mp h)] at ha
      exact absurd ha (Nat.not_lt_zero _)
  vanish_left i s b hs := by
    unfold Wn
    split_ifs with h
    · rw [spinAt_base K spinors k ζ hζ i h] at hs
      exact Vn_of_not K.data _ s b (not_lt.mpr hs)
    · rfl
  vanish_right i s b hb := by
    unfold Wn
    split_ifs with h
    · rw [spinAt_ofFn K spinors k ζ i h] at hb
      unfold Compress.Vn
      split_ifs with h2
      · exact absurd h2.2 (not_lt.mpr hb)
      · rfl
    · rfl
  proj i x y := by
    by_cases h : i < (spinors.sites k).length
    · rw [spinAt_ofFn K spinors k ζ i h]
      simp only [Rn, Wn, h, ↓reduceDIte, zfun]
      rw [siteEntry_cast (hζ ⟨i, h⟩), ← K.vvc]
    · rw [spinAt_ge (List.ofFn ζ) i (by simpa using not_lt.mp h)]
      simp [Rn, h]

/-- The compressed coefficient `chi` is the compressed absolute value of the spinor coefficients. -/
theorem chi_eq_compressAbs (ℓ' : List ℕ) :
    Compress.chi K.data K.conjE (spinors.map K.ι) k ζ ℓ' =
      compressAbs K.conjE (spinors.sites k) (Wn K spinors k ζ) (fun ℓ => K.ι (spinors.coeff k ℓ)) ℓ' := by
  unfold Compress.chi compressAbs
  refine Finset.sum_congr rfl fun ℓ _ => ?_
  first | refine congrArg (HMul.hMul _) ?_ | refine congrArg (HSMul.hSMul _) ?_ | congr 1
  rw [Finset.prod_range]
  refine Finset.prod_congr rfl fun i _ => ?_
  simp only [Wn, i.2, ↓reduceDIte]

/-- For a compatible relabelling, the conditional absolute values are the images of the conditional
    marginals. -/
theorem condAbs_eq (hζ : Compress.Compat K.data (spinors.map K.ι) k ζ)
    (j : Fin (spinors.sites k).length) (s s' : Fin (S.spin (spinors.sites k)[j])) :
    condAbs K.conjE (spinors.sites k) (Rn K spinors k ζ hζ) (fun ℓ => K.ι (spinors.coeff k ℓ)) j s s' =
      K.ι (condMarginal spinors conj r k j (zfun K spinors k ζ hζ) s s') := by
  unfold condAbs condMarginal
  simp only [Matrix.of_apply, map_sum, map_mul, map_prod, K.hι]
  refine Finset.sum_congr rfl fun ℓ _ => Finset.sum_congr rfl fun ℓ₂ _ => ?_
  first | refine congrArg (HMul.hMul _) ?_ | refine congrArg (HSMul.hSMul _) ?_ | congr 1
  · simp only [Rn, j.2, ↓reduceDIte]
  · rw [← map_erase_val, Finset.prod_map]
    refine Finset.prod_congr rfl fun i _ => ?_
    simp only [Rn, Fin.valEmbedding_apply, i.2, ↓reduceDIte]
    rfl

open Classical in
/-- **The marginal of a compressed spinor** is a multiple of the identity when the conditioned
marginals are multiples of the points. -/
theorem compressed_marginal_entry (hζ : Compress.Compat K.data (spinors.map K.ι) k ζ)
    (j : Fin (spinors.sites k).length) (c : L.K)
    (hc : condMarginal spinors conj r k j (zfun K spinors k ζ hζ) =
      c • Matrix.of fun s s' => siteEntry (r _ (zfun K spinors k ζ hζ j)) s.val s'.val)
    (a a' : ℕ) (ha : a < K.S'.spin (ζ j)) (ha' : a' < K.S'.spin (ζ j)) :
    ∑ ℓ' ∈ validLists (List.ofFn ζ), ∑ ℓ'' ∈ validLists (List.ofFn ζ),
        (if ℓ'[j.val]? = some a ∧ ℓ''[j.val]? = some a' ∧ (∀ i, i ≠ j.val → ℓ'[i]? = ℓ''[i]?) then
          Compress.chi K.data K.conjE (spinors.map K.ι) k ζ ℓ' *
            K.conjE (Compress.chi K.data K.conjE (spinors.map K.ι) k ζ ℓ'') else 0) =
      K.ι c * (if a = a' then 1 else 0) := by
  have hk : ∀ i < (spinors.sites k).length, spinAt (List.ofFn ζ) i = spinAt (List.ofFn ζ) i :=
    fun _ _ => rfl
  have hja : a < spinAt (List.ofFn ζ) j.val := by rw [spinAt_ofFn K spinors k ζ j.val j.2]; exact ha
  have hja' : a' < spinAt (List.ofFn ζ) j.val := by rw [spinAt_ofFn K spinors k ζ j.val j.2]; exact ha'
  simp_rw [chi_eq_compressAbs K spinors k ζ]
  rw [marginal_eq_conj K.laws.involutive (column_laws K spinors k ζ hζ) (spinors.sites k) (List.ofFn ζ)
    (by simp) hk _ j.2 a a' hja hja']
  refine conj_condAbs_smul (column_laws K spinors k ζ hζ) _ _ j.val (K.ι c) (fun s hs s' hs' => ?_)
    a a' hja hja'
  rw [spinAt_eq _ _ j.2] at hs hs'
  have e := condAbs_eq K spinors k ζ hζ j ⟨s, hs⟩ ⟨s', hs'⟩
  rw [hc] at e
  rw [e]
  simp only [Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, map_mul, Rn, j.2, ↓reduceDIte]

/-- **Full marginals of the compressed spinors** (fullness after conditioning, in the corner
coordinates). -/
theorem fullMarginals_compressed (K : ResCorners.Corners D m r) (spinors : SpinorList L S)
    (hcond : ∀ (k : Fin spinors.size) (i : Fin (spinors.sites k).length)
      (z : (j : Fin (spinors.sites k).length) → Fin (m (spinors.sites k)[j])), ∃ c : L.K,
        condMarginal spinors conj r k i z = c • Matrix.of fun s s' => siteEntry (r _ (z i)) s.val s'.val) :
    FullMarginals (Compress.compressedSpinors K.data K.conjE (spinors.map K.ι)) K.conjE := by
  classical
  intro n j
  set p := (Compress.cEnum (S' := K.S') (spinors.map K.ι)).symm n with hp
  have hsites : (Compress.compressedSpinors K.data K.conjE (spinors.map K.ι)).sites n = List.ofFn p.2 := rfl
  have hj : j.val < (spinors.sites p.1).length := by
    have h1 : ((Compress.compressedSpinors K.data K.conjE (spinors.map K.ι)).sites n).length =
        (spinors.sites p.1).length := by rw [hsites, List.length_ofFn]
    have := j.2
    omega
  let j' : Fin (spinors.sites p.1).length := ⟨j.val, hj⟩
  have hspin : K.S'.spin ((Compress.compressedSpinors K.data K.conjE (spinors.map K.ι)).sites n)[j] =
      K.S'.spin (p.2 j') := by
    have key : ∀ (l : List (Fin K.S'.types)) (hl : l = List.ofFn p.2) (i : ℕ) (hi : i < l.length)
        (hi' : i < (spinors.sites p.1).length), l[i] = p.2 ⟨i, hi'⟩ := by
      intro l hl i hi hi'
      subst hl
      simp
    exact congrArg K.S'.spin (key _ hsites j.val j.2 hj)
  by_cases hζ : Compress.Compat K.data (spinors.map K.ι) p.1 p.2
  · obtain ⟨c, hc⟩ := hcond p.1 j' (zfun K spinors p.1 p.2 hζ)
    refine ⟨K.ι c, ?_⟩
    ext a a'
    have ha : a.val < K.S'.spin (p.2 j') := hspin ▸ a.2
    have ha' : a'.val < K.S'.spin (p.2 j') := hspin ▸ a'.2
    have e := compressed_marginal_entry K spinors p.1 p.2 hζ j' c hc a.val a'.val ha ha'
    rw [Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    unfold blockMarginal
    simp only [Matrix.of_apply]
    have hcoeff : ∀ ℓ, (Compress.compressedSpinors K.data K.conjE (spinors.map K.ι)).coeff n ℓ =
        Compress.chi K.data K.conjE (spinors.map K.ι) p.1 p.2 ℓ := by
      intro ℓ
      change (if Compress.Compat K.data (spinors.map K.ι) p.1 p.2 then
        Compress.chi K.data K.conjE (spinors.map K.ι) p.1 p.2 ℓ else 0) = _
      simp only [hζ, ↓reduceIte]
    simp only [hcoeff, hsites]
    rw [e]
    simp [Fin.ext_iff]
  · refine ⟨0, ?_⟩
    ext a a'
    rw [zero_smul]
    unfold blockMarginal
    simp only [Matrix.of_apply]
    have hcoeff : ∀ ℓ, (Compress.compressedSpinors K.data K.conjE (spinors.map K.ι)).coeff n ℓ = 0 := by
      intro ℓ
      change (if Compress.Compat K.data (spinors.map K.ι) p.1 p.2 then
        Compress.chi K.data K.conjE (spinors.map K.ι) p.1 p.2 ℓ else 0) = _
      simp only [hζ, ↓reduceIte]
    simp [hcoeff]

end Concrete

end ResCorners

end SymPlGH.Evaluation.Odd.Overlap
