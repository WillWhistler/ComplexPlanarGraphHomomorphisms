module

public import SymPlGH.Evaluation.Odd.Overlap.Programs.CompressedMarginals

/-!
# Slotwise kernels on block spinors

See Section 15.

A slotwise kernel `G_i(x, y)` acts on a coordinate function of a block by
`(G f)(ℓ) = ∑_{ℓ'} ∏_i G_i(ℓ_i, ℓ'_i) f(ℓ')` (`kerApply`). Kernels compose slot by slot
(`kerApply_comp`), the identity kernel fixes `f` (`kerApply_delta`), and a kernel fixes `f` once every
single slot does (`kerApply_fixed`). If `A M = M` for the one-site marginal `M` of `f` at the slot `j`,
the kernel `A` at the slot `j` fixes `f` (`kerApply_single_support`): `‖f - A_j f‖² = Tr((1-A) M (1-A)^*)`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Overlap

namespace Step1

open Factor ResCorners
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped BigOperators

section Generic

variable {K : Type} [Field K]

/-- **A slotwise kernel applied to a coordinate function** of the word `ts`. -/
def kerApply {S : SiteAlphabet} (ts : List (Fin S.types)) (G : ℕ → ℕ → ℕ → K) (f : List ℕ → K)
    (ℓ : List ℕ) : K :=
  ∑ ℓ' ∈ validLists ts, (∏ i ∈ Finset.range ts.length, G i (ℓ.getD i 0) (ℓ'.getD i 0)) * f ℓ'

/-- The identity kernel. -/
def delta (_i x y : ℕ) : K := if x = y then 1 else 0

/-- The kernel `A` at the slot `j` and the identity elsewhere. -/
def single (j : ℕ) (A : ℕ → ℕ → K) (i x y : ℕ) : K := if i = j then A x y else delta i x y

variable {S : SiteAlphabet}

/-- The entries of a valid assignment are below the spins. -/
theorem getD_lt_spinAt {ts : List (Fin S.types)} {ℓ : List ℕ} (h : ℓ ∈ validLists ts) {i : ℕ}
    (hi : i < ts.length) : ℓ.getD i 0 < spinAt ts i := by
  have hm := (mem_validLists ts ℓ).mp h
  rw [spinAt_eq _ _ hi, List.getD_eq_getElem _ _ (by omega)]
  exact hm.2 i (by omega) hi

/-- Valid assignments have the length of the word. -/
alias length_of_valid := SymPlGH.Evaluation.Odd.Overlap.ResCorners.length_of_mem

/-- Applying kernels depends only on their values at the relevant indices. -/
theorem kerApply_congr (ts : List (Fin S.types)) {G G' : ℕ → ℕ → ℕ → K} (f : List ℕ → K) (ℓ : List ℕ)
    (h : ∀ i < ts.length, ∀ y < spinAt ts i, G i (ℓ.getD i 0) y = G' i (ℓ.getD i 0) y) :
    kerApply ts G f ℓ = kerApply ts G' f ℓ := by
  unfold kerApply
  refine Finset.sum_congr rfl fun ℓ' hℓ' => ?_
  first | refine congrArg (HMul.hMul _) ?_ | refine congrArg (HSMul.hSMul _) ?_ | congr 1
  refine Finset.prod_congr rfl fun i hi => ?_
  have hi' := Finset.mem_range.mp hi
  exact h i hi' _ (getD_lt_spinAt hℓ' hi')

/-- Applying kernels depends only on the values of the function on valid assignments. -/
theorem kerApply_congr_fun (ts : List (Fin S.types)) (G : ℕ → ℕ → ℕ → K) {f f' : List ℕ → K}
    (ℓ : List ℕ) (h : ∀ ℓ' ∈ validLists ts, f ℓ' = f' ℓ') :
    kerApply ts G f ℓ = kerApply ts G f' ℓ := by
  unfold kerApply
  exact Finset.sum_congr rfl fun ℓ' hℓ' => by rw [h ℓ' hℓ']

/-- **Kernels compose slot by slot.** -/
theorem kerApply_comp {S₂ : SiteAlphabet} (ts : List (Fin S.types)) (ts₂ : List (Fin S₂.types))
    (hlen : ts.length = ts₂.length) (G H : ℕ → ℕ → ℕ → K) (f : List ℕ → K) (ℓ : List ℕ) :
    kerApply ts G (kerApply ts₂ H f) ℓ =
      kerApply ts₂ (fun i x y => ∑ u ∈ Finset.range (spinAt ts i), G i x u * H i u y) f ℓ := by
  unfold kerApply
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun ℓ₂ _ => ?_
  rw [← hlen, ← sum_validLists_prod ts (fun i u => G i (ℓ.getD i 0) u * H i u (ℓ₂.getD i 0)),
    Finset.sum_mul]
  refine Finset.sum_congr rfl fun ℓ₁ _ => ?_
  rw [Finset.prod_mul_distrib]
  ring

/-- Lists of the same length with equal entries are equal. -/
theorem list_eq_of_getD {ℓ ℓ' : List ℕ} {n : ℕ} (h1 : ℓ.length = n) (h2 : ℓ'.length = n)
    (h : ∀ i < n, ℓ.getD i 0 = ℓ'.getD i 0) : ℓ = ℓ' := by
  apply List.ext_getElem (by omega)
  intro i hi hi'
  have := h i (by omega)
  rwa [List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ hi'] at this

/-- **The identity kernel fixes every coordinate function.** -/
theorem kerApply_delta (ts : List (Fin S.types)) (f : List ℕ → K) {ℓ : List ℕ} (hℓ : ℓ ∈ validLists ts) :
    kerApply ts (delta (K := K)) f ℓ = f ℓ := by
  unfold kerApply
  rw [Finset.sum_eq_single ℓ]
  · simp [delta]
  · intro ℓ' hℓ' hne
    have : ∃ i ∈ Finset.range ts.length, ℓ.getD i 0 ≠ ℓ'.getD i 0 := by
      by_contra hall
      push Not at hall
      exact hne (list_eq_of_getD (length_of_valid hℓ) (length_of_valid hℓ')
        fun i hi => hall i (Finset.mem_range.mpr hi)).symm
    obtain ⟨i, hi, hne'⟩ := this
    rw [Finset.prod_eq_zero hi (by simp only [delta, hne', ↓reduceIte]), zero_mul]
  · intro h; exact absurd hℓ h

/-- The single-slot kernel of the Kronecker delta is the delta kernel. -/
theorem single_delta (j : ℕ) : single j (delta (K := K) j) = delta (K := K) := by
  funext i x y
  unfold single
  split_ifs with h
  · subst h; rfl
  · rfl

/-- **A kernel fixes a coordinate function once every single slot does.** -/
theorem kerApply_fixed (ts : List (Fin S.types)) (G : ℕ → ℕ → ℕ → K) (f : List ℕ → K)
    (hsingle : ∀ j < ts.length, ∀ ℓ ∈ validLists ts, kerApply ts (single j (G j)) f ℓ = f ℓ) :
    ∀ ℓ ∈ validLists ts, kerApply ts G f ℓ = f ℓ := by
  let Gn : ℕ → ℕ → ℕ → ℕ → K := fun n i => if i < n then G i else delta i
  have step : ∀ n ≤ ts.length, ∀ ℓ ∈ validLists ts, kerApply ts (Gn n) f ℓ = f ℓ := by
    intro n
    induction n with
    | zero =>
      intro _ ℓ hℓ
      have : Gn 0 = delta := by funext i; simp [Gn]
      rw [this, kerApply_delta ts f hℓ]
    | succ n ih =>
      intro hn ℓ hℓ
      have hc : kerApply ts (Gn (n + 1)) f ℓ = kerApply ts (fun i x y => ∑ u ∈ Finset.range (spinAt ts i),
          single n (G n) i x u * Gn n i u y) f ℓ := by
        apply kerApply_congr
        intro i hi y hy
        have hx := getD_lt_spinAt hℓ hi
        rcases lt_trichotomy i n with h | h | h
        · have h1 : i < n + 1 := by omega
          simp only [Gn, single, h, h1, ↓reduceIte, Nat.ne_of_lt h, delta, ite_mul, one_mul, zero_mul,
            Finset.sum_ite_eq, Finset.mem_range, hx]
        · subst h
          simp only [Gn, single, lt_irrefl, Nat.lt_succ_self, ↓reduceIte, delta, mul_ite, mul_one,
            mul_zero, Finset.sum_ite_eq', Finset.mem_range, hy]
        · have h1 : ¬ i < n + 1 := by omega
          have h2 : ¬ i < n := by omega
          have h3 : i ≠ n := by omega
          simp only [Gn, single, h1, h2, h3, ↓reduceIte, delta]
          rw [Finset.sum_eq_single (ℓ.getD i 0) (fun u _ hu => by simp only [Ne.symm hu, ↓reduceIte, zero_mul])
            (fun h => absurd (Finset.mem_range.mpr hx) h)]
          simp
      rw [hc, ← kerApply_comp ts ts rfl, kerApply_congr_fun ts _ ℓ (ih (by omega))]
      exact hsingle n (by omega) ℓ hℓ
  intro ℓ hℓ
  rw [kerApply_congr ts f ℓ (G' := Gn ts.length) (fun i hi y _ => by simp [Gn, hi])]
  exact step ts.length le_rfl ℓ hℓ

end Generic

/-! ### The support of a one-site marginal -/

section Support

variable {E : ExactFieldPresentation} {S : SiteAlphabet}

open Classical in
/-- The one-site marginal of a coordinate function on natural indices (the entries of
`blockMarginal`). -/
def margN (σ : E.K →+* E.K) (ts : List (Fin S.types)) (f : List ℕ → E.K) (j x x' : ℕ) : E.K :=
  ∑ ℓ ∈ validLists ts, ∑ ℓ' ∈ validLists ts,
    if ℓ[j]? = some x ∧ ℓ'[j]? = some x' ∧ (∀ i, i ≠ j → ℓ[i]? = ℓ'[i]?) then f ℓ * σ (f ℓ') else 0

/-- The block marginal is the natural-index marginal. -/
theorem blockMarginal_eq_margN (σ : E.K →+* E.K) (spinors : SpinorList E S) (k : Fin spinors.size)
    (j : ℕ) (n : ℕ) (x x' : Fin n) :
    blockMarginal spinors σ k j n x x' = margN σ (spinors.sites k) (spinors.coeff k) j x x' := by
  unfold blockMarginal margN
  simp only [Matrix.of_apply]

/-- A valid list has an entry at each site. -/
theorem getElem?_of_valid {ts : List (Fin S.types)} {ℓ : List ℕ} (h : ℓ ∈ validLists ts) {i : ℕ}
    (hi : i < ts.length) : ℓ[i]? = some (ℓ.getD i 0) := by
  have := length_of_valid h
  rw [List.getD_eq_getElem _ _ (by omega), List.getElem?_eq_getElem (by omega)]

/-- For valid lists, agreeing off position `j` with given values at `j`, in two equivalent forms. -/
theorem cond_valid {ts : List (Fin S.types)} {ℓ ℓ' : List ℕ} (h : ℓ ∈ validLists ts)
    (h' : ℓ' ∈ validLists ts) {j : ℕ} (hj : j < ts.length) (x x' : ℕ) :
    (ℓ[j]? = some x ∧ ℓ'[j]? = some x' ∧ ∀ i, i ≠ j → ℓ[i]? = ℓ'[i]?) ↔
      (x = ℓ.getD j 0 ∧ x' = ℓ'.getD j 0) ∧
        ∀ i ∈ (Finset.range ts.length).erase j, ℓ.getD i 0 = ℓ'.getD i 0 := by
  rw [getElem?_of_valid h hj, getElem?_of_valid h' hj]
  have hl := length_of_valid h
  have hl' := length_of_valid h'
  have hagree : (∀ i, i ≠ j → ℓ[i]? = ℓ'[i]?) ↔
      ∀ i ∈ (Finset.range ts.length).erase j, ℓ.getD i 0 = ℓ'.getD i 0 := by
    constructor
    · intro hall i hi
      have hij := Finset.ne_of_mem_erase hi
      have hi' := Finset.mem_range.mp (Finset.mem_of_mem_erase hi)
      have := hall i hij
      rw [getElem?_of_valid h hi', getElem?_of_valid h' hi'] at this
      exact Option.some_injective _ this
    · intro hall i hij
      by_cases hi : i < ts.length
      · rw [getElem?_of_valid h hi, getElem?_of_valid h' hi,
          hall i (Finset.mem_erase.mpr ⟨hij, Finset.mem_range.mpr hi⟩)]
      · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]
  rw [hagree]
  constructor
  · rintro ⟨h1, h2, h3⟩
    exact ⟨⟨(Option.some_injective _ h1).symm, (Option.some_injective _ h2).symm⟩, h3⟩
  · rintro ⟨⟨rfl, rfl⟩, h3⟩
    exact ⟨rfl, rfl, h3⟩

/-- The marginal summed against a kernel at the slot. -/
theorem sum_margN (σ : E.K →+* E.K) (ts : List (Fin S.types)) (f : List ℕ → E.K) {j : ℕ}
    (hj : j < ts.length) (F : ℕ → ℕ → E.K) :
    ∑ y ∈ Finset.range (spinAt ts j), ∑ y' ∈ Finset.range (spinAt ts j), F y y' * margN σ ts f j y y' =
      ∑ ℓ ∈ validLists ts, ∑ ℓ' ∈ validLists ts, f ℓ * σ (f ℓ') *
        ((∏ i ∈ (Finset.range ts.length).erase j, if ℓ.getD i 0 = ℓ'.getD i 0 then (1 : E.K) else 0) *
          F (ℓ.getD j 0) (ℓ'.getD j 0)) := by
  classical
  have e1 : ∀ y y', F y y' * margN σ ts f j y y' = ∑ ℓ ∈ validLists ts, ∑ ℓ' ∈ validLists ts,
      F y y' * (if ℓ[j]? = some y ∧ ℓ'[j]? = some y' ∧ (∀ i, i ≠ j → ℓ[i]? = ℓ'[i]?) then
        f ℓ * σ (f ℓ') else 0) := by
    intro y y'
    unfold margN
    rw [Finset.mul_sum]
    simp_rw [Finset.mul_sum]
  simp_rw [e1]
  calc _ = ∑ y ∈ Finset.range (spinAt ts j), ∑ ℓ ∈ validLists ts, ∑ y' ∈ Finset.range (spinAt ts j),
        ∑ ℓ' ∈ validLists ts, F y y' * (if ℓ[j]? = some y ∧ ℓ'[j]? = some y' ∧
          (∀ i, i ≠ j → ℓ[i]? = ℓ'[i]?) then f ℓ * σ (f ℓ') else 0) :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ ℓ ∈ validLists ts, ∑ y ∈ Finset.range (spinAt ts j), ∑ y' ∈ Finset.range (spinAt ts j),
        ∑ ℓ' ∈ validLists ts, F y y' * (if ℓ[j]? = some y ∧ ℓ'[j]? = some y' ∧
          (∀ i, i ≠ j → ℓ[i]? = ℓ'[i]?) then f ℓ * σ (f ℓ') else 0) := Finset.sum_comm
    _ = ∑ ℓ ∈ validLists ts, ∑ y ∈ Finset.range (spinAt ts j), ∑ ℓ' ∈ validLists ts,
        ∑ y' ∈ Finset.range (spinAt ts j), F y y' * (if ℓ[j]? = some y ∧ ℓ'[j]? = some y' ∧
          (∀ i, i ≠ j → ℓ[i]? = ℓ'[i]?) then f ℓ * σ (f ℓ') else 0) :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ ℓ ∈ validLists ts, ∑ ℓ' ∈ validLists ts, ∑ y ∈ Finset.range (spinAt ts j),
        ∑ y' ∈ Finset.range (spinAt ts j), F y y' * (if ℓ[j]? = some y ∧ ℓ'[j]? = some y' ∧
          (∀ i, i ≠ j → ℓ[i]? = ℓ'[i]?) then f ℓ * σ (f ℓ') else 0) :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = _ := by
      refine Finset.sum_congr rfl fun ℓ hℓ => Finset.sum_congr rfl fun ℓ' hℓ' => ?_
      have ha := getD_lt_spinAt hℓ hj
      have hb := getD_lt_spinAt hℓ' hj
      simp only [cond_valid hℓ hℓ' hj]
      rw [Finset.prod_boole]
      have key : ∀ y y', F y y' * (if (y = ℓ.getD j 0 ∧ y' = ℓ'.getD j 0) ∧
          (∀ i ∈ (Finset.range ts.length).erase j, ℓ.getD i 0 = ℓ'.getD i 0) then f ℓ * σ (f ℓ') else 0) =
          if y = ℓ.getD j 0 then (if y' = ℓ'.getD j 0 then F (ℓ.getD j 0) (ℓ'.getD j 0) *
            (if (∀ i ∈ (Finset.range ts.length).erase j, ℓ.getD i 0 = ℓ'.getD i 0) then
              f ℓ * σ (f ℓ') else 0) else 0) else 0 := by
        intro y y'
        by_cases h1 : y = ℓ.getD j 0
        · subst h1
          by_cases h2 : y' = ℓ'.getD j 0
          · subst h2
            simp
          · simp only [h2, and_false, false_and, ↓reduceIte, mul_zero]
        · simp only [h1, false_and, ↓reduceIte, mul_zero]
      simp only [key]
      rw [Finset.sum_eq_single (ℓ.getD j 0) (fun y _ hy => by simp only [hy, ↓reduceIte, Finset.sum_const_zero])
        (fun h => absurd (Finset.mem_range.mpr ha) h)]
      rw [Finset.sum_eq_single (ℓ'.getD j 0) (fun y _ hy => by simp only [hy, ↓reduceIte])
        (fun h => absurd (Finset.mem_range.mpr hb) h)]
      simp only [↓reduceIte]
      split_ifs <;> ring

/-- The product of a single-slot kernel against its conjugate factors into deltas off `j` and a sum
    at `j`. -/
theorem prod_single {K : Type} [Field K] (σ : K →+* K) (ts : List (Fin S.types)) {j : ℕ} (hj : j < ts.length)
    (B : ℕ → ℕ → K) {ℓ₁ ℓ₂ : List ℕ} (h₁ : ℓ₁ ∈ validLists ts) :
    ∏ i ∈ Finset.range ts.length, ∑ x ∈ Finset.range (spinAt ts i),
        single j B i x (ℓ₁.getD i 0) * σ (single j B i x (ℓ₂.getD i 0)) =
      (∏ i ∈ (Finset.range ts.length).erase j, if ℓ₁.getD i 0 = ℓ₂.getD i 0 then (1 : K) else 0) *
        ∑ x ∈ Finset.range (spinAt ts j), B x (ℓ₁.getD j 0) * σ (B x (ℓ₂.getD j 0)) := by
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_range.mpr hj), mul_comm]
  congr 1
  · refine Finset.prod_congr rfl fun i hi => ?_
    have hij := Finset.ne_of_mem_erase hi
    have hi' := Finset.mem_range.mp (Finset.mem_of_mem_erase hi)
    have ha := getD_lt_spinAt h₁ hi'
    simp only [single, hij, ↓reduceIte, delta, apply_ite σ, map_one, map_zero, mul_ite, mul_one,
      mul_zero]
    rw [Finset.sum_eq_single (ℓ₁.getD i 0)]
    · simp
    · intro x _ hx
      rw [List.getD_eq_getElem?_getD] at hx
      simp [hx]
    · intro h; exact absurd (Finset.mem_range.mpr ha) h
  · simp only [single, ↓reduceIte]

/-- Applying a single-slot kernel acts by `A` at position `j` and by the identity elsewhere. -/
theorem kerApply_single (ts : List (Fin S.types)) {j : ℕ} (hj : j < ts.length) (A : ℕ → ℕ → E.K)
    (f : List ℕ → E.K) (ℓ : List ℕ) :
    kerApply ts (single j A) f ℓ = ∑ ℓ' ∈ validLists ts,
      ((∏ i ∈ (Finset.range ts.length).erase j, delta i (ℓ.getD i 0) (ℓ'.getD i 0)) *
        A (ℓ.getD j 0) (ℓ'.getD j 0)) * f ℓ' := by
  unfold kerApply
  refine Finset.sum_congr rfl fun ℓ' _ => ?_
  first | refine congrArg (HMul.hMul _) ?_ | refine congrArg (HSMul.hSMul _) ?_ | congr 1
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_range.mpr hj), mul_comm]
  congr 1
  · refine Finset.prod_congr rfl fun i hi => ?_
    simp [single, Finset.ne_of_mem_erase hi]
  · simp [single]

/-- **A kernel at one slot fixes a coordinate function when it fixes its marginal there**:
`A M = M` gives `A_j f = f` on the valid index lists. -/
theorem kerApply_single_support (σ : E.K →+* E.K)
    (hσ : ∀ z, E.complexEmbedding (σ z) = starRingEnd ℂ (E.complexEmbedding z))
    (ts : List (Fin S.types)) (f : List ℕ → E.K) {j : ℕ} (hj : j < ts.length) (A : ℕ → ℕ → E.K)
    (hA : ∀ s < spinAt ts j, ∀ x' < spinAt ts j,
      ∑ x ∈ Finset.range (spinAt ts j), A s x * margN σ ts f j x x' = margN σ ts f j s x') :
    ∀ ℓ ∈ validLists ts, kerApply ts (single j A) f ℓ = f ℓ := by
  classical
  set B : ℕ → ℕ → E.K := fun x y => delta j x y - A x y with hBdef
  set g : List ℕ → E.K := kerApply ts (single j B) f with hgdef
  have hg : ∀ ℓ ∈ validLists ts, g ℓ = f ℓ - kerApply ts (single j A) f ℓ := by
    intro ℓ hℓ
    have h1 := kerApply_delta ts f hℓ
    rw [← single_delta (K := E.K) j, kerApply_single ts hj] at h1
    rw [hgdef, kerApply_single ts hj, kerApply_single ts hj, ← h1, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun ℓ' _ => ?_
    simp only [hBdef]
    ring
  -- the squared norm of `g`
  have hnorm : ∑ ℓ ∈ validLists ts, g ℓ * σ (g ℓ) = 0 := by
    have e1 : ∑ ℓ ∈ validLists ts, g ℓ * σ (g ℓ) = ∑ ℓ₁ ∈ validLists ts, ∑ ℓ₂ ∈ validLists ts,
        f ℓ₁ * σ (f ℓ₂) * ∏ i ∈ Finset.range ts.length, ∑ x ∈ Finset.range (spinAt ts i),
          single j B i x (ℓ₁.getD i 0) * σ (single j B i x (ℓ₂.getD i 0)) := by
      simp only [hgdef, kerApply, map_sum, map_mul, map_prod, Finset.sum_mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun ℓ₁ _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun ℓ₂ _ => ?_
      rw [← sum_validLists_prod ts, Finset.mul_sum]
      refine Finset.sum_congr rfl fun ℓ _ => ?_
      rw [Finset.prod_mul_distrib]
      ring
    rw [e1]
    have e2 : ∀ ℓ₁ ∈ validLists ts, ∀ ℓ₂ ∈ validLists ts,
        f ℓ₁ * σ (f ℓ₂) * ∏ i ∈ Finset.range ts.length, ∑ x ∈ Finset.range (spinAt ts i),
          single j B i x (ℓ₁.getD i 0) * σ (single j B i x (ℓ₂.getD i 0)) =
        f ℓ₁ * σ (f ℓ₂) *
          ((∏ i ∈ (Finset.range ts.length).erase j, if ℓ₁.getD i 0 = ℓ₂.getD i 0 then (1 : E.K) else 0) *
            (fun y y' => ∑ x ∈ Finset.range (spinAt ts j), B x y * σ (B x y')) (ℓ₁.getD j 0) (ℓ₂.getD j 0)) :=
      fun ℓ₁ h₁ ℓ₂ _ => by rw [prod_single σ ts hj B h₁]
    rw [Finset.sum_congr rfl fun ℓ₁ h₁ => Finset.sum_congr rfl fun ℓ₂ h₂ => e2 ℓ₁ h₁ ℓ₂ h₂,
      ← sum_margN σ ts f hj (fun y y' => ∑ x ∈ Finset.range (spinAt ts j), B x y * σ (B x y'))]
    simp only [Finset.sum_mul]
    rw [Finset.sum_congr rfl fun y _ => Finset.sum_comm, Finset.sum_comm]
    refine Finset.sum_eq_zero fun x hx => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun y' hy' => ?_
    have hx' := Finset.mem_range.mp hx
    have h0 : ∑ y ∈ Finset.range (spinAt ts j), B x y * margN σ ts f j y y' = 0 := by
      simp only [hBdef, sub_mul, Finset.sum_sub_distrib, delta, ite_mul, one_mul, zero_mul,
        Finset.sum_ite_eq, Finset.mem_range, hx', ↓reduceIte]
      rw [hA x hx' y' (Finset.mem_range.mp hy'), sub_self]
    calc ∑ y ∈ Finset.range (spinAt ts j), B x y * σ (B x y') * margN σ ts f j y y'
        = (∑ y ∈ Finset.range (spinAt ts j), B x y * margN σ ts f j y y') * σ (B x y') := by
          rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun y _ => by ring
      _ = 0 := by rw [h0, zero_mul]
  -- positivity
  have hzero : ∀ ℓ ∈ validLists ts, g ℓ = 0 := by
    have hc := congrArg E.complexEmbedding hnorm
    rw [map_sum, map_zero] at hc
    have hc' : ∑ ℓ ∈ validLists ts, (Complex.normSq (E.complexEmbedding (g ℓ)) : ℂ) = 0 := by
      rw [← hc]
      refine Finset.sum_congr rfl fun ℓ _ => ?_
      rw [map_mul, hσ, Complex.mul_conj]
    have hr : ∑ ℓ ∈ validLists ts, Complex.normSq (E.complexEmbedding (g ℓ)) = 0 := by exact_mod_cast hc'
    intro ℓ hℓ
    have := (Finset.sum_eq_zero_iff_of_nonneg (fun ℓ _ => Complex.normSq_nonneg _)).mp hr ℓ hℓ
    rw [Complex.normSq_eq_zero, map_eq_zero_iff _ E.complexEmbedding.injective] at this
    exact this
  intro ℓ hℓ
  have := hg ℓ hℓ
  rw [hzero ℓ hℓ] at this
  exact (sub_eq_zero.mp this.symm).symm

end Support

end Step1

end SymPlGH.Evaluation.Odd.Overlap
