module

public import SymPlGH.Evaluation.Odd.Overlap.Programs.MarginalForms
public import SymPlGH.Evaluation.Odd.Overlap.Programs.PinChains

/-!
# The projected marginals: their sum and the conditioned marginals of the text

See Lemma 12.7.

* `sum_projMarg`: `∑_ζ projMarg f ζ = ∑_d r_d B r_d`, with `B = margMat f` the marginal of the
  unprojected density at the slot; `sum_projMarg_of_scalar`: when `B = c 1`, the sum is `c 1`.
* `blockMarginal_eq_margMat`: `B` is the one-site marginal `blockMarginal` of Skeleton.lean.
* `condMarginal_eq_projMarg`: the conditioned marginal `condMarginal` of PinChains.lean at the
  points `z` is the projected marginal at the tuple `toCode z`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Overlap

namespace Refine

open Matrix Moves KronLaws Pins GradedDensity
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped BigOperators

variable {L : ExactFieldPresentation} {S : SiteAlphabet} {conj : L.K →+* L.K}
variable {m : Fin S.types → ℕ} {r : (t : Fin S.types) → Fin (m t) → SiteTensor L S [] [t]}

/-- Index tuples have decidable equality. -/
@[instance_reducible]
def spinIdxDecEq : ∀ w : List (Fin S.types), DecidableEq (SpinIdx S w)
  | [] => inferInstanceAs (DecidableEq Unit)
  | _ :: w => @instDecidableEqProd _ _ _ (spinIdxDecEq w)

instance (w : List (Fin S.types)) : DecidableEq (SpinIdx S w) := spinIdxDecEq w

/-- The index of a tuple at the slot `i`. -/
def spinAt : ∀ (w : List (Fin S.types)) (i : Fin w.length), SpinIdx S w → Fin (S.spin w[i])
  | _ :: _, ⟨0, _⟩, a => a.1
  | _ :: w, ⟨i + 1, h⟩, a => spinAt w ⟨i, Nat.lt_of_succ_lt_succ h⟩ a.2

variable (L) in
/-- `1` when two tuples agree at every slot but `i`, else `0`. -/
def eqExcept : ∀ (w : List (Fin S.types)), Fin w.length → SpinIdx S w → SpinIdx S w → L.K
  | _ :: _, ⟨0, _⟩, a, b => if a.2 = b.2 then 1 else 0
  | _ :: w, ⟨i + 1, h⟩, a, b =>
      (if a.1 = b.1 then 1 else 0) * eqExcept w ⟨i, Nat.lt_of_succ_lt_succ h⟩ a.2 b.2

/-- The one-site marginal at the slot `i` of the density of `f`, on index tuples. -/
def margMat (conj : L.K →+* L.K) (w : List (Fin S.types)) (i : Fin w.length) (f : List ℕ → L.K) :
    Matrix (Fin (S.spin w[i])) (Fin (S.spin w[i])) L.K :=
  Matrix.of fun x y => ∑ a, ∑ b, f (idxList a) * conj (f (idxList b)) *
    ((if spinAt w i a = x then 1 else 0) * (if spinAt w i b = y then 1 else 0) * eqExcept L w i a b)

variable {C : ActualCollection L S conj}

/-- Given resolutions at every type, the entries of the resolution at `t` sum to the identity. -/
theorem sum_ent (hr : ∀ t, IsResolution C t (m t) (r t)) (t : Fin S.types) (x y : Fin (S.spin t)) :
    ∑ d, ent (r t d) x y = if x = y then 1 else 0 := by
  have h := congrFun (congrFun (hr t).sum ((x, y), ())) ()
  rw [Matrix.sum_apply] at h
  exact h

/-- Given resolutions at every type, the pair coefficients summed over code indices give the
    Kronecker delta. -/
theorem sum_pairCoeff (hr : ∀ t, IsResolution C t (m t) (r t)) :
    ∀ (w : List (Fin S.types)) (a b : SpinIdx S w),
      ∑ ζ : CodeIdx m w, pairCoeff r w ζ a b = if a = b then 1 else 0
  | [], _, _ => by simp [pairCoeff]
  | t :: w, a, b => by
    change ∑ ζ : Fin (m t) × CodeIdx m w, ent (r t ζ.1) b.1 a.1 * pairCoeff r w ζ.2 a.2 b.2 = _
    rw [Fintype.sum_prod_type' (f := fun d ζ' => ent (r t d) b.1 a.1 * pairCoeff r w ζ' a.2 b.2),
      ← Finset.sum_mul_sum, sum_ent hr, sum_pairCoeff hr w]
    by_cases h1 : a.1 = b.1 <;> by_cases h2 : a.2 = b.2 <;>
      simp [h1, h2, Prod.ext_iff, eq_comm]

/-- Given resolutions at every type, the marginal coefficients summed over code indices reduce to
    the resolution entries at slot `i`. -/
theorem sum_margCoeff (hr : ∀ t, IsResolution C t (m t) (r t)) :
    ∀ (w : List (Fin S.types)) (i : Fin w.length) (a b : SpinIdx S w) (s s' : Fin (S.spin w[i])),
      ∑ ζ : CodeIdx m w, margCoeff r w i ζ a b s s' =
        ∑ d, ent (r w[i] d) s (spinAt w i a) * ent (r w[i] d) (spinAt w i b) s' * eqExcept L w i a b
  | t :: w, ⟨0, _⟩, a, b, s, s' => by
    change ∑ ζ : Fin (m t) × CodeIdx m w,
        ent (r t ζ.1) s a.1 * ent (r t ζ.1) b.1 s' * pairCoeff r w ζ.2 a.2 b.2 =
      ∑ d, ent (r t d) s a.1 * ent (r t d) b.1 s' * (if a.2 = b.2 then 1 else 0)
    rw [Fintype.sum_prod_type' (f := fun d ζ' => ent (r t d) s a.1 * ent (r t d) b.1 s' *
      pairCoeff r w ζ' a.2 b.2)]
    simp_rw [← Finset.mul_sum, sum_pairCoeff hr w]
  | t :: w, ⟨i + 1, hi⟩, a, b, s, s' => by
    change ∑ ζ : Fin (m t) × CodeIdx m w,
        ent (r t ζ.1) b.1 a.1 * margCoeff r w ⟨i, Nat.lt_of_succ_lt_succ hi⟩ ζ.2 a.2 b.2 s s' =
      ∑ d, ent (r w[(⟨i, Nat.lt_of_succ_lt_succ hi⟩ : Fin w.length)] d) s
          (spinAt w ⟨i, Nat.lt_of_succ_lt_succ hi⟩ a.2) *
        ent (r w[(⟨i, Nat.lt_of_succ_lt_succ hi⟩ : Fin w.length)] d)
          (spinAt w ⟨i, Nat.lt_of_succ_lt_succ hi⟩ b.2) s' *
        ((if a.1 = b.1 then 1 else 0) * eqExcept L w ⟨i, Nat.lt_of_succ_lt_succ hi⟩ a.2 b.2)
    rw [Fintype.sum_prod_type' (f := fun d ζ' => ent (r t d) b.1 a.1 *
      margCoeff r w ⟨i, Nat.lt_of_succ_lt_succ hi⟩ ζ' a.2 b.2 s s'), ← Finset.sum_mul_sum, sum_ent hr,
      sum_margCoeff hr w ⟨i, Nat.lt_of_succ_lt_succ hi⟩ a.2 b.2 s s', Finset.mul_sum]
    refine Finset.sum_congr rfl fun d _ => ?_
    by_cases h : a.1 = b.1
    · simp [h]
    · simp [h, Ne.symm h]

/-- The matrix of a point of a resolution. -/
def entMat {t : Fin S.types} (v : SiteTensor L S [] [t]) : Matrix (Fin (S.spin t)) (Fin (S.spin t)) L.K :=
  Matrix.of (ent v)

/-- The matrix unit `E_{xy}`. -/
def unitMat {n : ℕ} (x y : Fin n) : Matrix (Fin n) (Fin n) L.K :=
  Matrix.of fun x' y' => (if x = x' then 1 else 0) * (if y = y' then 1 else 0)

/-- The marginal matrix at slot `i` expands as a double sum over spin indices of the coefficient
    products times matrix units. -/
theorem margMat_eq_sum (w : List (Fin S.types)) (i : Fin w.length) (f : List ℕ → L.K) :
    margMat conj w i f = ∑ a, ∑ b, (f (idxList a) * conj (f (idxList b)) * eqExcept L w i a b) •
      unitMat (L := L) (spinAt w i a) (spinAt w i b) := by
  ext x y
  simp only [margMat, unitMat, Matrix.of_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  ring

/-- Sandwiching a matrix unit between `R` and `R'` gives the product of the corresponding entries. -/
theorem sandwich_unitMat {n : ℕ} (R R' : Matrix (Fin n) (Fin n) L.K) (x y s s' : Fin n) :
    (R * unitMat (L := L) x y * R') s s' = R s x * R' y s' := by
  have h1 : ∀ x1, (R * unitMat (L := L) x y) s x1 = R s x * (if y = x1 then 1 else 0) := by
    intro x1
    rw [Matrix.mul_apply, Finset.sum_eq_single x]
    · simp [unitMat]
    · intro b _ hb
      simp [unitMat, Ne.symm hb]
    · simp
  rw [Matrix.mul_apply]
  simp_rw [h1]
  rw [Finset.sum_eq_single y]
  · simp
  · intro b _ hb
    simp [Ne.symm hb]
  · simp

/-- **The sum of the projected marginals over the points.** -/
theorem sum_projMarg (hr : ∀ t, IsResolution C t (m t) (r t)) (w : List (Fin S.types))
    (i : Fin w.length) (f : List ℕ → L.K) :
    ∑ ζ : CodeIdx m w, projMarg r conj w i f ζ =
      ∑ d, entMat (r w[i] d) * margMat conj w i f * entMat (r w[i] d) := by
  ext s s'
  rw [margMat_eq_sum]
  simp only [Finset.mul_sum, Finset.sum_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.sum_apply,
    Matrix.smul_apply, smul_eq_mul, sandwich_unitMat, projMarg, Matrix.of_apply]
  rw [Finset.sum_comm (s := (Finset.univ : Finset (CodeIdx m w)))]
  conv_rhs => rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin (m w[i]))))]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_comm (s := (Finset.univ : Finset (CodeIdx m w)))]
  conv_rhs => rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin (m w[i]))))]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [← Finset.mul_sum, sum_margCoeff hr w i a b s s', Finset.mul_sum]
  refine Finset.sum_congr rfl fun d _ => ?_
  simp only [entMat, Matrix.of_apply]
  ring

/-- Given resolutions at every type, each resolution matrix is idempotent. -/
theorem entMat_mul_self (hr : ∀ t, IsResolution C t (m t) (r t)) {t : Fin S.types} (d : Fin (m t)) :
    entMat (r t d) * entMat (r t d) = entMat (r t d) := by
  ext x y
  simpa [entMat, Matrix.mul_apply] using prod_entries (hr t) d d x y

/-- Given resolutions at every type, the resolution matrices at `t` sum to the identity. -/
theorem sum_entMat (hr : ∀ t, IsResolution C t (m t) (r t)) (t : Fin S.types) :
    ∑ d, entMat (r t d) = 1 := by
  ext x y
  rw [Matrix.sum_apply]
  simpa [entMat, Matrix.one_apply] using sum_ent hr t x y

/-- **The sum of the projected marginals of a scalar marginal is that scalar.** -/
theorem sum_projMarg_of_scalar (hr : ∀ t, IsResolution C t (m t) (r t)) (w : List (Fin S.types))
    (i : Fin w.length) (f : List ℕ → L.K) {c : L.K} (hc : margMat conj w i f = c • 1) :
    ∑ ζ : CodeIdx m w, projMarg r conj w i f ζ = c • 1 := by
  rw [sum_projMarg hr, hc]
  simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, entMat_mul_self hr]
  rw [← Finset.smul_sum, sum_entMat hr]

/-! ### Index lists -/

/-- A sum over valid assignments of a word is a sum over spin indices. -/
theorem sum_validLists : ∀ (w : List (Fin S.types)) (F : List ℕ → L.K),
    ∑ ℓ ∈ blockMarginal.validLists (S := S) w, F ℓ = ∑ a : SpinIdx S w, F (idxList a)
  | [], F => by simp [blockMarginal.validLists, idxList]
  | t :: w, F => by
    unfold blockMarginal.validLists
    rw [Finset.sum_image (fun p _ q _ h => by
      simp only [List.cons.injEq] at h
      exact Prod.ext h.1 h.2), Finset.sum_product]
    simp_rw [sum_validLists w (fun ℓ => F (_ :: ℓ))]
    rw [Fintype.sum_prod_type]
    exact (Fin.sum_univ_eq_sum_range (fun x => ∑ a : SpinIdx S w, F (x :: idxList a)) _).symm

/-- The index list of a spin index at slot `i` is its spin at `i`. -/
theorem getElem?_idxList : ∀ (w : List (Fin S.types)) (i : Fin w.length) (a : SpinIdx S w),
    (idxList a)[(i : ℕ)]? = some (spinAt w i a).val
  | _ :: _, ⟨0, _⟩, _ => rfl
  | _ :: w, ⟨i + 1, h⟩, a => getElem?_idxList w ⟨i, Nat.lt_of_succ_lt_succ h⟩ a.2

/-- The index list of a spin index at slot `i` is its spin at `i`. -/
theorem getD_idxList (w : List (Fin S.types)) (i : Fin w.length) (a : SpinIdx S w) :
    (idxList a).getD i 0 = (spinAt w i a).val := by
  rw [List.getD_eq_getElem?_getD, getElem?_idxList]
  rfl

/-- The index list map is injective. -/
theorem idxList_injective : ∀ {w : List (Fin S.types)} {a b : SpinIdx S w}, idxList a = idxList b → a = b
  | [], _, _, _ => rfl
  | _ :: _, _, _, h => by
    simp only [idxList, List.cons.injEq] at h
    exact Prod.ext (Fin.ext h.1) (idxList_injective h.2)

open Classical in
/-- Equality away from slot `i` is the indicator that the index lists agree at every other slot. -/
theorem eqExcept_eq : ∀ (w : List (Fin S.types)) (i : Fin w.length) (a b : SpinIdx S w),
    eqExcept L w i a b =
      if (∀ j : ℕ, j ≠ i → (idxList a)[j]? = (idxList b)[j]?) then 1 else 0
  | t :: w, ⟨0, _⟩, a, b => by
    have hiff : a.2 = b.2 ↔ ∀ j : ℕ, j ≠ 0 → (idxList a)[j]? = (idxList b)[j]? := by
      constructor
      · intro h j hj
        obtain ⟨j', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj
        change (idxList a.2)[j']? = (idxList b.2)[j']?
        rw [h]
      · intro h
        apply idxList_injective
        apply List.ext_getElem?
        intro j
        exact h (j + 1) (Nat.succ_ne_zero j)
    change (if a.2 = b.2 then (1 : L.K) else 0) = _
    by_cases h : a.2 = b.2
    · rw [ite_eq_left h, ite_eq_left (hiff.mp h)]
    · rw [ite_eq_right (h), ite_eq_right ((fun h' => h (hiff.mpr h')))]
  | t :: w, ⟨i + 1, hi⟩, a, b => by
    have ih := eqExcept_eq w ⟨i, Nat.lt_of_succ_lt_succ hi⟩ a.2 b.2
    change (if a.1 = b.1 then (1 : L.K) else 0) * eqExcept L w ⟨i, _⟩ a.2 b.2 = _
    rw [ih]
    have hiff : (a.1 = b.1 ∧ ∀ j : ℕ, j ≠ i → (idxList a.2)[j]? = (idxList b.2)[j]?) ↔
        ∀ j : ℕ, j ≠ i + 1 → (idxList a)[j]? = (idxList b)[j]? := by
      constructor
      · rintro ⟨h1, h2⟩ j hj
        cases j with
        | zero => change some a.1.val = some b.1.val; rw [h1]
        | succ j => exact h2 j (fun e => hj (by rw [e]))
      · intro h
        refine ⟨Fin.ext (Option.some_inj.mp (h 0 (by omega))), fun j hj => h (j + 1) (by omega)⟩
    by_cases h1 : a.1 = b.1 <;>
      by_cases h2 : ∀ j : ℕ, j ≠ i → (idxList a.2)[j]? = (idxList b.2)[j]?
    · rw [ite_eq_left h1, ite_eq_left h2, ite_eq_left (hiff.mp ⟨h1, h2⟩), mul_one]
    · rw [ite_eq_left h1, ite_eq_right (h2), ite_eq_right ((fun h' => h2 (hiff.mpr h').2)), mul_zero]
    · rw [ite_eq_right (h1), ite_eq_right ((fun h' => h1 (hiff.mpr h').1)), zero_mul]
    · rw [ite_eq_right (h1), ite_eq_right ((fun h' => h1 (hiff.mpr h').1)), zero_mul]

/-- **The one-site marginal of Skeleton.lean on index tuples.** -/
theorem blockMarginal_eq_margMat (spinors : SpinorList L S) (k : Fin spinors.size)
    (i : Fin (spinors.sites k).length) :
    blockMarginal spinors conj k i (S.spin (spinors.sites k)[i]) =
      margMat conj (spinors.sites k) i (spinors.coeff k) := by
  classical
  ext x y
  simp only [blockMarginal, margMat, Matrix.of_apply]
  rw [sum_validLists]
  simp_rw [sum_validLists]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rw [getElem?_idxList, getElem?_idxList, eqExcept_eq]
  simp only [Option.some.injEq, Fin.val_inj]
  by_cases ha : spinAt (spinors.sites k) i a = x <;> by_cases hb : spinAt (spinors.sites k) i b = y <;>
    by_cases hj : ∀ j : ℕ, j ≠ i → (idxList a)[j]? = (idxList b)[j]? <;>
    simp [ha, hb, hj]

/-! ### The conditioned marginals of the text -/

/-- The tuple of points of a function on the slots. -/
def toCode : ∀ w : List (Fin S.types), ((j : Fin w.length) → Fin (m w[j])) → CodeIdx m w
  | [], _ => ()
  | _ :: w, z => (z ⟨0, Nat.succ_pos _⟩, toCode w fun j => z j.succ)

/-- The site entry of `v` at the values of `x` and `y` is the entry `ent v x y`. -/
theorem siteEntry_val {t : Fin S.types} (v : SiteTensor L S [] [t]) (x y : Fin (S.spin t)) :
    siteEntry v x.val y.val = ent v x y := by
  simp [siteEntry, ent]

/-- A product over all slots but `i` is the product with the factor at `i` replaced by one. -/
theorem prod_erase_eq {n : ℕ} (i : Fin n) (g : Fin n → L.K) :
    ∏ j ∈ Finset.univ.erase i, g j = ∏ j, if j = i then 1 else g j := by
  rw [Finset.prod_ite, Finset.prod_const_one, one_mul, Finset.filter_ne']

/-- The pair coefficient at a code index is the product over slots of the resolution entries. -/
theorem pairCoeff_toCode : ∀ (w : List (Fin S.types)) (z : (j : Fin w.length) → Fin (m w[j]))
    (a b : SpinIdx S w),
    pairCoeff r w (toCode w z) a b = ∏ j, ent (r w[j] (z j)) (spinAt w j b) (spinAt w j a)
  | [], _, _, _ => rfl
  | t :: w, z, a, b => by
    erw [Fin.prod_univ_succ]
    change ent (r t (z ⟨0, _⟩)) b.1 a.1 * pairCoeff r w (toCode w fun j => z j.succ) a.2 b.2 = _
    rw [pairCoeff_toCode w (fun j => z j.succ) a.2 b.2]
    rfl

/-- The marginal coefficient at a code index is the resolution entry at slot `i` times the product
    of entries at the other slots. -/
theorem margCoeff_toCode : ∀ (w : List (Fin S.types)) (i : Fin w.length)
    (z : (j : Fin w.length) → Fin (m w[j])) (a b : SpinIdx S w) (s s' : Fin (S.spin w[i])),
    margCoeff r w i (toCode w z) a b s s' =
      ent (r w[i] (z i)) s (spinAt w i a) * ent (r w[i] (z i)) (spinAt w i b) s' *
        ∏ j ∈ Finset.univ.erase i, ent (r w[j] (z j)) (spinAt w j b) (spinAt w j a)
  | t :: w, ⟨0, h0⟩, z, a, b, s, s' => by
    rw [prod_erase_eq]
    erw [Fin.prod_univ_succ]
    change ent (r t (z ⟨0, _⟩)) s a.1 * ent (r t (z ⟨0, _⟩)) b.1 s' *
      pairCoeff r w (toCode w fun j => z j.succ) a.2 b.2 = _
    rw [pairCoeff_toCode w (fun j => z j.succ) a.2 b.2]
    have e0 : (0 : Fin (w.length + 1)) = ⟨0, h0⟩ := rfl
    have e1 : ∀ x : Fin w.length, (x.succ = (⟨0, h0⟩ : Fin (w.length + 1))) ↔ False :=
      fun x => ⟨fun e => Fin.succ_ne_zero x e, False.elim⟩
    simp only [e0, e1, ↓reduceIte, one_mul]
    exact (show ∀ x y u : L.K, x * y * u = x * y * u from fun _ _ _ => rfl) _ _ _
  | t :: w, ⟨i + 1, hi⟩, z, a, b, s, s' => by
    rw [prod_erase_eq]
    erw [Fin.prod_univ_succ]
    change ent (r t (z ⟨0, _⟩)) b.1 a.1 *
      margCoeff r w ⟨i, Nat.lt_of_succ_lt_succ hi⟩ (toCode w fun j => z j.succ) a.2 b.2 s s' = _
    rw [margCoeff_toCode w ⟨i, Nat.lt_of_succ_lt_succ hi⟩ (fun j => z j.succ) a.2 b.2 s s',
      prod_erase_eq]
    have h0 : (0 : Fin (t :: w).length) ≠ ⟨i + 1, hi⟩ := fun e => by
      have := congrArg Fin.val e
      simp at this
    have hs : ∀ j : Fin w.length, (j.succ = (⟨i + 1, hi⟩ : Fin (t :: w).length)) ↔
        (j = ⟨i, Nat.lt_of_succ_lt_succ hi⟩) := fun j => by
      constructor
      · intro e; exact Fin.ext (by have := congrArg Fin.val e; simp at this; exact this)
      · intro e; subst e; rfl
    simp only [h0, ↓reduceIte, hs]
    exact (show ∀ x y u v : L.K, x * (y * u * v) = y * u * (x * v) from fun _ _ _ _ => by ring) _ _ _ _

/-- **The conditioned marginal is the projected marginal at the tuple of its points.** -/
theorem condMarginal_eq_projMarg {m : Fin S.types → ℕ}
    (r : (t : Fin S.types) → Fin (m t) → SiteTensor L S [] [t]) (spinors : SpinorList L S)
    (k : Fin spinors.size) (i : Fin (spinors.sites k).length)
    (z : (j : Fin (spinors.sites k).length) → Fin (m (spinors.sites k)[j])) :
    condMarginal spinors conj r k i z =
      projMarg r conj (spinors.sites k) i (spinors.coeff k) (toCode _ z) := by
  ext s s'
  simp only [condMarginal, projMarg, Matrix.of_apply]
  rw [sum_validLists]
  simp_rw [sum_validLists]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rw [margCoeff_toCode]
  simp only [getD_idxList, siteEntry_val]
  ring

end Refine

end SymPlGH.Evaluation.Odd.Overlap
