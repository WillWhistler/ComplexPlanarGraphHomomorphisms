module

public import SymPlGH.Evaluation.Odd.Overlap.Programs.MarginalValue

/-!
# The projected marginal: sign, Gram form and sum over the points

See Lemma 12.7.

For a coordinate function `f` of a block (a spinor) and a product of points `ζ`, the projected
marginal at the slot `i` is

  `projMarg f ζ (s, s') = ∑_{a,b} f(a) conj f(b) r_i(s, a_i) r_i(b_i, s') ∏_{j ≠ i} r_j(b_j, a_j)`.

* `densityOf_mul_margCoeff`: the graded density can replace `f(a) conj f(b)` on every nonzero
  term (the sign `(-1)^{τ(a,b)}` is `1` there), for homogeneous `f`; so the controlled marginal map
  at `e_ζ` is `N_ζ T_ζ projMarg f ζ` (`marginalMap_densityOf`).
* `projMarg_gram`: `projMarg f ζ = V V^*` with `V(s, Y) = ∑_a f(a) r_i(s, a_i) ∏_{j ≠ i} r_j(Y_j, a_j)`,
  so its complex image is positive (`isGram_projMarg`).
* `sum_projMarg`: `∑_ζ projMarg f ζ = ∑_d r_d B r_d` for the unprojected marginal `B`; when `B` is
  scalar the sum is the same scalar (`sum_projMarg_of_scalar`).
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

/-! ### Parities on the support -/

/-- The parities of two index tuples agree at every slot. -/
def AgreeAll : ∀ {w : List (Fin S.types)}, SpinIdx S w → SpinIdx S w → Prop
  | [], _, _ => True
  | t :: _, a, b => S.parity t a.1.val = S.parity t b.1.val ∧ AgreeAll a.2 b.2

/-- The parities of two index tuples agree at every slot but `i`. -/
def AgreeExcept : ∀ (w : List (Fin S.types)), Fin w.length → SpinIdx S w → SpinIdx S w → Prop
  | _ :: _, ⟨0, _⟩, a, b => AgreeAll a.2 b.2
  | t :: w, ⟨i + 1, h⟩, a, b =>
      S.parity t a.1.val = S.parity t b.1.val ∧ AgreeExcept w ⟨i, Nat.lt_of_succ_lt_succ h⟩ a.2 b.2

/-- In `ZMod 2`, `x + x = 0`. -/
theorem zmod2_add_self (x : ZMod 2) : x + x = 0 := by
  fin_cases x <;> decide

/-- Spin indices that agree in parity at every slot have the same total parity. -/
theorem tot_eq_of_agreeAll : ∀ {w : List (Fin S.types)} {a b : SpinIdx S w}, AgreeAll a b → tot a = tot b
  | [], _, _, _ => rfl
  | _ :: _, _, _, h => by
    change _ + _ = _ + _
    rw [h.1, tot_eq_of_agreeAll h.2]

/-- Spin indices that agree in parity at every slot have zero parity exponent. -/
theorem tauI_eq_zero_of_agreeAll : ∀ {w : List (Fin S.types)} {a b : SpinIdx S w}, AgreeAll a b →
    tauI a b = 0
  | [], _, _, _ => rfl
  | _ :: _, _, _, h => by
    change _ * (tot _ + tot _) + tauI _ _ = 0
    rw [tot_eq_of_agreeAll h.2, zmod2_add_self, mul_zero, zero_add, tauI_eq_zero_of_agreeAll h.2]

/-- Indices agreeing except at one site with equal total parity have density sign zero. -/
theorem tauI_eq_zero_of_agree : ∀ (w : List (Fin S.types)) (i : Fin w.length) {a b : SpinIdx S w},
    AgreeExcept w i a b → tot a = tot b → tauI a b = 0
  | t :: w, ⟨0, _⟩, a, b, h, htot => by
    have h2 := tot_eq_of_agreeAll (S := S) h
    change S.parity t a.1.val + tot a.2 = S.parity t b.1.val + tot b.2 at htot
    change S.parity t b.1.val * (tot a.2 + tot b.2) + tauI a.2 b.2 = 0
    rw [h2, zmod2_add_self, mul_zero, zero_add, tauI_eq_zero_of_agreeAll h]
  | t :: w, ⟨i + 1, hi⟩, a, b, h, htot => by
    change S.parity t a.1.val + tot a.2 = S.parity t b.1.val + tot b.2 at htot
    have h2 : tot a.2 = tot b.2 := by
      rw [h.1] at htot
      exact add_left_cancel htot
    change S.parity t b.1.val * (tot a.2 + tot b.2) + tauI a.2 b.2 = 0
    rw [h2, zmod2_add_self, mul_zero, zero_add,
      tauI_eq_zero_of_agree w ⟨i, Nat.lt_of_succ_lt_succ hi⟩ h.2 (h2 ▸ rfl)]

variable {C : ActualCollection L S conj}

/-- Given resolutions at every type, a nonzero resolution entry joins spins of equal parity. -/
theorem parity_eq_of_ent (hr : ∀ t, IsResolution C t (m t) (r t)) {t : Fin S.types} (d : Fin (m t))
    (x y : Fin (S.spin t)) (h : ent (r t d) x y ≠ 0) : S.parity t x.val = S.parity t y.val := by
  have := entry_even (hr t) d (x, y) h
  unfold siteParity at this
  have h' : ∀ u v : ZMod 2, u + v = 0 → u = v := by decide
  exact h' _ _ this

/-- Given resolutions at every type, a nonzero pair coefficient joins spin indices that agree in
    parity at every slot. -/
theorem agreeAll_of_pairCoeff (hr : ∀ t, IsResolution C t (m t) (r t)) :
    ∀ (w : List (Fin S.types)) (ζ : CodeIdx m w) (a b : SpinIdx S w),
      pairCoeff r w ζ a b ≠ 0 → AgreeAll a b
  | [], _, _, _, _ => trivial
  | t :: w, ζ, a, b, h => by
    change ent (r t ζ.1) b.1 a.1 * pairCoeff r w ζ.2 a.2 b.2 ≠ 0 at h
    exact ⟨(parity_eq_of_ent hr ζ.1 _ _ (left_ne_zero_of_mul h)).symm,
      agreeAll_of_pairCoeff hr w ζ.2 a.2 b.2 (right_ne_zero_of_mul h)⟩

/-- Given resolutions at every type, a nonzero marginal coefficient joins spin indices that agree
    in parity away from slot `i`. -/
theorem agreeExcept_of_margCoeff (hr : ∀ t, IsResolution C t (m t) (r t)) :
    ∀ (w : List (Fin S.types)) (i : Fin w.length) (ζ : CodeIdx m w) (a b : SpinIdx S w)
      (s s' : Fin (S.spin w[i])), margCoeff r w i ζ a b s s' ≠ 0 → AgreeExcept w i a b
  | t :: w, ⟨0, _⟩, ζ, a, b, s, s', h => by
    change ent (r t ζ.1) s a.1 * ent (r t ζ.1) b.1 s' * pairCoeff r w ζ.2 a.2 b.2 ≠ 0 at h
    exact agreeAll_of_pairCoeff hr w ζ.2 a.2 b.2 (right_ne_zero_of_mul h)
  | t :: w, ⟨i + 1, hi⟩, ζ, a, b, s, s', h => by
    change ent (r t ζ.1) b.1 a.1 * margCoeff r w ⟨i, Nat.lt_of_succ_lt_succ hi⟩ ζ.2 a.2 b.2 s s' ≠ 0 at h
    exact ⟨(parity_eq_of_ent hr ζ.1 _ _ (left_ne_zero_of_mul h)).symm,
      agreeExcept_of_margCoeff hr w ⟨i, Nat.lt_of_succ_lt_succ hi⟩ ζ.2 a.2 b.2 s s'
        (right_ne_zero_of_mul h)⟩

/-- A coordinate function is homogeneous on the index tuples of its word. -/
def HomogeneousOn (w : List (Fin S.types)) (f : List ℕ → L.K) : Prop :=
  ∀ a b : SpinIdx S w, f (idxList a) ≠ 0 → f (idxList b) ≠ 0 → tot a = tot b

/-- **The sign of the graded density vanishes on the support of the projected marginal.** -/
theorem densityOf_mul_margCoeff (hr : ∀ t, IsResolution C t (m t) (r t)) {w : List (Fin S.types)}
    {f : List ℕ → L.K} (hf : HomogeneousOn w f) (i : Fin w.length) (ζ : CodeIdx m w)
    (a b : SpinIdx S w) (s s' : Fin (S.spin w[i])) :
    Doubling.densityOf w f conj (unitOf a b) () * margCoeff r w i ζ a b s s' =
      f (idxList a) * conj (f (idxList b)) * margCoeff r w i ζ a b s s' := by
  rw [Doubling.densityOf_unitOf]
  by_cases hm : margCoeff r w i ζ a b s s' = 0
  · simp [hm]
  by_cases ha : f (idxList a) = 0
  · simp [ha]
  by_cases hb : f (idxList b) = 0
  · simp [hb]
  rw [tauI_eq_zero_of_agree w i (agreeExcept_of_margCoeff hr w i ζ a b s s' hm) (hf a b ha hb)]
  simp [signOf]

/-- **The projected marginal** of a coordinate function at the slot `i`, for the points `ζ`. -/
def projMarg (r : (t : Fin S.types) → Fin (m t) → SiteTensor L S [] [t]) (conj : L.K →+* L.K)
    (w : List (Fin S.types)) (i : Fin w.length) (f : List ℕ → L.K) (ζ : CodeIdx m w) :
    Matrix (Fin (S.spin w[i])) (Fin (S.spin w[i])) L.K :=
  Matrix.of fun s s' => ∑ a, ∑ b, f (idxList a) * conj (f (idxList b)) * margCoeff r w i ζ a b s s'

/-- **The controlled marginal map of a homogeneous density** at a product of points. -/
theorem marginalMap_densityOf (hr : ∀ t, IsResolution C t (m t) (r t)) {w : List (Fin S.types)}
    {f : List ℕ → L.K} (hf : HomogeneousOn w f) (i : Fin w.length) (ζ : CodeIdx m w)
    (s s' : Fin (S.spin w[i])) :
    (marginalMap r conj (Doubling.densityOf w f conj) i * codePt r w ζ) ((s, s'), ()) () =
      codeNorm r w ζ * traceCoeff r w i ζ * projMarg r conj w i f ζ s s' := by
  rw [marginalMap_codePt hr]
  congr 1
  simp only [projMarg, Matrix.of_apply]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
    densityOf_mul_margCoeff hr hf i ζ a b s s'

/-! ### The Gram form -/

/-- Index tuples on the slots of `w` other than `i`. -/
@[reducible] def OthIdx : ∀ (w : List (Fin S.types)), Fin w.length → Type
  | _ :: w, ⟨0, _⟩ => SpinIdx S w
  | t :: w, ⟨i + 1, h⟩ => Fin (S.spin t) × OthIdx w ⟨i, Nat.lt_of_succ_lt_succ h⟩

/-- The index tuples on the other slots are finite. -/
@[instance_reducible]
def othIdxFintype : ∀ (w : List (Fin S.types)) (i : Fin w.length), Fintype (OthIdx w i)
  | _ :: w, ⟨0, _⟩ => inferInstanceAs (Fintype (SpinIdx S w))
  | _ :: w, ⟨i + 1, h⟩ => @instFintypeProd _ _ _ (othIdxFintype w ⟨i, Nat.lt_of_succ_lt_succ h⟩)

instance (w : List (Fin S.types)) (i : Fin w.length) : Fintype (OthIdx w i) := othIdxFintype w i

variable (r) in
/-- `∏_j r_j(Y_j, a_j)`. -/
def prodCoeff : ∀ (w : List (Fin S.types)), CodeIdx m w → SpinIdx S w → SpinIdx S w → L.K
  | [], _, _, _ => 1
  | t :: w, ζ, Y, a => ent (r t ζ.1) Y.1 a.1 * prodCoeff w ζ.2 Y.2 a.2

variable (r) in
/-- `r_i(s, a_i) ∏_{j ≠ i} r_j(Y_j, a_j)`. -/
def gCoeff : ∀ (w : List (Fin S.types)) (i : Fin w.length), CodeIdx m w → SpinIdx S w →
    Fin (S.spin w[i]) → OthIdx w i → L.K
  | t :: w, ⟨0, _⟩, ζ, a, s, Y => ent (r t ζ.1) s a.1 * prodCoeff r w ζ.2 Y a.2
  | t :: w, ⟨i + 1, h⟩, ζ, a, s, Y =>
      ent (r t ζ.1) Y.1 a.1 * gCoeff w ⟨i, Nat.lt_of_succ_lt_succ h⟩ ζ.2 a.2 s Y.2

/-- Given resolutions at every type, each resolution matrix is self-adjoint. -/
theorem ent_conj (hr : ∀ t, IsResolution C t (m t) (r t)) {t : Fin S.types} (d : Fin (m t))
    (x y : Fin (S.spin t)) : ent (r t d) x y = conj (ent (r t d) y x) :=
  (hr t).selfAdj d x y

/-- Given resolutions at every type, each resolution matrix is its own Gram matrix. -/
theorem ent_gram (hr : ∀ t, IsResolution C t (m t) (r t)) {t : Fin S.types} (d : Fin (m t))
    (x y : Fin (S.spin t)) : ent (r t d) x y = ∑ u, ent (r t d) u y * conj (ent (r t d) u x) := by
  have h := prod_entries (hr t) d d x y
  simp only [↓reduceIte] at h
  rw [← h]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [ent_conj hr d u x, Pins.conj_invol C, mul_comm]

/-- Given resolutions at every type, the pair coefficients form a Gram matrix of the product
    coefficients. -/
theorem pairCoeff_gram (hr : ∀ t, IsResolution C t (m t) (r t)) :
    ∀ (w : List (Fin S.types)) (ζ : CodeIdx m w) (a b : SpinIdx S w),
      pairCoeff r w ζ a b = ∑ Y, prodCoeff r w ζ Y a * conj (prodCoeff r w ζ Y b)
  | [], _, _, _ => by simp [pairCoeff, prodCoeff]
  | t :: w, ζ, a, b => by
    change ent (r t ζ.1) b.1 a.1 * pairCoeff r w ζ.2 a.2 b.2 =
      ∑ Y : Fin (S.spin t) × SpinIdx S w, ent (r t ζ.1) Y.1 a.1 * prodCoeff r w ζ.2 Y.2 a.2 *
        conj (ent (r t ζ.1) Y.1 b.1 * prodCoeff r w ζ.2 Y.2 b.2)
    rw [ent_gram hr ζ.1 b.1 a.1, pairCoeff_gram hr w ζ.2 a.2 b.2, Finset.sum_mul_sum,
      Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun Y _ => ?_
    rw [map_mul]
    ring

/-- Given resolutions at every type, the marginal coefficients form a Gram matrix of the
    coefficients `gCoeff`. -/
theorem margCoeff_gram (hr : ∀ t, IsResolution C t (m t) (r t)) :
    ∀ (w : List (Fin S.types)) (i : Fin w.length) (ζ : CodeIdx m w) (a b : SpinIdx S w)
      (s s' : Fin (S.spin w[i])),
      margCoeff r w i ζ a b s s' = ∑ Y, gCoeff r w i ζ a s Y * conj (gCoeff r w i ζ b s' Y)
  | t :: w, ⟨0, _⟩, ζ, a, b, s, s' => by
    change ent (r t ζ.1) s a.1 * ent (r t ζ.1) b.1 s' * pairCoeff r w ζ.2 a.2 b.2 =
      ∑ Y : SpinIdx S w, ent (r t ζ.1) s a.1 * prodCoeff r w ζ.2 Y a.2 *
        conj (ent (r t ζ.1) s' b.1 * prodCoeff r w ζ.2 Y b.2)
    rw [pairCoeff_gram hr w ζ.2 a.2 b.2, Finset.mul_sum, ent_conj hr ζ.1 b.1 s']
    refine Finset.sum_congr rfl fun Y _ => ?_
    rw [map_mul]
    ring
  | t :: w, ⟨i + 1, hi⟩, ζ, a, b, s, s' => by
    change ent (r t ζ.1) b.1 a.1 * margCoeff r w ⟨i, Nat.lt_of_succ_lt_succ hi⟩ ζ.2 a.2 b.2 s s' =
      ∑ Y : Fin (S.spin t) × OthIdx w ⟨i, Nat.lt_of_succ_lt_succ hi⟩,
        ent (r t ζ.1) Y.1 a.1 * gCoeff r w ⟨i, Nat.lt_of_succ_lt_succ hi⟩ ζ.2 a.2 s Y.2 *
          conj (ent (r t ζ.1) Y.1 b.1 * gCoeff r w ⟨i, Nat.lt_of_succ_lt_succ hi⟩ ζ.2 b.2 s' Y.2)
    rw [ent_gram hr ζ.1 b.1 a.1, margCoeff_gram hr w ⟨i, Nat.lt_of_succ_lt_succ hi⟩ ζ.2 a.2 b.2 s s',
      Finset.sum_mul_sum, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun Y _ => ?_
    rw [map_mul]
    ring

/-- **The Gram form of the projected marginal.** -/
theorem projMarg_gram (hr : ∀ t, IsResolution C t (m t) (r t)) (w : List (Fin S.types))
    (i : Fin w.length) (f : List ℕ → L.K) (ζ : CodeIdx m w) (s s' : Fin (S.spin w[i])) :
    projMarg r conj w i f ζ s s' =
      ∑ Y, (∑ a : SpinIdx S w, f (idxList a) * gCoeff r w i ζ a s Y) *
        conj (∑ b : SpinIdx S w, f (idxList b) * gCoeff r w i ζ b s' Y) := by
  simp only [projMarg, Matrix.of_apply]
  simp_rw [margCoeff_gram hr w i ζ, Finset.mul_sum, map_sum, map_mul, Finset.sum_mul]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp_rw [Finset.mul_sum]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun Y _ => ?_
  ring

/-- **The projected marginal is positive.** -/
theorem isGram_projMarg (hr : ∀ t, IsResolution C t (m t) (r t)) (w : List (Fin S.types))
    (i : Fin w.length) (f : List ℕ → L.K) (ζ : CodeIdx m w) :
    IsGram ((projMarg r conj w i f ζ).map L.complexEmbedding) := by
  refine IsGram.of_exists ⟨OthIdx w i, inferInstance,
    Matrix.of fun Y s => star (L.complexEmbedding
      (∑ a : SpinIdx S w, f (idxList a) * gCoeff r w i ζ a s Y)), ?_⟩
  ext s s'
  rw [Matrix.map_apply, projMarg_gram hr, map_sum, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun Y _ => ?_
  simp only [Matrix.conjTranspose_apply, Matrix.of_apply, star_star, map_mul, C.conj_embedding]
  rfl

end Refine

end SymPlGH.Evaluation.Odd.Overlap
