module

public import SymPlGH.Evaluation.Odd.Structure.FineSquares

/-!
# The right square of the masked passage from the transported range (Lemma 15.16)

With `act'(y ⊗ d) := j_L(d) y` the claim is `c(I ⊗ act') = (act' ⊗ I)(I ⊗ R_L)(c ⊗ I)`; from
`W_sq (I ⊗ Q_sq) W_sq^* = Q_sq ⊗ I` follows `W_sq (I ⊗ act'^*) = (act'^* ⊗ I) c_sq`, and the counit `ε` of the
middle leg `D_L` gives `c_sq = c` (Lemma 15.16).

For a passage `c` of `D` through `Y`, a family `J : D → End(Y)` and a passage `R` of `D` through `D`,
put `act'(y ⊗ d) = J(d) y`, `Q = act'^* act'` and `W = (I ⊗ R)(c ⊗ I)`, from `D ⊗ (Y ⊗ D)` to
`(Y ⊗ D) ⊗ D` (`cabledSquare`). If the `J(d)` sum to the identity (`act' act'^* = I` and the column
sums of `J`), `R` is natural for the counit of its first output strand, and `W` commutes the
projection `Q` across (`W (I ⊗ Q) = (Q ⊗ I) W`, the transport of ranges), then
`c (I ⊗ act') = (act' ⊗ I) W` (`rightSquare_of_commute`), which in entries is the right square
(`rightSquare_apply_of_commute`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.CopyPartition

open Matrix
open scoped Kronecker

variable {Y D : Type} [Fintype Y] [DecidableEq Y] [Fintype D] [DecidableEq D]

/-- The right action `act'(y ⊗ d) = J(d) y`. -/
def rightEndAct (J : Matrix (Y × Y) D ℂ) : Matrix Y (Y × D) ℂ :=
  Matrix.of fun s tl => J (s, tl.1) tl.2

/-- The cabled passage `W = (I ⊗ R)(c ⊗ I)` of `D` through `Y ⊗ D`. -/
def cabledSquare (c : Matrix (Y × D) (D × Y) ℂ) (R : Matrix (D × D) (D × D) ℂ) :
    Matrix ((Y × D) × D) (D × (Y × D)) ℂ :=
  Matrix.of fun xia dyl => ∑ z, c (xia.1.1, z) (dyl.1, dyl.2.1) * R (xia.1.2, xia.2) (z, dyl.2.2)

/-- The counit of the middle leg `D` of `(Y ⊗ D) ⊗ D`. -/
def middleCounit (Y D : Type) [DecidableEq Y] [DecidableEq D] : Matrix (Y × D) ((Y × D) × D) ℂ :=
  Matrix.of fun xa xib => if xa.1 = xib.1.1 ∧ xa.2 = xib.2 then 1 else 0

/-- Applying the middle counit sums a matrix over the middle coordinate. -/
theorem middleCounit_mul_apply {V : Type} [Fintype V] (M : Matrix ((Y × D) × D) V ℂ) (x : Y) (a : D)
    (v : V) : (middleCounit Y D * M) (x, a) v = ∑ i, M ((x, i), a) v := by
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, middleCounit, of_apply, ite_and, ite_mul, one_mul,
    zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true, Finset.sum_ite_irrel, Finset.sum_const_zero]
  rw [Finset.sum_comm]
  simp

variable {c : Matrix (Y × D) (D × Y) ℂ} {J : Matrix (Y × Y) D ℂ} {R : Matrix (D × D) (D × D) ℂ}

/-- The counit of the middle leg after `act'^* ⊗ I` is the identity. -/
theorem middleCounit_actAdj (hJsum : ∀ t u, ∑ l, J (t, u) l = if t = u then 1 else 0) :
    middleCounit Y D * ((rightEndAct J)ᴴ ⊗ₖ (1 : Matrix D D ℂ)) = 1 := by
  ext ⟨x, a⟩ ⟨x', a'⟩
  rw [middleCounit_mul_apply]
  have e : ∀ i, ((rightEndAct J)ᴴ ⊗ₖ (1 : Matrix D D ℂ)) ((x, i), a) (x', a') =
      star (J (x', x) i) * (1 : Matrix D D ℂ) a a' := fun i => rfl
  simp only [e]
  rw [← Finset.sum_mul, ← star_sum, hJsum]
  have hx : (x' = x) ↔ (x = x') := eq_comm
  by_cases h1 : x = x' <;> by_cases h2 : a = a' <;> simp [Matrix.one_apply, h1, h2, hx]

/-- The counit of the middle leg reads `c` back from `W (I ⊗ act'^*)`. -/
theorem middleCounit_cabled (hJsum : ∀ t u, ∑ l, J (t, u) l = if t = u then 1 else 0)
    (hR : ∀ a z l, ∑ i, R (i, a) (z, l) = if a = z then 1 else 0) :
    middleCounit Y D * cabledSquare c R * ((1 : Matrix D D ℂ) ⊗ₖ (rightEndAct J)ᴴ) = c := by
  ext ⟨x, a⟩ ⟨d, u⟩
  rw [Matrix.mul_assoc, middleCounit_mul_apply]
  have e : ∀ i, (cabledSquare c R * ((1 : Matrix D D ℂ) ⊗ₖ (rightEndAct J)ᴴ)) ((x, i), a) (d, u) =
      ∑ t, ∑ l, ∑ z, c (x, z) (d, t) * R (i, a) (z, l) * star (J (u, t) l) := by
    intro i
    rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single d]
    · rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun l _ => ?_
      simp only [cabledSquare, of_apply, kroneckerMap_apply, one_apply_eq, one_mul, conjTranspose_apply,
        rightEndAct, Finset.sum_mul]
    · intro d' _ hd
      refine Finset.sum_eq_zero fun tl _ => ?_
      simp [kroneckerMap_apply, Matrix.one_apply, hd]
    · simp
  simp only [e]
  rw [Finset.sum_comm]
  have e2 : ∀ t, ∑ i, ∑ l, ∑ z, c (x, z) (d, t) * R (i, a) (z, l) * star (J (u, t) l) =
      c (x, a) (d, t) * star (∑ l, J (u, t) l) := by
    intro t
    rw [Finset.sum_comm, star_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [Finset.sum_comm]
    have : ∑ z, ∑ i, c (x, z) (d, t) * R (i, a) (z, l) * star (J (u, t) l) =
        ∑ z, c (x, z) (d, t) * (∑ i, R (i, a) (z, l)) * star (J (u, t) l) := by
      refine Finset.sum_congr rfl fun z _ => ?_
      rw [Finset.mul_sum, Finset.sum_mul]
    rw [this]
    simp only [hR, mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
      ite_true]
  simp only [e2, hJsum]
  rw [Finset.sum_eq_single u]
  · simp
  · intro t _ ht
    simp [Ne.symm ht]
  · simp

/-- **The right square from the transported range** (Lemma 15.16): if the `J(d)` sum to the
identity, `R` is natural for the counit of its first output strand and `W = (I ⊗ R)(c ⊗ I)` commutes
`Q = act'^* act'` across, then `c (I ⊗ act') = (act' ⊗ I) W`. -/
theorem rightSquare_of_commute (hJsum : ∀ t u, ∑ l, J (t, u) l = if t = u then 1 else 0)
    (hR : ∀ a z l, ∑ i, R (i, a) (z, l) = if a = z then 1 else 0)
    (hiso : rightEndAct J * (rightEndAct J)ᴴ = 1)
    (hcomm : cabledSquare c R * ((1 : Matrix D D ℂ) ⊗ₖ ((rightEndAct J)ᴴ * rightEndAct J)) =
      (((rightEndAct J)ᴴ * rightEndAct J) ⊗ₖ (1 : Matrix D D ℂ)) * cabledSquare c R) :
    c * ((1 : Matrix D D ℂ) ⊗ₖ rightEndAct J) = (rightEndAct J ⊗ₖ (1 : Matrix D D ℂ)) * cabledSquare c R := by
  set a := rightEndAct J with ha
  set W := cabledSquare c R with hW
  have hQa : (aᴴ * a) * aᴴ = aᴴ := by rw [Matrix.mul_assoc, hiso, Matrix.mul_one]
  have haQ : a * (aᴴ * a) = a := by rw [← Matrix.mul_assoc, hiso, Matrix.one_mul]
  have step1 : W * ((1 : Matrix D D ℂ) ⊗ₖ aᴴ) =
      (aᴴ ⊗ₖ (1 : Matrix D D ℂ)) * ((a ⊗ₖ (1 : Matrix D D ℂ)) * W * ((1 : Matrix D D ℂ) ⊗ₖ aᴴ)) := by
    calc W * ((1 : Matrix D D ℂ) ⊗ₖ aᴴ) = W * ((1 : Matrix D D ℂ) ⊗ₖ (aᴴ * a)) * ((1 : Matrix D D ℂ) ⊗ₖ aᴴ) := by
          rw [Matrix.mul_assoc, ← mul_kronecker_mul, Matrix.one_mul, hQa]
      _ = _ := by
          rw [hcomm, ← Matrix.mul_one (1 : Matrix D D ℂ), mul_kronecker_mul, Matrix.mul_one]
          simp only [Matrix.mul_assoc]
  have csq : c = (a ⊗ₖ (1 : Matrix D D ℂ)) * W * ((1 : Matrix D D ℂ) ⊗ₖ aᴴ) := by
    have h := congrArg (middleCounit Y D * ·) step1
    simp only at h
    rw [← Matrix.mul_assoc, middleCounit_cabled hJsum hR, ← Matrix.mul_assoc, middleCounit_actAdj hJsum,
      Matrix.one_mul] at h
    exact h
  calc c * ((1 : Matrix D D ℂ) ⊗ₖ a) = (a ⊗ₖ (1 : Matrix D D ℂ)) * W * ((1 : Matrix D D ℂ) ⊗ₖ (aᴴ * a)) := by
        rw [csq, Matrix.mul_assoc _ ((1 : Matrix D D ℂ) ⊗ₖ aᴴ), ← mul_kronecker_mul, Matrix.one_mul]
    _ = (a ⊗ₖ (1 : Matrix D D ℂ)) * W := by
        rw [Matrix.mul_assoc, hcomm, ← Matrix.mul_assoc, ← mul_kronecker_mul, haQ, Matrix.one_mul]

/-- Entries of `c (1 ⊗ₖ rightEndAct J)`. -/
theorem mul_one_kron_rightEndAct_apply (x : Y) (a d l : D) (t : Y) :
    (c * ((1 : Matrix D D ℂ) ⊗ₖ rightEndAct J)) (x, a) (d, (t, l)) = ∑ s, c (x, a) (d, s) * J (s, t) l := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single d]
  · refine Finset.sum_congr rfl fun s _ => ?_
    simp [kroneckerMap_apply, rightEndAct]
  · intro d' _ hd
    refine Finset.sum_eq_zero fun s _ => ?_
    simp [kroneckerMap_apply, Matrix.one_apply, hd]
  · simp

/-- Entries of `(rightEndAct J ⊗ₖ 1)` times the cabled square. -/
theorem rightEndAct_kron_one_mul_apply (x : Y) (a d l : D) (t : Y) :
    ((rightEndAct J ⊗ₖ (1 : Matrix D D ℂ)) * cabledSquare c R) (x, a) (d, (t, l)) =
      ∑ i, ∑ z, ∑ x', J (x, x') i * R (i, a) (z, l) * c (x', z) (d, t) := by
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, kroneckerMap_apply, Matrix.one_apply, rightEndAct, cabledSquare,
    of_apply, mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun x' _ => ?_
  ring

/-- **The right square in entries** (Lemma 15.16): `c(I ⊗ act') = (act' ⊗ I)(I ⊗ R)(c ⊗ I)`. -/
theorem rightSquare_apply_of_commute (hJsum : ∀ t u, ∑ l, J (t, u) l = if t = u then 1 else 0)
    (hR : ∀ a z l, ∑ i, R (i, a) (z, l) = if a = z then 1 else 0)
    (hiso : rightEndAct J * (rightEndAct J)ᴴ = 1)
    (hcomm : cabledSquare c R * ((1 : Matrix D D ℂ) ⊗ₖ ((rightEndAct J)ᴴ * rightEndAct J)) =
      (((rightEndAct J)ᴴ * rightEndAct J) ⊗ₖ (1 : Matrix D D ℂ)) * cabledSquare c R)
    (x : Y) (a d l : D) (t : Y) :
    ∑ s, c (x, a) (d, s) * J (s, t) l =
      ∑ i, ∑ z, ∑ x', J (x, x') i * R (i, a) (z, l) * c (x', z) (d, t) := by
  rw [← mul_one_kron_rightEndAct_apply, rightSquare_of_commute hJsum hR hiso hcomm,
    rightEndAct_kron_one_mul_apply]

section Flips

/-- Matrix-vector multiplication over a threefold product index as a triple sum. -/
theorem mulVec_triple_apply {α : Type} (M : Matrix α (D × (Y × D)) ℂ) (v : D × (Y × D) → ℂ) (p : α) :
    (M *ᵥ v) p = ∑ d, ∑ y, ∑ l, M p (d, (y, l)) * v (d, (y, l)) := by
  simp only [mulVec, dotProduct, Fintype.sum_prod_type]

/-- Entries of the cabled square. -/
theorem cabledSquare_apply (x : Y) (i a d : D) (y : Y) (l : D) :
    cabledSquare c R ((x, i), a) (d, (y, l)) = ∑ z, c (x, z) (d, y) * R (i, a) (z, l) := rfl

/-- **The probe unit flip of the cabled passage**: `W(η ⊗ z) = z ⊗ η`, from the unit flips of `c` and
`R`. -/
theorem cabled_probeFlip (hcRow : ∀ a, ∑ x, passageBlock c a x = 1)
    (hRfirst : ∀ i a l, ∑ z, R (i, a) (z, l) = if i = l then 1 else 0) (x : Y × D → ℂ) :
    cabledSquare c R *ᵥ (fun p => (fun _ : D => (1 : ℂ)) p.1 * x p.2) =
      fun p => x p.1 * (fun _ : D => (1 : ℂ)) p.2 := by
  funext ⟨⟨u, i⟩, a⟩
  have hc : ∀ y z, ∑ d, c (u, z) (d, y) = if u = y then 1 else 0 := by
    intro y z
    have h := congrFun (congrFun (hcRow z) u) y
    rw [Matrix.sum_apply] at h
    simpa only [passageBlock, Matrix.one_apply] using h
  rw [mulVec_triple_apply]
  simp only [cabledSquare_apply, one_mul, mul_one]
  have e : ∀ d y l, (∑ z, c (u, z) (d, y) * R (i, a) (z, l)) * x (y, l) =
      ∑ z, c (u, z) (d, y) * (R (i, a) (z, l) * x (y, l)) := by
    intro d y l
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun z _ => by ring
  simp only [e]
  rw [sum_rotate3]
  have e2 : ∀ y l, ∑ d, ∑ z, c (u, z) (d, y) * (R (i, a) (z, l) * x (y, l)) =
      (if u = y then 1 else 0) * ((if i = l then 1 else 0) * x (y, l)) := by
    intro y l
    rw [Finset.sum_comm]
    have : ∀ z, ∑ d, c (u, z) (d, y) * (R (i, a) (z, l) * x (y, l)) =
        (if u = y then 1 else 0) * (R (i, a) (z, l) * x (y, l)) := by
      intro z
      rw [← Finset.sum_mul, hc]
    simp only [this, ← Finset.mul_sum, ← Finset.sum_mul, hRfirst]
  simp only [e2]
  rw [Finset.sum_eq_single u, Finset.sum_eq_single i]
  · simp
  · intro l _ hl
    simp [Ne.symm hl]
  · simp
  · intro y _ hy
    simp [Ne.symm hy]
  · simp

/-- The coproduct naturality of `R` summed against the unit: `(I ⊗ R)(R ⊗ I)(d ⊗ Δη) = Δη ⊗ d`. -/
theorem cabled_RR (hC1 : ∀ i' i d a k, ∑ z, R (i', z) (d, k) * R (i, a) (z, k) =
      if i' = i then R (i, a) (d, k) else 0)
    (hRsecond : ∀ i a d, ∑ k, R (i, a) (d, k) = if a = d then 1 else 0) (i' i d a : D) :
    ∑ z, ∑ k, R (i', z) (d, k) * R (i, a) (z, k) = if i' = i ∧ a = d then 1 else 0 := by
  rw [Finset.sum_comm]
  simp only [hC1]
  by_cases h : i' = i
  · subst h
    simp only [ite_true, true_and]
    exact hRsecond _ _ _
  · simp [h]

variable (w : Y → ℂ)

/-- **The host anchor flip of the cabled passage** (Lemma 15.16: `W_sq` passes `ξ` literally):
`W(d ⊗ ξ) = ξ ⊗ d` for `ξ = act'^* w`, from the left square, the seed `c(d ⊗ w) = w ⊗ d` and the
coproduct naturality of `R`. -/
theorem cabled_hostFlip (hJh : ∀ s y l, star (J (s, y) l) = J (y, s) l)
    (hleft : ∀ (x : Y) (z d l : D) (t : Y), ∑ s, c (x, z) (d, s) * J (s, t) l =
      ∑ i, ∑ a, ∑ x', J (x, x') i * c (x', z) (a, t) * R (i, a) (d, l))
    (seed : ∀ a b, passageBlock c a b *ᵥ w = if a = b then w else 0)
    (hC1 : ∀ i' i d a k, ∑ z, R (i', z) (d, k) * R (i, a) (z, k) =
      if i' = i then R (i, a) (d, k) else 0)
    (hRsecond : ∀ i a d, ∑ k, R (i, a) (d, k) = if a = d then 1 else 0) (x : D → ℂ) :
    cabledSquare c R *ᵥ (fun p => x p.1 * ((rightEndAct J)ᴴ *ᵥ w) p.2) =
      fun p => ((rightEndAct J)ᴴ *ᵥ w) p.1 * x p.2 := by
  set ξ := (rightEndAct J)ᴴ *ᵥ w with hξ
  have hξa : ∀ y l, ξ (y, l) = ∑ s, J (y, s) l * w s := by
    intro y l
    simp only [hξ, mulVec, dotProduct, conjTranspose_apply, rightEndAct, of_apply, hJh]
  have hseed : ∀ (x' : Y) (z a : D), ∑ s, c (x', z) (a, s) * w s = if z = a then w x' else 0 := by
    intro x' z a
    have h := congrFun (seed z a) x'
    simp only [mulVec, dotProduct, passageBlock] at h
    rw [h]
    split_ifs <;> rfl
  have hL1 : ∀ (u : Y) (z d l : D), ∑ y, c (u, z) (d, y) * ξ (y, l) = ∑ i', ξ (u, i') * R (i', z) (d, l) := by
    intro u z d l
    simp only [hξa, Finset.mul_sum]
    rw [Finset.sum_comm]
    have e1 : ∀ s, ∑ y, c (u, z) (d, y) * (J (y, s) l * w s) =
        (∑ i, ∑ a, ∑ x', J (u, x') i * c (x', z) (a, s) * R (i, a) (d, l)) * w s := by
      intro s
      rw [← hleft, Finset.sum_mul]
      refine Finset.sum_congr rfl fun y _ => ?_
      ring
    simp only [e1, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i' _ => ?_
    rw [Finset.sum_comm]
    have e2 : ∀ a, ∑ s, ∑ x', J (u, x') i' * c (x', z) (a, s) * R (i', a) (d, l) * w s =
        ∑ x', J (u, x') i' * R (i', a) (d, l) * (if z = a then w x' else 0) := by
      intro a
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x' _ => ?_
      rw [← hseed, Finset.mul_sum]
      refine Finset.sum_congr rfl fun s _ => ?_
      ring
    simp only [e2]
    rw [Finset.sum_eq_single z]
    · refine Finset.sum_congr rfl fun x' _ => ?_
      split_ifs with h
      · ring
      · exact absurd rfl h
    · intro b _ hb
      simp [Ne.symm hb]
    · simp
  funext ⟨⟨u, i⟩, a⟩
  rw [mulVec_triple_apply]
  simp only [cabledSquare_apply]
  have hRR := cabled_RR hC1 hRsecond
  have e3 : ∀ d, ∑ y, ∑ l, (∑ z, c (u, z) (d, y) * R (i, a) (z, l)) * (x d * ξ (y, l)) =
      x d * (if a = d then ξ (u, i) else 0) := by
    intro d
    have stepA : ∑ y, ∑ l, (∑ z, c (u, z) (d, y) * R (i, a) (z, l)) * (x d * ξ (y, l)) =
        x d * ∑ z, ∑ l, R (i, a) (z, l) * ∑ y, c (u, z) (d, y) * ξ (y, l) := by
      simp only [Finset.sum_mul, Finset.mul_sum]
      rw [sum_rotate3, Finset.sum_comm]
      refine Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl
        fun y _ => ?_
      ring
    have stepB : ∑ z, ∑ l, R (i, a) (z, l) * ∑ y, c (u, z) (d, y) * ξ (y, l) =
        ∑ i', ξ (u, i') * ∑ z, ∑ l, R (i', z) (d, l) * R (i, a) (z, l) := by
      simp only [hL1, Finset.mul_sum]
      conv_lhs => rw [← sum_rotate3]
      refine Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl
        fun i' _ => ?_
      ring
    rw [stepA, stepB]
    congr 1
    simp only [hRR, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_eq_single i]
    · simp
    · intro b _ hb
      simp [hb]
    · simp
  simp only [e3, mul_ite, mul_zero]
  rw [Finset.sum_eq_single a]
  · simp [mul_comm]
  · intro b _ hb
    simp [Ne.symm hb]
  · simp

end Flips

end SymPlGH.CopyPartition
