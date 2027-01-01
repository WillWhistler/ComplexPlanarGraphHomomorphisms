module

public import SymPlGH.Paper.Witnesses.OrdinaryPinCode
public import SymPlGH.Paper.Witnesses.OrdinaryPinFiniteType

/-!
# The pinned value from the twin extension

Pinned one-face evaluation of ordinary sheets with a nonzero odd moment, for the one-face theorem of Section 48. Let
`A(x, y) = μ θ_x θ_y H(a x, a y)` with `H(c, c) = 1`, `θ^T = 1` and classes of size `t`, and let
`A♯` be its twin extension by the copy phases of primitive roots `ζ_c` of orders `p_c ∣ B`.
On a graph code with pins, attach a private leaf at every pinned vertex of odd degree and add
loops (`pendantCode`) so that

* a pinned vertex has degree `n_v ≡ 0 (mod T)` with the divisibility pattern of its class,
* a free vertex keeps its degree modulo `T` and has the pattern of the field one,
* a leaf has degree `≡ r (mod T)` with the pattern of the class `a₀`.

Then the value of `A♯` on the augmented code is `∏_v κ_v` times the pinned value of `A`
(`weightedValue_pendant_twin`). At a free vertex `κ_v = μ^{ℓ_v} B^{|C|}`; at a vertex pinned to
`y` it is `R_v B^{|C|} t / θ_y^{deg v}`, where `R_v` collects `μ^{ℓ_v}` and, for a leaf,
`μ^{1 + ℓ} B^{|C|} H(a y, a₀) W_{a₀}(r)`.
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Witnesses

open PlanarCounting.Statement
open scoped BigOperators

section Identity

variable {Q C K : Type} [Fintype Q] [DecidableEq Q] [Inhabited Q] [Fintype C] [DecidableEq C]
  [Field K]

/-- The number of leaves attached at a vertex. -/
def attCount {n k : ℕ} (att : Fin k → Fin n) (v : Fin n) : ℕ :=
  (Finset.univ.filter fun j => att j = v).card

theorem prod_att_ite {n k : ℕ} (att : Fin k → Fin n) (v : Fin n) (s : K) (f : Fin k → K) :
    (∏ j, if att j = v then s * f j else 1) =
      s ^ attCount att v * ∏ j, if att j = v then f j else 1 := by
  have h : ∀ j, (if att j = v then s * f j else 1) =
      (if att j = v then s else 1) * (if att j = v then f j else 1) := fun j => by
    split_ifs <;> simp
  simp_rw [h]
  rw [Finset.prod_mul_distrib, Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one,
    attCount]

variable {B : ℕ} (A : Matrix Q Q K) (a : Q → C) (ζ : C → K)

/-- The weight of the original colour `x` at a vertex of the extension: its loops and, for every
leaf, the sum over the leaf with the copy sum as field. -/
def twinPendantWeight {n k : ℕ} (att : Fin k → Fin n) (ℓ : ℕ → ℕ) (v : Fin n) (x : Q) : K :=
  A x x ^ ℓ v * ∏ j : Fin k, if att j = v then
    ∑ z, A x z * A z z ^ ℓ (n + j) * ∑ β : C → Fin B, copyPhase a ζ z β ^ (1 + 2 * ℓ (n + j))
  else 1

/-- **The pendant weights of the extension** are powers of the copy phase times weights of the
original colour. -/
theorem pendantWeight_twin {n k : ℕ} (att : Fin k → Fin n) (ℓ : ℕ → ℕ) (v : Fin n) (x : Q)
    (α : C → Fin B) :
    pendantWeight (twinExtension A (copyPhase (B := B) a ζ)) att ℓ v (x, α) =
      copyPhase a ζ x α ^ (2 * ℓ v + attCount att v) *
        twinPendantWeight (B := B) A a ζ att ℓ v x := by
  set g := copyPhase (B := B) a ζ
  have hleaf : ∀ j : Fin k, (∑ p : Q × (C → Fin B),
      twinExtension A g (x, α) p * twinExtension A g p p ^ ℓ (n + j)) =
      g x α * ∑ z, A x z * A z z ^ ℓ (n + j) * ∑ β : C → Fin B, g z β ^ (1 + 2 * ℓ (n + j)) := by
    intro j
    rw [Fintype.sum_prod_type, Finset.mul_sum]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun β _ => ?_
    simp only [twinExtension]
    ring
  unfold pendantWeight twinPendantWeight
  simp_rw [hleaf]
  rw [prod_att_ite att v (g x α)]
  simp only [twinExtension]
  ring

/-- The factor of the leaves at a vertex of class `c`: `μ^{1 + ℓ} B^{|C|} H(c, a₀) W` for every
leaf. -/
def leafFactor {n k : ℕ} (att : Fin k → Fin n) (ℓ : ℕ → ℕ) (H : Matrix C C K) (μ w : K)
    (a₀ : C) (v : Fin n) (c : C) : K :=
  ∏ j : Fin k, if att j = v then
    μ ^ (1 + ℓ (n + j)) * (B : K) ^ Fintype.card C * H c a₀ * w else 1

theorem classMoment_mod (θ : Q → K) {T : ℕ} (hθ : ∀ x, θ x ^ T = 1) (c : C) {d d' : ℕ}
    (h : d % T = d' % T) : classMoment a θ c d = classMoment a θ c d' := by
  unfold classMoment
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [pow_eq_pow_of_mod (hθ x) h]

/-- The copy sum as a scaled pattern field. -/
theorem copySum_patternField (p : C → ℕ) (hprim : ∀ c, IsPrimitiveRoot (ζ c) (p c))
    (hB : ∀ c, p c ∣ B) (x : Q) (d : ℕ) :
    ∑ α : C → Fin B, copyPhase a ζ x α ^ d = (B : K) ^ Fintype.card C * patternField a p d x := by
  rw [copySum_eq_of_primitive a ζ p hprim hB x d]
  unfold patternField
  split_ifs <;> simp

/-- **The weight of the original colour** at a vertex of the extension, in sheet form. -/
theorem twinPendantWeight_eq {n k : ℕ} (att : Fin k → Fin n) (ℓ : ℕ → ℕ) (H : Matrix C C K)
    (θ : Q → K) (μ : K) (hA : ∀ x y, A x y = μ * θ x * θ y * H (a x) (a y)) (hH : ∀ c, H c c = 1)
    {T : ℕ} (hθ : ∀ x, θ x ^ T = 1) (p : C → ℕ) (hprim : ∀ c, IsPrimitiveRoot (ζ c) (p c))
    (hB : ∀ c, p c ∣ B) (a₀ : C) (r : ℕ)
    (hleaf : ∀ j : Fin k, (1 + 2 * ℓ (n + j)) % T = r % T ∧
      ∀ z, patternField (K := K) a p (1 + 2 * ℓ (n + j)) z = if a z = a₀ then 1 else 0)
    (v : Fin n) (x : Q) :
    twinPendantWeight (B := B) A a ζ att ℓ v x =
      θ x ^ (2 * ℓ v + attCount att v) *
        (μ ^ ℓ v * leafFactor (B := B) att ℓ H μ (classMoment a θ a₀ r) a₀ v (a x)) := by
  have hj : ∀ j : Fin k, (∑ z, A x z * A z z ^ ℓ (n + j) *
      ∑ β : C → Fin B, copyPhase a ζ z β ^ (1 + 2 * ℓ (n + j))) =
      θ x * (μ ^ (1 + ℓ (n + j)) * (B : K) ^ Fintype.card C * H (a x) a₀ *
        classMoment a θ a₀ r) := by
    intro j
    simp_rw [copySum_patternField a ζ p hprim hB, (hleaf j).2]
    rw [← classMoment_mod a θ hθ a₀ (hleaf j).1]
    unfold classMoment
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun z _ => ?_
    split_ifs with hz
    · rw [hA, hA, hH, hz]
      ring
    · simp
  unfold twinPendantWeight leafFactor
  simp_rw [hj]
  rw [prod_att_ite att v (θ x), hA, hH]
  ring

/-- The factor `κ_v` of a vertex: `μ^{ℓ_v} B^{|C|}` at a free vertex, and
`μ^{ℓ_v} R_v B^{|C|} t / θ_y^{deg v}` at a vertex pinned to `y`. -/
def pinFactor {n k : ℕ} (att : Fin k → Fin n) (ℓ : ℕ → ℕ) (H : Matrix C C K) (θ : Q → K)
    (μ w : K) (a₀ : C) (t : ℕ) (pin : Fin n → Option Q) (deg : Fin n → ℕ) (v : Fin n) : K :=
  (pin v).elim (μ ^ ℓ v * (B : K) ^ Fintype.card C) fun y =>
    μ ^ ℓ v * leafFactor (B := B) att ℓ H μ w a₀ v (a y) * (B : K) ^ Fintype.card C * t /
      θ y ^ deg v

/-- **The pinned value from the twin extension** (for the one-face theorem of Section 48). With
leaves at the pinned vertices of odd degree and loops giving the
divisibility patterns of the class indicators at the pins, of the field one at the free
vertices and of the class `a₀` at the leaves, the value of the extension on the augmented code
is `∏_v κ_v` times the pinned value of `A`. -/
theorem weightedValue_pendant_twin [Inhabited (C → Fin B)] (g : GraphCode) (hg : g.Valid)
    {k : ℕ}
    (att : Fin k → Fin g.vertices) (ℓ : ℕ → ℕ) (H : Matrix C C K) (θ : Q → K) (μ : K)
    (hA : ∀ x y, A x y = μ * θ x * θ y * H (a x) (a y)) (hH : ∀ c, H c c = 1)
    {T : ℕ} (hT0 : 0 < T) (hθ : ∀ x, θ x ^ T = 1) (t : ℕ)
    (ht : ∀ c, (Finset.univ.filter fun x => a x = c).card = t)
    (p : C → ℕ) (hprim : ∀ c, IsPrimitiveRoot (ζ c) (p c)) (hB : ∀ c, p c ∣ B)
    (pin : Fin g.vertices → Option Q) (a₀ : C) (r : ℕ)
    (hpin : ∀ v y, pin v = some y →
      T ∣ (g.toGraph hg).degree v + attCount att v + 2 * ℓ v ∧
      ∀ x, patternField (K := K) a p ((g.toGraph hg).degree v + attCount att v + 2 * ℓ v) x =
        if a x = a y then 1 else 0)
    (hfree : ∀ v, pin v = none → attCount att v = 0 ∧ T ∣ 2 * ℓ v ∧
      ∀ x, patternField (K := K) a p ((g.toGraph hg).degree v + 2 * ℓ v) x = 1)
    (hleaf : ∀ j : Fin k, (1 + 2 * ℓ (g.vertices + j)) % T = r % T ∧
      ∀ z, patternField (K := K) a p (1 + 2 * ℓ (g.vertices + j)) z =
        if a z = a₀ then 1 else 0) :
    weightedValue ((pendantCode g att ℓ).toGraph (pendantCode_valid g hg att ℓ))
        (twinExtension A (copyPhase (B := B) a ζ)) (fun _ _ => 1) =
      (∏ v, pinFactor (B := B) a att ℓ H θ μ (classMoment a θ a₀ r) a₀ t pin
          (g.toGraph hg).degree v) *
        weightedValue (g.toGraph hg) A (pinWeight pin) := by
  set G := g.toGraph hg
  set W := classMoment a θ a₀ r
  rw [weightedValue_pendantCode g hg att ℓ]
  have hfun : pendantWeight (twinExtension A (copyPhase (B := B) a ζ)) att ℓ =
      fun (v : Fin g.vertices) (p : Q × (C → Fin B)) =>
        copyPhase a ζ p.1 p.2 ^ (2 * ℓ v + attCount att v) *
          twinPendantWeight (B := B) A a ζ att ℓ v p.1 :=
    funext fun v => funext fun p => pendantWeight_twin A a ζ att ℓ v p.1 p.2
  rw [hfun, weightedValue_twinExtension]
  refine weightedValue_proportional G A H a θ μ hA _ _ _ fun v c => ?_
  have hθ0 : ∀ x, θ x ≠ 0 := by
    intro x h0
    have := hθ x
    rw [h0, zero_pow hT0.ne'] at this
    exact zero_ne_one this
  have hterm : ∀ x, twinPendantWeight (B := B) A a ζ att ℓ v x *
      ∑ α : C → Fin B, copyPhase a ζ x α ^ (2 * ℓ v + attCount att v + G.degree v) =
      θ x ^ (2 * ℓ v + attCount att v) * (μ ^ ℓ v * leafFactor (B := B) att ℓ H μ W a₀ v (a x)) *
        ((B : K) ^ Fintype.card C *
          patternField a p (G.degree v + attCount att v + 2 * ℓ v) x) := by
    intro x
    rw [show 2 * ℓ v + attCount att v + G.degree v = G.degree v + attCount att v + 2 * ℓ v by
      ring, twinPendantWeight_eq A a ζ att ℓ H θ μ hA hH hθ p hprim hB a₀ r hleaf v x,
      copySum_patternField a ζ p hprim hB x]
  show (∑ x, if a x = c then (twinPendantWeight (B := B) A a ζ att ℓ v x *
      ∑ α : C → Fin B, copyPhase a ζ x α ^ (2 * ℓ v + attCount att v + G.degree v)) *
        θ x ^ G.degree v else 0) = _
  simp_rw [hterm]
  cases hv : pin v with
  | none =>
    obtain ⟨h0, hT, hpat⟩ := hfree v hv
    simp only [pinFactor, pinWeight, hv, Option.elim_none, one_mul, h0, add_zero]
    have hlf : ∀ c', leafFactor (B := B) att ℓ H μ W a₀ v c' = 1 := by
      intro c'
      unfold leafFactor
      refine Finset.prod_eq_one fun j _ => ?_
      rw [ite_eq_right]
      intro hj
      have : 0 < attCount att v :=
        Finset.card_pos.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩⟩
      omega
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    split_ifs with hx
    · obtain ⟨s', hs⟩ := hT
      have h1 : θ x ^ (2 * ℓ v) = 1 := by rw [hs, pow_mul, hθ, one_pow]
      rw [hlf, hpat, h1]
      ring
    · simp
  | some y =>
    obtain ⟨hT, hpat⟩ := hpin v y hv
    simp only [pinFactor, pinWeight, hv, Option.elim_some]
    have hcount : (∑ x, if a x = c then (if x = y then (1 : K) else 0) * θ x ^ G.degree v
        else 0) = if c = a y then θ y ^ G.degree v else 0 := by
      rw [Finset.sum_eq_single y]
      · by_cases hc : a y = c
        · rw [ite_eq_left hc, ite_eq_left rfl, ite_eq_left hc.symm, one_mul]
        · rw [ite_eq_right hc, ite_eq_right (fun h => hc h.symm)]
      · intro x _ hx
        split_ifs <;> simp_all
      · simp
    rw [hcount]
    by_cases hc : c = a y
    · rw [ite_eq_left hc]
      have hsum : (∑ x, if a x = c then θ x ^ (2 * ℓ v + attCount att v) *
          (μ ^ ℓ v * leafFactor (B := B) att ℓ H μ W a₀ v (a x)) *
          ((B : K) ^ Fintype.card C *
            patternField a p (G.degree v + attCount att v + 2 * ℓ v) x) * θ x ^ G.degree v
          else 0) = ∑ x, if a x = c then (μ ^ ℓ v * leafFactor (B := B) att ℓ H μ W a₀ v (a y) *
            (B : K) ^ Fintype.card C) else 0 := by
        refine Finset.sum_congr rfl fun x _ => ?_
        split_ifs with hx
        · rw [hpat, ite_eq_left (hx.trans hc), hx, hc]
          have h1 : θ x ^ (2 * ℓ v + attCount att v) * θ x ^ G.degree v = 1 := by
            rw [← pow_add]
            exact pow_eq_one_of_dvd (hθ x) (by
              rw [show 2 * ℓ v + attCount att v + G.degree v =
                G.degree v + attCount att v + 2 * ℓ v by ring]
              exact hT)
          linear_combination (μ ^ ℓ v * leafFactor (B := B) att ℓ H μ W a₀ v (a y) *
            (B : K) ^ Fintype.card C) * h1
        · rfl
      rw [hsum, ← Finset.sum_filter, Finset.sum_const, ht c, nsmul_eq_mul,
        div_mul_cancel₀ _ (pow_ne_zero _ (hθ0 y))]
      ring
    · rw [ite_eq_right hc, mul_zero]
      refine Finset.sum_eq_zero fun x _ => ?_
      split_ifs with hx
      · rw [hpat, ite_eq_right (fun h => hc (hx.symm.trans h))]
        ring
      · rfl

end Identity

end SymPlGH.Paper.Witnesses
