module

public import SymPlGH.Hardness.Ordinary.MomentBandGadget
public import SymPlGH.Hardness.Ordinary.ResidualLift
public import SymPlGH.Problem.Ordered.OrderedBoundaryBarePort
public import SymPlGH.Problem.Ordinary.OrdinaryLoopPowerCoupon
public import SymPlGH.Problem.Ordered.OrderedBoundaryOperations
public import SymPlGH.FiniteType.Powers

/-!
# The physical modulus gadget

Sections 37 and 6 (loops, negative edges, the neutral identity path).
With `p = L.period` and `k = n % 2`, the four-mark plane gadget at marks
`(y, l, y', l')` in boundary order (`modGadget`) is

* the four-cycle `H(y, l)`, `H̄(l, y')` (`p - 1` parallel edges), `H(y', l')`,
  `H̄(l', y)`;
* a chord bundle of `k` edges `y'`–`y` inside the cycle (it makes both
  physical legs odd, Lemma 37.1);
* at `y` and at `y'` a pendant field: an inner vertex `z` joined to the
  mark by the identity path `z –1– m –(p-1)– mark`, and, for even `n`, also by
  the path `mark –1– m' –(p-1)– z`, with loops at `z` (`modPendant`).

Every mark has degree `0` modulo `p`, so the gadget is an ordinary marked
tensor (`modGadget_mem`). Its class reading is a nonzero constant times
(`modClass_actual`)
`H(a₀, a₁) conj H(a₁, a₂) H(a₂, a₀)^k H(a₂, a₃) conj H(a₃, a₀) W(n)(a₀) conj W(n)(a₂)`:
the identity paths carry the class of the mark to `z`, whose degree is
`n` (at `y`) and `-n` (at `y'`) modulo `p`.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Hardness.Ordinary

open SymPlGH.Assembly SymPlGH.FiniteType PlanarCounting.Statement SymPlGH.GHStatement SymPlGH
  PlanarHom PlanarHom.MultiGraph Fisher
open scoped BigOperators ComplexConjugate

variable {q : ℕ} (P : Presentation q) (L : OrdLift P)

/-- The star with spoke multiplicities `k`: `Σ_c Π_t E(x_t, c)^{k_t}`. -/
def starPow {n : ℕ} (k : Fin n → ℕ) (x : Fin n → Fin q) : P.field.K :=
  ∑ c, ∏ t, edge P (x t) c ^ k t

/-- A star with powers of the edge on its legs is an ordinary marked tensor. -/
theorem starPow_mem {n : ℕ} (k : Fin n → ℕ) : starPow P k ∈ ordinaryMarkedTensors (edge P) n := by
  have h := orderedBoundaryGraphValues_replicate {edge P} (copyVertexGraph n)
    (copyVertexOrderedDrawing n) (fun _ => edge P) (fun _ => rfl) k
  refine (congrArg (· ∈ ordinaryMarkedTensors (edge P) n) (funext fun x => ?_)).mp h
  simp only [boundaryGraphValue, copyVertexGraph, Finset.prod_const_one, one_mul, Matrix.of_apply,
    Sum.elim_inl, Sum.elim_inr]
  convert Fintype.sum_equiv (Equiv.funUnique Unit (Fin q))
    (fun colour : Unit → Fin q => ∏ t, edge P (x t) (colour ()) ^ k t)
    (fun c => ∏ t, edge P (x t) c ^ k t) (fun c => rfl) using 2
  all_goals first | rfl | (congr; exact Subsingleton.elim _ _)

/-- The two-spoke star `Σ_c E(y, c)^a E(z, c)^b`, a path through one inner vertex. -/
def pathPow (a b : ℕ) (y z : Fin q) : P.field.K := ∑ c, edge P y c ^ a * edge P z c ^ b

/-- A path with powers of the edge is an ordinary marked binary. -/
theorem pathPow_mem (a b : ℕ) :
    (fun x : Fin 2 → Fin q => pathPow P a b (x 0) (x 1)) ∈ ordinaryMarkedTensors (edge P) 2 := by
  refine (congrArg (· ∈ ordinaryMarkedTensors (edge P) 2) (funext fun x => ?_)).mp
    (starPow_mem P ![a, b])
  simp [starPow, pathPow, Fin.prod_univ_two]

/-- **The pendant field** at a mark `y`: an inner vertex `z` with `l` loops,
joined to `y` by the identity path `z –1– m –(p-1)– y` and by the two-spoke
star with multiplicities `(a, b)` from `y`. -/
def modPendant (a b l : ℕ) (y : Fin q) : P.field.K :=
  ∑ z, pathPow P a b y z * pathPow P 1 (L.period - 1) z y * edge P z z ^ l

/-- The modulus pendant is an ordinary marked unary. -/
theorem modPendant_mem (a b l : ℕ) :
    (fun x : Fin 1 → Fin q => modPendant P L a b l (x 0)) ∈ ordinaryMarkedTensors (edge P) 1 := by
  have h1 : juxtaposeBoundaryTensors (fun x : Fin 2 → Fin q => pathPow P a b (x 0) (x 1))
      (fun x : Fin 2 → Fin q => pathPow P 1 (L.period - 1) (x 0) (x 1)) ∈
        ordinaryMarkedTensors (edge P) (2 + 2) :=
    juxtaposeBoundaryTensors_actual _ (pathPow_mem P a b) (pathPow_mem P 1 (L.period - 1))
  have h2 := loop_pow_mem P h1 1 l
  have h3 := rotateBlockBoundaryTensor_actual (a := 1) (b := 3) _ h2
  have h4 := capInitialTensor_actual (b := 2) _ h3
  have h5 := copyGatherTensor_actual (a := 0) (b := 1) _ h4
  refine (congrArg (· ∈ ordinaryMarkedTensors (edge P) 1) (funext fun x => ?_)).mp h5
  simp only [capInitialTensor, juxtaposeBoundaryTensors, modPendant]
  refine Finset.sum_congr rfl fun z _ => ?_
  rfl

/-- **The physical modulus gadget** at marks `(y, l, y', l')`. -/
def modGadget (n : ℕ) (x : Fin 4 → Fin q) : P.field.K :=
  modPendant P L (1 - n % 2) ((L.period - 1) * (1 - n % 2)) ((n % L.period - n % 2) / 2) (x 0) *
    modPendant P L (1 - n % 2) ((L.period - 1) * (1 - n % 2))
      ((L.period - n % L.period - n % 2) / 2) (x 2) *
    edge P (x 0) (x 1) * edge P (x 1) (x 2) ^ (L.period - 1) * edge P (x 2) (x 0) ^ (n % 2) *
    edge P (x 2) (x 3) * edge P (x 3) (x 0) ^ (L.period - 1)

/-- **The modulus gadget is an ordinary marked tensor.** -/
theorem modGadget_mem (n : ℕ) : modGadget P L n ∈ ordinaryMarkedTensors (edge P) 4 := by
  set a := 1 - n % 2
  set b := (L.period - 1) * (1 - n % 2)
  have g1 := modPendant_mem P L a b ((n % L.period - n % 2) / 2)
  have g2 := prependBarePort_actual _ _
    (modPendant_mem P L a b ((L.period - n % L.period - n % 2) / 2))
  have h1 : _ ∈ ordinaryMarkedTensors (edge P) 3 := juxtaposeBoundaryTensors_actual _ g1 g2
  have h2 := adjacent_pow_mem P h1 (0 : Fin 2) 1
  have h3 := adjacent_pow_mem P h2 (1 : Fin 2) (L.period - 1)
  have h4 := rotateBoundaryTensor_actual (a := 1) _ h3
  have h5 := adjacent_pow_mem P h4 (0 : Fin 2) (n % 2)
  have h6 := rotateBoundaryTensor_actual (a := 1) _ (rotateBoundaryTensor_actual (a := 1) _ h5)
  have h7 : _ ∈ ordinaryMarkedTensors (edge P) (3 + 1) :=
    juxtaposeBoundaryTensors_actual _ h6 (ordinaryLoopPower_actual (edge P) 0)
  have h8 := adjacent_pow_mem P h7 (2 : Fin 3) 1
  have h9 := rotateBoundaryTensor_actual (a := 2) _ h8
  have h10 := adjacent_pow_mem P h9 (0 : Fin 3) (L.period - 1)
  have h11 := rotateBoundaryTensor_actual (a := 2) _ (rotateBoundaryTensor_actual (a := 2) _
    (rotateBoundaryTensor_actual (a := 2) _ h10))
  refine (congrArg (· ∈ ordinaryMarkedTensors (edge P) 4) (funext fun x => ?_)).mp h11
  simp only [juxtaposeBoundaryTensors, modGadget, pow_one, pow_zero, mul_one]
  rfl

/-! ### The class reading -/

/-- The `(p - 1)`-st power of an edge entry is the conjugate reading of the edge, where `p` is the
    period. -/
theorem edge_bar_read (y y' : Fin q) :
    P.field.complexEmbedding (edge P y y') ^ (L.period - 1) =
      L.scale ^ (L.period - 1) * (L.rowPhase y)⁻¹ * (L.rowPhase y')⁻¹ *
        star (L.core (L.rowClass y) (L.rowClass y')) := by
  have hp := L.period_pos
  have inv_of : ∀ z : ℂ, z ^ L.period = 1 → z ^ (L.period - 1) = z⁻¹ := fun z hz =>
    eq_inv_of_mul_eq_one_left (by rw [← pow_succ, Nat.sub_add_cancel hp, hz])
  rw [show P.field.complexEmbedding (edge P y y') =
      L.scale * L.rowPhase y * L.rowPhase y' * L.core (L.rowClass y) (L.rowClass y') from L.entry' y y']
  rw [mul_pow, mul_pow, mul_pow, inv_of _ (L.rowPhase_torsion' y), inv_of _ (L.rowPhase_torsion' y'),
    ← star_eq_pow_pred_of_torsion hp (L.core_torsion' _ _)]

/-- **The identity path** `y –1– m –(p-1)– z` reads the class equality of its
ends with their phases. -/
theorem pathPow_read (y z : Fin q) :
    P.field.complexEmbedding (pathPow P 1 (L.period - 1) y z) =
      L.scale ^ L.period * ((L.rowSize : ℂ) * L.order) * L.rowPhase y * (L.rowPhase z)⁻¹ *
        if L.rowClass y = L.rowClass z then 1 else 0 := by
  obtain ⟨k, hk⟩ : ∃ k, L.period = k + 1 := ⟨L.period - 1, by have := L.period_pos; omega⟩
  have hterm : ∀ c, P.field.complexEmbedding (edge P y c ^ 1 * edge P z c ^ (L.period - 1)) =
      (L.scale ^ L.period * L.rowPhase y * (L.rowPhase z)⁻¹) *
        (fun b => L.core (L.rowClass y) b * star (L.core (L.rowClass z) b)) (L.rowClass c) := by
    intro c
    rw [map_mul, map_pow, map_pow, edge_bar_read, pow_one,
      show P.field.complexEmbedding (edge P y c) =
        L.scale * L.rowPhase y * L.rowPhase c * L.core (L.rowClass y) (L.rowClass c) from L.entry' y c]
    have := L.rowPhase_ne_zero c
    rw [hk, Nat.add_sub_cancel, pow_succ]
    field_simp
  unfold pathPow
  rw [map_sum, Finset.sum_congr rfl fun c _ => hterm c, ← Finset.mul_sum,
    L.toPeriodicLift.sum_rowClass (M := ℂ) (fun b => L.core (L.rowClass y) b *
      star (L.core (L.rowClass z) b)), L.toPeriodicLift.core_orthogonal, nsmul_eq_mul]
  split_ifs <;> ring

/-- The class moment of order `n` is the sum of the `n`-th powers of the row phases in the class. -/
theorem classMoment_eq_sum (n : ℕ) (c : Fin L.order) :
    classMoment L n c = ∑ x, if L.rowClass x = c then L.rowPhase x ^ n else 0 := by
  unfold classMoment
  rw [Finset.sum_filter]

/-- **The pendant field with both identity paths** reads the moment of the
degree of `z`. -/
theorem modPendant_read_one (hdiag : ∀ a, L.core a a = 1) (l : ℕ) (y : Fin q) :
    P.field.complexEmbedding (modPendant P L 1 (L.period - 1) l y) =
      (L.scale ^ L.period * ((L.rowSize : ℂ) * L.order)) ^ 2 * L.scale ^ l *
        classMoment L (2 * l) (L.rowClass y) := by
  unfold modPendant
  rw [map_sum, classMoment_eq_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [map_mul, map_mul, map_pow, pathPow_read, pathPow_read,
    show P.field.complexEmbedding (edge P z z) =
      L.scale * L.rowPhase z * L.rowPhase z * L.core (L.rowClass z) (L.rowClass z) from L.entry' z z,
    hdiag]
  have hy := L.rowPhase_ne_zero y
  have hz := L.rowPhase_ne_zero z
  by_cases h : L.rowClass z = L.rowClass y
  · simp only [h, ite_true]
    field_simp
    ring
  · simp only [h, Ne.symm h, ite_false]
    ring

/-- **The pendant field with one identity path** reads the moment of the
degree of `z` and the inverse phase of the mark. -/
theorem modPendant_read_zero (l : ℕ) (y : Fin q) (hdiag : ∀ a, L.core a a = 1) :
    P.field.complexEmbedding (modPendant P L 0 0 l y) =
      (q : ℂ) * (L.scale ^ L.period * ((L.rowSize : ℂ) * L.order)) * L.scale ^ l *
        (L.rowPhase y)⁻¹ * classMoment L (2 * l + 1) (L.rowClass y) := by
  unfold modPendant
  rw [map_sum, classMoment_eq_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun z _ => ?_
  have hq : P.field.complexEmbedding (pathPow P 0 0 y z) = q := by
    simp [pathPow]
  rw [map_mul, map_mul, map_pow, hq, pathPow_read,
    show P.field.complexEmbedding (edge P z z) =
      L.scale * L.rowPhase z * L.rowPhase z * L.core (L.rowClass z) (L.rowClass z) from L.entry' z z,
    hdiag]
  have hy := L.rowPhase_ne_zero y
  have hz := L.rowPhase_ne_zero z
  by_cases h : L.rowClass z = L.rowClass y
  · simp only [h, ite_true]
    field_simp
    ring
  · simp only [h, ite_false]
    ring

/-- Class moments depend on the order only modulo the period. -/
theorem classMoment_mod (n : ℕ) (c : Fin L.order) :
    classMoment L (n % L.period) c = classMoment L n c := by
  unfold classMoment
  refine Finset.sum_congr rfl fun x _ => ?_
  conv_rhs => rw [← Nat.mod_add_div n L.period, pow_add, pow_mul, L.rowPhase_torsion', one_pow,
    mul_one]

/-- The class moment of order `p - n` is the conjugate of that of order `n`. -/
theorem classMoment_conj (n : ℕ) (c : Fin L.order) :
    classMoment L (L.period - n % L.period) c = star (classMoment L n c) := by
  unfold classMoment
  rw [star_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  have hp := L.period_pos
  have hlt := Nat.mod_lt n hp
  have h1 : L.rowPhase x ^ (L.period - n % L.period) * L.rowPhase x ^ (n % L.period) = 1 := by
    rw [← pow_add, Nat.sub_add_cancel hlt.le, L.rowPhase_torsion']
  have h2 : (L.rowPhase x ^ n) ^ L.period = 1 := by
    rw [← pow_mul, mul_comm, pow_mul, L.rowPhase_torsion', one_pow]
  have h3 : star (L.rowPhase x ^ n) * L.rowPhase x ^ (n % L.period) = 1 := by
    have := star_mul_self_of_torsion hp h2
    conv_lhs => arg 2; rw [show L.rowPhase x ^ (n % L.period) = L.rowPhase x ^ n by
      conv_rhs => rw [← Nat.mod_add_div n L.period, pow_add, pow_mul, L.rowPhase_torsion', one_pow,
        mul_one]]
    exact this
  rw [eq_inv_of_mul_eq_one_left h1, eq_inv_of_mul_eq_one_left h3]

/-- The class tensor of the modulus gadget:
`H(a₀, a₁) conj H(a₁, a₂) H(a₂, a₀)^{n mod 2} H(a₂, a₃) conj H(a₃, a₀) W(n)(a₀) conj W(n)(a₂)`. -/
def modClass (n : ℕ) (c : Fin 4 → Fin L.order) : ℂ :=
  L.core (c 0) (c 1) * star (L.core (c 1) (c 2)) * L.core (c 2) (c 0) ^ (n % 2) *
    L.core (c 2) (c 3) * star (L.core (c 3) (c 0)) * classMoment L n (c 0) *
    star (classMoment L n (c 2))

/-- **The reading of the modulus gadget**: a nonzero constant times the
class tensor `modClass`. -/
theorem modGadget_read (hdiag : ∀ a, L.core a a = 1) (n : ℕ) :
    ∃ κ : ℂ, κ ≠ 0 ∧ ∀ x : Fin 4 → Fin q,
      P.field.complexEmbedding (modGadget P L n x) = κ * modClass P L n (fun t => L.rowClass (x t)) := by
  have hs := L.scale_ne_zero
  have hN : ((L.rowSize : ℂ) * L.order) ≠ 0 :=
    mul_ne_zero (by exact_mod_cast L.rowSize_pos.ne') (by exact_mod_cast L.order_pos.ne')
  have hp := L.period_pos
  have hpe := period_mod_two P L
  have hlt := Nat.mod_lt n hp
  have hmod2 : n % L.period % 2 = n % 2 := Nat.mod_mod_of_dvd n (Nat.dvd_of_mod_eq_zero hpe)
  have hentry : ∀ y y', P.field.complexEmbedding (edge P y y') =
      L.scale * L.rowPhase y * L.rowPhase y' * L.core (L.rowClass y) (L.rowClass y') :=
    fun y y' => L.entry' y y'
  rcases Nat.mod_two_eq_zero_or_one n with h | h
  · have e1 : 2 * (n % L.period / 2) = n % L.period := by omega
    have e2 : 2 * ((L.period - n % L.period) / 2) = L.period - n % L.period := by omega
    refine ⟨L.scale ^ (2 * L.period) * ((L.scale ^ L.period * ((L.rowSize : ℂ) * L.order)) ^ 2) ^ 2 *
      L.scale ^ (n % L.period / 2) * L.scale ^ ((L.period - n % L.period) / 2), by positivity,
      fun x => ?_⟩
    unfold modGadget modClass
    simp only [h, Nat.sub_zero, mul_one, pow_zero]
    simp only [map_mul, map_pow]
    rw [modPendant_read_one P L hdiag, modPendant_read_one P L hdiag, e1, e2, classMoment_mod,
      classMoment_conj, edge_bar_read, edge_bar_read]
    simp only [hentry]
    have := L.rowPhase_ne_zero (x 0); have := L.rowPhase_ne_zero (x 1)
    have := L.rowPhase_ne_zero (x 2); have := L.rowPhase_ne_zero (x 3)
    generalize n % L.period / 2 = l
    generalize (L.period - n % L.period) / 2 = l'
    obtain ⟨k, hk⟩ : ∃ k, L.period = k + 1 := ⟨L.period - 1, by omega⟩
    rw [show L.period - 1 = k by omega, hk]
    field_simp
    ring
  · have e1 : 2 * ((n % L.period - 1) / 2) + 1 = n % L.period := by omega
    have e2 : 2 * ((L.period - n % L.period - 1) / 2) + 1 = L.period - n % L.period := by omega
    have hq : (q : ℂ) ≠ 0 := by exact_mod_cast (ordinary_sheet_pos P L).ne'
    refine ⟨L.scale ^ (2 * L.period) * L.scale *
      ((q : ℂ) * (L.scale ^ L.period * ((L.rowSize : ℂ) * L.order))) ^ 2 *
        L.scale ^ ((n % L.period - 1) / 2) * L.scale ^ ((L.period - n % L.period - 1) / 2),
      by positivity, fun x => ?_⟩
    unfold modGadget modClass
    simp only [h, Nat.sub_self, mul_zero, pow_one]
    simp only [map_mul, map_pow]
    rw [modPendant_read_zero P L _ _ hdiag, modPendant_read_zero P L _ _ hdiag, e1, e2, classMoment_mod,
      classMoment_conj, edge_bar_read, edge_bar_read]
    simp only [hentry]
    have := L.rowPhase_ne_zero (x 0); have := L.rowPhase_ne_zero (x 1)
    have := L.rowPhase_ne_zero (x 2); have := L.rowPhase_ne_zero (x 3)
    generalize (n % L.period - 1) / 2 = l
    generalize (L.period - n % L.period - 1) / 2 = l'
    obtain ⟨k, hk⟩ : ∃ k, L.period = k + 1 := ⟨L.period - 1, by omega⟩
    rw [show L.period - 1 = k by omega, hk]
    have key : ∀ A B : ℂ, A = B * ((L.rowPhase (x 0) * (L.rowPhase (x 0))⁻¹) ^ 2 *
        (L.rowPhase (x 1) * (L.rowPhase (x 1))⁻¹) * (L.rowPhase (x 2) * (L.rowPhase (x 2))⁻¹) ^ 2 *
        (L.rowPhase (x 3) * (L.rowPhase (x 3))⁻¹)) → A = B := by
      intro A B hAB
      rw [hAB, mul_inv_cancel₀ (L.rowPhase_ne_zero (x 0)), mul_inv_cancel₀ (L.rowPhase_ne_zero (x 1)),
        mul_inv_cancel₀ (L.rowPhase_ne_zero (x 2)), mul_inv_cancel₀ (L.rowPhase_ne_zero (x 3))]
      ring
    apply key
    ring

/-- The class tensor of the modulus gadget is an actual class tensor. -/
theorem modClass_actual (hdiag : ∀ a, L.core a a = 1) (n : ℕ) :
    modClass P L n ∈ ActualClass P L 4 := by
  obtain ⟨κ, hκ, read⟩ := modGadget_read P L hdiag n
  exact ⟨modGadget P L n, modGadget_mem P L n, κ, hκ, read⟩

/-- The class tensor of the modulus gadget is approximable even. -/
theorem modClass_approxEven (hdiag : ∀ a, L.core a a = 1) (n : ℕ) :
    modClass P L n ∈ ApproxEven P L 4 := by
  rw [approxEven_eq_closure]
  exact subset_closure ⟨1, _, modClass_actual P L hdiag n, by funext x; simp⟩

end SymPlGH.Hardness.Ordinary
