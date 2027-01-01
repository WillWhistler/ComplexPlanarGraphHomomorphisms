module

public import SymPlGH.Evaluation.Odd.Record.RootCoefficient
public import SymPlGH.Evaluation.Odd.Record.LiftedTwistRules

/-!
# Consistent labels of the record and the vanishing of the record off them

Lemma 13.27 (at a branch `(π_g ⊗ π_h) δ π_k^*` vanishes unless `k = gh`;
at the root `ε = π_1` and `σ = π_1^*`. A natural leaf therefore uses only the identity list. A
general leaf uses `f̂(π_g^* ⊗ I)`, with all lists allowed; a passage keeps the list),
Section 14.

The value at the unit of every labelled term twists the left action of `R` by its top label
(`term_twistedLeft`). A map twisted by `α_j` survives the resolution `Π_k` of its reference edge
exactly when `j = k` (`atUnit_resolve_twisted`): this is rule 1 read through the unit values,
`π_j Π_k (1 ⊗ ·) = [j = k] α_k`. The inner map of each node is twisted by a list computed from the
lists of its children: the identity, a reader and a natural coupon by `1`, a composite `f ; g` by
`top g · top f`, a tensor product `f ⊗ g` by `top f · top g` (the second branch passes the input
word of `f` by its passage, which keeps the list: rule 2). Hence the term of the record vanishes
unless every label is the list derived from the labels of the non-natural coupons
(`ConsistentNode`), and the record vanishes unless moreover the root carries `1` (`Consistent`,
`recordOf_eq_zero_of_not_consistent`).

The same calculus holds for the terms with lifts of the labelled frame (Section 14),
whose resolutions are read through the twists, `(1 ⊗ B_t)ᴴ Π_k (1 ⊗ B_t)`: a map
twisted by `α_j B` survives it exactly when `j = k` (`atUnit_resolve_twistedBy`), the stored lists
`α_g B_t` compose in `G ⋊ H` (`liftComp_twistedBy`, `liftTensor_twistedBy`), and a term with lifts
vanishes off the labels consistent in `G ⋊ H` (`liftTerm_eq_zero_of_not_consistentNode`,
`liftRecord_eq_zero_of_not_consistent`). The statements of the datum are their cases at the trivial
lifts (`consistentNode_iff_lift`).

* `Twisted`: `U (L_x ⊗ I) = (L_{α_g x} ⊗ I) U`.
* `NaturalCoupon`: the completion of the coupon at the unit commutes with left multiplication
  (Lemma 13.19: `I ⊗ f` is a bimodule map, `c_V (I ⊗ f) = (f ⊗ I) c_Y`).
* `derivedList`, `ConsistentNode`, `Consistent`.
* `LiftNatural`, `LiftConsistentNode`: the same at a lift, the twists of the nodes composed in `G ⋊ H`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped BigOperators Kronecker

namespace RecordDatum

variable {L : ExactFieldPresentation} (R : RecordDatum L)

section Twist

variable {Y V : Type} [Fintype Y] [DecidableEq Y] [Fintype V] [DecidableEq V]

/-- **A map twisted by `α_g`**: `U (L_x ⊗ I) = (L_{α_g x} ⊗ I) U` on `F(Y) → F(V)`. -/
def Twisted (laws : R.Laws) (g : R.Perms) (U : Matrix (R.Reg × V) (R.Reg × Y) L.K) : Prop :=
  ∀ x, U * (leftMulR (R.regAlgebra laws) x ⊗ₖ (1 : Matrix Y Y L.K)) =
    (leftMulR (R.regAlgebra laws) (R.slotAction g *ᵥ x) ⊗ₖ (1 : Matrix V V L.K)) * U

/-- The value of a map on `F(Y)` at the unit of the coefficient. -/
def unitValue (U : Matrix (R.Reg × V) (R.Reg × Y) L.K) : Matrix (R.Reg × V) Y L.K :=
  Matrix.of fun p y => ∑ u, R.unit u * U p (u, y)

variable {R}

/-- Four sums in the order `a, b, c, d` taken in the order `c, d, a, b`. -/
theorem sum_four_comm {α β γ δ : Type} [Fintype α] [Fintype β] [Fintype γ] [Fintype δ]
    (F : α → β → γ → δ → L.K) :
    ∑ a, ∑ b, ∑ c, ∑ d, F a b c d = ∑ c, ∑ d, ∑ a, ∑ b, F a b c d := by
  calc ∑ a, ∑ b, ∑ c, ∑ d, F a b c d = ∑ a, ∑ c, ∑ d, ∑ b, F a b c d := by
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun c _ => Finset.sum_comm
    _ = ∑ c, ∑ a, ∑ d, ∑ b, F a b c d := Finset.sum_comm
    _ = _ := Finset.sum_congr rfl fun c _ => Finset.sum_comm

/-- **A twisted map is determined by its value at the unit**: `U (b ⊗ y) = φ(b) · U (1 ⊗ y)` for `U` twisted by
`φ`. -/
theorem TwistedBy.apply {laws : R.Laws} {φ : Matrix R.Reg R.Reg L.K} {U : Matrix (R.Reg × V) (R.Reg × Y) L.K}
    (hU : R.TwistedBy laws φ U) (i : R.Reg) (v : V) (b : R.Reg) (y : Y) :
    U (i, v) (b, y) =
      ∑ i', (∑ c, R.mul i (c, i') * φ c b) * R.unitValue U (i', v) y := by
  have h : ∀ u, ∑ q', U (i, v) (q', y) * R.mul q' (b, u) =
      ∑ p', leftMulR (R.regAlgebra laws) (φ *ᵥ Pi.single b 1) i p' * U (p', v) (u, y) := by
    intro u
    have h := congrFun (congrFun (hU (Pi.single b 1)) (i, v)) (u, y)
    rw [mul_kron_one_apply', kron_one_mul_apply''] at h
    simpa only [leftMulR_single, regAlgebra] using h
  have lhs : ∑ u, R.unit u * ∑ q', U (i, v) (q', y) * R.mul q' (b, u) = U (i, v) (b, y) := by
    rw [sum_mul_sum_swap']
    calc ∑ q', ∑ u, R.unit u * (U (i, v) (q', y) * R.mul q' (b, u))
          = ∑ q', U (i, v) (q', y) * ∑ u, R.unit u * R.mul q' (b, u) := by
            refine Finset.sum_congr rfl fun _ _ => ?_
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
      _ = U (i, v) (b, y) := by
            simp only [laws.mul_unit, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq',
              Finset.mem_univ, ite_true]
  rw [← lhs]
  simp only [h]
  rw [sum_mul_sum_swap']
  refine Finset.sum_congr rfl fun i' _ => ?_
  simp only [unitValue, Matrix.of_apply, leftMulR, regAlgebra, Matrix.mulVec, dotProduct,
    Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
    Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

/-- `Twisted` is twisting by the slot permutation. -/
theorem twisted_iff_twistedBy {laws : R.Laws} {g : R.Perms} {U : Matrix (R.Reg × V) (R.Reg × Y) L.K} :
    R.Twisted laws g U ↔ R.TwistedBy laws (R.slotAction g) U := Iff.rfl

/-- **A twisted map is determined by its value at the unit**:
`U (b ⊗ y) = α_g(b) · U (1 ⊗ y)`. -/
theorem Twisted.apply {laws : R.Laws} {g : R.Perms} {U : Matrix (R.Reg × V) (R.Reg × Y) L.K}
    (hU : R.Twisted laws g U) (i : R.Reg) (v : V) (b : R.Reg) (y : Y) :
    U (i, v) (b, y) =
      ∑ i', (∑ c, R.mul i (c, i') * R.slotAction g c b) * R.unitValue U (i', v) y :=
  TwistedBy.apply hU i v b y


omit [Fintype V] [DecidableEq V] in
/-- The unit value of a resolved map: `Π_k` read at the unit in the first factor. -/
theorem atUnit_resolve_apply (laws : R.Laws) (Pi : Matrix (R.Reg × R.Reg) (R.Reg × R.Reg) L.K)
    (M : Matrix (R.Reg × V) ((R.Reg × R.Reg) × Y) L.K) (i : R.Reg) (v : V) (b : R.Reg) (y : Y) :
    atUnit (R.regAlgebra laws) (Expr.resolve Pi M) (i, v) (b, y) =
      ∑ q, M (i, v) (q, y) * (Pi * R.insertUnit) q b := by
  simp only [atUnit, Expr.resolve, regAlgebra, Matrix.of_apply]
  simp only [mul_kron_one_apply']
  simp only [Matrix.mul_apply (M := Pi), insertUnit, Matrix.of_apply, Fintype.sum_prod_type,
    mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun u _ => by ring

variable (R) in
/-- **`π_φ = m (I ⊗ φ)`** for a matrix `φ` on `R` (`π_g` at `φ = α_g`; the list `α_g A_t` of a twisted node,
Section 14). -/
def listPi (φ : Matrix R.Reg R.Reg L.K) : Matrix R.Reg (R.Reg × R.Reg) L.K :=
  Matrix.of fun i ab => ∑ t, R.mul i (ab.1, t) * φ t ab.2

/-- The slot permutation of the regular coordinates is the list permutation of the slot action. -/
theorem pi_eq_listPi (g : R.Perms) : R.pi g = R.listPi (R.slotAction g) := rfl

/-- `π_φ (I ⊗ B) = π_{φ B}`. -/
theorem listPi_mul_one_kron (φ B : Matrix R.Reg R.Reg L.K) :
    R.listPi φ * ((1 : Matrix R.Reg R.Reg L.K) ⊗ₖ B) = R.listPi (φ * B) := by
  ext i ⟨a, b⟩
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  simp only [listPi, Matrix.of_apply, Matrix.kroneckerMap_apply, Matrix.one_apply, Matrix.mul_apply]
  rw [Finset.sum_eq_single a]
  · simp only [ite_true, one_mul, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  · intro a' _ ha'
    simp [ha']
  · simp

/-- The extension of a map twisted by `φ`, entrywise through its value at the unit and `π_φ`. -/
theorem leftExtend_twistedBy_apply {laws : R.Laws} {φ : Matrix R.Reg R.Reg L.K}
    {U : Matrix (R.Reg × V) (R.Reg × Y) L.K} (hU : R.TwistedBy laws φ U) (i : R.Reg) (v : V)
    (a b : R.Reg) (y : Y) :
    leftExtend (R.regAlgebra laws) U (i, v) ((a, b), y) =
      ∑ i', (∑ t, R.mul i (t, i') * R.listPi φ t (a, b)) * R.unitValue U (i', v) y := by
  simp only [leftExtend, regAlgebra, Matrix.of_apply, hU.apply, listPi]
  have lhs : ∑ t, R.mul i (a, t) * ∑ i', (∑ c, R.mul t (c, i') * φ c b) *
        R.unitValue U (i', v) y =
      ∑ i', ∑ c, (∑ t, R.mul i (a, t) * R.mul t (c, i')) *
        (φ c b * R.unitValue U (i', v) y) := by
    simp only [Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i' _ => ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun t _ => by ring
  have rhs : ∑ i', (∑ t, R.mul i (t, i') * ∑ c, R.mul t (a, c) * φ c b) *
        R.unitValue U (i', v) y =
      ∑ i', ∑ c, (∑ t, R.mul i (t, i') * R.mul t (a, c)) *
        (φ c b * R.unitValue U (i', v) y) := by
    refine Finset.sum_congr rfl fun i' _ => ?_
    simp only [Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun t _ => by ring
  rw [lhs, rhs]
  refine Finset.sum_congr rfl fun i' _ => Finset.sum_congr rfl fun c _ => ?_
  rw [laws.mul_assoc i a c i']

/-- `π_j Π_k (1 ⊗ ·) = [j = k] α_k` (Lemma 13.27, `π_g π_h^* = [g = h] I`). -/
theorem pi_resolution_insertUnit (laws : R.Laws) (j k : R.Perms) :
    R.pi j * (R.resolution k * R.insertUnit) = if j = k then R.slotAction k else 0 := by
  unfold resolution
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, laws.pi_orth j k]
  split_ifs with h
  · rw [Matrix.one_mul, R.pi_insertUnit laws]
  · simp

/-- **`π^B_j Π^B_k (1 ⊗ ·) = [j = k] α_k B`** for a unitary `B`, `π^B_j = π_{α_j B}`, `Π^B_k = (1 ⊗ B)^* Π_k (1 ⊗ B)`
(Lemma 13.27: the twisted resolution of a node keeps the orthogonality of the components of Lemma 13.27). -/
theorem listPi_conjResolution_insertUnit (laws : R.Laws) {B : Matrix R.Reg R.Reg L.K} (hB : B * R.adj B = 1)
    (j k : R.Perms) :
    R.listPi (R.slotAction j * B) * (R.conjResolution B k * R.insertUnit) =
      if j = k then R.slotAction k * B else 0 := by
  have h1 : ((1 : Matrix R.Reg R.Reg L.K) ⊗ₖ B) * R.adj ((1 : Matrix R.Reg R.Reg L.K) ⊗ₖ B) = 1 := by
    rw [R.adj_one_kronecker, ← Matrix.mul_kronecker_mul, Matrix.one_mul, hB, Matrix.one_kronecker_one]
  rw [← R.listPi_mul_one_kron, ← pi_eq_listPi, R.conjResolution_insertUnit]
  calc R.pi j * ((1 : Matrix R.Reg R.Reg L.K) ⊗ₖ B) *
        (R.adj ((1 : Matrix R.Reg R.Reg L.K) ⊗ₖ B) * (R.resolution k * R.insertUnit) * B)
      = R.pi j * (((1 : Matrix R.Reg R.Reg L.K) ⊗ₖ B) * R.adj ((1 : Matrix R.Reg R.Reg L.K) ⊗ₖ B) *
          (R.resolution k * R.insertUnit)) * B := by simp only [Matrix.mul_assoc]
    _ = R.pi j * (R.resolution k * R.insertUnit) * B := by rw [h1, Matrix.one_mul]
    _ = _ := by
        rw [R.pi_resolution_insertUnit laws]
        split_ifs <;> simp

/-- **Rule 1 of Lemma 13.27 on unit values at a twisted node** (for Lemma 15.23): resolving the reference edge
of the extension of a map twisted by `α_j B` by the resolution read through the unitary `B` at the list `k` gives the
map back when `j = k` and zero otherwise. -/
theorem atUnit_resolve_twistedBy {laws : R.Laws} {B : Matrix R.Reg R.Reg L.K} (hB : B * R.adj B = 1)
    {j : R.Perms} {U : Matrix (R.Reg × V) (R.Reg × Y) L.K} (hU : R.TwistedBy laws (R.slotAction j * B) U)
    (k : R.Perms) :
    atUnit (R.regAlgebra laws) (Expr.resolve (R.conjResolution B k) (leftExtend (R.regAlgebra laws) U)) =
      if j = k then U else 0 := by
  ext ⟨i, v⟩ ⟨b, y⟩
  rw [R.atUnit_resolve_apply laws]
  have h : ∑ q : R.Reg × R.Reg, leftExtend (R.regAlgebra laws) U (i, v) (q, y) *
        (R.conjResolution B k * R.insertUnit) q b =
      ∑ i', (∑ t, R.mul i (t, i') * (R.listPi (R.slotAction j * B) *
        (R.conjResolution B k * R.insertUnit)) t b) * R.unitValue U (i', v) y := by
    simp only [Fintype.sum_prod_type, R.leftExtend_twistedBy_apply hU, Finset.sum_mul]
    simp only [Matrix.mul_apply (M := R.listPi _), Fintype.sum_prod_type, Finset.mul_sum,
      Finset.sum_mul]
    refine (sum_four_comm _).trans (Finset.sum_congr rfl fun i' _ => Finset.sum_congr rfl
      fun t _ => Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b' _ => by ring)
  rw [h, R.listPi_conjResolution_insertUnit laws hB]
  split_ifs with hjk
  · subst hjk
    rw [hU.apply]
  · simp

/-- **Rule 1 of Lemma 13.27 on unit values**: resolving the reference edge of the extension of a
map twisted by `α_j` at the list `k` gives the map back when `j = k` and zero otherwise. -/
theorem atUnit_resolve_twisted {laws : R.Laws} {j : R.Perms}
    {U : Matrix (R.Reg × V) (R.Reg × Y) L.K} (hU : R.Twisted laws j U) (k : R.Perms) :
    atUnit (R.regAlgebra laws) (Expr.resolve (R.resolution k) (leftExtend (R.regAlgebra laws) U)) =
      if j = k then U else 0 := by
  rw [← R.conjResolution_one k]
  exact R.atUnit_resolve_twistedBy (B := 1) (by rw [R.adj_one_reg, Matrix.mul_one])
    (by rw [Matrix.mul_one]; exact hU) k

end Twist


/-! ## The tensor rule keeps the twist -/

section Tensor

variable {Y V Y' V' : Type} [Fintype Y] [DecidableEq Y] [Fintype V] [DecidableEq V]
  [Fintype Y'] [DecidableEq Y'] [Fintype V'] [DecidableEq V']

/-- **A passage intertwining the slot permutations**: `c (α_g ⊗ I) = (I ⊗ α_g) c` (Lemma 13.27: the
cables intertwine `α_g`). -/
def SlotNatural (P : RefPassage R.Reg Y L.K) : Prop :=
  ∀ g : R.Perms, P.c * (R.slotAction g ⊗ₖ (1 : Matrix Y Y L.K)) =
    ((1 : Matrix Y Y L.K) ⊗ₖ R.slotAction g) * P.c

variable {R}

/-- A slot-natural passage commutes with the slot actions through its inverse. -/
theorem SlotNatural.cinv {P : RefPassage R.Reg Y L.K} (hP : R.SlotNatural P) (g : R.Perms) :
    (R.slotAction g ⊗ₖ (1 : Matrix Y Y L.K)) * P.cinv =
      P.cinv * ((1 : Matrix Y Y L.K) ⊗ₖ R.slotAction g) := by
  calc (R.slotAction g ⊗ₖ (1 : Matrix Y Y L.K)) * P.cinv
        = P.cinv * (P.c * (R.slotAction g ⊗ₖ (1 : Matrix Y Y L.K))) * P.cinv := by
          rw [← Matrix.mul_assoc P.cinv, P.cinv_c, Matrix.one_mul]
    _ = P.cinv * ((1 : Matrix Y Y L.K) ⊗ₖ R.slotAction g) := by
          rw [hP g, Matrix.mul_assoc, Matrix.mul_assoc, P.c_cinv, Matrix.mul_one]

/-- Passing a Kronecker product through the first factor. -/
theorem passFirst_mul_kron (P : RefPassage R.Reg Y L.K) (N : Matrix R.Reg R.Reg L.K)
    (K : Matrix (Y × R.Reg) (Y × R.Reg) L.K) (h : P.c * (N ⊗ₖ (1 : Matrix Y Y L.K)) = K * P.c) :
    passFirst P Y' * (N ⊗ₖ (1 : Matrix (Y × Y') (Y × Y') L.K)) = kronFirst K Y' * passFirst P Y' := by
  ext ⟨y, s, y'⟩ ⟨b, z, z'⟩
  have he := congrFun (congrFun h (y, s)) (b, z)
  rw [mul_kron_one_apply'] at he
  rw [mul_kron_one_apply']
  simp only [Matrix.mul_apply, Fintype.sum_prod_type] at he
  simp only [Matrix.mul_apply, passFirst, kronFirst, Matrix.of_apply, Fintype.sum_prod_type,
    mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true]
  by_cases hy : y' = z'
  · subst hy
    simp only [ite_true]
    rw [he]
  · simp [hy]

/-- Acting on the second factor after a twisted Kronecker factor. -/
theorem onSecond_kronFirst_twistedBy {laws : R.Laws} {φ : Matrix R.Reg R.Reg L.K}
    {S : Matrix (R.Reg × V') (R.Reg × Y') L.K} (hS : R.TwistedBy laws φ S)
    {K : Matrix (Y × R.Reg) (Y × R.Reg) L.K} (w : Y → Y → R.Reg → L.K)
    (hw : ∀ y' v y s, K (y', v) (y, s) = ∑ t, w y' y t * R.mul v (t, s)) :
    onSecond Y S * kronFirst K Y' =
      kronFirst (Matrix.of fun p q => ∑ t, (φ *ᵥ w p.1 q.1) t * R.mul p.2 (t, q.2)) V' *
        onSecond Y S := by
  ext ⟨y, a, v'⟩ ⟨y₀, b, y'⟩
  have ht := congrFun (congrFun (hS (w y y₀)) (a, v')) (b, y')
  rw [mul_kron_one_apply', kron_one_mul_apply''] at ht
  simp only [onSecond, kronFirst, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.of_apply,
    mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_irrel, Finset.sum_const_zero,
    Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true, hw]
  simp only [leftMulR, regAlgebra, Matrix.of_apply] at ht
  calc ∑ a₁, S (a, v') (a₁, y') * ∑ t, w y y₀ t * R.mul a₁ (t, b)
        = ∑ a₁, S (a, v') (a₁, y') * ∑ t, R.mul a₁ (t, b) * w y y₀ t :=
          Finset.sum_congr rfl fun _ _ => by
            rw [Finset.mul_sum, Finset.mul_sum]
            exact Finset.sum_congr rfl fun _ _ => by ring
    _ = ∑ a₁, (∑ t, R.mul a (t, a₁) * (φ *ᵥ w y y₀) t) * S (a₁, v') (b, y') := ht
    _ = _ := Finset.sum_congr rfl fun _ _ => by
          rw [Finset.sum_mul, Finset.sum_mul]
          exact Finset.sum_congr rfl fun _ _ => by ring

/-- Acting on the second factor after a twisted Kronecker factor, at a slot permutation. -/
theorem onSecond_kronFirst_twisted {laws : R.Laws} {h : R.Perms}
    {S : Matrix (R.Reg × V') (R.Reg × Y') L.K} (hS : R.Twisted laws h S)
    {K : Matrix (Y × R.Reg) (Y × R.Reg) L.K} (w : Y → Y → R.Reg → L.K)
    (hw : ∀ y' v y s, K (y', v) (y, s) = ∑ t, w y' y t * R.mul v (t, s)) :
    onSecond Y S * kronFirst K Y' =
      kronFirst (Matrix.of fun p q => ∑ t, (R.slotAction h *ᵥ w p.1 q.1) t * R.mul p.2 (t, q.2)) V' *
        onSecond Y S :=
  R.onSecond_kronFirst_twistedBy hS w hw

omit [DecidableEq Y] [Fintype V] [DecidableEq V] in
/-- Acting by `T` on the first factor followed by `kronFirst M` is acting by `T M`. -/
theorem onFirst_mul_kronFirst (T : Matrix (R.Reg × V) (Y × R.Reg) L.K)
    (M : Matrix (Y × R.Reg) (Y × R.Reg) L.K) :
    onFirst T V' * kronFirst M V' = onFirst (T * M) V' := by
  ext ⟨i, v, v'⟩ ⟨y, a, x'⟩
  simp only [onFirst, kronFirst, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.of_apply,
    mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_irrel, Finset.sum_const_zero,
    Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

omit [Fintype Y] [DecidableEq Y] in
/-- A Kronecker factor followed by acting on the first factor. -/
theorem onFirst_kron_mul (N : Matrix R.Reg R.Reg L.K) (T : Matrix (R.Reg × V) (Y × R.Reg) L.K) :
    onFirst ((N ⊗ₖ (1 : Matrix V V L.K)) * T) V' =
      (N ⊗ₖ (1 : Matrix (V × V') (V × V') L.K)) * onFirst T V' := by
  ext ⟨i, v, v'⟩ ⟨y, a, x'⟩
  rw [kron_one_mul_apply'']
  simp only [onFirst, Matrix.of_apply, kron_one_mul_apply'', Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ => by ring

/-- **The operator of left-multiplication type conjugated by `I ⊗ φ`**, for a multiplicative `φ` with right inverse
`ψ`: its coefficients are moved by `φ`. -/
theorem leftType_conj (laws : R.Laws) {φ ψ : Matrix R.Reg R.Reg L.K} (hφ : φ * R.mul = R.mul * (φ ⊗ₖ φ))
    (hψ : φ * ψ = 1) {K : Matrix (Y × R.Reg) (Y × R.Reg) L.K} (w : Y → Y → R.Reg → L.K)
    (hw : ∀ y' v y s, K (y', v) (y, s) = ∑ t, w y' y t * R.mul v (t, s)) :
    (Matrix.of fun p q => ∑ t, (φ *ᵥ w p.1 q.1) t * R.mul p.2 (t, q.2) :
        Matrix (Y × R.Reg) (Y × R.Reg) L.K) =
      ((1 : Matrix Y Y L.K) ⊗ₖ φ) * K * ((1 : Matrix Y Y L.K) ⊗ₖ ψ) := by
  ext ⟨y', v⟩ ⟨y, s⟩
  rw [mul_one_kron_apply]
  simp only [one_kron_mul_apply, hw, Matrix.of_apply]
  have hconj : ∀ t, φ * leftMulR (R.regAlgebra laws) (Pi.single t 1) * ψ =
      leftMulR (R.regAlgebra laws) (φ *ᵥ Pi.single t 1) := by
    intro t
    rw [R.leftMul_of_mul_eq laws hφ, Matrix.mul_assoc, hψ, Matrix.mul_one]
  have he : ∀ t, ∑ s', (∑ v₁, φ v v₁ * R.mul v₁ (t, s')) * ψ s' s =
      ∑ r, R.mul v (r, s) * φ r t := by
    intro t
    have := congrFun (congrFun (hconj t) v) s
    simp only [Matrix.mul_apply, leftMulR_single, regAlgebra] at this
    rw [this]
    simp only [leftMulR, Matrix.of_apply, Matrix.mulVec, dotProduct, Pi.single_apply,
      mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  calc ∑ t, (φ *ᵥ w y' y) t * R.mul v (t, s)
        = ∑ t, w y' y t * ∑ r, R.mul v (r, s) * φ r t := by
          simp only [Matrix.mulVec, dotProduct, Finset.sum_mul, Finset.mul_sum]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    _ = ∑ t, w y' y t * ∑ s', (∑ v₁, φ v v₁ * R.mul v₁ (t, s')) * ψ s' s := by
          simp only [he]
    _ = _ := by
          simp only [Finset.mul_sum, Finset.sum_mul]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun s' _ => ?_
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

/-- The operator of left-multiplication type conjugated by `I ⊗ α_h`. -/
theorem leftType_conj_slotAction (laws : R.Laws) (h : R.Perms)
    {K : Matrix (Y × R.Reg) (Y × R.Reg) L.K} (w : Y → Y → R.Reg → L.K)
    (hw : ∀ y' v y s, K (y', v) (y, s) = ∑ t, w y' y t * R.mul v (t, s)) :
    (Matrix.of fun p q => ∑ t, (R.slotAction h *ᵥ w p.1 q.1) t * R.mul p.2 (t, q.2) :
        Matrix (Y × R.Reg) (Y × R.Reg) L.K) =
      ((1 : Matrix Y Y L.K) ⊗ₖ R.slotAction h) * K * ((1 : Matrix Y Y L.K) ⊗ₖ R.slotAction h⁻¹) :=
  R.leftType_conj laws (R.slotAction_mul_eq laws h)
    (by rw [← laws.slotAction_mul, mul_inv_cancel, laws.slotAction_one]) w hw

/-- **The tensor rule at two lifts keeps the twist** (Section 14 in global coordinates): the
second branch passes the left word forward by `PF` and back by `PB`, and its list `φ` passes that word from the one
passage to the other (`PB^{-1} (1 ⊗ φ) PF = φ ⊗ 1`, as `wordPassageAt_twist`); if `X(1 ⊗ ·)` is twisted by `φ` and
`Z(1 ⊗ ·)` by `λ`, the tensor rule is twisted by `λ φ`. -/
theorem tensorConjAt_twistedBy (laws : R.Laws) (PF PB : RefPassage R.Reg Y L.K)
    (hL : PF.PassLeft (R.regAlgebra laws)) {lam φ ψ : Matrix R.Reg R.Reg L.K}
    (hφ : φ * R.mul = R.mul * (φ ⊗ₖ φ)) (hψ : φ * ψ = 1) (hψ' : ψ * φ = 1)
    (hrel : PB.cinv * ((1 : Matrix Y Y L.K) ⊗ₖ φ) * PF.c = φ ⊗ₖ (1 : Matrix Y Y L.K))
    {Z : Matrix (R.Reg × V) ((R.Reg × R.Reg) × Y) L.K} {X : Matrix (R.Reg × V') ((R.Reg × R.Reg) × Y') L.K}
    (hZ : R.TwistedBy laws lam (atUnit (R.regAlgebra laws) Z))
    (hX : R.TwistedBy laws φ (atUnit (R.regAlgebra laws) X)) :
    R.TwistedBy laws (lam * φ) (tensorConjAt (R.regAlgebra laws) PF PB Z X) := by
  intro x
  obtain ⟨K, ⟨w, hw⟩, hc⟩ := hL x
  set K' : Matrix (Y × R.Reg) (Y × R.Reg) L.K :=
    Matrix.of fun p q => ∑ t, (φ *ᵥ w p.1 q.1) t * R.mul p.2 (t, q.2) with hK'
  have hK'eq := R.leftType_conj laws hφ hψ w hw
  have hcK : PF.cinv * K = (leftMulR (R.regAlgebra laws) x ⊗ₖ (1 : Matrix Y Y L.K)) * PF.cinv := by
    calc PF.cinv * K = PF.cinv * (K * PF.c) * PF.cinv := by
          rw [Matrix.mul_assoc, Matrix.mul_assoc, PF.c_cinv, Matrix.mul_one]
      _ = _ := by rw [← hc, ← Matrix.mul_assoc, PF.cinv_c, Matrix.one_mul]
  have hrel1 : PB.cinv * ((1 : Matrix Y Y L.K) ⊗ₖ φ) = (φ ⊗ₖ (1 : Matrix Y Y L.K)) * PF.cinv := by
    calc PB.cinv * ((1 : Matrix Y Y L.K) ⊗ₖ φ)
          = PB.cinv * ((1 : Matrix Y Y L.K) ⊗ₖ φ) * PF.c * PF.cinv := by
            rw [Matrix.mul_assoc _ PF.c, PF.c_cinv, Matrix.mul_one]
      _ = _ := by rw [hrel]
  have hrel2 : PF.cinv * ((1 : Matrix Y Y L.K) ⊗ₖ ψ) = (ψ ⊗ₖ (1 : Matrix Y Y L.K)) * PB.cinv := by
    calc PF.cinv * ((1 : Matrix Y Y L.K) ⊗ₖ ψ)
          = (ψ ⊗ₖ (1 : Matrix Y Y L.K)) * ((φ ⊗ₖ (1 : Matrix Y Y L.K)) * PF.cinv) *
              ((1 : Matrix Y Y L.K) ⊗ₖ ψ) := by
            rw [← Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, hψ', Matrix.one_mul, Matrix.one_kronecker_one,
              Matrix.one_mul]
      _ = (ψ ⊗ₖ (1 : Matrix Y Y L.K)) * PB.cinv * (((1 : Matrix Y Y L.K) ⊗ₖ φ) *
              ((1 : Matrix Y Y L.K) ⊗ₖ ψ)) := by
            rw [← hrel1]
            simp only [Matrix.mul_assoc]
      _ = _ := by
            rw [← Matrix.mul_kronecker_mul, hψ, Matrix.one_mul, Matrix.one_kronecker_one, Matrix.mul_one]
  have hcK' : PB.cinv * K' = (leftMulR (R.regAlgebra laws) (φ *ᵥ x) ⊗ₖ (1 : Matrix Y Y L.K)) * PB.cinv := by
    have hφx : φ * leftMulR (R.regAlgebra laws) x * ψ = leftMulR (R.regAlgebra laws) (φ *ᵥ x) := by
      rw [R.leftMul_of_mul_eq laws hφ, Matrix.mul_assoc, hψ, Matrix.mul_one]
    rw [hK', hK'eq]
    calc PB.cinv * (((1 : Matrix Y Y L.K) ⊗ₖ φ) * K * ((1 : Matrix Y Y L.K) ⊗ₖ ψ))
        = PB.cinv * ((1 : Matrix Y Y L.K) ⊗ₖ φ) * K * ((1 : Matrix Y Y L.K) ⊗ₖ ψ) := by
          simp only [Matrix.mul_assoc]
      _ = (φ ⊗ₖ (1 : Matrix Y Y L.K)) * (PF.cinv * K) * ((1 : Matrix Y Y L.K) ⊗ₖ ψ) := by
          rw [hrel1]
          simp only [Matrix.mul_assoc]
      _ = (φ ⊗ₖ (1 : Matrix Y Y L.K)) * (leftMulR (R.regAlgebra laws) x ⊗ₖ (1 : Matrix Y Y L.K)) *
            (PF.cinv * ((1 : Matrix Y Y L.K) ⊗ₖ ψ)) := by
          rw [hcK]
          simp only [Matrix.mul_assoc]
      _ = (φ ⊗ₖ (1 : Matrix Y Y L.K)) * (leftMulR (R.regAlgebra laws) x ⊗ₖ (1 : Matrix Y Y L.K)) *
            ((ψ ⊗ₖ (1 : Matrix Y Y L.K)) * PB.cinv) := by rw [hrel2]
      _ = ((φ * leftMulR (R.regAlgebra laws) x * ψ) ⊗ₖ (1 : Matrix Y Y L.K)) * PB.cinv := by
          rw [← Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul,
            Matrix.one_mul]
      _ = _ := by rw [hφx]
  rw [tensorConjAt_eq, Matrix.mul_assoc, R.passFirst_mul_kron PF _ K hc, ← Matrix.mul_assoc,
    Matrix.mul_assoc (onFirst _ V'), R.onSecond_kronFirst_twistedBy hX w hw, ← Matrix.mul_assoc,
    R.onFirst_mul_kronFirst, Matrix.mul_assoc _ PB.cinv, hcK', ← Matrix.mul_assoc, hZ,
    Matrix.mulVec_mulVec, Matrix.mul_assoc _ (atUnit _ Z), R.onFirst_kron_mul]
  simp only [Matrix.mul_assoc]

/-- **The tensor rule keeps the twist** (Lemma 13.27 rule 2: the second branch passes the input word
of the first map by its passage, which keeps the list): if `X(1 ⊗ ·)` is twisted by `α_h` and
`Z(1 ⊗ ·)` by `α_g`, the tensor rule is twisted by `α_{g h}`. -/
theorem tensorConj_twisted (laws : R.Laws) (P : RefPassage R.Reg Y L.K)
    (hL : P.PassLeft (R.regAlgebra laws)) (hP : R.SlotNatural P) {g h : R.Perms}
    {Z : Matrix (R.Reg × V) ((R.Reg × R.Reg) × Y) L.K} {X : Matrix (R.Reg × V') ((R.Reg × R.Reg) × Y') L.K}
    (hZ : R.Twisted laws g (atUnit (R.regAlgebra laws) Z))
    (hX : R.Twisted laws h (atUnit (R.regAlgebra laws) X)) :
    R.Twisted laws (g * h) (tensorConj (R.regAlgebra laws) P Z X) := by
  have hrel : P.cinv * ((1 : Matrix Y Y L.K) ⊗ₖ R.slotAction h) * P.c = R.slotAction h ⊗ₖ (1 : Matrix Y Y L.K) := by
    rw [Matrix.mul_assoc, ← hP h, ← Matrix.mul_assoc, P.cinv_c, Matrix.one_mul]
  have key := R.tensorConjAt_twistedBy laws P P hL (R.slotAction_mul_eq laws h)
    (by rw [← laws.slotAction_mul, mul_inv_cancel, laws.slotAction_one])
    (by rw [← laws.slotAction_mul, inv_mul_cancel, laws.slotAction_one]) hrel hZ hX
  rw [twisted_iff_twistedBy, laws.slotAction_mul]
  exact key

/-- Reindexing the letter coordinates keeps the twist. -/
theorem TwistedBy.submatrix {laws : R.Laws} {φ : Matrix R.Reg R.Reg L.K} {Y₂ V₂ : Type} [Fintype Y₂]
    [DecidableEq Y₂] [Fintype V₂] [DecidableEq V₂] {U : Matrix (R.Reg × V) (R.Reg × Y) L.K}
    (hU : R.TwistedBy laws φ U) (eV : V₂ ≃ V) (eY : Y₂ ≃ Y) :
    R.TwistedBy laws φ (U.submatrix (Equiv.prodCongr (Equiv.refl _) eV) (Equiv.prodCongr (Equiv.refl _) eY)) := by
  intro x
  ext ⟨i, v⟩ ⟨b, y⟩
  have h := congrFun (congrFun (hU x) (i, eV v)) (b, eY y)
  rw [mul_kron_one_apply', kron_one_mul_apply''] at h
  rw [mul_kron_one_apply', kron_one_mul_apply'']
  simpa using h

/-- Reindexing the letter coordinates keeps the twist. -/
theorem Twisted.submatrix {laws : R.Laws} {g : R.Perms} {Y₂ V₂ : Type} [Fintype Y₂] [DecidableEq Y₂]
    [Fintype V₂] [DecidableEq V₂] {U : Matrix (R.Reg × V) (R.Reg × Y) L.K}
    (hU : R.Twisted laws g U) (eV : V₂ ≃ V) (eY : Y₂ ≃ Y) :
    R.Twisted laws g (U.submatrix (Equiv.prodCongr (Equiv.refl _) eV) (Equiv.prodCongr (Equiv.refl _) eY)) :=
  TwistedBy.submatrix hU eV eY

end Tensor

/-! ## The twist of every node -/

section Nodes

variable {Y V W : Type} [Fintype Y] [DecidableEq Y] [Fintype V] [DecidableEq V]
  [Fintype W] [DecidableEq W]

variable {R}

/-- A map commuting with left multiplication is twisted by the identity matrix. -/
theorem twistedBy_one {laws : R.Laws} {U : Matrix (R.Reg × V) (R.Reg × Y) L.K}
    (hU : ∀ x, U * (leftMulR (R.regAlgebra laws) x ⊗ₖ (1 : Matrix Y Y L.K)) =
      (leftMulR (R.regAlgebra laws) x ⊗ₖ (1 : Matrix V V L.K)) * U) : R.TwistedBy laws 1 U := by
  intro x
  rw [Matrix.one_mulVec]
  exact hU x

/-- A map commuting with left multiplication is twisted by the identity. -/
theorem twisted_one {laws : R.Laws} {U : Matrix (R.Reg × V) (R.Reg × Y) L.K}
    (hU : ∀ x, U * (leftMulR (R.regAlgebra laws) x ⊗ₖ (1 : Matrix Y Y L.K)) =
      (leftMulR (R.regAlgebra laws) x ⊗ₖ (1 : Matrix V V L.K)) * U) : R.Twisted laws 1 U := by
  rw [twisted_iff_twistedBy, laws.slotAction_one]
  exact twistedBy_one hU

/-- Twists multiply along composition. -/
theorem TwistedBy.mul {laws : R.Laws} {φ ψ : Matrix R.Reg R.Reg L.K} {U : Matrix (R.Reg × W) (R.Reg × V) L.K}
    {U' : Matrix (R.Reg × V) (R.Reg × Y) L.K} (hU : R.TwistedBy laws φ U) (hU' : R.TwistedBy laws ψ U') :
    R.TwistedBy laws (φ * ψ) (U * U') := by
  intro x
  rw [Matrix.mul_assoc, hU' x, ← Matrix.mul_assoc, hU, Matrix.mul_assoc, Matrix.mulVec_mulVec]

/-- Twists multiply along composition. -/
theorem Twisted.mul {laws : R.Laws} {g h : R.Perms} {U : Matrix (R.Reg × W) (R.Reg × V) L.K}
    {U' : Matrix (R.Reg × V) (R.Reg × Y) L.K} (hU : R.Twisted laws g U) (hU' : R.Twisted laws h U') :
    R.Twisted laws (g * h) (U * U') := by
  rw [twisted_iff_twistedBy, laws.slotAction_mul]
  exact TwistedBy.mul hU hU'

/-- The identity is twisted by the identity. -/
theorem twisted_one_one (laws : R.Laws) : R.Twisted laws 1 (1 : Matrix (R.Reg × Y) (R.Reg × Y) L.K) :=
  twisted_one fun x => by rw [Matrix.mul_one, Matrix.one_mul]

/-- **The readers are bimodule maps**: they commute with left multiplication (`reader_left`). -/
theorem reader_twisted (laws : R.Laws) (a : Fin R.letters) (i : Fin (R.readerCount a)) :
    R.Twisted laws 1 (R.reader a i) := by
  refine twisted_one fun x => ?_
  ext ⟨p, y'⟩ ⟨b, y⟩
  rw [mul_kron_one_apply', kron_one_mul_apply'']
  have hl := fun a₀ => laws.reader_left a i (p, y') a₀ b y
  simp only [leftMulR, regAlgebra, Matrix.of_apply]
  calc ∑ t, R.reader a i (p, y') (t, y) * ∑ c, R.mul t (c, b) * x c
        = ∑ c, x c * ∑ t, R.reader a i (p, y') (t, y) * R.mul t (c, b) := by
          simp only [Finset.mul_sum]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    _ = ∑ c, x c * ∑ s, ∑ y₁, R.mul p (c, s) * (if y₁ = y' then 1 else 0) *
          R.reader a i (s, y₁) (b, y) := by simp only [hl]
    _ = _ := by
          simp only [mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq',
            Finset.mem_univ, ite_true, Finset.mul_sum, Finset.sum_mul]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

/-- The word readers are twisted by the slot actions. -/
theorem wordReader_twisted (laws : R.Laws) (a : Fin R.letters) (i : Fin (R.readerCount a)) :
    R.Twisted laws 1 (R.wordReader a i) :=
  (R.reader_twisted laws a i).submatrix _ _

omit [Fintype V] [DecidableEq V] [Fintype Y] [DecidableEq Y] in
/-- The left extension of zero is zero. -/
theorem leftExtend_zero (laws : R.Laws) :
    leftExtend (R.regAlgebra laws) (0 : Matrix (R.Reg × V) (R.Reg × Y) L.K) = 0 := by
  ext p q
  simp [leftExtend]

/-- **A resolved extension at a twisted node vanishes when the list differs from the twist** (Lemma 13.27). -/
theorem resolve_conj_leftExtend_eq_zero {laws : R.Laws} {B : Matrix R.Reg R.Reg L.K} (hB : B * R.adj B = 1)
    {j k : R.Perms} {U : Matrix (R.Reg × V) (R.Reg × Y) L.K} (hU : R.TwistedBy laws (R.slotAction j * B) U)
    (hjk : j ≠ k) :
    Expr.resolve (R.conjResolution B k) (leftExtend (R.regAlgebra laws) U) = 0 := by
  have hM := leftLinear_resolve (leftLinear_leftExtend laws U) (R.conjResolution_leftE laws B k)
  rw [eq_leftExtend_atUnit laws hM, R.atUnit_resolve_twistedBy hB hU]
  simp only [hjk, ↓reduceIte]
  exact R.leftExtend_zero laws

end Nodes

/-! ## Word passages intertwine the slot permutations -/

section Words

variable {n : ℕ} {dim : Fin n → ℕ}

/-- If a matrix `A` on the register commutes with every letter cable `c a`, it commutes with the
    word cable of every word. -/
theorem wordC_slot (c : ∀ a, Matrix (Fin (dim a) × R.Reg) (R.Reg × Fin (dim a)) L.K)
    (A : Matrix R.Reg R.Reg L.K)
    (hc : ∀ a y' v u y, ∑ t, c a (y', v) (t, y) * A t u = ∑ t, A v t * c a (y', t) (u, y)) :
    ∀ (w : List (Fin n)) (y' : WordIdx dim w) (v u : R.Reg) (y : WordIdx dim w),
      ∑ t, wordC c w (y', v) (t, y) * A t u = ∑ t, A v t * wordC c w (y', t) (u, y)
  | [], y', v, u, y => by
      simp [wordC]
  | a :: w, ⟨ya, yw⟩, v, u, ⟨za, zw⟩ => by
      change ∑ t, (∑ s, c a (ya, s) (t, za) * wordC c w (yw, v) (s, zw)) * A t u =
        ∑ t, A v t * ∑ s, c a (ya, s) (u, za) * wordC c w (yw, t) (s, zw)
      calc ∑ t, (∑ s, c a (ya, s) (t, za) * wordC c w (yw, v) (s, zw)) * A t u
            = ∑ s, wordC c w (yw, v) (s, zw) * ∑ t, c a (ya, s) (t, za) * A t u := by
              simp only [Finset.sum_mul, Finset.mul_sum]
              rw [Finset.sum_comm]
              exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
        _ = ∑ s, wordC c w (yw, v) (s, zw) * ∑ r, A s r * c a (ya, r) (u, za) := by
              simp only [hc]
        _ = ∑ r, c a (ya, r) (u, za) * ∑ s, wordC c w (yw, v) (s, zw) * A s r := by
              simp only [Finset.mul_sum]
              rw [Finset.sum_comm]
              exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
        _ = ∑ r, c a (ya, r) (u, za) * ∑ t, A v t * wordC c w (yw, t) (r, zw) := by
              simp only [wordC_slot c A hc w yw v]
        _ = _ := by
              simp only [Finset.mul_sum]
              rw [Finset.sum_comm]
              exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

/-- **The passage through a word intertwines the slot permutations** (Lemma 13.27, from
`passage_slotAction` letter by letter). -/
theorem slotNatural_wordPassage (laws : R.Laws) (w : List (Fin R.letters)) :
    R.SlotNatural (wordPassage (R.refPassage laws) w) := by
  intro g
  ext ⟨y', v⟩ ⟨u, y⟩
  rw [mul_kron_one_apply', one_kron_mul_apply, wordPassage_c]
  exact wordC_slot R (fun a => (R.refPassage laws a).c) (R.slotAction g)
    (fun a y' v u y => laws.passage_slotAction a g y' v u y) w y' v u y

end Words

/-! ## Consistent labels -/

/-- **Natural coupons** (for Lemma 15.23): the completion of the coupon
read at the unit, `c_V^{-1} (f ⊗ I) c_Y`, commutes with left multiplication; equivalently `I ⊗ f`
is a bimodule map. -/
def NaturalCoupon (laws : R.Laws) (k : Fin R.signature.coupons) : Prop :=
  ∀ x, conjugate (wordPassage (R.refPassage laws) (R.signature.input k))
      (wordPassage (R.refPassage laws) (R.signature.output k)) (R.signatureMat k) *
      (leftMulR (R.regAlgebra laws) x ⊗ₖ
        (1 : Matrix (WordIdx R.letterDim (R.signature.input k)) (WordIdx R.letterDim (R.signature.input k)) L.K)) =
    (leftMulR (R.regAlgebra laws) x ⊗ₖ
        (1 : Matrix (WordIdx R.letterDim (R.signature.output k)) (WordIdx R.letterDim (R.signature.output k)) L.K)) *
      conjugate (wordPassage (R.refPassage laws) (R.signature.input k))
        (wordPassage (R.refPassage laws) (R.signature.output k)) (R.signatureMat k)

/-- **The derived list of every edge** (Lemma 14.34): the label of a coupon that is not natural
(an occurrence), `1` at a natural coupon, an identity and a reader, the product of the lists of
the two arms at a composition (`top g · top f` for `f ; g`) and at a tensor product
(`top f · top g` for `f ⊗ g`). -/
def derivedList (laws : R.Laws) : ∀ {u v : List (Fin R.letters)} (e : Expr R.signature u v),
    Expr.Labels R.Perms R.readerCount e → R.Perms
  | _, _, .coupon k, g => by
      classical
      exact if R.NaturalCoupon laws k then 1 else g
  | _, _, .id _, _ => 1
  | _, _, .read _, _ => 1
  | _, _, .comp f g, ℓ => derivedList laws g ℓ.2.2 * derivedList laws f ℓ.2.1
  | _, _, .tensor f g, ℓ => derivedList laws f ℓ.2.1 * derivedList laws g ℓ.2.2

/-- **Consistent labels below the root** (Lemma 13.27; Section 14): a natural coupon,
an identity and a reader carry the list `1`, a composition `f; g` carries `top g · top f` and a
tensor product `f ⊗ g` carries `top f · top g`. The labels of the other coupons are free. -/
def ConsistentNode (laws : R.Laws) : ∀ {u v : List (Fin R.letters)} (e : Expr R.signature u v),
    Expr.Labels R.Perms R.readerCount e → Prop
  | _, _, .coupon k, g => R.NaturalCoupon laws k → g = 1
  | _, _, .id _, g => g = 1
  | _, _, .read _, ℓ => ℓ.1 = 1
  | _, _, .comp f g, ℓ => ConsistentNode laws f ℓ.2.1 ∧ ConsistentNode laws g ℓ.2.2 ∧
      ℓ.1 = R.topLabel g ℓ.2.2 * R.topLabel f ℓ.2.1
  | _, _, .tensor f g, ℓ => ConsistentNode laws f ℓ.2.1 ∧ ConsistentNode laws g ℓ.2.2 ∧
      ℓ.1 = R.topLabel f ℓ.2.1 * R.topLabel g ℓ.2.2

/-- **Consistent labels** (Section 14: `σ = π_1^*` at the root): consistent below the
root, and the root carries `1`. -/
def Consistent (laws : R.Laws) (e : Expr R.signature [] []) (ℓ : Expr.Labels R.Perms R.readerCount e) :
    Prop :=
  R.ConsistentNode laws e ℓ ∧ R.topLabel e ℓ = 1

/-! ## Consistent labels of the terms with lifts -/

section Lifted

variable {n : ℕ} {S : CouponSignature n} {H : Type} [Group H]

/-- **A natural coupon at a lift** (Section 14): its completion read at the unit is twisted by the twist of its
node alone, `c_V^{-1}(f ⊗ I) c_Y (L_x ⊗ I) = (L_{B_t x} ⊗ I) c_V^{-1}(f ⊗ I) c_Y`. -/
def LiftNatural (laws : R.Laws) (dim : Fin n → ℕ) (σ : Fin n → H) (P : H → ∀ a, RefPassage R.Reg (Fin (dim a)) L.K)
    (mat : ∀ k, Matrix (WordIdx dim (S.output k)) (WordIdx dim (S.input k)) L.K)
    (B : H → Matrix R.Reg R.Reg L.K) (ρ : H) (k : Fin S.coupons) : Prop :=
  R.TwistedBy laws (B (nodeTwist σ (S.input k) (S.output k) ρ))
    (conjugate (wordPassageAt σ P (S.input k) (leftLift σ (S.input k) ρ))
      (wordPassageAt σ P (S.output k) (leftLift σ (S.output k) ρ)) (mat k))

/-- **Consistent labels of a term with lifts** (Lemma 13.27 in the labelled frame, and Section 14):
the stored lists `α_g B_t` compose in `G ⋊ H`. A natural coupon, an identity and a reader carry `1`; a
composite `f ; g` carries `top g · act t_g (top f)` and a tensor product `f ⊗ g` carries `top f · act t_f (top g)`,
`t_g`, `t_f` the twists of the arms; the labels of the other coupons are free. -/
def LiftConsistentNode (laws : R.Laws) (dim : Fin n → ℕ) (σ : Fin n → H)
    (P : H → ∀ a, RefPassage R.Reg (Fin (dim a)) L.K)
    (mat : ∀ k, Matrix (WordIdx dim (S.output k)) (WordIdx dim (S.input k)) L.K)
    (B : H → Matrix R.Reg R.Reg L.K) (act : H → R.Perms → R.Perms) (readers : Fin n → ℕ) :
    H → ∀ {u v : List (Fin n)} (e : Expr S u v), Expr.Labels R.Perms readers e → Prop
  | ρ, _, _, .coupon k, g => R.LiftNatural laws dim σ P mat B ρ k → g = 1
  | _, _, _, .id _, g => g = 1
  | _, _, _, .read _, ℓ => ℓ.1 = 1
  | ρ, _, _, .comp (v := v) (w := w) f g, ℓ =>
      LiftConsistentNode laws dim σ P mat B act readers ρ f ℓ.2.1 ∧
        LiftConsistentNode laws dim σ P mat B act readers ρ g ℓ.2.2 ∧
        ℓ.1 = Expr.top g ℓ.2.2 * act (nodeTwist σ v w ρ) (Expr.top f ℓ.2.1)
  | ρ, _, _, .tensor (u := u) (v := v) (v' := v') f g, ℓ =>
      LiftConsistentNode laws dim σ P mat B act readers (leftLift σ v' ρ) f ℓ.2.1 ∧
        LiftConsistentNode laws dim σ P mat B act readers ρ g ℓ.2.2 ∧
        ℓ.1 = Expr.top f ℓ.2.1 * act (nodeTwist σ u v (leftLift σ v' ρ)) (Expr.top g ℓ.2.2)

/-- **The stored lists compose in the semidirect product** (Section 14):
`(α_g B_t)(α_g' B_t') = α_(g · act t g') B_(t t')`. -/
theorem slotAction_mul_twist_mul (laws : R.Laws) {B : H → Matrix R.Reg R.Reg L.K} {act : H → R.Perms → R.Perms}
    (hBmul : ∀ t t', B (t * t') = B t * B t') (hact : ∀ t g, B t * R.slotAction g = R.slotAction (act t g) * B t)
    (g g' : R.Perms) (t t' : H) :
    R.slotAction g * B t * (R.slotAction g' * B t') = R.slotAction (g * act t g') * B (t * t') := by
  calc R.slotAction g * B t * (R.slotAction g' * B t')
      = R.slotAction g * (B t * R.slotAction g') * B t' := by simp only [Matrix.mul_assoc]
    _ = R.slotAction g * (R.slotAction (act t g') * B t) * B t' := by rw [hact]
    _ = R.slotAction g * R.slotAction (act t g') * (B t * B t') := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [← laws.slotAction_mul, ← hBmul]

/-- Products of multiplicative matrices on `R` are multiplicative. -/
theorem mulHom_mul {φ ψ : Matrix R.Reg R.Reg L.K} (hφ : φ * R.mul = R.mul * (φ ⊗ₖ φ))
    (hψ : ψ * R.mul = R.mul * (ψ ⊗ₖ ψ)) : (φ * ψ) * R.mul = R.mul * ((φ * ψ) ⊗ₖ (φ * ψ)) := by
  rw [Matrix.mul_assoc, hψ, ← Matrix.mul_assoc, hφ, Matrix.mul_assoc, ← Matrix.mul_kronecker_mul]

/-- Every term with lifts is a resolution at its root label and the twist of its node. -/
theorem liftTerm_eq_resolve (laws : R.Laws) (dim : Fin n → ℕ) (σ : Fin n → H)
    (P : H → ∀ a, RefPassage R.Reg (Fin (dim a)) L.K)
    (mat : ∀ k, Matrix (WordIdx dim (S.output k)) (WordIdx dim (S.input k)) L.K)
    (B : H → Matrix R.Reg R.Reg L.K) (readers : Fin n → ℕ)
    (Θ : H → ∀ a, Fin (readers a) → Matrix (R.Reg × WordIdx dim [a]) (R.Reg × WordIdx dim [a]) L.K)
    (ρ : H) {u v : List (Fin n)} (e : Expr S u v) (ℓ : Expr.Labels R.Perms readers e) :
    ∃ M, Expr.liftTerm (R.regAlgebra laws) dim σ P mat (fun t g => R.conjResolution (B t) g) readers Θ ρ e ℓ =
      Expr.resolve (R.conjResolution (B (nodeTwist σ u v ρ)) (Expr.top e ℓ)) M := by
  cases e <;> exact ⟨_, rfl⟩

/-- **The stored list of a composite** (Section 14): the product of the values at the unit of the maps
of a composite with lifts is twisted by `α_(top g · act t_g (top f)) B_t`, `t_g` the twist of the second map and `t`
that of the composite. -/
theorem liftComp_twistedBy (laws : R.Laws) (dim : Fin n → ℕ) (σ : Fin n → H)
    (P : H → ∀ a, RefPassage R.Reg (Fin (dim a)) L.K)
    (mat : ∀ k, Matrix (WordIdx dim (S.output k)) (WordIdx dim (S.input k)) L.K)
    (B : H → Matrix R.Reg R.Reg L.K) (act : H → R.Perms → R.Perms) (readers : Fin n → ℕ)
    (Θ : H → ∀ a, Fin (readers a) → Matrix (R.Reg × WordIdx dim [a]) (R.Reg × WordIdx dim [a]) L.K)
    (hBmul : ∀ t t', B (t * t') = B t * B t') (hBm : ∀ t, B t * R.mul = R.mul * (B t ⊗ₖ B t))
    (hact : ∀ t g, B t * R.slotAction g = R.slotAction (act t g) * B t) (ρ : H) {u v w : List (Fin n)}
    (f : Expr S u v) (g : Expr S v w) (ℓf : Expr.Labels R.Perms readers f) (ℓg : Expr.Labels R.Perms readers g) :
    R.TwistedBy laws (R.slotAction (Expr.top g ℓg * act (nodeTwist σ v w ρ) (Expr.top f ℓf)) *
        B (nodeTwist σ u w ρ))
      (atUnit (R.regAlgebra laws)
          (Expr.liftTerm (R.regAlgebra laws) dim σ P mat (fun t g => R.conjResolution (B t) g) readers Θ ρ g ℓg) *
        atUnit (R.regAlgebra laws)
          (Expr.liftTerm (R.regAlgebra laws) dim σ P mat (fun t g => R.conjResolution (B t) g) readers Θ ρ f ℓf)) := by
  have hgf := TwistedBy.mul (R.liftTerm_twistedBy laws dim σ P mat B hBm readers Θ ρ g ℓg)
    (R.liftTerm_twistedBy laws dim σ P mat B hBm readers Θ ρ f ℓf)
  rwa [R.slotAction_mul_twist_mul laws hBmul hact, ← nodeTwist_comp] at hgf

/-- **The stored list of a tensor product** (Section 14): the tensor rule of the values at the
unit of the two maps, the left word passed at its two lifts, is twisted by `α_(top f · act t_f (top g)) B_t`, `t_f`
the twist of the first map and `t` that of the tensor product. -/
theorem liftTensor_twistedBy (laws : R.Laws) (dim : Fin n → ℕ) (σ : Fin n → H)
    (P : H → ∀ a, RefPassage R.Reg (Fin (dim a)) L.K)
    (mat : ∀ k, Matrix (WordIdx dim (S.output k)) (WordIdx dim (S.input k)) L.K)
    (B : H → Matrix R.Reg R.Reg L.K) (act : H → R.Perms → R.Perms) (readers : Fin n → ℕ)
    (Θ : H → ∀ a, Fin (readers a) → Matrix (R.Reg × WordIdx dim [a]) (R.Reg × WordIdx dim [a]) L.K)
    (hBmul : ∀ t t', B (t * t') = B t * B t') (hBu : ∀ t, B t * R.adj (B t) = 1)
    (hBm : ∀ t, B t * R.mul = R.mul * (B t ⊗ₖ B t))
    (hact : ∀ t g, B t * R.slotAction g = R.slotAction (act t g) * B t)
    (hPL : ∀ l a, (P l a).PassLeft (R.regAlgebra laws))
    (hrel : ∀ (w : List (Fin n)) (b d : H) (g : R.Perms),
      (wordPassageAt σ P w d).cinv * ((1 : Matrix (WordIdx dim w) (WordIdx dim w) L.K) ⊗ₖ
        (R.slotAction g * B (d⁻¹ * b))) * (wordPassageAt σ P w b).c =
        (R.slotAction g * B (d⁻¹ * b)) ⊗ₖ (1 : Matrix (WordIdx dim w) (WordIdx dim w) L.K))
    (ρ : H) {u v u' v' : List (Fin n)} (f : Expr S u v) (g : Expr S u' v') (ℓf : Expr.Labels R.Perms readers f)
    (ℓg : Expr.Labels R.Perms readers g) :
    R.TwistedBy laws (R.slotAction (Expr.top f ℓf * act (nodeTwist σ u v (leftLift σ v' ρ)) (Expr.top g ℓg)) *
        B (nodeTwist σ (u ++ u') (v ++ v') ρ))
      ((tensorConjAt (R.regAlgebra laws) (wordPassageAt σ P u (leftLift σ (u ++ u') ρ))
          (wordPassageAt σ P u (leftLift σ u (leftLift σ v' ρ)))
          (Expr.liftTerm (R.regAlgebra laws) dim σ P mat (fun t g => R.conjResolution (B t) g) readers Θ
            (leftLift σ v' ρ) f ℓf)
          (Expr.liftTerm (R.regAlgebra laws) dim σ P mat (fun t g => R.conjResolution (B t) g) readers Θ ρ g
            ℓg)).submatrix
        (Equiv.prodCongr (Equiv.refl _) (appendEquiv dim v v'))
        (Equiv.prodCongr (Equiv.refl _) (appendEquiv dim u u'))) := by
  have hBu' : R.adj (B (nodeTwist σ u' v' ρ)) * B (nodeTwist σ u' v' ρ) = 1 := mul_eq_one_comm.mp (hBu _)
  have hrelg := hrel u (leftLift σ (u ++ u') ρ) (leftLift σ u (leftLift σ v' ρ)) (Expr.top g ℓg)
  rw [arm_twist] at hrelg
  have hT := R.tensorConjAt_twistedBy laws _ _ (passLeft_wordPassageAt σ _ P hPL _ _)
    (ψ := R.adj (B (nodeTwist σ u' v' ρ)) * R.slotAction (Expr.top g ℓg)⁻¹)
    (R.mulHom_mul (R.slotAction_mul_eq laws _) (hBm _))
    (by
      rw [Matrix.mul_assoc, ← Matrix.mul_assoc (B _), hBu, Matrix.one_mul, ← laws.slotAction_mul,
        mul_inv_cancel, laws.slotAction_one])
    (by
      rw [Matrix.mul_assoc, ← Matrix.mul_assoc (R.slotAction _), ← laws.slotAction_mul, inv_mul_cancel,
        laws.slotAction_one, Matrix.one_mul, hBu'])
    hrelg (R.liftTerm_twistedBy laws dim σ P mat B hBm readers Θ (leftLift σ v' ρ) f ℓf)
    (R.liftTerm_twistedBy laws dim σ P mat B hBm readers Θ ρ g ℓg)
  have hT' := hT.submatrix (appendEquiv dim v v') (appendEquiv dim u u')
  rwa [R.slotAction_mul_twist_mul laws hBmul hact, ← nodeTwist_tensor] at hT'

/-- **A term with lifts vanishes off the consistent labels** (Lemma 13.27 at every node, in the labelled
frame of Section 14): when the twists form a unitary multiplicative representation moving the slot
action by `act`, the passages of the letters satisfy the product law at every lift, the list of a twisted arm passes
every word from one lift to the other (`wordPassageAt_twist`), and the readers commute with left multiplication. -/
theorem liftTerm_eq_zero_of_not_consistentNode (laws : R.Laws) (dim : Fin n → ℕ) (σ : Fin n → H)
    (P : H → ∀ a, RefPassage R.Reg (Fin (dim a)) L.K)
    (mat : ∀ k, Matrix (WordIdx dim (S.output k)) (WordIdx dim (S.input k)) L.K)
    (B : H → Matrix R.Reg R.Reg L.K) (act : H → R.Perms → R.Perms) (readers : Fin n → ℕ)
    (Θ : H → ∀ a, Fin (readers a) → Matrix (R.Reg × WordIdx dim [a]) (R.Reg × WordIdx dim [a]) L.K)
    (hB1 : B 1 = 1) (hBmul : ∀ t t', B (t * t') = B t * B t') (hBu : ∀ t, B t * R.adj (B t) = 1)
    (hBm : ∀ t, B t * R.mul = R.mul * (B t ⊗ₖ B t))
    (hact : ∀ t g, B t * R.slotAction g = R.slotAction (act t g) * B t)
    (hPL : ∀ l a, (P l a).PassLeft (R.regAlgebra laws))
    (hrel : ∀ (w : List (Fin n)) (b d : H) (g : R.Perms),
      (wordPassageAt σ P w d).cinv * ((1 : Matrix (WordIdx dim w) (WordIdx dim w) L.K) ⊗ₖ
        (R.slotAction g * B (d⁻¹ * b))) * (wordPassageAt σ P w b).c =
        (R.slotAction g * B (d⁻¹ * b)) ⊗ₖ (1 : Matrix (WordIdx dim w) (WordIdx dim w) L.K))
    (hΘ : ∀ l a i, R.TwistedBy laws 1 (Θ l a i)) :
    ∀ (ρ : H) {u v : List (Fin n)} (e : Expr S u v) (ℓ : Expr.Labels R.Perms readers e),
      ¬ R.LiftConsistentNode laws dim σ P mat B act readers ρ e ℓ →
        Expr.liftTerm (R.regAlgebra laws) dim σ P mat (fun t g => R.conjResolution (B t) g) readers Θ ρ e ℓ = 0
  | ρ, _, _, .coupon k, g, h => by
      simp only [LiftConsistentNode, not_imp] at h
      exact R.resolve_conj_leftExtend_eq_zero (hBu _) (j := 1)
        (by rw [laws.slotAction_one, Matrix.one_mul]; exact h.1) (Ne.symm h.2)
  | ρ, _, _, .id w, g, h => by
      change Expr.resolve (R.conjResolution (B (nodeTwist σ w w ρ)) g) (leftExtend (R.regAlgebra laws)
        (conjugate (wordPassageAt σ P w (leftLift σ w ρ)) (wordPassageAt σ P w (leftLift σ w ρ)) 1)) = 0
      rw [conjugate_one, nodeTwist_self, hB1]
      exact R.resolve_conj_leftExtend_eq_zero (B := 1) (by rw [R.adj_one_reg, Matrix.mul_one]) (j := 1)
        (by
          rw [laws.slotAction_one, Matrix.one_mul]
          exact twistedBy_one fun x => by rw [Matrix.mul_one, Matrix.one_mul]) (Ne.symm h)
  | ρ, _, _, .read a, ℓ, h => by
      change Expr.resolve (R.conjResolution (B (nodeTwist σ [a] [a] ρ)) ℓ.1)
        (leftExtend (R.regAlgebra laws) (Θ (leftLift σ [a] ρ) a ℓ.2)) = 0
      rw [nodeTwist_self, hB1]
      exact R.resolve_conj_leftExtend_eq_zero (B := 1) (by rw [R.adj_one_reg, Matrix.mul_one]) (j := 1)
        (by rw [laws.slotAction_one, Matrix.one_mul]; exact hΘ _ a ℓ.2) (Ne.symm h)
  | ρ, _, _, .comp (u := u) (v := v) (w := w) f g, ℓ, h => by
      change Expr.resolve (R.conjResolution (B (nodeTwist σ u w ρ)) ℓ.1) (compNode (R.regAlgebra laws)
        (Expr.liftTerm (R.regAlgebra laws) dim σ P mat (fun t g => R.conjResolution (B t) g) readers Θ ρ g ℓ.2.2)
        (Expr.liftTerm (R.regAlgebra laws) dim σ P mat (fun t g => R.conjResolution (B t) g) readers Θ ρ f
          ℓ.2.1)) = 0
      by_cases hf : R.LiftConsistentNode laws dim σ P mat B act readers ρ f ℓ.2.1
      · by_cases hg : R.LiftConsistentNode laws dim σ P mat B act readers ρ g ℓ.2.2
        · have hk : ℓ.1 ≠ Expr.top g ℓ.2.2 * act (nodeTwist σ v w ρ) (Expr.top f ℓ.2.1) :=
            fun hk => h ⟨hf, hg, hk⟩
          rw [R.compNode_liftTerm_eq laws dim σ P mat B readers Θ ρ g ℓ.2.2 f ℓ.2.1]
          exact R.resolve_conj_leftExtend_eq_zero (hBu _)
            (R.liftComp_twistedBy laws dim σ P mat B act readers Θ hBmul hBm hact ρ f g ℓ.2.1 ℓ.2.2) (Ne.symm hk)
        · rw [liftTerm_eq_zero_of_not_consistentNode laws dim σ P mat B act readers Θ hB1 hBmul hBu hBm hact
            hPL hrel hΘ ρ g ℓ.2.2 hg]
          ext p q
          simp [Expr.resolve, compNode, Matrix.mul_apply]
      · rw [liftTerm_eq_zero_of_not_consistentNode laws dim σ P mat B act readers Θ hB1 hBmul hBu hBm hact
          hPL hrel hΘ ρ f ℓ.2.1 hf]
        ext p q
        simp [Expr.resolve, compNode, Matrix.mul_apply]
  | ρ, _, _, .tensor (u := u) (v := v) (u' := u') (v' := v') f g, ℓ, h => by
      change Expr.resolve (R.conjResolution (B (nodeTwist σ (u ++ u') (v ++ v') ρ)) ℓ.1)
        ((tensorNodeAt (R.regAlgebra laws) (wordPassageAt σ P u (leftLift σ (u ++ u') ρ))
            (wordPassageAt σ P u (leftLift σ u (leftLift σ v' ρ)))
            (Expr.liftTerm (R.regAlgebra laws) dim σ P mat (fun t g => R.conjResolution (B t) g) readers Θ
              (leftLift σ v' ρ) f ℓ.2.1)
            (Expr.liftTerm (R.regAlgebra laws) dim σ P mat (fun t g => R.conjResolution (B t) g) readers Θ ρ g
              ℓ.2.2)).submatrix
          (Equiv.prodCongr (Equiv.refl _) (appendEquiv dim v v'))
          (Equiv.prodCongr (Equiv.refl (R.Reg × R.Reg)) (appendEquiv dim u u'))) = 0
      by_cases hf : R.LiftConsistentNode laws dim σ P mat B act readers (leftLift σ v' ρ) f ℓ.2.1
      · by_cases hg : R.LiftConsistentNode laws dim σ P mat B act readers ρ g ℓ.2.2
        · have hk : ℓ.1 ≠ Expr.top f ℓ.2.1 * act (nodeTwist σ u v (leftLift σ v' ρ)) (Expr.top g ℓ.2.2) :=
            fun hk => h ⟨hf, hg, hk⟩
          rw [tensorNodeAt, R.leftExtend_submatrix laws]
          exact R.resolve_conj_leftExtend_eq_zero (hBu _)
            (R.liftTensor_twistedBy laws dim σ P mat B act readers Θ hBmul hBu hBm hact hPL hrel ρ f g ℓ.2.1 ℓ.2.2)
            (Ne.symm hk)
        · rw [liftTerm_eq_zero_of_not_consistentNode laws dim σ P mat B act readers Θ hB1 hBmul hBu hBm hact
            hPL hrel hΘ ρ g ℓ.2.2 hg]
          ext p q
          simp [Expr.resolve, tensorNodeAt, tensorConjAt, atUnit, leftExtend, Matrix.mul_apply]
      · rw [liftTerm_eq_zero_of_not_consistentNode laws dim σ P mat B act readers Θ hB1 hBmul hBu hBm hact
          hPL hrel hΘ (leftLift σ v' ρ) f ℓ.2.1 hf]
        ext p q
        simp [Expr.resolve, tensorNodeAt, tensorConjAt, atUnit, leftExtend, Matrix.mul_apply]

/-- **A record with lifts vanishes off the consistent labels** (Section 14: `σ = π_1^*` at the root, in the
labelled frame read at the root lift `1`): it vanishes unless the labels are consistent below the root and the root
carries `1`. -/
theorem liftRecord_eq_zero_of_not_consistent (laws : R.Laws) (dim : Fin n → ℕ) (σ : Fin n → H)
    (P : H → ∀ a, RefPassage R.Reg (Fin (dim a)) L.K)
    (mat : ∀ k, Matrix (WordIdx dim (S.output k)) (WordIdx dim (S.input k)) L.K)
    (B : H → Matrix R.Reg R.Reg L.K) (act : H → R.Perms → R.Perms) (readers : Fin n → ℕ)
    (Θ : H → ∀ a, Fin (readers a) → Matrix (R.Reg × WordIdx dim [a]) (R.Reg × WordIdx dim [a]) L.K)
    (hB1 : B 1 = 1) (hBmul : ∀ t t', B (t * t') = B t * B t') (hBu : ∀ t, B t * R.adj (B t) = 1)
    (hBm : ∀ t, B t * R.mul = R.mul * (B t ⊗ₖ B t))
    (hact : ∀ t g, B t * R.slotAction g = R.slotAction (act t g) * B t)
    (hPL : ∀ l a, (P l a).PassLeft (R.regAlgebra laws))
    (hrel : ∀ (w : List (Fin n)) (b d : H) (g : R.Perms),
      (wordPassageAt σ P w d).cinv * ((1 : Matrix (WordIdx dim w) (WordIdx dim w) L.K) ⊗ₖ
        (R.slotAction g * B (d⁻¹ * b))) * (wordPassageAt σ P w b).c =
        (R.slotAction g * B (d⁻¹ * b)) ⊗ₖ (1 : Matrix (WordIdx dim w) (WordIdx dim w) L.K))
    (hΘ : ∀ l a i, R.TwistedBy laws 1 (Θ l a i)) (e : Expr S [] []) (ℓ : Expr.Labels R.Perms readers e)
    (h : ¬ (R.LiftConsistentNode laws dim σ P mat B act readers 1 e ℓ ∧ Expr.top e ℓ = 1)) :
    Expr.readRoot (dim := dim) R.comul R.root R.reading
      (Expr.liftTerm (R.regAlgebra laws) dim σ P mat (fun t g => R.conjResolution (B t) g) readers Θ 1 e ℓ) = 0 := by
  by_cases hc : R.LiftConsistentNode laws dim σ P mat B act readers 1 e ℓ
  · have htop : Expr.top e ℓ ≠ 1 := fun ht => h ⟨hc, ht⟩
    obtain ⟨M, hM⟩ := R.liftTerm_eq_resolve laws dim σ P mat B readers Θ 1 e ℓ
    rw [hM, nodeTwist_self, hB1, R.conjResolution_one]
    change Expr.readRoot (dim := R.letterDim) R.comul R.root R.reading
      (Expr.resolve (R.resolution (Expr.top e ℓ)) M) = 0
    rw [R.readRoot_eq, R.rootValue_resolve laws]
    simp [htop]
  · rw [R.liftTerm_eq_zero_of_not_consistentNode laws dim σ P mat B act readers Θ hB1 hBmul hBu hBm hact hPL hrel
      hΘ 1 e ℓ hc, map_zero]

end Lifted

/-! ## The terms of the datum at the trivial lifts -/

/-- **The passages of the datum at the trivial lifts pass the slot lists** (the hypothesis `hrel` of the terms with
lifts at one lift, from `slotNatural_wordPassage`). -/
theorem trivialLift_rel (laws : R.Laws) (w : List (Fin R.letters)) (b d : Unit) (g : R.Perms) :
    (wordPassageAt (fun _ => (1 : Unit)) (fun _ => R.refPassage laws) w d).cinv *
        ((1 : Matrix (WordIdx R.letterDim w) (WordIdx R.letterDim w) L.K) ⊗ₖ (R.slotAction g * 1)) *
        (wordPassageAt (fun _ => (1 : Unit)) (fun _ => R.refPassage laws) w b).c =
      (R.slotAction g * 1) ⊗ₖ (1 : Matrix (WordIdx R.letterDim w) (WordIdx R.letterDim w) L.K) := by
  rw [wordPassageAt_const, Matrix.mul_one, Matrix.mul_assoc,
    ← R.slotNatural_wordPassage laws w g, ← Matrix.mul_assoc, (wordPassage (R.refPassage laws) w).cinv_c,
    Matrix.one_mul]

/-- The readers of the datum commute with left multiplication (the hypothesis `hΘ` at the trivial lifts). -/
theorem wordReader_twistedBy_one (laws : R.Laws) (a : Fin R.letters) (i : Fin (R.readerCount a)) :
    R.TwistedBy laws 1 (R.wordReader a i) := by
  have h := R.wordReader_twisted laws a i
  rwa [twisted_iff_twistedBy, laws.slotAction_one] at h

/-- **Natural coupons are the natural coupons at the trivial lifts.** -/
theorem naturalCoupon_iff_lift (laws : R.Laws) (k : Fin R.signature.coupons) :
    R.NaturalCoupon laws k ↔ R.LiftNatural laws R.letterDim (fun _ => (1 : Unit)) (fun _ => R.refPassage laws)
      R.signatureMat (fun _ => 1) () k := by
  unfold LiftNatural TwistedBy NaturalCoupon
  simp only [wordPassageAt_const, Matrix.one_mulVec]

/-- **The consistent labels are those of the terms with lifts at the trivial lifts.** -/
theorem consistentNode_iff_lift (laws : R.Laws) :
    ∀ {u v : List (Fin R.letters)} (e : Expr R.signature u v) (ℓ : Expr.Labels R.Perms R.readerCount e),
      R.ConsistentNode laws e ℓ ↔ R.LiftConsistentNode laws R.letterDim (fun _ => (1 : Unit))
        (fun _ => R.refPassage laws) R.signatureMat (fun _ => 1) (fun _ g => g) R.readerCount () e ℓ
  | _, _, .coupon k, _ => by
      simp only [ConsistentNode, LiftConsistentNode]
      rw [R.naturalCoupon_iff_lift laws k]
  | _, _, .id _, _ => Iff.rfl
  | _, _, .read _, _ => Iff.rfl
  | _, _, .comp f g, ℓ => by
      simp only [ConsistentNode, LiftConsistentNode, R.topLabel_eq_top]
      rw [consistentNode_iff_lift laws f ℓ.2.1, consistentNode_iff_lift laws g ℓ.2.2]
  | _, _, .tensor f g, ℓ => by
      simp only [ConsistentNode, LiftConsistentNode, R.topLabel_eq_top]
      rw [consistentNode_iff_lift laws f ℓ.2.1, consistentNode_iff_lift laws g ℓ.2.2]

/-! ## The record vanishes off the consistent labels -/

/-- The term of the record at fixed labels. -/
abbrev termOf (laws : R.Laws) {u v : List (Fin R.letters)} (e : Expr R.signature u v)
    (ℓ : Expr.Labels R.Perms R.readerCount e) :=
  Expr.term (R.regAlgebra laws) R.letterDim (R.refPassage laws) R.signatureMat R.resolution
    R.readerCount R.wordReader e ℓ

/-- **The term vanishes off the consistent labels** (Lemma 13.27 rules 1–2 at every node). -/
theorem term_eq_zero_of_not_consistentNode (laws : R.Laws) {u v : List (Fin R.letters)}
    (e : Expr R.signature u v) (ℓ : Expr.Labels R.Perms R.readerCount e) (h : ¬ R.ConsistentNode laws e ℓ) :
    R.termOf laws e ℓ = 0 := by
  change Expr.term (R.regAlgebra laws) R.letterDim (R.refPassage laws) R.signatureMat R.resolution
    R.readerCount R.wordReader e ℓ = 0
  rw [R.term_eq_liftTerm laws e ℓ]
  exact R.liftTerm_eq_zero_of_not_consistentNode laws R.letterDim (fun _ => (1 : Unit)) (fun _ => R.refPassage laws)
    R.signatureMat (fun _ => 1) (fun _ g => g) R.readerCount (fun _ => R.wordReader) rfl
    (fun _ _ => (Matrix.mul_one 1).symm) (fun _ => by rw [R.adj_one_reg, Matrix.mul_one])
    (fun _ => by rw [Matrix.one_kronecker_one, Matrix.one_mul, Matrix.mul_one])
    (fun _ _ => by rw [Matrix.one_mul, Matrix.mul_one]) (fun _ a => R.passLeft_letter laws a)
    (R.trivialLift_rel laws) (fun _ a i => R.wordReader_twistedBy_one laws a i) () e ℓ
    ((R.consistentNode_iff_lift laws e ℓ).not.mp h)

/-- **The record vanishes off the consistent labels** (Section 14; Lemma 13.27 and
`σ = π_1^*` at the root). -/
theorem recordOf_eq_zero_of_not_consistent (laws : R.Laws) (e : Expr R.signature [] [])
    (ℓ : Expr.Labels R.Perms R.readerCount e) (h : ¬ R.Consistent laws e ℓ) :
    R.recordOf laws e ℓ = 0 := by
  change Expr.readRoot R.comul R.root R.reading (Expr.term (R.regAlgebra laws) R.letterDim (R.refPassage laws)
    R.signatureMat R.resolution R.readerCount R.wordReader e ℓ) = 0
  rw [R.term_eq_liftTerm laws e ℓ]
  refine R.liftRecord_eq_zero_of_not_consistent laws R.letterDim (fun _ => (1 : Unit)) (fun _ => R.refPassage laws)
    R.signatureMat (fun _ => 1) (fun _ g => g) R.readerCount (fun _ => R.wordReader) rfl
    (fun _ _ => (Matrix.mul_one 1).symm) (fun _ => by rw [R.adj_one_reg, Matrix.mul_one])
    (fun _ => by rw [Matrix.one_kronecker_one, Matrix.one_mul, Matrix.mul_one])
    (fun _ _ => by rw [Matrix.one_mul, Matrix.mul_one]) (fun _ a => R.passLeft_letter laws a)
    (R.trivialLift_rel laws) (fun _ a i => R.wordReader_twistedBy_one laws a i) e ℓ ?_
  rintro ⟨hc, ht⟩
  exact h ⟨(R.consistentNode_iff_lift laws e ℓ).mpr hc, by rw [R.topLabel_eq_top]; exact ht⟩

end RecordDatum

end SymPlGH.Evaluation.Odd.Record
