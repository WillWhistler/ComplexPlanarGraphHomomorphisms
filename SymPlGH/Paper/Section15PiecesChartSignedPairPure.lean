module

public import SymPlGH.Paper.Section15PiecesChartRegularPairCoefficients

/-!
# The signed product of two pairs on tensors of homogeneous legs (Lemma 15.72(ii))

In signed coordinates `ω` at a cut, for an object `B`:

* `coherent_of_coords`: the two reassociations of the coordinate splitting on triples and quadruples
  (`ChartRegularPair.Coherent`) hold in all signed coordinates, the products of words being the concatenations;
* `product_mulVec_units`: with a first pair of even unit legs, the signed product is a multiple of the identity;
* `product_mulVec_pure`: on the tensor of two pairs `a₁ ⊗ a₂` and `b₁ ⊗ b₂` of legs of the parities `α₁`, `α₂`, `β₁`,
  the signed product of two pairs is `(-1)^{(α₁ + α₂) β₁} (b₁ a₁) ⊗ (a₂ b₂)`: the first factors multiply in the
  reverse order, the second in the forward order.

Paper: Lemma 15.72(ii) (the coordinates read the product of the summand); Lemma 15.72, Step 8 (the product of the
two actions, the first with the opposite product).
-/

@[expose] public section
noncomputable section
namespace SymPlGH.Paper.Section15Steps

open Matrix
open SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily
  SymPlGH.Evaluation.Odd SymPlGH.TwoSorted SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Typed
  SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
open scoped Matrix Kronecker

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 1024

namespace ChartRegularPair

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (M : pair.ShoreMatrices C finite S.charts)
  {hl : (FramedCyclicPresentation.localPalette D period).leftOrder ∣ M.X.palette.leftOrder}
  {hr : (FramedCyclicPresentation.localPalette D period).rightOrder ∣ M.X.palette.rightOrder}
  (xfer : FineToLocal D period M.X hl hr)
  (roots : ∀ n ≤ q, ∃ root : D.presentation.field.K,
    D.presentation.field.complexEmbedding root = balancedCopyScale n)
  (conj : D.presentation.field.K →+* D.presentation.field.K)
  (keep : ∀ a, D.presentation.field.complexEmbedding (conj a) = star (D.presentation.field.complexEmbedding a))
  (positive : 0 < q) (d : FineCodeData M.X S.charts.right S.charts.left)
  (lxfer : LocalToFine D period M.X hl hr)
  {pc : (shoreFamily M).Tup bundleSort → ℂ} (hpc : IsPlace M bundleSort pc) (hper : 2 < period)

set_option quotPrecheck false in
set_option hygiene false in
local notation "LO" => LiftObj M xfer roots conj keep positive d hpc
set_option quotPrecheck false in
set_option hygiene false in
local notation "Fp" => jointFamily lxfer (partCFamily M xfer roots conj keep positive d hpc)
variable {Cs : (Fp).Coords} {k : ℕ} (R : Cs.FrameResolution k)

set_option quotPrecheck false in
set_option hygiene false in
local notation "CL" => cutLiftCalc M xfer roots conj keep positive d lxfer hpc hper R

variable {M xfer roots conj keep positive d lxfer hpc hper R}
  {e : Fin k → ℂ} (ω : CutSignedCoords (CL e)) (B : LO)

local notation "s₂" => ω.split [B] [B]
local notation "u₃" => ω.split [B,B] [B]
local notation "v₃" => ω.split [B] [B,B]
local notation "w₄" => ω.split [B,B] [B,B]
local notation "s₄" => ω.split [B,B,B] [B]

/-- **The reassociations of the splitting hold in all signed coordinates**: the products of words are their
concatenations, so the associativity of the splitting applies with the identity of the words. -/
theorem coherent_of_coords : Coherent ω B where
  three x := ω.split_assoc [B] [B] [B] rfl x
  four x := ω.split_assoc [B,B] [B] [B] rfl x

/-- The sum over two pairs of the product of two coefficients, split into the two legs. -/
theorem sum_pairs_pure {S1 S2 : Type} [Fintype S1] [Fintype S2] (s : S2 ≃ S1 × S1) (c : ℂ)
    (m1 m2 : S2 → ℂ) (a1 a2 b1 b2 : S1 → ℂ) :
    ∑ a : S2, ∑ b : S2, c * (m1 (s.symm ((s b).1, (s a).1)) * m2 (s.symm ((s a).2, (s b).2)) *
      (a1 (s a).1 * a2 (s a).2 * (b1 (s b).1 * b2 (s b).2))) =
    c * ((∑ x, m1 x * (b1 (s x).1 * a1 (s x).2)) * ∑ x, m2 x * (a2 (s x).1 * b2 (s x).2)) := by
  rw [← Equiv.sum_comp s.symm]
  simp_rw [fun (f : S2 → ℂ) => (Equiv.sum_comp s.symm f).symm]
  rw [mul_comm (∑ x, m1 (s.symm x) * _)]
  simp only [Equiv.apply_symm_apply, Fintype.sum_prod_type, Finset.sum_mul, Finset.mul_sum]
  conv_lhs => enter [2, p1]; rw [Finset.sum_comm]
  conv_lhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun q1 _ => Finset.sum_congr rfl fun p1 _ =>
    Finset.sum_congr rfl fun p2 _ => Finset.sum_congr rfl fun q2 _ => ?_
  ring

/-- **The signed product of two pairs on tensors of homogeneous legs**: `(a₁ ⊗ a₂)(b₁ ⊗ b₂) =
(-1)^{(α₁ + α₂) β₁} (b₁ a₁) ⊗ (a₂ b₂)`, for legs `a₁`, `a₂`, `b₁` of the parities `α₁`, `α₂`, `β₁`. -/
theorem product_mulVec_pure (m : Matrix (ω.S [B]) (ω.S [B,B]) ℂ)
    {a1 a2 b1 b2 : ω.S [B] → ℂ} {α1 α2 β1 : ZMod 2}
    (h1 : ∀ s, a1 s ≠ 0 → ω.par [B] s = α1) (h2 : ∀ s, a2 s ≠ 0 → ω.par [B] s = α2)
    (h3 : ∀ s, b1 s ≠ 0 → ω.par [B] s = β1) :
    product ω B m *ᵥ (fun t => (a1 (s₂ (w₄ t).1).1 * a2 (s₂ (w₄ t).1).2) *
        (b1 (s₂ (w₄ t).2).1 * b2 (s₂ (w₄ t).2).2)) =
      (-1 : ℂ) ^ ((α1 + α2) * β1).val • fun z =>
        (m *ᵥ fun u => b1 (s₂ u).1 * a1 (s₂ u).2) (s₂ z).1 *
          (m *ᵥ fun u => a2 (s₂ u).1 * b2 (s₂ u).2) (s₂ z).2 := by
  have hcoh := coherent_of_coords ω B
  funext z
  simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul]
  erw [← Equiv.sum_comp (w₄).symm]
  simp only [Fintype.sum_prod_type, Equiv.apply_symm_apply, product_apply ω B hcoh]
  have hsign : ∀ a b : ω.S [B,B],
      (-1 : ℂ) ^ (ω.par [B,B] a * ω.par [B] (s₂ b).1).val *
          (a1 (s₂ a).1 * a2 (s₂ a).2 * (b1 (s₂ b).1 * b2 (s₂ b).2)) =
        (-1 : ℂ) ^ ((α1 + α2) * β1).val * (a1 (s₂ a).1 * a2 (s₂ a).2 * (b1 (s₂ b).1 * b2 (s₂ b).2)) := by
    intro a b
    by_cases h0 : a1 (s₂ a).1 * a2 (s₂ a).2 * (b1 (s₂ b).1 * b2 (s₂ b).2) = 0
    · rw [h0, mul_zero, mul_zero]
    · have ha1 : a1 (s₂ a).1 ≠ 0 := fun h => h0 (by rw [h]; ring)
      have ha2 : a2 (s₂ a).2 ≠ 0 := fun h => h0 (by rw [h]; ring)
      have hb1 : b1 (s₂ b).1 ≠ 0 := fun h => h0 (by rw [h]; ring)
      have hpa : ω.par [B,B] a = α1 + α2 := by
        rw [show ω.par [B,B] a = ω.par [B] (s₂ a).1 + ω.par [B] (s₂ a).2 from ω.par_split [B] [B] a,
          h1 _ ha1, h2 _ ha2]
      rw [hpa, h3 _ hb1]
  calc _ = ∑ a : ω.S [B,B], ∑ b : ω.S [B,B], (-1 : ℂ) ^ ((α1 + α2) * β1).val *
        (m (s₂ z).1 ((s₂).symm ((s₂ b).1, (s₂ a).1)) * m (s₂ z).2 ((s₂).symm ((s₂ a).2, (s₂ b).2)) *
          (a1 (s₂ a).1 * a2 (s₂ a).2 * (b1 (s₂ b).1 * b2 (s₂ b).2))) := by
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
        linear_combination (m (s₂ z).1 ((s₂).symm ((s₂ b).1, (s₂ a).1)) *
          m (s₂ z).2 ((s₂).symm ((s₂ a).2, (s₂ b).2))) * hsign a b
    _ = _ := sum_pairs_pure (s₂) _ _ _ _ _ _ _

/-- The sum over two pairs of the product of two coefficients, when the legs of the first pair are units for the two
coefficients. -/
theorem sum_pairs_units {S1 S2 : Type} [Fintype S1] [DecidableEq S1] [Fintype S2] (s : S2 ≃ S1 × S1)
    (m1 m2 : S2 → ℂ) (a1 a2 : S1 → ℂ) (b : S2 → ℂ) (z1 z2 : S1) {κ1 κ2 : ℂ}
    (hr : ∀ c1, ∑ p, m1 (s.symm (c1, p)) * a1 p = κ1 * if c1 = z1 then 1 else 0)
    (hl : ∀ c2, ∑ q, m2 (s.symm (q, c2)) * a2 q = κ2 * if c2 = z2 then 1 else 0) :
    ∑ a : S2, ∑ c : S2, m1 (s.symm ((s c).1, (s a).1)) * m2 (s.symm ((s a).2, (s c).2)) *
      (a1 (s a).1 * a2 (s a).2 * b c) = κ1 * κ2 * b (s.symm (z1, z2)) := by
  rw [Finset.sum_comm, ← Equiv.sum_comp s.symm]
  simp_rw [fun (f : S2 → ℂ) => (Equiv.sum_comp s.symm f).symm]
  simp only [Equiv.apply_symm_apply, Fintype.sum_prod_type]
  have h : ∀ c1 c2 : S1, ∑ p, ∑ q, m1 (s.symm (c1, p)) * m2 (s.symm (q, c2)) *
      (a1 p * a2 q * b (s.symm (c1, c2))) =
      b (s.symm (c1, c2)) * ((∑ p, m1 (s.symm (c1, p)) * a1 p) * ∑ q, m2 (s.symm (q, c2)) * a2 q) := by
    intro c1 c2
    rw [Finset.sum_mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun q _ => ?_
    ring
  simp only [h, hr, hl]
  simp only [mul_ite, ite_mul, mul_one, mul_zero, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
    ite_true]
  ring

/-- A right unit of a matrix product, on the basis vectors. -/
theorem slice_right_unit {S1 S2 : Type} [Fintype S1] [DecidableEq S1] [Fintype S2] (s : S2 ≃ S1 × S1)
    (m : Matrix S1 S2 ℂ) (a : S1 → ℂ) {κ : ℂ} (h : ∀ x : S1 → ℂ, (m *ᵥ fun u => x (s u).1 * a (s u).2) = κ • x)
    (c z : S1) : ∑ p, m z (s.symm (c, p)) * a p = κ * if c = z then 1 else 0 := by
  have key : (m *ᵥ fun u => (Pi.single c 1 : S1 → ℂ) (s u).1 * a (s u).2) z = ∑ p, m z (s.symm (c, p)) * a p := by
    simp only [Matrix.mulVec, dotProduct]
    rw [← Equiv.sum_comp s.symm, Fintype.sum_prod_type, Finset.sum_eq_single c]
    · simp
    · intro p' _ hp'
      simp [Pi.single_apply, hp']
    · simp
  rw [← key, h]
  by_cases hc : c = z
  · subst hc; simp
  · simp [Pi.single_apply, hc, Ne.symm hc]

/-- A left unit of a matrix product, on the basis vectors. -/
theorem slice_left_unit {S1 S2 : Type} [Fintype S1] [DecidableEq S1] [Fintype S2] (s : S2 ≃ S1 × S1)
    (m : Matrix S1 S2 ℂ) (a : S1 → ℂ) {κ : ℂ} (h : ∀ x : S1 → ℂ, (m *ᵥ fun u => a (s u).1 * x (s u).2) = κ • x)
    (c z : S1) : ∑ q, m z (s.symm (q, c)) * a q = κ * if c = z then 1 else 0 := by
  have key : (m *ᵥ fun u => a (s u).1 * (Pi.single c 1 : S1 → ℂ) (s u).2) z = ∑ q, m z (s.symm (q, c)) * a q := by
    simp only [Matrix.mulVec, dotProduct]
    rw [← Equiv.sum_comp s.symm, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [Finset.sum_eq_single c]
    · simp
    · intro p' _ hp'
      simp [Pi.single_apply, hp']
    · simp
  rw [← key, h]
  by_cases hc : c = z
  · subst hc; simp
  · simp [Pi.single_apply, hc, Ne.symm hc]

/-- **The signed product with a first pair of even unit legs**: if `a₁` and `a₂` are even, `a₁` a right unit and
`a₂` a left unit of `m` up to `κ₁`, `κ₂`, then `(a₁ ⊗ a₂) b = κ₁ κ₂ b` for every `b`. -/
theorem product_mulVec_units (m : Matrix (ω.S [B]) (ω.S [B,B]) ℂ) {a1 a2 : ω.S [B] → ℂ} {κ1 κ2 : ℂ}
    (h1 : ∀ s, a1 s ≠ 0 → ω.par [B] s = 0) (h2 : ∀ s, a2 s ≠ 0 → ω.par [B] s = 0)
    (hr : ∀ x : ω.S [B] → ℂ, (m *ᵥ fun u => x (s₂ u).1 * a1 (s₂ u).2) = κ1 • x)
    (hl : ∀ x : ω.S [B] → ℂ, (m *ᵥ fun u => a2 (s₂ u).1 * x (s₂ u).2) = κ2 • x) (b : ω.S [B,B] → ℂ) :
    product ω B m *ᵥ (fun t => (a1 (s₂ (w₄ t).1).1 * a2 (s₂ (w₄ t).1).2) * b (w₄ t).2) = (κ1 * κ2) • b := by
  have hcoh := coherent_of_coords ω B
  funext z
  simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul]
  erw [← Equiv.sum_comp (w₄).symm]
  simp only [Fintype.sum_prod_type, Equiv.apply_symm_apply, product_apply ω B hcoh]
  have hsign : ∀ a c : ω.S [B,B],
      (-1 : ℂ) ^ (ω.par [B,B] a * ω.par [B] (s₂ c).1).val * (a1 (s₂ a).1 * a2 (s₂ a).2 * b c) =
        a1 (s₂ a).1 * a2 (s₂ a).2 * b c := by
    intro a c
    by_cases h0 : a1 (s₂ a).1 * a2 (s₂ a).2 * b c = 0
    · rw [h0, mul_zero]
    · have ha1 : a1 (s₂ a).1 ≠ 0 := fun h => h0 (by rw [h]; ring)
      have ha2 : a2 (s₂ a).2 ≠ 0 := fun h => h0 (by rw [h]; ring)
      have hpa : ω.par [B,B] a = 0 := by
        rw [show ω.par [B,B] a = ω.par [B] (s₂ a).1 + ω.par [B] (s₂ a).2 from ω.par_split [B] [B] a,
          h1 _ ha1, h2 _ ha2, add_zero]
      rw [hpa, zero_mul]
      simp
  have hr' := fun c1 => slice_right_unit (s₂) m a1 hr c1 (s₂ z).1
  have hl' := fun c2 => slice_left_unit (s₂) m a2 hl c2 (s₂ z).2
  calc _ = ∑ a : ω.S [B,B], ∑ c : ω.S [B,B],
        m (s₂ z).1 ((s₂).symm ((s₂ c).1, (s₂ a).1)) * m (s₂ z).2 ((s₂).symm ((s₂ a).2, (s₂ c).2)) *
          (a1 (s₂ a).1 * a2 (s₂ a).2 * b c) := by
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun c _ => ?_
        linear_combination (m (s₂ z).1 ((s₂).symm ((s₂ c).1, (s₂ a).1)) *
          m (s₂ z).2 ((s₂).symm ((s₂ a).2, (s₂ c).2))) * hsign a c
    _ = κ1 * κ2 * b ((s₂).symm ((s₂ z).1, (s₂ z).2)) := sum_pairs_units (s₂) _ _ _ _ b _ _ hr' hl'
    _ = _ := by simp

end ChartRegularPair

end SymPlGH.Paper.Section15Steps
