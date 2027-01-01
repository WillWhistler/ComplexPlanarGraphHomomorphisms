module

public import SymPlGH.Paper.Section15CentreInPairsCentral
public import SymPlGH.Paper.Section15CentreRightInsertion
public import SymPlGH.Paper.Section15StepsLiftsHostSupplyKeepsBank

/-!
# The Frobenius equation for the right insertion into the pairs of loops

Passing the first, constant letter across the other input removes it.
Closing the first output then removes the remaining crossing by unitarity.
This identifies the right insertion's adjoint as a module map.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 1024

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.TwoSorted SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Odd.Fine
open scoped Matrix Kronecker ComplexOrder

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

private theorem chart_pass_sum_output {L : Type} [Fintype L] [DecidableEq L]
    (P : Matrix (L × L) (L × L) ℂ) (h : Pᴴ * P = 1)
    (hp : ∀ a b c, ∑ x, P (a,b) (c,x) = if b = c then 1 else 0) (b c t : L) :
    ∑ x, P (x,b) (c,t) = if b = c then 1 else 0 := by
  let r : Matrix (L × L) L ℂ := Matrix.of fun p a => if p.1 = a then 1 else 0
  let l : Matrix (L × L) L ℂ := Matrix.of fun p a => if p.2 = a then 1 else 0
  have hr : P * r = l := by
    ext ⟨i,j⟩ a
    simp only [Matrix.mul_apply, Fintype.sum_prod_type, r, l, Matrix.of_apply, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_comm]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true, hp]
  have he : lᴴ * P = rᴴ := by
    rw [← hr, Matrix.conjTranspose_mul, Matrix.mul_assoc, h, Matrix.mul_one]
  have hk := congrFun (congrFun he b) (c,t)
  simpa [Matrix.mul_apply, Fintype.sum_prod_type, r, l, eq_comm] using hk

section Raw

variable {q : ℕ} {Hc : Matrix (Fin q) (Fin q) ℂ} {S T : Finset (Fin q)} {X : SupportFinePalette Hc S T}
  {CR : MaskedHadamardClassNumbering Hc S} {CL : MaskedHadamardClassNumbering Hcᵀ T} (d : FineCodeData X CR CL)
  (b : Bool)

local notation "L" => stringWire d (loopWord b)
local notation "J" => stringWire d (pairWord b)
local notation "sp" => pairSplit d b

private theorem chart_pair_cross_ones_first (x : L) (r : J) (z a : L) :
    ∑ u : L, stringCross d (pairWord b) (loopWord b) (x,r) ((sp).symm (u,z),a) =
      loopCross d b (x, (sp r).2) (z,a) := by
  rw [stringCross_append_left d (loopWord b) (loopWord b) (loopWord b)]
  simp only [Matrix.submatrix_apply, Prod.map_apply, id]
  have hs : ∀ u, stringAppendEquiv d (loopWord b) (loopWord b) ((sp).symm (u,z)) = (u,z) :=
    fun u => (sp).apply_symm_apply (u,z)
  simp only [hs]
  rcases hr : stringAppendEquiv d (loopWord b) (loopWord b) r with ⟨r₁,r₂⟩
  have hr' : sp r = (r₁,r₂) := hr
  rw [hr']
  simp only [successiveCablePassage_apply]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_mul, stringCross_passed_ones, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  rfl

private theorem chart_pair_mul_right_sum (y z w : L) (p : J) :
    ∑ u : L, pairsMul d b ((sp).symm (y,w)) ((sp).symm (u,z),p) =
      ∑ v : L, loopCross d b (y,v) (z,(sp p).1) * loopMul d b w (v,(sp p).2) := by
  simp only [pairsMul_apply, Equiv.apply_symm_apply]
  rw [Finset.sum_comm]
  have hk (x : L) :
      (∑ u : L, ∑ r : J, stringCross d (pairWord b) (loopWord b) (x,r) ((sp).symm (u,z),(sp p).1) *
        loopMul d b y (x,(sp r).1) * loopMul d b w ((sp r).2,(sp p).2)) =
      ∑ v : L, loopCross d b (x,v) (z,(sp p).1) * (if y = x then 1 else 0) *
        loopMul d b w (v,(sp p).2) := by
    rw [Finset.sum_comm]
    simp only [← Finset.sum_mul, chart_pair_cross_ones_first]
    rw [pairWord_sum, Finset.sum_comm]
    refine Finset.sum_congr rfl fun v _ => ?_
    simp only [Equiv.apply_symm_apply, ← Finset.sum_mul, ← Finset.mul_sum, loopMul_right_unit]
  simp only [hk, mul_ite, ite_mul, mul_one, mul_zero, zero_mul, Finset.sum_ite_irrel,
    Finset.sum_const_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

/-- Closing the first output after inserting the unit on the first input
leaves just the product on the second wire. -/
theorem chart_pairRightIns_adj_pairsMul :
    (pairRightIns d b)ᴴ * pairsMul d b *
        (pairRightIns d b ⊗ₖ (1 : Matrix J J ℂ)) =
      loopMul d b * ((1 : Matrix L L ℂ) ⊗ₖ (pairRightIns d b)ᴴ) := by
  have hu : (loopCross d b)ᴴ * loopCross d b = 1 :=
    (stringPass_unitary_of d (stringWireA d (loopWord b)).pass
      (fun t => ((stringWireA d (loopWord b)).pass_blocks t).hermitian)
      (stringWireA d (loopWord b)).pass_unitary (loopWord b)).1
  have hs := chart_pass_sum_output _ hu (loopCross_wire_ones d b)
  ext w ⟨z,p⟩
  rw [Matrix.mul_assoc, Matrix.mul_apply, pairWord_sum d b]
  simp only [Matrix.mul_apply, pairRightIns, Matrix.conjTranspose_apply, Matrix.of_apply,
    Matrix.kroneckerMap_apply, Matrix.one_apply, Fintype.sum_prod_type, Equiv.apply_symm_apply,
    apply_ite star, star_one, star_zero, mul_ite, ite_mul, mul_one, mul_zero, one_mul, zero_mul,
    Finset.sum_ite_eq', Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  have h (y : L) : (∑ v : J, if (sp v).2 = z then pairsMul d b ((sp).symm (y,w)) (v,p) else 0) =
      ∑ u : L, pairsMul d b ((sp).symm (y,w)) ((sp).symm (u,z),p) := by
    rw [pairWord_sum d b]
    simp only [Equiv.apply_symm_apply, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  simp only [h, chart_pair_mul_right_sum]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_mul, hs, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]

end Raw

end SymPlGH.Paper.Section15Steps
