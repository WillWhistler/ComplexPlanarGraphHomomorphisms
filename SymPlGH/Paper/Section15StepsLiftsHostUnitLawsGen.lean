module

public import SymPlGH.Paper.Section15StepsLiftsMorita
public import SymPlGH.Paper.Section15StepsLiftsJunctions
public import SymPlGH.Paper.Section15StepsLiftsPadGram
public import SymPlGH.Paper.Section15StepsLiftsCups
public import SymPlGH.Paper.Section15StepsLiftsLawsGen
public import SymPlGH.Paper.Section15StepsLiftsHostUnitLaws
public import SymPlGH.Paper.Section15DualLegPlaceLaws

/-!
# Section 15.11, Lemma 15.43(i): the unit of the host, for charts with either leg

The declarations of `Section15StepsLiftsHostUnitLaws` that depend on the charts of the wires, restated for any charts `K`
over the coarse label wires of the shores (the charts of the shore and those with the legs exchanged, Lemma 15.17(a)), whose legs obey the laws at the place (`LegPlaceLaws`). Each name carries the suffix `Gen`.
-/
@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily
  SymPlGH.TwoSorted SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Opened
open scoped Matrix Kronecker

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid



section Shores

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {charts : DoubleHadamardCharts D.presentation pair.rightSupport pair.leftSupport}

variable (M : pair.ShoreMatrices C finite charts) (K : KindCharts (FramedCyclicPresentation.localPalette D period) (shoreFamily M) q) {N : ℕ} (sort : Fin N → Bool)
  (pc : CodeFamily.Tup (shoreFamily M) sort → ℂ) (L : LegPlaceLaws K sort pc)

local notation "Gs" => CodeFamily.Tup (shoreFamily M) sort
local notation "Eh" => CodeFamily.Tup (shoreFamily M) sort × strType q (padded [])
local notation "E" => returning K sort pc (padded [])
local notation "rP" => adjRight (shoreFamily M) sort (KindCharts.strCarrier K (padded []))
local notation "lProgram" => adjLeft (Y := strType q (padded [])) (shoreFamily M) sort
local notation "εE" => strConcatTo K sort (padded []) (padded []) [true, false, true, false] rfl

variable {pc} in
include L in
/-- **The coarse classes pass the cup**: the right action of `η` on the cup beside the unit is its
left action, `η ⊗ ∑ₓ eₓ ⊗ ēₓ`. -/
theorem adjRight_unitCupGen (η : Gs → ℂ) :
    rP η *ᵥ hostUnitCup (shoreFamily M) q sort = fun p => η p.1 * hostUnitCup (shoreFamily M) q sort p := by
  have hf : Carrier.Hom (K.strCarrier []) (K.strCarrier (padded [])) (hostCupMap q) :=
    (L.legCap'_hom).adjoint
  have hc := adjRight_carrierHom sort (K.strCarrier [])
    (K.strCarrier (padded [])) (hostCupMap q) hf η
  have hv := congrArg (fun A => A *ᵥ (fun _ : Gs × strType q [] => (1 : ℂ))) hc
  simp only at hv
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, adjRight_nil_ones] at hv
  rw [unitCup_eq_mulVec, ← hv]
  funext p
  obtain ⟨g, t⟩ := p
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.kroneckerMap_apply,
    Matrix.one_apply, cupT_apply, ite_mul, one_mul, mul_one, zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq',
    Finset.mem_univ, if_true, sum_strNil]
  split_ifs <;> simp

include L in
/-- **The unit of the host is the place on the cup**: `u_E = l(p_c) 𝟙 = r(p_c) 𝟙`, for an
idempotent place. -/
theorem hostUnit_eqGen (hp : (shoreFamily M).frameProd sort pc pc = pc) :
    hostUnitGen (K := K) M sort pc = fun p => pc p.1 * hostUnitCup (shoreFamily M) q sort p := by
  have hc : (fun a : Eh => if (paddedEquiv [] a.2).1 = (paddedEquiv [] a.2).2.2 then (1 : ℂ) else 0) =
      hostUnitCup (shoreFamily M) q sort := rfl
  have hl := adjLeft_unitCup (F := shoreFamily M) (q := q) sort pc
  rw [hostUnitGen, hc, returning, returnProj, ← Matrix.mulVec_mulVec, adjRight_unitCupGen (K := K) (L := L), ← hl,
    Matrix.mulVec_mulVec, ← adjLeft_mul, hp]

include L in
theorem hostUnit_eq_leftGen (hp : (shoreFamily M).frameProd sort pc pc = pc) :
    hostUnitGen (K := K) M sort pc = lProgram pc *ᵥ hostUnitCup (shoreFamily M) q sort := by
  rw [hostUnit_eqGen (K := K) (L := L) M sort pc hp, adjLeft_unitCup]

include L in
theorem hostUnit_eq_rightGen (hp : (shoreFamily M).frameProd sort pc pc = pc) :
    hostUnitGen (K := K) M sort pc = rP pc *ᵥ hostUnitCup (shoreFamily M) q sort := by
  rw [hostUnit_eqGen (K := K) (L := L) M sort pc hp, adjRight_unitCupGen (K := K) (L := L)]

variable {pc} in
include L in
/-- **The concatenation with the cup on the left inserts the cup.** -/
theorem strConcat_unitCup_leftGen (y : Eh → ℂ) (g : Gs) (a b c d : Fin q) :
    (εE *ᵥ fun p => hostUnitCup (shoreFamily M) q sort p.1 * y p.2) (g, (a, (b, (c, (d, ()))))) =
      (if a = b then 1 else 0) * y (g, (c, (d, ()))) := by
  have h0 := strConcat_mulVec_apply K sort (padded []) (padded [])
    (fun p => hostUnitCup (shoreFamily M) q sort p.1 * y p.2) g (a, (b, (c, (d, ()))))
  refine h0.trans ?_
  have h : ∀ a' : Gs,
      (rP (Pi.single a' (1 : ℂ) : Gs → ℂ) *ᵥ fun r => hostUnitCup (shoreFamily M) q sort r * y (a', (c, (d, ()))))
        (g, (a, (b, ()))) = (Pi.single a' (1 : ℂ) : Gs → ℂ) g * (if a = b then 1 else 0) * y (a', (c, (d, ()))) := by
    intro a'
    have e : (fun r => hostUnitCup (shoreFamily M) q sort r * y (a', (c, (d, ())))) =
        y (a', (c, (d, ()))) • hostUnitCup (shoreFamily M) q sort := by
      funext r
      show hostUnitCup (shoreFamily M) q sort r * y (a', (c, (d, ()))) = y (a', (c, (d, ()))) * hostUnitCup (shoreFamily M) q sort r
      ring
    rw [e, Matrix.mulVec_smul, adjRight_unitCupGen (K := K) (L := L)]
    simp only [Pi.smul_apply, smul_eq_mul, hostUnitCup]
    ring
  exact (Finset.sum_congr rfl fun a' _ => h a').trans (by
    simp only [Pi.single_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq',
      Finset.mem_univ, if_true])

/-- **The concatenation with the cup on the right inserts the cup.** -/
theorem strConcat_unitCup_rightGen (y : Eh → ℂ) (g : Gs) (a b c d : Fin q) :
    (εE *ᵥ fun p => y p.1 * hostUnitCup (shoreFamily M) q sort p.2) (g, (a, (b, (c, (d, ()))))) =
      y (g, (a, (b, ()))) * (if c = d then 1 else 0) := by
  have h0 := strConcat_mulVec_apply K sort (padded []) (padded [])
    (fun p => y p.1 * hostUnitCup (shoreFamily M) q sort p.2) g (a, (b, (c, (d, ()))))
  refine h0.trans ?_
  have hr := isRightActionOf_adjRight (Y := strType q (padded [])) (sort := sort)
    (K.strCarrier (padded []))
  have e : ∀ a' : Gs, (fun r => y r * hostUnitCup (shoreFamily M) q sort (a', (c, (d, ())))) =
      (if c = d then (1 : ℂ) else 0) • y := by
    intro a'; funext r
    show y r * (if c = d then 1 else 0) = (if c = d then (1 : ℂ) else 0) * y r
    ring
  have hs : ∑ a' : Gs, (rP (Pi.single a' (1 : ℂ) : Gs → ℂ) *ᵥ y) = rP ((shoreFamily M).frameUnit sort) *ᵥ y := by
    rw [hr.expand ((shoreFamily M).frameUnit sort), Matrix.sum_mulVec]
    simp [CodeFamily.frameUnit]
  rw [hr.unit, Matrix.one_mulVec] at hs
  have hs' := congrFun hs (g, (a, (b, ())))
  rw [Finset.sum_apply] at hs'
  change ∑ a', (rP (Pi.single a' (1 : ℂ) : Gs → ℂ) *ᵥ
    fun r => y r * hostUnitCup (shoreFamily M) q sort (a', (c, (d, ())))) (g, (a, (b, ()))) = _
  simp only [e, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul]
  rw [← Finset.mul_sum, hs', mul_comm]

/-- The host is idempotent. -/
theorem host_idemGen (hp : (shoreFamily M).frameProd sort pc pc = pc) : E * E = E :=
  returning_idem K sort pc (padded []) hp

theorem host_adjLeftGen (hp : (shoreFamily M).frameProd sort pc pc = pc) : lProgram pc * E = E := by
  rw [returning, returnProj, ← Matrix.mul_assoc, ← adjLeft_mul, hp]

theorem host_adjRightGen (hp : (shoreFamily M).frameProd sort pc pc = pc) : E * rP pc = E := by
  rw [returning, returnProj, Matrix.mul_assoc, ← adjRight_mul, hp]

/-- The concatenation onto `V Vᵛ V Vᵛ` balances the two actions. -/
theorem hostConcat_balanceGen (η : Gs → ℂ) :
    εE * ((1 : Matrix Eh Eh ℂ) ⊗ₖ lProgram η) = εE * (rP η ⊗ₖ (1 : Matrix Eh Eh ℂ)) :=
  strConcat_balance (K := K) (sort := sort) (padded []) (padded []) η

include L in
/-- **The unit of the host is a left unit**: `m_E (u_E ⊗ w) = E w`. -/
theorem hostMul_unit_leftGen (hp : (shoreFamily M).frameProd sort pc pc = pc) (w : Eh → ℂ) :
    hostMulGen (K := K) M sort pc *ᵥ (fun p => hostUnitGen (K := K) M sort pc p.1 * w p.2) = E *ᵥ w := by
  have hEu : E *ᵥ hostUnitGen (K := K) M sort pc = hostUnitGen (K := K) M sort pc := by
    rw [hostUnitGen, Matrix.mulVec_mulVec, host_idemGen (K := K) M sort pc hp]
  have hbal : ∀ z : Eh → ℂ, εE *ᵥ (fun p => (rP pc *ᵥ hostUnitCup (shoreFamily M) q sort) p.1 * z p.2) =
      εE *ᵥ (fun p => hostUnitCup (shoreFamily M) q sort p.1 * (lProgram pc *ᵥ z) p.2) := by
    intro z
    have h1 : (fun p : Eh × Eh => (rP pc *ᵥ hostUnitCup (shoreFamily M) q sort) p.1 * z p.2) =
        (rP pc ⊗ₖ (1 : Matrix Eh Eh ℂ)) *ᵥ (fun p => hostUnitCup (shoreFamily M) q sort p.1 * z p.2) := by
      rw [kron_mulVec_prodVec, Matrix.one_mulVec]
    have h2 : (fun p : Eh × Eh => hostUnitCup (shoreFamily M) q sort p.1 * (lProgram pc *ᵥ z) p.2) =
        ((1 : Matrix Eh Eh ℂ) ⊗ₖ lProgram pc) *ᵥ (fun p => hostUnitCup (shoreFamily M) q sort p.1 * z p.2) := by
      rw [kron_mulVec_prodVec, Matrix.one_mulVec]
    rw [h1, h2, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hostConcat_balanceGen (K := K)]
  have hz : lProgram pc *ᵥ (E *ᵥ w) = E *ᵥ w := by rw [Matrix.mulVec_mulVec, host_adjLeftGen (K := K) M sort pc hp]
  have hcap : ∀ y : Eh → ℂ, hostCapMid M sort *ᵥ (εE *ᵥ fun p => hostUnitCup (shoreFamily M) q sort p.1 * y p.2) = y := by
    intro y
    funext p
    obtain ⟨g, t⟩ := p
    rw [hostCapMid_mulVec]
    simp only [strConcat_unitCup_leftGen (K := K) (L := L), ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq',
      Finset.mem_univ, if_true]
    rfl
  unfold hostMulGen
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, kron_mulVec_prodVec, hEu,
    hostUnit_eq_rightGen (K := K) (L := L) M sort pc hp, hbal, hz, hcap, Matrix.mulVec_mulVec, host_idemGen (K := K) M sort pc hp]

include L in
/-- **The unit of the host is a right unit**: `m_E (w ⊗ u_E) = E w`. -/
theorem hostMul_unit_rightGen (hp : (shoreFamily M).frameProd sort pc pc = pc) (z : Eh → ℂ) :
    hostMulGen (K := K) M sort pc *ᵥ (fun p => z p.1 * hostUnitGen (K := K) M sort pc p.2) = E *ᵥ z := by
  have hEu : E *ᵥ hostUnitGen (K := K) M sort pc = hostUnitGen (K := K) M sort pc := by
    rw [hostUnitGen, Matrix.mulVec_mulVec, host_idemGen (K := K) M sort pc hp]
  have hbal : ∀ y : Eh → ℂ, εE *ᵥ (fun p => y p.1 * (lProgram pc *ᵥ hostUnitCup (shoreFamily M) q sort) p.2) =
      εE *ᵥ (fun p => (rP pc *ᵥ y) p.1 * hostUnitCup (shoreFamily M) q sort p.2) := by
    intro y
    have h1 : (fun p : Eh × Eh => y p.1 * (lProgram pc *ᵥ hostUnitCup (shoreFamily M) q sort) p.2) =
        ((1 : Matrix Eh Eh ℂ) ⊗ₖ lProgram pc) *ᵥ (fun p => y p.1 * hostUnitCup (shoreFamily M) q sort p.2) := by
      rw [kron_mulVec_prodVec, Matrix.one_mulVec]
    have h2 : (fun p : Eh × Eh => (rP pc *ᵥ y) p.1 * hostUnitCup (shoreFamily M) q sort p.2) =
        (rP pc ⊗ₖ (1 : Matrix Eh Eh ℂ)) *ᵥ (fun p => y p.1 * hostUnitCup (shoreFamily M) q sort p.2) := by
      rw [kron_mulVec_prodVec, Matrix.one_mulVec]
    rw [h1, h2, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hostConcat_balanceGen (K := K)]
  have hcap : ∀ y : Eh → ℂ, hostCapMid M sort *ᵥ (εE *ᵥ fun p => y p.1 * hostUnitCup (shoreFamily M) q sort p.2) = y := by
    intro y
    funext p
    obtain ⟨g, t⟩ := p
    rw [hostCapMid_mulVec]
    simp only [strConcat_unitCup_rightGen (K := K), mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq',
      Finset.mem_univ, if_true]
    rfl
  unfold hostMulGen
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, kron_mulVec_prodVec, hEu,
    hostUnit_eq_leftGen (K := K) (L := L) M sort pc hp, hbal, hcap, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
    host_adjRightGen (K := K) M sort pc hp, host_idemGen (K := K) M sort pc hp]

end Shores

end SymPlGH.Paper.Section15Steps
