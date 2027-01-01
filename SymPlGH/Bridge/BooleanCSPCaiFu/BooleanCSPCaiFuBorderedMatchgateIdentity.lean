module

public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuMatchgatePivotPfaffian

/-!
# Ordered Matchgate Identities for bordered Gaussian coefficients

The occupied principal minor of a bordered matrix retains every auxiliary
mode after the selected physical ports. Fixing these auxiliary modes in
the principal Pfaffian identities preserves the order and all local signs.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement SymPlGH.Core.Gaussian
open SymPlGH.Algorithm.Pfaffian

noncomputable section

/-- The order embedding of the `n` physical modes as the first modes of `n + r`. -/
def borderedPhysicalOrder (n r : ℕ) : Fin n ↪o Fin (n + r) :=
  OrderEmbedding.ofStrictMono (Fin.castAdd r) (fun _ _ h => h)

/-- The `r` auxiliary modes, the last of `n + r`. -/
def borderedAuxiliaryModes (n r : ℕ) : Finset (Fin (n + r)) :=
  Finset.univ.map (Fin.natAddEmb n)

/-- The bordered physical modes are not auxiliary modes. -/
theorem borderedPhysicalOrder_notMem_auxiliary (n r : ℕ) (port : Fin n) :
    borderedPhysicalOrder n r port ∉ borderedAuxiliaryModes n r := by
  intro mem
  obtain ⟨aux, _, entry⟩ := Finset.mem_map.mp mem
  have value := congrArg Fin.val entry
  change n + aux.val = port.val at value
  omega

/-- The full set of modes used at an occupied set of physical ports. -/
def borderedPrincipalSupport {n : ℕ} (r : ℕ) (support : Finset (Fin n)) :
    Finset (Fin (n + r)) :=
  support.map (borderedPhysicalOrder n r).toEmbedding ∪ borderedAuxiliaryModes n r

/-- The bordered support has `r` more elements than the support. -/
theorem borderedPrincipalSupport_card {n : ℕ} (r : ℕ) (support : Finset (Fin n)) :
    (borderedPrincipalSupport r support).card = support.card + r := by
  have disjoint : Disjoint (support.map (borderedPhysicalOrder n r).toEmbedding)
      (borderedAuxiliaryModes n r) := by
    refine Finset.disjoint_left.mpr ?_
    intro x hphysical haux
    obtain ⟨port, _, rfl⟩ := Finset.mem_map.mp hphysical
    exact borderedPhysicalOrder_notMem_auxiliary n r port haux
  rw [borderedPrincipalSupport, Finset.card_union_of_disjoint disjoint, Finset.card_map]
  simp [borderedAuxiliaryModes]

/-- A physical port lies in the bordered support exactly when it lies in the support. -/
theorem borderedPrincipalSupport_mem_physical {n : ℕ} (r : ℕ)
    (support : Finset (Fin n)) (port : Fin n) :
    Fin.castAdd r port ∈ borderedPrincipalSupport r support ↔ port ∈ support := by
  have hmap : Fin.castAdd r port ∈ support.map (borderedPhysicalOrder n r).toEmbedding ↔
      port ∈ support := Finset.mem_map' _
  have haux : Fin.castAdd r port ∉ borderedAuxiliaryModes n r :=
    borderedPhysicalOrder_notMem_auxiliary n r port
  simp [borderedPrincipalSupport, hmap, haux]

/-- Every auxiliary port lies in the bordered support. -/
theorem borderedPrincipalSupport_mem_auxiliary {n : ℕ} (r : ℕ)
    (support : Finset (Fin n)) (aux : Fin r) :
    Fin.natAdd n aux ∈ borderedPrincipalSupport r support := by
  apply Finset.mem_union_right
  exact Finset.mem_map.mpr ⟨aux, Finset.mem_univ _, rfl⟩

/-- The occupied bordered coefficient is the increasing principal Pfaffian
with all auxiliary modes retained. -/
theorem borderedGaussianCoefficient_eq_liftedPfaffian
    {K : Type} [Field K] {n r : ℕ}
    (scalar : K) (quadratic : Matrix (Fin n) (Fin n) K) (linear : Fin n → Fin r → K)
    (support : Finset (Fin n)) :
    borderedGaussianCoefficient scalar quadratic linear support =
      scalar * pfaffianSet (fun i j => borderedQuadratic quadratic linear i j)
        (borderedPrincipalSupport r support) := by
  let full := borderedPrincipalSupport r support
  have size : full.card = support.card + r := borderedPrincipalSupport_card r support
  let index : Fin (support.card + r) → Fin (n + r) :=
    Fin.addCases (fun i => Fin.castAdd r (support.orderEmbOfFin rfl i)) (Fin.natAdd n)
  have inFull : ∀ i, index i ∈ full := by
    intro i
    cases i using Fin.addCases with
    | left i =>
        simpa only [index, full, Fin.addCases_left, borderedPrincipalSupport_mem_physical] using
          support.orderEmbOfFin_mem rfl i
    | right i =>
        simpa only [index, Fin.addCases_right] using borderedPrincipalSupport_mem_auxiliary r support i
  have ordered : StrictMono index := by
    intro i j hij
    cases i using Fin.addCases with
    | left i =>
        cases j using Fin.addCases with
        | left j =>
            simp only [index, Fin.addCases_left]
            exact (support.orderEmbOfFin rfl).strictMono (show i < j from hij)
        | right j =>
            have hi := (support.orderEmbOfFin rfl i).isLt
            simp only [index, Fin.addCases_left, Fin.addCases_right]
            change (support.orderEmbOfFin rfl i).val < n + j.val
            omega
    | right i =>
        cases j using Fin.addCases with
        | left j =>
            exfalso
            change support.card + i.val < j.val at hij
            have hj := j.isLt
            omega
        | right j =>
            simp only [index, Fin.addCases_right]
            change n + i.val < n + j.val
            change support.card + i.val < support.card + j.val at hij
            omega
  have index_eq := Finset.orderEmbOfFin_unique size inFull ordered
  change borderedGaussianCoefficient scalar quadratic linear support = scalar *
    pfaffianSet (fun i j => borderedQuadratic quadratic linear i j) full
  unfold borderedGaussianCoefficient
  by_cases odd : (support.card + r) % 2 = 1
  · rw [ite_eq_left odd, pfaffianSet_zero_of_odd _ _ (by rw [size]; exact Nat.odd_iff.mpr odd),
      mul_zero]
  · have even : Even (support.card + r) := Nat.not_odd_iff_even.mp
        (fun h => odd (Nat.odd_iff.mp h))
    rw [ite_eq_right odd, pfaffianSet_eq_orderEmbOfFin _ _ size even, ← index_eq]
    congr 1
    change pfaffian (borderedOccupiedQuadratic quadratic linear support) =
      pfaffian (fun i j => borderedQuadratic quadratic linear (index i) (index j))
    congr 1
    funext i j
    cases i using Fin.addCases <;> cases j using Fin.addCases <;>
      simp [index, borderedOccupiedQuadratic, borderedQuadratic, occupiedQuadratic]

/-- A bordered Gaussian coefficient table satisfies the matchgate identities. -/
theorem caiFuMatchgateIdentities_borderedGaussianCoefficient
    {K : Type} [Field K] [CharZero K] {n r : ℕ}
    (scalar : K) (quadratic : Matrix (Fin n) (Fin n) K) (linear : Fin n → Fin r → K)
    (skew : ∀ i j, quadratic j i = -quadratic i j) :
    CaiFuMatchgateIdentities (borderedGaussianCoefficient scalar quadratic linear) := by
  have identity := (caiFuMatchgateIdentities_pfaffianSet
    (fun i j => borderedQuadratic quadratic linear i j)
    (borderedQuadratic_skew quadratic linear skew)).restrict
      (borderedPhysicalOrder n r) (borderedAuxiliaryModes n r)
      (borderedPhysicalOrder_notMem_auxiliary n r)
  convert identity.scale scalar using 1
  funext support
  exact borderedGaussianCoefficient_eq_liftedPfaffian scalar quadratic linear support

/-- A signature with an ordinary bordered matchgate chart satisfies the matchgate identities. -/
theorem OrdinaryBorderedMatchgateChart.matchgate_identities
    {P : Presentation 2} {signature : Statement.Signature P.K 2}
    (chart : OrdinaryBorderedMatchgateChart P signature) :
    CaiFuMatchgateIdentities (caiFuMatchgateOccupiedTable P signature) := by
  let : CharZero P.K := Algebra.charZero_of_charZero ℚ P.K
  convert caiFuMatchgateIdentities_borderedGaussianCoefficient
    chart.scalar chart.quadratic chart.linear chart.skew using 1
  funext support
  let assignment : Fin signature.arity → Fin 2 := fun port => if port ∈ support then 1 else 0
  have hsupport : occupiedBooleanPorts assignment = support := by
    ext port
    by_cases h : port ∈ support <;> simp [occupiedBooleanPorts, assignment, h]
  exact (chart.coefficients assignment).trans (congrArg _ hsupport)

end

end SymPlGH.Bridge
