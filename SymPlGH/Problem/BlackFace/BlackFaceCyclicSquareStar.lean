module

public import SymPlGH.Problem.BlackFace.BlackFaceSquareCharts
public import SymPlGH.Problem.BlackFace.BlackFaceCyclicCap
public import SymPlGH.Problem.BlackFace.BlackFaceMarkedPoint

/-!
# The ordered inverse-square star in the cyclic palette

The input has two incidences and the output has the complementary
number of incidences. The private opposite-shore centre carries
one whole period. The unused third leaf contributes its colour
count. The exact table has the original square-class support.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH.Envelope SymPlGH.TwoSorted FieldReaderCycle
open SymPlGH.TwoSorted.MarkedRectangularOperator SymPlGH.TwoSorted.ResidueBoundaryGadget
open scoped Classical BigOperators Matrix

variable {q : ℕ} {H P : Presentation q q} (R : ResiduePalette P)
    (period : ℕ) (wide : 2 ≤ period)
    (leftPeriod : R.leftOrder ∣ period) (rightPeriod : R.rightOrder ∣ period)
    {grade : R.PortCurrent} (perLeft : shoreComponent R false grade = -2)

local notation "one[" x "]" => (fun _ : Fin 1 => x)
local notation "LeftCut" => operatorContour one[false] one[false]

def squareStarCopies : Fin 3 → ℕ := ![2,period-2,0]

private theorem squareStar_degree (i : Fin 3) :
    (signedStarPlane (squareStarCopies period)).val.leftDegree i = squareStarCopies period i := by
  let base : GraphCode := ⟨3,1,[(0,0),(1,0),(2,0)]⟩
  change (base.replicateEdgeOccurrences (squareStarCopies period)).leftDegree i = _
  rw [GraphCode.leftDegree_replicateEdgeOccurrences]
  have same : Finset.univ.filter (fun e : Fin 3 => (base.edges.get e).1 = (i : ℕ)) = {i} := by
    ext j
    fin_cases i <;> fin_cases j <;> decide
  change ∑ e ∈ Finset.univ.filter (fun e : Fin 3 => (base.edges.get e).1 = (i : ℕ)),
    squareStarCopies period e = squareStarCopies period i
  rw [same,Finset.sum_singleton]

include wide in
theorem squareStar_weight : (∑ i, squareStarCopies period i) = period := by
  rw [Fin.sum_univ_three]
  change 2 + (period-2) + 0 = period
  omega

include wide rightPeriod in
def squareStar := signedStarResidueGadget R (squareStarCopies period)
  (by rwa [squareStar_weight period wide])

theorem squareStar_balance : (squareStar R period wide rightPeriod).LastMarkedPortBalanced := by
  constructor
  · intro i last
    have atLast : i = (2 : Fin 3) := (Sum.inl.inj last).symm
    subst i
    change 0 ≡ (signedStarPlane (squareStarCopies period)).val.leftDegree (2 : Fin 3) [MOD R.leftOrder]
    rw [squareStar_degree]
    rfl
  · intro i last
    change Sum.inl (2 : Fin 3) = Sum.inr i at last
    cases last

theorem square_star_contour : (fun _ : Fin 3 => false) ∘ (Fin.castAdd 1 : Fin 2 → Fin 3) = LeftCut := by
  funext i
  fin_cases i <;> rfl

def squareStarGraph : ResidueBoundaryGadget R LeftCut :=
  square_star_contour ▸ (squareStar R period wide rightPeriod).forgetLastMarkedPort
    (squareStar_balance R period wide rightPeriod)

theorem squareStar_current (i : Fin 2) : (squareStarGraph R period wide rightPeriod).portCurrent i =
    (↑(squareStarCopies period (Fin.castAdd 1 i)),↑(squareStarCopies period (Fin.castAdd 1 i))) := by
  unfold squareStarGraph
  rw [castMarkedWord_current]
  change R.currentAt ((signedStarPlane (squareStarCopies period)).val.leftDegree (Fin.castAdd 1 i)) [] [] = _
  rw [squareStar_degree]
  simp [ResiduePalette.currentAt]

include leftPeriod perLeft in
/-- The original two left ports retain their order and prescribed
charge on the physical star. -/
def checkerboardCyclicSquareStar : MarkedRectangularOperator R one[false] one[false] one[grade] one[grade] where
  gadget := squareStarGraph R period wide rightPeriod
  entry i := by
    rw [squareStar_current]
    fin_cases i
    change 2 + grade.1 = (0 : ZMod R.leftOrder)
    rw [show grade.1 = -2 from perLeft,add_neg_cancel]
  exit i := by
    rw [squareStar_current]
    fin_cases i
    change ((period-2 : ℕ) : ZMod R.leftOrder) - grade.1 = 0
    have degree : ((period-2 : ℕ) : ZMod R.leftOrder) + ((2 : ℕ) : ZMod R.leftOrder) = 0 := by
      rw [← Nat.cast_add,Nat.sub_add_cancel wide]
      exact (ZMod.natCast_eq_zero_iff _ _).mpr leftPeriod
    rw [show grade.1 = -2 from perLeft,sub_neg_eq_add]
    exact degree

private theorem squareStar_pinned (a x : Fin q) :
    (squareStarGraph R period wide rightPeriod).tensor ![.inl a,.inl x] =
      (q : P.field.K) * ∑ z : Fin q, P.block a z^2 * P.block x z^(period-2) := by
  unfold squareStarGraph
  rw [castMarkedWord_tensor,forgetLastMarkedPort_tensor,Fintype.sum_sum_type]
  have fixed (w : Fin q) : (squareStar R period wide rightPeriod).tensor
      (Fin.append ![Sum.inl a,Sum.inl x] one[Sum.inl w]) =
        ∑ z : Fin q, P.block a z^2 * P.block x z^(period-2) := by
    have pins : Fin.append (![Sum.inl a,Sum.inl x] : Fin 2 → Fin q ⊕ Fin q) one[Sum.inl w] =
        fun i => Sum.inl ((![a,x,w] : Fin 3 → Fin q) i) := by
      funext i
      fin_cases i <;> rfl
    rw [pins,squareStar,signedStarResidueGadget_tensor]
    apply Finset.sum_congr rfl
    intro z _
    rw [Fin.prod_univ_three]
    change P.block a z^2 * P.block x z^(period-2) * P.block w z^0 = _
    simp only [pow_zero,mul_one]
  have outside (w : Fin q) : (squareStar R period wide rightPeriod).tensor
      (Fin.append ![Sum.inl a,Sum.inl x] one[Sum.inr w]) = 0 := by
    rw [ResidueBoundaryGadget.tensor,ite_eq_right]
    intro fits
    have bad := fits (2 : Fin 3)
    change true = false at bad
    cases bad
  simp [fixed,outside,nsmul_eq_mul]

/-- The table is read in input-then-output boundary order. -/
theorem checkerboardCyclicSquareStar_raw (a x : Fin q) :
    (checkerboardCyclicSquareStar R period wide leftPeriod rightPeriod perLeft).table one[Sum.inl x] one[Sum.inl a] =
      (q : P.field.K) * ∑ z : Fin q, P.block a z^2 * P.block x z^(period-2) := by
  change (squareStarGraph R period wide rightPeriod).tensor (operatorContour one[Sum.inl a] one[Sum.inl x]) = _
  have pins : operatorContour one[Sum.inl a] one[Sum.inl x] =
      (![.inl a,.inl x] : Fin 2 → Fin q ⊕ Fin q) := by
    funext i
    fin_cases i <;> rfl
  rw [pins,squareStar_pinned]

variable (embed : H.field.K →+* P.field.K) (edgeScalar : P.field.K)
    (block : ∀ x y, P.block x y = edgeScalar * embed (H.block x y))
    (torsion : ∀ x y, H.block x y ^ period = 1)
    (hadamard : Matrix.IsHadamard (fun x y => H.field.complexEmbedding (H.block x y)))
    (conj : H.field.K →+* H.field.K)
    (compatible : ∀ z, H.field.complexEmbedding (conj z) = star (H.field.complexEmbedding z))
    (chart : FieldReaderClassChart conj (leftSquareRows H) q)

include wide torsion hadamard compatible in
private theorem squareComplement_reads (x z : Fin q) :
    H.block x z ^ (period-2) = conj (H.block x z ^ 2) := by
  have live : H.block x z ≠ 0 := by
    intro zero
    have root := torsion x z
    rw [zero,zero_pow (by omega : period ≠ 0)] at root
    exact zero_ne_one root
  have once : H.block x z * conj (H.block x z) = 1 := by
    apply H.field.complexEmbedding.injective
    rw [map_mul,map_one,compatible]
    exact Unitary.mul_star_self_of_mem (hadamard.apply_mem x z)
  have both : H.block x z ^ 2 * conj (H.block x z ^ 2) = 1 := by
    rw [map_pow,← mul_pow,once,one_pow]
  apply mul_left_cancel₀ (pow_ne_zero 2 live)
  rw [← pow_add,show 2+(period-2) = period by omega,torsion,both]

include wide block torsion hadamard compatible in
private theorem cyclicSquareStar_sum (a x : Fin q) :
    (∑ z : Fin q, P.block a z^2 * P.block x z^(period-2)) =
      edgeScalar^period * embed (fieldReaderGram conj (leftSquareRows H) a x) := by
  unfold fieldReaderGram
  rw [map_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro z _
  change _ = edgeScalar^period * embed (H.block a z^2 * conj (H.block x z^2))
  have factors : edgeScalar^2 * edgeScalar^(period-2) = edgeScalar^period := by
    rw [← pow_add,show 2+(period-2) = period by omega]
  rw [block a z,block x z,mul_pow,mul_pow,← map_pow,← map_pow,
    squareComplement_reads period wide torsion hadamard conj compatible,map_mul,← factors]
  ring

include block torsion hadamard compatible chart in
/-- The exact star entry pairs the input square phase with the
inverse phase of its output in the same physical class. -/
theorem checkerboardCyclicSquareStar_table (a x : Fin q) :
    (checkerboardCyclicSquareStar R period wide leftPeriod rightPeriod perLeft).table one[Sum.inl x] one[Sum.inl a] =
      if fieldReaderClass (leftSquareRows H) x = fieldReaderClass (leftSquareRows H) a then
        checkerboardCyclicFaceCapScale (P := P) period edgeScalar *
          (embed (fieldReaderPhase conj (leftSquareRows H) q a) *
            (embed (fieldReaderPhase conj (leftSquareRows H) q x))⁻¹)
      else 0 := by
  rw [checkerboardCyclicSquareStar_raw,cyclicSquareStar_sum period wide embed edgeScalar block torsion hadamard conj compatible,
    chart.gram]
  by_cases same : fieldReaderClass (leftSquareRows H) x = fieldReaderClass (leftSquareRows H) a
  · simp only [ite_eq_left same,ite_eq_left same.symm,map_mul,map_natCast,chart.mappedConjugatePhase_eq_inv embed]
    unfold checkerboardCyclicFaceCapScale
    ring
  · simp only [ite_eq_right same,ite_eq_right (Ne.symm same),map_zero,mul_zero]

end SymPlGH.Record
