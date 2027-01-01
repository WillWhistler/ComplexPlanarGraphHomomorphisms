module

public import SymPlGH.Problem.Binary.BinaryFiniteType
public import SymPlGH.Problem.TwoSorted.TwoSortedFieldedFiniteFrame
public import SymPlGH.Problem.Reverse.ReverseFaceMomentValue
public import SymPlGH.Problem.Twin.TwinSplitGramCertificate
public import SymPlGH.Reduction.StructuredFiniteQueryFP

/-!
# A marked projecting block with a finite CSP frame

The binary generator of the same marked language gives the block's
entry ratios. Its finite CSP frame supplies both the conjugate bundle
for the paid face query and a checked evaluator for that query.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.ProjectingSpider

open SymPlGH SymPlGH.Problem SymPlGH.Complexity.Structured SymPlGH.Reduction.Exact
open SymPlGH.TwoSorted SymPlGH.ConjugateInterpolation PlanarHom.Complexity
open scoped Classical Matrix BigOperators

set_option backward.isDefEq.respectTransparency false

variable {q : ℕ} (Q : Presentation q q) (P : ProjectingHalf q)
    (B : Matrix (Fin q) (Fin q) ℂ)
    (conjugate : Q.field.K →+* Q.field.K)
    (compatible : ∀ a, Q.field.complexEmbedding (conjugate a) = star (Q.field.complexEmbedding a))
    (triangle : TriangleLaw P.H B) (unitary : Bᴴ * B = 1)
    (readBlock : Matrix.map Q.block Q.field.complexEmbedding = P.scale • B)

include compatible triangle unitary readBlock in
private theorem projectedBlock_unit (i j : Fin q) :
    Q.block i j * conjugate (Q.block i j) = 1 := by
  let chart : Matrix.unitaryGroup (Fin q) ℂ :=
    ⟨B,Matrix.mem_unitaryGroup_iff'.mpr unitary⟩
  let changeBasis := Unitary.conjStarAlgAut ℂ (Matrix (Fin q) (Fin q) ℂ) chart
  let D := Matrix.diagonal (fun c => star (P.scale * B i c))
  have read : P.slice i = changeBasis D := P.slice_eq_of_triangleLaw B triangle i
  have unit : P.slice i * star (P.slice i) = 1 := P.slice_unitary_right i
  rw [read,← map_star,← map_mul] at unit
  have product : D * star D = 1 := changeBasis.injective (unit.trans (map_one changeBasis).symm)
  have entry : Q.field.complexEmbedding (Q.block i j) = P.scale * B i j :=
    congrArg (fun M : Matrix (Fin q) (Fin q) ℂ => M i j) readBlock
  apply Q.field.complexEmbedding.injective
  rw [map_mul,compatible,entry,map_one]
  have diagonal := congrArg (fun M : Matrix (Fin q) (Fin q) ℂ => M j j) product
  simpa only [D,Matrix.star_eq_conjTranspose,Matrix.diagonal_conjTranspose,
    Matrix.diagonal_mul_diagonal,Matrix.diagonal_apply_eq,Pi.star_apply,star_star,
    Matrix.one_apply_eq,mul_comm] using diagonal

include compatible triangle unitary readBlock in
/-- Finite-order entry ratios on the normalized block supply an even
period for its conjugate bundle and determine the exact field factor. -/
theorem exists_conjugateBundle_of_blockRatios
    (ratios : HasTorsionRatios (fun a : Fin q × Fin q => Q.block a.1 a.2)) (base : Fin q) :
    ∃ (period : ℕ) (factor : Q.field.Kˣ), 2 ≤ period ∧ Even period ∧
      (factor : Q.field.K) = (Q.block base base ^ period)⁻¹ ∧
      Matrix.map Q.block conjugate = (factor : Q.field.K) •
        (PlanarHom.TwoTerminal.parallelEdges (period-1)).signature Q.block (fun _ => 1) := by
  have unit := projectedBlock_unit Q P B conjugate compatible triangle unitary readBlock
  have live (i j : Fin q) : Q.block i j ≠ 0 := by
    intro zero
    have law := unit i j
    rw [zero,zero_mul] at law
    exact zero_ne_one law
  choose order positive root using fun a : Fin q × Fin q =>
    isOfFinOrder_iff_pow_eq_one.mp (ratios a (base,base) (live a.1 a.2) (live base base))
  let product := ∏ a, order a
  have productPositive : 0 < product := Finset.prod_pos (fun _ _ => positive _)
  let period := 2 * product
  have large : 2 ≤ period := by dsimp [period]; omega
  have power (i j : Fin q) : Q.block i j ^ period = Q.block base base ^ period := by
    have divides : order (i,j) ∣ period :=
      dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem order (Finset.mem_univ (i,j))) _
    obtain ⟨t,ht⟩ := divides
    apply (div_eq_one_iff_eq (pow_ne_zero period (live base base))).mp
    rw [← div_pow,ht,pow_mul,root (i,j),one_pow]
  let fee := Units.mk0 (Q.block base base ^ period)⁻¹ (inv_ne_zero (pow_ne_zero _ (live base base)))
  refine ⟨period,fee,large,even_two_mul product,rfl,?_⟩
  rw [PlanarHom.TwoTerminal.signature_parallelEdges]
  ext i j
  change conjugate (Q.block i j) = (Q.block base base ^ period)⁻¹ * Q.block i j ^ (period-1)
  apply mul_left_cancel₀ (live i j)
  rw [unit,← power i j,← mul_assoc,mul_comm (Q.block i j) _,mul_assoc,← pow_succ',
    Nat.sub_add_cancel (by omega : 1 ≤ period),inv_mul_cancel₀ (pow_ne_zero _ (live i j))]

end SymPlGH.ProjectingSpider
