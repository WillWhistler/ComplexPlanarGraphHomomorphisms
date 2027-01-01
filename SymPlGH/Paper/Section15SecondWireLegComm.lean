module

public import SymPlGH.Paper.Section15SecondWireReads
public import SymPlGH.Paper.Section15BundlesLabelsActString
public import SymPlGH.Evaluation.Odd.Record.CellPin.CellPinClassPairs
public import SymPlGH.Evaluation.Odd.Structure.OuterCellTrace

/-!
# Lemma 15.68 for `J′`: the loops commute with the blocks of the cut of `M′`

The blocks of the passage of the coarse classes through `V` out of the distinguished classes are outer corners: on the
right shore the right outer corner of the target class, the transported projection onto the colours of that class
(Theorem 15.11, the blocks into the reference class); on the left shore the left outer corner of a permuted class, the
transposed block of the left chart out of its point (Theorem 15.11, the blocks out of the copied point are diagonal).
These commute with the coordinates of the loops of both orders (Lemma 15.61). The block of the cut
`M′ = r(p_c)(𝒩 ⊗ V)` at a list `g` is `vM B_g`, `B_g = (B_{a→g₀} B_{b→g₁})^*` a product of such blocks, so it commutes
with `1 ⊗ ŵ` on `V` for every coordinate `w` of a loop.

Paper: Lemma 15.68; Theorem 15.11; Lemma 15.61.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 1024

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd SymPlGH.TwoSorted
  SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
open scoped Matrix Kronecker

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

section OutBlocks

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {charts : DoubleHadamardCharts D.presentation pair.rightSupport pair.leftSupport}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (M : pair.ShoreMatrices C finite charts)

/-- **The block of `O_L` on `V` out of the copied point is a left outer corner**, through a permutation of the left
classes: the transposed block of the left chart out of its point, diagonal by Theorem 15.11. -/
theorem shoreL1_leftBlock_refOut :
    ∃ σ : Equiv.Perm (Fin (Fintype.card (Fin q) / pair.leftSupport.card)),
      ∀ l : Fin (Fintype.card (Fin q) / pair.leftSupport.card),
        passageBlock (M.L1.pass false) charts.left.referenceClass l =
          fineLeftOuter charts.right charts.left (σ l) := by
  obtain ⟨-, entL⟩ := pair.complexEntrance_of_cyclic C finite charts
  obtain ⟨σ, hσ⟩ := charts.left.exists_perm_passageBlock_ref_out charts.leftForm M.hadamard.transpose
    (fun k _ _ h => entL.pointBlock_offDiag k h)
  have hC := (pair.classRefinement M.hadamard charts).2.2.1
  refine ⟨σ, fun l => ?_⟩
  rw [M.L1_leftBlock, hσ l, Matrix.diagonal_transpose]
  ext x z
  rw [fineLeftOuter_apply hC, Matrix.diagonal_apply]
  by_cases h : x = z
  · subst h; simp
  · simp [h]

/-- **The block of `O_R` on `V` out of the copied point into a class is the right outer corner of that class**: the
transported projection onto the colours of the class (Theorem 15.11). -/
theorem shoreL1_rightBlock_refOut (r : Fin (Fintype.card (Fin q) / pair.rightSupport.card)) :
    passageBlock (M.L1.pass true) charts.right.referenceClass r = fineRightOuter charts.right charts.left r := by
  have hD := (pair.classRefinement M.hadamard charts).2.2.2.1
  erw [M.L1_rightBlock]
  rw [charts.right.passageBlock_chargedPassage_ref_into charts.rightForm M.hadamard r,
    OddSupportPair.ShoreMatrices.transport_classDiag_eq_fineRightOuter hD]

end OutBlocks

section Loops

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : SymPlGH.Evaluation.Odd.Record.ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period}
  {finite : C.HasFiniteRawType} [Nonempty pair.rightSupport] [Nonempty pair.leftSupport]
  {M : pair.ShoreMatrices C finite S.charts} (d : FineCodeData M.X S.charts.right S.charts.left)
  {pc : CodeFamily.Tup (shoreFamily M) bundleSort → ℂ}

local notation "G" => CodeFamily.Tup (shoreFamily M) bundleSort

/-- The blocks of the passage of the coarse classes through `V` out of the distinguished classes are Hermitian and
commute with the coordinates of a loop of either order. -/
theorem loopHat_comm_L1_refOut (b : Bool) (w : stringWire d (loopWord b)) (s : Bool) (x : (shoreFamily M).X s)
    (hx : (s = false ∧ HEq x S.charts.left.referenceClass) ∨ (s = true ∧ HEq x S.charts.right.referenceClass))
    (x' : (shoreFamily M).X s) :
    loopHat d b w * passageBlock (M.L1.pass s) x x' = passageBlock (M.L1.pass s) x x' * loopHat d b w ∧
      (passageBlock (M.L1.pass s) x x')ᴴ = passageBlock (M.L1.pass s) x x' := by
  have hC := (pair.classRefinement M.hadamard S.charts).2.2.1
  have hD := (pair.classRefinement M.hadamard S.charts).2.2.2.1
  rcases hx with ⟨rfl, hx⟩ | ⟨rfl, hx⟩
  · obtain rfl := eq_of_heq hx
    obtain ⟨σ, hσ⟩ := shoreL1_leftBlock_refOut M
    rw [hσ x']
    exact ⟨loopHat_comm_leftOuter d S.charts.rightForm S.charts.leftForm M.hadamard hC hD b w (σ x'),
      fineLeftOuter_conjTranspose S.charts.right S.charts.left hC (σ x')⟩
  · obtain rfl := eq_of_heq hx
    rw [shoreL1_rightBlock_refOut M x']
    exact ⟨loopHat_comm_rightOuter d S.charts.rightForm S.charts.leftForm M.hadamard hC hD b w x',
      fineRightOuter_conjTranspose S.charts.right S.charts.left x'⟩

/-- **The block of the cut of `M′` at a list is a matrix of `V` commuting with the loops**: at the place
`p_c = e_(a, b)`, `legBlockV p_c g = vM B` with `B = (B_{a→g₀} B_{b→g₁})^*`, which commutes with the coordinates of the
loops of both orders. -/
theorem legBlockV_eq_vM (hpc : IsPlace M bundleSort pc) (g : G) :
    ∃ B : Matrix (Fin q) (Fin q) ℂ, (∀ (b : Bool) (w : stringWire d (loopWord b)),
      loopHat d b w * B = B * loopHat d b w) ∧ legBlockV pc g = vM B := by
  have hM := shoreFamily_mixedLiteral (M := M)
  obtain ⟨lnum, rnum, hl, hr, a, b', ha, hb, rfl⟩ := hpc
  have hl0 : lnum = 0 := by
    fin_cases lnum
    · rfl
    · exact absurd hl (by decide)
  have hr1 : rnum = 1 := by
    fin_cases rnum
    · exact absurd hr (by decide)
    · rfl
  subst hl0 hr1
  have hlt : (0 : Fin 2) < 1 := by decide
  set c₀ : G := bundleTupOf a b' with hc₀
  have hpcv : ∀ z : G, place (shoreFamily M) bundleSort 0 1 a b' z = if z = c₀ then 1 else 0 := by
    intro z
    rw [place_apply (F := shoreFamily M) (sort := bundleSort) hlt a b' z]
    by_cases h : z = c₀
    · subst h; simp [hc₀, bundleTupOf]
    · have : ¬ (z 0 = a ∧ z 1 = b') := fun ⟨h0, h1⟩ => h (bundleTup_ext z c₀ h0 h1)
      by_cases h0 : z 0 = a
      · simp [h, h0, show ¬ z 1 = b' from fun h1 => this ⟨h0, h1⟩]
      · simp [h, h0]
  set Pf := passageBlock (M.L1.pass false) a (g 0) with hPf
  set Pt := passageBlock (M.L1.pass true) b' (g 1) with hPt
  refine ⟨(Pf * Pt)ᴴ, fun b w => ?_, ?_⟩
  · obtain ⟨h0, e0⟩ := loopHat_comm_L1_refOut d b w false a (Or.inl ⟨rfl, ha⟩) (g 0)
    obtain ⟨h1, e1⟩ := loopHat_comm_L1_refOut d b w true b' (Or.inr ⟨rfl, hb⟩) (g 1)
    rw [Matrix.conjTranspose_mul, e0, e1, ← Matrix.mul_assoc, h1, Matrix.mul_assoc, h0, ← Matrix.mul_assoc]
  · set Fp := (shoreFamily M).framePassage ((shoreKindCharts M).strCarrier [true]) bundleSort with hFp
    have hblk : ∀ c c' : strType q [true], Fp (c', c₀) (g, c) = (Pf * Pt) c'.1 c.1 := by
      intro c c'
      have e := passageBlock_framePassage_pair ((shoreKindCharts M).strCarrier [true]) c₀ g
      rw [strCarrier_true_block, strCarrier_true_block, vM_mul] at e
      exact congrFun (congrFun e c') c
    ext c c'
    have hA := adjRight_bundle_apply hM ((shoreKindCharts M).strCarrier [true])
      (place (shoreFamily M) bundleSort 0 1 a b') g c g c'
    simp only [legBlockV, Matrix.of_apply, hA, ite_true, hpcv, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, ← hFp, hblk, vM, Matrix.conjTranspose_apply]

/-- **The cut `M′` commutes with `1 ⊗ ŵ` on `V`** (Lemma 15.68): every block `legBlockV p_c g` of the cut commutes with
the right action on `V` of every coordinate of a loop of either order. -/
theorem legBlockV_loopHat_comm (hpc : IsPlace M bundleSort pc) (b : Bool) (g : G) (w : stringWire d (loopWord b)) :
    legBlockV pc g * vM (loopHat d b w) = vM (loopHat d b w) * legBlockV pc g := by
  obtain ⟨B, hB, hBe⟩ := legBlockV_eq_vM d hpc g
  rw [hBe, vM_mul, vM_mul, hB]

/-- The blocks of the cut of `M′` commute with the right action on `V` of the coordinates of the loop of order
`false`. -/
theorem legBlockV_loopHat_false_comm (hpc : IsPlace M bundleSort pc) :
    ∀ (g : G) (w : stringWire d (loopWord false)),
      legBlockV pc g * vM (loopHat d false w) = vM (loopHat d false w) * legBlockV pc g :=
  fun g w => legBlockV_loopHat_comm d hpc false g w

end Loops

end SymPlGH.Paper.Section15Steps
