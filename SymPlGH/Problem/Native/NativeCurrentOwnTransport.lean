module

public import SymPlGH.Core.Checkerboard.CheckerboardReturnCurrentConstruction
public import SymPlGH.Core.OldCarrierDiagonalNaturality
public import SymPlGH.Problem.Checkerboard.CheckerboardMatrixCopyAlgebra
public import SymPlGH.Problem.Native.NativeCarriedCurrentCharts
public import SymPlGH.Problem.Native.NativeMatrixReaderNaturality

/-!
# The own passage through a whole old carrier

The left and right lifts of a saturated current are formed by
multiplying the original carrier matrix with a physical diagonal.
The old cable intertwines these multiplications and the physical
diagonal. Cancelling the output right lift gives the passage square
between the two different current charts.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open SymPlGH.CopyPartition Matrix
open scoped Matrix Kronecker

variable {D : Type}

private theorem carrierSquare_iff_blocks [Fintype D] [DecidableEq D]
    {X Y : Type*} [Fintype X] [Fintype Y]
    (A : Matrix (X × D) (D × X) ℂ) (B : Matrix (Y × D) (D × Y) ℂ)
    (input output : Matrix Y X ℂ) :
    B * ((1 : Matrix D D ℂ) ⊗ₖ input) = (output ⊗ₖ (1 : Matrix D D ℂ)) * A ↔
      ∀ a b, passageBlock B a b * input = output * passageBlock A a b := by
  have inRead (y : Y) (a b : D) (x : X) :
      (B * ((1 : Matrix D D ℂ) ⊗ₖ input)) (y,a) (b,x) = (passageBlock B a b * input) y x := by
    simp [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.one_apply, passageBlock, mul_ite, ite_mul]
  have outRead (y : Y) (a b : D) (x : X) :
      ((output ⊗ₖ (1 : Matrix D D ℂ)) * A) (y,a) (b,x) = (output * passageBlock A a b) y x := by
    simp [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.one_apply, passageBlock, mul_ite, ite_mul]
  constructor
  · intro square a b
    ext y x
    rw [← inRead, ← outRead, square]
  · intro blocks
    ext ⟨y,a⟩ ⟨b,x⟩
    rw [inRead, outRead, blocks]

private theorem successiveCarrierPassage_chartBlocks [Fintype D]
    {X₀ X₁ Y₀ Y₁ : Type*} [Fintype X₀] [Fintype X₁] [Fintype Y₀] [Fintype Y₁]
    (A : Matrix (X₀ × D) (D × X₀) ℂ) (B : Matrix (X₁ × D) (D × X₁) ℂ)
    (C : Matrix (Y₀ × D) (D × Y₀) ℂ) (E : Matrix (Y₁ × D) (D × Y₁) ℂ)
    (J₀ K₀ : Matrix X₀ Y₀ ℂ) (J₁ K₁ : Matrix X₁ Y₁ ℂ)
    (left : ∀ a b, passageBlock A a b * J₀ = K₀ * passageBlock C a b)
    (right : ∀ a b, passageBlock B a b * J₁ = K₁ * passageBlock E a b)
    (a b : D) :
    passageBlock (successiveCarrierPassage A B) a b * (J₀ ⊗ₖ J₁) =
      (K₀ ⊗ₖ K₁) * passageBlock (successiveCarrierPassage C E) a b := by
  simp only [passageBlock_successiveCarrierPassage, Matrix.sum_mul, Matrix.mul_sum,
    ← Matrix.mul_kronecker_mul, left, right]

variable {I M : Type} [Fintype I] [DecidableEq I] [Fintype D] [DecidableEq D] [Fintype M] [DecidableEq M]

local notation "Id" => (1 : Matrix D D ℂ)
local notation "δ" => (coordinateCopy (C := I))
local notation "μ" => (matrixHostProductMatrix : Matrix (I × I) ((I × I) × (I × I)) ℂ)

/-- The whole old carrier passes through the source and target
own passages. Their charts have the same normalization and read the
actual row and column multiplications on the original host. -/
theorem oldCarrierCurrent_ownPassage_transport
    (A : Matrix (I × D) (D × I) ℂ) (iso : Aᴴ * A = 1) (coiso : A * Aᴴ = 1)
    (hermitian : ∀ z i, (oldCarrierPassageBlock A z i).IsHermitian)
    (copy : let S := secondProbeExchange A
      MatrixPassNatural (successiveCablePassage S S) S δᴴ)
    (J K : Matrix (I × I) M ℂ) (beta : Matrix (M × D) (D × M) ℂ)
    (slide : mixedProbePassage A (oppositeProbePassage A) * (Id ⊗ₖ J) = (K ⊗ₖ Id) * beta)
    (scale : ℂ) (source target : Matrix (M × I) (I × M) ℂ)
    (sourceChart : checkerboardCurrentRightChart scale J * source = checkerboardCurrentLeftChart scale J)
    (targetChart : checkerboardCurrentRightChart scale K * target = checkerboardCurrentLeftChart scale K)
    (targetIso : (checkerboardCurrentRightChart scale K)ᴴ * checkerboardCurrentRightChart scale K = 1) :
    successiveCarrierPassage beta A * (Id ⊗ₖ source) = (target ⊗ₖ Id) * successiveCarrierPassage A beta := by
  let V := mixedProbePassage A (oppositeProbePassage A)
  have companion := passageBlock_rowResolution_of_companion (oppositeProbePassage A) A
    (oppositeProbePassage_unitary A iso coiso).2 (oppositeProbe_companion A hermitian)
  have mult := (matrixCarrierNaturality_iff_block (successiveCarrierPassage V V) V μ).mp
    (matrixHostProduct_naturalOf_middleCompanion A (oppositeProbePassage A) A (oppositeProbePassage A) companion)
  have diag := (matrixCarrierNaturality_iff_block A V δ).mp
    (oldCarrierTwoRail_coordinateCopy A (oldCarrierPhysicalColumn_mul_of_copyNatural A iso coiso copy))
  have fromInput := (carrierSquare_iff_blocks beta V J K).mp slide
  have leftChart (P : Matrix (I × I) M ℂ) : checkerboardCurrentLeftChart scale P = scale • (μ * (δ ⊗ₖ P)) := by
    calc
      _ = scale • checkerboardCurrentLeftChart 1 P := by simp [checkerboardCurrentLeftChart]
      _ = _ := congrArg (scale • ·) (matrixHostProduct_coordinateCopy_left P).symm
  have rightChart (P : Matrix (I × I) M ℂ) : checkerboardCurrentRightChart scale P = scale • (μ * (P ⊗ₖ δ)) := by
    calc
      _ = scale • checkerboardCurrentRightChart 1 P := by simp [checkerboardCurrentRightChart]
      _ = _ := congrArg (scale • ·) (matrixHostProduct_coordinateCopy_right P).symm
  refine (carrierSquare_iff_blocks _ _ _ _).2 fun a b => ?_
  let F := checkerboardCurrentRightChart scale K
  have left : passageBlock V a b * checkerboardCurrentLeftChart scale J =
      checkerboardCurrentLeftChart scale K * passageBlock (successiveCarrierPassage A beta) a b := by
    have move := successiveCarrierPassage_chartBlocks V V A beta δ δ J K diag fromInput a b
    rw [leftChart J, leftChart K, Matrix.mul_smul, Matrix.smul_mul, ← Matrix.mul_assoc, mult,
      Matrix.mul_assoc, move, ← Matrix.mul_assoc]
  have right : passageBlock V a b * checkerboardCurrentRightChart scale J =
      F * passageBlock (successiveCarrierPassage beta A) a b := by
    have move := successiveCarrierPassage_chartBlocks V V beta A J K δ δ fromInput diag a b
    rw [rightChart J, show F = _ from rightChart K, Matrix.mul_smul, Matrix.smul_mul,
      ← Matrix.mul_assoc, mult, Matrix.mul_assoc, move, ← Matrix.mul_assoc]
  have square : F * (passageBlock (successiveCarrierPassage beta A) a b * source) =
      F * (target * passageBlock (successiveCarrierPassage A beta) a b) := by
    rw [← Matrix.mul_assoc F, ← right, Matrix.mul_assoc, sourceChart, left,
      ← Matrix.mul_assoc F]
    exact congrArg (· * passageBlock (successiveCarrierPassage A beta) a b) targetChart.symm
  have cancel := congrArg (Fᴴ * ·) square
  simpa only [← Matrix.mul_assoc Fᴴ F, show Fᴴ * F = 1 from targetIso, Matrix.one_mul] using cancel

namespace NativeUniformCodeModel

open SymPlGH SymPlGH.Core SymPlGH.TwoSorted.MarkedRectangularOperator

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P} [Nonempty I]
  {side : Bool} {colour : I ↪ (Fin l ⊕ Fin r)} {embed : P.field.K →+* ℂ}
  (C : NativeUniformCodeModel R side colour embed)

local notation "Atom" => Fin C.split.blockCount
local notation "A₀" => C.split.codeAtom

omit [Fintype M] [DecidableEq M] in
/-- The transport of two based chart ranges intertwines their
canonical own passages on the original physical colour labels. -/
theorem carriedAtomProbeChart_ownTransport
    (root : Atom) (finite : (ResidueBoundaryGadget.rays R (neutralChannelWord side)).Finite)
    (V W : Matrix I I ℂ) (vIso : Vᴴ * V = 1) (wIso : Wᴴ * W = 1)
    (vAtom wAtom : Equiv.Perm Atom)
    (sourceAtoms : ∀ a, V * A₀ a * Vᴴ = A₀ (vAtom a))
    (targetAtoms : ∀ a, W * A₀ a * Wᴴ = A₀ (wAtom a))
    (classes : Setoid I) (size : ℕ) (live : 0 < size)
    (sizes : ∀ i, (matrixAverageClass classes i).card = size)
    (average : A₀ root = (matrixClassAverage classes).map Complex.ofReal)
    (vClass wClass : Equiv.Perm (Quotient classes))
    (sourceComponents : ∀ i j, Quotient.mk classes i ≠ vClass (Quotient.mk classes j) → V i j = 0)
    (targetComponents : ∀ i j, Quotient.mk classes i ≠ wClass (Quotient.mk classes j) → W i j = 0)
    (A : Matrix (I × D) (D × I) ℂ) (iso : Aᴴ * A = 1) (coiso : A * Aᴴ = 1)
    (hermitian : ∀ z i, (oldCarrierPassageBlock A z i).IsHermitian)
    (copy : let S := secondProbeExchange A
      MatrixPassNatural (successiveCablePassage S S) S δᴴ)
    (beta : Matrix (Atom × D) (D × Atom) ℂ)
    (slide : mixedProbePassage A (oppositeProbePassage A) * (Id ⊗ₖ C.carriedAtomProbeChart V root) =
      (C.carriedAtomProbeChart W root ⊗ₖ Id) * beta) :
    let scale : ℂ := Real.sqrt (Fintype.card I : ℝ)
    let source := checkerboardCurrentOppositePassage scale (C.carriedAtomProbeChart V root)
    let target := checkerboardCurrentOppositePassage scale (C.carriedAtomProbeChart W root)
    successiveCarrierPassage beta A * (Id ⊗ₖ source) = (target ⊗ₖ Id) * successiveCarrierPassage A beta := by
  intro scale source target
  obtain ⟨sourceIso, _, sourceRange⟩ := C.carriedAtomProbeChart_sameLiftRange_of_components root finite
    V vIso vAtom sourceAtoms classes size live sizes average vClass sourceComponents
  obtain ⟨targetIso, _, targetRange⟩ := C.carriedAtomProbeChart_sameLiftRange_of_components root finite
    W wIso wAtom targetAtoms classes size live sizes average wClass targetComponents
  exact oldCarrierCurrent_ownPassage_transport A iso coiso hermitian copy _ _ beta slide scale source target
    (checkerboardCurrentOppositePassage_chart _ _ sourceIso sourceRange)
    (checkerboardCurrentOppositePassage_chart _ _ targetIso targetRange) targetIso

end NativeUniformCodeModel
end SymPlGH.TwoSorted
