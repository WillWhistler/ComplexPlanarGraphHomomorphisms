module

public import SymPlGH.Problem.Native.NativeAtomReaderCoordinates
public import SymPlGH.Problem.Native.NativeMatrixReaderNaturality
public import SymPlGH.Problem.Native.NativeSaturatedProbePair
public import SymPlGH.Core.ProbeCompressionFaithful

/-!
# Naturality of both carried atom actions

The native right and left reads agree on their occupied
coordinates with matrix-host multiplication. Its actual probe
passages then give both action laws in the same atom chart.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.NativeUniformCodeModel

open SymPlGH SymPlGH.CopyPartition SymPlGH.TwoSorted.MarkedRectangularOperator
open SymPlGH.ChannelProjection (entries)
open scoped Matrix Classical Kronecker

variable {l r b : ℕ} {P : Presentation l r} {R : ResiduePalette P}
  {I D : Type} [Fintype I] [DecidableEq I] [Fintype D] [DecidableEq D]
  {side : Bool} {colour : I ↪ (Fin l ⊕ Fin r)} {embed : P.field.K →+* ℂ}
  (C : NativeUniformCodeModel R side colour embed)

local notation "Atom" => Fin C.split.blockCount
local notation "P₀" => C.split.codeAtom
local notation "H" => I×I
local notation "μ" => (matrixHostProductMatrix : Matrix H (H×H) ℂ)
local notation "Id[" X "]" => (1 : Matrix X X ℂ)

/-- Multiplying the tensor product of the carried and code probe charts by the product map equals
    the carried chart times the scaled adjoint coordinate copy. -/
theorem rightAtomProduct_multiplication (W : Matrix I I ℂ) (vacuum : Atom) :
    μ * (C.carriedAtomProbeChart W vacuum ⊗ₖ C.codeAtomProbeChart vacuum) =
      C.carriedAtomProbeChart W vacuum * ((C.codeAtomLength vacuum)⁻¹ • (coordinateCopy (C := Atom))ᴴ) := by
  have read := C.rightAtomReader_coordinates W vacuum μ (1 : P.field.K) (by
    intro a b
    rw [matrixHostProductMatrix_mulVec,Matrix.mul_assoc W,C.split.codeAtom_mul,map_one]
    by_cases same : a = b <;> simp [same]
    rfl)
  rwa [map_one,one_div,← Matrix.mul_smul] at read

private theorem leftAtomProduct_multiplication (W : Matrix I I ℂ) (iso : Wᴴ*W=1) (vacuum : Atom)
    (σ : Equiv.Perm Atom) (perm : ∀ a, W*P₀ a*Wᴴ = P₀ (σ a)) :
    μ * (C.codeAtomProbeChart vacuum ⊗ₖ C.carriedAtomProbeChart W vacuum) =
      C.carriedAtomProbeChart W vacuum * ((C.codeAtomLength vacuum)⁻¹ • permutedAtomProduct σ) := by
  have read := C.leftAtomReader_coordinates W vacuum σ μ (1 : P.field.K) (by
    intro a b
    rw [matrixHostProductMatrix_mulVec,permutedAtom_left_mul P₀ C.split.codeAtom_mul W iso σ perm,map_one]
    by_cases same : a = σ b <;> simp [same]
    rfl)
  rwa [map_one,one_div,← Matrix.mul_smul] at read

/-- Both verified atom actions are natural when the spectator
probe has the corresponding slides on the common code and
carried current charts. These are the two input orders of
the same physical multiplication. -/
theorem atomActions_natural_of_slides
    (W : Matrix I I ℂ) (iso : Wᴴ*W=1) (coiso : W*Wᴴ=1) (vacuum : Atom)
    (σ : Equiv.Perm Atom) (perm : ∀ a, W*P₀ a*Wᴴ = P₀ (σ a))
    (A : Matrix (I×D) (D×I) ℂ) (aCoiso : A*Aᴴ=1)
    (herm : ∀ a b, (passageBlock A a b).IsHermitian)
    (code current : Matrix (Atom×D) (D×Atom) ℂ)
    (codeSlide : ∀ a b, passageBlock (mixedProbePassage A A) a b * C.codeAtomProbeChart vacuum =
      C.codeAtomProbeChart vacuum * passageBlock code a b)
    (currentSlide : ∀ a b, passageBlock (mixedProbePassage A A) a b * C.carriedAtomProbeChart W vacuum =
      C.carriedAtomProbeChart W vacuum * passageBlock current a b) :
    (current * (Id[D] ⊗ₖ (coordinateCopy (C := Atom))ᴴ) =
      ((coordinateCopy (C := Atom))ᴴ ⊗ₖ Id[D]) * successiveCarrierPassage current code) ∧
    (current * (Id[D] ⊗ₖ permutedAtomProduct σ) =
      (permutedAtomProduct σ ⊗ₖ Id[D]) * successiveCarrierPassage code current) := by
  let J := C.codeAtomProbeChart vacuum
  let K := C.carriedAtomProbeChart W vacuum
  let T := mixedProbePassage A A
  let scale := (C.codeAtomLength vacuum)⁻¹
  have ki : Kᴴ*K=1 := C.carriedAtomProbeChart_isometry W iso coiso vacuum
  have natural := matrixHostProduct_naturalOf_mixedProbe A A A (passageBlock_rowResolution A aCoiso herm)
  let rightProduct := (coordinateCopy (C := Atom))ᴴ
  let leftProduct := permutedAtomProduct σ
  have mRight : μ * (K ⊗ₖ J) = K * (scale • rightProduct) := C.rightAtomProduct_multiplication W vacuum
  have mLeft : μ * (J ⊗ₖ K) = K * (scale • leftProduct) := C.leftAtomProduct_multiplication W iso vacuum σ perm
  have move (first second : Matrix (Atom×D) (D×Atom) ℂ)
      (Y Z : Matrix H Atom ℂ) (M : Matrix Atom (Atom×Atom) ℂ)
      (firstSlide : ∀ a b, passageBlock T a b * Y = Y * passageBlock first a b)
      (secondSlide : ∀ a b, passageBlock T a b * Z = Z * passageBlock second a b)
      (product : μ * (Y ⊗ₖ Z) = K * (scale • M)) :
      current * (Id[D] ⊗ₖ M) = (M ⊗ₖ Id[D]) * successiveCarrierPassage first second := by
    have h := matrixCarrierNaturality_of_chart (successiveCarrierPassage T T) T
      (successiveCarrierPassage first second) current μ (scale • M) (Y ⊗ₖ Z) K ki natural product
      (successiveCarrierPassage_hostChart_slide T T first second Y Z firstSlide secondSlide)
      currentSlide
    simp only [Matrix.kronecker_smul,Matrix.smul_kronecker,Matrix.mul_smul,Matrix.smul_mul] at h
    exact (smul_right_injective (M := _) (inv_ne_zero (C.atomChartLength_live vacuum))) h
  exact ⟨move current code K J rightProduct currentSlide codeSlide mRight,
    move code current J K leftProduct codeSlide currentSlide mLeft⟩

variable {probe : Fin b → Bool} {J : Matrix (Fin b → Fin l ⊕ Fin r) D ℂ}

local notation "host" => neutralChannelWord side

end SymPlGH.TwoSorted.NativeUniformCodeModel
