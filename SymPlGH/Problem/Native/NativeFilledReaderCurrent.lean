module

public import SymPlGH.Core.Native.NativeFilledReaderGram
public import SymPlGH.Core.Native.NativeReaderWeightedReturn
public import SymPlGH.Core.SplitExpectationKrausCoefficients
public import SymPlGH.Core.LeftKrausHostComposition
public import SymPlGH.Problem.Native.NativeIndividualSpatialCode
public import SymPlGH.Problem.Native.NativeBankWeightedComponents
public import SymPlGH.Problem.Native.NativeSaturatedNormalizer

/-!
# The actual occupied bank current of one normalized reader
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.NativeBankShoreData

open SymPlGH SymPlGH.CopyPartition SymPlGH.TwoSorted.MarkedRectangularOperator
open scoped Matrix ComplexOrder

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P}
  {I X : Type} [Fintype I] [DecidableEq I] [Nonempty I] [Fintype X]
  {side : Bool} {colour : I ↪ (Fin l ⊕ Fin r)} {embed : P.field.K →+* ℂ}
  {C : NativeUniformCodeModel R side colour embed} (D : NativeBankShoreData C)

local notation "Atom" => Fin C.split.blockCount
local notation "host" => neutralChannelWord side
local notation "pins" => physicalChannelNumbering colour
local notation "η" => (1 : I → ℂ)
local notation "P₀" => C.split.codeAtom D.root

/-- The individual occupied atoms and the actual saturated
source-one current are read from the same channel coefficients. -/
structure FilledReaderCurrent (pass : Matrix (X × I) (I × X) ℂ) (ψ : X → ℂ) where
  individual : SplitExpectationModel I
    ((normalizedGramChannel (filledReaderFactor pass ψ) 1)ᴴ * normalizedGramChannel (filledReaderFactor pass ψ) 1)
  oneMultiplicity : ∀ a, individual.multiplicity a = 1
  uniformSize : ∀ a b, individual.size a = individual.size b
  commonOwner : Atom → Fin individual.blockCount
  individualAtom : ∀ a, individual.codeAtom a = ∑ g : Atom, if commonOwner g = a then C.split.codeAtom g else 0
  placed : NativeBasedCurrentPlacement C D.root D.classes
  coefficient : Matrix (Fin individual.blockCount) X ℂ
  coefficientCoiso : coefficient * coefficientᴴ = 1
  reader : ∀ u, filledReaderKraus pass ψ u =
    ∑ g, coefficient g u • (placed.representative * individual.codeAtom g)
  weightedReturn : (∑ u, star (ψ u) • filledReaderKraus pass ψ u) =
    placed.representative * individual.codeAtom (commonOwner D.root)

/-- Each original Kraus slice lies in its actual saturated bank
current. The selected spatial unitary fixes the uniform vector,
and its original component permutation comes from the weighted
return of the same filled state. -/
theorem exists_filledReaderCurrent [DecidableEq X]
    {pass : Matrix (X × I) (I × X) ℂ} (blocks : CheckerboardBlockProjections pass)
    (ψ : X → ℂ) (norm : star ψ ⬝ᵥ ψ = 1)
    (native : NativeAnchoredChannel R host pins embed (normalizedGramChannel (filledReaderFactor pass ψ) 1))
    (mate : NativeAnchoredChannel R host pins embed (normalizedGramChannel (filledReaderFactor pass ψ) 1)ᴴ) :
    Nonempty (D.FilledReaderCurrent pass ψ) := by
  let F := filledReaderFactor pass ψ
  let T := normalizedGramChannel F 1
  let L := filledReaderKraus pass ψ
  have initial := NativeAnchoredChannel.initial_expectation (physicalChannelNumbering_complete colour D.control.complete)
    ‹Nonempty I› D.finiteHost native mate
  obtain ⟨E,one,sizes,W,iso,coiso,spatial⟩ := NativeAnchoredChannel.exists_individualSpatialCode colour embed
    D.control.complete ‹Nonempty I› D.finiteHost native mate
  obtain ⟨owner,partition⟩ := C.exists_individualCodeAtomPartition E initial one
  let root := owner D.root
  have occupiedLine := C.individualCodeAtomPartition_uniform E owner partition D.root D.line
  obtain ⟨V,vCoiso,expanded⟩ := E.exists_spatialKrausCoefficients F W iso root one (fun a => sizes a root) spatial
  have expansion (u : X) : L u = ∑ a, V a u • (W * E.codeAtom a) := expanded u
  obtain ⟨s,phase,anchor,returnRead⟩ := exists_anchoredReaderPhase E.codeAtom root η
    (fun zero => one_ne_zero (congrFun zero (Classical.choice ‹Nonempty I›)))
    occupiedLine W V vCoiso L ψ norm expansion (fun u => (filledReaderKraus_uniform blocks ψ u).1)
  let W₁ := s • W
  let EFactor := checkerboardCodeAtomFactor E.codeAtom
  have reversePhase : s * star s = 1 := by rwa [mul_comm]
  have iso₁ : W₁ᴴ * W₁ = 1 := by
    change (s • W)ᴴ * (s • W) = _
    rw [Matrix.conjTranspose_smul,Matrix.smul_mul,Matrix.mul_smul,smul_smul,phase,one_smul,iso]
  have coiso₁ : W₁ * W₁ᴴ = 1 := by
    change (s • W) * (s • W)ᴴ = _
    rw [Matrix.conjTranspose_smul,Matrix.smul_mul,Matrix.mul_smul,smul_smul,reversePhase,one_smul,coiso]
  have spatial₁ : T = normalizedGramChannel (leftKrausFactor W₁ EFactor) 1 := by
    rw [show W₁ = s • W from rfl,SplitExpectationModel.normalizedGramChannel_leftKraus_phase W EFactor s phase]
    exact spatial
  let code := transportedKrausFactor C.split.unitary (splitBlockKrausFactor C.split.size C.split.multiplicity)
  let atomCode := C.codeAtomMatrix.submatrix Prod.swap id
  have codeRead : C.expectation = normalizedGramChannel atomCode 1 :=
    C.split.normalizedGramChannel_codeAtoms C.oneMultiplicity
  have saturation {Z : Type} [Fintype Z] (G : Matrix (I × I) Z ℂ)
      (h : C.expectation = normalizedGramChannel G 1) :
      T * C.expectation = normalizedGramChannel (leftKrausFactor W₁ G) 1 := by
    rw [spatial₁,h]
    apply normalizedGramChannel_leftKraus_mul_of_absorbs
    have codeRead : normalizedGramChannel EFactor 1 = Tᴴ * T :=
      (E.normalizedGramChannel_codeAtoms one).symm
    rw [← h,codeRead]
    exact (C.common _ initial).2
  have sat := C.common_code_saturation D.control.complete ‹Nonempty I› D.finiteHost native mate
  obtain ⟨p,atoms⟩ := C.spatialCurrent_atomPermutation_on_host ‹Nonempty I› (T * C.expectation)
    sat.2.2.1 sat.2.2.2 W₁ iso₁ (saturation code C.split.read)
  let B : Matrix I I ℂ := ∑ u, star (ψ u) • L u
  have overlap (i j : I) : B i j = star ψ ⬝ᵥ passageBlock pass i j *ᵥ ψ := by
    simp only [B,Matrix.sum_apply, Matrix.smul_apply,smul_eq_mul,L,filledReaderKraus,
      dotProduct,Pi.star_apply]
  have nonnegative (i j : I) : 0 ≤ B i j := by
    rw [overlap]
    exact (filledReader_overlap blocks ψ i j).1
  have zeroTransfer (i j : I) (zero : B i j = 0) : W₁ i j = 0 := by
    rw [overlap] at zero
    have vanished := (filledReader_overlap blocks ψ i j).2.mp zero
    have slices : ∀ u, L u i j = 0 := fun u => congrFun vanished u
    have raw := readerSpatial_zero E.codeAtom E.codeAtom_sum W V vCoiso L expansion i j slices
    simp only [W₁,Matrix.smul_apply,raw,smul_zero]
  have throughRoot : B * P₀ = W₁ * P₀ := by
    have read := C.individualCodeAtomPartition_projector E owner partition root D.root
    rw [show owner D.root = root from rfl,ite_eq_left rfl] at read
    rw [show B = W₁ * E.codeAtom root from returnRead,Matrix.mul_assoc,read]
  obtain ⟨π,components⟩ := D.exists_weightedReturn_permutation W₁ B iso₁
    (D.preserves_root_of_anchoredPermutation W₁ iso₁ anchor p atoms) throughRoot nonnegative zeroTransfer
  let U := leftKrausFactor W₁ atomCode
  have realized : NativeAnchoredChannel R host pins embed (normalizedGramChannel U 1) :=
    (saturation atomCode codeRead) ▸ sat.1
  obtain ⟨Q,t,live,place⟩ := C.exists_nativeCarriedAtomProjector D.control.complete ‹Nonempty I› D.finiteHost
    U Nat.one_pos realized W₁ iso₁ coiso₁ D.root (C.mem_carriedAtomKrausSpan W₁)
    D.control.mirror D.control.conjugate D.control.compatible D.control.edge D.control.left D.control.right
  let M : NativeBasedCurrentPlacement C D.root D.classes :=
    ⟨W₁,iso₁,coiso₁,anchor,π,components,realized,Q,Units.mk0 t live,place⟩
  let coef : Matrix (Fin E.blockCount) X ℂ := star s • V
  have coefCoiso : coef * coefᴴ = 1 := by
    change (star s • V) * (star s • V)ᴴ = _
    rw [Matrix.conjTranspose_smul,star_star,Matrix.smul_mul,Matrix.mul_smul,smul_smul,phase,one_smul,vCoiso]
  refine ⟨⟨E,one,sizes,owner,partition,M,coef,coefCoiso,?_,returnRead⟩⟩
  intro u
  change L u = ∑ g, coef g u • (W₁ * E.codeAtom g)
  rw [expansion u]
  apply Finset.sum_congr rfl
  intro a _
  change V a u • (W * E.codeAtom a) = (star s * V a u) • ((s • W) * E.codeAtom a)
  rw [Matrix.smul_mul,smul_smul, mul_right_comm (star s),phase,one_mul]

end SymPlGH.TwoSorted.NativeBankShoreData
