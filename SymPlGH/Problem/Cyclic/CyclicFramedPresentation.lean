module

public import SymPlGH.Problem.Cyclic.CyclicUnitaryQueries

/-!
# The cyclic presentation of a framed Hadamard palette

The local moduli come from the unscaled entry period. The cyclic
period also covers the original grades and the field roots. The
normalized block is read in a fixed exact square-root extension.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Bridge SymPlGH.Reduction.Exact
open scoped Classical Matrix

variable {q : ℕ} {P : Presentation q q} {R : ResiduePalette P}

/-- The cyclic presentation of a framed Hadamard product. -/
structure FramedCyclicPresentation (D : FramedProductData P R) (entryPeriod : ℕ) where
  entryPositive : 0 < entryPeriod
  entryPeriodic : ∀ i j, D.presentation.block i j ^ entryPeriod = 1
  tagPeriod : ℕ
  two_le : 2 ≤ tagPeriod
  even : Even tagPeriod
  entryDivides : entryPeriod ∣ tagPeriod
  leftDivides : D.leftFramedOrder ∣ tagPeriod
  rightDivides : D.rightFramedOrder ∣ tagPeriod
  leftRoots : ∀ (mark : Fin D.presentation.leftFields.length) x,
    D.presentation.leftFields.get mark x = 0 ∨ D.presentation.leftFields.get mark x ^ tagPeriod = 1
  rightRoots : ∀ (mark : Fin D.presentation.rightFields.length) y,
    D.presentation.rightFields.get mark y = 0 ∨ D.presentation.rightFields.get mark y ^ tagPeriod = 1
  field : ExactFieldPresentation
  embed : D.presentation.field.K →ₐ[ℚ] field.K
  preserve : ∀ x, field.intoQbar (embed x) = P.field.intoQbar x
  root : field.K
  rootNonzero : root ≠ 0
  readRoot : field.complexEmbedding root = (Real.sqrt (q : ℝ) : ℂ)
  unitary : (show Matrix (Fin q) (Fin q) ℂ from fun i j =>
    field.complexEmbedding (((D.presentation.coefficientExtend embed.toRingHom).edgeScaled root⁻¹).block i j))
      ∈ unitary (Matrix (Fin q) (Fin q) ℂ)

namespace FramedCyclicPresentation

variable {D : FramedProductData P R} {entryPeriod : ℕ}
  (C : FramedCyclicPresentation D entryPeriod)

/-- The phase-loosened residue palette. -/
abbrev localPalette (D : FramedProductData P R) (entryPeriod : ℕ) :=
  D.residuePalette.phaseLoosened entryPeriod

/-- The unitary normalization of the local palette. -/
abbrev palette := (localPalette D entryPeriod).unitaryNormalized C.embed C.root

/-- The bit encoding of cyclic tagged inputs. -/
abbrev inputBits := CyclicTaggedInput.bits C.palette C.tagPeriod

/-- The value of a cyclic tagged input. -/
abbrev value (input : CyclicTaggedInput C.palette C.tagPeriod) : C.field.K := input.value

/-- The tag period of a cyclic framed presentation is positive. -/
theorem tag_period_positive : 0 < C.tagPeriod := (by decide : 0 < 2).trans_le C.two_le

abbrev ValueBits_cyclicFramedPresentation (F : ExactFieldPresentation) := valueBitEncoding F.toValueCodecPresentation

/-- Reading a closed tagged query reduces to the unscaled local palette. -/
def toLocalFiniteQuery :
    StructuredFiniteQuery C.inputBits (residueInputBits (localPalette D entryPeriod))
      (ValueBits_cyclicFramedPresentation C.field) (ValueBits_cyclicFramedPresentation P.field) C.value (residueValue (localPalette D entryPeriod)) :=
  (localPalette D entryPeriod).unitaryCyclicToLocalFiniteQuery C.embed C.root C.tagPeriod
    ((Nat.gcd_dvd_left D.leftFramedOrder entryPeriod).trans C.leftDivides)
    ((Nat.gcd_dvd_left D.rightFramedOrder entryPeriod).trans C.rightDivides)

/-- Every local word can be written as a single unitary cyclic query. -/
theorem exists_fromLocalFiniteQuery :
    Nonempty (StructuredFiniteQuery (residueInputBits (localPalette D entryPeriod)) C.inputBits
      (ValueBits_cyclicFramedPresentation P.field) (ValueBits_cyclicFramedPresentation C.field) (residueValue (localPalette D entryPeriod)) C.value) :=
  D.exists_localToUnitaryCyclicFiniteQuery entryPeriod C.tag_period_positive
    C.leftDivides C.rightDivides C.embed C.root C.rootNonzero

/-- Cyclic raw type for actual ordered graph boundaries. -/
def HasFiniteRawType : Prop :=
  ∀ n (word : Fin n → Bool) tags,
    (CyclicBoundaryGadget.raysAt (R := C.palette) (word := word) C.tag_period_positive
      ((Nat.gcd_dvd_left D.leftFramedOrder entryPeriod).trans C.leftDivides)
      ((Nat.gcd_dvd_left D.rightFramedOrder entryPeriod).trans C.rightDivides) tags).Finite

/-- A cyclic framed presentation has finite raw type exactly when the local condition holds for
    every word and charge. -/
theorem finiteRawType_iff_local :
    C.HasFiniteRawType ↔ ∀ n (word : Fin n → Bool)
      (charge : ResidueBoundaryGadget.ChargeWord (localPalette D entryPeriod) word),
        (ResidueBoundaryGadget.unmarkedRaysAt (localPalette D entryPeriod) word charge).Finite := by
  unfold HasFiniteRawType
  exact forall_congr' fun n => forall_congr' fun word =>
    D.finite_unitaryCyclicRays_iff (word := word) entryPeriod C.tag_period_positive
      C.leftDivides C.rightDivides C.embed C.root C.rootNonzero

end FramedCyclicPresentation

/-- Choose a single cyclic presentation with all real, degree and
period data fixed before the input graph is supplied. -/
theorem FramedProductData.exists_cyclicPresentation
    (D : FramedProductData P R) (entryPeriod : ℕ) (qPositive : 0 < q)
    (periodPositive : 0 < entryPeriod)
    (periodic : ∀ i j, D.presentation.block i j ^ entryPeriod = 1)
    (hadamard : (show Matrix (Fin q) (Fin q) ℂ from
      fun i j => P.field.complexEmbedding (D.presentation.block i j)).IsHadamard) :
    Nonempty (FramedCyclicPresentation D entryPeriod) := by
  obtain ⟨h,wide,even,entry,left,right,_,leftRoots,rightRoots⟩ :=
    D.exists_cyclicTagPeriod entryPeriod periodPositive periodic
  let localPalette := D.residuePalette.phaseLoosened entryPeriod
  obtain ⟨E,embed,root,preserve,read,unitary,_,_⟩ :=
    localPalette.exists_cyclicUnitaryNormalization qPositive hadamard
  have live : root ≠ 0 := by
    intro zero
    rw [zero,map_zero] at read
    exact Complex.ofReal_ne_zero.mpr
      (Real.sqrt_pos.mpr (Nat.cast_pos.mpr qPositive)).ne' read.symm
  exact ⟨⟨periodPositive,periodic,h,wide,even,entry,left,right,leftRoots,rightRoots,
    E,embed,preserve,root,live,read,unitary⟩⟩

end SymPlGH.TwoSorted
