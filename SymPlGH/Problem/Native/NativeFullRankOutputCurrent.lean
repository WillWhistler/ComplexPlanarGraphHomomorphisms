module

public import SymPlGH.Core.KrausSpanChannel
public import SymPlGH.Core.UnitaryUniformPhase
public import SymPlGH.Core.SplitExpectationAtomChannel
public import SymPlGH.Problem.Native.NativeCurrentChannelProduct
public import SymPlGH.Problem.Native.NativeAtomReaderCoordinates
public import SymPlGH.Problem.Native.NativeSaturatedNormalizer

/-!
# The actual saturated chart of a full-rank output

Composition with the common expectation retains the original
Kraus span at full atom rank. The spatial description of this
saturation supplies a unitary that fixes the physical uniform
vector and gives the exact original chart of the output.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.NativeUniformCodeModel

open SymPlGH SymPlGH.CopyPartition
open SymPlGH.ChannelProjection (entries)
open scoped Matrix

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P}
  {I Z : Type} [Fintype I] [DecidableEq I] [Nonempty I] [Fintype Z] {side : Bool}
  {colour : I ↪ (Fin l ⊕ Fin r)} {embed : P.field.K →+* ℂ}
  (C : NativeUniformCodeModel R side colour embed)

local notation "Atom" => Fin C.split.blockCount
local notation "host" => MarkedRectangularOperator.neutralChannelWord side
local notation "pins" => physicalChannelNumbering colour
local notation "η" => (1 : I → ℂ)
local notation "E" => Matrix.vecMulVec η (star η)
local notation "F" => C.codeAtomMatrix.submatrix Prod.swap id

omit [Nonempty I] [Fintype Z] in
private theorem span_le_atomSaturation (U : Matrix (I × I) Z ℂ) :
    krausColumnSpan U ≤ krausColumnSpan (composeKrausFactors U F) := by
  apply Submodule.span_le.mpr
  rintro _ ⟨z,rfl⟩
  have unpack (a : Atom) :
      (krausColumnFactor (composeKrausFactors U F)).col (z,a) =
        entries (adjacentKraus U z * C.split.codeAtom a) := by
    change entries (adjacentKraus (composeKrausFactors U F) (z,a)) = _
    rw [adjacentKraus_composeKrausFactors]
    rfl
  have member (a : Atom) :
      entries (adjacentKraus U z * C.split.codeAtom a) ∈ krausColumnSpan (composeKrausFactors U F) := by
    rw [← unpack a]
    exact Submodule.subset_span (Set.mem_range_self (z,a))
  have written : adjacentKraus U z = ∑ a, adjacentKraus U z * C.split.codeAtom a := by
    rw [← Matrix.mul_sum, C.split.codeAtom_sum, Matrix.mul_one]
  have entry : (krausColumnFactor U).col z =
      ∑ a, entries (adjacentKraus U z * C.split.codeAtom a) := by
    funext ⟨i,j⟩
    change adjacentKraus U z i j = _
    simpa only [entries, Finset.sum_apply, Matrix.sum_apply] using
      congrArg (fun M : Matrix I I ℂ => M i j) written
  rw [entry]
  exact Submodule.sum_mem _ (fun a _ => member a)

omit [Nonempty I] [DecidableEq I] in
private theorem apply_of_channel_eq {Y : Type*} [Fintype Y]
    (U : Matrix (I × I) Z ℂ) (V : Matrix (I × I) Y ℂ) {m n : ℕ}
    (same : normalizedGramChannel U m = normalizedGramChannel V n) (X : Matrix I I ℂ) :
    applyNormalizedGramChannel U m X = applyNormalizedGramChannel V n X := by
  ext i j
  exact congrArg (fun G : Matrix (I × I) (I × I) ℂ => (G *ᵥ entries X) (i,j)) same

/-- The exact chart of the saturated current chosen by a native
full-rank output channel on the original host. Its implementing
unitary is based at the physical uniform vector. -/
theorem exists_nativeFullRankOutputCurrent
    (complete : ∀ x, shoreSide x = side → x ∈ Set.range colour)
    (finite : (ResidueBoundaryGadget.rays R (operatorContour host host)).Finite)
    (root : Atom) (U : Matrix (I × I) Z ℂ) (fullRank : (krausColumnFactor U).rank = C.split.blockCount)
    {mass : ℕ} (positive : 0 < mass)
    (placed : NativeAnchoredChannel R host pins embed (normalizedGramChannel U mass))
    (mate : NativeAnchoredChannel R host pins embed (normalizedGramChannel U mass)ᴴ) :
    ∃ W : Matrix I I ℂ, Wᴴ*W = 1 ∧ W*Wᴴ = 1 ∧ W *ᵥ η = η ∧
      (∃ p : Equiv.Perm Atom, ∀ a, W * C.split.codeAtom a * Wᴴ = C.split.codeAtom (p a)) ∧
      NativeAnchoredChannel R host pins embed (C.carriedCurrentChannel W) ∧
      (∀ v, v ∈ krausColumnSpan U ↔ ∃ s, C.carriedAtomProbeChart W root *ᵥ s = v) := by
  let T := normalizedGramChannel U mass
  let S := T * C.expectation
  let Q := transportedKrausFactor C.split.unitary (splitBlockKrausFactor C.split.size C.split.multiplicity)
  obtain ⟨native,_,first,last⟩ := C.common_code_saturation complete ‹Nonempty I› finite placed mate
  obtain ⟨V,iso,coiso,spatial⟩ := C.exists_commonCodeSaturation_spatial complete ‹Nonempty I› finite placed mate
  have andAtoms : C.expectation = normalizedGramChannel F 1 :=
    C.split.normalizedGramChannel_codeAtoms C.oneMultiplicity
  have uniformEntries : entries E = (1 : I × I → ℂ) := by
    funext ⟨i,j⟩
    simp [entries, Matrix.vecMulVec]
  have uniformAtom : applyNormalizedGramChannel Q 1 E = E := by
    have keep := C.member.1.uniform
    change C.expectation *ᵥ (1 : I × I → ℂ) = 1 at keep
    rw [← uniformEntries, C.split.read] at keep
    ext i j
    exact congrFun keep (i,j)
  have vOuter : V * E * Vᴴ = E := by
    have keep := native.uniform
    change S *ᵥ (1 : I × I → ℂ) = 1 at keep
    have spatialRead : S = normalizedGramChannel (leftKrausFactor V Q) 1 := spatial
    rw [← uniformEntries, spatialRead] at keep
    change entries (applyNormalizedGramChannel (leftKrausFactor V Q) 1 E) = entries E at keep
    rw [apply_leftKrausFactor,uniformAtom] at keep
    ext i j
    exact congrFun keep (i,j)
  obtain ⟨W,wIso,wCoiso,uniform,phase⟩ := exists_unitary_fixing_uniform V iso coiso vOuter
  obtain ⟨p,perm⟩ := C.spatialCurrent_atomPermutation_on_host ‹Nonempty I› S first last V iso spatial
  have readS : S = normalizedGramChannel (leftKrausFactor W F) 1 := by
    change T * C.expectation = _
    rw [spatial]
    apply Matrix.mulVec_injective
    funext v
    let X : Matrix I I ℂ := Matrix.of fun i j => v (i,j)
    change entries (applyNormalizedGramChannel (leftKrausFactor V Q) 1 X) =
      entries (applyNormalizedGramChannel (leftKrausFactor W F) 1 X)
    rw [apply_leftKrausFactor,apply_leftKrausFactor,phase,
      apply_of_channel_eq Q F (C.split.read.symm.trans andAtoms) X]
  have saturated : normalizedGramChannel (composeKrausFactors U F) mass = S := by
    calc
      _ = normalizedGramChannel U mass * normalizedGramChannel F 1 := by
        rw [normalizedGramChannel_compose,one_mul]
      _ = S := congrArg (T * ·) andAtoms.symm
  have spanBelow : krausColumnSpan U ≤ krausColumnSpan (leftKrausFactor W F) := by
    rw [← krausColumnSpan_eq_of_channel_eq _ _ positive Nat.zero_lt_one (saturated.trans readS)]
    exact C.span_le_atomSaturation U
  have spanEq : krausColumnSpan U = krausColumnSpan (leftKrausFactor W F) := by
    apply Submodule.eq_of_le_of_finrank_le spanBelow
    unfold krausColumnSpan
    rw [Matrix.finrank_span_range_col, Matrix.finrank_span_range_col, fullRank]
    simpa only [Fintype.card_fin] using
      Matrix.rank_le_card_width (krausColumnFactor (leftKrausFactor W F))
  let J := C.carriedAtomProbeChart W root
  have factor : krausColumnFactor (leftKrausFactor W F) = C.codeAtomLength root • J := by
    ext ⟨i,j⟩ a
    exact congrFun (C.carriedAtomProbeChart_scaled W root a) (i,j)
  have actual : NativeAnchoredChannel R host pins embed (C.carriedCurrentChannel W) := by
    change NativeAnchoredChannel R host pins embed S at native
    rw [readS] at native
    exact native
  refine ⟨W,wIso,wCoiso,uniform,⟨p,fun a => (phase _).trans (perm a)⟩,actual,?_⟩
  intro v
  rw [spanEq,krausColumnSpan,factor,← Matrix.range_mulVecLin]
  have scaled : (C.codeAtomLength root • J).mulVecLin = C.codeAtomLength root • J.mulVecLin := by
    apply LinearMap.ext
    intro x
    exact Matrix.smul_mulVec _ J x
  rw [scaled, LinearMap.range_smul _ _ (C.atomChartLength_live root)]
  rfl

end SymPlGH.TwoSorted.NativeUniformCodeModel
