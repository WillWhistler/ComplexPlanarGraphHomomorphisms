module

public import SymPlGH.Evaluation.Odd.Record.PhaseCollectionAt
public import SymPlGH.Evaluation.Odd.Record.PhaseSpinors
public import SymPlGH.Evaluation.Odd.Record.PhaseFieldData
public import SymPlGH.Evaluation.Odd.Record.PhaseRecipeBuild

/-!
# The block spinors of the phase data kept on a set of diagram blocks, at a member

Theorem 15.20 (each block density is an actual neutral state up to a scalar),
Lemma 15.24, Theorem 15.22 (a fixed finite list of spinors with actual
densities).

The phase data keep the coordinates of the block spinors of the shared data on a set of blocks, read in `L′` through
`j⁻¹`, and put zero on the others (`VerShared.keptCoeff`); when the image of `j` contains the field of the block
coefficients, `j` reads the kept coordinates as the block coefficients (`VerShared.j_keptCoeff`) and the density
vectors of the block spinors read in `L′` (`VerShared.phaseSpinors`) as their graded densities
(`VerShared.map_densityVector_phase`). At a member, on a word of live pieces the density of a block spinor in the
live alphabet is its density in the piece alphabet carried to the live alphabet
(`PhaseComp.densityVector_liveBlockSpinors`); for a diagram system at the member and a set of diagram blocks, the
collection of the phase data contains the densities of all kept block spinors
(`PhaseComp.DiagramSystem.keptSpinors_actual`), which gives the phase field, collection and coordinates on these
blocks (`PhaseComp.exists_phaseSpinors_on`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Evaluation.Odd.Overlap (SiteAlphabet SpinorList ActualCollection densityVector sgn signOf)
open RecordDatum
open scoped BigOperators

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}

/-! ## The coordinates read in `L′` and kept on a set of blocks -/

namespace VerShared

variable (S : VerShared R laws) {L' : ExactFieldPresentation} (j : L'.K →+* ℂ)

open Classical in
/-- **The coordinates of the block spinors read in `L′` on a set `A` of blocks**, zero on the other blocks. -/
def keptCoeff (A : Fin S.blockCount → Prop) (k : Fin S.blockCount) (l : List ℕ) : L'.K :=
  if A k then Function.invFun j (S.blockCoeff k l) else 0

variable {S j} (hfield : (blockScalarField L S.blockCoeff : Set ℂ) ⊆ Set.range j)

include hfield in
/-- On a kept block, the image of the kept coefficient is the block coefficient. -/
theorem j_keptCoeff (A : Fin S.blockCount → Prop) {k : Fin S.blockCount} (hk : A k) (l : List ℕ) :
    j (S.keptCoeff j A k l) = S.blockCoeff k l := by
  classical
  unfold keptCoeff
  simp only [hk, ↓reduceIte]
  exact j_phaseSpinors_coeff hfield k l

include hfield in
/-- **The density vector of a block spinor read in `ℂ`** is its graded density. -/
theorem map_densityVector_phase (conj' : L'.K →+* L'.K) (hconj : ∀ z, j (conj' z) = star (j z))
    (k : Fin S.blockCount) :
    (densityVector (S.phaseSpinors j) conj' k).map j =
      spinorDensity (spin := S.spin) (parity := S.parity) (S.blockSites k) fun s => S.blockCoeff k (wordIdxNats s) := by
  ext y u
  have h1 := spinorDensity_apply (parity := S.parity) (S.blockSites k)
    (fun s => S.blockCoeff k (wordIdxNats s)) y u
  rw [h1]
  show j (densityVector (S.phaseSpinors j) conj' k y u) = _
  unfold densityVector
  simp only [Matrix.of_apply, map_mul, hconj]
  rw [j_phaseSpinors_coeff hfield, j_phaseSpinors_coeff hfield]
  have hsign : j (signOf L' (Overlap.densityExponent
      (Overlap.letterParities (pieceSites S.spin S.parity) (S.blockSites k) (densityVector.left y))
      (Overlap.letterParities (pieceSites S.spin S.parity) (S.blockSites k) (densityVector.right y)))) =
      sgn ℂ (spinorDensity.signExp y) := by
    rw [densityExponent_eq_signExp]
    unfold signOf sgn
    split_ifs <;> simp
  rw [hsign, densityVector_left_eq, densityVector_right_eq]
  ring

end VerShared

/-! ## The block spinors in the live alphabet of a member -/

namespace PhaseComp

variable {S : VerShared R laws} {A : PhaseAction S} (C : PhaseComp A)

/-- **The block spinors in the live alphabet of the member** (Section 15): the same sites and
coordinates, a dead piece of spin dimension zero. -/
abbrev liveBlockSpinors {L' : ExactFieldPresentation} (coeff : Fin S.blockCount → List ℕ → L'.K) :
    SpinorList L' C.liveAlphabet :=
  ⟨S.blockCount, S.blockSites, coeff⟩

variable {C}

/-- The row indices of a coordinate of a word of live pieces are those of the coordinate in the live alphabet. -/
theorem densityVector_left_liveIdx : ∀ (X : List (Fin S.pieces)) (h : C.LiveWord X)
    (y : Overlap.WordSiteIdx C.liveAlphabet X),
    densityVector.left ((PhaseComp.liveIdx X h).symm y) = densityVector.left y
  | [], _, _ => rfl
  | _ :: X, _, y => by
      change ((PhaseComp.liveSiteIdx (C := C) _).symm y.1).1.val ::
          densityVector.left ((PhaseComp.liveIdx (C := C) X _).symm y.2) = y.1.1.val :: densityVector.left y.2
      rw [densityVector_left_liveIdx X]
      rfl

/-- The column indices of a coordinate of a word of live pieces are those of the coordinate in the live alphabet. -/
theorem densityVector_right_liveIdx : ∀ (X : List (Fin S.pieces)) (h : C.LiveWord X)
    (y : Overlap.WordSiteIdx C.liveAlphabet X),
    densityVector.right ((PhaseComp.liveIdx X h).symm y) = densityVector.right y
  | [], _, _ => rfl
  | _ :: X, _, y => by
      change ((PhaseComp.liveSiteIdx (C := C) _).symm y.1).2.val ::
          densityVector.right ((PhaseComp.liveIdx (C := C) X _).symm y.2) = y.1.2.val :: densityVector.right y.2
      rw [densityVector_right_liveIdx X]
      rfl

/-- **The density of a block spinor on live pieces, in the live alphabet**, is its density in the piece alphabet
carried to the live alphabet. -/
theorem densityVector_liveBlockSpinors {L' : ExactFieldPresentation} (coeff : Fin S.blockCount → List ℕ → L'.K)
    (conj' : L'.K →+* L'.K) (k : Fin S.blockCount) (hk : C.LiveWord (S.blockSites k)) :
    densityVector (C.liveBlockSpinors coeff) conj' k =
      PhaseComp.liveMat C.liveWord_nil hk (densityVector (S.blockSpinors coeff) conj' k) := by
  ext y u
  rw [PhaseComp.liveMat_apply]
  simp only [densityVector, Matrix.of_apply]
  rw [densityVector_left_liveIdx _ hk, densityVector_right_liveIdx _ hk]
  rfl

/-! ## The kept block spinors have actual densities -/

namespace DiagramSystem

variable (D : C.DiagramSystem) {L' : ExactFieldPresentation} (conj' : L'.K →+* L'.K)
  (j : L'.K →+* ℂ) (hinj : Function.Injective j) (hconj : ∀ z, j (conj' z) = star (j z))
  (hj : ∀ z, L'.complexEmbedding z = j z)
  (hfield : (blockScalarField L S.blockCoeff : Set ℂ) ⊆ Set.range j)

include hfield hinj hconj in
/-- **The kept block spinors have actual densities** (Theorem 15.22's hypothesis): on a set of blocks each of which is a
diagram block of the diagram system, the densities of the kept spinors in the live alphabet lie in the collection of
the phase data at the member, the others being zero. -/
theorem keptSpinors_actual (B : Fin S.blockCount → Prop) (hB : ∀ k, B k → C.DiagramBlock D k) :
    (D.phaseCollection conj' j hinj hconj hj hfield).SpinorsActual (C.liveBlockSpinors (S.keptCoeff j B)) := by
  classical
  intro k
  refine ⟨1, one_ne_zero, ?_⟩
  rw [one_smul]
  by_cases hl : C.LiveWord (S.blockSites k)
  swap
  · exact D.mem_phaseActualLive_of_not j (fun h => hl h.2) _
  refine (D.mem_phaseActualLive j C.liveWord_nil hl).2 ?_
  by_cases hk : B k
  · obtain ⟨g, hg, κ, hκ, hκF, hω⟩ := hB k hk hl
    obtain ⟨κ', hκ'⟩ := hfield hκF
    have hκ'0 : κ' ≠ 0 := by
      rintro rfl
      rw [map_zero] at hκ'
      exact hκ hκ'.symm
    have hdv : densityVector (S.blockSpinors (S.keptCoeff j B)) conj' k =
        densityVector (S.phaseSpinors j) conj' k := by
      have hc : (S.blockSpinors (S.keptCoeff j B)).coeff k = (S.phaseSpinors j).coeff k := by
        funext l
        show S.keptCoeff j B k l = Function.invFun j (S.blockCoeff k l)
        unfold VerShared.keptCoeff
        simp only [hk, ↓reduceIte]
      unfold densityVector
      rw [hc]
    refine Or.inr ⟨densityVector (S.phaseSpinors j) conj' k,
      D.mem_phaseActual_of_map j hinj hfield _ κ'⁻¹ (inv_ne_zero hκ'0) hg ?_, ?_⟩
    · rw [VerShared.map_densityVector_phase hfield conj' hconj k, hω, map_inv₀, hκ', smul_smul,
        inv_mul_cancel₀ hκ, one_smul]
    · rw [PhaseComp.densityVector_liveBlockSpinors (S.keptCoeff j B) conj' k hl, hdv]
  · left
    ext y u
    show (S.keptCoeff j B k _ * conj' (S.keptCoeff j B k _)) * _ = (0 : L'.K)
    unfold VerShared.keptCoeff
    simp [hk]

end DiagramSystem

/-! ## The phase field, collection and coordinates on a set of diagram blocks -/

variable (C) in
/-- **The block spinors of the phase data on a set of diagram blocks at a member** (Section 15): for
a diagram system at the member and a set `B` of blocks each of which is a diagram block, there are an
exact field `L′` with a conjugation, coordinates `coeff` in `L′`, an actual collection in the live alphabet of the
member containing the densities of all block spinors with these coordinates, and an injective complex embedding `j`
of `L′` compatible with the record field and the conjugation, whose image contains the field of the block
coefficients and which reads `coeff` as the block coefficients on the blocks of `B`. -/
theorem exists_phaseSpinors_on (D : C.DiagramSystem) (ha : S.BlockCoeffAlgebraic) (B : Fin S.blockCount → Prop)
    (hB : ∀ k, B k → C.DiagramBlock D k) :
    ∃ (L' : ExactFieldPresentation) (ι : L.K →+* L'.K) (conj' : L'.K →+* L'.K)
      (coeff : Fin S.blockCount → List ℕ → L'.K) (collection : ActualCollection L' C.liveAlphabet conj'),
      collection.SpinorsActual (C.liveBlockSpinors coeff) ∧
        ∃ j : L'.K →+* ℂ, Function.Injective j ∧ (∀ z, j (ι z) = L.complexEmbedding z) ∧
          (∀ z, j (conj' z) = star (j z)) ∧ (blockScalarField L S.blockCoeff : Set ℂ) ⊆ Set.range j ∧
          ∀ k, B k → ∀ l, j (coeff k l) = S.blockCoeff k l := by
  obtain ⟨L', ι, conj', j, hinj, hj, hconj, hι, hfield⟩ := S.exists_phaseFieldData ha
  exact ⟨L', ι, conj', S.keptCoeff j B, _, D.keptSpinors_actual conj' j hinj hconj hj hfield B hB,
    j, hinj, hι, hconj, hfield, fun k hk l => VerShared.j_keptCoeff hfield B hk l⟩

end PhaseComp

end SymPlGH.Evaluation.Odd.Record
