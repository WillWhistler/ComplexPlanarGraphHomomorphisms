module

public import SymPlGH.Evaluation.Odd.Record.PhaseRecipeP
public import SymPlGH.Evaluation.Odd.Record.PhaseBridges
public import SymPlGH.Evaluation.Odd.Record.BendingDensityRead
public import SymPlGH.Evaluation.Odd.Record.PhaseFieldData
public import SymPlGH.Evaluation.Odd.Record.BlockMarginal
public import SymPlGH.Evaluation.Odd.Record.ParityLawBlocks
public import SymPlGH.Evaluation.Odd.Overlap.Programs.WithZero
public import SymPlGH.Evaluation.Odd.Record.PhaseSpinorsAt

/-!
# The block spinors of the phase data on the blocks that are read

Theorem 15.20 (for a nonzero tree state each block density is an actual neutral state up to a scalar, the
marginal of the actual whole density taken by the neutral units), Lemma 15.24 (the pure block densities of
Theorem 15.20 give homogeneous representatives), Theorem 15.22 (a fixed finite list of spinors with actual densities).

The block tables of the verification data assign a block to every key; the program reads the blocks of the trees and
cap systems of shaped inputs whose density is nonzero (`ReadBlock`). Such a block is the marginal of the density of a
nonzero tree, the action of a diagram (`treeDensityDiagrams`, `capDensityDiagrams`), identified with a multiple of
the state of the density statement by faithfulness of the action, so it is the fibre image of a diagram up to a
nonzero scalar of the field of the block coefficients (`readTree_blockDiagram`, `readCap_blockDiagram`, by
`diagram_block_of_product`): a diagram block (`DiagramBlock`, `diagramBlock_of_read`); so is every fresh block, by
its block state (`diagramBlock_of_fresh`). The phase data keep the coordinates of a set of diagram blocks and put zero
on the others (`keptCoeff`); the collection of the phase data, in the live alphabet of the member, then contains the
densities of all block spinors (`keptSpinors_actual`, `exists_phaseSpinors_on`), at the member whose diagrams they
are: on a word of live pieces the density is the density in the piece alphabet carried to the live alphabet
(`densityVector_liveBlockSpinors`), and a word with a dead piece has no coordinates there. The realization
needs the coordinates only on the blocks read at its member (`realizes_of_densitiesRead`): at a zero density the scale
is zero. The densities at the
member are read with gap functions `G`, `Gc` of the words; the pair of the phase data is read with gap functions `Gx`,
`Gcx` of the shaped inputs, and the density fields hold on a set of inputs on which the two agree.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Evaluation.Odd.Overlap (SiteAlphabet SpinorList ActualCollection densityVector sgn signOf)
open RecordDatum Bend
open scoped BigOperators

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}

namespace VerificationData

variable (V : VerificationData R laws) (K : V.TreeKeyTableP) (E : V.ParityTable) (G : V.TreeGapFn)
  (Kc : V.CapKeyTableP) (Ec : V.CapParityTable) (Gc : V.CapGapFn)

/-! ## The blocks read with a nonzero density -/

/-! ## The squared norms and the field of the block coefficients -/

/-! ## The blocks of a nonzero product are nonzero -/

/-! ## The blocks of nonzero trees and cap systems are fibre images of diagrams -/

variable {V K E G Kc Ec Gc}

variable (V) in
/-- **A block whose density is the fibre image of a diagram up to a nonzero scalar** of the field of the block
coefficients when its pieces are live (Theorem 15.20: each block density is an actual neutral state up to a scalar). -/
abbrev DiagramBlock (k : Fin V.blockCount) : Prop :=
  V.LiveWord (V.blockSites k) → ∃ g ∈ V.diagrams [] (V.blockSites k), ∃ κ : ℂ, κ ≠ 0 ∧
    κ ∈ blockScalarField L V.blockCoeff ∧ V.omega [] (V.blockSites k) (cplx g) =
      κ • spinorDensity (spin := V.spin) (parity := V.parity) (V.blockSites k) fun s => V.blockCoeff k (wordIdxNats s)

end VerificationData

/-- **A diagram block of the verification data is a diagram block of the diagram system at its member.** -/
theorem VerificationData.diagramBlock_phaseComp (V : VerificationData R laws) {k : Fin V.blockCount}
    (hk : V.DiagramBlock k) : V.phaseComp.DiagramBlock V.diagramSystem k :=
  hk

/-! ## The coordinates kept on a set of blocks -/

section Kept

variable (V : VerificationData R laws) {L' : ExactFieldPresentation} (j : L'.K →+* ℂ)

/-- **The coordinates of the block spinors read in `L′` on a set `A` of blocks**, zero on the other blocks. -/
abbrev VerificationData.keptCoeff (A : Fin V.blockCount → Prop) (k : Fin V.blockCount) (l : List ℕ) : L'.K :=
  V.toShared.keptCoeff j A k l

/-- The row indices of a coordinate of a word of live pieces are those of the coordinate in the live alphabet. -/
theorem densityVector_left_liveIdx (X : List (Fin V.pieces)) (h : V.LiveWord X)
    (y : Overlap.WordSiteIdx V.liveAlphabet X) :
    densityVector.left ((VerificationData.liveIdx X h).symm y) = densityVector.left y :=
  PhaseComp.densityVector_left_liveIdx (C := V.phaseComp) X h y

/-- The column indices of a coordinate of a word of live pieces are those of the coordinate in the live alphabet. -/
theorem densityVector_right_liveIdx (X : List (Fin V.pieces)) (h : V.LiveWord X)
    (y : Overlap.WordSiteIdx V.liveAlphabet X) :
    densityVector.right ((VerificationData.liveIdx X h).symm y) = densityVector.right y :=
  PhaseComp.densityVector_right_liveIdx (C := V.phaseComp) X h y

/-- **The density of a block spinor on live pieces, in the live alphabet**, is its density in the piece alphabet
carried to the live alphabet. -/
theorem densityVector_liveBlockSpinors (coeff : Fin V.blockCount → List ℕ → L'.K) (conj' : L'.K →+* L'.K)
    (k : Fin V.blockCount) (hk : V.LiveWord (V.blockSites k)) :
    densityVector (V.liveBlockSpinors coeff) conj' k =
      VerificationData.liveMat (VerComp.liveWord_nil _) hk (densityVector (V.blockSpinors coeff) conj' k) :=
  PhaseComp.densityVector_liveBlockSpinors (C := V.phaseComp) coeff conj' k hk

variable {V j} (hfield : (blockScalarField L V.blockCoeff : Set ℂ) ⊆ Set.range j)

include hfield in
/-- On a kept block, the image of the kept coefficient is the block coefficient. -/
theorem j_keptCoeff (A : Fin V.blockCount → Prop) {k : Fin V.blockCount} (hk : A k) (l : List ℕ) :
    j (V.keptCoeff j A k l) = V.blockCoeff k l :=
  VerShared.j_keptCoeff hfield A hk l

include hfield in
/-- **The density vector of a block spinor read in `ℂ`** is its graded density. -/
theorem map_densityVector_phase (conj' : L'.K →+* L'.K) (hconj : ∀ z, j (conj' z) = star (j z))
    (k : Fin V.blockCount) :
    (densityVector (phaseSpinors V j) conj' k).map j =
      spinorDensity (spin := V.spin) (parity := V.parity) (V.blockSites k) fun s => V.blockCoeff k (wordIdxNats s) :=
  VerShared.map_densityVector_phase hfield conj' hconj k

variable (conj' : L'.K →+* L'.K) (hinj : Function.Injective j) (hconj : ∀ z, j (conj' z) = star (j z))
  (hj : ∀ z, L'.complexEmbedding z = j z)

include hfield hinj hconj in
/-- **The kept block spinors have actual densities** (Theorem 15.22's hypothesis): on a set of
blocks each of which is the
fibre image of a diagram up to a nonzero scalar of the field of the block coefficients, the densities of the kept
spinors in the live alphabet lie in the collection of the phase data, the others being zero. -/
theorem keptSpinors_actual (A : Fin V.blockCount → Prop) (hA : ∀ k, A k → V.DiagramBlock k) :
    (phaseCollection V conj' j hinj hconj hj hfield).SpinorsActual (V.liveBlockSpinors (V.keptCoeff j A)) :=
  V.diagramSystem.keptSpinors_actual conj' j hinj hconj hj hfield A fun k hk => V.diagramBlock_phaseComp (hA k hk)

end Kept

/-! ## The phase field, collection and coordinates on a set of diagram blocks -/

/-- **The block spinors of the phase data on a set of diagram blocks** (Section 15): for a
set `A` of blocks each of which is a diagram block, there are an exact field `L′` with a conjugation, coordinates
`coeff` in `L′`, an actual collection in the live alphabet of the member containing the densities of all block
spinors with these coordinates, and an
injective complex embedding `j` of `L′` compatible with the record field and the conjugation, whose image contains the
field of the block coefficients and which reads `coeff` as the block coefficients on the blocks of `A`. -/
theorem exists_phaseSpinors_on (V : VerificationData R laws) (ha : V.BlockCoeffAlgebraic)
    (A : Fin V.blockCount → Prop) (hA : ∀ k, A k → V.DiagramBlock k) :
    ∃ (L' : ExactFieldPresentation) (ι : L.K →+* L'.K) (conj' : L'.K →+* L'.K)
      (coeff : Fin V.blockCount → List ℕ → L'.K) (collection : ActualCollection L' V.liveAlphabet conj'),
      collection.SpinorsActual (V.liveBlockSpinors coeff) ∧
        ∃ j : L'.K →+* ℂ, Function.Injective j ∧ (∀ z, j (ι z) = L.complexEmbedding z) ∧
          (∀ z, j (conj' z) = star (j z)) ∧ (blockScalarField L V.blockCoeff : Set ℂ) ⊆ Set.range j ∧
          ∀ k, A k → ∀ l, j (coeff k l) = V.blockCoeff k l :=
  V.phaseComp.exists_phaseSpinors_on V.diagramSystem ha A fun k hk => V.diagramBlock_phaseComp (hA k hk)

/-! ## The realization at the blocks read at its member -/

variable (V : VerificationData R laws) (K : V.TreeKeyTableP) (E : V.ParityTable) (Gx : V.InputGapFn)
  (Kc : V.CapKeyTableP) (Ec : V.CapParityTable) (Gcx : V.InputGapFn) (hfit : V.BlocksFit K E Gx Kc Ec Gcx)
  (L' : ExactFieldPresentation) (ι : L.K →+* L'.K) (conj' : L'.K →+* L'.K)
  (coeff : Fin V.blockCount → List ℕ → L'.K) (collection : ActualCollection L' V.liveAlphabet conj')
  (spinorsActual : collection.SpinorsActual (V.liveBlockSpinors coeff))

end SymPlGH.Evaluation.Odd.Record
