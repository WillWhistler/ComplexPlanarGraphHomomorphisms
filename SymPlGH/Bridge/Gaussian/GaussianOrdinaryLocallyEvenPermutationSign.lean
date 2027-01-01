module

public import SymPlGH.Bridge.Gaussian.GaussianOrdinaryLocallyEvenSigning
public import SymPlGH.Bridge.Gaussian.GaussianOrdinaryActualRankComparison
public import SymPlGH.Bridge.Gaussian.GaussianOrdinaryPrincipalOrderSign

/-!
# Principal permutation sign on locally even ordinary terms

Local mode parity, rather than nonzero chart support, suffices for
the augmented mode-word phase. The concrete principal reindexing on
this sector has the numeric word's inversion phase. Combining the
two identities gives its sign in the public chart and wire phases.
-/

@[expose] public section

namespace SymPlGH.Bridge.Gaussian

open SymPlGH.Statement
open SymPlGH.Statement.OddInversions
open SymPlGH.Core
open SymPlGH.Core.Gaussian
open SymPlGH.Algorithm.Pfaffian
open SymPlGH.Algorithm.Pfaffian.Gaussian
open scoped Classical

variable {P : Presentation 2}

/-- Under a locally even assignment, the odd phase of the interleaved compiled mode word is the
    Koszul binary phase of the occupation bits, plus the sum of the occupied widths, plus the
    auxiliary pair cross phase. -/
theorem ordinaryLocallyEven_compiledModeWord_phase
    (tables : OrdinaryBorderedMatchgatePalette P)
    (input : PlaneInput P)
    (assignment : Fin input.val.edgeCount → Fin 2)
    (heven : OrdinaryLocallyEven tables input assignment) :
    listOddPhase
        (fun _ : EdgeModeLetter input.val.edgeCount ⊕ ℕ => true)
        (ordinaryAugmentedModeRank
          (ordinaryOccupiedWidth assignment))
        (interleavedModeBlocks
          (ordinaryCompiledModeBlocks tables input.val assignment)) =
      koszulBinaryPhase input.val
          (ordinaryOccupationBits assignment) +
        (∑ edge : Fin input.val.edgeCount,
          (ordinaryOccupiedWidth assignment edge : ZMod 2)) +
        auxiliaryPairCrossPhase
          (ordinaryCompiledModeBlocks tables input.val assignment) := by
  exact ordinaryBorderedInterleavedModeWord_phase
    input.val input.property.1 assignment
    (ordinaryCompiledModeBlocks tables input.val assignment)
    (ordinaryCompiledModeBlocks_physicalWord tables input.val
      assignment)
    (ordinaryCompiledModeBlocks_physicalBeforeAuxiliary
      tables input.val assignment)
    (ordinaryCompiledModeBlocks_auxiliaryOrder
      tables input.val assignment)
    (ordinaryLocallyEven_compiledModeBlocks_localEven
      tables input assignment heven)

/-- The sign of the auxiliary-to-principal permutation is the phase of the numeric word. -/
theorem ordinaryEvenAuxiliaryVertexToPrincipalPerm_sign_eq_numericWord
    (tables : OrdinaryBorderedMatchgatePalette P)
    (input : PlaneInput P)
    (assignment : Fin input.val.edgeCount → Fin 2)
    (heven : OrdinaryLocallyEven tables input assignment)
    (mask : Finset (Fin input.val.edgeCount))
    (hoccupation : ordinaryOccupationBits assignment =
      ordinaryOccupationOfWireMask mask) :
    let haux := ordinaryLocallyEven_auxiliaryCount_even
      tables input assignment heven
    ((((ordinaryEvenAuxiliaryVertexToPrincipalPerm tables input.val
      input.property.1 assignment haux mask hoccupation).sign : ℤ) :
        P.K)) =
      binaryPhaseSign (K := P.K)
        (listOddPhase (fun _ => true)
          ordinaryCompilerModeNumber
          (interleavedModeBlocks
            (ordinaryCompiledModeBlocks tables input.val assignment))) := by
  intro haux
  let word := interleavedModeBlocks
    (ordinaryCompiledModeBlocks tables input.val assignment)
  let support := canonicalFockModesOutsideMask
    (physicalMaskEmbedding
      (auxiliaryPairs := ordinaryAuxiliaryPairCount
        tables input.val) mask)
  let hcard := ordinaryEvenAuxiliaryCompiledModeWord_card
    tables input.val input.property.1 assignment haux mask hoccupation
  let O := support.orderIsoOfFin rfl
  let F := ordinaryEvenAuxiliaryPrincipalModeEquiv tables
    input.val input.property.1 assignment haux mask hoccupation
  let σ := ordinaryEvenAuxiliaryVertexToPrincipalPerm tables
    input.val input.property.1 assignment haux mask hoccupation
  rw [permSign_eq_binaryPhaseSign_modeWord]
  apply congrArg (binaryPhaseSign (K := P.K))
  let selectedRank : Fin support.card → ℕ :=
    fun i => ((O i).val).val
  have horder :
      listOddPhase (fun _ => true) Fin.val
        (List.ofFn fun i => σ i) =
      listOddPhase (fun _ => true) selectedRank
        (List.ofFn fun i => σ i) := by
    apply listOddPhase_constTrue_rank_congr
    intro first _ second _
    change (second < first) ↔ O second < O first
    exact O.lt_iff_lt.symm
  rw [horder]
  have hvalue (i : Fin support.card) :
      selectedRank (σ i) =
        ordinaryCompilerModeNumber
          (word.get (finCongr hcard.symm i)) := by
    change ((O (O.symm (F (finCongr hcard.symm i)))).val).val = _
    rw [O.apply_symm_apply]
    exact ordinaryEvenAuxiliaryPrincipalModeAt_value
      tables input.val input.property.1 assignment mask
        hoccupation (finCongr hcard.symm i)
  have hphase := ordinaryListOddPhase_ofFn_rank_congr
    (fun i : Fin support.card => σ i)
    (fun i : Fin support.card =>
      word.get (finCongr hcard.symm i))
    selectedRank ordinaryCompilerModeNumber hvalue
  rw [hphase]
  have hword :
      (List.ofFn fun i : Fin support.card =>
        word.get (finCongr hcard.symm i)) = word := by
    rw [List.ofFn_congr hcard.symm]
    exact List.ofFn_get word
  rw [hword]

/-- The actual locally even principal permutation sign is the
public Koszul phase, occupied-edge reversal and auxiliary crossing. -/
theorem ordinaryLocallyEvenPrincipalPerm_sign_eq_publicPhase
    (tables : OrdinaryBorderedMatchgatePalette P)
    (input : PlaneInput P)
    (assignment : Fin input.val.edgeCount → Fin 2)
    (heven : OrdinaryLocallyEven tables input assignment)
    (mask : Finset (Fin input.val.edgeCount))
    (hoccupation : ordinaryOccupationBits assignment =
      ordinaryOccupationOfWireMask mask) :
    let haux := ordinaryLocallyEven_auxiliaryCount_even
      tables input assignment heven
    ((((ordinaryEvenAuxiliaryVertexToPrincipalPerm tables input.val
      input.property.1 assignment haux mask hoccupation).sign : ℤ) :
        P.K)) =
      binaryPhaseSign (K := P.K)
        (koszulBinaryPhase input.val
            (ordinaryOccupationBits assignment) +
          (∑ edge : Fin input.val.edgeCount,
            ordinaryOccupationBits assignment edge) +
          auxiliaryPairCrossPhase
            (ordinaryCompiledModeBlocks tables input.val assignment)) := by
  intro haux
  rw [ordinaryEvenAuxiliaryVertexToPrincipalPerm_sign_eq_numericWord
      tables input assignment heven mask hoccupation,
    ordinaryCompiled_numericPhase_eq_augmentedPhase,
    ordinaryLocallyEven_compiledModeWord_phase
      tables input assignment heven]
  congr 1
  have hsum :
      (∑ edge : Fin input.val.edgeCount,
        (ordinaryOccupiedWidth assignment edge : ZMod 2)) =
      ∑ edge : Fin input.val.edgeCount,
        ordinaryOccupationBits assignment edge := by
    apply Finset.sum_congr rfl
    intro edge _
    by_cases h : assignment edge = 1 <;>
      simp [ordinaryOccupiedWidth, ordinaryOccupationBits, h]
  rw [hsum]

end SymPlGH.Bridge.Gaussian
