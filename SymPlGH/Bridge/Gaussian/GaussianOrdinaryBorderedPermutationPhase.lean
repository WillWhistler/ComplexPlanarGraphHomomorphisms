module

public import SymPlGH.Bridge.Gaussian.GaussianOrdinaryAffineKoszulPhase
public import SymPlGH.Core.GaussianAuxiliaryPlacementPhase
public import SymPlGH.Core.GaussianRawModeWordPhase
public import SymPlGH.Core.PortOrder

/-!
# The Boolean chart-mode permutation phase

The ordinary Boolean wire has at most one occupied physical mode.
The public dart word orders right before left within each edge,
whereas the augmented Pfaffian matrix numbers physical modes left
before right. Each occupied edge therefore contributes one inversion.
Odd auxiliary chart ranks add an independent vertex-block shuffle.
These identities concern the actual raw-code port order and finite
mode words; they do not identify a sparse-matrix principal minor with
the product of local chart Pfaffians.
-/

@[expose] public section

namespace SymPlGH.Bridge.Gaussian

open SymPlGH.Statement
open SymPlGH.Statement.OddInversions
open SymPlGH.Core
open SymPlGH.Core.Gaussian

/-- Zero or one physical mode is occupied on each Boolean edge. -/
def ordinaryOccupiedWidth {e : ℕ}
    (assignment : Fin e → Fin 2) (edge : Fin e) : ℕ :=
  if assignment edge = 1 then 1 else 0

private theorem ordinaryOccupiedWidth_choose_two_zero
    {e : ℕ} (assignment : Fin e → Fin 2) (edge : Fin e) :
    (ordinaryOccupiedWidth assignment edge).choose 2 = 0 := by
  unfold ordinaryOccupiedWidth
  split_ifs <;> decide

/-- The binary public Koszul phase is the inversion phase of the
literal ordered dart word with occupied-edge Boolean flags. -/
theorem koszulBinaryPhase_eq_publicOddWord
    (code : RawCode)
    (bits : Fin code.edgeCount → ZMod 2) :
    koszulBinaryPhase code bits =
      listOddPhase
        (fun dart : Dart code => binaryOdd (bits dart.1))
        (pairedRank (code := code)) (orderedDarts code) := by
  unfold koszulBinaryPhase oddInversionCountBits listOddPhase
  rw [← Fintype.sum_prod_type']
  simp

/-- Expanding each occupied Boolean dart to its single physical
mode leaves exactly the official public Koszul phase. -/
theorem ordinaryPublicModeWord_phase
    (code : RawCode)
    (assignment : Fin code.edgeCount → Fin 2) :
    let width := ordinaryOccupiedWidth assignment
    listOddPhase
        (fun _ : EdgeModeLetter code.edgeCount => true)
        edgeModePublicRank
        (leftWireModeWord width (sidePorts code.left) ++
          rightWireModeWord width (sidePorts code.right)) =
      koszulBinaryPhase code
        (ordinaryOccupationBits assignment) := by
  dsimp only
  rw [listOddPhase_edgeModePublicRank_eq_pairedRank_map,
    wireModeWords_map_dart,
    listOddPhase_expandModeLetters]
  rw [koszulBinaryPhase_eq_publicOddWord]
  apply congrArg (fun odd : Dart code → Bool =>
    listOddPhase odd (pairedRank (code := code))
      (orderedDarts code))
  funext dart
  change (decide (ordinaryOccupiedWidth assignment dart.1 % 2 = 1)) =
    binaryOdd (ordinaryOccupationBits assignment dart.1)
  by_cases h : assignment dart.1 = 1 <;>
    simp [ordinaryOccupiedWidth, ordinaryOccupationBits,
      binaryOdd, h]

/-- For arbitrary well-formed raw codes, physical edge-major mode
order differs from the actual public port order by exactly one
transposition for each occupied Boolean edge. -/
theorem ordinaryPhysicalModeWord_phase
    {P : Presentation 2} (code : RawCode)
    (hcode : code.WellFormed P.palette)
    (assignment : Fin code.edgeCount → Fin 2) :
    let width := ordinaryOccupiedWidth assignment
    listOddPhase
        (fun _ : EdgeModeLetter code.edgeCount => true)
        (edgeModePhysicalRank width)
        (leftWireModeWord width (sidePorts code.left) ++
          rightWireModeWord width (sidePorts code.right)) =
      koszulBinaryPhase code
        (ordinaryOccupationBits assignment) +
      ∑ edge : Fin code.edgeCount,
        (ordinaryOccupiedWidth assignment edge : ZMod 2) := by
  dsimp only
  have hleft : (sidePorts code.left).Perm
      (List.finRange code.edgeCount) := by
    apply List.perm_iff_count.mpr
    intro edge
    rw [hcode.2.2.1, List.count_finRange]
  have hright : (sidePorts code.right).Perm
      (List.finRange code.edgeCount) := by
    apply List.perm_iff_count.mpr
    intro edge
    rw [hcode.2.2.2, List.count_finRange]
  have hphase := listOddPhase_wireWords_correction
    (ordinaryOccupiedWidth assignment)
    (sidePorts code.left) (sidePorts code.right)
    hleft hright
  rw [ordinaryPublicModeWord_phase] at hphase
  have hsum :
      (∑ edge : Fin code.edgeCount,
        (((ordinaryOccupiedWidth assignment edge).choose 2 +
          ordinaryOccupiedWidth assignment edge : ℕ) : ZMod 2)) =
      ∑ edge : Fin code.edgeCount,
        (ordinaryOccupiedWidth assignment edge : ZMod 2) := by
    apply Finset.sum_congr rfl
    intro edge _
    simp [ordinaryOccupiedWidth_choose_two_zero]
  rw [hsum] at hphase
  let phys := listOddPhase
    (fun _ : EdgeModeLetter code.edgeCount => true)
    (edgeModePhysicalRank (ordinaryOccupiedWidth assignment))
    (leftWireModeWord (ordinaryOccupiedWidth assignment)
        (sidePorts code.left) ++
      rightWireModeWord (ordinaryOccupiedWidth assignment)
        (sidePorts code.right))
  let pub := koszulBinaryPhase code
    (ordinaryOccupationBits assignment)
  let occupied := ∑ edge : Fin code.edgeCount,
    (ordinaryOccupiedWidth assignment edge : ZMod 2)
  change phys + pub = occupied at hphase
  change phys = pub + occupied
  have hself : pub + pub = 0 := CharTwo.add_self_eq_zero pub
  calc
    phys = (phys + pub) + pub := by
      rw [add_assoc, hself, add_zero]
    _ = occupied + pub := by rw [hphase]
    _ = pub + occupied := add_comm _ _

/-- Physical occupied modes carry their actual edge-major number;
auxiliary modes occupy the suffix after all `2e` wire endpoints. -/
def ordinaryAugmentedModeRank
    {e : ℕ} (width : Fin e → ℕ) :
    EdgeModeLetter e ⊕ ℕ → ℕ
  | .inl letter => edgeModePhysicalRank width letter
  | .inr auxiliary => 2 * e + auxiliary

private theorem listOddPhase_constTrue_map_rank
    {α β : Type} (rank : β → ℕ) (map : α → β)
    (letters : List α) :
    listOddPhase (fun _ : β => true) rank
        (letters.map map) =
      listOddPhase (fun _ : α => true) (rank ∘ map)
        letters := by
  unfold listOddPhase
  let E : Fin (letters.map map).length ≃ Fin letters.length :=
    finCongr (List.length_map map)
  apply Fintype.sum_equiv E
  intro i
  apply Fintype.sum_equiv E
  intro j
  simp [E]

/-- The actual augmented-mode permutation phase, for any finite
vertex-block word whose physical part is the raw-code port word.
The order hypotheses say that auxiliary indices form a monotone
suffix in the compiled matrix. Local evenness is the coefficient
support condition; it does not assert that a parity-compatible term
has nonzero chart coefficient. -/
theorem ordinaryBorderedInterleavedModeWord_phase
    {P : Presentation 2} (code : RawCode)
    (hcode : code.WellFormed P.palette)
    (assignment : Fin code.edgeCount → Fin 2)
    (blocks : List
      (List (EdgeModeLetter code.edgeCount ⊕ ℕ) ×
       List (EdgeModeLetter code.edgeCount ⊕ ℕ)))
    (hphysicalWord :
      physicalModeBlocks blocks =
        (leftWireModeWord (ordinaryOccupiedWidth assignment)
            (sidePorts code.left) ++
          rightWireModeWord (ordinaryOccupiedWidth assignment)
            (sidePorts code.right)).map Sum.inl)
    (hphysicalAux :
      ∀ physical ∈ physicalModeBlocks blocks,
        ∀ auxiliary ∈ auxiliaryModeBlocks blocks,
          ordinaryAugmentedModeRank
              (ordinaryOccupiedWidth assignment) physical <
            ordinaryAugmentedModeRank
              (ordinaryOccupiedWidth assignment) auxiliary)
    (hauxOrder : AuxiliaryModeBlocksOrdered
      (ordinaryAugmentedModeRank
        (ordinaryOccupiedWidth assignment)) blocks)
    (heven : ∀ block ∈ blocks,
      (block.1.length + block.2.length) % 2 = 0) :
    listOddPhase
        (fun _ : EdgeModeLetter code.edgeCount ⊕ ℕ => true)
        (ordinaryAugmentedModeRank
          (ordinaryOccupiedWidth assignment))
        (interleavedModeBlocks blocks) =
      koszulBinaryPhase code
          (ordinaryOccupationBits assignment) +
        (∑ edge : Fin code.edgeCount,
          (ordinaryOccupiedWidth assignment edge : ZMod 2)) +
        auxiliaryPairCrossPhase blocks := by
  rw [listOddPhase_interleaved_eq_physical_add_auxiliary
    (ordinaryAugmentedModeRank
      (ordinaryOccupiedWidth assignment))
    blocks hphysicalAux hauxOrder,
    auxiliaryPlacementCrossPhase_eq_pairCrossPhase blocks heven,
    hphysicalWord,
    listOddPhase_constTrue_map_rank]
  change listOddPhase
      (fun _ : EdgeModeLetter code.edgeCount => true)
      (edgeModePhysicalRank (ordinaryOccupiedWidth assignment))
      (leftWireModeWord (ordinaryOccupiedWidth assignment)
          (sidePorts code.left) ++
        rightWireModeWord (ordinaryOccupiedWidth assignment)
          (sidePorts code.right)) +
      auxiliaryPairCrossPhase blocks = _
  rw [ordinaryPhysicalModeWord_phase code hcode assignment]

end SymPlGH.Bridge.Gaussian
