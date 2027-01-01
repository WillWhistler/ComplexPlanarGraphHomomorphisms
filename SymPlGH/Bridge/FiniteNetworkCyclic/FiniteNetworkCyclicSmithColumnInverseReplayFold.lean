module

public import SymPlGH.Bridge.FiniteNetworkCyclic.FiniteNetworkCyclicSmithColumnInverseReplayStep
public import SymPlGH.Bridge.FiniteNetworkCyclic.FiniteNetworkCyclicSmithDenseClearColumnSweepCap
public import SymPlGH.Complexity.Structured.CappedThreadFold
public import SymPlGH.Complexity.Structured.PhysicalMonomialBudget

/-!
# Source-paid inverse replay of Smith column operations

The list is supplied in reverse matrix-operation order. Every entry
is a physically encoded swap or shear control. A capped threaded fold
gives a total standard-TM2 program; valid canonical cosets and valid
controls keep all ordinary fold prefixes inside the printed cap.
-/

@[expose] public section

namespace SymPlGH.Bridge.FiniteNetworkCyclicSmith

open SymPlGH.Complexity SymPlGH.Complexity.Structured
open SymPlGH.Complexity.TM2ThreadedListFold

abbrev N_finiteNetworkCyclicSmithColumnInverseReplayFold := natBitEncoding
abbrev FiniteNetworkCyclicSmithColumnInverseReplayFold.NumericControl :=
  prodBitEncoding (prodBitEncoding N_finiteNetworkCyclicSmithColumnInverseReplayFold N_finiteNetworkCyclicSmithColumnInverseReplayFold) N_finiteNetworkCyclicSmithColumnInverseReplayFold
open FiniteNetworkCyclicSmithColumnInverseReplayFold
abbrev FiniteNetworkCyclicSmithColumnInverseReplayFold.EntryEncoding :=
  prodBitEncoding boolBitEncoding NumericControl
noncomputable abbrev FiniteNetworkCyclicSmithColumnInverseReplayFold.SourceEncoding :=
  inputEncoding cosetEncoding EntryEncoding

/-- Both recorded columns are in range. A shear also uses distinct
columns. A swap may have equal columns. -/
def InverseColumnReplayEntryValid (count : ℕ)
    (entry : Bool × ((ℕ × ℕ) × ℕ)) : Prop :=
  entry.2.1.2 < count ∧ entry.2.2 < count ∧
    (¬ entry.1 → entry.2.1.2 ≠ entry.2.2)

/-- One inverse replay step keeps the variable count. -/
theorem inverseColumnReplayStep_count
    (modulus : ℕ) (coset : CosetWord)
    (entry : Bool × ((ℕ × ℕ) × ℕ)) :
    (inverseColumnReplayStep modulus coset entry).1 = coset.1 := by
  rcases entry with ⟨tag, ⟨⟨scalar, source⟩, target⟩⟩
  by_cases htag : tag
  · simp [inverseColumnReplayStep, htag, swapCosetColumns]
  · simp [inverseColumnReplayStep, htag,
      cyclicColumnForwardCosetProgram_run,
      columnBackwardFramedCoset]

/-- One inverse replay step keeps a coset valid. -/
theorem inverseColumnReplayStep_valid_ofEntry
    (modulus : ℕ) (coset : CosetWord)
    (hvalid : CosetValid modulus coset)
    (entry : Bool × ((ℕ × ℕ) × ℕ))
    (hentry : InverseColumnReplayEntryValid coset.1 entry) :
    CosetValid modulus
      (inverseColumnReplayStep modulus coset entry) := by
  rcases entry with ⟨tag, ⟨⟨scalar, source⟩, target⟩⟩
  obtain ⟨hsource, htarget, hdistinct⟩ := hentry
  let sourceIndex : Fin coset.1 := ⟨source, hsource⟩
  let targetIndex : Fin coset.1 := ⟨target, htarget⟩
  by_cases htag : tag
  · simpa [inverseColumnReplayStep, htag] using
      (swapCosetColumns_valid modulus source target coset
        hvalid hsource htarget)
  · have hne : sourceIndex ≠ targetIndex := by
      intro heq
      exact hdistinct htag (congrArg Fin.val heq)
    simpa [sourceIndex, targetIndex] using
      (inverseColumnReplayStep_valid modulus coset hvalid
        tag scalar sourceIndex targetIndex hne)

/-- Every prefix keeps a canonical coset of the original width. -/
theorem inverseColumnReplay_prefix_valid
    (modulus : ℕ) (initial : CosetWord)
    (entries : List (Bool × ((ℕ × ℕ) × ℕ)))
    (hvalid : CosetValid modulus initial)
    (hentries : ∀ entry ∈ entries,
      InverseColumnReplayEntryValid initial.1 entry) :
    CosetValid modulus
        (stateAfter (inverseColumnReplayStepProgram modulus).run
          initial entries) ∧
      (stateAfter (inverseColumnReplayStepProgram modulus).run
          initial entries).1 = initial.1 := by
  induction entries using List.reverseRecOn with
  | nil => exact ⟨hvalid, rfl⟩
  | @append_singleton previous entry ih =>
      have hprev : ∀ item ∈ previous,
          InverseColumnReplayEntryValid initial.1 item := by
        intro item hitem
        exact hentries item (by simp [hitem])
      obtain ⟨hcurrent, hwidth⟩ := ih hprev
      have hentry : InverseColumnReplayEntryValid
          (stateAfter (inverseColumnReplayStepProgram modulus).run
            initial previous).1 entry := by
        rw [hwidth]
        exact hentries entry (by simp)
      rw [stateAfter_append_singleton,
        inverseColumnReplayStepProgram_run]
      exact ⟨inverseColumnReplayStep_valid_ofEntry modulus _
        hcurrent entry hentry,
          (inverseColumnReplayStep_count modulus _ entry).trans hwidth⟩

/-- A total source-paid standard TM2. On canonical inputs with valid
controls the reset branch never fires, so the result is the ordinary
inverse column-operation fold. -/
noncomputable def inverseColumnReplaySourceFold
    (modulus : ℕ) :
    Program (CosetWord × List (Bool × ((ℕ × ℕ) × ℕ)))
      CosetWord SourceEncoding cosetEncoding := by
  let initial : Program _ CosetWord SourceEncoding cosetEncoding :=
    projectFirst cosetEncoding (listBitEncoding EntryEncoding)
  let entries : Program _ (List (Bool × ((ℕ × ℕ) × ℕ)))
      SourceEncoding (listBitEncoding EntryEncoding) :=
    projectSecond cosetEncoding (listBitEncoding EntryEncoding)
  let cap := physicalMonomialBudget SourceEncoding
    (64 * (N_finiteNetworkCyclicSmithColumnInverseReplayFold.size modulus + 2)) 2
  exact (projectSecond unaryNatBitEncoding cosetEncoding).comp
    ((cappedThreadFold cosetEncoding EntryEncoding
      (inverseColumnReplayStepProgram modulus) (0, ([], []))).comp
        ((cap.fanout initial).fanout entries))

/-- Under the prefix bound the inverse column replay fold computes the uncapped fold. -/
theorem inverseColumnReplaySourceFold_exact_ofPrefixBound
    (modulus : ℕ) (initial : CosetWord)
    (entries : List (Bool × ((ℕ × ℕ) × ℕ)))
    (hprefix : ∀ consumed remaining,
      entries = consumed ++ remaining →
      cosetEncoding.size
        (stateAfter (inverseColumnReplayStepProgram modulus).run
          initial consumed) ≤
        64 * (N_finiteNetworkCyclicSmithColumnInverseReplayFold.size modulus + 2) *
          (SourceEncoding.size (initial, entries) + 1) ^ 2) :
    (inverseColumnReplaySourceFold modulus).run
      (initial, entries) =
      foldWords (inverseColumnReplayStepProgram modulus).run
        (initial, entries) := by
  change ((cappedThreadFold cosetEncoding EntryEncoding
      (inverseColumnReplayStepProgram modulus) (0, ([], []))).run
        (((physicalMonomialBudget SourceEncoding
          (64 * (N_finiteNetworkCyclicSmithColumnInverseReplayFold.size modulus + 2)) 2).run
            (initial, entries), initial), entries)).2 = _
  rw [physicalMonomialBudget_run]
  rw [cappedThreadFold_run_of_prefixBound
    cosetEncoding EntryEncoding
    (inverseColumnReplayStepProgram modulus)
    (0, ([], [])) initial
    (64 * (N_finiteNetworkCyclicSmithColumnInverseReplayFold.size modulus + 2) *
      (SourceEncoding.size (initial, entries) + 1) ^ 2)
    entries hprefix]

/-- Canonical offset framing pays for the declared vector width in
the complete physical source. -/
theorem inverseColumnReplay_sourceWidth_le
    (modulus : ℕ) (initial : CosetWord)
    (entries : List (Bool × ((ℕ × ℕ) × ℕ)))
    (hvalid : CosetValid modulus initial) :
    initial.1 ≤ SourceEncoding.size (initial, entries) := by
  have hoffset : initial.1 ≤
      (listBitEncoding N_finiteNetworkCyclicSmithColumnInverseReplayFold).size initial.2.1 := by
    rw [← hvalid.2.1]
    exact length_le_listBitEncodingSize N_finiteNetworkCyclicSmithColumnInverseReplayFold initial.2.1
  have hpart : (listBitEncoding natBitEncoding).size initial.2.1 ≤
      cosetEncoding.size initial := by
    change (listBitEncoding natBitEncoding).size initial.2.1 ≤
      (prodBitEncoding natBitEncoding
        (prodBitEncoding (listBitEncoding natBitEncoding)
          (listBitEncoding (listBitEncoding natBitEncoding)))).size initial
    simp only [prodBitEncoding_size]
    omega
  have hsource : cosetEncoding.size initial ≤
      SourceEncoding.size (initial, entries) := by
    simp only [SourceEncoding, inputEncoding,
      prodBitEncoding_size]
    omega
  exact hoffset.trans (hpart.trans hsource)

/-- Valid column controls guarantee the required source-relative
prefix cap, using the fixed-modulus canonical coset size estimate. -/
theorem inverseColumnReplay_prefix_sourceCap
    (modulus : ℕ) (initial : CosetWord)
    (entries : List (Bool × ((ℕ × ℕ) × ℕ)))
    (hvalid : CosetValid modulus initial)
    (hentries : ∀ entry ∈ entries,
      InverseColumnReplayEntryValid initial.1 entry)
    (consumed remaining : List (Bool × ((ℕ × ℕ) × ℕ)))
    (hsplit : entries = consumed ++ remaining) :
    cosetEncoding.size
      (stateAfter (inverseColumnReplayStepProgram modulus).run
        initial consumed) ≤
      64 * (N_finiteNetworkCyclicSmithColumnInverseReplayFold.size modulus + 2) *
        (SourceEncoding.size (initial, entries) + 1) ^ 2 := by
  let current := stateAfter
    (inverseColumnReplayStepProgram modulus).run initial consumed
  have hconsumed : ∀ entry ∈ consumed,
      InverseColumnReplayEntryValid initial.1 entry := by
    intro entry hentry
    exact hentries entry (by rw [hsplit]; simp [hentry])
  obtain ⟨hcurrent, hwidth⟩ :=
    inverseColumnReplay_prefix_valid modulus initial consumed
      hvalid hconsumed
  have hsource := inverseColumnReplay_sourceWidth_le
    modulus initial entries hvalid
  have hpower : (current.1 + 1) ^ 2 ≤
      (SourceEncoding.size (initial, entries) + 1) ^ 2 := by
    rw [hwidth]
    exact Nat.pow_le_pow_left (Nat.add_le_add_right hsource 1) 2
  have hcanonical := canonicalCoset_size_le modulus current hcurrent
  calc
    cosetEncoding.size current ≤
        16 * (N_finiteNetworkCyclicSmithColumnInverseReplayFold.size modulus + 2) * (current.1 + 1) ^ 2 :=
      hcanonical
    _ ≤ 16 * (N_finiteNetworkCyclicSmithColumnInverseReplayFold.size modulus + 2) *
        (SourceEncoding.size (initial, entries) + 1) ^ 2 := by
      exact Nat.mul_le_mul_left _ hpower
    _ ≤ 64 * (N_finiteNetworkCyclicSmithColumnInverseReplayFold.size modulus + 2) *
        (SourceEncoding.size (initial, entries) + 1) ^ 2 := by
      exact Nat.mul_le_mul_right _
        (Nat.mul_le_mul_right _ (by omega : 16 ≤ 64))

/-- The standard-TM2 replay is exact on every valid canonical coset
with a valid physically supplied control list. -/
theorem inverseColumnReplaySourceFold_exact
    (modulus : ℕ) (initial : CosetWord)
    (entries : List (Bool × ((ℕ × ℕ) × ℕ)))
    (hvalid : CosetValid modulus initial)
    (hentries : ∀ entry ∈ entries,
      InverseColumnReplayEntryValid initial.1 entry) :
    (inverseColumnReplaySourceFold modulus).run
      (initial, entries) =
      foldWords (inverseColumnReplayStepProgram modulus).run
        (initial, entries) := by
  apply inverseColumnReplaySourceFold_exact_ofPrefixBound
  intro consumed remaining hsplit
  exact inverseColumnReplay_prefix_sourceCap modulus initial
    entries hvalid hentries consumed remaining hsplit

/-- The paid replay output is itself a canonical coset at the
original width, for every valid supplied transcript. -/
theorem inverseColumnReplaySourceFold_valid
    (modulus : ℕ) (initial : CosetWord)
    (entries : List (Bool × ((ℕ × ℕ) × ℕ)))
    (hvalid : CosetValid modulus initial)
    (hentries : ∀ entry ∈ entries,
      InverseColumnReplayEntryValid initial.1 entry) :
    CosetValid modulus
        ((inverseColumnReplaySourceFold modulus).run
          (initial, entries)) ∧
      ((inverseColumnReplaySourceFold modulus).run
          (initial, entries)).1 = initial.1 := by
  rw [inverseColumnReplaySourceFold_exact modulus initial
    entries hvalid hentries]
  exact inverseColumnReplay_prefix_valid modulus initial entries
    hvalid hentries

end SymPlGH.Bridge.FiniteNetworkCyclicSmith
