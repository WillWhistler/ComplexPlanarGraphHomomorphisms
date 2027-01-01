module

public import SymPlGH.Problem.Record.RecordPreorderStep
public import SymPlGH.Complexity.Structured.FramedListSingleton

/-!
# Leaf and unary record clients

Leaf messages come from a fixed finite table. A unary map uses the
binary client with a scalar-one message and an empty word on the right.
Both clients retain only original completion words with exact messages.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH SymPlGH.Complexity.Structured
open PlanarCounting.Statement

variable (F : ExactFieldPresentation) {Local : Type} [Fintype Local] (localBits : BitEncoding Local)
variable {width : ℕ}

local notation "Roster" => List (WitnessMessage F.K (List Local) width)
local notation "RosterBits" => listBitEncoding (witnessedMessageBits F (listBitEncoding localBits) width)
local notation "ChoiceBits" => listBitEncoding localBits

def leafCandidates (table : Local → Fin width → F.K) :
    Program (List Local) Roster ChoiceBits RosterBits :=
  mapFramedList ((singletonFramedList localBits).fanout (ofFiniteDomain localBits (messageBits F width) table))

/-- Compute the compressed roster for the admitted leaf choices. -/
def preorderLeafRecordProgram (table : Local → Fin width → F.K) :
    Program (List Local) Roster ChoiceBits RosterBits :=
  (messagePivotSelectionProgram F.toValueCodecPresentation ChoiceBits width).comp (leafCandidates F localBits table)

/-- The leaf record program gives a completion roster of at most `width` rows for the leaf choices. -/
theorem preorderLeafRecordProgram_spec (table : Local → Fin width → F.K) (choices : List Local) :
    let rows := (preorderLeafRecordProgram F localBits table).run choices
    CompletionRoster (fun a : {u : Local // u ∈ choices} => [a.val]) (fun a => table a.val) rows ∧
      rows.length ≤ width := by
  let candidates := (leafCandidates F localBits table).run choices
  have exactCandidates : candidates = choices.map fun a => ([a], table a) := by
    simp [candidates, leafCandidates]
  obtain ⟨retained, sameSpan, count⟩ :=
    messagePivotSelectionProgram_spec F.toValueCodecPresentation ChoiceBits candidates
  let rows := (preorderLeafRecordProgram F localBits table).run choices
  have spans : sampleVectorSpan (F := F.K) Prod.snd rows = sampleVectorSpan (F := F.K) Prod.snd candidates := sameSpan
  refine ⟨⟨?_, ?_⟩, count⟩
  · intro row member
    have candidate := retained row member
    rw [exactCandidates] at candidate
    obtain ⟨a, mem, value⟩ := List.mem_map.mp candidate
    exact ⟨⟨a, mem⟩, value.symm⟩
  · change sampleVectorSpan (F := F.K) Prod.snd rows = _
    rw [spans, exactCandidates]
    unfold sampleVectorSpan
    congr 1
    ext vector
    simp only [Set.mem_image, Set.mem_ofPred_eq, List.mem_map, Set.mem_range]
    constructor
    · rintro ⟨_, ⟨a, mem, rfl⟩, rfl⟩
      exact ⟨⟨a, mem⟩, rfl⟩
    · rintro ⟨a, rfl⟩
      exact ⟨([a.val], table a.val), ⟨a.val, a.prop, rfl⟩, rfl⟩

/-- The leaf record program returns nothing on empty input. -/
@[simp] theorem preorderLeafRecordProgram_empty (table : Local → Fin width → F.K) :
    (preorderLeafRecordProgram F localBits table).run [] = [] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro row member
  obtain ⟨choice, _⟩ := (preorderLeafRecordProgram_spec F localBits table []).1.realizes row member
  exact List.not_mem_nil choice.prop

def unaryBilinear {K : Type} [Field K]
    (M : (Fin width → K) →ₗ[K] (Fin width → K)) :
    (Fin width → K) →ₗ[K] (Fin 1 → K) →ₗ[K] (Fin width → K) :=
  ((LinearMap.lsmul K (Fin width → K)).comp (LinearMap.proj (0 : Fin 1))).flip.comp M

@[simp] theorem unaryBilinear_apply {K : Type} [Field K]
    (M : (Fin width → K) →ₗ[K] (Fin width → K)) (x : Fin width → K) (z : Fin 1 → K) :
    unaryBilinear M x z = z 0 • M x := rfl

def unitRoster (K Local : Type) [One K] : List (WitnessMessage K (List Local) 1) :=
  [([], fun _ => 1)]

private theorem unitRoster_complete (K Local : Type) [Field K] :
    CompletionRoster (fun _ : Unit => ([] : List Local)) (fun _ _ => (1 : K)) (unitRoster K Local) := by
  refine ⟨?_, ?_⟩
  · intro row member
    exact ⟨(), by simpa [unitRoster] using member⟩
  · simp [sampleVectorSpan, unitRoster, Set.range_const]

/-- Compute the unary roster using a fixed scalar-one right child. -/
def preorderUnaryRecordProgram (table : Local → (Fin width → F.K) →ₗ[F.K] (Fin width → F.K)) :
    Program (List Local × Roster) Roster (prodBitEncoding ChoiceBits RosterBits) RosterBits := by
  let input := prodBitEncoding ChoiceBits RosterBits
  let right := constant input (listBitEncoding (witnessedMessageBits F ChoiceBits 1)) (unitRoster F.K Local)
  let pair := (projectSecond ChoiceBits RosterBits).fanout right
  exact (preorderBinaryRecordProgram F localBits (fun u => unaryBilinear (table u))).comp
    ((projectFirst ChoiceBits RosterBits).fanout pair)

/-- From a roster for the child, the unary record program gives a completion roster of at most
    `width` rows for the unary node. -/
theorem preorderUnaryRecordProgram_spec {Child : Type}
    (table : Local → (Fin width → F.K) →ₗ[F.K] (Fin width → F.K)) (choices : List Local)
    (word : Child → List Local) (message : Child → Fin width → F.K) (child : Roster)
    (childRoster : CompletionRoster word message child) :
    let rows := (preorderUnaryRecordProgram F localBits table).run (choices, child)
    CompletionRoster
      (fun a : {u : Local // u ∈ choices} × Child => a.1.val :: word a.2)
      (fun a => table a.1.val (message a.2)) rows ∧ rows.length ≤ width := by
  let rows := (preorderUnaryRecordProgram F localBits table).run (choices, child)
  have exactRows := preorderBinaryRecordProgram_spec F localBits (fun u => unaryBilinear (table u)) choices
    word (fun _ : Unit => []) message (fun _ _ => 1) child (unitRoster F.K Local) childRoster
    (unitRoster_complete F.K Local)
  rcases exactRows with ⟨exactRoster, count⟩
  refine ⟨⟨?_, ?_⟩, count⟩
  · intro row member
    obtain ⟨⟨choice, assign, ignored⟩, equal⟩ := exactRoster.realizes row member
    exact ⟨(choice, assign), by simpa [preorderCompletionWord, mergeCompletionMessage] using equal⟩
  · change sampleVectorSpan Prod.snd rows = _
    have oldSpan : sampleVectorSpan Prod.snd rows = Submodule.span F.K (Set.range
      (mergeCompletionMessage (fun u : {u : Local // u ∈ choices} => unaryBilinear (table u.val))
        message (fun _ : Unit => fun _ => (1 : F.K)))) := exactRoster.spans
    rw [oldSpan]
    congr 1
    ext vector
    constructor
    · rintro ⟨⟨choice, assign, ignored⟩, equal⟩
      exact ⟨(choice, assign), by simpa [mergeCompletionMessage] using equal⟩
    · rintro ⟨⟨choice, assign⟩, equal⟩
      exact ⟨(choice, assign, ()), by simpa [mergeCompletionMessage] using equal⟩

end SymPlGH.Record
