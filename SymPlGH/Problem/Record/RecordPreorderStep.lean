module

public import SymPlGH.Problem.Record.RecordCompletionCandidatesProgram
public import SymPlGH.Problem.Record.RecordMessagePivotSelection
public import SymPlGH.Complexity.Structured.FramedListCons

/-!
# The binary record step with preorder completion words

The local symbol precedes the left and right completion words. Every node
uses the same framed word encoding. The pivot selector returns original
completion words with their original messages.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH SymPlGH.Complexity.Structured
open PlanarCounting.Statement

/-- Join the three independent completion words in preorder. -/
def preorderCompletionWord {Local : Type} (choice : Local)
    (left right : List Local) : List Local :=
  choice :: (left ++ right)

/-- An exact roster stores actual completion words and their messages, and
generates the whole completion span. -/
structure CompletionRoster {K Local W : Type} [Field K] {width : ℕ}
    (word : W → List Local) (message : W → Fin width → K)
    (rows : List (WitnessMessage K (List Local) width)) : Prop where
  realizes : ∀ row ∈ rows, ∃ w, row = (word w, message w)
  spans : sampleVectorSpan Prod.snd rows = Submodule.span K (Set.range message)

private theorem exists_map_eq_of_realizes {W Row : Type} (assemble : W → Row) (rows : List Row)
    (realizes : ∀ row ∈ rows, ∃ w, row = assemble w) : ∃ labels : List W, labels.map assemble = rows := by
  induction rows with
  | nil => exact ⟨[], rfl⟩
  | cons row rest ih =>
      obtain ⟨head, hhead⟩ := realizes row List.mem_cons_self
      obtain ⟨tail, htail⟩ := ih (fun value member => realizes value (List.mem_cons_of_mem _ member))
      exact ⟨head :: tail, by rw [List.map_cons, ← hhead, htail]⟩

private theorem sampleVectorSpan_map {K I A B : Type} [Field K]
    (feature : B → I → K) (write : A → B) (samples : List A) :
    sampleVectorSpan feature (samples.map write) = sampleVectorSpan (fun a => feature (write a)) samples := by
  unfold sampleVectorSpan
  congr 1
  ext vector
  constructor
  · rintro ⟨b, hb, rfl⟩
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hb
    exact ⟨a, ha, rfl⟩
  · rintro ⟨a, ha, rfl⟩
    exact ⟨write a, List.mem_map.mpr ⟨a, ha, rfl⟩, rfl⟩

variable (F : ExactFieldPresentation) {Local : Type} [Fintype Local] (localBits : BitEncoding Local)
variable {l r h : ℕ}
variable (node : Local → (Fin l → F.K) →ₗ[F.K] (Fin r → F.K) →ₗ[F.K] (Fin h → F.K))

abbrev preorderRecordBits (F : ExactFieldPresentation) {Local : Type}
    (localBits : BitEncoding Local) (width : ℕ) :=
  witnessedMessageBits F (listBitEncoding localBits) width

abbrev preorderInputs (F : ExactFieldPresentation) {Local : Type}
    (localBits : BitEncoding Local) (l r : ℕ) :=
  prodBitEncoding (listBitEncoding localBits)
    (prodBitEncoding (listBitEncoding (preorderRecordBits F localBits l))
      (listBitEncoding (preorderRecordBits F localBits r)))

def preorderWordProgram {Local : Type} (localBits : BitEncoding Local) :
    Program (Local × List Local × List Local) (List Local)
      (prodBitEncoding localBits (prodBitEncoding (listBitEncoding localBits) (listBitEncoding localBits)))
      (listBitEncoding localBits) :=
  (consFramedList localBits).comp
    ((Program.identity localBits).parallel (appendFramedList localBits))

@[simp] theorem preorderWordProgram_run {Local : Type} (localBits : BitEncoding Local)
    (word : Local × List Local × List Local) :
    (preorderWordProgram localBits).run word = preorderCompletionWord word.1 word.2.1 word.2.2 := by
  rcases word with ⟨u, left, right⟩
  simp [preorderWordProgram, preorderCompletionWord]

def preorderBinaryCandidates :
    Program
      (List Local × (List (WitnessMessage F.K (List Local) l) × List (WitnessMessage F.K (List Local) r)))
      (List (WitnessMessage F.K (List Local) h))
      (preorderInputs F localBits l r) (listBitEncoding (preorderRecordBits F localBits h)) :=
  (mapFramedList ((preorderWordProgram localBits).parallel (Program.identity (messageBits F h)))).comp
    (mergeCompletionCandidatesProgram F localBits (listBitEncoding localBits) (listBitEncoding localBits) node)

private theorem preorderBinaryCandidates_run {Left Right : Type} (choices : List Local)
    (left : List Left) (right : List Right) (leftWord : Left → List Local) (rightWord : Right → List Local)
    (leftMessage : Left → Fin l → F.K) (rightMessage : Right → Fin r → F.K) :
    (preorderBinaryCandidates F localBits node).run
        (choices, left.map fun a => (leftWord a, leftMessage a), right.map fun b => (rightWord b, rightMessage b)) =
      (mergeCompletions choices.attach left right).map fun w =>
        (preorderCompletionWord w.1.val (leftWord w.2.1) (rightWord w.2.2),
          mergeCompletionMessage (fun u => node u.val) leftMessage rightMessage w) := by
  have raw := mergeCompletionCandidatesProgram_run F localBits (listBitEncoding localBits)
    (listBitEncoding localBits) node (choices.attach.map Subtype.val)
    (left.map fun a => (leftWord a, leftMessage a)) (right.map fun b => (rightWord b, rightMessage b))
  rw [List.attach_map_subtype_val] at raw
  simp only [preorderBinaryCandidates, Program.comp_run, raw, mapFramedList_run, List.map_map]
  simp [mergeCompletions, SProd.sprod, List.product, List.flatMap_map, List.map_flatMap, List.map_map,
    Function.comp_def, mergeCompletionMessage]

/-- Compute and compress the parent completion roster, preserving a shared
encoding for witnesses at every depth. -/
def preorderBinaryRecordProgram :
    Program
      (List Local × (List (WitnessMessage F.K (List Local) l) × List (WitnessMessage F.K (List Local) r)))
      (List (WitnessMessage F.K (List Local) h))
      (preorderInputs F localBits l r) (listBitEncoding (preorderRecordBits F localBits h)) :=
  (messagePivotSelectionProgram F.toValueCodecPresentation (listBitEncoding localBits) h).comp
    (preorderBinaryCandidates F localBits node)

/-- Each retained row is a genuine admitted parent completion. The returned
messages span the full parent space, using at most one row per coordinate. -/
theorem preorderBinaryRecordProgram_spec {Left Right : Type} (choices : List Local)
    (leftWord : Left → List Local) (rightWord : Right → List Local)
    (leftMessage : Left → Fin l → F.K) (rightMessage : Right → Fin r → F.K)
    (left : List (WitnessMessage F.K (List Local) l)) (right : List (WitnessMessage F.K (List Local) r))
    (leftRoster : CompletionRoster leftWord leftMessage left)
    (rightRoster : CompletionRoster rightWord rightMessage right) :
    let kept := (preorderBinaryRecordProgram F localBits node).run (choices, left, right)
    CompletionRoster
      (fun w : {u : Local // u ∈ choices} × Left × Right =>
        preorderCompletionWord w.1.val (leftWord w.2.1) (rightWord w.2.2))
      (mergeCompletionMessage (fun u => node u.val) leftMessage rightMessage) kept ∧
      kept.length ≤ h := by
  obtain ⟨leftSamples, leftRead⟩ := exists_map_eq_of_realizes _ _ leftRoster.realizes
  obtain ⟨rightSamples, rightRead⟩ := exists_map_eq_of_realizes _ _ rightRoster.realizes
  have leftSpan := leftRoster.spans
  have rightSpan := rightRoster.spans
  rw [← leftRead, sampleVectorSpan_map] at leftSpan
  rw [← rightRead, sampleVectorSpan_map] at rightSpan
  let candidateRows := (preorderBinaryCandidates F localBits node).run (choices, left, right)
  have exactCandidates : candidateRows = (mergeCompletions choices.attach leftSamples rightSamples).map
      (fun w => (preorderCompletionWord w.1.val (leftWord w.2.1) (rightWord w.2.2),
        mergeCompletionMessage (fun u => node u.val) leftMessage rightMessage w)) := by
    dsimp only [candidateRows]
    rw [← leftRead, ← rightRead, preorderBinaryCandidates_run]
  obtain ⟨retained, span, length⟩ := messagePivotSelectionProgram_spec
    F.toValueCodecPresentation (listBitEncoding localBits) candidateRows
  let kept := (preorderBinaryRecordProgram F localBits node).run (choices, left, right)
  have exactSpan : sampleVectorSpan (F := F.K) Prod.snd kept =
      sampleVectorSpan (F := F.K) Prod.snd candidateRows := span
  refine ⟨⟨?_, ?_⟩, length⟩
  · intro row member
    have inCandidates := retained row member
    rw [exactCandidates] at inCandidates
    obtain ⟨w, _, equal⟩ := List.mem_map.mp inCandidates
    exact ⟨w, equal.symm⟩
  · change sampleVectorSpan (F := F.K) Prod.snd kept = _
    rw [exactSpan, exactCandidates, sampleVectorSpan_map]
    exact mergeCompletions_span (fun u : {u : Local // u ∈ choices} => node u.val) leftMessage rightMessage
      choices.attach leftSamples rightSamples (List.mem_attach choices) leftSpan rightSpan

end SymPlGH.Record
