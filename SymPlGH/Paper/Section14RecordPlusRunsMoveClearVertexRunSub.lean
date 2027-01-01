module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveClearVertexShared
public import SymPlGH.Paper.Section14RecordPlusRunsMoveClearVertexChainDefs

/-!
# The clearing of a vertex subdivides the runs (Theorem 14.10, Lemma 14.23)

The clearing at `x`, from the record with the program of the clearing written first (`Record.clearGrown`) to the
cleared record, with the maps `Record.cvBack` and `Record.cvFwd` on the letters and the old nodes those of the
program before the clearing, is a subdivision of the runs (`clearVertex_runSub`): the letters, joins, ends, markers
and shared leaves are those proved for the clearing; the occurrences of the old nodes and the chains of the new nodes
are the fields `occ` to `newChains` of the subdivision, given here as `occs`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record

variable {Pd : PlusData} (Cat : PlusCatalogue Pd) (K : RecordKit)

/-- **The occurrence fields of a subdivision** (`Record.RunSub`, from `occ` to `newChains`). -/
def RunSubOccs (r r' : Record) (back fwd : WPos → WPos) (bBack bFwd : ℕ → WBlock → WBlock) (Old : ℕ → Prop) : Prop :=
  (∀ q, Old q → ∀ p y, Record.WOcc Cat K r q p y → Record.WOcc Cat K r' q p (fwd y)) ∧
  (∀ q, Old q → ∀ p y, Record.WOcc Cat K r q p y → back (fwd y) = y) ∧
  (∀ q, Old q → ∀ p x, Record.WOcc Cat K r' q p x →
    ∃ x', Record.WLinked Cat K r' x x' ∧ Record.WOcc Cat K r q p (back x')) ∧
  (∀ q, Old q → 0 < Record.itemLen Cat r q → ∀ B, Record.WBlockAt Cat K r' q B →
    Record.WBlockAt Cat K r q (bBack q B)) ∧
  (∀ q, Old q → 0 < Record.itemLen Cat r q → ∀ B B', Record.WBlockAt Cat K r q B → Record.WBlockAt Cat K r q B' →
    Record.WStep Cat K r q B B' → Record.WChainLinked Cat K r' q (bFwd q B) (bFwd q B')) ∧
  (∀ q, Old q → 0 < Record.itemLen Cat r q → ∀ B, Record.WBlockAt Cat K r' q B →
    Record.WChainLinked Cat K r' q B (bFwd q (bBack q B))) ∧
  (∀ q < r'.program.length, ¬ Old q → ∀ p x y, Record.WOcc Cat K r' q p x →
    Record.WOcc Cat K r' q p y → Record.WLinked Cat K r' x y) ∧
  (∀ q < r'.program.length, ¬ Old q → ∀ B B', Record.WBlockAt Cat K r' q B →
    Record.WBlockAt Cat K r' q B' → Record.WChainLinked Cat K r' q B B')

/-- **The chains of the old nodes through the clearing**: maps of the occurrences back and forward such that every
occurrence of an old node after the clearing goes back to an occurrence before, every old step goes forward to a
chain of steps, and every occurrence after lies on a chain with the image of its image back, for the nodes of
positive length. -/
def CvBlockFields (r : Record) (x : ℕ) : Prop :=
  ∃ bBack bFwd : ℕ → WBlock → WBlock,
    (∀ q < r.program.length, 0 < Record.itemLen Cat (r.clearGrown x) q → ∀ B,
      Record.WBlockAt Cat K (r.clearVertex x) q B → Record.WBlockAt Cat K (r.clearGrown x) q (bBack q B)) ∧
    (∀ q < r.program.length, 0 < Record.itemLen Cat (r.clearGrown x) q → ∀ B B',
      Record.WBlockAt Cat K (r.clearGrown x) q B →
      Record.WBlockAt Cat K (r.clearGrown x) q B' → Record.WStep Cat K (r.clearGrown x) q B B' →
      Record.WChainLinked Cat K (r.clearVertex x) q (bFwd q B) (bFwd q B')) ∧
    (∀ q < r.program.length, 0 < Record.itemLen Cat (r.clearGrown x) q → ∀ B,
      Record.WBlockAt Cat K (r.clearVertex x) q B →
      Record.WChainLinked Cat K (r.clearVertex x) q B (bFwd q (bBack q B)))

/-- **The occurrences of the old nodes through the clearing, letter by letter.** -/
def CvLetterOccs (r : Record) (x : ℕ) (ws : WordProgram) : Prop :=
  (∀ q < r.program.length, ∀ p y, Record.WOcc Cat K (r.clearGrown x) q p y →
    Record.WOcc Cat K (r.clearVertex x) q p (r.cvFwd Cat x ws y)) ∧
  (∀ q < r.program.length, ∀ p y, Record.WOcc Cat K (r.clearGrown x) q p y →
    r.cvBack Cat K x ws (r.cvFwd Cat x ws y) = y) ∧
  (∀ q < r.program.length, ∀ p z, Record.WOcc Cat K (r.clearVertex x) q p z →
    ∃ z', Record.WLinked Cat K (r.clearVertex x) z z' ∧ Record.WOcc Cat K (r.clearGrown x) q p (r.cvBack Cat K x ws z'))

/-- **The ribbons and chains of the new nodes of the clearing.** -/
def CvNewOccs (r : Record) (x : ℕ) : Prop :=
  (∀ q < (r.clearVertex x).program.length, ¬ q < r.program.length → ∀ p y z,
    Record.WOcc Cat K (r.clearVertex x) q p y → Record.WOcc Cat K (r.clearVertex x) q p z →
    Record.WLinked Cat K (r.clearVertex x) y z) ∧
  (∀ q < (r.clearVertex x).program.length, ¬ q < r.program.length → ∀ B B',
    Record.WBlockAt Cat K (r.clearVertex x) q B → Record.WBlockAt Cat K (r.clearVertex x) q B' →
    Record.WChainLinked Cat K (r.clearVertex x) q B B')

section Hub

variable {letters : List ℕ} {r : Record} {x ρ : ℕ} {ch : List RTree} {gp : List (Option ℕ)} {ws : WordProgram}
  (hs : ClearSpot r x) (hS : StageInv K letters r) (hd : r.clearData x = some (ρ, ch, gp, ws))
include hs hS hd

/-- **The clearing of a vertex subdivides the runs.** -/
theorem clearVertex_runSub (hS' : StageInv K letters (r.clearVertex x)) (hCR : ClearCupRead Cat K r x ws)
    (hAlign : ∀ f < r.faces.length, ClearFaceAlign Cat K r x ws f) (hr₀ : PlusRunInvW Cat K (r.clearGrown x))
    {bBack bFwd : ℕ → WBlock → WBlock}
    (occs : RunSubOccs Cat K (r.clearGrown x) (r.clearVertex x) (r.cvBack Cat K x ws) (r.cvFwd Cat x ws) bBack bFwd
      (· < r.program.length)) :
    Record.RunSub Cat K (r.clearGrown x) (r.clearVertex x) (r.cvBack Cat K x ws) (r.cvFwd Cat x ws) bBack bFwd
      (· < r.program.length) := by
  obtain ⟨o₁, o₂, o₃, o₄, o₅, o₆, o₇, o₈⟩ := occs
  have hprog : (r.clearVertex x).program = (r.clearGrown x).program := by
    rw [Record.clearVertex_program hd, Record.clearGrown_program_eq hd]
  refine ⟨cvLetter Cat K hs hS hd hS' hAlign, cvJoinFwd Cat K hs hS hd hCR hS' hAlign,
    cvJoinBack Cat K hs hS hd hS' hAlign, cvBf Cat K hs hS hd hCR hAlign, ?wend, ?wend', ?fbEnd, ?bfEnd, ?aux, ?start,
    cvCodes Cat K hs hS hd hAlign hr₀.codes, cvMarker Cat K hs hS hd hAlign, ?backMarker,
    fun e => by rw [clearVertex_markerLeaf Cat K hs hS hd], clearVertex_runStarts Cat K hs hS hd,
    fun q hq => clearVertex_oldLeaf hs.hub_lt hd q hq, fun q _ h' => by rw [hprog] at h'; exact h', fun q _ => by rw [hprog],
    fun q hq => clearVertex_shared hs hS hd hS' q hq, o₁, o₂, o₃, o₄, o₅, o₆, o₇, o₈⟩
  case wend =>
    intro a ha
    cases a with
    | content f y => rw [(cvEnd_content_fwd Cat K hd hAlign ha).1]; exact (cvEnd_content_fwd Cat K hd hAlign ha).2
    | side κ c k => exact (cvEnd_side_fwd Cat K hs hS hd hCR hS' ha).1
  case wend' =>
    intro a ha
    cases a with
    | content f y => rw [(cvEnd_content Cat K hd hAlign ha).1]; exact (cvEnd_content Cat K hd hAlign ha).2
    | side κ c k => exact (cvEnd_side' Cat K hs hS hd hS' ha).1
  case fbEnd =>
    intro a ha
    cases a with
    | content f y =>
      obtain ⟨e₁, e₂⟩ := cvEnd_content_fwd Cat K hd hAlign ha
      rw [e₁]; exact (cvEnd_content Cat K hd hAlign e₂).1
    | side κ c k => exact (cvEnd_side_fwd Cat K hs hS hd hCR hS' ha).2
  case bfEnd =>
    intro a ha
    cases a with
    | content f y =>
      obtain ⟨e₁, e₂⟩ := cvEnd_content Cat K hd hAlign ha
      rw [e₁]; exact (cvEnd_content_fwd Cat K hd hAlign e₂).1
    | side κ c k => exact (cvEnd_side' Cat K hs hS hd hS' ha).2
  case aux => exact fun a ha => (cvEnd_aux_start Cat K hs hS hd hS' hAlign a ha).1
  case start => exact fun a ha => (cvEnd_aux_start Cat K hs hS hd hS' hAlign a ha).2
  case backMarker => exact fun f y h => (cvEnd_content Cat K hd hAlign h).1

/-- **The clearing of a vertex subdivides the runs**, from its three occurrence parts. -/
theorem clearVertex_runSub_of (hS' : StageInv K letters (r.clearVertex x)) (hCR : ClearCupRead Cat K r x ws)
    (hAlign : ∀ f < r.faces.length, ClearFaceAlign Cat K r x ws f) (hr₀ : PlusRunInvW Cat K (r.clearGrown x))
    (hL : CvLetterOccs Cat K r x ws) (hB : CvBlockFields Cat K r x) (hN : CvNewOccs Cat K r x) :
    ∃ bBack bFwd, Record.RunSub Cat K (r.clearGrown x) (r.clearVertex x) (r.cvBack Cat K x ws) (r.cvFwd Cat x ws)
      bBack bFwd (· < r.program.length) := by
  obtain ⟨bBack, bFwd, b₁, b₂, b₃⟩ := hB
  obtain ⟨l₁, l₂, l₃⟩ := hL
  obtain ⟨n₁, n₂⟩ := hN
  exact ⟨bBack, bFwd, clearVertex_runSub Cat K hs hS hd hS' hCR hAlign hr₀ ⟨l₁, l₂, l₃, b₁, b₂, b₃, n₁, n₂⟩⟩

end Hub

end SymPlGH.Paper.Section14Record
