module

public import SymPlGH.Even.Direct.Route.RouteTDSteps
public import SymPlGH.Even.Direct.CompletedOwnerSegs
public import SymPlGH.Even.Direct.Replay.ReplaySegments
public import SymPlGH.Even.Direct.Route.RouteLiveBase

/-!
# The segments at every address of the decorated replay spell its word

See Lemma 14.34. A recipe typed by segments (`WordsOK`) spells the word at the address of each of its
leaves by its segments (`segDecoWord_of_wordsOK`). At the derived decorated replay the segments of an address are
those of a recipe word written there, or the occurrences of the node of the address in the plain program; so when the
owners are typed by segments, the segments at every address spell its word (`segDecoWord_derivedSegs`), and the runs of
every port read the letters of its word (`runLetters_of_segWords`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

local notation "Recipe" => SymPlGH.Record.Direct.Expr

variable {L : ExactFieldPresentation} {R : RecordDatum L}

section Derived

variable (NT : NodeTables R.signature) (dd : MacroState → RecipeDatum) {X : CompressedExpansion R.signature}
  {carries : Fin R.signature.coupons → Bool}

/-- **The segments at every address of the derived decorated replay spell its word** when its owners are typed by
segments. -/
theorem segDecoWord_derivedSegs (p : MacroState) (hown : (derivedDeco NT dd).OwnerSegs X NT carries p) (a : ℕ) :
    segDecoWord ((derivedDeco NT dd).prog p) ((derivedDeco NT dd).segsAt p a) =
      ((derivedDeco NT dd).prog p).word a := by
  cases h : recipeAt dd p a with
  | none =>
      show segDecoWord _ (derivedSegs NT dd p a) = _
      unfold derivedSegs
      rw [h]
      exact segDecoWord_occSegs (plain_compressDeco (plain_derivedProg dd p)) a _
  | some w =>
      obtain ⟨hw, hra, -⟩ := recipeAt_spec dd p h
      unfold recipeAddrs at hw
      obtain ⟨v, hv, hwv⟩ := List.mem_flatMap.mp (List.mem_dedup.mp hw)
      cases hv1 : v.1 with
      | inl _ => rw [hv1] at hwv; exact absurd hwv List.not_mem_nil
      | inr r =>
          rw [hv1] at hwv
          have e := segDecoWord_of_wordsOK NT _ _ _ _ _ _ _ r (hown v hv r hv1).1 w hwv
          rw [show (derivedDeco NT dd).raOf p w = a from hra] at e
          exact e

end Derived

section Runs

variable {X : CompressedExpansion R.signature} {ws : WordProgram} {P : DecoProgram} {D : DecoReading R}
  {segsAt : ℕ → List (ℕ × Bool × Bool × ℕ)} {addr : ℕ → ℕ}

/-- **The runs of every port read the letters of its word** when the segments at every address spell its word and the
decorated reading reads the letters of the expansion. -/
theorem runLetters_of_segWords (hws : ∀ a, (P.word a).map Prod.fst = ws.word a) (hD : D.lo = X.letterOf)
    (hall : ∀ a, segDecoWord P (segsAt a) = P.word a) :
    RunLetters X ws P D (fun e => segPairs (segsAt (addr e))) addr := by
  rintro ⟨e, b⟩ ms hms
  have hl : (portSegsAt segsAt addr (e, b)).length = ((List.range ms.length).map AccTerm.frame).length := by
    have : (segsAt (addr e)).length = ms.length := by simpa [segPairs] using hms.symm
    unfold portSegsAt
    split_ifs <;> simp [dualSegs, this]
  rw [runSel_eq_segSel, ← map_eval_frames ms, ← segSel_map, letters_den_segSel P D _ _ _ hl, hD]
  unfold portSegsAt portWordAt portAt
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte, hall, ← hws, List.map_map]
    rfl
  · simp only [↓reduceIte, segDecoWord_dualSegs, hall, ← hws]
    simp [WordNode.dualWord, List.map_reverse, List.map_map, DecoLetter.dual, Function.comp_def]

end Runs

end SymPlGH.Record.Direct
