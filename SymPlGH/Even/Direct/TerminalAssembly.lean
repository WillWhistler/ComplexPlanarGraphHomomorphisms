module

public import SymPlGH.Even.Direct.TerminalPassages
public import SymPlGH.Even.Direct.TerminalThreadIn
public import SymPlGH.Even.Direct.TerminalRange
public import SymPlGH.Even.Direct.TerminalCutFresh
public import SymPlGH.Even.Direct.TerminalNodeStarted

/-!
# The recipe datum of a terminal state

Lemmas 14.34 and 14.35 (every owner recipe is typed by its segments, from the empty
word to its ports).

The terminal datum (`terminalDatum`) holds the laws of the recipe data (`datumLaws_terminal`): its segments type the
owner recipes and have the shapes of the route, its members are carried along the strands from the frames of the
entering runs and arrive at the atoms as the members of their segments, the segment of every cut letter has the unit as
member when the rails are closed under the dual, the frames of a leaving member are entering runs of its strand, the
passages have no cycle, and its cuts are the cuts of the circles inside the owners.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

local notation "Recipe" => SymPlGH.Record.Direct.Expr

variable {L : ExactFieldPresentation} {R : RecordDatum L}

/-- The letter sources of the route are its table sources (`letterSrcAt_eq_tableSrcAt_fun`). -/
theorem letterSrcAt_eq_tableSrcAt (transportLabel : ℕ) (coreOf : ℕ → Option CoreKind) (l n m j : ℕ) :
    letterSrcAt transportLabel coreOf l n m j = tableSrcAt transportLabel coreOf l n m j :=
  congrFun (congrFun (congrFun (congrFun (letterSrcAt_eq_tableSrcAt_fun transportLabel coreOf) l) n) m) j

section Assembly

variable {listOne : ℕ → Bool} {tsrc : ℕ → ℕ → ℕ → ℕ → Option ℕ} {rail : Letter → Bool} {NT : NodeTables R.signature}
  {p : MacroState} (hF : SegFacts listOne tsrc p)

include hF

/-- **The laws of the recipes of the terminal datum** (`RecipeLaws`, Lemmas 14.34, 14.35 and 14.36), the tables
given and the rails closed under the dual. -/
theorem recipeLaws_terminal {K : Type} [Field K] [StarRing K] (T : ReplayTable K) (X : CompressedExpansion R.signature)
    (carries : Fin R.signature.coupons → Bool) (tableSrc : ℕ → ℕ → ℕ → ℕ → Option ℕ) {transportLabel : ℕ}
    {coreOf : ℕ → Option CoreKind} {stripL chartL : ℕ → Bool}
    (hC : CouponFacts listOne X NT carries transportLabel coreOf chartL p)
    (hS : TableShapes listOne tsrc transportLabel coreOf stripL p) (hNT : NT.listOne = listOne)
    (htab : ∀ v ∈ p.1.2.2, ∀ r, v.1 = .inr r → ∀ c ∈ recipeTriples r, listOne c.1 = true →
      ∀ j < (p.1.1.word c.2.2).length, tableSrc c.1 ((chainSkeleton p).2 c.2.1) ((chainSkeleton p).2 c.2.2) j =
        tsrc c.1 (p.1.1.word c.2.1).length (p.1.1.word c.2.2).length j)
    (hrange : ∀ v ∈ p.1.2.2, ∀ r, v.1 = .inr r → ∀ c ∈ recipeTriples r,
      TableRange tsrc c.1 (p.1.1.word c.2.1) (p.1.1.word c.2.2))
    (hOnce : ∀ v ∈ p.1.2.2, ∀ r, v.1 = .inr r → r.TablesOnce p.1.1 listOne tsrc)
    (hports : (p.1.2.2.flatMap Prod.snd).Nodup) (hLC : LabelComponents T listOne tsrc p)
    (hnodup : (nodeStartPlaces T listOne tsrc p).Nodup)
    (holdS : ∀ x ∈ nodeStartPlaces T listOne tsrc p, OldPlace T p x)
    (hkinds : ∀ v ∈ p.1.2.2, ∀ l, v.1 = .inl l → ¬ (l = T.hostPass ∨ l = T.strip false ∨ l = T.strip true))
    (hraildual : ∀ a, rail (dualLetter a) = rail a) :
    RecipeLaws X NT carries tableSrc stripL transportLabel coreOf rail
      (derivedDeco NT fun _ => terminalDatum listOne tsrc rail NT p) p where
  owners := ownerSegs_terminal hF (rkTerminal listOne tsrc p) (terminalMem listOne tsrc rail NT p)
    (circleCuts listOne tsrc rail p) X NT carries hC fun _ hc => lt_of_mem_circleCuts _ _ _ hc
  threadIn := threadIn_terminal hF X carries hC hOnce
  thread := thread_terminal hF X carries hC hOnce hports
  dual := dual_terminal hF
  table := table_terminal hF tableSrc hNT htab fun v hv r hr c hc _ => hrange v hv r hr c hc
  occFresh := occFresh_terminal hF hNT hOnce
  tableFresh := tableFresh_terminal hF tableSrc hNT htab hOnce
  cutFresh := cutFresh_terminal rail NT hF hraildual
  strips := stripNode_terminal hF (rkTerminal listOne tsrc p) (terminalMem listOne tsrc rail NT p)
    (circleCuts listOne tsrc rail p) (rkTerminal_joins hF) NT hS
  coreLetters := coreLetterSegs_terminal hF (rkTerminal listOne tsrc p) (terminalMem listOne tsrc rail NT p)
    (circleCuts listOne tsrc rail p) (rkTerminal_joins hF) NT hS
  transports := transportSegs_terminal hF (rkTerminal listOne tsrc p) (terminalMem listOne tsrc rail NT p)
    (circleCuts listOne tsrc rail p) (rkTerminal_joins hF) NT hS
  oneLetter := fun _ hv _ hr _ hw => oneLetter_terminal hF (rkTerminal listOne tsrc p)
    (terminalMem listOne tsrc rail NT p) (circleCuts listOne tsrc rail p) NT hv hr hw
  framesOnStrand := framesOnStrand_terminal hF X carries hC hOnce hports
  framesDistinct := framesDistinct_terminal hF X carries hC hOnce hports
  nodeStarts := terminal_nodeStarts hF T hOnce hLC hnodup holdS hkinds NT tableSrc hNT htab
    (rkTerminal listOne tsrc p) (terminalMem listOne tsrc rail NT p) (circleCuts listOne tsrc rail p)

/-- **The terminal datum holds the laws of the recipe data** (`DatumLaws`, Lemmas 14.23, 14.34 and 14.35), the tables
given and the rails closed under the dual: its cuts are the cuts of the circles inside the owners. -/
theorem datumLaws_terminal {K : Type} [Field K] [StarRing K] (T : ReplayTable K) (X : CompressedExpansion R.signature)
    (carries : Fin R.signature.coupons → Bool) (tableSrc : ℕ → ℕ → ℕ → ℕ → Option ℕ) {transportLabel : ℕ}
    {coreOf : ℕ → Option CoreKind} {stripL chartL : ℕ → Bool}
    (hC : CouponFacts listOne X NT carries transportLabel coreOf chartL p)
    (hS : TableShapes listOne tsrc transportLabel coreOf stripL p) (hNT : NT.listOne = listOne)
    (htab : ∀ v ∈ p.1.2.2, ∀ r, v.1 = .inr r → ∀ c ∈ recipeTriples r, listOne c.1 = true →
      ∀ j < (p.1.1.word c.2.2).length, tableSrc c.1 ((chainSkeleton p).2 c.2.1) ((chainSkeleton p).2 c.2.2) j =
        tsrc c.1 (p.1.1.word c.2.1).length (p.1.1.word c.2.2).length j)
    (hrange : ∀ v ∈ p.1.2.2, ∀ r, v.1 = .inr r → ∀ c ∈ recipeTriples r,
      TableRange tsrc c.1 (p.1.1.word c.2.1) (p.1.1.word c.2.2))
    (hOnce : ∀ v ∈ p.1.2.2, ∀ r, v.1 = .inr r → r.TablesOnce p.1.1 listOne tsrc)
    (hports : (p.1.2.2.flatMap Prod.snd).Nodup) (hLC : LabelComponents T listOne tsrc p)
    (hnodup : (nodeStartPlaces T listOne tsrc p).Nodup)
    (hkinds : ∀ v ∈ p.1.2.2, ∀ l, v.1 = .inl l → ¬ (l = T.hostPass ∨ l = T.strip false ∨ l = T.strip true))
    (hT : TerminalState T p) (hread : ∀ r ∈ labelStarts p, OldPlace T p r)
    (htsrc : tsrc = letterSrcAt transportLabel coreOf) (hraildual : ∀ a, rail (dualLetter a) = rail a) :
    DatumLaws X NT carries tableSrc stripL transportLabel coreOf rail (terminalDatum listOne tsrc rail NT p) p :=
  ⟨recipeLaws_terminal hF T X carries tableSrc hC hS hNT htab hrange hOnce hports hLC hnodup
      (fun x hx => oldPlace_terminal T hT x (mem_drawingPositions_of_nodeStartPlaces hF T hx)) hkinds hraildual,
    acyclic_terminal hF T X carries hC hS hOnce hports hT hLC hread,
    by show circleCuts listOne tsrc rail p = _; rw [hNT, htsrc]⟩

end Assembly

end SymPlGH.Record.Direct
