module

public import SymPlGH.Even.Direct.Elim.ElimFrameNodes
public import SymPlGH.Even.Direct.Elim.ElimLiftRows

/-!
# The start readers of the initial nodes of the elimination of a decorated replay

Lemmas 14.34 and 14.37, at the typed datum (Lemma 14.37).

At a terminal state, with the start readers of the labels of the compiled state at the lift one (`routeStart`, its
labels distinct) and every node in order for the typing at the twists of the frames, the start variables of every
initial node of the elimination read the start readers of their labels at the lift of the node in the elimination
(`readsAt_decoNodesL`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Record.EvenProg
open PlanarCounting.Statement (ExactFieldPresentation)

section DecoReads

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {K : Type} [Field K] [StarRing K]
  (X : CompressedExpansion R₀.signature) (NT : NodeTables R₀.signature) (Tb : ReplayTable K) (Dd : ReplayDeco)
  (hpos : ∀ a, 0 < R₀.readerCount a) (transportLabel : ℕ) (coreOf : ℕ → Option CoreKind) (rail : Letter → Bool)
  (nodeMarks : MacroState → MacroVertex → StartMarks) (rdF : MacroState → ℕ × Bool → List Bool)

/-- **The start variables of the initial nodes of the elimination of a decorated replay read the start readers of
their labels at the lifts of the elimination** Lemmas 13.25, 14.34 and 14.37: at a terminal state, when the
frames of the decorations of the leaving segments are entering runs of smaller rank, the ports of the nodes are
distinct, the start readers of the labels of the compiled state are at the lift one (its labels distinct) and every
node is in order for the typing at the twists of the frames. -/
theorem readsAt_decoNodesL {H : Type} [Group H] (T : LiftedLetters RT R₀.letters H)
    (wp : CExpr R₀.signature → List ℕ) (tw : ℕ → H) (a₀ : ℕ × ℕ → Fin R₀.letters)
    (p : MacroState) (terminal : TerminalState Tb p) (hpass : Dd.SegsPassage_frames p)
    (hmate : ∀ x : Letter, T.σ (X.letterOf (dualLetter x)) = (T.σ (X.letterOf x))⁻¹)
    (hseg : ∀ q, segsLetters X.letterOf (compressDeco Dd.progOf Dd.addrOf p) (portSegsW (Dd.segsOf p) q) =
      portWordLetters X (compressWords Dd.progOf Dd.addrOf p) (Dd.addrOf p) q)
    (empty : (compressWords Dd.progOf Dd.addrOf p).word (Dd.progOf p).length = [])
    (hlab : ((decoNodesFinal X NT Tb Dd hpos transportLabel coreOf rail nodeMarks rdF p).2.1.map Prod.fst).Nodup)
    (hI : ∀ s ∈ decoNodesM X NT Tb Dd hpos transportLabel coreOf rail nodeMarks rdF p,
      ElimInv T X (compressWords Dd.progOf Dd.addrOf p) wp
        (routeStart T X (compressWords Dd.progOf Dd.addrOf p)
          (decoNodesFinal X NT Tb Dd hpos transportLabel coreOf rail nodeMarks rdF p).1.1
          (decoNodesFinal X NT Tb Dd hpos transportLabel coreOf rail nodeMarks rdF p).2 a₀) tw
        (compressDeco Dd.progOf Dd.addrOf p) (Dd.segsOf p) (Dd.addrOf p) (Dd.entOf p) (Dd.rrOf p) s)
    (hpn : ((decoNodesM X NT Tb Dd hpos transportLabel coreOf rail nodeMarks rdF p).flatMap Prod.fst).Nodup) :
    ∀ s ∈ decoNodesM X NT Tb Dd hpos transportLabel coreOf rail nodeMarks rdF p,
      ReadsAt T X (compressWords Dd.progOf Dd.addrOf p)
        (routeStart T X (compressWords Dd.progOf Dd.addrOf p)
          (decoNodesFinal X NT Tb Dd hpos transportLabel coreOf rail nodeMarks rdF p).1.1
          (decoNodesFinal X NT Tb Dd hpos transportLabel coreOf rail nodeMarks rdF p).2 a₀) s.2.2 s.2.1.1
        (decoLift X NT Tb Dd hpos transportLabel coreOf rail nodeMarks rdF T p s.1) :=
  readsAtL_frameTwist hmate hseg empty (rdF p) (decoRankOf Dd rdF p) (Dd.entOf_dual p) (Dd.rrOf_dual p)
    (Dd.length_entOf p) p.1.ribbonNames.length _
    (nInv_decoNodesM X NT Tb Dd hpos transportLabel coreOf rail nodeMarks rdF p hpass) hI hpn
    (rows_decoNodesM X NT Tb Dd hpos transportLabel coreOf rail nodeMarks rdF p terminal)
    (readsAt_routeStart T X (compressWords Dd.progOf Dd.addrOf p) _ _ a₀ hlab) _
    (fun _ hj => lt_framesRankBound _ _ hj)

end DecoReads

end SymPlGH.Record.Direct
