module

public import SymPlGH.Even.Direct.Elim.ElimEntryNodes
public import SymPlGH.Even.Direct.Elim.ElimFrameRoute

/-!
# The carried entries of the compiled state of a decorated replay at the sorts of their variables

Lemmas 13.25, 13.27 and 14.37, on the elimination of Lemmas 14.23, 14.34, 14.36 and 14.37.

At a terminal state of a decorated replay whose frames of the decorations of the leaving segments are entering runs of
smaller rank, with the ports of its nodes distinct, its nodes in order for the typing at the twists of the frames and
the start variables of the closure reading the start readers of their labels at the lift one, every entry of the
compiled state whose word is one letter carries the start sort of its letter to the sort of the typed letter of its
variable at its offset (`entSorts_decoNodes`), when the initial nodes have their entries at their sorts at the lifts
of the elimination and the twists of its frames (`entSortsL_frameTwist`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Record.EvenProg
open PlanarCounting.Statement (ExactFieldPresentation)

section Deco

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {K : Type} [Field K] [StarRing K]
  (X : CompressedExpansion R₀.signature) (NT : NodeTables R₀.signature) (Tb : ReplayTable K) (Dd : ReplayDeco)
  (hpos : ∀ a, 0 < R₀.readerCount a) (transportLabel : ℕ) (coreOf : ℕ → Option CoreKind) (rail : Letter → Bool)
  (nodeMarks : MacroState → MacroVertex → StartMarks) (rdF : MacroState → ℕ × Bool → List Bool)

/-- **The entries at their sorts at a decorated replay** (Lemmas 13.25, 13.27, 14.34 and 14.37): every entry of
the compiled state of a decorated replay whose word is one letter carries the sort of the start reader of the label of
its letter to the sort of the typed letter of its variable at its offset, its member read at the leaves of the
occurrences of the compiled state at the lift one and the frames at their twists, when the initial nodes have their
entries at their sorts at the lifts of the elimination. -/
theorem entSorts_decoNodes {H : Type} [Group H] (T : LiftedLetters RT R₀.letters H)
    (wp : CExpr R₀.signature → List ℕ) (st : ℕ × ℕ → H × Fin R₀.letters) (tw : ℕ → H)
    (p : MacroState) (terminal : TerminalState Tb p) (hpass : Dd.SegsPassage_frames p)
    (hmate : ∀ x : Letter, T.σ (X.letterOf (dualLetter x)) = (T.σ (X.letterOf x))⁻¹)
    (hseg : ∀ q, segsLetters X.letterOf (compressDeco Dd.progOf Dd.addrOf p) (portSegsW (Dd.segsOf p) q) =
      portWordLetters X (compressWords Dd.progOf Dd.addrOf p) (Dd.addrOf p) q)
    (empty : (compressWords Dd.progOf Dd.addrOf p).word (Dd.progOf p).length = [])
    (hsortR : ∀ (l₁ l₂ : H) (a b : Fin R₀.letters) (v : H), RT.letterSort (T.lo l₁ a) = RT.letterSort (T.lo l₂ b) →
      RT.letterSort (T.lo (l₁ * v) a) = RT.letterSort (T.lo (l₂ * v) b))
    (hone : ∀ (j : ℕ) (b : Bool) (u : H) (t' : DecoLetter), decoWordAt (compressDeco Dd.progOf Dd.addrOf p) j b = [t'] →
      TypesPort T X.letterOf st tw (compressDeco Dd.progOf Dd.addrOf p) (j, b) u →
        RT.letterSort (T.lo ((st t'.2.1).1 * u⁻¹) (st t'.2.1).2) = RT.letterSort (T.lo 1 (X.letterOf t'.1)))
    (hI : ∀ s ∈ decoNodesM X NT Tb Dd hpos transportLabel coreOf rail nodeMarks rdF p,
      ElimInv T X (compressWords Dd.progOf Dd.addrOf p) wp st tw (compressDeco Dd.progOf Dd.addrOf p) (Dd.segsOf p)
        (Dd.addrOf p) (Dd.entOf p) (Dd.rrOf p) s)
    (hpn : ((decoNodesM X NT Tb Dd hpos transportLabel coreOf rail nodeMarks rdF p).flatMap Prod.fst).Nodup)
    (hreads : ReadsAt T X (compressWords Dd.progOf Dd.addrOf p) st
      (closeNodesM (Dd.progOf p).length (eliminateM (Dd.segsOf p) (Dd.entOf p) (Dd.progOf p).length (Dd.addrOf p)
        p.1.ribbonNames.length (decoNodesM X NT Tb Dd hpos transportLabel coreOf rail nodeMarks rdF p))).2
      (closeNodesM (Dd.progOf p).length (eliminateM (Dd.segsOf p) (Dd.entOf p) (Dd.progOf p).length (Dd.addrOf p)
        p.1.ribbonNames.length (decoNodesM X NT Tb Dd hpos transportLabel coreOf rail nodeMarks rdF p))).1.1 1)
    (hE : ∀ s ∈ decoNodesM X NT Tb Dd hpos transportLabel coreOf rail nodeMarks rdF p,
      EntSortsL T X (compressWords Dd.progOf Dd.addrOf p) st (compressDeco Dd.progOf Dd.addrOf p)
        (decoTwist X NT Tb Dd hpos transportLabel coreOf rail nodeMarks rdF T p)
        (decoLift X NT Tb Dd hpos transportLabel coreOf rail nodeMarks rdF T p s.1) (mapSnd Prod.fst s)) :
    ∀ e ∈ (closeNodesM (Dd.progOf p).length (eliminateM (Dd.segsOf p) (Dd.entOf p) (Dd.progOf p).length (Dd.addrOf p)
            p.1.ribbonNames.length (decoNodesM X NT Tb Dd hpos transportLabel coreOf rail nodeMarks rdF p))).1.2.2.2,
      ∀ (a : Fin R₀.letters) (l : H),
        (CExpr.liftOffsets T X (compressWords Dd.progOf Dd.addrOf p)
          (closeNodesM (Dd.progOf p).length (eliminateM (Dd.segsOf p) (Dd.entOf p) (Dd.progOf p).length (Dd.addrOf p)
            p.1.ribbonNames.length
            (decoNodesM X NT Tb Dd hpos transportLabel coreOf rail nodeMarks rdF p))).1.1)[e.2.2]? = some (some a, l) →
        ∀ t' : DecoLetter, decoWordAt (compressDeco Dd.progOf Dd.addrOf p) e.2.1.1 e.2.1.2.2 = [t'] →
          RT.letterSort (T.lo ((st t'.2.1).1 * (e.1.eval
            (leafTwAt T X (compressWords Dd.progOf Dd.addrOf p)
            (closeNodesM (Dd.progOf p).length (eliminateM (Dd.segsOf p) (Dd.entOf p) (Dd.progOf p).length (Dd.addrOf p)
            p.1.ribbonNames.length (decoNodesM X NT Tb Dd hpos transportLabel coreOf rail nodeMarks rdF p))).1.1 1)
            (decoTwist X NT Tb Dd hpos transportLabel coreOf rail nodeMarks rdF T p))⁻¹) (st t'.2.1).2) =
            RT.letterSort (T.lo l a) :=
  entSortsL_frameTwist hmate hseg empty (rdF p) (decoRankOf Dd rdF p) (Dd.entOf_dual p) (Dd.rrOf_dual p)
    (Dd.length_entOf p) hsortR hone p.1.ribbonNames.length _
    (nInv_decoNodesM X NT Tb Dd hpos transportLabel coreOf rail nodeMarks rdF p hpass) hI hpn
    (rows_decoNodesM X NT Tb Dd hpos transportLabel coreOf rail nodeMarks rdF p terminal) hreads _
    (fun _ hj => lt_framesRankBound _ _ hj) hE

end Deco

end SymPlGH.Record.Direct
