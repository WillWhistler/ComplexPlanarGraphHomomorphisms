module

public import SymPlGH.Even.Direct.Elim.ElimEntryDeco
public import SymPlGH.Even.Direct.Elim.ElimEntryOwnerDecoSorts
public import SymPlGH.Even.Direct.Elim.Notation

/-!
# The initial nodes of a decorated replay with their entries at their sorts, vertex by vertex

Lemmas 13.25, 13.27 and 14.37, on the elimination of Lemma 14.34.

Every initial node of a decorated replay is the instrumented node of a vertex of the state, its frames placed after a
base; so the initial nodes have their entries at their sorts at the lifts of their rows when every vertex has, at its
base (`entSortsL_decoNodesM_of`), and then the compiled state has its entries at their sorts (`entSorts_decoVertices`,
from `entSorts_decoNodes`).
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

open scoped Notation.NW

/-- **The initial nodes of a decorated replay have their entries at their sorts** at the lifts `lift` of their rows
when the node of every vertex has, its frames placed at its base. -/
theorem entSortsL_decoNodesM_of {H : Type} [Group H] (T : LiftedLetters RT R₀.letters H)
    (st : ℕ × ℕ → H × Fin R₀.letters) (p : MacroState) (ν : ℕ → H) (lift : List (ℕ × Bool) → H)
    (hV : ∀ v ∈ p.1.2.2, ∀ b : ℕ, (v.2, (substW (AccTerm.shiftFrame b) (NW p v), nodeMarks p v)) ∈
        decoNodesM X NT Tb Dd hpos transportLabel coreOf rail nodeMarks rdF p →
      EntSortsL T X (compressWords Dd.progOf Dd.addrOf p) st (compressDeco Dd.progOf Dd.addrOf p) ν (lift v.2)
        (v.2, substW (AccTerm.shiftFrame b) (NW p v))) :
    ∀ s ∈ decoNodesM X NT Tb Dd hpos transportLabel coreOf rail nodeMarks rdF p,
      EntSortsL T X (compressWords Dd.progOf Dd.addrOf p) st (compressDeco Dd.progOf Dd.addrOf p) ν (lift s.1)
        (mapSnd Prod.fst s) := by
  intro s hs
  obtain ⟨v, hv, b, rfl⟩ := mem_nodesFromM _ _ _ _ _ _ _ _ _ _ _ p 0 _ s hs
  exact hV v hv b hs

/-- **The entries at their sorts at a decorated replay, vertex by vertex** (Lemmas 13.25, 13.27, 14.34 and 14.37): as
`entSorts_decoNodes`, the node of every vertex, its frames placed at its base among the initial nodes, having its
entries at their sorts at the lift of the elimination of its row and the twists of the frames. -/
theorem entSorts_decoVertices {H : Type} [Group H] (T : LiftedLetters RT R₀.letters H)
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
    (hV : ∀ v ∈ p.1.2.2, ∀ b : ℕ, (v.2, (substW (AccTerm.shiftFrame b) (NW p v), nodeMarks p v)) ∈
        decoNodesM X NT Tb Dd hpos transportLabel coreOf rail nodeMarks rdF p →
      EntSortsL T X (compressWords Dd.progOf Dd.addrOf p) st (compressDeco Dd.progOf Dd.addrOf p)
        (decoTwist X NT Tb Dd hpos transportLabel coreOf rail nodeMarks rdF T p)
        (decoLift X NT Tb Dd hpos transportLabel coreOf rail nodeMarks rdF T p v.2)
        (v.2, substW (AccTerm.shiftFrame b) (NW p v))) :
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
  entSorts_decoNodes X NT Tb Dd hpos transportLabel coreOf rail nodeMarks rdF T wp st tw p terminal hpass hmate hseg
    empty hsortR hone hI hpn hreads
    (entSortsL_decoNodesM_of X NT Tb Dd hpos transportLabel coreOf rail nodeMarks rdF T st p _ _ hV)

end Deco

end SymPlGH.Record.Direct
