module

public import SymPlGH.Even.Direct.Route.RouteFamData
public import SymPlGH.Even.Direct.Route.RouteStartsRoute
public import SymPlGH.Even.Direct.Route.RouteBaseOracles

/-!
# The oracle of the base of the walks of the route at the program of the route

For Lemmas 14.34, 14.36 and 14.37: the cut graph of the walk.

When the straight-line program of the keys of an input is the program of the keys of its state, the compressed program
of the walk at the input is the program of the route at the state (`routeFamPf_eq_routeProgR`), and the oracle of the
base of the walk is the oracle of the base at the program of the route with the merged table of the cut graph split by
the kinds of the word nodes (`routeFamOr_split`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.CopyPartition SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle SymPlGH.NativeOwner SymPlGH.Record.Direct.KeyRuns SymPlGH.Record.Direct.CutGraph

section Route


variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]

set_option quotPrecheck false

variable {Ctx : Type} (p : Ctx → MacroState) (hpos : ∀ a, 0 < (routeRd X).readerCount a)
  (TP : Ctx → TablePieces (routeTableSide X).NT.listOne (letterSrcAt (routeTable X (routeTyping X)).transportLabel
    (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)))
  (ss : Ctx → List CEnd) (rd : Ctx → ℕ → ℕ → List (ℕ × ℕ)) (S : Ctx → KeySLP)

/-- **The compressed program of the walk at an input is the program of the route at its state** when the straight-line
program of the keys of the input is the program of the keys of the state. -/
theorem routeFamPf_eq_routeProgR (x : Ctx) (hS : S x = routeKeyWord X (p x)) :
    routeFamPf X p hpos TP ss rd S x = routeProgR X (p x) hpos (TP x) (ss x) (rd x) := by
  unfold routeFamPf
  rw [hS]

/-- **The oracle of the base of the walk at an input is the oracle of the base at the program of the
route** (Lemma 14.37), with the merged table of the cut graph at the program of the keys of the
state, split by the kinds of the
word nodes of the expression of the walk, when the straight-line program of the keys of the input is the program of
the keys of its state. -/
theorem routeFamOr_split (x : Ctx) (hS : S x = routeKeyWord X (p x))
    (c : CExpr ((routeDatumAt X (routeTyping X)).datum (rangeSection (routeLetters X).K)
      (starRingEnd (routeLetters X).K.K)).signature) (Wo : List GroupWordNode) (leafFlag : ℕ → Bool)
    (Y : List (Fin (textLabelCount (routeTDatum X)))) :
    routeBaseOr X (routeFamPf X p hpos TP ss rd S x) c (routeFamTm X p hpos TP ss rd S x) Wo leafFlag Y =
      routeBaseOr X (routeProgR X (p x) hpos (TP x) (ss x) (rd x)) c
        (normTurns (routeProgR X (p x) hpos (TP x) (ss x) (rd x)).len
          (wordKinds (routeStripL X) (routeTable X (routeTyping X)).transportLabel (routeFamCf X p hpos S x))
          (routeMerged (routeBuild X (p x) hpos (TP x) (ss x) (rd x)) (routePc X (p x)) (routeTab X (p x))
            (routeRail X) (routeBuild X (p x) hpos (TP x) (ss x) (rd x)).turns (routeOriginTable X (p x) hpos)).1)
        Wo leafFlag Y := by
  have hp := routeFamPf_eq_routeProgR X p hpos TP ss rd S x hS
  have ht : routeFamTm X p hpos TP ss rd S x =
      normTurns (routeProgR X (p x) hpos (TP x) (ss x) (rd x)).len
        (wordKinds (routeStripL X) (routeTable X (routeTyping X)).transportLabel (routeFamCf X p hpos S x))
        (routeMerged (routeBuild X (p x) hpos (TP x) (ss x) (rd x)) (routePc X (p x)) (routeTab X (p x))
          (routeRail X) (routeBuild X (p x) hpos (TP x) (ss x) (rd x)).turns (routeOriginTable X (p x) hpos)).1 := by
    unfold routeFamTm routeFamMerged
    rw [hp, hS]
  rw [hp, ht]

end Route

end SymPlGH.Record.Direct
