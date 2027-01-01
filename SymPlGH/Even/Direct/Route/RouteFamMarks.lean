module

public import SymPlGH.Even.Direct.Route.RouteStartFacts
public import SymPlGH.Even.Direct.StripPositions
public import SymPlGH.Even.Direct.Replay.ReplayOracle
public import SymPlGH.Even.Direct.Route.RouteEnvIn

/-!
# The typing starts and the expression of the walks of the route at a state

Lemmas 14.34 and 14.37: the start marks of the walk of the route at a state are its
typing starts (`routeFamMarks`, the first component of `routeTypingMarks` at any node data, which it does not read),
read with the start slot `0` at the values `1` (`routeFamVals`, `routeFamSlot0`); the expression of the walk, the
final expression of the decorated replay renamed by a table, is the compiled expression of the respelled state with its
ports moved (`routeExpr_decoFinalW`), the form at which the start facts of the route are stated.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Record SymPlGH.Even.Record
  SymPlGH.TwoSorted SymPlGH.Decision.Even.Exist FieldReaderCycle

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]

/-- **The start marks of the walk of the route at a state**: its typing starts. -/
def routeFamMarks (p : MacroState) : List ((ℕ × ℕ) × ℕ) :=
  (routeTypingMarks X p (fun _ _ => []) (fun _ _ => []) (fun _ _ => [])).1

/-- **The values at which the walk of the route reads its starts.** -/
def routeFamVals : ℕ → (routeRd X).Perms := fun _ => 1

/-- **The start slot of every letter of the route**: the slot `0`. -/
def routeFamSlot0 (hpos : ∀ a, 0 < (routeRd X).readerCount a) (a : Fin (routeRd X).letters) :
    Fin ((routeRd X).readerCount a) :=
  ⟨0, hpos a⟩

/-- The zero slot of the route has value zero. -/
theorem routeFamSlot0_val (hpos : ∀ a, 0 < (routeRd X).readerCount a) (a : Fin (routeRd X).letters) :
    (routeFamSlot0 X hpos a : ℕ) = 0 := rfl

/-- **The final expression of the decorated replay of the route is the compiled expression of the respelled state**
(`finalW_fst`). -/
theorem decoFinalW_fst_route (p : MacroState) (hpos : ∀ a, 0 < (routeRd X).readerCount a) :
    (decoFinalW (routeEx X) (routeTableSide X).NT (routeTable X (routeTyping X)) (routeDeco X p) hpos
      (routeTable X (routeTyping X)).transportLabel
      (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel) (routeRail X)
      (respellState p)).1 = routeDecoExpr X p :=
  finalW_fst _ _ _ _ _ _ _ _ _ _ _ _ _

/-- **The expression of the walk of the route is the compiled expression of the respelled state with its ports moved**
by the renaming table (`routeExpr`, `decoFinalW_fst_route`). -/
theorem routeExpr_decoFinalW (p : MacroState) (hpos : ∀ a, 0 < (routeRd X).readerCount a) (tab : List (ℕ × ℕ)) :
    routeExpr (decoFinalW (routeEx X) (routeTableSide X).NT (routeTable X (routeTyping X)) (routeDeco X p) hpos
      (routeTable X (routeTyping X)).transportLabel
      (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel) (routeRail X)
      (respellState p)).1 tab =
      (routeDecoExpr X p).mapAddr fun q => (KeyRuns.phiOf tab q.1, q.2) := by
  rw [decoFinalW_fst_route]
  rfl

end SymPlGH.Record.Direct
