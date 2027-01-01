module

public import SymPlGH.Even.Direct.Elim.ElimEntryVars
public import SymPlGH.Even.Direct.Route.RouteOwnerVars

/-!
# The decorations of the owners of the route read only the variables of their recipes

See Section 12.

In the decorated replay of the route, the decoration of a segment of an owner is the member its recipe threads to a
leaving segment of its row, the frame of an entering run or the unit, or the value of an end of its recipe carried
along its strand from an anchor value of no variable: it reads only the variables of the recipe
(`varsBelow_routeDeco_memOf`), as `vars_decoOwner` asks.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Odd.Record SymPlGH.Even.Record SymPlGH.TwoSorted
  FieldReaderCycle SymPlGH.NativeOwner
open PlanarCounting.Statement (ExactFieldPresentation)

local notation "Recipe" => SymPlGH.Record.Direct.Expr

open SymPlGH.Record.Direct.AccTerm (VarsBelow)

section Route

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]

/-- **The decorations of the segments of an owner of the route read only the variables of its recipe** in the
decorated replay of the route: those of the leaving segments of its row are threaded through its recipe, those of the
entering runs are frames or the unit, and the others are values of ends carried along their strands. -/
theorem varsBelow_routeDeco_memOf (p : MacroState) (v : MacroVertex) {r : Recipe} (hr : v.1 = .inr r)
    (s : ℕ × Bool × Bool × ℕ) :
    VarsBelow (nVars (recipeC (routeTableSide X).NT ((routeDeco X p).words (respellState p))
      ((routeDeco X p).raOf (respellState p)) ((routeDeco X p).cutsAt (respellState p)) r))
      ((routeDeco X p).memOf (respellState p) v s) := by
  show VarsBelow _ (derivedMem (routeTableSide X).NT (fun _ => routeRecipeDatum X p) (respellState p) v s)
  by_cases hs : s ∈ v.2.flatMap (portSegsAt (derivedSegs (routeTableSide X).NT (fun _ => routeRecipeDatum X p)
      (respellState p)) (wrapperAddr (respellState p)))
  · by_cases hd : s.2.2.1 = true
    · exact varsBelow_routeDeco_owner X p v hr s hs hd
    · unfold derivedMem
      simp only [hs, hd, ↓reduceIte, Bool.false_eq_true]
      split_ifs <;> trivial
  · unfold derivedMem
    simp only [hs, ↓reduceIte]
    show VarsBelow _ (terminalMem _ _ _ _ (respellState p) v s)
    unfold terminalMem
    rw [hr]
    exact varsBelow_ownerVal _ _ _ _ _ _ _ _ (respellState p) v r
      (fun a => varsBelow_anchorValue _ _ _ _ _ v r _ a) _

end Route

end SymPlGH.Record.Direct
