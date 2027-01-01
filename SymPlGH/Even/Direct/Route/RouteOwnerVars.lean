module

public import SymPlGH.Even.Direct.Elim.ElimOwnerVars
public import SymPlGH.Even.Direct.Route.RouteDeco

/-!
# The members of the owners of the route read only the variables of their recipes

See Lemma 14.34.

In the decorated replay of the route, the decoration of a leaving segment of an owner is a member its recipe threads
from the members of the terminal datum, the values of the ends of its letters carried along their strands from anchor
values of no variable; so it reads only the variables of the recipe (`varsBelow_routeDeco_owner`).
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

/-- **An anchor value reads no variable.** -/
theorem varsBelow_anchorValue {L : ExactFieldPresentation} {R : RecordDatum L} (listOne : ℕ → Bool)
    (tsrc : ℕ → ℕ → ℕ → ℕ → Option ℕ) (rail : Letter → Bool) (NT : NodeTables R.signature) (p : MacroState)
    (v : MacroVertex) (r : Recipe) (n : ℕ) (a : (ℕ × ℕ) × Bool) :
    VarsBelow n (anchorValue listOne tsrc rail NT p v r a) := by
  unfold anchorValue
  split_ifs <;> trivial

section Route

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]

/-- **The decorations of the leaving segments of an owner of the route read only the variables of its recipe** in
the decorated replay of the route. -/
theorem varsBelow_routeDeco_owner (p : MacroState) (v : MacroVertex) {r : Recipe} (hr : v.1 = .inr r) :
    ∀ s ∈ v.2.flatMap (portSegsAt ((routeDeco X p).segsAt (respellState p)) ((routeDeco X p).addrOf (respellState p))),
      s.2.2.1 = true →
        VarsBelow (nVars (recipeC (routeTableSide X).NT ((routeDeco X p).words (respellState p))
          ((routeDeco X p).raOf (respellState p)) ((routeDeco X p).cutsAt (respellState p)) r))
          ((routeDeco X p).memOf (respellState p) v s) := by
  refine varsBelow_derivedMem_owner (routeTableSide X).NT (fun _ => routeRecipeDatum X p) (respellState p) v hr
    le_rfl fun s => ?_
  show VarsBelow _ (terminalMem _ _ _ _ (respellState p) v s)
  unfold terminalMem
  rw [hr]
  exact varsBelow_ownerVal _ _ _ _ _ _ _ _ (respellState p) v r
    (fun a => varsBelow_anchorValue _ _ _ _ _ v r _ a) _

end Route

end SymPlGH.Record.Direct
