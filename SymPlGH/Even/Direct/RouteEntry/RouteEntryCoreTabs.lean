module

public import SymPlGH.Even.Direct.RouteEntry.RouteEntryLeafNodes
public import SymPlGH.Even.Direct.Route.RouteFlowCores
public import SymPlGH.Even.Direct.RouteCore.RouteCoreFactsL

/-!
# The tables of the island cores of the walk of the route

Lemma 14.37, at the expression of an entry of the walk of the route at an input over
its compressed program.

Every composite of the expression of the walk passing the island test is an island core with independent leg addresses
(`routeMoved_coreFactsL`), hence an island core (`EvenProg.islandCoreC_of_islandCoreCK`), so its tables are closure,
local, strip and leaf coupons (`islandCoreC_table`); these are labels of island shapes, apart
from the transport (`routeCore_ne_transport`); the leaf coupons read words of the leaves (`routeEntry_leafNodes`). So
every node of every island core satisfies `CoreTab` (`routeEntry_coreTab`), the fact joined to the condition along the
outputs of the island cores (`flowIL_mono_cores`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

section Route

open SymPlGH.Bridge SymPlGH.Core SymPlGH.UnitEquation SymPlGH.TwoSorted SymPlGH.Record
open SymPlGH.Evaluation.Odd SymPlGH.Decision.Spaces
open SymPlGH.Source SymPlGH.Record.Direct.CoreProg
open SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Even.Record SymPlGH.TwoSorted.FieldReaderCycle SymPlGH.Decision.Even.Exist
open SymPlGH.Record.Direct.CutGraph

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]
  (d : ℕ) [NumberField (Fld D d)] [DecidableEq (routeLetters X).K.K] {n : ℕ}
  (Cp : FramedCyclicPresentation D n) (finite : Cp.HasFiniteRawType)

set_option quotPrecheck false
set_option hygiene false

attribute [local irreducible] routeFamPf routeFamCf CExpr.AddrsIn Program.restrictInput
  fieldedCheckerboardReplayProgram

/-- The untyped datum of the route read in the field of its letters. -/
local notation "R₀X" => (routeDatumAt X (routeTyping X)).datum (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K)
/-- The expansion of the compiled expressions of the route. -/
local notation "XX" => (routeDatumAt X (routeTyping X)).routeExpansion (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routeRail X) (routeTableSide X).table
/-- The number of labels of the text of the route. -/
local notation "dX" => textLabelCount (routeTDatum X)
/-- The final states of the replay of the design of the route. -/
local notation "𝐩" => fun x => ((routeDesignAt X d Cp finite).replay.run x).1
/-- The readers of the letters of the route are positive. -/
local notation "𝐡𝐩" => routeReaders_pos X (routeML X)
/-- The table pieces of the letters of the route. -/
local notation "𝐓𝐏" => letterSrcTablePieces (transportLabel := (routeTable X (routeTyping X)).transportLabel)
  (coreOf := routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)
  (routeTableSide X).NT.listOne
/-- The compressed programs of the walks. -/
local notation "𝐏𝐟" => routeFamPf X 𝐩 𝐡𝐩 (fun _ => 𝐓𝐏) (routeEnvSs X d Cp finite) (routeEnvRd X d Cp finite)
  (routeEnvS X d Cp finite)
/-- The expressions of the walks. -/
local notation "𝐜𝐟" => routeFamCf X 𝐩 𝐡𝐩 (routeEnvS X d Cp finite)
/-- The word programs of the final states of the replay with the readers at the cuts. -/
local notation "WSOF" => fun x => EvenDatumCore.routeWordsC (routeCutsOf X)
  (respellState ((routeDesignAt X d Cp finite).replay.run x).1)
/-- The compressed expressions of the final states of the replay with the readers at the cuts. -/
local notation "COF" => fun x => (routeDatumAt X (routeTyping X)).routeCC (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routeTable X (routeTyping X)) (routeRail X) (routeTableSide X).table
  (routeTableSide X).NT (routeCutsOf X) (respellState ((routeDesignAt X d Cp finite).replay.run x).1)
/-- The island data of the route at the final states of the replay. -/
local notation "𝐃ᵢ" => routeIslandCReplayOld X (routeTwist_laws X (routeTyping X)).one (routeML X) (routeML_lineOld X)
    (fun x => ((routeDesignAt X d Cp finite).replay.run x).1) (fun x => (routeFinal_terminal X d Cp finite
    x).wellFormed.recipes) (routeFinal_typed X d Cp finite) (route_shapes_at X d Cp finite)
/-- The island test of the route. -/
local notation "ISL" => isIslandC (coreCloseL (routeIslandKinds X))

/-- **A label of an island core of the route is not the transport** (Lemma 14.37): it is the label of an island
shape. -/
theorem routeCore_ne_transport {l : ℕ}
    (h : (coreCloseL (routeIslandKinds X) l || coreLocalL (routeIslandKinds X) l || coreStripL (routeIslandKinds X) l ||
      coreLeafL (routeIslandKinds X) l) = true) :
    l ≠ (routeTable X (routeTyping X)).transportLabel := by
  cases hk : routeIslandKinds X l with
  | none => simp [coreCloseL, coreLocalL, coreStripL, coreLeafL, hk] at h
  | some k =>
      obtain ⟨-, sh, rfl⟩ := routeCoreOf_some X hk
      exact (routeTable X (routeTyping X)).islandLabel_ne_transportLabel sh

/-- **Every node of every island core of the expression of the walk of the route satisfies the condition of the
tables of the island cores** (Lemma 14.37): a table is no transport, and a closure, local or strip coupon, or a leaf
coupon on a word of the leaves of the island data. -/
theorem routeEntry_coreTab (x : Input D) :
    ∀ J, COccurs J (𝐜𝐟 x) → ISL J = true → ∀ e, COccurs e J →
      CoreTab (coreCloseL (routeIslandKinds X)) (coreLocalL (routeIslandKinds X)) (coreStripL (routeIslandKinds X))
        (coreLeafL (routeIslandKinds X)) (𝐃ᵢ).Zs (eraseDecorated (𝐏𝐟 x)) (routeTable X (routeTyping X)).transportLabel
        e := by
  intro J hJ hi e he
  cases e with
  | table l a b =>
      have hJ' := hJ
      have hm : 𝐜𝐟 x = (routeDecoExpr X (((routeDesignAt X d Cp finite).replay.run x).1)).mapAddr
          (fun q => (KeyRuns.phiOf (KeyRuns.phiTableW (fun _ => routeRecipeDatum X ((routeDesignAt X d Cp
            finite).replay.run x).1) (respellState ((routeDesignAt X d Cp finite).replay.run x).1)
            (KeyRuns.slpChains (respellState ((routeDesignAt X d Cp finite).replay.run x).1)
              (routeEnvS X d Cp finite x))
            (routeRecipeDatum X ((routeDesignAt X d Cp finite).replay.run x).1).cuts) q.1, q.2)) := by
        unfold routeFamCf
        exact routeExpr_decoFinalW X ((routeDesignAt X d Cp finite).replay.run x).1 𝐡𝐩 _
      rw [hm] at hJ'
      have hcore := (routeMoved_coreFactsL (ws' := eraseDecorated (𝐏𝐟 x))
        (f := fun q => (KeyRuns.phiOf (KeyRuns.phiTableW (fun _ => routeRecipeDatum X ((routeDesignAt X d Cp
            finite).replay.run x).1) (respellState ((routeDesignAt X d Cp finite).replay.run x).1)
            (KeyRuns.slpChains (respellState ((routeDesignAt X d Cp finite).replay.run x).1)
              (routeEnvS X d Cp finite x))
            (routeRecipeDatum X ((routeDesignAt X d Cp finite).replay.run x).1).cuts) q.1, q.2))
        (routeFinal_terminal X d Cp finite x) (routeFinal_typed X d Cp finite x)
        (route_shapes_at X d Cp finite x) (fun _ => rfl) (by kernel_exact routeEnv_hc X d Cp finite x) J
        (by kernel_exact hJ') hi).2.1
      have hlab := islandCoreC_table (EvenProg.islandCoreC_of_islandCoreCK hcore) he
      have hleaf := tablesAll_of_cOccurs (he.trans hJ)
        ((leafNodesAt_iff_tablesAll _ _ _ _).mp (routeEntry_leafNodes X d Cp finite x))
      refine ⟨routeCore_ne_transport X hlab, ?_⟩
      cases hL : coreLeafL (routeIslandKinds X) l with
      | true => exact Or.inr ⟨rfl, hleaf hL⟩
      | false =>
          left
          simpa [hL] using hlab
  | _ => trivial

end Route

end SymPlGH.Record.Direct
