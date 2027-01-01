module

public import SymPlGH.Paper.Section14PlusDiscFamilyMapsWB
public import SymPlGH.Paper.Section14PlusDiscFamilyFormCost
public import SymPlGH.Paper.Section14RecordAssemblyFinalConcrete
public import SymPlGH.Paper.Section14RecordPlusRunsFaceSlots

/-!
# Cost of form maps at the vacuum step of the unshaded bigon

The stage invariant after clearing gives separation, backward references
and a valid expression index for each stored map. This supplies the cost
bound needed when the vacuum step applies a map.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH.TwoSorted SymPlGH SymPlGH.NativeOwner SymPlGH.Source
open SymPlGH.Decision.Even.Open SymPlGH.Paper.Section14OpenUnmarked
open SymPlGH.Paper.Section14RecordKit SymPlGH.Paper.WireSystemRoute

/-- The cost of any stored form map at an intermediate stage. -/
theorem StageInv.discNodeCost_form {K : RecordKit} {letters : List ℕ} {r : Record}
    (hs : StageInv K letters r) (μ : ℕ → ℕ) (B : ℕ) (h : DiscNodeCost r.exprs μ B)
    (fm : BVForm) (hf : fm ∈ r.forms) : μ fm.map ≤ r.exprs.length * B := by
  obtain ⟨_, _, _, hm⟩ := hs.formItems fm hf
  exact h.form hs.exprBackward hs.belowSep hf (Record.exprLegs_lt hm)

section Route

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]
  (rk : ℕ)

/-- The unshaded bigon has controlled map growth on every applicable record of the run. -/
theorem concreteUbOp_mapsGrow (W : RouteWireSystem X) {x : Input D} {r r' : Record} {d : ℕ}
    (hH : Holds D (recordKit X rk) (concreteKt X) (routeBlocks X).letters (routeBlocks X).decs (concretePM X) x r)
    (hA : Applies r .unshadedBigon d) (hop : concreteUbOp X rk r d = some r') :
    MapsGrow r r' := by
  obtain ⟨-, -, -, -, -, -, hs, -⟩ :=
    ub_stages (clean := fun {E : Type} [Fintype E] [DecidableEq E] (s : OState E) => s.strip.clean₃ (concreteKt X))
      (VOut := wbVisitOutShape (concreteKt X) (routeBanks X).vac) (concreteFormOps X rk)
      (wbClearSpec_rec _ (recordKit_detachedLocal X rk) (recordKit_bank_letters X rk))
      (wbVacSpec_holds _ (concreteFormOps_rotInv X rk)) (wbVisitSpec_holds _ (concreteFormOps_rotInv X rk))
      (wbMergeSpec_mergeCloseRoot _ (concreteFormOps_rotInv X rk))
      (wbDiskFacts_strip_clean₃ (kitLaws W (routeBlocks X))) (kitLaws W (routeBlocks X))
      (kit_letters_dim_pos (routeBlocks X)) (whiteLaws (routeBanks X)) (recordKit_detachedLocal X rk)
      (recordKit_bank_letters X rk) (concreteFormOps_rotInv X rk)
      ⟨(kitLaws W (routeBlocks X)).magic, (kitLaws W (routeBlocks X)).mate⟩ (recordKit_mapClosure X rk)
      (fun N _ => recordKit_base_vac X rk N) hH hA rfl
  exact ubOp_mapsGrow (d := d) (concreteFormOps X rk) hs.discNodeCost_form hop

end Route

end SymPlGH.Paper.Section14Record
