module

public import SymPlGH.Paper.Section14RecordMoveShadedLeafSpec
public import SymPlGH.Paper.Section14RecordMoveShadedLeafBoxTree
public import SymPlGH.Paper.Section14RecordDetachedReversedForm
public import SymPlGH.Paper.Section14RecordDetachedReversedGen
public import SymPlGH.Paper.Section14RecordAssemblyConcreteMoves
public import SymPlGH.Paper.Section14RecordPlusTreeCovered
public import SymPlGH.Paper.Section14RecordPlusRunsMoveRenameFlatD

/-!
# The box test of Lemma 14.22 and the boxes of the closed trees at the matrix of the datum

At the matrix of the datum the test of a closed tree is `detachedTest`, the line of `A_ψ A_ψ^*` with the first base
vector of the side whose projection fixes it, and the fixed scalar of the box on the displacement wire `N` is the
scalar `d^{-1/2}` of the kit at the index `4 N + 1` (`dispScalar`). With these:

* `route_detachedTestSpec`: the test returns `none` exactly when the value of the closed tree vanishes, and otherwise
  the fixed scalar times the box `φ_ψ` seen from the face, applied to the base vector, has the value of the tree
  (Lemma 14.22);
* `route_detachedBoxForm`: the box is a base-vector form of the kit: the wire lies in the bank of the side, the box goes
  from the wire to the dual of the string of the items of the tree, and with its scalar it is natural and a map of the
  system (proof of Lemma 14.23, `Boxes`);
* `concreteCat_boxCovered`: the catalogue of the expansion covers the boxes of the closed trees: the bank wires have
  their sides and inclusions, the equality tensors of one, two and three legs of each side are listed, and so are the
  listed readouts on the duals of their wire types.

Lemma 14.22, proof of Lemma 14.23.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH.TwoSorted SymPlGH SymPlGH.NativeOwner SymPlGH.Decision.Even.Open
open SymPlGH.Paper.Section14OpenUnmarked
open SymPlGH.Paper.Section14RecordKit SymPlGH.Paper.WireSystemRoute

section Route

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]
  (r : ℕ)

/-- **The box test of Lemma 14.22 at the matrix of the datum**: the test `detachedTest` with the fixed scalar of the
box on the wire `N` at `4 N + 1`. -/
theorem route_detachedTestSpec (letters : List ℕ) :
    DetachedTestSpec (recordKit X r) (concreteKt X) letters (routeBlocks X).decs (detachedTest X) dispScalar := by
  intro s t R nm _ _ hl hw hd hn
  refine ⟨fun _ => detachedTest_eq_none (X := X) s t R.program nm _ hw hd hl hn, ?_⟩
  intro N hN ℓ hv
  rw [recordConst_disp, recordKit_dim]
  exact detachedMapR_value (X := X) s t R.program nm _ hw hd hl hN ℓ hv

/-- **The box of a closed tree is a base-vector form of the kit at the matrix of the datum** (Lemma 14.22, proof of
Lemma 14.23, `Boxes`), for the test `detachedTest` with the fixed scalar of the box on the wire `N` at `4 N + 1`. -/
theorem route_detachedBoxForm (letters : List ℕ) :
    DetachedBoxForm (recordKit X r) (concreteKt X) letters (routeBlocks X).decs (detachedTest X) dispScalar := by
  intro s t R nm _ _ hl hw hd N hN
  obtain ⟨ω, hω, rfl⟩ := detachedTest_bank hN
  refine ⟨⟨rfl, List.mem_map_of_mem hω⟩, rfl, ?_, ?_, ?_⟩
  · intro l hitems hr
    have he := RTree.items_of_leaves R.program nm t hl
    rw [he] at hitems
    have el := Option.some.inj hitems
    rw [← el, itemsWord_dual_contour]
    change WordNode.dualWord
        ((t.toCTree R.program nm0).word (Ks (routeBlocks X) (sideOf (bankBlock s ω / 4)))) =
      WordNode.dualWord (itemsString R.program t.contour)
    rw [(bankBlock_digits s ω).2.2, toCTree_word R.program _ nm0 nm t,
      RTree.word_toCTree _ R.program nm t hr]
  · rw [recordConst_disp]
    exact detachedMapR_scaled_natural (X := X) s t R.program nm _ hw hd hl hN
  · rw [recordConst_disp]
    exact detachedMapR_scaled_genMap (X := X) s t R.program nm _ hw hd hl hN

/-- A bank wire type of one side is not a bank wire type of the other. -/
theorem routeBanks_side {s : Bool} {N : ℕ} (h : N ∈ (routeBanks X).banks s) :
    decide (N ∈ (routeBanks X).banks true) = s := by
  cases s
  · refine decide_eq_false fun h' => ?_
    obtain ⟨ω, -, rfl⟩ := List.mem_map.1 h
    obtain ⟨ω', -, e⟩ := List.mem_map.1 h'
    have h₁ := (bankBlock_digits false ω).2.2
    rw [← e, (bankBlock_digits true ω').2.2] at h₁
    exact Bool.noConfusion h₁
  · exact decide_eq_true h

/-- **The catalogue of the expansion covers the boxes of the closed trees at the matrix of the datum.** -/
theorem concreteCat_boxCovered :
    (concreteCat X).BoxCovered (recordKit X r) (concreteKt X) (routeBlocks X).decs where
  side s _ h := ⟨routeBanks_side X h.2, plusCatalogue_inclusion_isSome X (routeBlocks X) (routeBanks X) s h.2⟩
  eqOne s := plusCatalogue_eqOne_isSome X (routeBlocks X) (routeBanks X) s
  eqTwo s := plusCatalogue_eqTwo_isSome X (routeBlocks X) (routeBanks X) s
  eqDup s := plusCatalogue_eqDup_isSome X (routeBlocks X) (routeBanks X) s
  readout s _ hk := ⟨plusCatalogue_readout_isSome X (routeBlocks X) (routeBanks X) s hk, rfl⟩

/-- **The catalogue of the expansion has a flattening that extends with the program** at the matrix of the datum. -/
theorem concreteCat_flatRename : (concreteCat X).FlatRename :=
  plusCatalogue_flatRename X (routeBlocks X) (routeBanks X)

end Route

end SymPlGH.Paper.Section14Record
