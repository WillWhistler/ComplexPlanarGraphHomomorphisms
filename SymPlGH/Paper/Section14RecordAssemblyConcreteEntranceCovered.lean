module

public import SymPlGH.Paper.Section14RecordPlusRunsEntranceCovered
public import SymPlGH.Paper.Section14RecordAssemblyFinalEntrance
public import SymPlGH.Paper.Section14RecordKitCatalogueRotCovers
public import SymPlGH.Paper.Section14RecordAssemblyConcreteMoves
public import SymPlGH.Paper.Section14RecordPlusRunsGatherCoveredConcrete

/-!
# The entrance at the matrix of the datum is covered by the catalogue (Lemma 14.21, Lemma 14.23)

At the matrix of the datum the catalogue holds the boxes of the entrance at the labels of the entrance, on their
strings, and their completed maps at the labels of `concreteBoxes` from the base vectors of their bank wires
(`concreteBoxes_covered`); it covers the transports of the rotations of the operations on forms of the route
(`concreteCat_rotCovered_route`) and their gathering maps. So the record of the entrance is covered
(`concreteEntrance_covered`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.CopyPartition SymPlGH.TwoSorted
  FieldReaderCycle SymPlGH.Paper.WireSystemRoute SymPlGH.Decision.Even.Exist SymPlGH.Decision.Even.Open
  SymPlGH.Paper.Section14RecordKit
open SymPlGH.Record SymPlGH.Source

section Route

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]

/-- **The catalogue covers the transports of the rotations of the operations on forms of the route.** -/
theorem concreteCat_rotCovered_route (r : ℕ) : (concreteCat X).RotCovered (recordKit X r) (routeFormOps X r) := by
  have h := concreteCat_rotCovered X r (recordKit_bank_eq X r).symm
  refine ⟨h.1, fun ws p s b hp hb hon => ?_⟩
  have h' := h.2 ws p s b hp (routeBank_kit r hb) hon
  rwa [routeFormOps_cast_rotWire, routeFormOps_cast_rotInv] at h'

variable (x : Input D) {period' : ℕ} (Cp : FramedCyclicPresentation D period')

set_option maxHeartbeats 1600000 in
/-- **The catalogue holds the boxes of the entrance and their completed maps** at the matrix of the datum. -/
theorem concreteBoxes_covered :
    EntranceBoxCovered (concreteCat X) (routeCodes X Cp.tagPeriod) x (routeWt X Cp.tagPeriod x)
      (recordKit X Cp.tagPeriod) (concreteBoxes X Cp.tagPeriod) := by
  have hN := (routeEnt X).N_pos
  refine ⟨fun v => ?_, fun v i h₂ hi => ?_, ?_⟩
  · -- the box `w_f`
    have hlt := routeWt_lt X x Cp v
    have hkey := routeKeyAt_wt X x Cp v
    have hidx := routeKeyStateIdx_wt X x Cp v
    have hs : (routeSiteKey X Cp.tagPeriod x v).1 = shoreSide v := rfl
    have hn := (routeSiteKey_spec X x Cp v).1
    have hspec := vboxBanks_spec X Cp.tagPeriod (routeWt X Cp.tagPeriod x v)
      (by rw [hkey, hidx, hs]; exact hn)
    rw [hkey, hidx, hs] at hspec
    have hcat := hspec.2.2.2.2.2
    have hw : wboxWord (routeCodes X Cp.tagPeriod) (shoreSide v) (halfDegree x v)
        ((routeCodes X Cp.tagPeriod).readoutWire (routeWt X Cp.tagPeriod x v)) =
        vboxWord X (shoreSide v) (routeKeyState X Cp.tagPeriod (routeSiteKey X Cp.tagPeriod x v)).1 := by
      rw [routeCodes_readoutWire X Cp.tagPeriod hlt, hkey, routeKeyStateIdx_wt X x Cp v]
      unfold wboxWord vboxWord
      rw [routeCodes_classWire, (routeSiteKey_spec X x Cp v).2.1]
      rfl
    have htag : (concreteBoxes X Cp.tagPeriod).wTag (routeWt X Cp.tagPeriod x v) =
        entVBoxMapTag X (shoreSide v) (routeKeyState X Cp.tagPeriod (routeSiteKey X Cp.tagPeriod x v)).1 := by
      show (routeWboxMapP X Cp.tagPeriod).run _ = _
      rw [routeWboxMapP_run X Cp.tagPeriod hlt, hkey, hidx, hs]
    have hbox : (routeCodes X Cp.tagPeriod).wbox (routeWt X Cp.tagPeriod x v) =
        entVBoxTag X (shoreSide v) (routeKeyState X Cp.tagPeriod (routeSiteKey X Cp.tagPeriod x v)).1 := by
      rw [routeCodes_wbox X Cp.tagPeriod hlt, hkey, hidx, hs]
    rw [htag, hbox, hw]
    have ty := (routeEnt_spec X).2.2.2.1.vnode (shoreSide v) _ hn
    refine ⟨plusCatalogue_fixed_ent_isSome X (routeBlocks X) (routeBanks X) (entRecipe_vbox X _ hn)
      (vbox_mem_entKeys X _ hn).1 [] _ (by rw [flatWord_eq, flatWord_eq, ty.2.1, ty.2.2, expandW_vboxWord X _ hn]; rfl),
      ?_⟩
    rw [baseWordOf_optWord]
    exact hcat
  · -- the split box of the corner `i`
    have hj := gradeOf_range hN i
    have hcat := (splitBanks_spec X Cp.tagPeriod (shoreSide v) _ hj.1 hj.2).2.2.2.2.2
    have hw : splitWord (routeCodes X Cp.tagPeriod) (shoreSide v) (halfDegree x v) i =
        jnWord X (shoreSide v) (gradeOf (routeEnt X).N i) := by
      unfold splitWord incLetter jnWord
      rw [routeCodes_classWire, routeCodes_classWire, routeCodes_classWire, predGrade_gradeOf _ _ hN h₂]
      simp [gradeOf]
    have htag : (concreteBoxes X Cp.tagPeriod).sTag (shoreSide v) (halfDegree x v) i =
        entSplitMapTag X (shoreSide v) (gradeOf (routeEnt X).N i) := routeSplitMapP_run X (shoreSide v) i
    rw [htag, routeCodes_split, hw]
    have ty := (routeEnt_spec X).2.2.2.1.jn (shoreSide v) _ hj.1 hj.2
    refine ⟨plusCatalogue_fixed_ent_isSome X (routeBlocks X) (routeBanks X) (entRecipe_split X _ hj.2)
      (split_mem_entKeys X _ hj.2).1 [] _
      (by rw [flatWord_eq, flatWord_eq, ty.2.1, ty.2.2, expandW_jnWord X _ _ hj.1 hj.2]; rfl), ?_⟩
    rw [baseWordOf_optWord]
    exact hcat
  · -- the box of an edge
    have hcat := (edgeBanks_spec X Cp.tagPeriod).2.2.2.2.2
    have hw : edgeWord (routeCodes X Cp.tagPeriod) = entEdgeWord := by
      unfold edgeWord entEdgeWord
      rw [routeCodes_classWire, routeCodes_classWire]
      simp [gradeOf]
    rw [show (routeCodes X Cp.tagPeriod).edgeBox = entEdgeTag X from rfl,
      show (concreteBoxes X Cp.tagPeriod).eTag = entEdgeMapTag X from rfl, hw]
    have ty := (routeEnt_spec X).2.2.2.1.edge
    refine ⟨plusCatalogue_fixed_ent_isSome X (routeBlocks X) (routeBanks X) (entRecipe_edge X)
      (edge_mem_entKeys X).1 [] _ (by rw [flatWord_eq, flatWord_eq, ty.2.1, ty.2.2, expandW_edgeWord]; rfl), ?_⟩
    show ((concreteCat X).fixed (entEdgeMapTag X) ((recordKit X Cp.tagPeriod).baseWordOf (edgeBanks X Cp.tagPeriod).1
      (edgeBanks X Cp.tagPeriod).2) entEdgeWord).isSome
    rw [baseWordOf_optWord]
    exact hcat

/-- **The record of the entrance at the matrix of the datum is covered by the catalogue** (Lemma 14.21,
Lemma 14.23). -/
theorem concreteEntrance_covered :
    Record.Covered (concreteCat X) (recordKit X Cp.tagPeriod) (concreteEntrance X Cp x) :=
  entranceWithForms_covered (routeEntranceFaceKit X x Cp).classWires (fun p _ => routeEntrance_onWord X x Cp p)
    (concreteBoxes_forms X x Cp) (concreteBoxes_covered X x Cp) (concreteCat_rotCovered_route X Cp.tagPeriod)
    (concreteCat_gatherCovered X Cp.tagPeriod) (fun _ hb => hb)

end Route

end SymPlGH.Paper.Section14Record
