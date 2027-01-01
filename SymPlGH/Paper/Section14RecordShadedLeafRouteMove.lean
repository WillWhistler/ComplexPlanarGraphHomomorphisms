module

public import SymPlGH.Paper.Section14RecordMoveShadedLeafMoveSpec
public import SymPlGH.Paper.Section14RecordShadedLeafRouteTestBoxes
public import SymPlGH.Paper.Section14RecordKitClosed

/-!
# The shaded doubled leaf at the matrix of the datum (Lemma 14.9(b) with Lemma 14.22, proof of Lemma 14.23)

On a closed tree whose readouts absorb at most as many crossings as the program has nodes, the test at the route is
the test of Lemma 14.22 (`routeTest_eq_detachedTest`); a wire it returns is a wire of `detachedTest`. So the test at
the route meets the box test of Lemma 14.22 on records (`route_routeTestSpec`), and the shaded doubled leaf at the
matrix of the datum is a move of the run (`concrete_slMove`).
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

/-- **The test at the route is a box test of Lemma 14.22 on records**, with the fixed scalar of the box on the wire
`N` at `4 N + 1`. -/
theorem route_routeTestSpec (W : RouteWireSystem X) (r : ℕ) (letters : List ℕ) :
    DetachedTestSpec (recordKit X r) (concreteKt X) letters (routeBlocks X).decs (routeTest W) dispScalar := by
  intro s t R nm hI hmem hl hw hd hn
  have hfit := ctreeFits_of_ok (routeBlocks X) s letters t R.program nm hw hd hl
  have hdec : t.DecsR ((routeBlocks X).decs s) := RTree.decsR_of_decsIn _ _ _ t hd
  have hD := route_detachedTestSpec X r letters s t R nm hI hmem hl hw hd hn
  refine ⟨fun hdep => ?_, fun N hN ℓ hv => ?_⟩
  · rw [routeTest_eq_detachedTest W s t R.program hdep hdec (detachedG_good_of_fits s t R.program hfit)]
    exact hD.1 hdep
  · exact hD.2 N (routeTest_eq_detachedTest_of_fits W hfit hN) ℓ hv

variable {period' : ℕ} (Cp : FramedCyclicPresentation D period')

/-- **The shaded doubled leaf at the matrix of the datum is a move of the run** (Lemma 14.9(b) with Lemma 14.22,
proof of Lemma 14.23). -/
theorem concrete_slMove (W : RouteWireSystem X) :
    MoveSpec D (recordKit X Cp.tagPeriod) (concreteKt X) (routeBlocks X).letters (routeBlocks X).decs
      (concretePM X) .shadedLeaf (shadedLeafOp (concreteFormOps X Cp.tagPeriod) (routeTest W) dispScalar) :=
  shadedLeafOp_moveSpec D (kitLaws W (routeBlocks X)) (closedPlane (routeBlocks X))
    (recordKit_detachedLocal X Cp.tagPeriod) ⟨(kitLaws W (routeBlocks X)).magic, (kitLaws W (routeBlocks X)).mate⟩
    (concreteFormOps X Cp.tagPeriod) (concreteFormOps_rotInv X Cp.tagPeriod) (recordKit_mapClosure X Cp.tagPeriod)
    (recordKit_bank_letters X Cp.tagPeriod) (route_routeTestSpec X W Cp.tagPeriod (routeBlocks X).letters)
    (concrete_slBoxForm W Cp.tagPeriod (routeBlocks X).letters)

end Route

end SymPlGH.Paper.Section14Record
