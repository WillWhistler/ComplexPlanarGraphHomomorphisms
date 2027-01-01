module

public import SymPlGH.Paper.Section14RecordDetachedFitsNaming
public import SymPlGH.Paper.Section14RecordShadedLeafRouteBoxes
public import SymPlGH.Paper.Section14RecordProgramRouteTest

/-!
# The boxes of the closed trees for the test at the route (Lemma 14.22, proof of Lemma 14.23)

The test at the route `routeTest W` returns a wire only on trees whose readout depths are at most the length of the
program and whose readouts are listed (`routeTest_guard`); a well-formed closed tree with the listed readouts of its
side and no leaf is read on the wires as a good tree, so on it the test at the route is `detachedTest`
(`routeTest_eq_detachedTest_of_ok`). The boxes of the closed trees for the test at the route are base-vector forms of
the kit (`concrete_slBoxForm`, proof of Lemma 14.23, `Boxes`).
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
  {X : RouteEntrance D DL DR C} [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]

/-- **The test at the route returns a wire only on guarded trees**: their readout depths are at most the length of the
program and their readouts are listed. -/
theorem routeTest_guard (W : RouteWireSystem X) {s : Bool} {t : RTree} {ws : WordProgram} {N : ℕ}
    (h : routeTest W (s, t, ws) = some N) :
    (∀ y ∈ t.readoutLeaves, y.2.2.2 ≤ ws.length) ∧ t.DecsR ((routeBlocks X).decs s) := by
  unfold routeTest at h
  by_contra hg
  rw [if_neg hg] at h
  cases h

/-- **On a fitting closed tree, a wire of the test at the route is a wire of `detachedTest`.** -/
theorem routeTest_eq_detachedTest_of_fits (W : RouteWireSystem X) {s : Bool} {t : RTree} {ws : WordProgram} {N : ℕ}
    (hfit : ctreeFits (routeBlocks X) s (t.toCTree ws nm0)) (h : routeTest W (s, t, ws) = some N) :
    detachedTest X (s, t, ws) = some N := by
  obtain ⟨hdep, hdec⟩ := routeTest_guard W h
  rw [← routeTest_eq_detachedTest W s t ws hdep hdec (detachedG_good_of_fits s t ws hfit)]
  exact h

/-- **The boxes of the closed trees for the test at the route are base-vector forms of the kit** (proof of Lemma
14.23, `Boxes`), at the matrix of the datum. -/
theorem concrete_slBoxForm (W : RouteWireSystem X) (r : ℕ) (letters : List ℕ) :
    DetachedBoxForm (recordKit X r) (concreteKt X) letters (routeBlocks X).decs (routeTest W) dispScalar := by
  intro s t R nm hI ht hl hw hd N hN
  have hfit := ctreeFits_of_ok (routeBlocks X) s letters t R.program nm hw hd hl
  exact route_detachedBoxForm X r letters s t R nm hI ht hl hw hd N
    (routeTest_eq_detachedTest_of_fits W hfit hN)

end Route

end SymPlGH.Paper.Section14Record
