module

public import SymPlGH.Paper.Section14RecordDetachedReadyMoves
public import SymPlGH.Paper.Section14RecordShadedLeafRouteTestBoxes
public import SymPlGH.Paper.Section14RecordAssemblyFinalConcrete

/-!
# The detached trees of the run at the matrix of the datum fit the decoder (Lemma 14.22, proof of Lemma 14.23)

The test at the route returns, on a fitting closed tree, only bank wires of its side, and only when the readout depths
of the tree are at most the length of the program (`routeTest_side_depth`). So the five moves at the matrix of the
datum keep the detached trees fitting (`concrete_moveSpecKeeps_detReady`), and the entrance has none. Hence at every
record of the run every node `detached t w` has a closed tree that fits its strings at the side of the bank wire `w`,
with the listed readouts of that side, read on the wires as a good tree, and with readout depths at most the length
of the program (`detached_routeReady_records`, `detached_routeReady_records_getD`).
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

/-- **On a fitting closed tree the test at the route returns only bank wires of its side**, and only when the readout
depths of the tree are at most the length of the program. -/
theorem routeTest_side_depth (W : RouteWireSystem X) (s : Bool) (t : RTree) (ws : WordProgram) (N : ℕ)
    (h : routeTest W (s, t, ws) = some N) (hfit : ctreeFits (routeBlocks X) s (t.toCTree ws nm0)) :
    (plusCatalogue X (routeBlocks X) (routeBanks X)).side (N, false) = s ∧
      ∀ y ∈ t.readoutLeaves, y.2.2.2 ≤ ws.length :=
  ⟨detachedTest_side (routeTest_eq_detachedTest_of_fits W hfit h), (routeTest_guard W h).1⟩

/-- **The five moves at the matrix of the datum keep the detached trees fitting** (Lemma 14.22, proof of Lemma
14.23). -/
theorem concrete_moveSpecKeeps_detReady (W : RouteWireSystem X) (rk : ℕ) :
    ∀ kind, MoveSpecKeeps D (recordKit X rk) (concreteKt X) (routeBlocks X).letters (routeBlocks X).decs
      (concretePM X) (Record.DetReady X) kind (concreteOp X W rk kind)
  | .contraction => m2_moveSpecKeeps_detReady D _ _ _ _ _ (concreteFormOps X rk)
  | .shadedBigon => sbF_moveSpecKeeps_detReady D _ _ _ _ _ (concreteFormOps X rk)
  | .unshadedBigon => fun x r d hH hA hr r' hop =>
      ub_moveSpecKeeps_detReady D _ _ _ _ _ (concreteFormOps X rk) x r d hH hA hr r' hop
  | .shadedLeaf => sl_moveSpecKeeps_detReady D (recordKit X rk) (concretePM X) (kitLaws W (routeBlocks X))
      (concreteFormOps X rk) (fun Q w => by rw [recordKit_transport_src]; rfl) (fun t ws w => detachedMapR_src t ws w)
      (routeTest W) dispScalar (routeTest_side_depth W)
  | .unshadedLeaf => wlp_moveSpecKeeps_detReady D _ _ _ _ _ (concreteFormOps X rk) (leafEmission_noDetached _ _ _)

variable {period' : ℕ} {Cp : FramedCyclicPresentation D period'}

/-- **The detached trees of every record of the run fit the decoder** (Lemma 14.22, proof of Lemma 14.23), at the
construction of the matrix of the datum: for every node `detached t w` of the expressions, at the side `s` of the bank
wire `w`, the closed tree of `t` on the program fits its strings, has the listed readouts of `s`, is read on the wires
as a good tree, and its readout depths are at most the length of the program. -/
theorem detached_routeReady_records {W : RouteWireSystem X} (H : Section14ConcreteParts X Cp W) (x : Input D) :
    ∀ r ∈ (H.concrete.pieces.run x).records, ∀ e ∈ r.exprs, ∀ (t : RTree) (w : ℕ), e = .detached t w →
      ctreeFits (routeBlocks X) ((concreteCat X).side (w, false)) (t.toCTree r.program nm0) ∧
      (t.toCTree r.program nm0).DecsIn ((routeBlocks X).decs ((concreteCat X).side (w, false))) ∧
      (detachedG X ((concreteCat X).side (w, false)) t r.program).Good (routeTable X (routeTyping X))
        ((concreteCat X).side (w, false)) ∧
      ∀ y ∈ t.readoutLeaves, y.2.2.2 ≤ r.program.length := by
  have hall := H.concrete.pieces.keeps_records (Record.DetReady X)
    (fun x => fun e he t w hE => absurd hE (entranceWithForms_noDetached _ x _ _ _ _ e he t w))
    (fun kind => moveSpecKeeps_shapedOp _ _ _ _ _ _ _ kind _ (concrete_moveSpecKeeps_detReady W Cp.tagPeriod kind)) x
  intro r hr e he t w hE
  obtain ⟨hfit, hdep⟩ := hall r hr e he t w hE
  exact ⟨hfit, ctreeFits_decsIn _ _ _ hfit, detachedG_good_of_fits _ t r.program hfit, hdep⟩

/-- **The detached trees of every record of the run fit the decoder**, read at an index of the expressions with a
default that is no detached node. -/
theorem detached_routeReady_records_getD {W : RouteWireSystem X} (H : Section14ConcreteParts X Cp W) (x : Input D) :
    ∀ r ∈ (H.concrete.pieces.run x).records, ∀ (i : ℕ) (e₀ : ENode), e₀.isDet = false → ∀ (t : RTree) (w : ℕ),
      r.exprs.getD i e₀ = .detached t w →
      ctreeFits (routeBlocks X) ((concreteCat X).side (w, false)) (t.toCTree r.program nm0) ∧
      (t.toCTree r.program nm0).DecsIn ((routeBlocks X).decs ((concreteCat X).side (w, false))) ∧
      (detachedG X ((concreteCat X).side (w, false)) t r.program).Good (routeTable X (routeTyping X))
        ((concreteCat X).side (w, false)) ∧
      ∀ y ∈ t.readoutLeaves, y.2.2.2 ≤ r.program.length := by
  intro r hr i e₀ h₀ t w hg
  rw [List.getD_eq_getElem?_getD] at hg
  rcases hi : r.exprs[i]? with _ | e
  · rw [hi, Option.getD_none] at hg
    rw [hg] at h₀
    cases h₀
  · rw [hi, Option.getD_some] at hg
    exact detached_routeReady_records H x r hr e (List.mem_of_getElem? hi) t w hg

end Route

end SymPlGH.Paper.Section14Record
