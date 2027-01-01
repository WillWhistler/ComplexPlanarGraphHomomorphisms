module

public import SymPlGH.Even.Direct.GatherShape
public import SymPlGH.Even.Direct.GatherFacts
public import SymPlGH.Even.Direct.Route.RouteCatalogue

/-!
# The state after the gather of a white bigon writes the live map

Theorem 14.10 and Lemmas 14.23 and 14.34. Every node
of a route-typed state is written at the listed types (`nodeTypedAt_of_routeTyped`, the converse of
`routeTyped_of_typedAt` on the nodes). A run of the gather from the data of a written state, whose born wires carry
the labelled words of `Wb`, gives a state with the value of the state up to the product of the scales of the fusions,
a shape of the same live map written by the data after the run with its born wires starting new strands, route-typed
when the state is and the typing data take the fusion (`ReplayTable.Shape.afterGather`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Record.Direct.LiveMap SymPlGH.Record.Direct.ReplayTable

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K)

/-- **Every node of a route-typed state is written at the listed types** (for Lemma 14.13): a coupon node sits at a
listed type of an old or extra label, an owner is typed on its ports and its coupons are typed or shaped. -/
theorem nodeTypedAt_of_routeTyped (R : RouteTyping) (s : MacroState) (h : s.RouteTyped T R) :
    ∀ v ∈ s.1.2.2, NodeTypedAt T R s.1 v := by
  obtain ⟨occ, labels, owners, shaped⟩ := h
  intro v hv
  refine ⟨fun l hl hlo => ?_, fun recipe hr => ⟨owners v hv recipe hr, fun c hc => ?_⟩⟩
  · have mem := mem_macroTypedCoupons_node hv hl
    exact ⟨occ _ mem hlo, labels _ mem hlo⟩
  · have mem := mem_macroTypedCoupons_recipe hv hr hc
    obtain ⟨t, cp, st, isl⟩ := shaped v hv recipe hr c hc
    exact ⟨fun hlo => ⟨occ _ mem hlo, labels _ mem hlo⟩, t, cp, st, isl⟩

namespace ReplayTable

/-- **The state after a run of the gather writes the live map** (Section 14): its value is that
of the state up to the product of the scales of the fusions; it is a shape of the same live map written by the data
after the run, its born wires `B` starting new strands; it is route-typed when the state is and the typing data take
the physical coupons and the fusion. -/
theorem Shape.afterGather (X : T.FoldedExtraction) (entrance : MacroState) (M : LiveMap) (s : MacroState)
    (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ) (physical old : List MacroVertex) (root : ℕ → ℕ)
    (stem : ℕ → List StripLink) (fringe : ℕ → List FringeLeaf) (rf : ℕ → ℕ)
    (shape : Shape T entrance M s hostIn legs [] physical old) {D : ClearData} {kk : ℕ} {E : List WiringEvent}
    {Wb : ℕ → Word} {sc : K}
    (G : X.GatherFacts s.1.1 M (clearData₀ s hostIn legs old root stem fringe rf) D s.freshBase 0 kk s.1.1.length
      (entranceLabel Wb) E sc) (B : List (ℕ × Word)) (bornAbove : ∀ p ∈ B, s.freshBase ≤ p.1)
    (bornNodup : (B.map Prod.fst).Nodup) (bornWords : ∀ e, s.freshBase ≤ e → Wb e = bornWb B e) :
    macroDenote T.alphabet s.1 = sc * macroDenote T.alphabet (s.afterBorn D.m E B).1 ∧
      Shape T entrance M (s.afterBorn D.m E B) D.hostIn D.legs [] (T.stemPhysical M D.root D.stem D.fringe) D.old ∧
      ∀ R : RouteTyping, T.PhysicalOne R → X.FuseRouteTyped R → s.RouteTyped T R →
        (s.afterBorn D.m E B).RouteTyped T R := by
  refine ⟨(macroDenote_extendWords T.alphabet s.1 shape.wellFormed [WordNode.empty]).symm.trans G.value,
    Shape.afterRunBorn T entrance M s hostIn legs physical old root stem fringe rf shape D kk E Wb G.written G.faces
      G.planar G.record B bornAbove bornNodup bornWords, fun R P FR h => ?_⟩
  have ext := typedStep_extendWords T R s.1 shape.wellFormed [WordNode.empty]
  have typed₀ := ext.nodesTyped shape.wellFormed (nodeTypedAt_of_routeTyped T R s h)
  exact routeTyped_of_typedStep T R s _ h shape.wellFormed (ext.trans T (G.typed R P FR typed₀).1)

end ReplayTable

end SymPlGH.Record.Direct
