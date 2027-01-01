module

public import SymPlGH.Even.Direct.White.WhitePetalState
public import SymPlGH.Even.Direct.ShapeFuseNode
public import SymPlGH.Even.Direct.GatherState
public import SymPlGH.Even.Direct.Core.CoreGatherChord

/-!
# The fusion of the interior of a petal takes its disk

Lemma 14.11. At a white leaf petal of a route-typed shape
whose hub has degree at least four, with written data of the shape and a face assignment of its stems: unless the petal
is bare, the fusion takes the interior of the petal in the bundled front, with its internal ribbons and the loop ribbon
`u` unflagged as its boundary (`ReplayTable.Shape.tag4Fuses`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.Source SymPlGH.NativeOwner SymPlGH.Record.Direct.LiveMap

namespace ReplayTable

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K)

/-- **The fusion of the interior of a petal takes its disk** (for Lemma 14.13): the bundled front is well formed,
the interior is part of its nodes, of nodes the fusion takes, its ports lie on its internal ribbons and on the loop
ribbon `u`, which are ribbons of the drawing carrying old words based at the source one. -/
theorem Shape.tag4Fuses (X : T.FoldedExtraction) (entrance : MacroState) (M M' : LiveMap) (s : MacroState)
    (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ) (physical old : List MacroVertex)
    (shape : Shape T entrance M s hostIn legs [] physical old) {d : ℕ} (w : M.WhitePetalAt d)
    (hub : M.face (M.rot d) ≠ M.pair d) {R : RouteTyping} (P : T.PhysicalOne R) (typed : s.RouteTyped T R)
    (vacOne : ∀ s', ∀ ω ∈ T.vacua s', R.listOne ω = false)
    (vacTypes : ∀ s', ∀ ω ∈ T.vacua s', ∀ t ∈ R.types ω, t = (([] : Word),[(X.vacLetter ω,true)]))
    (vacPorts : ∀ v ∈ old, T.VacuumNode v → ∃ ω r, v = (.inl ω,[(r,false)]))
    (cupsOld : ∀ v ∈ old, ∀ vb va J₀, v.1 = .inr (.comp (.tensor vb va) J₀) →
      (∀ w, vb = .cup w → MagicBlocks.OnWord T.oldLetters (s.1.1.word w)) ∧
        ∀ w, va = .cup w → MagicBlocks.OnWord T.oldLetters (s.1.1.word w))
    (col' : M'.Coloured)
    (step : M.CutStep M' (dartCrosswalk M.count (M.vertexErased d)) (fun o => M.vertexSplice d (M.rot o)) M.pair)
    {root : ℕ → ℕ} {stem : ℕ → List StripLink} {fringe : ℕ → List FringeLeaf} {rf : ℕ → ℕ}
    (W : WrittenData T M s.1 hostIn legs physical old root stem fringe) (F : StemFaces T M s.1 old stem fringe rf) :
    ¬Tag4Bare M stem fringe d →
      X.FuseTakes (T.tag4WriteLoop M hostIn legs root stem fringe d s.freshBase s.1)
        (T.tag4Interior M hostIn legs root stem fringe d s.freshBase s.1)
        (T.tag4IO M hostIn legs root stem fringe d s.freshBase s.1) [(sweepName s.freshBase 4 1,false)] := by
  intro hb
  have col := W.coloured
  have sh := W.shored
  obtain ⟨-,-,blt,-,-,bb,-,-,-,-,-,-,-,-,-,-,-⟩ := w.facts col sh
  have bB : M.face (M.rot d) ∈ M.blackDarts := (M.mem_blackDarts _).mpr ⟨blt,bb⟩
  obtain ⟨ds,cB,dsMem,-⟩ := W.chainAt bB s.freshBase 2
  obtain ⟨Ob₁,order⟩ := W.tag4_order w hub
  have hbase : ∀ e ∈ s.1.2.1.map Prod.fst, e < s.freshBase := fun e he => s.drawingName_lt_freshBase he
  have mates : ∀ W : Word, (∀ a ∈ W, a.1 ∈ T.oldLetters) → T.MatesOn W := fun W h => T.matesOn_old W h
  have nb : fringe (M.pair d) ≠ [] ∨ fringe (M.rot d) ≠ [] ∨ stem (M.pair d) ≠ [] ∨
      stem (M.face (M.rot d)) ≠ [] := by
    by_contra hc
    simp only [not_or,ne_eq,not_not] at hc
    exact hb hc
  have kindsOld := X.fuseNode_of_shape vacOne vacTypes shape typed vacPorts cupsOld
  have typedAll := nodeTypedAt_of_routeTyped T R s typed
  have H := T.tag4Loop_fuseHyps R P X M M' s.1 hostIn legs physical old root stem fringe W d w hub mates s.freshBase
    hbase Ob₁ order nb col' step F cB dsMem (fun v hv => shape.oldNodes v hv) shape.oldPorts shape.opposite
    shape.oldBased shape.plane.planar kindsOld typedAll
  refine ⟨H.wf,⟨_,H.hn⟩,H.kinds,fun v hv q hq => ?_,H.in_names,H.oldBased⟩
  have hq' : q ∈ (T.tag4Interior M hostIn legs root stem fringe d s.freshBase s.1).flatMap Prod.snd :=
    List.mem_flatMap.mpr ⟨v,hv,hq⟩
  rcases List.mem_append.mp (H.ports.subset hq') with h | h
  · exact List.mem_append_left _ (mem_bothEnds.mp h)
  · rw [List.mem_singleton.mp h]
    exact List.mem_append_right _ (List.mem_singleton_self _)

end ReplayTable

end SymPlGH.Record.Direct
