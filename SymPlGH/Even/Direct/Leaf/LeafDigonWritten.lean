module

public import SymPlGH.Even.Direct.Leaf.LeafDigonWords

/-!
# The data written after the digon

See Section 14. When the hub of a black leaf petal has
degree two and the vertex cut at the leaf leaves no dart, the drawing written by the digon writes the empty live map
with the detached COPY nodes of the endpoints that received grafts (`tag2WriteDigon_written`): its physical nodes are
these COPY nodes and the nodes of their grafted decoders (`tag2WriteDigon_physOf`), the legs of the detached COPY nodes
are the roots of the grafted decoders, the grafted decoders have the words of grafted decoders, the grafts at one
detached COPY node have one shore (`tag2WriteDigon_grafts`), and the legs of all grafts are distinct
(`graftLegs_of_ports`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Source SymPlGH.Record.Direct.LiveMap SymPlGH.Record.Direct.ReplayTable

/-- A live map without darts is coloured. -/
theorem LiveMap.coloured_of_count_zero (M : LiveMap) (empty : M.count = 0) : M.Coloured :=
  ⟨fun i hi => absurd hi (by omega),fun i hi => absurd hi (by omega),fun i hi => absurd hi (by omega),
    fun i hi => absurd hi (by omega),fun i hi => absurd hi (by omega),fun i hi => absurd hi (by omega)⟩

namespace ReplayTable

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K)

/-- **The state after the digon writes the empty live map with its detached COPY nodes** (for
Lemma 14.13): on a written state at a black leaf petal whose hub has degree two, when the vertex cut at the
leaf leaves no dart, the drawing written by `tag2WriteDigon` has the data of `WrittenGrafts` for the detached COPY nodes
`detachedDigon` and the grafted decoders `graftsDigon`, its non-physical nodes as old nodes. -/
theorem tag2WriteDigon_written (M M' : LiveMap) (m : Macro) (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ)
    (physical old : List MacroVertex) (root : ℕ → ℕ) (stem : ℕ → List StripLink) (fringe : ℕ → List FringeLeaf)
    (W : WrittenData T M m hostIn legs physical old root stem fringe) (d : ℕ) (bl : M.BlackLeafAt d)
    (rr : M.rot (M.rot (M.face d)) = M.face d) (b : ℕ) (hb : ∀ x ∈ m.2.1.map Prod.fst, x < b)
    (mates : ∀ W : Word, (∀ a ∈ W, a.1 ∈ T.oldLetters) → T.MatesOn W) (oldNP : ∀ v ∈ old, T.physNode v = false)
    (step : M.CutStep M' (dartCrosswalk M.count (M.vertexErased d)) (fun o => M.vertexSplice d (M.rot o)) M.pair)
    (empty : M'.count = 0) :
    WrittenGrafts T M' (T.tag2WriteDigon M hostIn root stem fringe d b m) (fun _ => 0) (fun _ => [])
      (detachedDigon M hostIn root stem fringe d b) (graftsDigon M hostIn root stem fringe d b)
      ((graftsDigon M hostIn root stem fringe d b).flatMap (GraftedDecoder.nodes T))
      (T.nonPhys (T.tag2WriteDigon M hostIn root stem fringe d b m).2.2) (fun _ => 0) (fun _ => []) (fun _ => []) := by
  have rest := T.blackDigonRest_physOf M M' m hostIn legs physical old root stem fringe W d bl oldNP step empty
  have P := T.tag2WriteDigon_physOf M m hostIn legs physical old root stem fringe W d bl rr b hb mates rest
  obtain ⟨roots,words,shores⟩ := T.tag2WriteDigon_grafts M m hostIn legs physical old root stem fringe W d bl rr b hb
    mates rest
  have wf := (T.tag2WriteDigon_value M m hostIn legs physical old root stem fringe W d bl rr b hb mates).2.1
  have bd : M'.blackDarts = [] := by simp [LiveMap.blackDarts,LiveMap.darts,empty]
  have vr : M'.vertexReps = [] := by simp [LiveMap.vertexReps,LiveMap.darts,empty]
  have nodes : (T.tag2WriteDigon M hostIn root stem fringe d b m).2.2.Perm
      (M'.corners T.L (fun _ => 0) ++ M'.copies T.L (fun _ => []) ++
        (detachedDigon M hostIn root stem fringe d b).map (copyNode T.L) ++
        (graftsDigon M hostIn root stem fringe d b).flatMap (GraftedDecoder.nodes T) ++
        T.nonPhys (T.tag2WriteDigon M hostIn root stem fringe d b m).2.2) := by
    refine (T.physOf_nonPhys_perm _).trans ?_
    simp only [LiveMap.corners,LiveMap.copies,bd,vr,List.map_nil,List.nil_append]
    exact P.append_right _
  refine { wf := wf
           coloured := LiveMap.coloured_of_count_zero M' empty
           shored := fun i hi => absurd hi (by omega)
           nodes := nodes
           phys := by rw [bd]; simp
           ends := fun i hi => by rw [bd] at hi; exact absurd hi List.not_mem_nil
           copyLegs := fun v hv => by rw [vr] at hv; exact absurd hv List.not_mem_nil
           copy_rot := fun v hv => by rw [vr] at hv; exact absurd hv List.not_mem_nil
           paths := fun i hi => by rw [bd] at hi; exact absurd hi List.not_mem_nil
           chains := fun i hi => by rw [bd] at hi; exact absurd hi List.not_mem_nil
           leaves := fun i hi => by rw [bd] at hi; exact absurd hi List.not_mem_nil
           hostWord := fun i hi => by rw [bd] at hi; exact absurd hi List.not_mem_nil
           hostOutWord := fun i hi => by rw [bd] at hi; exact absurd hi List.not_mem_nil
           stemOld := fun i hi => by rw [bd] at hi; exact absurd hi List.not_mem_nil
           stemYs := fun i hi => by rw [bd] at hi; exact absurd hi List.not_mem_nil
           stemsApart := fun i hi => by rw [bd] at hi; exact absurd hi List.not_mem_nil
           leafOlds := by rw [bd]; exact List.nodup_nil
           roots := roots
           graftWords := words
           graftShores := shores
           graftLegs := T.graftLegs_of_ports _ wf _ _ _ (nodes.trans (by
             simp only [LiveMap.corners,LiveMap.copies,bd,vr,List.map_nil,List.nil_append]
             exact List.Perm.refl _)) roots }

end ReplayTable

end SymPlGH.Record.Direct
