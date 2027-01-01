module

public import SymPlGH.Problem.Binary.BinaryMixedTraceSelectedLoopGraph

/-!
# Selected trace-loop index roster

The paid map/filter scanner emits each selected source vertex once,
increasing through the complete physical label word. Thus its list
positions can be used as the private-loop edge type.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.GHStatement

open scoped Classical

set_option backward.isDefEq.respectTransparency false

/-- The paid selected-index roster reads exactly the label-one sites. -/
theorem binaryMixedTraceSelectedVertices_mem_iff
    (labels : List ℕ) (v : Fin labels.length) :
    v.val ∈ binaryMixedTraceSelectedVertices labels ↔ labels.get v = 1 := by
  constructor
  · intro present
    obtain ⟨entry, member, equal⟩ := List.mem_map.mp present
    have marked := (List.mem_filter.mp member).2
    obtain ⟨index, bound, indexed⟩ := List.mem_mapIdx.mp
      ((List.mem_filter.mp member).1)
    cases indexed
    have indexEq : index = v.val := equal
    have hmark : labels.get ⟨index, bound⟩ = 1 := by simpa using marked
    have same : (⟨index, bound⟩ : Fin labels.length) = v := Fin.ext indexEq
    simpa [same] using hmark
  · intro marked
    apply List.mem_map.mpr
    refine ⟨(v.val, labels.get v), ?_, rfl⟩
    apply List.mem_filter.mpr
    constructor
    · exact List.mem_mapIdx.mpr ⟨v.val, v.isLt, rfl⟩
    · simpa using marked

/-- Distinct source vertices are printed at distinct private-loop
edge positions, even when their numeric labels agree. -/
theorem binaryMixedTraceSelectedVertices_nodup
    (labels : List ℕ) :
    (binaryMixedTraceSelectedVertices labels).Nodup := by
  have full :
      ((labels.mapIdx fun index label => (index, label)).map Prod.fst).Nodup := by
    rw [List.mapIdx_eq_ofFn, List.map_ofFn]
    simpa [Function.comp_def] using List.nodup_ofFn_ofInjective
      (f := fun i : Fin labels.length => i.val)
      (fun i j equal => Fin.ext equal)
  exact full.sublist (List.filter_sublist.map Prod.fst)

/-- The printed loop-edge number is equivalent to the selected
physical vertex. The value of the selected vertex is exactly the
number stored by the printer. -/
def binaryMixedTraceSelectedIndexEquiv (labels : List ℕ) :
    Fin (binaryMixedTraceSelectedVertices labels).length ≃
      {v : Fin labels.length // labels.get v = 1} := by
  let listed := binaryMixedTraceSelectedVertices labels
  let e := (binaryMixedTraceSelectedVertices_nodup labels).getEquiv listed
  refine {
    toFun := fun index =>
      ⟨⟨listed.get index,
        binaryMixedTraceSelectedVertices_lt labels _ (List.get_mem listed index)⟩,
        (binaryMixedTraceSelectedVertices_mem_iff labels _).mp
          (List.get_mem listed index)⟩
    invFun := fun vertex =>
      e.symm ⟨vertex.1.val,
        (binaryMixedTraceSelectedVertices_mem_iff labels vertex.1).mpr vertex.2⟩
    left_inv := ?_
    right_inv := ?_
  }
  · intro index
    apply e.injective
    change e (e.symm ⟨listed.get index, _⟩) = e index
    rw [e.apply_symm_apply]
    apply Subtype.ext
    rfl
  · intro vertex
    apply Subtype.ext
    apply Fin.ext
    change (listed.get (e.symm _)) = vertex.1.val
    exact congrArg Subtype.val (e.apply_symm_apply _)

/-- The selected index equivalence sends an index to the selected vertex at that position. -/
@[simp] theorem binaryMixedTraceSelectedIndexEquiv_val
    (labels : List ℕ)
    (index : Fin (binaryMixedTraceSelectedVertices labels).length) :
    (binaryMixedTraceSelectedIndexEquiv labels index).1.val =
      (binaryMixedTraceSelectedVertices labels).get index := rfl

end SymPlGH.GHStatement
