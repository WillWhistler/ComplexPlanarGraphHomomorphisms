module

public import SymPlGH.Bridge.BooleanCSPCaiFuGW.BooleanCSPCaiFuGWFourRegularCoverGraph
public import SymPlGH.Bridge.BooleanCSPCaiFuGW.BooleanCSPCaiFuGWFourRegularCoverProgram
public import PlanarHom.FilteredOccurrenceEquiv

/-!
# Incidences of the printed four-regular cover graph

The stable retention of selected edge positions aligns each private
vertex and its three edge occurrences with the printed record.
-/

@[expose] public section

namespace SymPlGH.Bridge

open PlanarHom PlanarHom.MultiGraph PlanarHom.Complexity
open scoped Classical

noncomputable section

/-- The edges selected by a bit mask. -/
def fourRegularCoverMask (old : GraphCode) (mask : List Bool) :
    Finset (Fin old.edges.length) :=
  Finset.univ.filter fun edge => mask[edge.val]?.getD false = true

/-- An edge lies in the four-regular cover mask exactly when the mask entry at its index is `true`,
    a missing entry counting as `false`. -/
@[simp] theorem mem_fourRegularCoverMask (old : GraphCode) (mask : List Bool)
    (edge : Fin old.edges.length) :
    edge ∈ fourRegularCoverMask old mask ↔ mask[edge.val]?.getD false = true := by
  simp [fourRegularCoverMask]

abbrev BooleanCSPCaiFuGWFourRegularCoverCode.selected (old : GraphCode) (mask : List Bool) :=
  fourRegularCoverSelectedEdges old.edges mask
open BooleanCSPCaiFuGWFourRegularCoverCode

theorem tagged_length (old : GraphCode) (mask : List Bool) :
    (fourRegularCoverTaggedEdges old.edges mask).length = old.edges.length := by
  simp [fourRegularCoverTaggedEdges]

def retainedPosition (old : GraphCode) (mask : List Bool) :
    Fin (selected old mask).length ≃ ↥(fourRegularCoverMask old mask) := by
  let tagged := fourRegularCoverTaggedEdges old.edges mask
  have hlength : (selected old mask).length = (tagged.filter Prod.snd).length := by
    simp [selected, fourRegularCoverSelectedEdges, tagged]
  let positions := FilteredOccurrence.equiv tagged Prod.snd
  let cast := finCongr (tagged_length old mask)
  refine (finCongr hlength).trans (positions.trans (Equiv.subtypeEquiv cast ?_))
  intro index
  rw [mem_fourRegularCoverMask]
  change ((fourRegularCoverTaggedEdges old.edges mask)[index.val]'(index.isLt)).2 = true ↔
    mask[index.val]?.getD false = true
  simp [fourRegularCoverTaggedEdges]

private theorem selected_get (old : GraphCode) (mask : List Bool)
    (index : Fin (selected old mask).length) :
    (selected old mask).get index =
      old.edges.get (retainedPosition old mask index).val := by
  let tagged := fourRegularCoverTaggedEdges old.edges mask
  let j : Fin (tagged.filter Prod.snd).length := ⟨index.val, by
    simpa [tagged, selected, fourRegularCoverSelectedEdges] using index.isLt⟩
  have h := congrArg Prod.fst (FilteredOccurrence.get_equiv tagged Prod.snd j)
  let original := (FilteredOccurrence.equiv tagged Prod.snd j).val
  let tag (i : ℕ) (edge : ℕ × ℕ) := (edge, mask[i]?.getD false)
  have hbound : original.val < (old.edges.mapIdx tag).length := by
    rw [List.length_mapIdx, ← tagged_length old mask]
    exact original.isLt
  change ((tagged.filter Prod.snd)[index.val]'j.isLt).1 =
    ((old.edges.mapIdx tag)[original.val]'hbound).1 at h
  rw [List.getElem_mapIdx] at h
  have hindex : index.val < ((tagged.filter Prod.snd).map Prod.fst).length := by
    rw [List.length_map]
    exact j.isLt
  change ((tagged.filter Prod.snd).map Prod.fst)[index.val]'hindex = _
  rw [List.getElem_map]
  exact h

def newVertexIndex (old : GraphCode) (mask : List Bool) :
    Fin old.vertices ⊕ ↥(fourRegularCoverMask old mask) ≃
      Fin (fourRegularCoverNumericCode old mask).vertices :=
  (Equiv.sumCongr (Equiv.refl _) (retainedPosition old mask).symm).trans finSumFinEquiv

def appendedEdgeTag (S : Type) : (S × Bool) ⊕ S ≃ S × Fin 3 where
  toFun
    | .inl (edge, false) => (edge, 0)
    | .inl (edge, true) => (edge, 1)
    | .inr edge => (edge, 2)
  invFun := fun (edge, tag) =>
    if tag = 0 then .inl (edge, false)
    else if tag = 1 then .inl (edge, true)
    else .inr edge
  left_inv := by
    rintro (⟨edge, side⟩ | edge)
    · cases side <;> simp
    · simp
  right_inv := by
    rintro ⟨edge, tag⟩
    fin_cases tag <;> simp

abbrev EdgeWordCount (old : GraphCode) (mask : List Bool) :=
  old.edges.length + (selected old mask).length * 3

def newEdgeIndex (old : GraphCode) (mask : List Bool) :
    ((Fin old.edges.length ⊕ (↥(fourRegularCoverMask old mask) × Bool)) ⊕
      ↥(fourRegularCoverMask old mask)) ≃ Fin (EdgeWordCount old mask) :=
  (Equiv.sumAssoc _ _ _).trans
    ((Equiv.sumCongr (Equiv.refl _)
      (((appendedEdgeTag _).trans
        (Equiv.prodCongr (retainedPosition old mask).symm (Equiv.refl _))).trans
        finProdFinEquiv)).trans finSumFinEquiv)

def newEdgeWord (old : GraphCode) (mask : List Bool) :
    Fin (EdgeWordCount old mask) → ℕ × ℕ :=
  Fin.append old.edges.get (fun index =>
    let pair := finProdFinEquiv.symm index
    fourRegularCoverAppendAt old.vertices pair.1.val
      ((selected old mask).get pair.1) pair.2)

theorem newEdgeWord_list (old : GraphCode) (mask : List Bool) :
    (fourRegularCoverNumericCode old mask).edges =
      List.ofFn (newEdgeWord old mask) := by
  rw [newEdgeWord, List.ofFn_fin_append, List.ofFn_get, List.ofFn_mul]
  change old.edges ++
    ((selected old mask).mapIdx (fourRegularCoverAppend old.vertices)).flatten = _
  congr 1
  rw [List.mapIdx_eq_ofFn]
  apply congrArg List.flatten
  apply congrArg List.ofFn
  funext index
  unfold fourRegularCoverAppend
  apply congrArg List.ofFn
  funext tag
  have h : (⟨index.val * 3 + tag.val, by omega⟩ :
      Fin ((selected old mask).length * 3)) = finProdFinEquiv (index, tag) := by
    apply Fin.ext
    change index.val * 3 + tag.val = tag.val + 3 * index.val
    omega
  rw [h, Equiv.symm_apply_apply]

abbrev typedDecoration (old : GraphCode) (valid : old.Valid)
    (mask : List Bool) :=
  fourRegularCoverGraph (old.toMultiGraph valid) (fourRegularCoverMask old mask)

private theorem newEdgeWord_appended (old : GraphCode) (mask : List Bool)
    (index : Fin (selected old mask).length) (tag : Fin 3) :
    newEdgeWord old mask (finSumFinEquiv (.inr (finProdFinEquiv (index, tag)))) =
      fourRegularCoverAppendAt old.vertices index.val ((selected old mask).get index) tag := by
  rw [finSumFinEquiv_apply_right]
  simp only [newEdgeWord, Fin.append_right, Equiv.symm_apply_apply]

theorem newEdgeWord_endpoints (old : GraphCode) (valid : old.Valid)
    (mask : List Bool) (edge : ((Fin old.edges.length ⊕
      (↥(fourRegularCoverMask old mask) × Bool)) ⊕ ↥(fourRegularCoverMask old mask))) :
    newEdgeWord old mask (newEdgeIndex old mask edge) =
      ((newVertexIndex old mask ((typedDecoration old valid mask).src edge)).val,
        (newVertexIndex old mask ((typedDecoration old valid mask).dst edge)).val) := by
  rcases edge with (oldEdge | ⟨newEdge, side⟩) | newEdge
  · change newEdgeWord old mask (finSumFinEquiv (.inl oldEdge)) = old.edges.get oldEdge
    rw [finSumFinEquiv_apply_left, newEdgeWord, Fin.append_left]
  · let index := (retainedPosition old mask).symm newEdge
    cases side
    · change newEdgeWord old mask (finSumFinEquiv (.inr (finProdFinEquiv (index, 0)))) =
        ((old.edges.get newEdge.val).1, old.vertices + index.val)
      rw [newEdgeWord_appended, selected_get, Equiv.apply_symm_apply]
      rfl
    · change newEdgeWord old mask (finSumFinEquiv (.inr (finProdFinEquiv (index, 1)))) =
        (old.vertices + index.val, (old.edges.get newEdge.val).2)
      rw [newEdgeWord_appended, selected_get, Equiv.apply_symm_apply]
      rfl
  · let index := (retainedPosition old mask).symm newEdge
    change newEdgeWord old mask (finSumFinEquiv (.inr (finProdFinEquiv (index, 2)))) =
      (old.vertices + index.val, old.vertices + index.val)
    rw [newEdgeWord_appended]
    rfl

/-- The numeric code of the four-regular cover of a valid graph code is valid. -/
theorem fourRegularCoverNumericCode_valid (old : GraphCode) (valid : old.Valid)
    (mask : List Bool) : (fourRegularCoverNumericCode old mask).Valid := by
  intro ends hends
  rw [newEdgeWord_list] at hends
  obtain ⟨index, rfl⟩ := List.mem_ofFn.mp hends
  obtain ⟨edge, rfl⟩ := (newEdgeIndex old mask).surjective index
  rw [newEdgeWord_endpoints old valid]
  exact ⟨(newVertexIndex old mask _).isLt, (newVertexIndex old mask _).isLt⟩

theorem newEdgeWord_length (old : GraphCode) (mask : List Bool) :
    (fourRegularCoverNumericCode old mask).edges.length = EdgeWordCount old mask := by
  rw [newEdgeWord_list, List.length_ofFn]

/-- Literal equality of incidences after the numberings of old and
new vertices and all decorated edge occurrences. -/
def fourRegularCoverNumericCodeIncidenceEquiv
    (old : GraphCode) (valid : old.Valid) (mask : List Bool) :
    IncidenceEquiv (typedDecoration old valid mask)
      ((fourRegularCoverNumericCode old mask).toMultiGraph
        (fourRegularCoverNumericCode_valid old valid mask)) where
  vertex := newVertexIndex old mask
  edge := (newEdgeIndex old mask).trans (finCongr (newEdgeWord_length old mask).symm)
  src_eq edge := by
    apply Fin.ext
    simp only [GraphCode.toMultiGraph, Equiv.trans_apply, finCongr_apply_coe,
      List.get_eq_getElem]
    have h : (fourRegularCoverNumericCode old mask).edges[(newEdgeIndex old mask edge).val]'(by
        rw [newEdgeWord_length]
        exact (newEdgeIndex old mask edge).isLt) =
        newEdgeWord old mask (newEdgeIndex old mask edge) := by
      simp [newEdgeWord_list]
    exact congrArg Prod.fst (h.trans (newEdgeWord_endpoints old valid mask edge))
  dst_eq edge := by
    apply Fin.ext
    simp only [GraphCode.toMultiGraph, Equiv.trans_apply, finCongr_apply_coe,
      List.get_eq_getElem]
    have h : (fourRegularCoverNumericCode old mask).edges[(newEdgeIndex old mask edge).val]'(by
        rw [newEdgeWord_length]
        exact (newEdgeIndex old mask edge).isLt) =
        newEdgeWord old mask (newEdgeIndex old mask edge) := by
      simp [newEdgeWord_list]
    exact congrArg Prod.snd (h.trans (newEdgeWord_endpoints old valid mask edge))

end

end SymPlGH.Bridge
