module

public import SymPlGH.Even.Direct.DrawingRows

/-!
# Labelled ports of a drawing

Lemma 14.23: the darts of a drawing's map are its ports. A labelling of the ports by a
ribbon name and an end (`Macro.PortLabels`: one label per port, the names of the ports, distinct
labels, both ends of every labelled ribbon present) reads the map: the labelling is injective, the
pairing exchanges the two ends of a ribbon, and the vertex rows read as the node label rows
(`Macro.portLabels_read`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.Source SymPlGH.Source.Rows

/-- A labelling of the ports of a drawing by a ribbon name and an end. -/
structure Macro.PortLabels (m : Macro) (lab : List (List (ℕ × Bool))) : Prop where
  names : lab.map (List.map Prod.fst) = m.2.2.map fun v => v.2.map Prod.fst
  nodup : lab.flatten.Nodup
  mate : ∀ r b, (r,b) ∈ lab.flatten → (r,!b) ∈ lab.flatten

/-- Labelled blocks of nodes are read off a labelling of their flattened ports. -/
theorem blocks_read {α : Type} (d0 : α) : ∀ (o : ℕ) (vs : List MacroVertex) (lab : List (List α)),
    lab.map List.length = vs.map (fun v => v.2.length) → ∀ f : ℕ → α,
    (∀ i < lab.flatten.length, f (o + i) = lab.flatten.getD i d0) →
    (nodeBlocks o vs).map (fun b => (List.range' b.1 b.2).map f) = lab
  | _, [], [], _, _, _ => rfl
  | _, [], _ :: _, h, _, _ => by simp at h
  | _, _ :: _, [], h, _, _ => by simp at h
  | o, v :: vs, row :: rest, h, f, hf => by
      simp only [List.map_cons,List.cons.injEq] at h
      simp only [nodeBlocks,List.map_cons,List.cons.injEq]
      constructor
      · apply List.ext_getElem (by simp [h.1])
        intro i h1 h2
        simp only [List.getElem_map,List.getElem_range']
        have hi : i < row.length := h2
        have := hf i (by simp; omega)
        rw [Nat.one_mul,this,List.flatten_cons,List.getD_eq_getElem?_getD,List.getElem?_append_left hi]
        simp [hi]
      · refine blocks_read d0 (o + v.2.length) vs rest h.2 f fun i hi => ?_
        have := hf (v.2.length + i) (by simp [h.1]; simp at hi; omega)
        rw [← Nat.add_assoc] at this
        rw [this,List.flatten_cons,List.getD_eq_getElem?_getD,List.getD_eq_getElem?_getD,
          List.getElem?_append_right (by simp [h.1])]
        simp [h.1]

/-- The values of the map rows are the ranges of the node blocks. -/
theorem toMapRows_map_val (m : Macro) :
    m.toMapRows.map (List.map Fin.val) = (nodeBlocks 0 m.2.2).map fun b => List.range' b.1 b.2 := by
  rw [Macro.toMapRows,List.map_pmap]
  rw [List.pmap_eq_map_attach]
  conv_rhs => rw [← List.attach_map_subtype_val (nodeBlocks 0 m.2.2),List.map_map]
  refine List.map_congr_left fun b _ => ?_
  apply List.ext_getElem <;> simp [blockRow]

/-- The other port of a two-port node is the port other than `d`. -/
theorem otherPort_eq (names : List ℕ) (d j : ℕ) (hj : j < names.length) (hjd : j ≠ d)
    (same : names.getD j 0 = names.getD d 0)
    (uniq : ∀ k < names.length, k ≠ d → names.getD k 0 = names.getD d 0 → k = j) : otherPort names d = j := by
  unfold otherPort
  cases hfind : (List.range names.length).find? (fun k => decide (k ≠ d ∧ names.getD k 0 = names.getD d 0)) with
  | none =>
      have := List.find?_eq_none.mp hfind j (List.mem_range.mpr hj)
      simp only [decide_eq_true_eq] at this
      exact absurd ⟨hjd,same⟩ this
  | some k =>
      have hk := List.find?_some hfind
      have mem := List.mem_range.mp (List.mem_of_find?_eq_some hfind)
      simp only [decide_eq_true_eq] at hk
      exact uniq k mem hk.1 hk.2

/-- **A labelling of the ports reads the drawing's map**: injective, the pairing exchanges the ends
of a ribbon, and the vertex rows read as the label rows. -/
theorem Macro.portLabels_read (m : Macro) {lab : List (List (ℕ × Bool))} (h : m.PortLabels lab) :
    ∃ ℓ : Fin m.toMap.dartCount → ℕ × Bool, Function.Injective ℓ ∧
      (∀ d, ℓ (m.toMap.pairing d) = ((ℓ d).1,!(ℓ d).2)) ∧ m.toMapRows.map (List.map ℓ) = lab := by
  have namesEq : m.portNames = lab.flatten.map Prod.fst := by
    rw [Macro.portNames,List.flatMap,← h.names,List.map_flatten]
  have len : lab.flatten.length = m.toMap.dartCount := by
    show _ = m.portNames.length
    rw [namesEq,List.length_map]
  have dlt : ∀ d : Fin m.toMap.dartCount, d.val < lab.flatten.length := fun d => by rw [len]; exact d.isLt
  let ℓ : Fin m.toMap.dartCount → ℕ × Bool := fun d => lab.flatten[d.val]'(dlt d)
  have ℓget : ∀ d : Fin m.toMap.dartCount, lab.flatten.getD d.val (0,false) = ℓ d := fun d => by
    simp [ℓ,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem (dlt d)]
  refine ⟨ℓ,fun a b hab => Fin.ext ((List.Nodup.getElem_inj_iff h.nodup).mp hab),fun d => ?_,?_⟩
  · -- the other end of the ribbon
    have memd : ℓ d ∈ lab.flatten := List.getElem_mem _
    obtain ⟨j,hj,hjv⟩ := List.getElem_of_mem (h.mate (ℓ d).1 (ℓ d).2 memd)
    have hjd : j ≠ d.val := by
      intro e
      subst e
      have h2 : (ℓ d).2 = !(ℓ d).2 := congrArg Prod.snd hjv
      cases hb : (ℓ d).2 <;> rw [hb] at h2 <;> exact absurd h2 (by decide)
    have nameAt : ∀ k (hk : k < lab.flatten.length), m.portNames.getD k 0 = (lab.flatten[k]).1 := by
      intro k hk
      rw [namesEq,List.getD_eq_getElem?_getD,List.getElem?_map,List.getElem?_eq_getElem hk]
      rfl
    have other : otherPort m.portNames d.val = j := by
      have hjn : j < m.portNames.length := by rw [namesEq,List.length_map]; exact hj
      have hdn : d.val < lab.flatten.length := dlt d
      refine otherPort_eq _ _ _ hjn hjd ?_ fun k hk hkd hkn => ?_
      · rw [nameAt j hj,nameAt d.val hdn,hjv]
      · have hk' : k < lab.flatten.length := by rw [namesEq,List.length_map] at hk; exact hk
        rw [nameAt k hk',nameAt d.val hdn] at hkn
        -- the label at `k` is one of the two ends of the ribbon
        by_cases hb : (lab.flatten[k]).2 = (ℓ d).2
        · exact absurd ((List.Nodup.getElem_inj_iff h.nodup).mp (Prod.ext hkn hb)) hkd
        · apply (List.Nodup.getElem_inj_iff h.nodup).mp
          rw [hjv]
          refine Prod.ext hkn ?_
          show (lab.flatten[k]).2 = !(ℓ d).2
          cases h1 : (lab.flatten[k]).2 <;> cases h2 : (ℓ d).2 <;> simp_all
    show lab.flatten[(toDart (otherPort m.portNames d.val) d).val]'_ = _
    have hjN : j < m.toMap.dartCount := by rw [← len]; exact hj
    simp only [other,toDart,hjN,dite_true]
    exact hjv
  · -- the rows
    have := toMapRows_map_val m
    have hmap : m.toMapRows.map (List.map ℓ) =
        (m.toMapRows.map (List.map Fin.val)).map (List.map fun i => lab.flatten.getD i (0,false)) := by
      simp only [List.map_map,Function.comp_def]
      refine List.map_congr_left fun row _ => List.map_congr_left fun d _ => (ℓget d).symm
    rw [hmap,this,List.map_map]
    simp only [Function.comp_def]
    refine blocks_read (0,false) 0 m.2.2 lab ?_ _ fun i _ => by simp
    have := congrArg (List.map List.length) h.names
    simpa [List.map_map,Function.comp_def] using this

end SymPlGH.Record.Direct
