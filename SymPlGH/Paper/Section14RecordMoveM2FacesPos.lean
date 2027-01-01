module

public import SymPlGH.Paper.Section14RecordMoveM2FacesRec
public import SymPlGH.Paper.Section14RecordStepInterface

/-!
# Items located at one dart of one face (Lemma 14.23)

The darts of the faces of a record are distinct and each face has one entry per dart, so the entries of a face are
its items at its darts (`face_entries_eq`). No two items of the readings have the same key and side
(`Record.ItemsKeyed`), so an item of the readings lies at one dart of one face only (`item_pos_unique`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner

/-- **The entries of a face are its items at its darts.** -/
theorem face_entries_eq (f : List ℕ × List (List RItem) × ℕ) (hnd : f.1.Nodup) (hlen : f.2.1.length = f.1.length) :
    f.2.1 = f.1.map (faceItems f) := by
  apply List.ext_getElem (by simp [hlen])
  intro k h₁ h₂
  simp only [List.getElem_map, faceItems]
  rw [hnd.idxOf_getElem k (by simpa using h₂), List.getD_eq_getElem _ _ h₁]

/-- The items of the readings, face after face and dart after dart. -/
theorem allItems_eq (r : Record) (h : ∀ f ∈ r.faces, f.1.Nodup ∧ f.2.1.length = f.1.length) :
    r.allItems = r.faces.flatMap fun f => (f.1.map (faceItems f)).flatten := by
  unfold Record.allItems
  refine List.flatMap_congr fun f hf => ?_
  rw [face_entries_eq f (h f hf).1 (h f hf).2]

/-- **An item of the readings lies at one dart of one face**: two items at darts `i` of `f` and `j` of `g` with the
same key and side are at the same place. -/
theorem item_pos_unique (r : Record) (hK : (r.allItems.map fun i => (i.key, i.side)).Nodup)
    (hN : (r.faces.flatMap Prod.fst).Nodup) (hL : ∀ f ∈ r.faces, f.2.1.length = f.1.length)
    {f g : List ℕ × List (List RItem) × ℕ} (hf : f ∈ r.faces) (hg : g ∈ r.faces) {i j : ℕ} (hi : i ∈ f.1)
    (hj : j ∈ g.1) {it it' : RItem} (hit : it ∈ faceItems f i) (hit' : it' ∈ faceItems g j)
    (he : (it.key, it.side) = (it'.key, it'.side)) : i = j := by
  -- the places of the readings: a dart with its face
  have hnd : ∀ f ∈ r.faces, f.1.Nodup := fun f hf =>
    (List.nodup_flatMap.mp hN).1 f hf
  have hall := allItems_eq r fun f hf => ⟨hnd f hf, hL f hf⟩
  set P : List (ℕ × (List ℕ × List (List RItem) × ℕ)) := r.faces.flatMap fun f => f.1.map fun i => (i, f) with hP
  have hP1 : (P.map Prod.fst) = r.faces.flatMap Prod.fst := by
    simp [hP, List.map_flatMap, Function.comp_def]
  have hPnd : P.Nodup := List.Nodup.of_map Prod.fst (by rw [hP1]; exact hN)
  have hPi : (i, f) ∈ P := List.mem_flatMap.mpr ⟨f, hf, List.mem_map_of_mem hi⟩
  have hPj : (j, g) ∈ P := List.mem_flatMap.mpr ⟨g, hg, List.mem_map_of_mem hj⟩
  have hallP : r.allItems = P.flatMap fun p => faceItems p.2 p.1 := by
    rw [hall, hP, List.flatMap_assoc]
    refine List.flatMap_congr fun f _ => ?_
    simp [List.flatMap_map, List.flatten_eq_flatMap]
  rw [hallP, List.map_flatMap] at hK
  rcases disjoint_of_flatMap_nodup' hK hPi hPj (it.key, it.side) (List.mem_map_of_mem hit)
      (he ▸ List.mem_map_of_mem hit') with h | h
  · exact (Prod.mk.inj h).1
  · exact h.elim
where
  disjoint_of_flatMap_nodup' {α β : Type} {F : α → List β} :
      ∀ {l : List α}, (l.flatMap F).Nodup → ∀ {a b : α}, a ∈ l → b ∈ l → ∀ x ∈ F a, x ∈ F b → a = b ∨ False
    | [], _, _, _, ha, _, _, _, _ => absurd ha List.not_mem_nil
    | y :: l, h, a, b, ha, hb, x, hxa, hxb => by
      rw [List.flatMap_cons, List.nodup_append] at h
      rcases List.mem_cons.mp ha with hay | hal
      · subst hay
        rcases List.mem_cons.mp hb with hby | hbl
        · exact Or.inl hby.symm
        · exact Or.inr (h.2.2 x hxa x (List.mem_flatMap.mpr ⟨b, hbl, hxb⟩) rfl)
      · rcases List.mem_cons.mp hb with hby | hbl
        · subst hby
          exact Or.inr (h.2.2 x hxb x (List.mem_flatMap.mpr ⟨a, hal, hxa⟩) rfl)
        · exact disjoint_of_flatMap_nodup' h.2.1 hal hbl x hxa hxb

end SymPlGH.Paper.Section14Record
