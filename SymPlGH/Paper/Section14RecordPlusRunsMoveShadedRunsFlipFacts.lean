module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedRunsWrapFacts
public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedRunsFlip
public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedRunsRotFacts
public import SymPlGH.Paper.Section14RecordMoveShadedLeafBoxTree

/-!
# Exchanging the sides of crossings keeps the facts of the row (Lemma 14.40)

An item with its side exchanged, on a crossing whose passage is inverted, reads the same string
(`Record.FlipItems.itemWord`). So an exchange of the sides of crossings keeps the facts of the row
(`Record.FlipItems.wrapFacts`), when every item read at an exchanged key is a side of a crossing.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record

variable {P : PlusData} {Cat : PlusCatalogue P} {K : RecordKit}

section Flip

variable {S : List ℕ} {r r' : Record} (h : Record.FlipItems S r r')
include h

/-- **An item with its side exchanged reads the same string**, on its crossing with the passage inverted. -/
theorem Record.FlipItems.itemWord (it : RItem)
    (hit : it.key ∈ S → it.side.isSome → ((Record.crossingInvs r).lookup it.key).isSome) :
    r'.itemWord (flipItem S it) = r.itemWord it := by
  rw [Record.itemWord_by, Record.itemWord_by]
  unfold itemWordBy
  simp only [Record.passOf_eq_lookup, h.program, flipItem_key, flipItem_node, h.invs]
  by_cases hk : it.key ∈ S
  · have hs : (flipItem S it).side = it.side.map (!·) := by simp [flipItem, hk]
    rw [hs]
    rcases hsd : it.side with _ | b
    · rfl
    · obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp (hit hk (by rw [hsd]; rfl))
      rw [hv]
      cases b <;> simp [hk, crossWord_not_dual, dualWord_dualWord_sb]
  · have hs : flipItem S it = it := by simp [flipItem, hk]
    rw [hs]
    simp [hk]

/-- **An exchange of the sides of crossings keeps the facts of the row**, when every item read at an exchanged key
is a side of a crossing. -/
theorem Record.FlipItems.wrapFacts (F : Record.WrapFacts Cat K r)
    (hS : ∀ it ∈ r.allItems, it.key ∈ S → it.side.isSome → ((Record.crossingInvs r).lookup it.key).isSome) :
    Record.WrapFacts Cat K r' := by
  have hp := h.program
  have he := h.exprs
  have hlen : r'.faces.length = r.faces.length := by rw [h.faces, List.length_map]
  have hcon : ∀ f, Record.faceContent r' f = Record.faceContent r f := by
    intro f; unfold Record.faceContent; rw [h.face_getD]
  have hread : ∀ f, Record.faceReading (r'.faces.getD f ([], [], 0)) =
      (Record.faceReading (r.faces.getD f ([], [], 0))).map (flipItem S) := by
    intro f; rw [h.face_getD, faceReading_mapItems]
  have hall : r'.allItems = r.allItems.map (flipItem S) := by
    unfold Record.allItems
    rw [h.faces, List.flatMap_map, List.map_flatMap]
    refine List.flatMap_congr fun f _ => ?_
    simp [List.map_flatten]
  refine ⟨by rw [hp]; exact F.backward, by rw [he, hp]; exact F.exprsBelow, wellTyped_congr_wlp hp he F.typed,
    by unfold Record.Covered; rw [he, hp]; exact F.covered, fun f hf => ?_, ?_, fun κ p hc => ?_,
    fun κ p d hc => ?_, ?_⟩
  · obtain ⟨t, ht, hw⟩ := F.words f (by rw [← hlen]; exact hf)
    refine ⟨t, by rw [hcon, exprLegs_congr hp he]; exact ht, ?_⟩
    rw [hp, hw, hread, List.flatMap_map]
    refine List.flatMap_congr fun it hit => ?_
    have hfr : f < r.faces.length := by rw [← hlen]; exact hf
    exact (h.itemWord it (hS it (List.mem_flatMap.mpr ⟨_, by rw [List.getD_eq_getElem _ _ hfr]; exact List.getElem_mem _,
      (faceReading_mem_iff _ _).mp hit⟩))).symm
  · set φ : ℕ × Option Bool → ℕ × Option Bool := fun x => (x.1, if x.1 ∈ S then x.2.map (!·) else x.2) with hφ
    have hφφ : ∀ x, φ (φ x) = x := by
      intro x; obtain ⟨k, o⟩ := x
      by_cases hk : k ∈ S <;> simp [hφ, hk, Option.map_map, Function.comp_def]
    have e : (r.allItems.map (flipItem S)).map RItem.vacPair = (r.allItems.map RItem.vacPair).map φ := by
      rw [List.map_map, List.map_map]
      refine List.map_congr_left fun it _ => ?_
      by_cases hk : it.key ∈ S <;> simp [flipItem, hk, RItem.vacPair, hφ]
    rw [hall, e]
    exact F.keyed.map (Function.LeftInverse.injective hφφ)
  · rw [hp]; exact F.crossLt κ p ((h.crossings _).mp hc)
  · rw [hp]; exact F.readLt κ p d ((h.readouts _).mp hc)
  · refine faceCover_of_same h.same (fun s => (s.1, flipSideCode S s.1 s.2.1, s.2.2)) ?_
      (fun f => h.readingSlots (Cat := Cat) f) F.cover
    intro q _ _ κ c sd hso
    exact ⟨κ, flipSideCode S κ c, sd,
      (h.side_block (Cat := Cat) (K := K) (q := q) (κ := κ) (c := c) (off := sd.1) (rev := sd.2)).mpr hso,
      fun _ _ => rfl⟩

end Flip

end SymPlGH.Paper.Section14Record
