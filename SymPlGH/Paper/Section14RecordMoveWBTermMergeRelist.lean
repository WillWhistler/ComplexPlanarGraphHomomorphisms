module

public import SymPlGH.Paper.Section14OpenUnmarkedCleanSteps
public import SymPlGH.Paper.Section14RecordMoveWBClearRotate

/-!
# A face of the state listed from another dart (proof of Theorem 14.10)

Listing a white face of a state from another dart (`WRec.rotate`) exchanges the two blocks of its reading and reads
the region map through the exchange; a face of a record that matches the face matches it so listed
(`FaceMatch.wrotate`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner
open SymPlGH.Decision.Even.Open hiding stackOn StripStack

theorem itemLegs_length_of_legs : ∀ {T : List SymPlGH.Decision.Even.Open.Item}, (∀ x ∈ T, ∃ n, x = Sum.inl n) →
    (itemLegs T).length = T.length
  | [], _ => rfl
  | x :: T, h => by
      obtain ⟨n, rfl⟩ := h x List.mem_cons_self
      have ih := itemLegs_length_of_legs (T := T) fun y hy => h y (List.mem_cons_of_mem _ hy)
      simp only [itemLegs, List.filterMap_cons, Sum.getLeft?_inl, List.length_cons] at ih ⊢
      rw [ih]

/-- **A face of a record matching a white face of the state matches it listed from another dart.** -/
theorem FaceMatch.wrotate {K : RecordKit} {r : Record} {nm : Naming} {Dt : Type} {m : ℕ} {e : Dt ≃ Fin m}
    {ltr : ℕ → Letter} {f : List ℕ × List (List RItem) × ℕ} (dc : Deco Dt) (w : WRec Dt) (k : ℕ)
    (h : FaceMatch K r nm e dc.entry ltr f w.ds w.R (dc.reading w.ds)) :
    FaceMatch K r nm e dc.entry ltr f (w.rotate dc k).ds (w.rotate dc k).R (dc.reading (w.rotate dc k).ds) := by
  obtain ⟨hent, j, t, hds, hrd, hR⟩ := h
  obtain ⟨e₁, e₂⟩ := w.reading_rotate dc k
  set H := dc.headBlock (w.ds.take k) (w.ds.drop k)
  set T := dc.tailBlock (w.ds.take k) (w.ds.drop k)
  set Lr := readingLegs r.program nm (Record.faceReading f)
  obtain ⟨j', hj'⟩ := w.rotate_ds_eq dc k
  -- the reading consists of legs
  have hHT : H ++ T = (Lr.map Sum.inl).rotate t := by rw [← e₁, hrd]
  have hlen : (H ++ T).length = Lr.length := by rw [hHT]; simp
  have hTi : (itemLegs T).length = T.length := itemLegs_length_of_legs fun x hx => by
    have : x ∈ (Lr.map Sum.inl).rotate t := hHT ▸ List.mem_append_right _ hx
    obtain ⟨n, -, rfl⟩ := List.mem_map.mp (List.mem_rotate.mp this)
    exact ⟨n, rfl⟩
  refine ⟨hent, j + j', t + H.length, by rw [hj', hds, List.rotate_rotate], ?_, fun l hl => ?_⟩
  · rw [e₂, rotate_add_eq, ← hHT]
    rw [List.rotate_append_length_eq]
  · have hll : l.length = Lr.length := by
      have := (List.Forall₂.length_eq hl).symm; simpa using this
    show w.R ((l.rotate (t + H.length)).drop (itemLegs T).length ++
      (l.rotate (t + H.length)).take (itemLegs T).length) = _
    have hTl : (itemLegs T).length ≤ (l.rotate (t + H.length)).length := by
      rw [List.length_rotate, hll, hTi, ← hlen]; simp
    rw [← List.rotate_eq_drop_append_take hTl, List.rotate_rotate,
      show t + H.length + (itemLegs T).length = t + l.length by
        rw [hTi, hll, ← hlen, List.length_append]; omega]
    rw [show t + l.length = t + l.length * 1 by ring, ← List.rotate_mod, Nat.add_mul_mod_self_left,
      List.rotate_mod]
    exact hR l hl

end SymPlGH.Paper.Section14Record
