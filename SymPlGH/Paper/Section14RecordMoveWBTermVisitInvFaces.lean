module

public import SymPlGH.Paper.Section14RecordMoveWBTermVisitInvKeyed

/-!
# The unshaded bigon on records: the faces and stretches after the visit (Theorem 14.10, `The diagram`)

The stretches after the visit are keyed by the same darts, on edges of shaded faces; the stretch items of an edge are
those of `WBVisitKeys.stretchItemsAfter` (`visitBase_stretchItems`), so every entry after the visit starts with the
stretch items of its edge (`visitBase_entriesStart`); the faces keep their darts, one entry for each.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item

namespace WBVisitKeys

variable {r : Record} {V : WBVisitKeys}

theorem lookup_map_stretchAfter (e : ℕ) : ∀ l : List (ℕ × List (Bool × RTree)),
    (l.map (V.stretchAfter r)).lookup e = (l.lookup e).map fun x => (V.stretchAfter r (e, x)).2
  | [] => rfl
  | s :: l => by
    have h1 := V.stretchAfter_fst r s
    obtain ⟨k, x⟩ := s
    simp only [List.map_cons, List.lookup]
    rw [show (V.stretchAfter r (k, x)) = ((V.stretchAfter r (k, x)).1, (V.stretchAfter r (k, x)).2) from rfl]
    simp only [List.lookup, h1]
    split
    · next hk =>
      simp only [beq_iff_eq] at hk
      subst hk
      rfl
    · exact lookup_map_stretchAfter e l

/-- **The stretch items after the visit.** -/
theorem visitBase_stretchItems (e : ℕ) : (V.visitBase r).stretchItems e = V.stretchItemsAfter r e := by
  unfold Record.stretchItems stretchItemsAfter
  simp only [visitBase_stretches, lookup_map_stretchAfter]
  split
  · next he =>
    unfold stretch
    cases r.stretches.lookup e with
    | none => rfl
    | some x =>
      simp only [Option.map_some, Option.getD_some]
      unfold stretchAfter
      rw [if_pos he]
      simp only
      induction x using List.reverseRecOn with
      | nil => rfl
      | append_singleton l a ih =>
        simp only [List.mapIdx_append, List.flatMap_append, ih, List.flatten_append, List.mapIdx_singleton]
        simp [RTree.ritems]
  · next he =>
    unfold Record.stretchItems
    cases r.stretches.lookup e with
    | none => rfl
    | some x =>
      simp only [Option.map_some, Option.getD_some]
      unfold stretchAfter
      rw [if_neg he]

theorem stretchItems_eq_of_stretches {s s' : Record} (h : s'.stretches = s.stretches) :
    s'.stretchItems = s.stretchItems := by
  funext e; unfold Record.stretchItems; rw [h]

theorem flatMap_fst_eq {α β : Type} : ∀ l : List (List α × β), l.flatMap Prod.fst = (l.map Prod.fst).flatten
  | [] => rfl
  | a :: l => by simp only [List.flatMap_cons, List.map_cons, List.flatten_cons, flatMap_fst_eq l]

theorem mem_zip_map_of {α β γ : Type} {l : List α} {T : List β} (g : β → γ) (p : β → α) (hT : T.map p = l)
    {a : α × γ} (h : a ∈ l.zip (T.map g)) : ∃ t ∈ T, a = (p t, g t) := by
  subst hT
  induction T with
  | nil => simp at h
  | cons t T ih =>
    simp only [List.map_cons, List.zip_cons_cons, List.mem_cons] at h
    rcases h with rfl | h
    · exact ⟨t, List.mem_cons_self, rfl⟩
    · obtain ⟨t', ht', rfl⟩ := ih h
      exact ⟨t', List.mem_cons_of_mem _ ht', rfl⟩

theorem triples_length (f : List ℕ × List (List RItem) × ℕ) (h : f.2.1.length = f.1.length) :
    (faceTriples f).length = f.1.length := by
  simp [faceTriples, h]

theorem faceAfter_length (f : List ℕ × List (List RItem) × ℕ) (h : f.2.1.length = f.1.length) :
    (V.faceAfter r f).2.1.length = (V.faceAfter r f).1.length := by
  rw [faceAfter_entries, List.length_map, triples_length f h]; rfl

theorem mem_shape {K : RecordKit} {Kt : OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}
    (ops : KitFormOps K Kt letters bank Gen) {f' : List ℕ × List (List RItem) × ℕ} (h : f' ∈ (V.visitRecord r ops).faces) :
    ∃ f ∈ r.faces, f'.1 = f.1 ∧ f'.2.1 = (V.faceAfter r f).2.1 := by
  have := List.mem_map_of_mem (f := fun f : List ℕ × List (List RItem) × ℕ => (f.1, f.2.1)) h
  rw [V.visitRecord_shape r ops, List.map_map] at this
  obtain ⟨f, hf, e⟩ := List.mem_map.mp this
  simp only [Function.comp_apply, Prod.mk.injEq] at e
  exact ⟨f, hf, e.1.symm.trans rfl, e.2.symm⟩

variable {K : RecordKit} {Kt : OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}

/-- **Every entry after the visit starts with the stretch items of its edge.** -/
theorem visitRecord_entriesStart (ops : KitFormOps K Kt letters bank Gen)
    (hlen : ∀ f ∈ r.faces, f.2.1.length = f.1.length) : (V.visitRecord r ops).EntriesStart := by
  intro f' hf' a ha
  obtain ⟨f, hf, e₁, e₂⟩ := mem_shape ops hf'
  rw [e₁, e₂, faceAfter_entries] at ha
  have hl : f.1.length = (f.1.rotate (f.1.length - 1)).length := by simp
  have hT : (faceTriples f).map (fun a : (ℕ × ℕ) × List RItem => a.1.1) = f.1 :=
    map_zip_zip_fst f.1 (f.1.rotate (f.1.length - 1)) f.2.1 hl (hlen f hf).symm
  obtain ⟨t, -, ht⟩ := mem_zip_map_of (T := faceTriples f) (fun a : (ℕ × ℕ) × List RItem => V.entry r a.1.1 a.1.2 a.2)
    (fun a : (ℕ × ℕ) × List RItem => a.1.1) hT ha
  subst ht
  rw [stretchItems_eq_of_stretches (V.shapeKept_visitRecord r ops).stretches, visitBase_stretchItems]
  have hg : (V.visitRecord r ops).graph.right.getD t.1.1 0 = r.graph.R t.1.1 := by
    rw [V.visitRecord_graph r ops]; rfl
  rw [hg]
  exact ⟨V.sectorX r (r.graph.R t.1.2) ++
    ((t.2.drop (r.stretchItems (r.graph.R t.1.1)).length).filter (fun it => it.key != V.kQ)) ++
      V.sectorY r (r.graph.R t.1.2), by unfold entry; simp only [List.append_assoc]⟩

/-- **The faces after the visit keep their darts, one entry for each.** -/
theorem visitRecord_facesNodup (ops : KitFormOps K Kt letters bank Gen)
    (h : (r.faces.flatMap Prod.fst).Nodup ∧ (∀ f ∈ r.faces, ∀ i ∈ f.1, i < r.graph.count) ∧
      ∀ f ∈ r.faces, f.2.1.length = f.1.length) :
    ((V.visitRecord r ops).faces.flatMap Prod.fst).Nodup ∧
      (∀ f ∈ (V.visitRecord r ops).faces, ∀ i ∈ f.1, i < (V.visitRecord r ops).graph.count) ∧
      ∀ f ∈ (V.visitRecord r ops).faces, f.2.1.length = f.1.length := by
  have hd : (V.visitRecord r ops).faces.flatMap Prod.fst = r.faces.flatMap Prod.fst := by
    have e := congrArg (List.map Prod.fst) (V.visitRecord_shape r ops)
    simp only [List.map_map] at e
    rw [flatMap_fst_eq, flatMap_fst_eq]
    congr 1
  refine ⟨by rw [hd]; exact h.1, fun f' hf' i hi => ?_, fun f' hf' => ?_⟩
  · obtain ⟨f, hf, e₁, -⟩ := mem_shape ops hf'
    rw [V.visitRecord_graph r ops]
    exact h.2.1 f hf i (e₁ ▸ hi)
  · obtain ⟨f, hf, e₁, e₂⟩ := mem_shape ops hf'
    rw [e₁, e₂]
    exact V.faceAfter_length (r := r) f (h.2.2 f hf)

theorem visitRecord_stretchesKeyed (ops : KitFormOps K Kt letters bank Gen)
    (h : (r.stretches.map Prod.fst).Nodup ∧ ∀ s ∈ r.stretches, s.1 < r.graph.count) :
    ((V.visitRecord r ops).stretches.map Prod.fst).Nodup ∧
      ∀ s ∈ (V.visitRecord r ops).stretches, s.1 < (V.visitRecord r ops).graph.count := by
  rw [V.visitRecord_stretches r ops, V.visitRecord_graph r ops]
  have e := V.visitBase_stretches_fst r
  simp only [visitBase_stretches] at e
  refine ⟨by rw [e]; exact h.1, fun s hs => ?_⟩
  obtain ⟨s₀, hs₀, rfl⟩ := List.mem_map.mp hs
  rw [V.stretchAfter_fst r s₀]
  exact h.2 s₀ hs₀

theorem visitRecord_stretchesShaded (ops : KitFormOps K Kt letters bank Gen)
    (h : ∀ s ∈ r.stretches, r.graph.shaded.getD s.1 false = true) :
    ∀ s ∈ (V.visitRecord r ops).stretches, (V.visitRecord r ops).graph.shaded.getD s.1 false = true := by
  rw [V.visitRecord_stretches r ops, V.visitRecord_graph r ops]
  intro s hs
  obtain ⟨s₀, hs₀, rfl⟩ := List.mem_map.mp hs
  rw [V.stretchAfter_fst r s₀]
  exact h s₀ hs₀

end WBVisitKeys

end SymPlGH.Paper.Section14Record
