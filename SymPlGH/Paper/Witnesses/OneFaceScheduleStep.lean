module

public import SymPlGH.Paper.Witnesses.OneFaceScheduleDelete

/-!
# One step of the dual tree

Faces of a rotation system carry names, equal exactly for darts on one face.
After deleting a set `S` of edges, suppose the graph is connected, of genus
zero when an edge is left, that two darts lie on one face exactly when their
original faces agree or both lie in a list `M` of merged faces, and that every
read vertex keeping a dart has a dart whose original face is merged. Delete
one more edge, along a dart `p` whose original face is merged and whose
reverse has an original face outside `M`, and read both ends of `p`. The same
then holds for the larger set, with the face of the reverse of `p` added to the
merged faces (Section 48).
-/

@[expose] public section

namespace SymPlGH.Paper.Witnesses

open Equiv PlanarHom PlanarHom.MultiGraph PlanarHom.MultiGraph.Kasteleyn
  PlanarHom.PlanarityLRRealization

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]

omit [Fintype V] in
/-- **A connected multigraph with an edge has a dart at every vertex.** -/
theorem exists_dart_of_connected {E : Type} [Fintype E] (G : PlanarHom.MultiGraph V E)
    (hconn : ∀ u v, G.componentSetoid Finset.univ u v) (e : E) (v : V) :
    ∃ a : Dart E, (G.dartPair a).1 = v := by
  let P : V → Prop := fun u => ∃ a : Dart E, (G.dartPair a).1 = u
  have key : ∀ x y, G.componentSetoid Finset.univ x y → x = y ∨ (P x ∧ P y) := by
    intro x y h
    induction h with
    | rel x y h =>
      obtain ⟨f, -, rfl, rfl⟩ := h
      exact Or.inr ⟨⟨(f, true), rfl⟩, ⟨(f, false), rfl⟩⟩
    | refl => exact Or.inl rfl
    | symm x y _ ih => rcases ih with h | ⟨h1, h2⟩
                       · exact Or.inl h.symm
                       · exact Or.inr ⟨h2, h1⟩
    | trans x y z _ _ ih₁ ih₂ =>
      rcases ih₁ with rfl | ⟨h1, h2⟩
      · exact ih₂
      rcases ih₂ with rfl | ⟨-, h3⟩
      · exact Or.inr ⟨h1, h2⟩
      · exact Or.inr ⟨h1, h3⟩
  rcases key v (G.src e) (hconn _ _) with h | ⟨h, -⟩
  · exact ⟨(e, true), h.symm⟩
  · exact h

variable {G : PlanarHom.MultiGraph V E} (R : RotationRows G) (N : Dart E → ℕ)

/-- **The invariant of the dual-tree schedule** after deleting `S`, with merged
faces `M` and read vertices `rd`. -/
structure ScheduleInvariant (S : Finset E) (M : List ℕ) (rd : V → Prop) : Prop where
  conn : ∀ u v, (deleteEdges G S).componentSetoid Finset.univ u v
  face : ∀ a b : Dart {f : E // f ∉ S}, (deleteRows R S).faceOf a = (deleteRows R S).faceOf b ↔
    N (liftSet a) = N (liftSet b) ∨ (N (liftSet a) ∈ M ∧ N (liftSet b) ∈ M)
  genus : 0 < Fintype.card {f : E // f ∉ S} →
    Fintype.card V + Fintype.card (deleteRows R S).Face = Fintype.card {f : E // f ∉ S} + 2
  corner : ∀ v, rd v → (∃ a : Dart {f : E // f ∉ S}, (G.dartPair (liftSet a)).1 = v) →
    ∃ a : Dart {f : E // f ∉ S}, (G.dartPair (liftSet a)).1 = v ∧ N (liftSet a) ∈ M

variable {R N}

/-- The invariant before any deletion. -/
theorem scheduleInvariant_empty (hN : ∀ a b, N a = N b ↔ R.faceOf a = R.faceOf b) (r : ℕ)
    (hconn : ∀ u v, G.componentSetoid Finset.univ u v)
    (hgenus : 0 < Fintype.card E → Fintype.card V + Fintype.card R.Face = Fintype.card E + 2) :
    ScheduleInvariant R N ∅ [r] (fun _ => False) where
  conn u v := ((deleteRowsEmpty R).componentSetoid_iff u v).mpr (hconn u v)
  face a b := by
    obtain ⟨a', rfl⟩ := (deleteRowsEmpty R).dartMap.surjective a
    obtain ⟨b', rfl⟩ := (deleteRowsEmpty R).dartMap.surjective b
    rw [(deleteRowsEmpty R).faceOf_dartMap_iff, deleteRowsEmpty_lift, deleteRowsEmpty_lift, ← hN]
    simp only [List.mem_singleton]
    constructor
    · exact Or.inl
    · rintro (h | ⟨h1, h2⟩)
      · exact h
      · rw [h1, h2]
  genus h := by
    rw [(deleteRowsEmpty R).card_face, (deleteRowsEmpty R).card_edges]
    rw [(deleteRowsEmpty R).card_edges] at h
    exact hgenus h
  corner _ h := h.elim

/-- **One step of the schedule** (Section 48). -/
theorem ScheduleInvariant.step (_hN : ∀ a b, N a = N b ↔ R.faceOf a = R.faceOf b)
    {S : Finset E} {M : List ℕ} {rd : V → Prop} (hI : ScheduleInvariant R N S M rd)
    (p : Dart E) (hpS : p.1 ∉ S) (hpM : N p ∈ M) (hrM : N (reversePerm E p) ∉ M) :
    ScheduleInvariant R N (insert p.1 S) (M ++ [N (reversePerm E p)])
      (fun v => rd v ∨ v = (G.dartPair p).1 ∨ v = (G.dartPair p).2) := by
  set e := p.1 with he_def
  set f := N (reversePerm E p) with hf_def
  let e' : {g : E // g ∉ S} := ⟨e, hpS⟩
  let G0 := deleteEdges G S
  let R0 := deleteRows R S
  let p0 : Dart {g : E // g ∉ S} := (e', p.2)
  have hp0 : liftSet p0 = p := rfl
  have hr0 : liftSet (reversePerm _ p0) = reversePerm E p := rfl
  -- the faces of the two sides of `e` in the current map
  have hcls : ∀ y : Dart {g : E // g ∉ S},
      (R0.faceOf y = R0.faceOf p0 ∨ R0.faceOf y = R0.faceOf (reversePerm _ p0)) ↔
        (N (liftSet y) ∈ M ∨ N (liftSet y) = f) := by
    intro y
    rw [hI.face, hI.face, hp0, hr0]
    constructor
    · rintro ((h | ⟨h, -⟩) | (h | ⟨-, h⟩))
      · exact Or.inl (h ▸ hpM)
      · exact Or.inl h
      · exact Or.inr h
      · exact absurd h hrM
    · rintro (h | h)
      · exact Or.inl (Or.inr ⟨h, hpM⟩)
      · exact Or.inr (Or.inl h)
  have hpair : ((e', true) = p0 ∧ (e', false) = reversePerm _ p0) ∨
      ((e', true) = reversePerm _ p0 ∧ (e', false) = p0) := by
    rcases hb : p.2 with _ | _
    · right; simp [p0, hb, reversePerm]
    · left; simp [p0, hb, reversePerm]
  have hcls' : ∀ y : Dart {g : E // g ∉ S},
      (R0.faceOf y = R0.faceOf (e', true) ∨ R0.faceOf y = R0.faceOf (e', false)) ↔
        (N (liftSet y) ∈ M ∨ N (liftSet y) = f) := by
    intro y
    rw [← hcls]
    rcases hpair with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h1, h2]
    · rw [h1, h2, or_comm]
  have hface : R0.faceOf (e', true) ≠ R0.faceOf (e', false) := by
    intro h
    have h1 := (hcls' (e', true)).mp (Or.inl rfl)
    have h2 := (hcls' (e', false)).mp (Or.inr rfl)
    have hne : R0.faceOf p0 ≠ R0.faceOf (reversePerm _ p0) := by
      intro h'
      have := (hI.face _ _).mp h'
      rw [hp0, hr0] at this
      rcases this with h | ⟨-, h⟩
      · exact hrM (show N (reversePerm E p) ∈ M from h ▸ hpM)
      · exact hrM h
    rcases hpair with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h1, h2] at h; exact hne h
    · rw [h1, h2] at h; exact hne h.symm
  obtain ⟨-, -, hconn1, hface1, hkeep1⟩ := edge_deletion_merges_faces G0 R0 e' hface
  let I := deleteRowsInsert R S hpS
  let R1 := deleteRotation R0 e'
  -- a dart of the larger deletion at one end of `e`
  have hend : ∀ (s : Bool) (v : V), (G0.dartPair (e', s)).1 = v →
      (∃ a : Dart {g : {g : E // g ∉ S} // g ≠ e'}, (G0.dartPair (liftDart a)).1 = v) →
      ∃ a : Dart {g : {g : E // g ∉ S} // g ≠ e'}, (G0.dartPair (liftDart a)).1 = v ∧
        N (liftSet (liftDart a)) ∈ M ++ [f] := by
    intro s v hv hex
    subst hv
    obtain ⟨a, ha, hfa⟩ := hkeep1 s hex
    refine ⟨a, ha, ?_⟩
    rw [List.mem_append, List.mem_singleton]
    exact (hcls' _).mp hfa
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro u v
    exact (I.componentSetoid_iff u v).mpr (hconn1 u v (hI.conn u v))
  · intro a b
    obtain ⟨a', rfl⟩ := I.dartMap.surjective a
    obtain ⟨b', rfl⟩ := I.dartMap.surjective b
    rw [I.faceOf_dartMap_iff, hface1, hcls', hcls', hI.face, deleteRowsInsert_lift,
        deleteRowsInsert_lift]
    simp only [List.mem_append, List.mem_singleton]
    constructor
    · rintro ((h | ⟨h1, h2⟩) | ⟨h1, h2⟩)
      · exact Or.inl h
      · exact Or.inr ⟨Or.inl h1, Or.inl h2⟩
      · exact Or.inr ⟨h1, h2⟩
    · rintro (h | ⟨h1, h2⟩)
      · exact Or.inl (Or.inl h)
      · exact Or.inr ⟨h1, h2⟩
  · intro hpos
    rw [I.card_face, I.card_edges]
    rw [I.card_edges] at hpos
    obtain ⟨g⟩ := Fintype.card_pos_iff.mp hpos
    have hconnR1 : ∀ u v, (deleteEdge G0 e').componentSetoid Finset.univ u v :=
      fun u v => hconn1 u v (hI.conn u v)
    obtain ⟨a, ha⟩ := exists_dart_of_connected _ hconnR1 g (G0.dartPair (e', true)).1
    have hkeep : ∃ a : Dart {g : {g : E // g ∉ S} // g ≠ e'},
        (G0.dartPair (liftDart a)).1 = (G0.dartPair (e', true)).1 :=
      ⟨a, by rw [← dartPair_deleteEdge]; exact ha⟩
    have hpos0 : 0 < Fintype.card {g : E // g ∉ S} := Fintype.card_pos_iff.mpr ⟨e'⟩
    exact deleteEdge_genusZero R0 e' hface hkeep (hI.genus hpos0)
  · intro v hv hex
    -- transport the dart to the deletion of `e` from the current graph
    have hex' : ∃ a : Dart {g : {g : E // g ∉ S} // g ≠ e'}, (G0.dartPair (liftDart a)).1 = v := by
      obtain ⟨a, ha⟩ := hex
      obtain ⟨a', rfl⟩ := I.dartMap.surjective a
      exact ⟨a', ha⟩
    suffices h : ∃ a : Dart {g : {g : E // g ∉ S} // g ≠ e'}, (G0.dartPair (liftDart a)).1 = v ∧
        N (liftSet (liftDart a)) ∈ M ++ [f] by
      obtain ⟨a, ha, hN'⟩ := h
      exact ⟨I.dartMap a, ha, hN'⟩
    rcases hv with hv | hv | hv
    · obtain ⟨a1, ha1⟩ := id hex'
      obtain ⟨a0, ha0, hM0⟩ := hI.corner v hv ⟨liftDart a1, ha1⟩
      by_cases h0 : a0.1 = e'
      · refine hend a0.2 v ?_ hex'
        rw [← ha0]
        obtain ⟨g, b⟩ := a0
        simp only at h0
        subst h0
        rfl
      · refine ⟨(⟨a0.1, h0⟩, a0.2), ha0, ?_⟩
        rw [List.mem_append]
        exact Or.inl hM0
    · exact hend p.2 v hv.symm hex'
    · refine hend (!p.2) v ?_ hex'
      rw [hv]
      change (G.dartPair (reversePerm E p)).1 = (G.dartPair p).2
      exact dartPair_reverse_fst p

end SymPlGH.Paper.Witnesses
