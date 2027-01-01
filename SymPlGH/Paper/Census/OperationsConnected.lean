module

public import SymPlGH.Paper.Census.OperationsBasic

/-!
# The four operations keep connectivity, both ways

Section 50.4. Adding a loop, a parallel edge occurrence or a pendant edge, and subdividing an edge
occurrence (a loop included), keep a code connected, and a code is connected when the result of one
of the operations is (`operationsConnected`). Each direction maps the vertices of one graph to the
other so that every edge step becomes a walk (`MultiGraph.preconnected_of_map`).
-/

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement

namespace GraphCode

private theorem step_mem {g : GraphCode} {h : g.Valid} {a b : Fin g.vertices}
    (hs : (g.toGraph h).EdgeStep a b) :
    ∃ p ∈ g.edges, (p.1 = a.val ∧ p.2 = b.val) ∨ (p.1 = b.val ∧ p.2 = a.val) :=
  (toGraph_edgeStep_iff g h a b).mp hs

private theorem reach_mem {g : GraphCode} {h : g.Valid} {a b : Fin g.vertices} {p : ℕ × ℕ}
    (hp : p ∈ g.edges) (hab : (p.1 = a.val ∧ p.2 = b.val) ∨ (p.1 = b.val ∧ p.2 = a.val)) :
    Relation.ReflTransGen (g.toGraph h).EdgeStep a b :=
  .single ((toGraph_edgeStep_iff g h a b).mpr ⟨p, hp, hab⟩)

private theorem reach_of_eq {g : GraphCode} {h : g.Valid} {a b : Fin g.vertices} (hab : a = b) :
    Relation.ReflTransGen (g.toGraph h).EdgeStep a b := hab ▸ .refl

theorem connected_iff (g : GraphCode) (hg : g.Valid) :
    Connected g ↔ Nonempty (Fin g.vertices) ∧ (g.toGraph hg).Preconnected :=
  ⟨fun ⟨_, h⟩ => h, fun h => ⟨hg, h⟩⟩

theorem addLoop_connected_iff {g : GraphCode} (hg : g.Valid) {v : ℕ} (hv : v < g.vertices) :
    Connected (addLoop g v) ↔ Connected g := by
  have h' := addLoop_valid hg hv
  rw [connected_iff _ h', connected_iff _ hg]
  refine and_congr Iff.rfl ⟨fun hpc => ?_, fun hpc => ?_⟩
  · refine MultiGraph.preconnected_of_map (G := (addLoop g v).toGraph h') (H := g.toGraph hg)
      (fun a => (a : Fin g.vertices)) ?_ (fun w => ⟨w, .refl⟩) hpc
    intro a b hs
    obtain ⟨p, hp, hab⟩ := step_mem hs
    simp only [addLoop_edges, List.mem_append, List.mem_singleton] at hp
    rcases hp with hp | rfl
    · exact reach_mem (g := g) hp hab
    · exact reach_of_eq (Fin.ext (by rcases hab with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp_all))
  · refine MultiGraph.preconnected_of_map (G := g.toGraph hg) (H := (addLoop g v).toGraph h')
      (fun a => (a : Fin (addLoop g v).vertices)) ?_ (fun w => ⟨w, .refl⟩) hpc
    intro a b hs
    obtain ⟨p, hp, hab⟩ := step_mem hs
    exact reach_mem (g := addLoop g v) (List.mem_append_left _ hp) hab

theorem addParallel_connected_iff {g : GraphCode} (hg : g.Valid) {i : ℕ}
    (hi : i < g.edges.length) : Connected (addParallel g i) ↔ Connected g := by
  have h' := addParallel_valid hg hi
  rw [connected_iff _ h', connected_iff _ hg]
  refine and_congr Iff.rfl ⟨fun hpc => ?_, fun hpc => ?_⟩
  · refine MultiGraph.preconnected_of_map (G := (addParallel g i).toGraph h') (H := g.toGraph hg)
      (fun a => (a : Fin g.vertices)) ?_ (fun w => ⟨w, .refl⟩) hpc
    intro a b hs
    obtain ⟨p, hp, hab⟩ := step_mem hs
    simp only [addParallel_edges, List.mem_append, List.mem_singleton] at hp
    rcases hp with hp | rfl
    · exact reach_mem (g := g) hp hab
    · exact reach_mem (g := g) (getD_mem g hi) hab
  · refine MultiGraph.preconnected_of_map (G := g.toGraph hg) (H := (addParallel g i).toGraph h')
      (fun a => (a : Fin (addParallel g i).vertices)) ?_ (fun w => ⟨w, .refl⟩) hpc
    intro a b hs
    obtain ⟨p, hp, hab⟩ := step_mem hs
    exact reach_mem (g := addParallel g i) (List.mem_append_left _ hp) hab

/-- The vertices of a code with one new vertex, the new one sent to `v`. -/
private def down {n : ℕ} {v : ℕ} (hv : v < n) (w : Fin (n + 1)) : Fin n :=
  if hw : w.val < n then ⟨w.val, hw⟩ else ⟨v, hv⟩

private theorem down_val_of_lt {n v : ℕ} (hv : v < n) {w : Fin (n + 1)} {k : ℕ} (hk : w.val = k)
    (h : k < n) : (down hv w).val = k := by
  subst hk; simp [down, h]

private theorem down_val_of_eq {n v : ℕ} (hv : v < n) {w : Fin (n + 1)} (hk : w.val = n) :
    (down hv w).val = v := by
  simp [down, hk]

theorem addPendant_connected_iff {g : GraphCode} (hg : g.Valid) {v : ℕ} (hv : v < g.vertices) :
    Connected (addPendant g v) ↔ Connected g := by
  have h' := addPendant_valid hg hv
  have hgm := (valid_iff_mem g).mp hg
  rw [connected_iff _ h', connected_iff _ hg]
  refine and_congr ⟨fun _ => ⟨⟨v, hv⟩⟩, fun _ => ⟨⟨v, hv.trans (Nat.lt_succ_self _)⟩⟩⟩
    ⟨fun hpc => ?_, fun hpc => ?_⟩
  · refine MultiGraph.preconnected_of_map (G := (addPendant g v).toGraph h') (H := g.toGraph hg)
      (down hv) ?_ (fun w => ⟨⟨w.val, w.isLt.trans (Nat.lt_succ_self _)⟩,
        reach_of_eq (Fin.ext (down_val_of_lt hv rfl w.isLt))⟩) hpc
    intro a b hs
    obtain ⟨p, hp, hab⟩ := step_mem hs
    simp only [addPendant_edges, List.mem_append, List.mem_singleton] at hp
    rcases hp with hp | rfl
    · have hp' := hgm p hp
      refine reach_mem (g := g) hp ?_
      rcases hab with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inl ⟨(down_val_of_lt hv h1.symm hp'.1).symm, (down_val_of_lt hv h2.symm hp'.2).symm⟩
      · exact Or.inr ⟨(down_val_of_lt hv h1.symm hp'.1).symm, (down_val_of_lt hv h2.symm hp'.2).symm⟩
    · refine reach_of_eq (Fin.ext ?_)
      rcases hab with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [down_val_of_lt hv h1.symm hv, down_val_of_eq hv h2.symm]
      · rw [down_val_of_eq hv h2.symm, down_val_of_lt hv h1.symm hv]
  · refine MultiGraph.preconnected_of_map (G := g.toGraph hg) (H := (addPendant g v).toGraph h')
      (fun a => (Fin.castSucc a : Fin (addPendant g v).vertices)) ?_ ?_ hpc
    · intro a b hs
      obtain ⟨p, hp, hab⟩ := step_mem hs
      exact reach_mem (g := addPendant g v) (List.mem_append_left _ hp) hab
    · intro w
      by_cases hw : w.val < g.vertices
      · exact ⟨⟨w.val, hw⟩, reach_of_eq (Fin.ext rfl)⟩
      · refine ⟨⟨v, hv⟩, reach_mem (g := addPendant g v) (p := (v, g.vertices))
          (List.mem_append_right _ (List.mem_singleton_self _)) (Or.inl ⟨rfl, ?_⟩)⟩
        have := w.isLt
        simp only [addPendant_vertices] at this
        simp only; omega

theorem subdivide_edges_of_eq {g : GraphCode} {i a b : ℕ} (hab : g.edges.getD i (0, 0) = (a, b)) :
    (subdivide g i).edges = g.edges.set i (a, g.vertices) ++ [(g.vertices, b)] := by
  rw [subdivide_edges, hab]

theorem subdivide_connected_iff {g : GraphCode} (hg : g.Valid) {i : ℕ} (hi : i < g.edges.length) :
    Connected (subdivide g i) ↔ Connected g := by
  have h' := subdivide_valid hg hi
  have hgm := (valid_iff_mem g).mp hg
  obtain ⟨⟨a, b⟩, habq⟩ : ∃ q, g.edges.getD i (0, 0) = q := ⟨_, rfl⟩
  have hmemi : (a, b) ∈ g.edges := habq ▸ getD_mem g hi
  have hab := hgm _ hmemi
  have hE := subdivide_edges_of_eq habq
  have hn : 0 < g.vertices := lt_of_le_of_lt (Nat.zero_le _) hab.1
  rw [connected_iff _ h', connected_iff _ hg]
  refine and_congr ⟨fun _ => ⟨⟨0, hn⟩⟩, fun _ => ⟨⟨0, hn.trans (Nat.lt_succ_self _)⟩⟩⟩
    ⟨fun hpc => ?_, fun hpc => ?_⟩
  · refine MultiGraph.preconnected_of_map (G := (subdivide g i).toGraph h') (H := g.toGraph hg)
      (down hab.1) ?_ (fun w => ⟨⟨w.val, w.isLt.trans (Nat.lt_succ_self _)⟩,
        reach_of_eq (Fin.ext (down_val_of_lt hab.1 rfl w.isLt))⟩) hpc
    intro x y hs
    obtain ⟨p, hp, hxy⟩ := step_mem hs
    rw [hE] at hp
    simp only [List.mem_append, List.mem_singleton] at hp
    rcases hp with hp | rfl
    · rcases mem_of_mem_set hp with rfl | hp
      · refine reach_of_eq (Fin.ext ?_)
        rcases hxy with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rw [down_val_of_lt hab.1 h1.symm hab.1, down_val_of_eq hab.1 h2.symm]
        · rw [down_val_of_eq hab.1 h2.symm, down_val_of_lt hab.1 h1.symm hab.1]
      · have hp' := hgm p hp
        refine reach_mem (g := g) hp ?_
        rcases hxy with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Or.inl ⟨(down_val_of_lt hab.1 h1.symm hp'.1).symm,
            (down_val_of_lt hab.1 h2.symm hp'.2).symm⟩
        · exact Or.inr ⟨(down_val_of_lt hab.1 h1.symm hp'.1).symm,
            (down_val_of_lt hab.1 h2.symm hp'.2).symm⟩
    · refine reach_mem (g := g) hmemi ?_
      rcases hxy with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inl ⟨(down_val_of_eq hab.1 h1.symm).symm, (down_val_of_lt hab.1 h2.symm hab.2).symm⟩
      · exact Or.inr ⟨(down_val_of_eq hab.1 h1.symm).symm, (down_val_of_lt hab.1 h2.symm hab.2).symm⟩
  · let c : Fin g.vertices → Fin (subdivide g i).vertices := fun x => Fin.castSucc x
    have hmid : ∀ x : Fin g.vertices, x.val = a →
        Relation.ReflTransGen ((subdivide g i).toGraph h').EdgeStep (c x)
          ⟨g.vertices, Nat.lt_succ_self _⟩ := by
      intro x hx
      refine reach_mem (g := subdivide g i) (p := (a, g.vertices)) ?_ (Or.inl ⟨hx.symm, rfl⟩)
      rw [hE]
      refine List.mem_append_left _ ?_
      have hk : i < (g.edges.set i (a, g.vertices)).length := by simpa using hi
      have := List.getElem_mem hk
      simpa using this
    have hmid' : ∀ y : Fin g.vertices, y.val = b →
        Relation.ReflTransGen ((subdivide g i).toGraph h').EdgeStep
          ⟨g.vertices, Nat.lt_succ_self _⟩ (c y) := by
      intro y hy
      refine reach_mem (g := subdivide g i) (p := (g.vertices, b)) ?_ (Or.inl ⟨rfl, hy.symm⟩)
      rw [hE]
      exact List.mem_append_right _ (List.mem_singleton_self _)
    refine MultiGraph.preconnected_of_map (G := g.toGraph hg) (H := (subdivide g i).toGraph h')
      c ?_ ?_ hpc
    · intro x y hs
      obtain ⟨p, hp, hxy⟩ := step_mem hs
      rcases mem_set_or_eq (a, g.vertices) hp with hpe | hp
      · rw [habq] at hpe
        subst hpe
        rcases hxy with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact (hmid x h1.symm).trans (hmid' y h2.symm)
        · exact MultiGraph.reach_symm ((hmid y h1.symm).trans (hmid' x h2.symm))
      · refine reach_mem (g := subdivide g i) ?_ hxy
        rw [hE]
        exact List.mem_append_left _ hp
    · intro w
      by_cases hw : w.val < g.vertices
      · exact ⟨⟨w.val, hw⟩, reach_of_eq (Fin.ext rfl)⟩
      · refine ⟨⟨a, hab.1⟩, ?_⟩
        have hw' : w = ⟨g.vertices, Nat.lt_succ_self _⟩ := by
          have := w.isLt
          simp only [subdivide_vertices] at this
          exact Fin.ext (by simp only; omega)
        rw [hw']
        exact hmid _ rfl

end GraphCode

open GraphCode


/-- **The operations keep connectivity, both ways** (Section 50.4). -/
theorem operationsConnected : OperationsConnectedStatement := by
  intro g o hg ho
  cases o with
  | loop v => exact addLoop_connected_iff hg ho
  | parallel i => exact addParallel_connected_iff hg ho
  | pendant v => exact addPendant_connected_iff hg ho
  | subdivide i => exact subdivide_connected_iff hg ho

end SymPlGH.Paper.Census
