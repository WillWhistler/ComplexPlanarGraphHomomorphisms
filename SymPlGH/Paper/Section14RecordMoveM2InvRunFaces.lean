module

public import SymPlGH.Paper.Section14RecordMoveM2InvRunExprs

/-!
# The faces and the stretches after the contraction (Lemma 14.8 on records, proof of Lemma 14.23)

The faces after the move keep their surviving darts, renumbered by rank, one entry for each (`m2Core_faces`); the
stretches are those of the surviving darts, renumbered by rank (`m2Core_stretches`). So the darts of the faces stay
distinct and in range, with one entry each (`m2Core_facesNodup`), the stretches stay keyed (`m2Core_stretchesKeyed`),
and the contents stay free (`m2Core_contentsFree`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner

variable {K : RecordKit} {r r' : Record} {d : ℕ}

/-- **The faces after the contraction**: the surviving darts of each face, renumbered, with an entry for each; the
face of `ra` with the last cup of the chain on its content. -/
theorem m2Core_faces (h : m2Core r d = some r') : ∃ E : (List ℕ × List (List RItem) × ℕ) → ℕ → List RItem,
    r'.faces = r.faces.map fun f =>
      ((f.1.filter (r.graph.m2Keep (r.m2z d))).map (rankBelow (r.graph.m2Keep (r.m2z d))),
        (f.1.filter (r.graph.m2Keep (r.m2z d))).map (E f),
        if r.m2Ra d ∈ f.1 then cupChainTop (r.m2Pn d) f.2.2 r.exprs.length else f.2.2) := by
  unfold m2Core at h
  simp only [Option.some.injEq] at h
  subst h
  exact ⟨_, rfl⟩

/-- **The stretches after the contraction.** -/
theorem m2Core_stretches (h : m2Core r d = some r') :
    r'.stretches = ((List.range r.graph.count).filter fun i => r.graph.m2Keep (r.m2z d) i && r.graph.shadedAt i).map fun i =>
      (rankBelow (r.graph.m2Keep (r.m2z d)) i,
        r.stretchOf i ++ if i = r.graph.R (r.m2Ra d) then r.m2Fz d else []) := by
  unfold m2Core at h
  simp only [Option.some.injEq] at h
  subst h
  rfl

/-- **The dart code after the contraction.** -/
theorem m2Core_graph (h : m2Core r d = some r') : r'.graph = r.graph.m2Code (r.m2z d) := by
  unfold m2Core at h
  simp only [Option.some.injEq] at h
  subst h
  rfl

theorem m2Code_count_eq (c : DartCode) (z : ℕ) :
    (c.m2Code z).count = ((List.range c.count).filter (c.m2Keep z)).length := rfl

/-! ## Distinct darts -/

theorem nodup_map_rank (keep : ℕ → Bool) (l : List ℕ) (h : l.Nodup) : ((l.filter keep).map (rankBelow keep)).Nodup := by
  refine (h.filter _).map_on fun x hx y hy hxy => ?_
  exact rankBelow_injective keep (List.mem_filter.mp hx).2 (List.mem_filter.mp hy).2 hxy

theorem nodup_flatMap_rank {F : Type} (keep : ℕ → Bool) (faces : List F) (ds : F → List ℕ)
    (h : (faces.flatMap ds).Nodup) : (faces.flatMap fun f => ((ds f).filter keep).map (rankBelow keep)).Nodup := by
  have e : (faces.flatMap fun f => ((ds f).filter keep).map (rankBelow keep)) =
      ((faces.flatMap ds).filter keep).map (rankBelow keep) := by
    simp [List.filter_flatMap, List.map_flatMap]
  rw [e]; exact nodup_map_rank keep _ h

/-- **The darts of the faces after the contraction are distinct and in range, with one entry each.** -/
theorem m2Core_facesNodup (h : m2Core r d = some r') (hI : RunInvCore K r) :
    (r'.faces.flatMap Prod.fst).Nodup ∧ (∀ f ∈ r'.faces, ∀ i ∈ f.1, i < r'.graph.count) ∧
      ∀ f ∈ r'.faces, f.2.1.length = f.1.length := by
  obtain ⟨E, hE⟩ := m2Core_faces h
  obtain ⟨h1, h2, -⟩ := hI.facesNodup
  rw [hE]
  refine ⟨?_, ?_, ?_⟩
  · rw [List.flatMap_map]
    exact nodup_flatMap_rank _ r.faces Prod.fst h1
  · intro f hf i hi
    simp only [List.mem_map] at hf
    obtain ⟨f₀, hf₀, rfl⟩ := hf
    simp only [List.mem_map, List.mem_filter] at hi
    obtain ⟨j, ⟨hj, hk⟩, rfl⟩ := hi
    rw [m2Core_graph h, m2Code_count_eq]
    exact rankBelow_lt _ (h2 f₀ hf₀ j hj) hk
  · intro f hf
    simp only [List.mem_map] at hf
    obtain ⟨f₀, hf₀, rfl⟩ := hf
    simp

/-- **The stretches after the contraction are keyed by distinct darts in range.** -/
theorem m2Core_stretchesKeyed (h : m2Core r d = some r') : (r'.stretches.map Prod.fst).Nodup ∧ ∀ s ∈ r'.stretches, s.1 < r'.graph.count := by
  rw [m2Core_stretches h]
  refine ⟨?_, ?_⟩
  · rw [List.map_map]
    refine ((List.nodup_range).filter _).map_on fun x hx y hy hxy => ?_
    have hx' := (List.mem_filter.mp hx).2
    have hy' := (List.mem_filter.mp hy).2
    simp only [Bool.and_eq_true] at hx' hy'
    exact rankBelow_injective _ hx'.1 hy'.1 hxy
  · intro s hs
    simp only [List.mem_map, List.mem_filter, List.mem_range, Bool.and_eq_true] at hs
    obtain ⟨i, ⟨hi, hk, -⟩, rfl⟩ := hs
    rw [m2Core_graph h, m2Code_count_eq]
    exact rankBelow_lt _ hi hk

/-- **The stretches after the contraction lie on the edges of shaded faces.** -/
theorem m2Core_stretchesShaded (h : m2Core r d = some r') :
    ∀ s ∈ r'.stretches, r'.graph.shaded.getD s.1 false = true := by
  rw [m2Core_stretches h]
  intro s hs
  simp only [List.mem_map, List.mem_filter, List.mem_range, Bool.and_eq_true] at hs
  obtain ⟨i, ⟨hi, hk, hsh⟩, rfl⟩ := hs
  rw [m2Core_graph h]
  show (((List.range r.graph.count).filter (r.graph.m2Keep (r.m2z d))).map fun i => r.graph.shaded.getD i false).getD
    (rankBelow (r.graph.m2Keep (r.m2z d)) i) false = true
  rw [getD_restrict_map _ _ _ _ hi hk]
  exact hsh

/-! ## The contents -/

/-- At most one face of a record with distinct darts contains a dart. -/
theorem filter_mem_length_le {F : Type} (faces : List F) (ds : F → List ℕ) (x : ℕ) (h : (faces.flatMap ds).Nodup) :
    (faces.filter fun f => decide (x ∈ ds f)).length ≤ 1 := by
  induction faces with
  | nil => simp
  | cons f fs ih =>
    simp only [List.flatMap_cons, List.nodup_append] at h
    simp only [List.filter_cons]
    split
    · rename_i hx
      simp only [decide_eq_true_eq] at hx
      have : (fs.filter fun f => decide (x ∈ ds f)) = [] := by
        refine List.filter_eq_nil_iff.mpr fun g hg hxg => ?_
        simp only [decide_eq_true_eq] at hxg
        exact h.2.2 x hx x (List.mem_flatMap.mpr ⟨g, hg, hxg⟩) rfl
      simp [this]
    · exact ih h.2.1

variable (hI : RunInvCore K r) (h : m2Core r d = some r') (hface : ∃ f ∈ r.faces, r.m2Ra d ∈ f.1)
  (hform : ∃ fm ∈ r.forms, fm.node = (r.m2CupFace d).2.2)

include hI h hface hform in
/-- **The contents of the faces after the contraction are free.** -/
theorem m2Core_contentsFree : r'.ContentsFree := by
  obtain ⟨hc, hcf⟩ := m2_content_facts hI hface
  obtain ⟨hm, hmf, hmc⟩ := m2_map_facts hI hface hform
  obtain ⟨hc0, hra0⟩ := m2CupFace_mem hface
  have hcont : ∀ f ∈ r.faces, f.2.2 < r.exprs.length := fun f hf => by
    obtain ⟨its, hl⟩ := hI.contentLegs f hf
    exact lt_of_exprLegs_some hl
  have hone := filter_mem_length_le r.faces Prod.fst (r.m2Ra d) hI.facesNodup.1
  have hrefs := m2Core_exprs h
  have hmap := m2Core_contents h
  suffices H : (r'.faces.map fun f => f.2.2).Nodup ∧
      ∀ x ∈ r'.faces.map (fun f => f.2.2), x ∉ r'.exprs.flatMap ENode.refs from
    ⟨H.1, fun f hf => H.2 _ (List.mem_map_of_mem hf)⟩
  rw [hmap, hrefs, List.flatMap_append, List.flatMap_append]
  by_cases hpn : r.m2Pn d = []
  · have e : (r.faces.map fun f => if r.m2Ra d ∈ f.1 then cupChainTop (r.m2Pn d) f.2.2 r.exprs.length
        else f.2.2) = r.faces.map fun f => f.2.2 := by
      refine List.map_congr_left fun f _ => ?_
      split <;> simp [cupChainTop, hpn]
    rw [e]
    simp only [hpn, cupChain, List.flatMap_nil, List.append_nil]
    refine ⟨hI.contentsFree.1, fun x hx => ?_⟩
    rw [List.mem_map] at hx
    obtain ⟨f, hf, rfl⟩ := hx
    exact hI.contentsFree.2 f hf
  · have hL : 0 < (r.m2Pn d).length := List.length_pos_iff.mpr hpn
    have e : (r.faces.map fun f => if r.m2Ra d ∈ f.1 then cupChainTop (r.m2Pn d) f.2.2 r.exprs.length
        else f.2.2) = r.faces.map fun f => if decide (r.m2Ra d ∈ f.1) then r.exprs.length + (r.m2Pn d).length - 1
          else f.2.2 := by
      refine List.map_congr_left fun f _ => ?_
      by_cases hra : r.m2Ra d ∈ f.1
      · simp [hra, cupChainTop, hpn]
      · simp [hra]
    rw [e]
    have := contentsFree_replace r.faces (fun f => f.2.2) (fun f => decide (r.m2Ra d ∈ f.1))
      (r.exprs.length + (r.m2Pn d).length - 1) (r.m2CupFace d).2.2 (r.exprs.flatMap ENode.refs)
      ((cupChain (r.m2Nf d).2.1.1 (r.m2Pn d) (r.m2CupFace d).2.2 (r.m2Pos d) r.exprs.length).flatMap ENode.refs ++
        (cupChain (r.m2Nf d).2.1.1 (r.m2Pn d) (r.m2Form d).map (r.m2Pos d)
          (r.exprs.length + (r.m2Pn d).length)).flatMap ENode.refs)
      hI.contentsFree.1 hI.contentsFree.2 hone (r.m2CupFace d) hc0 (by simpa using hra0) rfl
      (fun f hf => by have := hcont f hf; omega)
      (fun j hj => by have := lt_of_mem_refs hI.exprBackward hj; omega)
      (fun j hj => by
        rw [List.mem_append] at hj
        rcases hj with hj | hj
        · rcases mem_refs_cupChain _ _ _ _ _ _ hj with h1 | h1
          · exact Or.inl h1
          · exact Or.inr ⟨by omega, fun f hf => by have := hcont f hf; omega⟩
        · rcases mem_refs_cupChain _ _ _ _ _ _ hj with h1 | h1
          · subst h1
            exact Or.inr ⟨by omega, fun f hf => (hmc f hf).symm⟩
          · exact Or.inr ⟨by omega, fun f hf => by have := hcont f hf; omega⟩)
    refine ⟨this.1, fun x hx => ?_⟩
    rw [List.mem_map] at hx
    obtain ⟨f, hf, rfl⟩ := hx
    have h2 := this.2 f hf
    simpa only [List.append_assoc] using h2

end SymPlGH.Paper.Section14Record
