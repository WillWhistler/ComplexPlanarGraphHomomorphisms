module

public import SymPlGH.Paper.Section14RecordMoveM2InvRunKeys

/-!
# The keys of the trees after the contraction are distinct: the assembly (proof of Lemma 14.23)

`m2Core_keysNodup`: the keys of the merged tree are distinct and apart from the others (`m2Nf_keys`); the others are
counted at most as often as the old keys (`m2_others_count`), so they are distinct.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner

variable {K : RecordKit} {r r' : Record} {d : ℕ}

theorem count_flatMap_ite_le {α : Type} (g : α → List ℕ) (F : List ℕ) (a : α) [DecidableEq α] (κ : ℕ) :
    ∀ (L : List α), L.Nodup →
      (L.flatMap fun i => g i ++ if i = a then F else []).count κ ≤ (L.flatMap g).count κ + F.count κ
  | [], _ => by simp
  | x :: L, hL => by
    rw [List.nodup_cons] at hL
    rw [count_flatMap_cons, count_flatMap_cons, List.count_append]
    have ih := count_flatMap_ite_le g F a κ L hL.2
    by_cases hx : x = a
    · subst hx
      have e : (L.flatMap fun i => g i ++ if i = x then F else []) = L.flatMap g :=
        List.flatMap_congr fun i hi => by rw [if_neg (fun e : i = x => hL.1 (e ▸ hi)), List.append_nil]
      rw [e, if_pos rfl]; omega
    · rw [if_neg hx]; simp only [List.count_nil]; omega

/-- The filter of the vertex trees that the contraction keeps. -/
def Record.m2Rest (r : Record) (d : ℕ) : List (ℕ × RTree) :=
  r.vertexTrees.filter fun v => !(r.atVertex v.1 (r.graph.R (r.m2z d)) || v.1 == r.m2z d ||
    r.atVertex v.1 (r.graph.R (r.graph.L (r.m2z d))))

/-- **The keys after the contraction**: of the merged tree, of the other vertex trees, of the stretches. -/
theorem m2Core_keys (h : m2Core r d = some r') :
    r'.rtrees.flatMap RTree.keys = (r.m2Nf d).1.keys ++ ((r.m2Rest d).flatMap fun v => v.2.keys) ++
      ((List.range r.graph.count).filter fun i => r.graph.m2Keep (r.m2z d) i && r.graph.shadedAt i).flatMap fun i =>
        kf (r.stretchOf i ++ if i = r.graph.R (r.m2Ra d) then r.m2Fz d else []) := by
  unfold Record.rtrees
  rw [m2Core_vertexTrees h, m2Core_stretches h]
  simp [List.flatMap_map, List.flatMap_assoc, kf, Record.m2Rest, List.map_map, Function.comp_def,
    List.flatMap_append, List.append_assoc]

theorem old_keys (r : Record) : r.rtrees.flatMap RTree.keys =
    (r.vertexTrees.flatMap fun v => v.2.keys) ++ r.stretches.flatMap fun s => kf s.2 := by
  simp [Record.rtrees, List.flatMap_map, List.flatMap_assoc, kf]

variable (hI : RunInvCore K r) (h : m2Core r d = some r')
  (hdist : r.treeAt (r.m2z d) ≠ r.treeAt (r.m2Ra d) ∧
    r.treeAt (r.m2z d) ≠ r.treeAt (r.graph.R (r.graph.L (r.m2z d))))
  (hxx : r.treeAt (r.m2Ra d) ≠ r.treeAt (r.graph.R (r.graph.L (r.m2z d))))
  (hz : r.treeAt (r.m2z d) ∈ r.vertexTrees)
  (hrest : ∀ v ∈ r.m2Rest d, v ≠ r.treeAt (r.m2Ra d) ∧ v ≠ r.treeAt (r.graph.R (r.graph.L (r.m2z d))) ∧
    v ≠ r.treeAt (r.m2z d))
  (hbc : r.graph.R (r.m2z d) ≠ r.graph.L (r.m2z d))

include hI hz hrest hbc in
/-- **The keys of the trees other than the merged tree are counted at most as often as the old keys.** -/
theorem m2_others_count (κ : ℕ) :
    (((r.m2Rest d).flatMap fun v => v.2.keys) ++
      ((List.range r.graph.count).filter fun i => r.graph.m2Keep (r.m2z d) i && r.graph.shadedAt i).flatMap fun i =>
        kf (r.stretchOf i ++ if i = r.graph.R (r.m2Ra d) then r.m2Fz d else [])).count κ ≤
    (r.rtrees.flatMap RTree.keys).count κ := by
  set L := (List.range r.graph.count).filter fun i => r.graph.m2Keep (r.m2z d) i && r.graph.shadedAt i
  have hL : L.Nodup := List.nodup_range.filter _
  have e1 : (L.flatMap fun i => kf (r.stretchOf i ++ if i = r.graph.R (r.m2Ra d) then r.m2Fz d else [])) =
      L.flatMap fun i => kf (r.stretchOf i) ++ if i = r.graph.R (r.m2Ra d) then kf (r.m2Fz d) else [] :=
    List.flatMap_congr fun i _ => by rw [kf_append]; split <;> simp [kf]
  have c1 := count_flatMap_ite_le (fun i => kf (r.stretchOf i)) (kf (r.m2Fz d)) (r.graph.R (r.m2Ra d)) κ L hL
  have eFz : (kf (r.m2Fz d)).count κ ≤ (kf (r.stretchOf (r.graph.R (r.m2z d)))).count κ +
      (r.treeAt (r.m2z d)).2.keys.count κ + (kf (r.stretchOf (r.graph.L (r.m2z d)))).count κ := by
    simp only [kf, Record.m2Fz, Record.m2Interval, List.flatMap_append, List.count_append]
    split <;> simp
  have hM : (L ++ [r.graph.R (r.m2z d), r.graph.L (r.m2z d)]).Nodup := by
    rw [List.nodup_append]
    refine ⟨hL, by simp [hbc], fun a ha b hb e => ?_⟩
    subst e
    have hk' := (List.mem_filter.mp ha).2
    have hk : r.graph.m2Keep (r.m2z d) a = true := by simp only [Bool.and_eq_true] at hk'; exact hk'.1
    rw [DartCode.m2Keep_iff] at hk
    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl
    · exact hk.2.2.1 rfl
    · exact hk.2.1 rfl
  have c2 := count_lookup_le κ r.stretches hI.stretchesKeyed.1 _ hM
  have e2 : ((L ++ [r.graph.R (r.m2z d), r.graph.L (r.m2z d)]).flatMap fun i => kf ((r.stretches.lookup i).getD [])) =
      (L.flatMap fun i => kf (r.stretchOf i)) ++ kf (r.stretchOf (r.graph.R (r.m2z d))) ++
        kf (r.stretchOf (r.graph.L (r.m2z d))) := by
    simp [Record.stretchOf, List.flatMap_append, List.append_assoc]
  rw [e2] at c2
  have c3 := count_flatMap_filter (fun v : ℕ × RTree => v.2.keys) (fun v => !(r.atVertex v.1 (r.graph.R (r.m2z d)) ||
    v.1 == r.m2z d || r.atVertex v.1 (r.graph.R (r.graph.L (r.m2z d))))) r.vertexTrees κ
  have hzf : r.treeAt (r.m2z d) ∈ r.vertexTrees.filter fun v => !!(r.atVertex v.1 (r.graph.R (r.m2z d)) ||
      v.1 == r.m2z d || r.atVertex v.1 (r.graph.R (r.graph.L (r.m2z d)))) := by
    refine List.mem_filter.mpr ⟨hz, ?_⟩
    by_contra hc
    have : r.treeAt (r.m2z d) ∈ r.m2Rest d := List.mem_filter.mpr ⟨hz, by simpa using hc⟩
    exact (hrest _ this).2.2 rfl
  have c4 := count_le_flatMap (fun v : ℕ × RTree => v.2.keys) hzf κ
  rw [old_keys, List.count_append, List.count_append, e1]
  simp only [List.count_append] at c1 c2 ⊢
  unfold Record.m2Rest
  omega

include hI hdist hrest in
/-- **The keys of the trees other than the merged tree are below the bound and no keys of the two neighbours.** -/
theorem m2_others_apart {κ : ℕ} (hκ : κ ∈ ((r.m2Rest d).flatMap fun v => v.2.keys) ++
      ((List.range r.graph.count).filter fun i => r.graph.m2Keep (r.m2z d) i && r.graph.shadedAt i).flatMap fun i =>
        kf (r.stretchOf i ++ if i = r.graph.R (r.m2Ra d) then r.m2Fz d else [])) :
    κ < r.keyBound ∧ κ ∉ (r.treeAt (r.m2Ra d)).2.keys ∧ κ ∉ (r.treeAt (r.graph.R (r.graph.L (r.m2z d)))).2.keys := by
  rcases List.mem_append.mp hκ with hκ | hκ
  · obtain ⟨v, hv, hk⟩ := List.mem_flatMap.mp hκ
    have hvm : v ∈ r.vertexTrees := List.mem_of_mem_filter hv
    obtain ⟨n1, n2, -⟩ := hrest v hv
    have hvt : v.2 ∈ r.trees := by
      simp only [Record.trees, List.mem_append, List.mem_map]
      exact Or.inl ⟨v, hvm, rfl⟩
    refine ⟨lt_keyBound_of_tree r hvt hk, fun h => ?_, fun h => ?_⟩
    · exact keys_vertex_vertex hI hvm (treeAt_mem_of_key h) n1 hk h
    · exact keys_vertex_vertex hI hvm (treeAt_mem_of_key h) n2 hk h
  · obtain ⟨i, -, hk⟩ := List.mem_flatMap.mp hκ
    simp only [kf, List.mem_flatMap, List.mem_append] at hk
    obtain ⟨t, ht, hk⟩ := hk
    have stretchCase : t.2 ∈ r.stretches.flatMap (fun s => s.2.map Prod.snd) →
        κ < r.keyBound ∧ κ ∉ (r.treeAt (r.m2Ra d)).2.keys ∧
          κ ∉ (r.treeAt (r.graph.R (r.graph.L (r.m2z d)))).2.keys := fun hts =>
      ⟨lt_keyBound_of_tree r (by simp only [Record.trees, List.mem_append]; exact Or.inr hts) hk,
        fun h => keys_treeAt_stretch hI _ hts h hk, fun h => keys_treeAt_stretch hI _ hts h hk⟩
    rcases ht with ht | ht
    · exact stretchCase (stretchOf_mem _ ht)
    · split at ht
      · rcases m2Fz_cases ht with hts | hzt
        · exact stretchCase hts
        · rw [hzt] at hk
          exact ⟨treeAt_keys_lt hk, fun h => keys_treeAt_apart hI hdist.1 hk h,
            fun h => keys_treeAt_apart hI hdist.2 hk h⟩
      · simp at ht

include hI h hdist hxx hz hrest hbc in
/-- **The keys of the trees after the contraction are distinct.** -/
theorem m2Core_keysNodup : (r'.rtrees.flatMap RTree.keys).Nodup := by
  rw [m2Core_keys h, List.append_assoc]
  obtain ⟨n₁, n₂⟩ := m2Nf_keys (d := d) hI hxx
  have hold := hI.keysNodup
  refine List.nodup_append.mpr ⟨n₁, ?_, fun a ha b hb e => ?_⟩
  · refine List.nodup_iff_count_le_one.mpr fun κ => ?_
    have := m2_others_count hI hz hrest hbc κ
    have := List.nodup_iff_count_le_one.mp hold κ
    omega
  · subst e
    obtain ⟨l1, n1, n2⟩ := m2_others_apart hI hdist hrest hb
    rcases n₂ a ha with ⟨hx | hx, -⟩ | hx
    · exact n1 hx
    · exact n2 hx
    · omega

include hI hz hbc in
/-- **The keys of the moved interval are distinct.** -/
theorem m2Fz_keys_nodup : (kf (r.m2Fz d)).Nodup := by
  refine List.nodup_iff_count_le_one.mpr fun κ => ?_
  have eFz : (kf (r.m2Fz d)).count κ ≤ (kf (r.stretchOf (r.graph.R (r.m2z d)))).count κ +
      (r.treeAt (r.m2z d)).2.keys.count κ + (kf (r.stretchOf (r.graph.L (r.m2z d)))).count κ := by
    simp only [kf, Record.m2Fz, Record.m2Interval, List.flatMap_append, List.count_append]
    split <;> simp
  have hM : [r.graph.R (r.m2z d), r.graph.L (r.m2z d)].Nodup := by simp [hbc]
  have c2 := count_lookup_le κ r.stretches hI.stretchesKeyed.1 _ hM
  have c4 := count_le_flatMap (fun v : ℕ × RTree => v.2.keys) hz κ
  have hold := List.nodup_iff_count_le_one.mp hI.keysNodup κ
  rw [old_keys, List.count_append] at hold
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.count_append] at c2
  simp only [Record.stretchOf] at eFz
  omega

end SymPlGH.Paper.Section14Record
