module

public import SymPlGH.Paper.Section14RecordMoveM2InvRunEntries

/-!
# The entries after the contraction start with their stretches (Lemma 14.8 on records, proof of Lemma 14.23)

The entry of a surviving dart after the move starts with its old entry, or (at `ra`) with the items of the stretch of
`a` and then the moved interval (`m2Entry`); the stretch on the edge of a surviving dart after the move is the old
one, with the moved interval at the end at `a` (`m2Core_stretchItems`), and the pairing is read at the ranks
(`m2Core_right`). The items of the stretches and of the moved interval are left alone by the re-labelling and by the
steps of the normal form. So the entries after the move start with their stretches (`m2Core_entriesStart`).

The facts used: `R` is an involution below the count of darts (`hRR`), `z`, `L z` and `ra` are darts, and the trees
at `z`, `ra` and `R (L z)` are distinct entries (`hdist`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner

variable {K : RecordKit} {r r' : Record} {d : ℕ}

/-- The entries of a face after the contraction. -/
def Record.m2E (r : Record) (d : ℕ) (f : List ℕ × List (List RItem) × ℕ) (i : ℕ) : List RItem :=
  fuseSteps (r.m2St d) (m2Entry (fun j => (faceItems f j).map
      (relabel r.keyBound ((r.m2Tx d).keys ++ (r.m2Tx' d).keys)))
    (r.graph.L (r.graph.R (r.m2z d))) (r.graph.R (r.graph.L (r.m2z d))) (r.m2Ra d)
    (r.stretchItems (r.graph.R (r.m2Ra d))).length (r.stretchItems (r.graph.L (r.m2z d))).length
    (intervalItems (r.m2Fz d)) (2 * r.keyBound) (r.m2Wy d).2 i)

/-- **The faces after the contraction**, with their entries. -/
theorem m2Core_faces_entries (h : m2Core r d = some r') :
    r'.faces = r.faces.map fun f =>
      ((f.1.filter (r.graph.m2Keep (r.m2z d))).map (rankBelow (r.graph.m2Keep (r.m2z d))),
        (f.1.filter (r.graph.m2Keep (r.m2z d))).map (r.m2E d f),
        if r.m2Ra d ∈ f.1 then cupChainTop (r.m2Pn d) f.2.2 r.exprs.length else f.2.2) := by
  unfold m2Core at h
  simp only [Option.some.injEq] at h
  subst h
  rfl

/-- **The pairing after the contraction**, read at the ranks. -/
theorem m2Core_right (h : m2Core r d = some r') {i : ℕ} (hi : i < r.graph.count) (hk : r.graph.m2Keep (r.m2z d) i = true) :
    r'.graph.right.getD (rankBelow (r.graph.m2Keep (r.m2z d)) i) 0 =
      rankBelow (r.graph.m2Keep (r.m2z d)) (r.graph.R i) := by
  rw [m2Core_graph h]
  exact getD_restrict_map _ r.graph.count (fun i => rankBelow (r.graph.m2Keep (r.m2z d)) (r.graph.R i)) 0 hi hk

theorem lookup_map_rank_inj {β : Type} (f : ℕ → ℕ) (v : ℕ → β) : ∀ (L : List ℕ),
    (∀ x ∈ L, ∀ y ∈ L, f x = f y → x = y) → ∀ j ∈ L, (L.map fun i => (f i, v i)).lookup (f j) = some (v j)
  | [], _, j, hj => by simp at hj
  | x :: xs, hinj, j, hj => by
    simp only [List.map_cons, List.lookup_cons]
    by_cases hx : f j = f x
    · have := hinj j hj x List.mem_cons_self hx
      subst this
      simp
    · have hj' : j ∈ xs := by
        rcases List.mem_cons.mp hj with rfl | h
        · exact absurd rfl hx
        · exact h
      have : (f j == f x) = false := by simpa using hx
      rw [this]
      exact lookup_map_rank_inj f v xs (fun a ha b hb => hinj a (List.mem_cons_of_mem _ ha) b (List.mem_cons_of_mem _ hb))
        j hj'

theorem lookup_map_none {β : Type} (f : ℕ → ℕ) (v : ℕ → β) (k : ℕ) : ∀ (L : List ℕ),
    (∀ x ∈ L, f x ≠ k) → (L.map fun i => (f i, v i)).lookup k = none
  | [], _ => rfl
  | x :: xs, h => by
    simp only [List.map_cons, List.lookup_cons]
    have : (k == f x) = false := beq_false_of_ne (fun e => h x List.mem_cons_self e.symm)
    rw [this]
    exact lookup_map_none f v k xs fun y hy => h y (List.mem_cons_of_mem _ hy)

/-- **The stretch on the edge of a surviving dart after the contraction** starts the old one, with the moved interval
at the end at `a` (it is the whole of it on the edge of a shaded face, and empty otherwise). -/
theorem m2Core_stretchItems (h : m2Core r d = some r') {j : ℕ} (hj : j < r.graph.count)
    (hk : r.graph.m2Keep (r.m2z d) j = true) :
    r'.stretchItems (rankBelow (r.graph.m2Keep (r.m2z d)) j) <+:
      r.stretchItems j ++ if j = r.graph.R (r.m2Ra d) then intervalItems (r.m2Fz d) else [] := by
  unfold Record.stretchItems
  rw [m2Core_stretches h]
  by_cases hs : r.graph.shadedAt j = true
  · rw [lookup_map_rank_inj _ _ _ (fun x hx y hy e => by
      have hx' := (List.mem_filter.mp hx).2
      have hy' := (List.mem_filter.mp hy).2
      simp only [Bool.and_eq_true] at hx' hy'
      exact rankBelow_injective _ hx'.1 hy'.1 e) j (List.mem_filter.mpr ⟨List.mem_range.mpr hj, by simp [hk, hs]⟩)]
    simp only [Option.getD_some, List.flatMap_append]
    split
    · simp [intervalItems, Record.stretchOf]
    · simp [Record.stretchOf]
  · rw [lookup_map_none _ _ _ _ (fun x hx e => by
      have hx' := (List.mem_filter.mp hx).2
      simp only [Bool.and_eq_true] at hx'
      have := rankBelow_injective _ hx'.1 hk e
      subst this
      exact hs hx'.2)]
    exact List.nil_prefix

/-- **The stretch of the edge of a dart of a face is a prefix of its items.** -/
theorem stretch_prefix_faceItems (hI : RunInvCore K r) {f : List ℕ × List (List RItem) × ℕ} (hf : f ∈ r.faces)
    {i : ℕ} (hi : i ∈ f.1) : r.stretchItems (r.graph.R i) <+: faceItems f i := by
  have hlen := hI.facesNodup.2.2 f hf
  have hk : f.1.idxOf i < f.1.length := List.idxOf_lt_length_of_mem hi
  have hk' : f.1.idxOf i < f.2.1.length := by omega
  have hmem : (f.1[f.1.idxOf i], f.2.1[f.1.idxOf i]) ∈ f.1.zip f.2.1 := by
    rw [List.mem_iff_getElem]
    exact ⟨f.1.idxOf i, by simp; omega, by simp⟩
  have := hI.entriesStart f hf _ hmem
  rw [List.getElem_idxOf hk] at this
  unfold faceItems
  rw [List.getD_eq_getElem _ _ hk']
  exact this

/-- The mates of the surviving darts survive. -/
theorem m2Keep_R (hRR : ∀ x < r.graph.count, r.graph.R x < r.graph.count ∧ r.graph.R (r.graph.R x) = x)
    (hz : r.m2z d < r.graph.count) (hLz : r.graph.L (r.m2z d) < r.graph.count) {i : ℕ} (hi : i < r.graph.count)
    (hk : r.graph.m2Keep (r.m2z d) i = true) : r.graph.m2Keep (r.m2z d) (r.graph.R i) = true := by
  rw [DartCode.m2Keep_iff] at hk ⊢
  obtain ⟨h1, h2, h3, h4⟩ := hk
  have e := (hRR i hi).2
  refine ⟨fun h => h3 ?_, fun h => h4 ?_, fun h => h1 ?_, fun h => h2 ?_⟩
  · rw [← e, h]
  · rw [← e, h]
  · rw [← e, h, (hRR _ hz).2]
  · rw [← e, h, (hRR _ hLz).2]

variable (hI : RunInvCore K r) (h : m2Core r d = some r')
  (hRR : ∀ x < r.graph.count, r.graph.R x < r.graph.count ∧ r.graph.R (r.graph.R x) = x)
  (hzc : r.m2z d < r.graph.count) (hLz : r.graph.L (r.m2z d) < r.graph.count) (hra : r.m2Ra d < r.graph.count)
  (hdist : r.treeAt (r.m2z d) ≠ r.treeAt (r.m2Ra d) ∧
    r.treeAt (r.m2z d) ≠ r.treeAt (r.graph.R (r.graph.L (r.m2z d))))

include hI h hRR hzc hLz hra hdist in
/-- **The entries after the contraction start with the items of the stretches on their edges.** -/
theorem m2Core_entriesStart : r'.EntriesStart := by
  intro f' hf' a ha
  rw [m2Core_faces_entries h, List.mem_map] at hf'
  obtain ⟨f, hf, rfl⟩ := hf'
  simp only [List.zip_map', List.mem_map, List.mem_filter] at ha
  obtain ⟨i, ⟨hi, hk⟩, rfl⟩ := ha
  have hic : i < r.graph.count := hI.facesNodup.2.1 f hf i hi
  have hRi := (hRR i hic).1
  show r'.stretchItems (r'.graph.right.getD (rankBelow (r.graph.m2Keep (r.m2z d)) i) 0) <+: r.m2E d f i
  rw [m2Core_right h hic hk]
  refine (m2Core_stretchItems h hRi (m2Keep_R hRR hzc hLz hic hk)).trans ?_
  set relab := relabel r.keyBound ((r.m2Tx d).keys ++ (r.m2Tx' d).keys) with hrelab
  have relabS : ∀ j, (r.stretchItems j).map relab = r.stretchItems j := fun j =>
    (List.map_congr_left fun it hit => (m2_untouched_stretch (d := d) hI j it hit).1).trans (List.map_id _)
  have hpre : ∀ j ∈ f.1, r.stretchItems (r.graph.R j) <+: (faceItems f j).map relab := by
    intro j hj
    have := (stretch_prefix_faceItems hI hf hj).map relab
    rwa [relabS] at this
  unfold Record.m2E m2Entry
  dsimp only
  by_cases hira : i = r.m2Ra d
  · subst hira
    rw [ite_eq_left_of_eq_true _ _ (eq_true rfl), ite_eq_left_of_eq_true _ _ (eq_true rfl)]
    obtain ⟨T, hT⟩ := hpre _ hi
    have hbase : ∃ X, (if r.m2Ra d = r.graph.L (r.graph.R (r.m2z d)) then
        (faceItems f (r.graph.L (r.graph.R (r.m2z d)))).map relab ++ [⟨2 * r.keyBound, some true, (r.m2Wy d).2⟩] ++
          ((faceItems f (r.graph.R (r.graph.L (r.m2z d)))).map relab).drop (r.stretchItems (r.graph.L (r.m2z d))).length
        else (faceItems f (r.m2Ra d)).map relab) = r.stretchItems (r.graph.R (r.m2Ra d)) ++ X := by
      split
      · rename_i he
        rw [← he, ← hT]
        exact ⟨T ++ ([⟨2 * r.keyBound, some true, (r.m2Wy d).2⟩] ++
          ((faceItems f (r.graph.R (r.graph.L (r.m2z d)))).map relab).drop
            (r.stretchItems (r.graph.L (r.m2z d))).length), by simp only [List.append_assoc]⟩
      · exact ⟨T, hT.symm⟩
    obtain ⟨X, hX⟩ := hbase
    rw [hX, List.take_left' rfl, List.drop_left' rfl]
    refine prefix_fuseSteps _ (by simp only [List.append_assoc]; rw [← List.append_assoc]; exact List.prefix_append _ _)
      fun x hx it hit => ?_
    rcases List.mem_append.mp hit with hit | hit
    · exact (m2_untouched_stretch hI _ it hit).2 x hx
    · exact (m2_untouched_moved hI hdist it hit).2 x hx
  · have hne : ¬ r.graph.R i = r.graph.R (r.m2Ra d) := fun e => hira (by
      rw [← (hRR i hic).2, e, (hRR _ hra).2])
    rw [ite_eq_right_of_eq_false _ _ (eq_false hne), List.append_nil, ite_eq_right_of_eq_false _ _ (eq_false hira)]
    have hbase : (faceItems f i).map relab <+: (if i = r.graph.L (r.graph.R (r.m2z d)) then
        (faceItems f (r.graph.L (r.graph.R (r.m2z d)))).map relab ++ [⟨2 * r.keyBound, some true, (r.m2Wy d).2⟩] ++
          ((faceItems f (r.graph.R (r.graph.L (r.m2z d)))).map relab).drop (r.stretchItems (r.graph.L (r.m2z d))).length
        else (faceItems f i).map relab) := by
      split
      · rename_i he
        rw [← he, List.append_assoc]; exact List.prefix_append _ _
      · exact List.prefix_refl _
    exact prefix_fuseSteps _ ((hpre i hi).trans hbase) fun x hx it hit =>
      (m2_untouched_stretch hI _ it hit).2 x hx

end SymPlGH.Paper.Section14Record
