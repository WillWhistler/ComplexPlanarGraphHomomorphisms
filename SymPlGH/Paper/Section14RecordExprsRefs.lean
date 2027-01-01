module

public import SymPlGH.Paper.Section14RecordPlusValueScalars

/-!
# The references of the expressions (Step 1 of Section 14.10, proof of Lemma 14.23)

A node of the expressions refers to its arguments (`ENode.argRefs`) and, an application, to its map
(`ENode.mapRefs`). The invariant of the run asks every node to be referred to at most once as an argument and at most
once as a map (`Record.ExprsLinear`); a record whose nodes are referred to at most once in all (`Record.RefsLinear`)
satisfies it (`Record.ExprsLinear.of_refs`), and so does the clause on the maps of the forms
(`mapsFree_of_refs`).

When every node is referred to at most once in all and refers to earlier nodes only, the expressions form a forest:
the nodes below two distinct unreferenced nodes are disjoint (`below_disjoint`), so the nodes below the contents of
the faces and below the maps of the forms are visited once each (`Record.belowSep_of_refs`).

An item of a reading reads the string of an item of the program (`Record.itemWord_eq_itemOf`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner

/-! ## Arguments and maps -/

theorem ENode.argRefs_sublist (e : ENode) : (e.argRefs).Sublist e.refs := by
  cases e <;> simp [ENode.argRefs, ENode.refs]

theorem ENode.mapRefs_sublist (e : ENode) : (e.mapRefs).Sublist e.refs := by
  cases e <;> simp [ENode.mapRefs, ENode.refs]

theorem flatMap_sublist_of {α β : Type} {f g : α → List β} (h : ∀ a, (f a).Sublist (g a)) :
    ∀ l : List α, (l.flatMap f).Sublist (l.flatMap g)
  | [] => List.Sublist.slnil
  | a :: l => by
    simp only [List.flatMap_cons]
    exact (h a).append (flatMap_sublist_of h l)

/-- **Linearity in all gives linearity as arguments and as maps.** -/
theorem Record.ExprsLinear.of_refs {r : Record} (h : r.RefsLinear) : r.ExprsLinear := fun j =>
  ⟨((flatMap_sublist_of ENode.argRefs_sublist r.exprs).count_le j).trans (h j),
    ((flatMap_sublist_of ENode.mapRefs_sublist r.exprs).count_le j).trans (h j)⟩

/-- **A map referred to by no node is free in the sense of the invariant of the run.** -/
theorem mapsFree_of_refs {r : Record} {m node : ℕ} (h : m ∉ r.exprs.flatMap ENode.refs) :
    m ∉ r.exprs.flatMap ENode.argRefs ∧
      (m ∈ r.exprs.flatMap ENode.mapRefs → ∃ b, r.exprs[node]? = some (.apply m b)) :=
  ⟨fun h' => h ((flatMap_sublist_of ENode.argRefs_sublist r.exprs).subset h'),
    fun h' => absurd ((flatMap_sublist_of ENode.mapRefs_sublist r.exprs).subset h') h⟩

/-! ## The forest of the expressions -/

section Forest

variable {r : Record}

theorem mem_below_succ {f u x : ℕ} :
    x ∈ r.below (f + 1) u ↔ x = u ∨ ∃ c ∈ r.refsAt u, x ∈ r.below f c := by
  show x ∈ u :: (r.refsAt u).flatMap (r.below f) ↔ _
  simp [List.mem_flatMap]

theorem refsAt_of_ge {u : ℕ} (hu : r.exprs.length ≤ u) : r.refsAt u = [] := by
  simp [Record.refsAt, List.getD_eq_getElem?_getD, List.getElem?_eq_none hu, ENode.refs]

theorem refsAt_lt {u c : ℕ} (h : c ∈ r.refsAt u) : u < r.exprs.length := by
  by_contra hu
  rw [refsAt_of_ge (by omega)] at h
  simp at h

theorem mem_refs_of_refsAt {u c : ℕ} (h : c ∈ r.refsAt u) : c ∈ r.exprs.flatMap ENode.refs := by
  have hu := refsAt_lt h
  rw [refsAt_eq hu] at h
  exact List.mem_flatMap.mpr ⟨_, List.getElem_mem hu, h⟩

/-- A node below another is that node or is referred to. -/
theorem below_self_or_ref : ∀ {f u x : ℕ}, x ∈ r.below f u → x = u ∨ x ∈ r.exprs.flatMap ENode.refs
  | 0, _, _, h => by simp [Record.below] at h
  | f + 1, u, x, h => by
    rcases mem_below_succ.mp h with rfl | ⟨c, hc, hx⟩
    · exact Or.inl rfl
    · rcases below_self_or_ref hx with rfl | h'
      · exact Or.inr (mem_refs_of_refsAt hc)
      · exact Or.inr h'

/-- A node below another is that node, or is referred to by a node below it. -/
theorem below_parent : ∀ {g c' c : ℕ}, c ∈ r.below g c' →
    c = c' ∨ ∃ p ∈ r.below g c', c ∈ r.refsAt p
  | 0, _, _, h => by simp [Record.below] at h
  | g + 1, c', c, h => by
    rcases mem_below_succ.mp h with rfl | ⟨d, hd, hx⟩
    · exact Or.inl rfl
    · right
      rcases below_parent hx with rfl | ⟨p, hp, hcp⟩
      · exact ⟨c', by simp [Record.below], hd⟩
      · exact ⟨p, mem_below_succ.mpr (Or.inr ⟨d, hd, hp⟩), hcp⟩

theorem pairwise_or {α : Type} {R : α → α → Prop} : ∀ {l : List α}, l.Pairwise R →
    ∀ a ∈ l, ∀ b ∈ l, a ≠ b → R a b ∨ R b a
  | [], _, a, ha, _, _, _ => absurd ha List.not_mem_nil
  | x :: l, h, a, ha, b, hb, hab => by
    rw [List.pairwise_cons] at h
    rcases List.mem_cons.mp ha with h1 | h1 <;> rcases List.mem_cons.mp hb with h2 | h2
    · exact absurd (h1.trans h2.symm) hab
    · subst h1; exact Or.inl (h.1 b h2)
    · subst h2; exact Or.inr (h.1 a h1)
    · exact pairwise_or h.2 a h1 b h2 hab

/-- **Under linearity a node has one parent.** -/
theorem refs_parent_unique (hL : r.RefsLinear) {p u c : ℕ} (hp : c ∈ r.refsAt p) (hu : c ∈ r.refsAt u) : p = u := by
  have hT : ((List.range r.exprs.length).flatMap r.refsAt).Nodup := by
    rw [flatMap_range_refs]; exact List.nodup_iff_count_le_one.mpr hL
  rw [List.nodup_flatMap] at hT
  by_contra hne
  rcases pairwise_or hT.2 p (List.mem_range.mpr (refsAt_lt hp)) u (List.mem_range.mpr (refsAt_lt hu)) hne with
    hd | hd
  · exact hd hp hu
  · exact hd hu hp

/-- **Two nodes below which one node lies**: one of them lies below the other. -/
theorem below_meet (hL : r.RefsLinear) : ∀ (f g u v x : ℕ), x ∈ r.below f u → x ∈ r.below g v →
    u ∈ r.below g v ∨ v ∈ r.below f u
  | 0, _, _, _, _, h, _ => by simp [Record.below] at h
  | _, 0, _, _, _, _, h => by simp [Record.below] at h
  | f + 1, g + 1, u, v, x, hu, hv => by
    rcases mem_below_succ.mp hu with rfl | ⟨c, hc, hxc⟩
    · exact Or.inl hv
    rcases mem_below_succ.mp hv with rfl | ⟨c', hc', hxc'⟩
    · exact Or.inr hu
    rcases below_meet hL f g c c' x hxc hxc' with h | h
    · rcases below_parent h with rfl | ⟨p, hp, hcp⟩
      · have := refs_parent_unique hL hc hc'
        subst this
        exact Or.inl (by simp [Record.below])
      · have := refs_parent_unique hL hcp hc
        subst this
        exact Or.inl (mem_below_succ.mpr (Or.inr ⟨c', hc', hp⟩))
    · rcases below_parent h with rfl | ⟨p, hp, hcp⟩
      · have := refs_parent_unique hL hc hc'
        subst this
        exact Or.inr (by simp [Record.below])
      · have := refs_parent_unique hL hcp hc'
        subst this
        exact Or.inr (mem_below_succ.mpr (Or.inr ⟨c, hc, hp⟩))

/-- **Below two distinct unreferenced nodes no node lies twice.** -/
theorem below_disjoint (hL : r.RefsLinear) {u v : ℕ} (huv : u ≠ v) (hu : u ∉ r.exprs.flatMap ENode.refs)
    (hv : v ∉ r.exprs.flatMap ENode.refs) (f g : ℕ) : ∀ x ∈ r.below f u, x ∉ r.below g v := by
  intro x hx hx'
  rcases below_meet hL f g u v x hx hx' with h | h
  · rcases below_self_or_ref h with h | h
    · exact huv h
    · exact hu h
  · rcases below_self_or_ref h with h | h
    · exact huv h.symm
    · exact hv h

/-- The nodes below an unreferenced node are visited once each. -/
theorem below_nodup' (hL : r.RefsLinear) (hB : r.ExprsBackward) {u : ℕ} (hu : u ∉ r.exprs.flatMap ENode.refs)
    (f : ℕ) : (r.below f u).Nodup := by
  by_cases hl : u < r.exprs.length
  · exact below_nodup hL hB hl hu f
  · have hl' : r.exprs.length ≤ u := by omega
    cases f with
    | zero => simp [Record.below]
    | succ f =>
      show (u :: (r.refsAt u).flatMap (r.below f)).Nodup
      rw [refsAt_of_ge hl']
      simp

/-- **The nodes below a list of distinct unreferenced nodes are visited once each.** -/
theorem below_roots_nodup (hL : r.RefsLinear) (hB : r.ExprsBackward) (f : ℕ) :
    ∀ {Rs : List ℕ}, Rs.Nodup → (∀ u ∈ Rs, u ∉ r.exprs.flatMap ENode.refs) → (Rs.flatMap (r.below f)).Nodup := by
  intro Rs hn hR
  rw [List.nodup_flatMap]
  refine ⟨fun u hu => below_nodup' hL hB (hR u hu) f, ?_⟩
  refine List.Pairwise.imp_of_mem ?_ (List.nodup_iff_pairwise_ne.mp hn)
  intro a b ha hb hab x hxa hxb
  exact below_disjoint hL hab (hR a ha) (hR b hb) f f x hxa hxb

end Forest

/-- **Without applied forms the nodes below the contents and the maps are visited once each**: when every node is
referred to at most once in all and refers to earlier nodes, no content and no map of a form is referred to, and the
contents and the maps are distinct and apart. -/
theorem Record.belowSep_of_refs {r : Record} (hL : r.RefsLinear) (hB : r.ExprsBackward) (hC : r.ContentsFree)
    (hM : ∀ fm ∈ r.forms, fm.map ∉ r.exprs.flatMap ENode.refs ∧ ∀ f ∈ r.faces, fm.map ≠ f.2.2)
    (hN : (r.forms.map BVForm.map).Nodup) : r.BelowSep := by
  refine ⟨below_roots_nodup hL hB _ hC.1 ?_, below_roots_nodup hL hB _ hN ?_, ?_⟩
  · intro u hu
    obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hu
    exact hC.2 f hf
  · intro u hu
    obtain ⟨fm, hfm, rfl⟩ := List.mem_map.mp hu
    exact (hM fm hfm).1
  · intro f hf fm hfm _ x hx
    exact below_disjoint hL (fun h => (hM fm hfm).2 f hf h.symm) (hC.2 f hf) (hM fm hfm).1 _ _ x hx

/-! ## The word of a content -/

theorem Record.itemWord_eq_itemOf (r : Record) (it : RItem) : r.itemWord it = (r.itemOf it).word r.program := by
  unfold Record.itemWord Record.itemOf
  rcases it.side with _ | _ | _ <;>
    cases ((r.rtrees.map (RTree.invOf it.key)).reduceOption.headD false) <;>
    simp [Item.word, crossWord, WordNode.dualWord, List.map_reverse, List.map_map, Function.comp_def]

end SymPlGH.Paper.Section14Record
