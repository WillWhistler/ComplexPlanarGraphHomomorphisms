module

public import SymPlGH.Paper.Section14RecordMoveM2DenotesDarts
public import SymPlGH.Paper.Section14RecordMoveM2DenotesOp
public import SymPlGH.Paper.Section14RecordMoveWLPMatch
public import SymPlGH.Paper.Section14RecordMoveM2FacesMoved

/-!
# The trees that the contraction keeps (Lemma 14.8)

After the contraction at `d` (`m2Core`) the program extends the old one (`m2Core_program_ext`) and the naming of the legs
(`Record.m2Naming`) agrees with the old naming below the key bound `B`, off the keys `IK` of the moved interval, and
renames the old legs of the interval to `yf` on the keys of `IK` (`m2Naming_keep`, `m2Naming_moved`): the steps of
the normal form name only keys from `2B + 1` on. So a tree of the record without keys of the moved interval stands for
the same tree of the diagram after the move (`toCTree_keep_m2d`), and a tree of the moved interval for its tree with the
old legs renamed (`toCTree_moved`). The keys of the trees being distinct, the trees of the vertices other than `z`
and the hanging trees on darts other than `R z` and `L z` have no key of the moved interval (`vertex_keys_not_moved`,
`stretch_keys_not_moved`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Decision.Even.Open

variable {K : RecordKit} {r r' : Record} {d : ℕ}

/-! ## The program and the naming -/

section Naming

variable (hI : RunInvCore K r) (h : m2Core r d = some r')
  (hx : ∃ v ∈ r.vertexTrees, r.atVertex v.1 (r.graph.m2ra (r.m2z d)) = true)
  (hx' : ∃ v ∈ r.vertexTrees, r.atVertex v.1 (r.graph.R (r.graph.L (r.m2z d))) = true)
  (hz : ∃ v ∈ r.vertexTrees, r.atVertex v.1 (r.m2z d) = true)

include hI h hx hx' hz in
/-- **The program after the contraction extends the old one.** -/
theorem m2Core_program_ext (Kt : OpenKit) : ∃ more, r'.program = r.program ++ more := by
  obtain ⟨⟨m₁, h₁⟩, -⟩ := m2dWrite_facts (d := d) hI hz
  obtain ⟨m₂, h₂⟩ := (m2dMerge_normOK hI hx hx' hz Kt).grow
  exact ⟨m₁ ++ m₂, by rw [m2Core_program_d h, h₂, h₁, List.append_assoc]⟩

include hI hx hx' hz in
/-- **The steps of the normal form name only fresh keys**: below `2B + 1` the naming after the contraction is the
naming before the normal form. -/
theorem m2Naming_low (Kt : OpenKit) (nm : Naming) (yf ys : List ℕ) {κ : ℕ} (hκ : κ < 2 * r.keyBound + 1) :
    r.m2Naming nm d yf ys κ =
      m2BaseNaming nm r.keyBound (r.m2IK d) (r.m2OldLegs nm d) yf ys κ :=
  (m2dMerge_normOK hI hx hx' hz Kt).naming _ κ (Or.inl hκ)

include hI hx hx' hz in
/-- **A key below the bound off the moved interval keeps its names.** -/
theorem m2Naming_keep (Kt : OpenKit) (nm : Naming) (yf ys : List ℕ) {κ : ℕ} (hκ : κ < r.keyBound)
    (hI' : κ ∉ r.m2IK d) : r.m2Naming nm d yf ys κ = nm κ := by
  rw [m2Naming_low hI hx hx' hz Kt nm yf ys (by omega), m2BaseNaming_lt nm _ _ _ _ hκ hI']

include hI hx hx' hz in
/-- **A key of the moved interval names its old legs renamed to `yf`.** -/
theorem m2Naming_moved (Kt : OpenKit) (nm : Naming) (yf ys : List ℕ) {κ : ℕ} (hκ : κ < r.keyBound)
    (hI' : κ ∈ r.m2IK d) (s i : ℕ) :
    r.m2Naming nm d yf ys κ s i = renameTo (r.m2OldLegs nm d) yf (nm κ s i) := by
  rw [m2Naming_low hI hx hx' hz Kt nm yf ys (by omega)]
  exact m2BaseNaming_interval nm _ _ _ _ _ (by omega) hI' s i

include hI h hx hx' hz in
/-- **A tree without keys of the moved interval stands for the same tree after the contraction.** -/
theorem toCTree_keep_m2d (Kt : OpenKit) (nm : Naming) (yf ys : List ℕ) {t : RTree} (ht : t ∈ r.rtrees)
    (hk : ∀ κ ∈ t.keys, κ ∉ r.m2IK d) :
    t.toCTree r'.program (r.m2Naming nm d yf ys) = t.toCTree r.program nm := by
  obtain ⟨more, hm⟩ := m2Core_program_ext hI h hx hx' hz Kt
  rw [hm]
  exact RTree.toCTree_append r.program more hI.backward nm _ t (hI.treesBelow t ht) fun κ hκ s i => by
    rw [m2Naming_keep hI hx hx' hz Kt nm yf ys (lt_keyBound_d r ht hκ) (hk κ hκ)]

include hI h hx hx' hz in
/-- **A tree of the moved interval stands for its old tree with the old legs renamed to `yf`.** -/
theorem toCTree_moved (Kt : OpenKit) (nm : Naming) (yf ys : List ℕ) {t : RTree} (ht : t ∈ r.rtrees)
    (hk : ∀ κ ∈ t.keys, κ ∈ r.m2IK d) :
    t.toCTree r'.program (r.m2Naming nm d yf ys) =
      (t.toCTree r.program nm).mapLegs (renameTo (r.m2OldLegs nm d) yf) := by
  obtain ⟨more, hm⟩ := m2Core_program_ext hI h hx hx' hz Kt
  rw [hm, RTree.toCTree_append r.program more hI.backward (Naming.comp (renameTo (r.m2OldLegs nm d) yf) nm) _ t
    (hI.treesBelow t ht) fun κ hκ s i => by
      rw [m2Naming_moved hI hx hx' hz Kt nm yf ys (lt_keyBound_d r ht hκ) (hk κ hκ)]; rfl,
    RTree.toCTree_comp]

end Naming


/-! ## The record with the rotated content -/

section Rot

variable {r₁ : Record} (hA : M2RotAgree r r₁)
include hA

theorem M2RotAgree.m2IK (d : ℕ) : r₁.m2IK d = r.m2IK d := by
  unfold Record.m2IK; rw [hA.m2Interval, hA.m2z]

/-- The vertices of `ra`, `R (L z)` and `z` have trees in the record with the rotated content. -/
theorem M2RotAgree.vertex_facts (d : ℕ)
    (hx : ∃ v ∈ r.vertexTrees, r.atVertex v.1 (r.graph.m2ra (r.m2z d)) = true)
    (hx' : ∃ v ∈ r.vertexTrees, r.atVertex v.1 (r.graph.R (r.graph.L (r.m2z d))) = true)
    (hz : ∃ v ∈ r.vertexTrees, r.atVertex v.1 (r.m2z d) = true) :
    (∃ v ∈ r₁.vertexTrees, r₁.atVertex v.1 (r₁.graph.m2ra (r₁.m2z d)) = true) ∧
    (∃ v ∈ r₁.vertexTrees, r₁.atVertex v.1 (r₁.graph.R (r₁.graph.L (r₁.m2z d))) = true) ∧
    (∃ v ∈ r₁.vertexTrees, r₁.atVertex v.1 (r₁.m2z d) = true) := by
  rw [hA.m2z, hA.graph, hA.vertexTrees, hA.atVertex]
  exact ⟨hx, hx', hz⟩

/-- **The old legs of the moved interval are read alike in the record with the rotated content.** -/
theorem M2RotAgree.m2OldLegs (hI : RunInvCore K r) (nm : Naming) (d : ℕ)
    (hz : ∃ v ∈ r.vertexTrees, r.atVertex v.1 (r.m2z d) = true) : r₁.m2OldLegs nm d = r.m2OldLegs nm d := by
  obtain ⟨more, hm⟩ := hA.program
  unfold Record.m2OldLegs readingLegs
  rw [hA.m2Interval, hA.m2z, hm]
  refine List.flatMap_congr fun it hit => ?_
  have hn : it.node < r.program.length := by
    simp only [intervalItems, List.mem_flatMap] at hit
    obtain ⟨g, hg, hit⟩ := hit
    have hg' := interval_mem_d hz hg
    exact (RTree.mem_ritems g.2 (hI.treesBelow _ hg') it hit).2
  simp only [RItem.legs, WordProgram.word_append _ _ hn]

/-- **A tree without keys of the moved interval stands for the same tree after the contraction** at the record with
the rotated content. -/
theorem M2RotAgree.toCTree_keep (hI : RunInvCore K r) {r₂ : Record} (hI₁ : RunInvCore K r₁) {d : ℕ}
    (h : m2Core r₁ d = some r₂)
    (hx : ∃ v ∈ r.vertexTrees, r.atVertex v.1 (r.graph.m2ra (r.m2z d)) = true)
    (hx' : ∃ v ∈ r.vertexTrees, r.atVertex v.1 (r.graph.R (r.graph.L (r.m2z d))) = true)
    (hz : ∃ v ∈ r.vertexTrees, r.atVertex v.1 (r.m2z d) = true) (Kt : OpenKit) (nm : Naming) (yf ys : List ℕ)
    {t : RTree} (ht : t ∈ r.rtrees) (hk : ∀ κ ∈ t.keys, κ ∉ r.m2IK d) :
    t.toCTree r₂.program (r₁.m2Naming nm d yf ys) = t.toCTree r.program nm := by
  obtain ⟨a, b, c⟩ := hA.vertex_facts d hx hx' hz
  rw [toCTree_keep_m2d hI₁ h a b c Kt nm yf ys (by rw [hA.rtrees]; exact ht) (by rw [hA.m2IK]; exact hk)]
  obtain ⟨more, hm⟩ := hA.program
  rw [hm]
  exact RTree.toCTree_append r.program more hI.backward nm nm t (hI.treesBelow t ht) fun _ _ _ _ => rfl

/-- **A tree of the moved interval stands for its old tree with the old legs renamed to `yf`**, at the record with
the rotated content. -/
theorem M2RotAgree.toCTree_moved (hI : RunInvCore K r) {r₂ : Record} (hI₁ : RunInvCore K r₁) {d : ℕ}
    (h : m2Core r₁ d = some r₂)
    (hx : ∃ v ∈ r.vertexTrees, r.atVertex v.1 (r.graph.m2ra (r.m2z d)) = true)
    (hx' : ∃ v ∈ r.vertexTrees, r.atVertex v.1 (r.graph.R (r.graph.L (r.m2z d))) = true)
    (hz : ∃ v ∈ r.vertexTrees, r.atVertex v.1 (r.m2z d) = true) (Kt : OpenKit) (nm : Naming) (yf ys : List ℕ)
    {t : RTree} (ht : t ∈ r.rtrees) (hk : ∀ κ ∈ t.keys, κ ∈ r.m2IK d) :
    t.toCTree r₂.program (r₁.m2Naming nm d yf ys) =
      (t.toCTree r.program nm).mapLegs (renameTo (r.m2OldLegs nm d) yf) := by
  obtain ⟨a, b, c⟩ := hA.vertex_facts d hx hx' hz
  rw [SymPlGH.Paper.Section14Record.toCTree_moved hI₁ h a b c Kt nm yf ys (by rw [hA.rtrees]; exact ht) (by rw [hA.m2IK]; exact hk),
    hA.m2OldLegs hI nm d hz]
  obtain ⟨more, hm⟩ := hA.program
  rw [hm, RTree.toCTree_append r.program more hI.backward nm nm t (hI.treesBelow t ht) fun _ _ _ _ => rfl]

end Rot

/-! ## Distinct keys -/

theorem keys_disjoint_m2d {α : Type} {L : List α} {g : α → List ℕ} (hnd : (L.flatMap g).Nodup) {x y : α}
    (hx : x ∈ L) (hy : y ∈ L) (hne : x ≠ y) {κ : ℕ} (h₁ : κ ∈ g x) (h₂ : κ ∈ g y) : False := by
  have hp := (List.nodup_flatMap.mp hnd).2
  have : Std.Symm (Function.onFun List.Disjoint g) := ⟨fun _ _ h => List.Disjoint.symm h⟩
  have := hp.forall hx hy hne
  exact this h₁ h₂

theorem rtrees_keys_split (r : Record) :
    r.rtrees.flatMap RTree.keys = r.vertexTrees.flatMap (fun w => w.2.keys) ++
      r.stretches.flatMap fun s => (s.2.map Prod.snd).flatMap RTree.keys := by
  simp only [Record.rtrees, List.flatMap_append, List.flatMap_map, List.flatMap_assoc]

theorem vertexKeys_nodup (hI : RunInvCore K r) : (r.vertexTrees.flatMap fun w => w.2.keys).Nodup := by
  have := hI.keysNodup
  rw [rtrees_keys_split] at this
  exact (List.nodup_append.mp this).1

theorem stretchKeys_nodup (hI : RunInvCore K r) :
    (r.stretches.flatMap fun s => (s.2.map Prod.snd).flatMap RTree.keys).Nodup := by
  have := hI.keysNodup
  rw [rtrees_keys_split] at this
  exact (List.nodup_append.mp this).2.1

theorem vertex_stretch_disjoint (hI : RunInvCore K r) {w : ℕ × RTree} (hw : w ∈ r.vertexTrees) {i : ℕ}
    {g : Bool × RTree} (hg : g ∈ r.stretchOf i) {κ : ℕ} (h₁ : κ ∈ w.2.keys) (h₂ : κ ∈ g.2.keys) : False := by
  have := hI.keysNodup
  rw [rtrees_keys_split] at this
  refine List.disjoint_of_nodup_append this (List.mem_flatMap.mpr ⟨w, hw, h₁⟩) ?_
  unfold Record.stretchOf at hg
  cases hl : r.stretches.lookup i with
  | none => rw [hl] at hg; simp at hg
  | some l =>
    rw [hl, Option.getD_some] at hg
    exact List.mem_flatMap.mpr ⟨_, mem_of_lookup hl, List.mem_flatMap.mpr ⟨g.2, List.mem_map_of_mem hg, h₂⟩⟩

theorem stretch_stretch_disjoint (hI : RunInvCore K r) {i j : ℕ} (hij : i ≠ j) {g g' : Bool × RTree}
    (hg : g ∈ r.stretchOf i) (hg' : g' ∈ r.stretchOf j) {κ : ℕ} (h₁ : κ ∈ g.2.keys) (h₂ : κ ∈ g'.2.keys) :
    False := by
  unfold Record.stretchOf at hg hg'
  cases hl : r.stretches.lookup i with
  | none => rw [hl] at hg; simp at hg
  | some l =>
    cases hl' : r.stretches.lookup j with
    | none => rw [hl'] at hg'; simp at hg'
    | some l' =>
      rw [hl, Option.getD_some] at hg
      rw [hl', Option.getD_some] at hg'
      refine keys_disjoint_m2d (κ := κ) (stretchKeys_nodup hI) (mem_of_lookup hl) (mem_of_lookup hl')
        (fun e => hij (by simpa using congrArg Prod.fst e)) ?_ ?_
      · exact List.mem_flatMap.mpr ⟨g.2, List.mem_map_of_mem hg, h₁⟩
      · exact List.mem_flatMap.mpr ⟨g'.2, List.mem_map_of_mem hg', h₂⟩

theorem mem_m2IK {κ : ℕ} (hκ : κ ∈ r.m2IK d) :
    (∃ g ∈ r.stretchOf (r.graph.R (r.m2z d)), κ ∈ g.2.keys) ∨ κ ∈ (r.treeAt (r.m2z d)).2.keys ∨
      ∃ g ∈ r.stretchOf (r.graph.L (r.m2z d)), κ ∈ g.2.keys := by
  simp only [Record.m2IK, intervalKeys, Record.m2Interval, List.mem_flatMap, List.mem_append] at hκ
  obtain ⟨f, (hf | hf) | hf, hκ⟩ := hκ
  · exact Or.inl ⟨f, hf, hκ⟩
  · split at hf
    · simp at hf
    · simp only [List.mem_singleton] at hf
      subst hf
      exact Or.inr (Or.inl hκ)
  · exact Or.inr (Or.inr ⟨f, hf, hκ⟩)

/-- **The tree of a vertex other than `z` has no key of the moved interval.** -/
theorem vertex_keys_not_moved (hI : RunInvCore K r) (hz : r.treeAt (r.m2z d) ∈ r.vertexTrees) {w : ℕ × RTree}
    (hw : w ∈ r.vertexTrees) (hne : w ≠ r.treeAt (r.m2z d)) : ∀ κ ∈ w.2.keys, κ ∉ r.m2IK d := by
  intro κ h₁ h₂
  rcases mem_m2IK h₂ with ⟨g, hg, h₃⟩ | h₃ | ⟨g, hg, h₃⟩
  · exact vertex_stretch_disjoint hI hw hg h₁ h₃
  · exact keys_disjoint_m2d (vertexKeys_nodup hI) hw hz hne h₁ h₃
  · exact vertex_stretch_disjoint hI hw hg h₁ h₃

/-- **A hanging tree on a dart other than `R z` and `L z` has no key of the moved interval.** -/
theorem stretch_keys_not_moved (hI : RunInvCore K r) (hz : r.treeAt (r.m2z d) ∈ r.vertexTrees) {i : ℕ}
    (hb : i ≠ r.graph.R (r.m2z d)) (hc : i ≠ r.graph.L (r.m2z d)) {g : Bool × RTree} (hg : g ∈ r.stretchOf i) :
    ∀ κ ∈ g.2.keys, κ ∉ r.m2IK d := by
  intro κ h₁ h₂
  rcases mem_m2IK h₂ with ⟨g', hg', h₃⟩ | h₃ | ⟨g', hg', h₃⟩
  · exact stretch_stretch_disjoint hI hb hg hg' h₁ h₃
  · exact vertex_stretch_disjoint hI hz hg h₃ h₁
  · exact stretch_stretch_disjoint hI hc hg hg' h₁ h₃

/-- The trees of the moved interval have only keys of the moved interval. -/
theorem moved_keys {g : Bool × RTree} (hg : g ∈ r.m2Interval (r.m2z d)) : ∀ κ ∈ g.2.keys, κ ∈ r.m2IK d :=
  fun _ hκ => List.mem_flatMap.mpr ⟨g, hg, hκ⟩

end SymPlGH.Paper.Section14Record
