module

public import SymPlGH.Paper.Section14RecordMoveM2RunStageGeometry
public import SymPlGH.Paper.Section14RecordMoveM2InvItemsNf
public import SymPlGH.Paper.Section14RecordMoveM2InvItemsMain3
public import SymPlGH.Paper.Section14RecordMoveM2FacesTx
public import SymPlGH.Paper.Section14RecordMoveM2FacesInterval
public import SymPlGH.Paper.Section14RecordMoveM2DenotesReadouts
public import SymPlGH.Paper.Section14RecordMoveM2AssemblyCounts
public import SymPlGH.Paper.Section14RecordMoveM2AssemblyMerged

/-!
# The items after the contraction are items of its trees (Lemma 14.8 on records, proof of Lemma 14.23)

The steps of the normal form of the merged tree act item by item (`mem_fuseSteps_single`). An item whose key is
below `2B` and no key of the re-rooted tree of `x` is left as it is (`m2St_untouched`); an item of the re-rooted tree
of `x` and the two sides of the new crossing are taken to items of the merged tree in normal form (`m2St_merged`).
The old items of the surviving darts are items of the old trees: of the trees of `x` and `x'` (re-labelled, they are
items of the re-rooted trees), or of a tree kept by the move; the moved interval consists of items of kept trees.
So the items after the contraction with its cups are items of its trees (`M2Run.core_itemsOfTrees`), and they are
keyed (`M2Run.core_itemsKeyed`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Decision.Even.Open
open SymPlGH.Paper.Section14OpenUnmarked

/-! ## The steps act item by item -/

theorem mem_fuseSteps_single {steps : List NormStep} {l : List RItem} {y : RItem} (h : y ∈ fuseSteps steps l) :
    ∃ x ∈ l, y ∈ fuseSteps steps [x] := by
  have e : l = l.flatMap fun x => [x] := by simp
  rw [e, fuseSteps_flatMap] at h
  exact List.mem_flatMap.mp h

theorem relabel_append_comm (B : ℕ) (N N' : List ℕ) : relabel B (N ++ N') = relabel B (N' ++ N) := by
  funext it
  unfold relabel
  simp only [List.mem_append, or_comm]

section Steps

variable {r : Record} {d : ℕ}

/-- **The steps leave an item alone** whose key is below `2B` and no key of the re-rooted tree of `x`. -/
theorem m2St_untouched (h₁ : (r.m2Tx d).Normal ∨ r.m2Tx d = .equality .nil)
    (h₂ : (r.m2Tx' d).Normal ∨ r.m2Tx' d = .equality .nil) {x : RItem} (hk : x.key < 2 * r.keyBound)
    (hx : x.key ∉ (r.m2Tx d).keys) : fuseSteps (r.m2St d) [x] = [x] := by
  have hK : x.key ≠ 2 * r.keyBound := by omega
  unfold Record.m2St m2Steps Record.m2Nf m2Merge
  by_cases hps : intervalPieces (r.m2Fz d) = []
  · simp only [hps, ↓reduceIte, (side_norm_items h₁ h₂ _).2]
    simp [fuseSteps, NormStep.fuse, hK]
  · simp only [hps, ↓reduceIte, (m2Raw_norm_items _ _ h₁ h₂ _).2]
    revert hx
    match r.m2Tx d with
    | .equality .nil => intro _; simp [RTree.crossOn, fuseSteps, NormStep.fuse, hK]
    | .equality (.cons t rest) => intro _; rfl
    | .corner c => intro _; rfl
    | .crossing k₂ p₂ inv₂ c₂ =>
      intro hx
      have hk₂ : x.key ≠ k₂ := fun e => hx (by simp [RTree.keys, e])
      simp [RTree.crossOn, fuseSteps, NormStep.fuse, hK, hk₂]
    | .readout kr k z dd =>
      intro hx
      have hkr : x.key ≠ kr := fun e => hx (by simp [RTree.keys, e])
      simp [RTree.crossOn, fuseSteps, NormStep.fuse, hK, hkr]

/-- **The steps take an item of the re-rooted tree of `x`, and the two sides of the new crossing, to items of the
merged tree in normal form.** -/
theorem m2St_merged (h₁ : (r.m2Tx d).Normal ∨ r.m2Tx d = .equality .nil)
    (h₂ : (r.m2Tx' d).Normal ∨ r.m2Tx' d = .equality .nil) (hlt : ∀ κ ∈ (r.m2Tx d).keys, κ < 2 * r.keyBound)
    {x : RItem} (hx : x ∈ (r.m2Tx d).ritems ∨ x = ⟨2 * r.keyBound, some true, (r.m2Wy d).2⟩ ∨
      x = ⟨2 * r.keyBound, some false, (r.m2Wy d).2⟩) :
    ∀ y ∈ fuseSteps (r.m2St d) [x], y ∈ (r.m2Nf d).1.ritems := by
  have hkx : x ∈ (r.m2Tx d).ritems → x.key ≠ 2 * r.keyBound := fun h e => by
    have := hlt _ (RTree.ritems_key_mem _ x h); omega
  unfold Record.m2St m2Steps Record.m2Nf m2Merge
  by_cases hps : intervalPieces (r.m2Fz d) = []
  · simp only [hps, ↓reduceIte, (side_norm_items h₁ h₂ _).1, (side_norm_items h₁ h₂ _).2]
    intro y hy
    rcases hx with hx | rfl | rfl
    · have := hkx hx
      simp only [fuseSteps, List.foldl_cons, List.foldl_nil, NormStep.fuse, List.filter_cons, this,
        decide_false, Bool.false_and, Bool.not_false, ↓reduceIte, List.filter_nil, List.mem_singleton] at hy
      subst hy; exact List.mem_append_left _ hx
    · simp [fuseSteps, NormStep.fuse] at hy
    · simp [fuseSteps, NormStep.fuse] at hy
  · simp only [hps, ↓reduceIte, (m2Raw_norm_items _ _ h₁ h₂ _).1, (m2Raw_norm_items _ _ h₁ h₂ _).2]
    intro y hy
    refine List.mem_append_left _ ?_
    generalize r.m2Tx d = tx at hx hkx hlt hy ⊢
    rcases tx with ⟨_ | ⟨t, rest⟩⟩ | ⟨k₂, p₂, inv₂, c₂⟩ | ⟨kr, k, z, dd⟩ | c
    · rcases hx with hx | rfl | rfl
      · simp [RTree.ritems, RForest.ritems] at hx
      · simp [RTree.crossOn, fuseSteps, NormStep.fuse] at hy
      · simp [RTree.crossOn, fuseSteps, NormStep.fuse] at hy
    · simp only [RTree.crossOn, fuseSteps, List.foldl_nil, List.mem_singleton] at hy ⊢
      subst hy
      rcases hx with hx | rfl | rfl <;> simp_all [RTree.ritems]
    · have hk₂ : k₂ ≠ 2 * r.keyBound := by have := hlt k₂ (by simp [RTree.keys]); omega
      simp only [RTree.crossOn, fuseSteps, List.foldl_cons, List.foldl_nil, NormStep.fuse,
        List.filterMap_cons, List.filterMap_nil] at hy ⊢
      rcases hx with hx | rfl | rfl
      · have hxk := hkx hx
        simp only [RTree.ritems, List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | hx | rfl
        · simp [hk₂] at hy
        · by_cases hc : x.key = k₂ ∧ x.side.isSome
          · simp [hc, hk₂] at hy
          · simp only [hxk, false_and, ↓reduceIte, hc] at hy
            simp only [List.mem_singleton] at hy
            subst hy
            simp [RTree.ritems, hx]
        · simp [hk₂] at hy
      · simp at hy; subst hy; simp [RTree.ritems]
      · simp at hy; subst hy; simp [RTree.ritems]
    · have hkr : kr ≠ 2 * r.keyBound := by have := hlt kr (by simp [RTree.keys]); omega
      simp only [RTree.crossOn, fuseSteps, List.foldl_cons, List.foldl_nil, NormStep.fuse,
        List.filterMap_cons, List.filterMap_nil] at hy ⊢
      rcases hx with hx | rfl | rfl
      · simp only [RTree.ritems, List.mem_singleton] at hx
        subst hx
        simp [hkr] at hy
      · simp at hy
      · simp at hy; subst hy; simp [RTree.ritems]
    · simp only [RTree.crossOn, fuseSteps, List.foldl_nil, List.mem_singleton] at hy ⊢
      subst hy
      rcases hx with hx | rfl | rfl <;> simp_all [RTree.ritems]

end Steps

/-! ## The items after the contraction -/

/-- Two trees of a record with distinct keys that share a key are equal. -/
theorem eq_of_key_mem_rtrees {r : Record} (hn : (r.rtrees.flatMap RTree.keys).Nodup) {t t' : RTree}
    (ht : t ∈ r.rtrees) (ht' : t' ∈ r.rtrees) {κ : ℕ} (h : κ ∈ t.keys) (h' : κ ∈ t'.keys) : t = t' := by
  by_contra hne
  have hp := (List.nodup_flatMap.mp hn).2
  haveI : Std.Symm (Function.onFun List.Disjoint RTree.keys) := ⟨fun _ _ h => List.Disjoint.symm h⟩
  exact hp.forall ht ht' hne h h'

theorem relabel_of_not_mem {B : ℕ} {N : List ℕ} {it : RItem} (h : B + it.key ∉ N) : relabel B N it = it := by
  unfold relabel; rw [if_neg h]

section Run

variable {Kt : OpenKit} {K : RecordKit} {letters : List ℕ} {decs : Bool → List ℕ}
  {PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ} {Dt : Type} [Fintype Dt] [DecidableEq Dt]
  {r r₂ : Record} {nm : Naming} {st : OState Dt} {d : ℕ}

/-- **The items after the contraction with its cups are items of its trees.** -/
theorem M2Run.core_itemsOfTrees (hu : UInv Kt letters decs PM st) (hI : RunInv K r)
    (R : M2Run Kt K letters decs PM r nm d st) {r₁ : Record} (hA : M2RotAgree r r₁) (hI₁ : RunInvCore K r₁)
    (h : m2Core r₁ d = some r₂) : ∀ it ∈ r₂.allItems, it ∈ r₂.rtrees.flatMap RTree.ritems := by
  obtain ⟨-, hx₁, hx₁', -, -, hxx₁, -, -, -, -, -, -⟩ := R.geometry_of_agree hu hA
  have hzA : r₁.treeAt (r₁.m2Ra d) ≠ r₁.treeAt (r₁.m2z d) := (R.geometry_of_agree hu hA).2.2.2.2.1.1.symm
  have hzC : r₁.treeAt (r₁.graph.R (r₁.graph.L (r₁.m2z d))) ≠ r₁.treeAt (r₁.m2z d) :=
    (R.geometry_of_agree hu hA).2.2.2.2.1.2.symm
  have h₁ : (r₁.m2Tx d).Normal ∨ r₁.m2Tx d = .equality .nil := by
    rw [hA.m2Tx]; exact R.tx_vertexNormal hu hI
  have h₂ : (r₁.m2Tx' d).Normal ∨ r₁.m2Tx' d = .equality .nil := by
    rw [hA.m2Tx']; exact R.tx'_vertexNormal hu hI
  have hlt : ∀ κ ∈ (r₁.m2Tx d).keys, κ < 2 * r₁.keyBound := rerootAt_keys hx₁
  have hlt' : ∀ κ ∈ (r₁.m2Tx' d).keys, κ < 2 * r₁.keyBound := rerootAt_keys hx₁'
  set A := r₁.treeAt (r₁.m2Ra d) with hAdef
  set C := r₁.treeAt (r₁.graph.R (r₁.graph.L (r₁.m2z d))) with hCdef
  have hmA : A ∈ r₁.vertexTrees := treeAt_mem_d hx₁
  have hmC : C ∈ r₁.vertexTrees := treeAt_mem_d hx₁'
  have hAt : A.2 ∈ r₁.rtrees := treeAt_trees hx₁
  have hCt : C.2 ∈ r₁.rtrees := treeAt_trees hx₁'
  have hka : A.1 ≠ r₁.m2Ra d → r₁.graph.cornerNames.getD (r₁.m2Ra d) 0 ∈ A.2.cornerNames := by
    rw [hAdef, hA.treeAt, hA.m2Ra, hA.graph]; exact R.corner_in_ra hu
  have hkc : C.1 ≠ r₁.graph.R (r₁.graph.L (r₁.m2z d)) →
      r₁.graph.cornerNames.getD (r₁.graph.R (r₁.graph.L (r₁.m2z d))) 0 ∈ C.2.cornerNames := by
    rw [hCdef, hA.treeAt, hA.m2z, hA.graph]; exact R.corner_in_rc hu
  have pA := rerootAt_ritems_perm hI₁ hmA hmC hxx₁ hka
  have pC := rerootAt_ritems_perm hI₁ hmC hmA (Ne.symm hxx₁) hkc
  have fA := (rerootAt_keys_facts hI₁ (r₁.m2Ra d)).2
  have fC := (rerootAt_keys_facts hI₁ (r₁.graph.R (r₁.graph.L (r₁.m2z d)))).2
  have hn := hI₁.keysNodup
  -- a key of the old trees other than those of `x` and `x'` is no key of the re-rooted trees
  have hapart : ∀ t ∈ r₁.rtrees, t ≠ A.2 → t ≠ C.2 → ∀ κ ∈ t.keys,
      κ < r₁.keyBound ∧ κ ∉ (r₁.m2Tx d).keys ∧ r₁.keyBound + κ ∉ (r₁.m2Tx d).keys ++ (r₁.m2Tx' d).keys := by
    intro t ht hA' hC' κ hκ
    have hlt₀ : κ < r₁.keyBound := lt_keyBound_of_tree r₁ ht hκ
    refine ⟨hlt₀, fun hin => ?_, fun hin => ?_⟩
    · rcases fA κ hin with ⟨h1, -⟩ | ⟨κ', -, e⟩
      · exact hA' (eq_of_key_mem_rtrees hn ht hAt hκ h1)
      · omega
    · rcases List.mem_append.mp hin with hin | hin
      · rcases fA _ hin with ⟨-, h2⟩ | ⟨κ', h1, e⟩
        · omega
        · have : κ = κ' := by omega
          subst this; exact hA' (eq_of_key_mem_rtrees hn ht hAt hκ h1)
      · rcases fC _ hin with ⟨-, h2⟩ | ⟨κ', h1, e⟩
        · omega
        · have : κ = κ' := by omega
          subst this; exact hC' (eq_of_key_mem_rtrees hn ht hCt hκ h1)
  -- the items of the merged tree and of the kept trees are items after the move
  have hnf : ∀ y ∈ (r₁.m2Nf d).1.ritems, y ∈ r₂.rtrees.flatMap RTree.ritems := by
    intro y hy
    refine List.mem_flatMap.mpr ⟨(r₁.m2Nf d).1, ?_, hy⟩
    unfold Record.rtrees
    rw [m2Core_vertexTrees h]
    simp
  have htx' : ∀ y ∈ (r₁.m2Tx' d).ritems, y ∈ (r₁.m2Nf d).1.ritems := by
    intro y hy
    unfold Record.m2Nf m2Merge
    split
    · rw [(side_norm_items h₁ h₂ _).1]; exact List.mem_append_right _ hy
    · rw [(m2Raw_norm_items _ _ h₁ h₂ _).1]; exact List.mem_append_right _ hy
  have hsurv : ∀ t ∈ r₁.rtrees, t ≠ A.2 → t ≠ C.2 → ∀ y ∈ t.ritems, y ∈ r₂.rtrees.flatMap RTree.ritems := by
    intro t ht hA' hC' y hy
    have hp := R.trees_perm hu hI hA h
    have ht' : t ∈ (r₁.m2Nf d).1 :: r.trees := by
      refine List.mem_cons_of_mem _ ?_
      have e : r₁.rtrees = r.trees := hA.rtrees
      rw [← e]; exact ht
    have hm := hp.symm.subset ht'
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with (hm | hm | hm) | hm
    · exact List.mem_flatMap.mpr ⟨t, hm, hy⟩
    · exact absurd (by rw [hm, hAdef, hA.treeAt, hA.m2Ra]) hA'
    · exact absurd (by rw [hm, hCdef, hA.treeAt, hA.m2z, hA.graph]) hC'
    · unfold Record.m2ZDead at hm
      split_ifs at hm with hE
      · simp only [List.mem_singleton] at hm
        rw [hm, eq_of_isEmptyEquality hE] at hy
        simp [RTree.ritems, RForest.ritems] at hy
      · simp at hm
  intro it hit
  rw [m2Core_allItems h] at hit
  obtain ⟨x, hx, hy⟩ := mem_fuseSteps_single hit
  rcases mem_m2Pre hx with hxo | hxm | rfl | rfl
  · obtain ⟨o, ho, rfl⟩ := List.mem_map.mp hxo
    obtain ⟨t, ht, hot⟩ := List.mem_flatMap.mp (hI₁.itemsOfTrees o (mem_m2OldKept ho))
    have hkt := RTree.ritems_key_mem t o hot
    by_cases htA : t = A.2
    · have hmem : r₁.m2RelabItem d o ∈ (r₁.m2Tx d).ritems :=
        pA.symm.subset (List.mem_map_of_mem (by rw [← htA]; exact hot))
      exact hnf _ (m2St_merged h₁ h₂ hlt (Or.inl hmem) _ hy)
    by_cases htC : t = C.2
    · have hmem : r₁.m2RelabItem d o ∈ (r₁.m2Tx' d).ritems := by
        have := pC.symm.subset (List.mem_map_of_mem (f := relabel r₁.keyBound
          ((r₁.rerootAt r₁.keyBound (r₁.graph.R (r₁.graph.L (r₁.m2z d)))).keys ++
            (r₁.rerootAt r₁.keyBound (r₁.m2Ra d)).keys)) (by rw [← htC]; exact hot))
        rwa [relabel_append_comm] at this
      have hk2 := hlt' _ (RTree.ritems_key_mem _ _ hmem)
      have hnot : (r₁.m2RelabItem d o).key ∉ (r₁.m2Tx d).keys := by
        intro hin
        have hc := RTree.ritems_key_mem _ _ hmem
        rcases fA _ hin with ⟨h1, l1⟩ | ⟨κ₁, h1, e1⟩ <;> rcases fC _ hc with ⟨h2, l2⟩ | ⟨κ₂, h2, e2⟩
        · exact vertexTrees_keys_disjoint hI₁ hmA hmC hxx₁ h1 h2
        · omega
        · omega
        · have : κ₁ = κ₂ := by omega
          subst this; exact vertexTrees_keys_disjoint hI₁ hmA hmC hxx₁ h1 h2
      rw [m2St_untouched h₁ h₂ hk2 hnot, List.mem_singleton] at hy
      subst hy
      exact hnf _ (htx' _ hmem)
    · obtain ⟨l1, l2, l3⟩ := hapart t ht htA htC o.key hkt
      have hid : r₁.m2RelabItem d o = o := relabel_of_not_mem l3
      rw [hid, m2St_untouched h₁ h₂ (by omega) l2, List.mem_singleton] at hy
      subst hy
      exact hsurv t ht htA htC _ hot
  · obtain ⟨g, hg, hxg⟩ := List.mem_flatMap.mp hxm
    have hgt : g.2 ∈ r₁.rtrees := by
      rcases m2Fz_cases hg with hts | hz
      · exact List.mem_append_right _ hts
      · rw [hz]; exact List.mem_append_left _ (List.mem_map_of_mem (R.geometry_of_agree hu hA).2.2.2.1)
    have hkI : x.key ∈ r₁.m2IK d := intervalItems_key hxm
    have hgk := RTree.ritems_key_mem _ _ hxg
    have hneA : g.2 ≠ A.2 := fun e => m2IK_apart hI₁ hzA (e ▸ hgk) hkI
    have hneC : g.2 ≠ C.2 := fun e => m2IK_apart hI₁ hzC (e ▸ hgk) hkI
    obtain ⟨l1, l2, -⟩ := hapart g.2 hgt hneA hneC x.key hgk
    rw [m2St_untouched h₁ h₂ (by omega) l2, List.mem_singleton] at hy
    subst hy
    exact hsurv g.2 hgt hneA hneC _ hxg
  · exact hnf _ (m2St_merged h₁ h₂ hlt (Or.inr (Or.inl rfl)) _ hy)
  · exact hnf _ (m2St_merged h₁ h₂ hlt (Or.inr (Or.inr rfl)) _ hy)

/-- **The items after the contraction with its cups are keyed**: they are distinct and items of its trees. -/
theorem M2Run.core_itemsKeyed (hD : Denotes Kt K r nm st) (hu : UInv Kt letters decs PM st) (hI : RunInv K r)
    (R : M2Run Kt K letters decs PM r nm d st) {r₁ : Record} (hA : M2RotAgree r r₁) (hI₁ : RunInvCore K r₁)
    (h : m2Core r₁ d = some r₂) : r₂.ItemsKeyed := by
  obtain ⟨-, -, -, hz₁, -, -, -, hbc₁, -, -, -, -⟩ := R.geometry_of_agree hu hA
  have h₁ : (r₁.m2Tx d).Normal ∨ r₁.m2Tx d = .equality .nil := by
    rw [hA.m2Tx]; exact R.tx_vertexNormal hu hI
  have h₂ : (r₁.m2Tx' d).Normal ∨ r₁.m2Tx' d = .equality .nil := by
    rw [hA.m2Tx']; exact R.tx'_vertexNormal hu hI
  have hloc : ∀ it ∈ r₁.m2OldKept d, it.key ∉ intervalKeys (r₁.m2Fz d) := by
    intro it hit
    unfold Record.m2OldKept at hit
    obtain ⟨f, hf, hit⟩ := List.mem_flatMap.mp hit
    obtain ⟨f₀, hf₀, e⟩ : ∃ f₀ ∈ r.faces, (f₀.1, f₀.2.1) = (f.1, f.2.1) := by
      have hm : (f.1, f.2.1) ∈ r₁.faces.map (fun f => (f.1, f.2.1)) := List.mem_map_of_mem hf
      rw [hA.faces] at hm
      exact List.mem_map.mp hm
    have e1 : f₀.1 = f.1 := (Prod.mk.inj e).1
    have e2 : f₀.2.1 = f.2.1 := (Prod.mk.inj e).2
    have hfi : ∀ i, faceItems f i = faceItems f₀ i := by intro i; unfold faceItems; rw [e1, e2]
    obtain ⟨H1, H2⟩ := M2IntervalItemsAt hu hI.toCore hD R hf₀
    rw [hA.graph, hA.m2z, hA.stretchItems, ← e1] at hit
    simp only [hfi] at hit
    rw [hA.m2Fz]
    rcases List.mem_append.mp hit with h1 | h2
    · obtain ⟨i, hi, hit⟩ := List.mem_flatMap.mp h1
      rw [List.mem_filter] at hi
      rw [hfi] at hit
      exact (H1 i hi.1 hi.2 it hit).1
    · split_ifs at h2 with hc
      · by_cases hrc : r.graph.R (r.graph.L (r.m2z d)) ∈ f₀.1
        · exact (H2 hrc it h2).1
        · rw [faceItems_of_not_mem (hI.facesNodup.2.2 f₀ hf₀) hrc] at h2
          simp at h2
      · simp at h2
  exact itemsKeyed_of (m2Core_items_nodup hI₁ h hloc (m2Fz_keys_nodup hI₁ hz₁ hbc₁) (m2St_cases h₁ h₂))
    (R.core_itemsOfTrees hu hI hA hI₁ h)

end Run

end SymPlGH.Paper.Section14Record
