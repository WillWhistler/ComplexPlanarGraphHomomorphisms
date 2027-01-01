module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeafBoxedKeyAgree
public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeafBoxedKeys
public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeafPreBoxItemsNamed
public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeafRunsPostItems
public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeafPreBoxW
public import SymPlGH.Paper.Section14RecordMoveShadedLeafBoxKeys

/-!
# The runs of the shaded doubled leaf: the trees kept by the box (proof of Lemma 14.23)

Away from the final digon, an old item before the steps of the normal forms (an item of a face other than `W`, or of
the new entries of `W`), re-keyed, is an item of a tree after the re-rooting that the box keeps: its key is no key of
the closed tree of the leaf (`Record.sl_S_keys`), which holds the re-rooted tree of the leaf and, in its graft, the
trees of the stretches that the box takes away. So that tree is a tree both after the re-rooting and after the box
(`Record.slBox_common_tree`), and the two records agree on the key (`Record.slBox_sideAgree`) and on the string of
the item (`Record.slBox_itemWord`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item
open SymPlGH.Paper.Section14OpenUnmarked

/-- The keys of a tree of the right side are keys of the graft at `Q_y`. -/
theorem keys_ygR_right : ∀ (fs : List (Bool × RTree)) (ks : List ℕ) (ns : List (Option ℕ)) (f : Bool × RTree),
    f ∈ fs → f.1 = true → ∀ κ ∈ f.2.keys, κ ∈ (ygR fs ks ns).keys
  | [], _, _, _, hf, _, _, _ => by cases hf
  | g :: fs, ks, ns, f, hf, h1, κ, hκ => by
    unfold ygR
    by_cases hg : g.1 = true
    · rw [if_pos hg]
      rcases List.mem_cons.mp hf with rfl | hf
      · simp [RTree.keys, RForest.keys, hκ]
      · simp [RTree.keys, RForest.keys, keys_ygR_right fs ks ns f hf h1 κ hκ]
    · rw [if_neg hg]
      rcases List.mem_cons.mp hf with rfl | hf
      · exact absurd h1 hg
      · split
        · simp [RTree.keys, keys_ygR_right fs ks.tail ns.tail f hf h1 κ hκ]
        · exact keys_ygR_right fs ks.tail ns.tail f hf h1 κ hκ

/-- The keys of a tree of the left side are keys of the graft at `P_x`. -/
theorem keys_xgR_left (key : ℕ) (p : Option ℕ) (fs : List (Bool × RTree)) (f : Bool × RTree) (hf : f ∈ fs)
    (h1 : f.1 = false) : ∀ κ ∈ f.2.keys, κ ∈ (xgR key p fs).keys := by
  intro κ hκ
  have e : (RTree.equality (RForest.ofListS ((fs.filter fun f => !f.1).map Prod.snd))).keys = leftKeys fs := by
    simp only [RTree.keys, RForest.keys_ofListS, List.flatMap_map, leftKeys]
  have hm : κ ∈ leftKeys fs := List.mem_flatMap.mpr ⟨f, List.mem_filter.mpr ⟨hf, by simp [h1]⟩, hκ⟩
  cases p with
  | some p =>
    simp only [xgR, RTree.keys]
    rw [← e] at hm
    exact List.mem_cons_of_mem _ hm
  | none =>
    simp only [xgR]
    rw [e]; exact hm

namespace Record

section Common

variable {Kt : OpenKit} {K : RecordKit} {letters : List ℕ} {decs : Bool → List ℕ}
  {PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ} {Dt : Type} [Fintype Dt] [DecidableEq Dt]
  {K₂ : RecordKit} {Kt₂ : OpenKit} {letters₂ : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}
  (ops : KitFormOps K₂ Kt₂ letters₂ bank Gen) (scale : ℕ → ℕ)

/-- **An old item before the steps, re-keyed, is an item of a tree kept by the box** (see the head of the file). -/
theorem slBox_common_tree {r : Record} {d : ℕ} {nm : Naming} {e : Dt ≃ Fin r.graph.count} {st : OState Dt}
    (hd : DenotesE Kt K r nm e st) (hu : UInv Kt letters decs PM st) (hI : RunInv K r)
    (ha : Applies r .shadedLeaf d) (hfin : r.graph.slFinal d = false) (R : Record) (N : ℕ) {it : RItem}
    (hS : it ∈ r.slS d) (hit : it ∈ r.allItems) :
    ∃ T, T ∈ (r.slRr R d).trees ∧ T ∈ (r.slBoxRec ops scale R d N).trees ∧
      (relabel r.sbKeyBound (r.sbRrKeys d) it).key ∈ T.keys := by
  have hSh := slShape_of_denotes hd hu hI ha
  have hWE := slWEnds_of_denotes hd hu hI ha
  have hFF : r.graph.F (r.graph.F d) = d := by
    show r.graph.L (r.graph.R (r.graph.F d)) = d
    rw [hWE.RF]; exact ha.2.1
  obtain ⟨hκT, -⟩ := Record.sl_S_keys hd hu hI ha hfin it hS
  have hrl : relabel r.sbKeyBound (r.sbRrKeys d) it = r.slRR d it := Record.slRr_relabel hI hSh hit
  rw [← hrl] at hκT
  -- a tree after the re-rooting holds the key
  have rI := Record.slRr_rerootItems hI hSh R
  obtain ⟨t, ht, hti⟩ := List.mem_flatMap.mp (hI.itemsOfTrees it hit)
  obtain ⟨hc, hr⟩ := RTree.ritems_kn t it hti
  obtain ⟨T, hT, hκ⟩ : ∃ T ∈ (r.slRr R d).trees, (relabel r.sbKeyBound (r.sbRrKeys d) it).key ∈ T.keys := by
    rw [relabel_key_rerootKey]
    cases hs : it.side with
    | none =>
      obtain ⟨e', he⟩ := hr hs
      have hR : (it.key, it.node, e') ∈ Record.readoutItems (r.slR R) := List.mem_flatMap.mpr ⟨t, ht, he⟩
      obtain ⟨T, hT, hx⟩ := List.mem_flatMap.mp (rI.read_of hR)
      exact ⟨T, hT, readoutsKND_key hx⟩
    | some b =>
      have hC : (it.key, it.node) ∈ Record.crossingItems (r.slR R) := List.mem_flatMap.mpr ⟨t, ht, hc b hs⟩
      obtain ⟨T, hT, hx⟩ := List.mem_flatMap.mp (rI.cross_of hC)
      exact ⟨T, hT, crossingsKN_key hx⟩
  refine ⟨T, hT, ?_, hκ⟩
  -- the tree is kept by the box
  have hT' : T ∈ (r.sbRrTrees d).map Prod.snd ++ r.stretches.flatMap (fun s => s.2.map Prod.snd) := hT
  show T ∈ (r.slBoxTrees ops scale R d N).map Prod.snd ++ (r.slBoxStretches d).flatMap fun s => s.2.map Prod.snd
  have hTu : ∀ κ ∈ (if r.graph.slSide d then (r.slParts d).yg else (r.slParts d).xg).keys, κ ∈ (r.slTu₀ d).keys :=
    fun κ hm => by unfold Record.slTu₀; rw [keys_closedWith]; exact List.mem_append_right _ hm
  rcases List.mem_append.mp hT' with hv | hs
  · obtain ⟨v, hvm, rfl⟩ := List.mem_map.mp hv
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hvm
    refine List.mem_append_left _ ?_
    set li := if r.graph.slSide d then (r.sbParts d).iy else (r.sbParts d).ix with hli
    by_cases hkl : k = li
    · exfalso
      apply hκT
      have hget : (r.sbRrTrees d)[k] = (if r.graph.slSide d then (r.slParts d).vy else (r.slParts d).vx).1 := by
        rw [← List.getD_eq_getElem _ (0, .equality .nil) hk, hkl, hli]
        cases r.graph.slSide d
        · exact slRrTrees_getD_x hSh
        · exact slRrTrees_getD_y hSh
      unfold Record.slTu₀
      rw [keys_closedWith]
      refine List.mem_append_left _ ?_
      rw [← hget]; exact hκ
    · unfold Record.slBoxTrees
      simp only [List.map_append, List.mem_append]
      refine Or.inl (Or.inl (List.mem_map.mpr ⟨(r.sbRrTrees d)[k], ?_, rfl⟩))
      have hk' : k < ((r.sbRrTrees d).set li ((if r.graph.slSide d then (r.sbParts d).vy else
          (r.sbParts d).vx).1.1, .equality .nil)).length := by rw [List.length_set]; exact hk
      have := List.getElem_mem hk'
      rw [List.getElem_set_ne (Ne.symm hkl)] at this
      exact this
  · obtain ⟨s, hsS, hts⟩ := List.mem_flatMap.mp hs
    obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hts
    refine List.mem_append_right _ ?_
    by_cases hE : s.1 = r.graph.sbE₁ d ∨ s.1 = r.graph.sbE₂ d
    · by_cases hf1 : f.1 = r.graph.slSide d
      · exfalso
        have hkeep : ubKeep r.graph d s.1 = false := by
          cases hk : ubKeep r.graph d s.1 with
          | false => rfl
          | true =>
            exfalso
            obtain ⟨h₁, h₂, -, -⟩ := (ubKeep_iff _ _ _).mp hk
            rcases hE with hE | hE <;> rw [hE] at h₁ h₂ <;> simp only [DartCode.sbE₂, DartCode.sbE₁] at h₁ h₂ <;>
              split_ifs at h₁ h₂ <;> simp_all
        have hfJI : f ∈ (r.sbParts d).J ++ (r.sbParts d).I := hSh.removed.subset
          (List.mem_flatMap.mpr ⟨s, List.mem_filter.mpr ⟨hsS, by simp [hkeep]⟩, hf⟩)
        apply hκT
        apply hTu
        cases hside : r.graph.slSide d
        · rw [hside] at hf1
          simp only [Bool.false_eq_true, ↓reduceIte]
          exact keys_xgR_left _ _ _ f hfJI hf1 _ hκ
        · rw [hside] at hf1
          simp only [↓reduceIte]
          exact keys_ygR_right _ _ _ f hfJI hf1 _ hκ
      · refine List.mem_flatMap.mpr ⟨(s.1, s.2.filter fun g => g.1 != r.graph.slSide d), ?_, ?_⟩
        · unfold Record.slBoxStretches
          exact List.mem_map.mpr ⟨s, hsS, by simp [hE]⟩
        · exact List.mem_map_of_mem (List.mem_filter.mpr ⟨hf, by simpa using hf1⟩)
    · refine List.mem_flatMap.mpr ⟨s, ?_, List.mem_map_of_mem hf⟩
      unfold Record.slBoxStretches
      exact List.mem_map.mpr ⟨s, hsS, by simp [hE]⟩

/-- The trees after the re-rooting have distinct keys, when those of the record before the box do. -/
theorem slRr_keys_nodup {r R : Record} {d : ℕ} {R' : Record}
    (hP : ((r.slPreBox ops R' d).rtrees.flatMap RTree.keys).Nodup) :
    ((r.slRr R d).trees.flatMap RTree.keys).Nodup := by
  refine hP.sublist ?_
  show ((r.sbRrTrees d).map Prod.snd ++ r.stretches.flatMap fun s => s.2.map Prod.snd).flatMap RTree.keys |>.Sublist
    (((r.sbRrTrees d ++ r.sbNewCross d).map Prod.snd ++ r.stretches.flatMap fun s => s.2.map Prod.snd).flatMap
      RTree.keys)
  rw [List.map_append, List.flatMap_append, List.flatMap_append, List.flatMap_append]
  exact ((List.sublist_append_left _ _).append_right _)

/-- **An old item before the steps, re-keyed: the records after the re-rooting and after the box agree on its key.** -/
theorem slBox_sideAgree {r : Record} {d : ℕ} {nm : Naming} {e : Dt ≃ Fin r.graph.count} {st : OState Dt}
    (hd : DenotesE Kt K r nm e st) (hu : UInv Kt letters decs PM st) (hI : RunInv K r)
    (ha : Applies r .shadedLeaf d) (hfin : r.graph.slFinal d = false) (R : Record) (N : ℕ) {s : Record}
    (hst : s.trees = (r.slRr R d).trees) (hsp : s.program = R.program)
    (hP : ((r.slPreBox ops R d).rtrees.flatMap RTree.keys).Nodup) {it : RItem}
    (hS : it ∈ r.slS d) (hit : it ∈ r.allItems) :
    Record.SideAgree s (r.slBoxRec ops scale R d N) (relabel r.sbKeyBound (r.sbRrKeys d) it).key ∧
      (r.slBoxRec ops scale R d N).itemWord (relabel r.sbKeyBound (r.sbRrKeys d) it) =
        s.itemWord (relabel r.sbKeyBound (r.sbRrKeys d) it) := by
  obtain ⟨T, hT, hTB, hκ⟩ := slBox_common_tree ops scale hd hu hI ha hfin R N hS hit
  have hnd : (s.trees.flatMap RTree.keys).Nodup := by rw [hst]; exact slRr_keys_nodup ops hP
  have hndB : ((r.slBoxRec ops scale R d N).trees.flatMap RTree.keys).Nodup := slBoxRec_keys_nodup ops scale r R d N hP
  rw [← hst] at hT
  exact ⟨Record.sideAgree_of_common (by rw [hsp]; rfl) hnd hndB hT hTB hκ,
    Record.itemWord_of_common (by rw [hsp]; rfl) hnd hndB hT hTB hκ⟩

end Common

end Record

end SymPlGH.Paper.Section14Record
