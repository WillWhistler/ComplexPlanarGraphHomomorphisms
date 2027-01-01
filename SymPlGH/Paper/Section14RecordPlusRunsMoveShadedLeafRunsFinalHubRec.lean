module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeafRunsFinalFirst
public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeafBoxedRegroup

/-!
# The final digon: the closed tree of the hub as one tree (Lemma 14.39(d))

After the first retirement of the final digon (`Record.slFin₁`, the leaf on the shore `R`), the closed tree `th₀` of
the hub is the re-rooted tree of the hub with the graft at `P_x`: the crossing `2b` over the trees of the left side.
These are a vertex tree, a tree of its own and trees of the stretches `I` and `J` of the record after the first
retirement. The record with `th₀` as one tree (`Record.slHubRec`) has the same crossings, readout leaves and passages
(`Record.slHubRec_perm`), so the step is a re-rooting that renames nothing (`Record.slHubRec_rerootItems`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item

variable {P : PlusData} {Cat : PlusCatalogue P} {K : RecordKit}
  {Kt : OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}

theorem lookup_map_snd_sl {β : Type} (G : ℕ → β → β) (k : ℕ) :
    ∀ l : List (ℕ × β), (l.map fun s => (s.1, G s.1 s.2)).lookup k = (l.lookup k).map (G k)
  | [] => rfl
  | (a, b) :: l => by
    simp only [List.map_cons, List.lookup]
    by_cases h : k = a
    · subst h; simp
    · have e : (k == a) = false := by simpa using h
      simp only [e]
      exact lookup_map_snd_sl G k l

namespace Record

/-- **The record after the first retirement with the closed tree of the hub as one tree**: the tree of the hub
replaced by its closed tree, the trees of the left side taken out of the stretches. -/
def slHubRec (ops : KitFormOps K Kt letters bank Gen) (scale : ℕ → ℕ) (r R : Record) (d N : ℕ) : Record :=
  { r.slFin₁ ops scale R d N with
    vertexTrees := ((r.sbRrTrees d).set (r.sbParts d).iy ((r.sbParts d).vy.1.1, .equality .nil)).set
      (r.sbParts d).ix ((r.sbParts d).vx.1.1, r.slTh₀ d)
    stretches := (r.slBoxStretches d).map fun s =>
      if s.1 = r.graph.sbE₁ d ∨ s.1 = r.graph.sbE₂ d then (s.1, s.2.filter fun _ => false) else s }

variable (ops : KitFormOps K Kt letters bank Gen) (scale : ℕ → ℕ) (r R : Record) (d N : ℕ)

/-- **The trees after the first retirement and with the closed tree of the hub as one tree have the same crossings
and readout leaves**, for a function of trees that adds up along forests and crossings. -/
theorem slHubRec_perm {α : Type} {g : RTree → List α} (hg : TreeAdd g) (hside : r.graph.slSide d = true)
    (hix : (r.sbParts d).ix < r.vertexTrees.length) (hne : (r.sbParts d).ix ≠ (r.sbParts d).iy)
    (hdarts : (r.stretches.map Prod.fst).Nodup) (hE : r.graph.sbE₁ d ≠ r.graph.sbE₂ d) :
    ((r.slHubRec ops scale R d N).trees.flatMap g).Perm ((r.slFin₁ ops scale R d N).trees.flatMap g) := by
  set V₀ := (r.sbRrTrees d).set (r.sbParts d).iy ((r.sbParts d).vy.1.1, RTree.equality .nil) with hV₀
  have hidx : V₀[(r.sbParts d).ix]? = some (r.sbParts d).vx.1 := by
    rw [hV₀, List.getElem?_set_ne (Ne.symm hne)]
    unfold sbRrTrees
    rw [List.getElem?_set_ne (Ne.symm hne), List.getElem?_set_self hix]
  obtain ⟨A, B, hl, hA⟩ := list_split_at hidx
  have hs : V₀.set (r.sbParts d).ix ((r.sbParts d).vx.1.1, r.slTh₀ d) =
      A ++ ((r.sbParts d).vx.1.1, r.slTh₀ d) :: B := by
    rw [hl, List.set_append_right _ _ (by omega), hA]; simp
  set keepL : Bool × RTree → Bool := fun f => f.1 != r.graph.slSide d with hkeepL
  set L := r.slBoxStretches d with hL
  set G : ℕ → List (Bool × RTree) → List (Bool × RTree) := fun k v =>
    if k = r.graph.sbE₁ d ∨ k = r.graph.sbE₂ d then v.filter keepL else v with hG
  have hLdef : L = r.stretches.map fun s => (s.1, G s.1 s.2) := by
    rw [hL]; unfold slBoxStretches
    refine List.map_congr_left fun s _ => ?_
    by_cases h : s.1 = r.graph.sbE₁ d ∨ s.1 = r.graph.sbE₂ d
    · simp only [h, if_true, hG, hkeepL]
    · simp only [h, if_false, hG]
  have hLk : (L.map Prod.fst).Nodup := by rw [hLdef, List.map_map]; exact hdarts
  have hst := TreeAdd.strs hg (fun _ => false) (r.graph.sbE₁ d) (r.graph.sbE₂ d) L
  have hrem := stretches_removed (fun _ => false) hE L hLk
  have hlk : ∀ k, k = r.graph.sbE₁ d ∨ k = r.graph.sbE₂ d →
      (L.lookup k).getD [] = ((r.stretches.lookup k).getD []).filter keepL := by
    intro k hk
    rw [hLdef, lookup_map_snd_sl G]
    cases r.stretches.lookup k <;> simp [hG, hk]
  rw [hlk _ (.inr rfl), hlk _ (.inl rfl)] at hrem
  have hI : (r.stretches.lookup (r.graph.sbE₁ d)).getD [] = (r.sbParts d).I := rfl
  have hJ : (r.stretches.lookup (r.graph.sbE₂ d)).getD [] = (r.sbParts d).J := rfl
  rw [hI, hJ] at hrem
  have hkL : ∀ f : Bool × RTree, keepL f = !f.1 := fun f => by
    simp only [hkeepL, hside]; cases f.1 <;> rfl
  have hkL' : keepL = fun f => !f.1 := funext hkL
  rw [hkL'] at hrem
  simp only [Bool.not_false, List.filter_true] at hrem hst
  have hJI_eq : r.sbJI d = (r.sbParts d).J ++ (r.sbParts d).I := rfl
  have hth : r.slTh₀ d = closedWith (r.sbParts d).vx.1.2
      (xgR (2 * r.sbKeyBound) (r.sbParts d).sI.1 (r.sbJI d)) := by
    unfold slTh₀; rw [hside]; rfl
  have eH : (r.slHubRec ops scale R d N).trees = (A.map Prod.snd ++ r.slTh₀ d :: B.map Prod.snd) ++
      ((L.map fun s => if s.1 = r.graph.sbE₁ d ∨ s.1 = r.graph.sbE₂ d then
        (s.1, s.2.filter fun _ => false) else s).flatMap fun s => s.2.map Prod.snd) := by
    show (V₀.set _ _).map Prod.snd ++ _ = _
    rw [hs]; simp only [List.map_append, List.map_cons]; rfl
  have hC : r.slBoxTrees₀ d = V₀ ++ crossTreeOf (2 * r.sbKeyBound) (r.sbParts d).sI.1 := by
    unfold slBoxTrees₀ crossTreeOf; rw [hside]; cases (r.sbParts d).sI.1 <;> rfl
  have eF : (r.slFin₁ ops scale R d N).trees = (A.map Prod.snd ++ (r.sbParts d).vx.1.2 :: B.map Prod.snd) ++
      ((crossTreeOf (2 * r.sbKeyBound) (r.sbParts d).sI.1).map Prod.snd ++ L.flatMap fun s => s.2.map Prod.snd) := by
    show (r.slBoxTrees₀ d).map Prod.snd ++ _ = _
    rw [hC, hl]; simp; rfl
  rw [eH, eF, hth, hJI_eq]
  have hx := hg.xg (2 * r.sbKeyBound) (r.sbParts d).sI.1 ((r.sbParts d).J ++ (r.sbParts d).I)
  have hst' := hst.trans (List.Perm.append_left _ (List.Perm.flatMap_right _ hrem))
  classical
  rw [List.perm_iff_count]; intro a
  have c1 := hx.count_eq a
  have c2 := hst'.count_eq a
  simp only [List.flatMap_append, List.flatMap_cons, List.count_append, hg.closed, List.flatMap_map,
    Function.comp_def, List.filter_append, List.map_append] at c1 c2 ⊢
  omega

/-- **The record after the first retirement and the record with the closed tree of the hub as one tree**: a
re-rooting that renames nothing. -/
theorem slHubRec_rerootItems (hside : r.graph.slSide d = true)
    (hix : (r.sbParts d).ix < r.vertexTrees.length) (hne : (r.sbParts d).ix ≠ (r.sbParts d).iy)
    (hdarts : (r.stretches.map Prod.fst).Nodup) (hE : r.graph.sbE₁ d ≠ r.graph.sbE₂ d)
    (hkeys : ((r.slFin₁ ops scale R d N).trees.flatMap RTree.keys).Nodup) :
    Record.RerootItems (r.slFin₁ ops scale R d N).sbKeyBound [] (r.slFin₁ ops scale R d N)
      (r.slHubRec ops scale R d N) := by
  set S := r.slFin₁ ops scale R d N with hS
  have hpc := slHubRec_perm ops scale r R d N treeAdd_crossT hside hix hne hdarts hE
  have hpr := slHubRec_perm ops scale r R d N treeAdd_readouts hside hix hne hdarts hE
  have hpk := slHubRec_perm ops scale r R d N treeAdd_keys hside hix hne hdarts hE
  have hk' : ((r.slHubRec ops scale R d N).trees.flatMap RTree.keys).Nodup := hpk.nodup_iff.mpr hkeys
  have hkey : ∀ κ, rerootKey S.sbKeyBound [] κ = κ := fun κ => by simp [rerootKey]
  have hB : ∀ κ ∈ S.trees.flatMap RTree.keys, κ < S.sbKeyBound := fun κ hκ =>
    lt_foldr_max_succ _ κ (List.mem_append_left _ hκ)
  refine
    { program := rfl
      exprs := rfl
      forms := rfl
      faces := by
        show S.faces = S.faces.map fun f => (f.1, f.2.1.map (List.map (relabel S.sbKeyBound [])), f.2.2)
        have hrl : relabel S.sbKeyBound [] = id := by funext it; simp [relabel]
        rw [hrl]; simp
      itemKeys := fun it hit => lt_foldr_max_succ _ _ (List.mem_append_right _ (List.mem_map.mpr ⟨it, hit, rfl⟩))
      crossKeys := fun x hx => by
        unfold Record.crossingItems at hx
        obtain ⟨b, hb, hbx⟩ := List.mem_flatMap.mp hx
        exact hB _ (List.mem_flatMap.mpr ⟨b, hb, RTree.crossKey_mem b x hbx⟩)
      readKeys := fun x hx => by
        unfold Record.readoutItems at hx
        obtain ⟨b, hb, hbx⟩ := List.mem_flatMap.mp hx
        exact hB _ (List.mem_flatMap.mpr ⟨b, hb, RTree.readKey_mem b x hbx⟩)
      crossings := fun x => by
        simp only [hkey]
        unfold Record.crossingItems
        rw [flatMap_crossingsKN_T, flatMap_crossingsKN_T]
        constructor
        · intro h; exact ⟨x, (hpc.map _).mem_iff.mp h, rfl⟩
        · rintro ⟨y, hy, rfl⟩; exact (hpc.map _).mem_iff.mpr hy
      readouts := fun x => by
        simp only [hkey]
        unfold Record.readoutItems
        constructor
        · intro h; exact ⟨x, hpr.mem_iff.mp h, rfl⟩
        · rintro ⟨y, hy, rfl⟩; exact hpr.mem_iff.mpr hy
      invs := fun κ _ => by
        simp only [hkey, List.not_mem_nil, if_false, Option.map_id']
        unfold Record.crossingInvs
        rw [flatMap_crossingsKI_T, flatMap_crossingsKI_T]
        refine lookup_perm (hpc.map _) ?_ κ
        rw [List.map_map]
        have hsub := flatMap_crossT_keys_sub (r.slHubRec ops scale R d N).trees
        exact List.Nodup.sublist (by simpa [Function.comp_def] using hsub) hk' }

end Record

end SymPlGH.Paper.Section14Record
