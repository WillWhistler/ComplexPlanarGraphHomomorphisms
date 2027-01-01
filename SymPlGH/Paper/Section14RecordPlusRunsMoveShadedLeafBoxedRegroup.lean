module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeafRunsTangleTreeBoxedRuns
public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedPreItems
public import SymPlGH.Paper.Section14RecordPlusRunsLinks

/-!
# The runs of the shaded doubled leaf: the closed tree of the leaf as one tree (Lemma
14.39(d))

The record before the box (`Record.slPreBox`) and the record with the closed tree `tu₀` of the leaf as one tree
(`Record.slTreeRec`) have the same crossings, readout leaves and passages: `tu₀` is the re-rooted tree of the leaf
with its graft. For the leaf at `x` the graft is the crossing `2b` over the trees of the left side
(`xgR`). For the leaf at `y` it is the crossings of the trees of the left side and the trees of the right side
(`ygR`). These are trees of their own, or trees of the stretches `I` and `J`, before. So the step is a re-rooting
that renames nothing (`Record.slTreeRec_rerootItems`), and it keeps the runs of the diagram.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item

/-! ## Functions of trees that add up along forests -/

/-- **A function of trees that adds up along forests and crossings.** -/
structure TreeAdd {α : Type} (g : RTree → List α) : Prop where
  nil : g (.equality .nil) = []
  cons : ∀ t rest, g (.equality (.cons t rest)) = g t ++ g (.equality rest)
  cross : ∀ k p inv c, g (.crossing k p inv c) = g (.crossing k p inv (.equality .nil)) ++ g c

theorem treeAdd_crossT : TreeAdd RTree.crossT :=
  ⟨rfl, fun _ _ => rfl, fun k p inv c => by simp [RTree.crossT, RForest.crossT]⟩

theorem treeAdd_keys : TreeAdd RTree.keys :=
  ⟨rfl, fun _ _ => rfl, fun k p inv c => by simp [RTree.keys, RForest.keys]⟩

theorem treeAdd_readouts : TreeAdd RTree.readoutsKND :=
  ⟨rfl, fun _ _ => rfl, fun k p inv c => by simp [RTree.readoutsKND, RForest.readoutsKND]⟩

section Add

variable {α : Type} {g : RTree → List α}

theorem TreeAdd.ofList (hg : TreeAdd g) : ∀ ts : List RTree, g (.equality (RForest.ofListS ts)) = ts.flatMap g
  | [] => hg.nil
  | t :: ts => by rw [RForest.ofListS, hg.cons, TreeAdd.ofList hg ts]; rfl

theorem TreeAdd.closed (hg : TreeAdd g) (t u : RTree) : g (Section14Record.closedWith t u) = g t ++ g u := by
  unfold Section14Record.closedWith; rw [hg.cons, hg.cons, hg.nil, List.append_nil]

/-- The graft at `P_x`: the crossing `2b` (if any) over the trees of the left side. -/
theorem TreeAdd.xg (hg : TreeAdd g) (key : ℕ) (p : Option ℕ) (fs : List (Bool × RTree)) :
    (g (Section14Record.xgR key p fs)).Perm ((crossTreeOf key p).flatMap (g ∘ Prod.snd) ++
      ((fs.filter fun f => !f.1).map Prod.snd).flatMap g) := by
  cases p with
  | none => simp only [Section14Record.xgR, crossTreeOf, List.flatMap_nil, List.nil_append]; rw [hg.ofList]
  | some p =>
    simp only [Section14Record.xgR, crossTreeOf, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      Function.comp_apply]
    rw [hg.cross, hg.ofList] <;> exact List.Perm.refl _

/-- The graft at `Q_y`: the crossings of the trees of the left side and the trees of the right side. -/
theorem TreeAdd.yg [DecidableEq α] (hg : TreeAdd g) : ∀ (fs : List (Bool × RTree)) (ks : List ℕ) (ns : List (Option ℕ)),
    (g (Section14Record.ygR fs ks ns)).Perm ((sbStretchCross fs ks ns).flatMap (g ∘ Prod.snd) ++
      ((fs.filter fun f => f.1).map Prod.snd).flatMap g)
  | [], _, _ => by simp [Section14Record.ygR, sbStretchCross, hg.nil]
  | f :: fs, ks, ns => by
    unfold Section14Record.ygR sbStretchCross
    by_cases h : f.1
    · simp only [h, ↓reduceIte, List.filter_cons, List.map_cons, List.flatMap_cons]
      rw [hg.cons, hg.cons, hg.nil, List.append_nil]
      have ih := TreeAdd.yg hg fs ks ns
      exact (List.Perm.append_left _ ih).trans (by
        rw [List.perm_iff_count]; intro a; simp only [List.count_append]; omega)
    · simp only [h, Bool.false_eq_true, ↓reduceIte, List.filter_cons]
      cases ns.headD none with
      | none => exact TreeAdd.yg hg fs ks.tail ns.tail
      | some p =>
        simp only [List.flatMap_cons, Function.comp_apply]
        rw [hg.cross, List.append_assoc]
        exact List.Perm.append_left _ (TreeAdd.yg hg fs ks.tail ns.tail)

/-- The trees of stretches split: those kept by a test, and the others at two darts. -/
theorem TreeAdd.strs (hg : TreeAdd g) (keep : Bool × RTree → Bool) (E₁ E₂ : ℕ) :
    ∀ L : List (ℕ × List (Bool × RTree)),
    ((L.flatMap fun s => s.2.map Prod.snd).flatMap g).Perm
      (((L.map fun s => if s.1 = E₁ ∨ s.1 = E₂ then (s.1, s.2.filter keep) else s).flatMap
          fun s => s.2.map Prod.snd).flatMap g ++
        (L.flatMap fun s => if s.1 = E₁ ∨ s.1 = E₂ then (s.2.filter fun f => !keep f).map Prod.snd else []).flatMap g)
  | [] => by simp
  | s :: L => by
    have ih := TreeAdd.strs hg keep E₁ E₂ L
    simp only [List.flatMap_cons, List.map_cons, List.flatMap_append]
    by_cases hs : s.1 = E₁ ∨ s.1 = E₂
    · simp only [hs, ↓reduceIte]
      have hsplit : ((s.2.map Prod.snd).flatMap g).Perm
          (((s.2.filter keep).map Prod.snd).flatMap g ++ ((s.2.filter fun f => !keep f).map Prod.snd).flatMap g) := by
        rw [← List.flatMap_append, ← List.map_append]
        exact List.Perm.flatMap_right _ (List.Perm.map _ (List.filter_append_perm keep s.2).symm)
      refine (List.Perm.append hsplit ih).trans ?_
      simp only [List.append_assoc]
      refine List.Perm.append_left _ ?_
      refine (List.perm_append_comm).trans ?_
      simp only [List.append_assoc]
      refine List.Perm.append_left _ ?_
      exact List.perm_append_comm
    · simp only [hs, ↓reduceIte, List.flatMap_nil, List.nil_append, List.append_assoc]
      exact List.Perm.append_left _ ih

end Add

/-- The trees taken out of the stretches at two distinct darts of a list with distinct darts are those of the first
lookup and of the second. -/
theorem stretches_removed (keep : Bool × RTree → Bool) {E₁ E₂ : ℕ} (hE : E₁ ≠ E₂) :
    ∀ L : List (ℕ × List (Bool × RTree)), (L.map Prod.fst).Nodup →
    (L.flatMap fun s => if s.1 = E₁ ∨ s.1 = E₂ then (s.2.filter fun f => !keep f).map Prod.snd else []).Perm
      ((((L.lookup E₂).getD [] ++ (L.lookup E₁).getD []).filter fun f => !keep f).map Prod.snd)
  | [], _ => by simp [List.lookup]
  | s :: L, hnd => by
    obtain ⟨d, l⟩ := s
    simp only [List.map_cons, List.nodup_cons] at hnd
    have ih := stretches_removed keep hE L hnd.2
    have hnone : ∀ E, d = E → L.lookup E = none := fun E he => by
      subst he
      apply lookup_none_tb
      exact hnd.1
    simp only [List.flatMap_cons, List.lookup]
    by_cases h1 : d = E₁
    · subst h1
      have h2 : d ≠ E₂ := hE
      have e1 : (E₂ == d) = false := by simpa using fun h => h2 h.symm
      simp only [true_or, ↓reduceIte, beq_self_eq_true, e1, hnone d rfl, Option.getD_some, Option.getD_none,
        List.append_nil]
      refine (List.Perm.append_left _ ih).trans ?_
      simp only [hnone d rfl, Option.getD_none, List.append_nil, List.filter_append, List.map_append]
      exact List.perm_append_comm
    · by_cases h2 : d = E₂
      · subst h2
        have e1 : (E₁ == d) = false := by simpa using fun h => h1 h.symm
        simp only [or_true, ↓reduceIte, beq_self_eq_true, e1, hnone d rfl, Option.getD_some, Option.getD_none]
        refine (List.Perm.append_left _ ih).trans ?_
        simp only [hnone d rfl, Option.getD_none, List.nil_append, List.filter_append, List.map_append]
        exact List.Perm.refl _
      · have e1 : (E₁ == d) = false := by simpa using fun h => h1 h.symm
        have e2 : (E₂ == d) = false := by simpa using fun h => h2 h.symm
        simp only [h1, h2, or_self, ↓reduceIte, e1, e2, List.nil_append]
        exact ih

/-! ## Lookups in lists with the same entries -/

theorem lookup_iff_mem {β : Type} {k : ℕ} {v : β} : ∀ {l : List (ℕ × β)}, (l.map Prod.fst).Nodup →
    (l.lookup k = some v ↔ (k, v) ∈ l)
  | [], _ => by simp [List.lookup]
  | (a, b) :: l, hnd => by
    simp only [List.map_cons, List.nodup_cons] at hnd
    simp only [List.lookup, List.mem_cons, Prod.mk.injEq]
    by_cases hk : k = a
    · subst hk
      simp only [beq_self_eq_true, Option.some.injEq, true_and]
      constructor
      · rintro rfl; exact .inl rfl
      · rintro (rfl | h)
        · rfl
        · exact absurd (List.mem_map.mpr ⟨_, h, rfl⟩) hnd.1
    · have : (k == a) = false := by simpa using hk
      simp only [this, hk, false_and, false_or]
      exact lookup_iff_mem hnd.2

theorem lookup_perm {β : Type} {l₁ l₂ : List (ℕ × β)} (hp : l₁.Perm l₂) (hnd : (l₁.map Prod.fst).Nodup) (k : ℕ) :
    l₁.lookup k = l₂.lookup k := by
  have hnd₂ : (l₂.map Prod.fst).Nodup := (hp.map _).nodup_iff.mp hnd
  cases h₁ : l₁.lookup k with
  | none =>
    cases h₂ : l₂.lookup k with
    | none => rfl
    | some v =>
      have := hp.symm.mem_iff.mp ((lookup_iff_mem hnd₂).mp h₂)
      rw [(lookup_iff_mem hnd).mpr this] at h₁; cases h₁
  | some v =>
    exact ((lookup_iff_mem hnd₂).mpr (hp.mem_iff.mp ((lookup_iff_mem hnd).mp h₁))).symm

mutual
/-- The keys of the crossings of a tree are among its keys, in order. -/
theorem RTree.crossT_keys_sub : ∀ t : RTree, (t.crossT.map Prod.fst).Sublist t.keys
  | .equality cs => RForest.crossT_keys_sub cs
  | .crossing k p inv c => by
    simp only [RTree.crossT, RTree.keys, List.map_cons]
    exact (RTree.crossT_keys_sub c).cons₂ k
  | .readout _ _ _ _ => by simp [RTree.crossT]
  | .corner _ => by simp [RTree.crossT]

theorem RForest.crossT_keys_sub : ∀ cs : RForest, (cs.crossT.map Prod.fst).Sublist cs.keys
  | .nil => by simp [RForest.crossT]
  | .cons t rest => by
    simp only [RForest.crossT, RForest.keys, List.map_append]
    exact (RTree.crossT_keys_sub t).append (RForest.crossT_keys_sub rest)
end

theorem flatMap_crossT_keys_sub : ∀ L : List RTree,
    ((L.flatMap RTree.crossT).map Prod.fst).Sublist (L.flatMap RTree.keys)
  | [] => by simp
  | t :: L => by
    simp only [List.flatMap_cons, List.map_append]
    exact (RTree.crossT_keys_sub t).append (flatMap_crossT_keys_sub L)

theorem flatMap_crossingsKN_T (L : List RTree) :
    L.flatMap RTree.crossingsKN = (L.flatMap RTree.crossT).map fun c => (c.1, c.2.1) := by
  rw [List.map_flatMap]; congr 1; funext t; exact (RTree.crossT_kn t).symm

theorem flatMap_crossingsKI_T (L : List RTree) :
    L.flatMap RTree.crossingsKI = (L.flatMap RTree.crossT).map fun c => (c.1, c.2.2) := by
  rw [List.map_flatMap]; congr 1; funext t; exact (RTree.crossT_ki t).symm

namespace Record

/-! ## The record with the closed tree of the leaf as one tree -/

variable {K : RecordKit} {Kt : OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}
  (ops : KitFormOps K Kt letters bank Gen) (r R : Record) (d : ℕ)

/-- **The trees of the record before the box and of the record with the closed tree as one tree have the same
crossings and readout leaves**, for a function of trees that adds up along forests and crossings. -/
theorem slTreeRec_perm {α : Type} [DecidableEq α] {g : RTree → List α} (hg : TreeAdd g)
    (hidx : (r.sbRrTrees d)[r.slTuIdx d]? =
      some (r.slTuRoot d, (if r.graph.slSide d then (r.sbParts d).vy else (r.sbParts d).vx).1.2))
    (hdarts : (r.stretches.map Prod.fst).Nodup) (hE : r.graph.sbE₁ d ≠ r.graph.sbE₂ d) :
    ((r.slTreeRec ops R d).trees.flatMap g).Perm ((r.slPreBox ops R d).trees.flatMap g) := by
  obtain ⟨A, B, hl, hA⟩ := list_split_at hidx
  set vT := (if r.graph.slSide d then (r.sbParts d).vy else (r.sbParts d).vx).1.2 with hvT
  have hs : (r.sbRrTrees d).set (r.slTuIdx d) (r.slTuRoot d, r.slTu₀ d) = A ++ (r.slTuRoot d, r.slTu₀ d) :: B := by
    rw [hl, List.set_append_right _ _ (by omega), hA]; simp
  set keep : Bool × RTree → Bool := fun f => f.1 != r.graph.slSide d with hkeep
  have hst := TreeAdd.strs hg keep (r.graph.sbE₁ d) (r.graph.sbE₂ d) r.stretches
  have hrem := stretches_removed keep hE r.stretches hdarts
  have hI : (r.stretches.lookup (r.graph.sbE₁ d)).getD [] = (r.sbParts d).I := rfl
  have hJ : (r.stretches.lookup (r.graph.sbE₂ d)).getD [] = (r.sbParts d).J := rfl
  rw [hI, hJ] at hrem
  have htu : r.slTu₀ d = closedWith vT (if r.graph.slSide d then (r.sbParts d).yg else (r.sbParts d).xg) := by
    unfold slTu₀; rw [hvT]; cases r.graph.slSide d <;> rfl
  -- the two lists of trees
  have eS : (r.slPreBox ops R d).trees = (A.map Prod.snd ++ vT :: B.map Prod.snd) ++
      ((r.sbNewCross d).map Prod.snd ++ r.stretches.flatMap fun s => s.2.map Prod.snd) := by
    show ((r.sbRrTrees d ++ r.sbNewCross d).map Prod.snd ++ r.stretches.flatMap fun s => s.2.map Prod.snd) = _
    rw [hl]; simp
  have eS' : (r.slTreeRec ops R d).trees = (A.map Prod.snd ++ r.slTu₀ d :: B.map Prod.snd) ++
      ((r.slMidTrees d).map Prod.snd ++ (r.slBoxStretches d).flatMap fun s => s.2.map Prod.snd) := by
    show (((r.sbRrTrees d).set (r.slTuIdx d) (r.slTuRoot d, r.slTu₀ d) ++ r.slMidTrees d).map Prod.snd ++
      (r.slBoxStretches d).flatMap fun s => s.2.map Prod.snd) = _
    rw [hs]; simp
  rw [eS, eS']
  simp only [List.flatMap_append, List.flatMap_cons]
  rw [htu, hg.closed]
  rw [sbNewCross_eq]
  unfold slMidTrees slBoxStretches
  -- the stretches
  have hst' : ((r.stretches.flatMap fun (s : ℕ × List (Bool × RTree)) => s.2.map Prod.snd).flatMap g).Perm
      (((r.stretches.map fun (s : ℕ × List (Bool × RTree)) => if s.1 = r.graph.sbE₁ d ∨ s.1 = r.graph.sbE₂ d then
          (s.1, s.2.filter keep) else s).flatMap fun (s : ℕ × List (Bool × RTree)) => s.2.map Prod.snd).flatMap g ++
        ((((r.sbParts d).J ++ (r.sbParts d).I).filter fun f => !keep f).map Prod.snd).flatMap g) :=
    hst.trans (List.Perm.append_left _ (List.Perm.flatMap_right _ hrem))
  have hxg : (r.sbParts d).xg = Section14Record.xgR (2 * r.sbKeyBound) (r.sbParts d).sI.1 (r.sbJI d) := rfl
  have hyg : (r.sbParts d).yg = Section14Record.ygR (r.sbJI d) (r.sbLeftKeys d) (r.sbParts d).sL.1 := rfl
  rw [hxg, hyg]
  cases hside : r.graph.slSide d
  · -- the leaf at `x`
    have hk : ∀ f : Bool × RTree, (!keep f) = !f.1 := fun f => by
      obtain ⟨b, t⟩ := f; cases b <;> simp [hkeep, hside]
    simp only [hk] at hst'
    have hx := hg.xg (2 * r.sbKeyBound) (r.sbParts d).sI.1 (r.sbJI d)
    simp only [hside, Bool.false_eq_true, ↓reduceIte, List.map_append, List.flatMap_append, List.flatMap_map,
      Record.sbJI, Function.comp_def, List.filter_append, hkeep] at hx hst' ⊢
    rw [← Multiset.coe_eq_coe] at hx hst' ⊢
    simp only [← Multiset.coe_add] at hx hst' ⊢
    rw [hx, hst']
    abel
  · -- the leaf at `y`
    have hk : ∀ f : Bool × RTree, (!keep f) = f.1 := fun f => by
      obtain ⟨b, t⟩ := f; cases b <;> simp [hkeep, hside]
    simp only [hk] at hst'
    have hy := hg.yg (r.sbJI d) (r.sbLeftKeys d) (r.sbParts d).sL.1
    simp only [hside, ↓reduceIte, List.map_append, List.flatMap_append, List.flatMap_map,
      Record.sbJI, Function.comp_def, List.filter_append, hkeep] at hy hst' ⊢
    rw [← Multiset.coe_eq_coe] at hy hst' ⊢
    simp only [← Multiset.coe_add] at hy hst' ⊢
    rw [hy, hst']
    abel

/-- **The record before the box and the record with the closed tree of the leaf as one tree**: a re-rooting that
renames nothing. -/
theorem slTreeRec_rerootItems
    (hidx : (r.sbRrTrees d)[r.slTuIdx d]? =
      some (r.slTuRoot d, (if r.graph.slSide d then (r.sbParts d).vy else (r.sbParts d).vx).1.2))
    (hdarts : (r.stretches.map Prod.fst).Nodup) (hE : r.graph.sbE₁ d ≠ r.graph.sbE₂ d)
    (hkeys : ((r.slPreBox ops R d).trees.flatMap RTree.keys).Nodup) :
    Record.RerootItems (r.slPreBox ops R d).sbKeyBound [] (r.slPreBox ops R d) (r.slTreeRec ops R d) := by
  set S := r.slPreBox ops R d with hS
  have hpc := slTreeRec_perm ops r R d treeAdd_crossT hidx hdarts hE
  have hpr := slTreeRec_perm ops r R d treeAdd_readouts hidx hdarts hE
  have hpk := slTreeRec_perm ops r R d treeAdd_keys hidx hdarts hE
  have hk' : ((r.slTreeRec ops R d).trees.flatMap RTree.keys).Nodup := hpk.nodup_iff.mpr hkeys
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
        simp only [hkey, List.not_mem_nil, ite_false, Option.map_id']
        unfold Record.crossingInvs
        rw [flatMap_crossingsKI_T, flatMap_crossingsKI_T]
        refine lookup_perm (hpc.map _) ?_ κ
        rw [List.map_map]
        have hsub := flatMap_crossT_keys_sub (r.slTreeRec ops R d).trees
        exact List.Nodup.sublist (by simpa [Function.comp_def] using hsub) hk' }

end Record

end SymPlGH.Paper.Section14Record
