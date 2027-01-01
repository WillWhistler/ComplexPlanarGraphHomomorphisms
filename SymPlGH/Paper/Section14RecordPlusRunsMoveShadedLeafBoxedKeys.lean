module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeafBoxedBoxFace

/-!
# The runs of the shaded doubled leaf: the keys of the trees after the box (proof of Lemma 14.23)

The trees after the box other than the fresh crossings are trees before the box, or emptied, in the same order, so
their keys are keys of the trees before the box, in order; the fresh crossings have distinct keys above them. So the
trees after the box have distinct keys when the trees before the box do (`Record.slBoxRec_keys_nodup`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item

theorem flatMap_set_sublist_sl {α β : Type} (f : α → List β) {x : α} (hx : f x = []) :
    ∀ (l : List α) (i : ℕ), ((l.set i x).flatMap f).Sublist (l.flatMap f)
  | [], _ => by simp
  | a :: l, 0 => by
    simp only [List.set_cons_zero, List.flatMap_cons, hx, List.nil_append]; exact List.sublist_append_right _ _
  | a :: l, i + 1 => by
    simp only [List.set_cons_succ, List.flatMap_cons]
    exact (List.Sublist.refl _).append (flatMap_set_sublist_sl f hx l i)

theorem flatMap_sublist_pointwise_sl {α β : Type} (f g : α → List β) (h : ∀ a, (f a).Sublist (g a)) :
    ∀ l : List α, (l.flatMap f).Sublist (l.flatMap g)
  | [] => by simp
  | a :: l => by simp only [List.flatMap_cons]; exact (h a).append (flatMap_sublist_pointwise_sl f g h l)

theorem flatMap_sublist_of_sublist_sl {α β : Type} (f : α → List β) {l₁ l₂ : List α} (h : l₁.Sublist l₂) :
    (l₁.flatMap f).Sublist (l₂.flatMap f) := by
  induction h with
  | slnil => exact List.Sublist.refl _
  | cons a _ ih => simp only [List.flatMap_cons]; exact ih.trans (List.sublist_append_right _ _)
  | cons_cons a _ ih => simp only [List.flatMap_cons]; exact (List.Sublist.refl _).append ih

theorem flatMap_assoc_sl {α β γ : Type} (l : List α) (g : α → List β) (f : β → List γ) :
    (l.flatMap g).flatMap f = l.flatMap fun a => (g a).flatMap f := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [List.flatMap_append, ih]

namespace Record

variable {K : RecordKit} {Kt : OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}
  (ops : KitFormOps K Kt letters bank Gen) (scale : ℕ → ℕ) (r R : Record) (d N : ℕ)

theorem slMidTrees_sublist : ((r.slMidTrees d).map Prod.snd).Sublist ((r.sbNewCross d).map Prod.snd) := by
  rw [sbNewCross_eq]
  unfold slMidTrees
  split
  · rw [List.map_append]; exact List.sublist_append_left _ _
  · rw [List.map_append]; exact List.sublist_append_right _ _

/-- **The keys of the trees after the box other than the fresh crossings** are keys of the trees before the box, in
order. -/
theorem slBoxRec_keys₀_sublist :
    ((((r.sbRrTrees d).set (r.slTuIdx d) (r.slTuRoot d, .equality .nil) ++ r.slMidTrees d).map Prod.snd ++
        (r.slBoxStretches d).flatMap (fun s => s.2.map Prod.snd)).flatMap RTree.keys).Sublist
      ((r.slPreBox ops R d).rtrees.flatMap RTree.keys) := by
  show List.Sublist _ (((r.sbRrTrees d ++ r.sbNewCross d).map Prod.snd ++
    r.stretches.flatMap (fun s => s.2.map Prod.snd)).flatMap RTree.keys)
  simp only [List.map_append, List.flatMap_append]
  refine ((List.Sublist.append ?_ ?_).append ?_)
  · rw [List.map_set]
    exact flatMap_set_sublist_sl RTree.keys (by simp [RTree.keys, RForest.keys]) _ _
  · exact flatMap_sublist_of_sublist_sl _ (slMidTrees_sublist r d)
  · unfold slBoxStretches
    rw [List.flatMap_map]
    rw [flatMap_assoc_sl, flatMap_assoc_sl]
    refine flatMap_sublist_pointwise_sl _ _ (fun s => ?_) _
    split
    · exact flatMap_sublist_of_sublist_sl _ (List.Sublist.map _ List.filter_sublist)
    · exact List.Sublist.refl _

/-- **The trees after the box have distinct keys** when the trees before the box do. -/
theorem slBoxRec_keys_nodup (hP : ((r.slPreBox ops R d).rtrees.flatMap RTree.keys).Nodup) :
    ((r.slBoxRec ops scale R d N).rtrees.flatMap RTree.keys).Nodup := by
  set A := ((r.sbRrTrees d).set (r.slTuIdx d) (r.slTuRoot d, .equality .nil) ++ r.slMidTrees d).map Prod.snd
  set S := (r.slBoxStretches d).flatMap (fun s => s.2.map Prod.snd)
  set F := (r.slBoxPs ops scale R d N).map (fun x => RTree.crossing x.1 x.2 true (.equality .nil))
  have e : (r.slBoxRec ops scale R d N).rtrees = A ++ F ++ S := by
    show (r.slBoxTrees ops scale R d N).map Prod.snd ++ _ = _
    rw [slBoxTrees_eq, List.map_append, List.map_map]; rfl
  have hF : F.flatMap RTree.keys = (r.slBoxPs ops scale R d N).map Prod.fst := by
    simp only [F, List.flatMap_map]
    induction (r.slBoxPs ops scale R d N) with
    | nil => rfl
    | cons x l ih =>
      simp only [List.flatMap_cons, List.map_cons] at ih ⊢
      rw [ih]; simp [RTree.keys, RForest.keys]
  have hsub := slBoxRec_keys₀_sublist ops r R d
  have h₀ : ((A ++ S).flatMap RTree.keys).Nodup := List.Nodup.sublist hsub hP
  rw [e]
  have hperm : ((A ++ F ++ S).flatMap RTree.keys).Perm ((A ++ S).flatMap RTree.keys ++ F.flatMap RTree.keys) := by
    simp only [List.flatMap_append, List.append_assoc]
    exact List.Perm.append_left _ List.perm_append_comm
  refine hperm.nodup_iff.mpr (List.nodup_append.mpr ⟨h₀, ?_, ?_⟩)
  · rw [hF]; exact slBoxPs_keys_nodup ops scale r R d N
  · intro a ha b hb hab
    subst hab
    rw [hF] at hb
    have hge := slBoxPs_key_ge ops scale r R d N hb
    have hlt := slPreBox_key_lt ops r R d (hsub.subset ha)
    omega

end Record

end SymPlGH.Paper.Section14Record
