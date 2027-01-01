module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveM2Relab
public import SymPlGH.Paper.Section14RecordMoveM2AssemblyCounts

/-!
# The trees of the record with the neighbours of the contraction re-rooted (Lemma 14.8, Lemma 14.23)

The re-rooted record (`Record.m2Relab`) has the trees of the record with the trees of `x` and `x'` re-rooted in their
place (`M2Run.m2Relab_trees_perm`), so a function of the trees takes on it the values on the trees of the record with
those values exchanged (`M2Run.m2Relab_flatMap`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Source SymPlGH.Decision.Even.Open
open SymPlGH.Paper.Section14OpenUnmarked

variable {Kt : OpenKit} {K : RecordKit} {letters : List ℕ} {decs : Bool → List ℕ}
  {PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ} {Dt : Type} [Fintype Dt] [DecidableEq Dt]
  {r : Record} {nm : Naming} {st : OState Dt} {d : ℕ}

/-- **The trees of the re-rooted record**: the trees of `x` and `x'` re-rooted in place of the old ones. -/
theorem M2Run.m2Relab_trees_perm (hu : UInv Kt letters decs PM st) (R : M2Run Kt K letters decs PM r nm d st) :
    ((r.m2Relab d).trees ++ [(r.treeAt (r.m2Ra d)).2, (r.treeAt (r.graph.R (r.graph.L (r.m2z d)))).2]).Perm
      (r.m2Tx d :: r.m2Tx' d :: r.trees) := by
  classical
  set x := r.treeAt (r.m2Ra d) with hx
  set x' := r.treeAt (r.graph.R (r.graph.L (r.m2z d))) with hx'
  set z := r.treeAt (r.m2z d) with hz
  set rest := r.vertexTrees.filter fun v => !(r.atVertex v.1 (r.graph.R (r.m2z d)) || v.1 == r.m2z d ||
    r.atVertex v.1 (r.graph.R (r.graph.L (r.m2z d)))) with hrest
  have pV : r.vertexTrees.Perm (x :: x' :: z :: rest) := R.vertexTrees_perm hu
  have hfst := R.fst_nodup hu
  have hnd : (x :: x' :: z :: rest).Nodup := pV.nodup_iff.mp (hfst.of_map _)
  have hmem : ∀ v ∈ x :: x' :: z :: rest, v ∈ r.vertexTrees := fun v hv => pV.symm.subset hv
  have hne : ∀ v ∈ x :: x' :: z :: rest, ∀ w ∈ x :: x' :: z :: rest, v ≠ w → v.1 ≠ w.1 := fun v hv w hw h e =>
    h (List.inj_on_of_nodup_map hfst (hmem v hv) (hmem w hw) e)
  set g : ℕ × RTree → ℕ × RTree := fun v =>
    if v.1 = x.1 then (v.1, r.m2Tx d) else if v.1 = x'.1 then (v.1, r.m2Tx' d) else v with hg
  have hnd' := hnd
  simp only [List.nodup_cons, List.mem_cons, not_or] at hnd'
  have gx : g x = (x.1, r.m2Tx d) := by simp [hg]
  have gx' : g x' = (x'.1, r.m2Tx' d) := by
    have : x'.1 ≠ x.1 := hne x' (by simp) x (by simp) (Ne.symm hnd'.1.1)
    simp [hg, this]
  have gother : ∀ v ∈ z :: rest, g v = v := by
    intro v hv
    have hv' : v ∈ x :: x' :: z :: rest := List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hv)
    have h1 : v.1 ≠ x.1 := hne v hv' x (by simp) (by
      rintro rfl; exact (List.nodup_cons.mp hnd).1 (List.mem_cons_of_mem _ hv))
    have h2 : v.1 ≠ x'.1 := hne v hv' x' (by simp) (by
      rintro rfl; exact (List.nodup_cons.mp (List.nodup_cons.mp hnd).2).1 hv)
    simp [hg, h1, h2]
  have hrv : (r.m2Relab d).vertexTrees = r.vertexTrees.map g := rfl
  have pG : ((r.m2Relab d).vertexTrees.map Prod.snd).Perm (r.m2Tx d :: r.m2Tx' d :: z.2 :: rest.map Prod.snd) := by
    rw [hrv, List.map_map]
    refine (pV.map _).trans (List.Perm.of_eq ?_)
    simp only [List.map_cons, Function.comp_apply, gx, gx', gother z List.mem_cons_self]
    congr 3
    exact List.map_congr_left fun v hv => by
      simp only [Function.comp_apply, gother v (List.mem_cons_of_mem _ hv)]
  have pT : (r.vertexTrees.map Prod.snd).Perm (x.2 :: x'.2 :: z.2 :: rest.map Prod.snd) := pV.map _
  have hs : (r.m2Relab d).stretches = r.stretches := rfl
  unfold Record.trees
  rw [hs]
  refine perm_of_counts_m2a fun t => ?_
  have c₁ := pG.count_eq t
  have c₂ := pT.count_eq t
  simp only [List.count_append, List.count_cons, List.count_nil] at c₁ c₂ ⊢
  split_ifs at c₁ c₂ ⊢ <;> omega

/-- **A function of the trees on the re-rooted record**: with its values on the trees of `x` and `x'`, its values on
the re-rooted trees of `x` and `x'` and on the trees of the record. -/
theorem M2Run.m2Relab_flatMap {α : Type} (hu : UInv Kt letters decs PM st) (R : M2Run Kt K letters decs PM r nm d st)
    (f : RTree → List α) :
    ((r.m2Relab d).trees.flatMap f ++ f (r.treeAt (r.m2Ra d)).2 ++
        f (r.treeAt (r.graph.R (r.graph.L (r.m2z d)))).2).Perm
      (f (r.m2Tx d) ++ f (r.m2Tx' d) ++ r.trees.flatMap f) := by
  have p := (R.m2Relab_trees_perm hu).flatMap_right f
  simp only [List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil] at p
  simpa only [List.append_assoc] using p

end SymPlGH.Paper.Section14Record
