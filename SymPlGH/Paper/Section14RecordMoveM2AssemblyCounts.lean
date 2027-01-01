module

public import SymPlGH.Paper.Section14RecordMoveM2AssemblyMerged
public import SymPlGH.Paper.Section14RecordMoveM2DenotesRest
public import SymPlGH.Paper.Section14RecordMoveM2DenotesFringes

/-!
# The trees after the contraction, counted (Lemma 14.8)

After the contraction at `d`, the trees of the record are, up to order, the merged tree, the other vertex trees, the
old hanging trees and the tree of `z`, which hangs in the moved interval (`M2Run.trees_perm`): the vertex trees lose
the three trees of `x`, `z`, `x'` (`M2Run.vertexTrees_perm`), and the stretches lose those of the four removed darts,
two of which lie on unshaded faces and have none, and gain the moved interval at `a` (`M2Run.stretches_perm`).
Re-rooting and the normal form keep the corner leaves and the readout leaves, so the trees keep their corner leaves,
readout leaves and leaves, and there are two vertex trees fewer (`M2Run.m2Core_counts`). With four darts fewer this
keeps the identity `2 (corners + vertices) = darts` and gives the bounds of a move (`M2Run.m2Core_bounds`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.Source SymPlGH.Decision.Even.Open
open SymPlGH.Paper.Section14OpenUnmarked

attribute [local instance low] Classical.propDecidable

/-! ## Lists -/

theorem perm_of_counts_m2a {α : Type} [DecidableEq α] {l₁ l₂ : List α} (h : ∀ a, l₁.count a = l₂.count a) :
    l₁.Perm l₂ := List.perm_iff_count.mpr h

/-- A flat map that reads `A` at one entry `k` of a list without repetitions, where `g` reads nothing. -/
theorem flatMap_ite_perm_m2a {α β : Type} [DecidableEq α] [DecidableEq β] (A : List β) (g : α → List β) (k : α) :
    ∀ l : List α, l.Nodup → k ∈ l → g k = [] →
      (l.flatMap fun i => if i = k then A else g i).Perm (A ++ l.flatMap g)
  | [], _, h, _ => absurd h List.not_mem_nil
  | j :: l, hnd, hk, hg => by
    obtain ⟨hjl, hnd'⟩ := List.nodup_cons.mp hnd
    simp only [List.flatMap_cons]
    by_cases hj : j = k
    · subst hj
      rw [if_pos rfl, hg, List.nil_append]
      refine List.Perm.append_left _ (List.Perm.of_eq (List.flatMap_congr fun i hi => ?_))
      rw [if_neg (fun (e : i = j) => hjl (e ▸ hi))]
    · rw [if_neg hj]
      have hkl : k ∈ l := by
        rcases List.mem_cons.mp hk with h | h
        · exact absurd h.symm hj
        · exact h
      have ih := flatMap_ite_perm_m2a A g k l hnd' hkl hg
      refine perm_of_counts_m2a fun a => ?_
      have := ih.count_eq a
      simp only [List.count_append] at this ⊢
      omega

theorem flatMap_append_perm_m2a {α β : Type} [DecidableEq β] (f g : α → List β) :
    ∀ l : List α, (l.flatMap fun i => f i ++ g i).Perm (l.flatMap f ++ l.flatMap g)
  | [] => by simp
  | j :: l => by
    have ih := flatMap_append_perm_m2a f g l
    refine perm_of_counts_m2a fun a => ?_
    have := ih.count_eq a
    simp only [List.flatMap_cons, List.count_append] at this ⊢
    omega

theorem lookup_none_of_not_mem {β : Type} {a : ℕ} : ∀ {S : List (ℕ × β)}, a ∉ S.map Prod.fst → S.lookup a = none
  | [], _ => rfl
  | (k, v) :: S, h => by
    have hak : a ≠ k := fun e => h (by simp [e])
    have : (a == k) = false := by simpa using hak
    rw [List.lookup_cons, this]
    exact lookup_none_of_not_mem fun hm => h (List.mem_cons_of_mem _ hm)

/-- **The hanging trees read off by the darts**: with distinct darts below `n`, reading the stretch of every dart
below `n` lists the hanging trees. -/
theorem flatMap_lookup_perm (n : ℕ) :
    ∀ S : List (ℕ × List (Bool × RTree)), (S.map Prod.fst).Nodup → (∀ s ∈ S, s.1 < n) →
      ((List.range n).flatMap fun i => ((S.lookup i).getD []).map Prod.snd).Perm
        (S.flatMap fun s => s.2.map Prod.snd)
  | [], _, _ => by simp
  | (k, v) :: S, hnd, hlt => by
    obtain ⟨hkS, hnd'⟩ := List.nodup_cons.mp hnd
    have hkn : k < n := hlt (k, v) List.mem_cons_self
    have ih := flatMap_lookup_perm n S hnd' fun s hs => hlt s (List.mem_cons_of_mem _ hs)
    have e : (fun i => ((((k, v) :: S).lookup i).getD []).map Prod.snd) =
        fun i => if i = k then v.map Prod.snd else ((S.lookup i).getD []).map Prod.snd := by
      funext i
      rw [List.lookup_cons]
      by_cases hi : i = k
      · subst hi; simp
      · have : (i == k) = false := by simpa using hi
        rw [this, if_neg hi]
    rw [e]
    have h₁ := flatMap_ite_perm_m2a (v.map Prod.snd) (fun i => ((S.lookup i).getD []).map Prod.snd) k (List.range n)
      List.nodup_range (List.mem_range.mpr hkn) (by rw [lookup_none_of_not_mem hkS]; rfl)
    refine h₁.trans ?_
    simp only [List.flatMap_cons]
    exact ih.append_left _

theorem roots_sublist_flatten {Dt : Type} :
    ∀ L : List (VRec Dt), (L.map VRec.root).Sublist (L.map fun v => v.root :: v.ds).flatten
  | [] => List.Sublist.slnil
  | w :: L => by
    simp only [List.map_cons, List.flatten_cons, List.cons_append]
    exact ((roots_sublist_flatten L).trans (List.sublist_append_right _ _)).cons₂ _

theorem forall₂_map_fst {Dt : Type} {P : VRec Dt → ℕ × RTree → Prop} {f : VRec Dt → ℕ}
    (hP : ∀ v w, P v w → f v = w.1) :
    ∀ {vs : List (VRec Dt)} {ws : List (ℕ × RTree)}, List.Forall₂ P vs ws → ws.map Prod.fst = vs.map f
  | _, _, .nil => rfl
  | _, _, .cons h hs => by simp only [List.map_cons, hP _ _ h, forall₂_map_fst hP hs]

/-! ## The darts of the contraction on the state -/

section Darts

variable {Dt : Type} [Fintype Dt] [DecidableEq Dt] {S : PermutationSystem Dt} (C : S.CheckerboardColouring)
  {marked : Dt → Prop} {x₀ : Dt} (move : M2At S marked x₀) (hb : C.faceColour (S.left x₀) = true)
include C move hb

/-- **The darts of the contraction are distinct**: `z`, `L z`, `b = R z`, `rc = R (L z)`, and `a = R ra` is none of
them. -/
theorem m2_darts_distinct :
    [x₀, S.left x₀, S.right x₀, S.right (S.left x₀)].Nodup ∧
    S.right (S.left⁻¹ (S.right x₀)) ∉ [x₀, S.left x₀, S.right x₀, S.right (S.left x₀)] := by
  have f₀ : C.faceColour x₀ = false := by
    have := C.colour_at_next_vertex x₀; rw [hb] at this; simpa using this.symm
  have fR : C.faceColour (S.right x₀) = true := by rw [C.colourAcrossEdge, f₀]; rfl
  have fc : C.faceColour (S.right (S.left x₀)) = false := by rw [C.colourAcrossEdge, hb]; rfl
  have hmate := fun x => C.mate_at_differentVertex x
  have inv : ∀ x, S.right (S.right x) = x := fun x => C.pairInvolutive x
  have n₁ : x₀ ≠ S.left x₀ := fun e => by rw [← e, f₀] at hb; exact absurd hb (by decide)
  have n₂ : x₀ ≠ S.right x₀ := fun e => by rw [← e, f₀] at fR; exact absurd fR (by decide)
  have n₃ : x₀ ≠ S.right (S.left x₀) := fun e =>
    hmate (S.left x₀) (by rw [← e]; exact ⟨-1, by simp⟩)
  have n₄ : S.left x₀ ≠ S.right x₀ := fun e => hmate x₀ (by rw [← e]; exact ⟨1, by simp⟩)
  have n₅ : S.left x₀ ≠ S.right (S.left x₀) := fun e => by rw [← e, hb] at fc; exact absurd fc (by decide)
  have n₆ : S.right x₀ ≠ S.right (S.left x₀) := fun e => by rw [← e, fR] at fc; exact absurd fc (by decide)
  refine ⟨by simp [n₁, n₂, n₃, n₄, n₅, n₆], ?_⟩
  have hLy : S.left (S.left⁻¹ (S.right x₀)) = S.right x₀ := by simp
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
  refine ⟨fun e => ?_, fun e => ?_, fun e => ?_, fun e => ?_⟩
  · have h0 : S.left⁻¹ (S.right x₀) = S.right x₀ := by rw [← inv (S.left⁻¹ (S.right x₀)), e]
    have h1 := C.colour_at_next_vertex (S.left⁻¹ (S.right x₀))
    rw [hLy, h0] at h1
    cases hc : C.faceColour (S.right x₀) <;> simp [hc] at h1
  · have h0 : S.left⁻¹ (S.right x₀) = S.right (S.left x₀) := by rw [← inv (S.left⁻¹ (S.right x₀)), e]
    exact move.2.2 ⟨-1, by rw [← h0]; simp⟩
  · have h0 : S.left⁻¹ (S.right x₀) = x₀ := by rw [← inv (S.left⁻¹ (S.right x₀)), e, inv]
    exact n₄ (by rw [← hLy, h0])
  · have h0 : S.left⁻¹ (S.right x₀) = S.left x₀ := by rw [← inv (S.left⁻¹ (S.right x₀)), e, inv]
    exact hmate x₀ ⟨2, by rw [← hLy, h0]; simp [zpow_two, pow_two]⟩

end Darts

variable {Kt : OpenKit} {K : RecordKit} {letters : List ℕ} {decs : Bool → List ℕ}
  {PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ} {Dt : Type} [Fintype Dt] [DecidableEq Dt]
  {r r' : Record} {nm : Naming} {st : OState Dt} {d : ℕ}

/-- The tree of `z` when it hangs in the moved interval: none when it is a leg that ends nowhere. -/
def Record.m2ZHang (r : Record) (d : ℕ) : List RTree :=
  if (r.treeAt (r.m2z d)).2.isEmptyEquality then [] else [(r.treeAt (r.m2z d)).2]

/-- The tree of `z` when it is a leg that ends nowhere. -/
def Record.m2ZDead (r : Record) (d : ℕ) : List RTree :=
  if (r.treeAt (r.m2z d)).2.isEmptyEquality then [(r.treeAt (r.m2z d)).2] else []

theorem eq_of_isEmptyEquality : ∀ {t : RTree}, t.isEmptyEquality = true → t = .equality .nil
  | .equality .nil, _ => rfl

/-! ## The vertex trees -/

/-- The vertex trees have distinct roots. -/
theorem M2Run.fst_nodup (hu : UInv Kt letters decs PM st) (R : M2Run Kt K letters decs PM r nm d st) :
    (r.vertexTrees.map Prod.fst).Nodup := by
  obtain ⟨vs, hvs, hF⟩ := R.hV
  rw [forall₂_map_fst (f := fun v => (R.e v.root).val) (fun v w h => h.1) hF]
  have flat : (st.verts.map fun v => v.root :: v.ds).flatten.Nodup := by
    have h := hu.records.vertNodup
    rw [List.flatMap_def, List.map_map] at h
    exact h
  have hr : (vs.map VRec.root).Nodup :=
    ((hvs.map VRec.root).nodup_iff).mpr (flat.sublist (roots_sublist_flatten _))
  rw [show (vs.map fun v => (R.e v.root).val) = (vs.map VRec.root).map fun x => (R.e x).val by
    rw [List.map_map]; rfl]
  exact hr.map fun a b e => R.e.injective (Fin.ext e)

/-- A vertex tree stands for a vertex record of the state, rooted at its root. -/
theorem M2Run.vert_of_entry (R : M2Run Kt K letters decs PM r nm d st) {w : ℕ × RTree} (hw : w ∈ r.vertexTrees) :
    ∃ v ∈ st.verts, (R.e v.root).val = w.1 := by
  obtain ⟨vs, hvs, hF⟩ := R.hV
  obtain ⟨v, hv, h⟩ := exists_forall₂_left_of_mem hF w hw
  exact ⟨v, hvs.subset hv, h.1⟩

/-- **A vertex tree whose record holds a dart is the tree found at that dart.** -/
theorem M2Run.entry_of_dart (hu : UInv Kt letters decs PM st) (R : M2Run Kt K letters decs PM r nm d st)
    {w : ℕ × RTree} (hw : w ∈ r.vertexTrees) {v : VRec Dt} (hv : v ∈ st.verts) (hvw : (R.e v.root).val = w.1)
    {y : Dt} (hy : y ∈ v.root :: v.ds) : w = r.treeAt (R.e y) := by
  obtain ⟨v', hv', hyv', hmem, hroot, -⟩ := R.treeAt_spec hu y
  have := uinv_vert_unique hu hv hv' hy hyv'
  subst this
  exact List.inj_on_of_nodup_map (R.fst_nodup hu) hw hmem (by rw [← hvw, hroot])

/-- A dart on the vertex cycle of a record lies in it. -/
theorem uinv_mem_of_mem_sameCycle (hu : UInv Kt letters decs PM st) {v : VRec Dt} (hv : v ∈ st.verts) {y y' : Dt}
    (hy : y ∈ v.root :: v.ds) (h : st.S.left.SameCycle y y') : y' ∈ v.root :: v.ds := by
  have cyc : IsCycleList st.S.left⁻¹ (v.root :: v.ds) :=
    hu.records.vertCycle (v.root, v.ds) (List.mem_map.mpr ⟨v, hv, rfl⟩)
  exact uinv_mem_vert_of_sameCycle hu hv
    ((Equiv.Perm.sameCycle_inv.mp (cyc.sameCycle_of_mem List.mem_cons_self hy)).trans h)

/-- **The vertex trees are those of `x`, `x'` and `z`, and the others.** -/
theorem M2Run.vertexTrees_perm (hu : UInv Kt letters decs PM st) (R : M2Run Kt K letters decs PM r nm d st) :
    r.vertexTrees.Perm (r.treeAt (r.m2Ra d) :: r.treeAt (r.graph.R (r.graph.L (r.m2z d))) :: r.treeAt (r.m2z d) ::
      r.vertexTrees.filter fun v => !(r.atVertex v.1 (r.graph.R (r.m2z d)) || v.1 == r.m2z d ||
        r.atVertex v.1 (r.graph.R (r.graph.L (r.m2z d))))) := by
  have hea : r.m2Ra d = (R.e (st.S.left⁻¹ (st.S.right R.x₀))).val := by
    unfold Record.m2Ra
    rw [← R.hx, m2ra_enum r.graph R.e R.hL R.hR]
  have hec : r.graph.R (r.graph.L (r.m2z d)) = (R.e (st.S.right (st.S.left R.x₀))).val := by
    rw [← R.hx, enum_right r.graph R.e R.hR, enum_left r.graph R.e R.hL]
  have heb : r.graph.R (r.m2z d) = (R.e (st.S.right R.x₀)).val := by
    rw [← R.hx, enum_right r.graph R.e R.hR]
  have hyab : st.S.left.SameCycle (st.S.left⁻¹ (st.S.right R.x₀)) (st.S.right R.x₀) := ⟨1, by simp⟩
  obtain ⟨-, hza, hzc, hac⟩ := R.vertexTrees_three hu
  obtain ⟨hzm, hz1⟩ := R.treeAt_z hu
  let q : ℕ × RTree → Bool := fun v => r.atVertex v.1 (r.graph.R (r.m2z d)) || v.1 == r.m2z d ||
    r.atVertex v.1 (r.graph.R (r.graph.L (r.m2z d)))
  have hnd : r.vertexTrees.Nodup := (R.fst_nodup hu).of_map _
  have hq : (r.vertexTrees.filter q).Perm
      [r.treeAt (r.m2Ra d), r.treeAt (r.graph.R (r.graph.L (r.m2z d))), r.treeAt (r.m2z d)] := by
    refine (List.perm_ext_iff_of_nodup (hnd.filter _) ?_).mpr fun w => ?_
    · simp only [Record.m2Ra]
      exact List.nodup_cons.mpr ⟨by simp [hac, Ne.symm hza], List.nodup_cons.mpr ⟨by simp [Ne.symm hzc], List.nodup_singleton _⟩⟩
    rw [List.mem_filter]
    constructor
    · rintro ⟨hw, hqw⟩
      obtain ⟨v, hv, hvw⟩ := R.vert_of_entry hw
      simp only [q, Bool.or_eq_true, beq_iff_eq] at hqw
      simp only [List.mem_cons, List.not_mem_nil, or_false]
      rcases hqw with (h₁ | h₂) | h₃
      · rw [heb, ← hvw, R.atVertex_iff hu hv] at h₁
        left
        rw [hea]
        exact R.entry_of_dart hu hw hv hvw (uinv_mem_of_mem_sameCycle hu hv h₁ hyab.symm)
      · right; right
        exact List.inj_on_of_nodup_map (R.fst_nodup hu) hw hzm (by rw [h₂, hz1])
      · rw [hec, ← hvw, R.atVertex_iff hu hv] at h₃
        right; left
        rw [hec]
        exact R.entry_of_dart hu hw hv hvw h₃
    · intro hw
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl | rfl
      · obtain ⟨v, hv, hyv, hmem, hroot, -⟩ := R.treeAt_spec hu (st.S.left⁻¹ (st.S.right R.x₀))
        rw [hea]
        refine ⟨hmem, ?_⟩
        simp only [q, Bool.or_eq_true]
        left; left
        rw [heb, ← hroot, R.atVertex_iff hu hv]
        exact uinv_mem_of_mem_sameCycle hu hv hyv hyab
      · rw [hec]
        refine ⟨(R.treeAt_mem hu _).1, ?_⟩
        simp only [q, Bool.or_eq_true]
        right
        rw [hec]
        exact (R.treeAt_mem hu _).2
      · refine ⟨hzm, ?_⟩
        simp only [q, Bool.or_eq_true, beq_iff_eq]
        left; right; exact hz1
  exact (List.filter_append_perm q r.vertexTrees).symm.trans (hq.append_right _)

theorem flatMap_filter_and {α β : Type} (p q : α → Bool) (g : α → List β) (hg : ∀ a, q a = false → g a = []) :
    ∀ l : List α, (l.filter fun a => p a && q a).flatMap g = (l.filter p).flatMap g
  | [] => rfl
  | a :: l => by
    have ih := flatMap_filter_and p q g hg l
    cases hq : q a
    · cases hp : p a <;> simp [hp, hq, ih, hg a hq]
    · cases hp : p a <;> simp [hp, hq, ih]

/-! ## The hanging trees -/

/-- **The hanging trees after the contraction** are the old hanging trees and the tree of `z`. -/
theorem M2Run.stretches_perm (hI : RunInv K r) (R : M2Run Kt K letters decs PM r nm d st) {r₁ : Record}
    (hA : M2RotAgree r r₁) (h : m2Core r₁ d = some r') :
    (r'.stretches.flatMap fun s => s.2.map Prod.snd).Perm
      ((r.stretches.flatMap fun s => s.2.map Prod.snd) ++ r.m2ZHang d) := by
  have hbl : st.C.faceColour (st.S.left R.x₀) = true := R.black
  obtain ⟨hnd4, ha4⟩ := m2_darts_distinct st.C R.move hbl
  have hz : r.m2z d = (R.e R.x₀).val := R.hx.symm
  have hLz : r.graph.L (r.m2z d) = (R.e (st.S.left R.x₀)).val := by rw [hz, enum_left r.graph R.e R.hL]
  have hb : r.graph.R (r.m2z d) = (R.e (st.S.right R.x₀)).val := by rw [hz, enum_right r.graph R.e R.hR]
  have hrc : r.graph.R (r.graph.L (r.m2z d)) = (R.e (st.S.right (st.S.left R.x₀))).val := by
    rw [hLz, enum_right r.graph R.e R.hR]
  have ha : r.graph.R (r.m2Ra d) = (R.e (st.S.right (st.S.left⁻¹ (st.S.right R.x₀)))).val := by
    unfold Record.m2Ra
    rw [hz, m2ra_enum r.graph R.e R.hL R.hR, enum_right r.graph R.e R.hR]
  have inj : ∀ x y : Dt, (R.e x).val = (R.e y).val → x = y := fun x y e => R.e.injective (Fin.ext e)
  -- no stretch at the two darts on unshaded faces
  have f₀ : st.C.faceColour R.x₀ = false := by
    have := st.C.colour_at_next_vertex R.x₀; rw [hbl] at this; simpa using this.symm
  have fc : st.C.faceColour (st.S.right (st.S.left R.x₀)) = false := by rw [st.C.colourAcrossEdge, hbl]; rfl
  have hnone : ∀ x : Dt, st.C.faceColour x = false → r.stretchOf (R.e x).val = [] := by
    intro x hx
    unfold Record.stretchOf
    rw [lookup_none_of_not_mem]
    · rfl
    · intro hm
      obtain ⟨s, hs, hs1⟩ := List.mem_map.mp hm
      have := hI.stretchesShaded s hs
      rw [hs1, ← R.hC, hx] at this
      exact absurd this (by decide)
  have hkeep4 : ((List.range r.graph.count).filter fun i => !r.graph.m2Keep (r.m2z d) i).Perm
      [r.m2z d, r.graph.L (r.m2z d), r.graph.R (r.m2z d), r.graph.R (r.graph.L (r.m2z d))] := by
    refine (List.perm_ext_iff_of_nodup (List.nodup_range.filter _) ?_).mpr fun i => ?_
    · rw [hrc, hb, hLz, hz]
      have := hnd4.map (f := fun x => (R.e x).val) (fun x y e => inj x y e)
      simpa using this
    · rw [List.mem_filter, List.mem_range]
      have hk := r.graph.m2Keep_iff (r.m2z d) i
      simp only [List.mem_cons, List.not_mem_nil, or_false]
      constructor
      · rintro ⟨-, hi⟩
        by_contra hne
        simp only [not_or] at hne
        have := hk.mpr hne
        simp [this] at hi
      · intro hi
        refine ⟨?_, ?_⟩
        · rcases hi with rfl | rfl | rfl | rfl
          · rw [hz]; exact (R.e _).isLt
          · rw [hLz]; exact (R.e _).isLt
          · rw [hb]; exact (R.e _).isLt
          · rw [hrc]; exact (R.e _).isLt
        · cases hki : r.graph.m2Keep (r.m2z d) i
          · rfl
          · have := hk.mp hki; tauto
  have haK : r.graph.R (r.m2Ra d) ∈ (List.range r.graph.count).filter (r.graph.m2Keep (r.m2z d)) := by
    rw [List.mem_filter, List.mem_range, ha]
    refine ⟨(R.e _).isLt, decide_eq_true ((r.graph.m2Keep_iff _ _).mpr ?_) |> fun h => by simpa using h⟩
    rw [hrc, hb, hLz, hz]
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at ha4
    exact ⟨fun e => ha4.1 (inj _ _ e), fun e => ha4.2.1 (inj _ _ e), fun e => ha4.2.2.1 (inj _ _ e),
      fun e => ha4.2.2.2 (inj _ _ e)⟩
  have hsa : r.graph.shadedAt (r.graph.R (r.m2Ra d)) = true := by
    rw [ha, DartCode.shadedAt, ← R.hC]; exact R.faceColour_a
  have hsh : ∀ i, r.graph.shadedAt i = false →
      ((r.stretchOf i ++ if i = r.graph.R (r.m2Ra d) then r.m2Fz d else []).map Prod.snd) = [] := by
    intro i hi
    have hne : i ≠ r.graph.R (r.m2Ra d) := by rintro rfl; rw [hsa] at hi; exact absurd hi (by decide)
    have hs : r.stretchOf i = [] := by
      unfold Record.stretchOf
      rw [lookup_none_of_not_mem]
      · rfl
      · intro hm
        obtain ⟨s, hs, hs1⟩ := List.mem_map.mp hm
        have := hI.stretchesShaded s hs
        rw [hs1] at this
        rw [DartCode.shadedAt, this] at hi
        exact absurd hi (by decide)
    simp [hs, hne]
  rw [m2Core_stretches h, hA.m2Ra, hA.m2Fz, hA.m2z, hA.graph, hA.stretchOf]
  simp only [List.flatMap_map]
  rw [flatMap_filter_and (r.graph.m2Keep (r.m2z d)) r.graph.shadedAt _ hsh]
  simp only [List.map_append]
  have p₁ := flatMap_append_perm_m2a (fun i => (r.stretchOf i).map Prod.snd)
    (fun i => (if i = r.graph.R (r.m2Ra d) then r.m2Fz d else []).map Prod.snd)
    ((List.range r.graph.count).filter (r.graph.m2Keep (r.m2z d)))
  have p₂ : (((List.range r.graph.count).filter (r.graph.m2Keep (r.m2z d))).flatMap fun i =>
      (if i = r.graph.R (r.m2Ra d) then r.m2Fz d else []).map Prod.snd).Perm ((r.m2Fz d).map Prod.snd) := by
    have := flatMap_ite_perm_m2a ((r.m2Fz d).map Prod.snd) (fun _ => ([] : List RTree)) (r.graph.R (r.m2Ra d))
      _ (List.nodup_range.filter _) haK rfl
    have e0 : ∀ l : List ℕ, (l.flatMap fun _ => ([] : List RTree)) = [] := fun l => by
      induction l <;> simp_all
    rw [e0, List.append_nil] at this
    refine List.Perm.trans (List.Perm.of_eq (List.flatMap_congr fun i _ => ?_)) this
    split_ifs <;> rfl
  have p₃ := flatMap_lookup_perm r.graph.count r.stretches hI.stretchesKeyed.1 hI.stretchesKeyed.2
  have p₄ := (List.filter_append_perm (r.graph.m2Keep (r.m2z d)) (List.range r.graph.count)).flatMap_right
    (fun i => (r.stretchOf i).map Prod.snd)
  have p₅ := hkeep4.flatMap_right (fun i => (r.stretchOf i).map Prod.snd)
  have e₀ : r.stretchOf (r.m2z d) = [] := by rw [hz]; exact hnone _ f₀
  have e₁ : r.stretchOf (r.graph.R (r.graph.L (r.m2z d))) = [] := by rw [hrc]; exact hnone _ fc
  have eF : (r.m2Fz d).map Prod.snd = (r.stretchOf (r.graph.R (r.m2z d))).map Prod.snd ++
      r.m2ZHang d ++ (r.stretchOf (r.graph.L (r.m2z d))).map Prod.snd := by
    unfold Record.m2ZHang
    simp only [Record.m2Fz, Record.m2Interval, List.map_append]
    split_ifs <;> simp
  have hst : ∀ i, (r.stretchOf i).map Prod.snd = ((r.stretches.lookup i).getD []).map Prod.snd := fun i => rfl
  refine perm_of_counts_m2a fun t => ?_
  have c₁ := p₁.count_eq t
  have c₂ := p₂.count_eq t
  have c₃ := p₃.count_eq t
  have c₄ := p₄.count_eq t
  have c₅ := p₅.count_eq t
  rw [eF] at c₂
  simp only [← hst] at c₃
  simp only [List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil, e₀, e₁, List.map_nil,
    List.count_append, List.nil_append] at c₁ c₂ c₃ c₄ c₅ ⊢
  omega

/-! ## All trees -/

/-- **The trees after the contraction**, with the trees of the two neighbours, are the merged tree and the trees of
the record. -/
theorem M2Run.trees_perm (hu : UInv Kt letters decs PM st) (hI : RunInv K r)
    (R : M2Run Kt K letters decs PM r nm d st) {r₁ : Record} (hA : M2RotAgree r r₁) (h : m2Core r₁ d = some r') :
    (r'.trees ++ [(r.treeAt (r.m2Ra d)).2, (r.treeAt (r.graph.R (r.graph.L (r.m2z d)))).2] ++ r.m2ZDead d).Perm
      ((r₁.m2Nf d).1 :: r.trees) := by
  have pV := (R.vertexTrees_perm hu).map Prod.snd
  have pS := R.stretches_perm hI hA h
  unfold Record.trees
  rw [m2Core_vertexTrees h, hA.m2Ra, hA.m2z, hA.graph, hA.vertexTrees, hA.atVertex]
  refine perm_of_counts_m2a fun t => ?_
  have c₁ := pV.count_eq t
  have c₂ := pS.count_eq t
  have c₃ : (r.m2ZHang d).count t + (r.m2ZDead d).count t = [(r.treeAt (r.m2z d)).2].count t := by
    unfold Record.m2ZHang Record.m2ZDead
    split_ifs <;> simp
  simp only [List.map_cons, List.map_map, List.cons_append, List.count_cons, List.count_append, List.count_nil,
    Function.comp_def] at c₁ c₂ c₃ ⊢
  simp only [show ∀ L : List (ℕ × RTree), L.map (fun x => x.2) = L.map Prod.snd from fun L => rfl] at c₁ c₂ ⊢
  split_ifs at c₁ c₂ c₃ ⊢ <;> omega

/-- Sums over the trees after the contraction. -/
theorem M2Run.trees_sum (hu : UInv Kt letters decs PM st) (hI : RunInv K r)
    (R : M2Run Kt K letters decs PM r nm d st) {r₁ : Record} (hA : M2RotAgree r r₁) (h : m2Core r₁ d = some r')
    (f : RTree → ℕ) :
    (r'.trees.map f).sum + f (r.treeAt (r.m2Ra d)).2 + f (r.treeAt (r.graph.R (r.graph.L (r.m2z d)))).2 +
      ((r.m2ZDead d).map f).sum = f (r₁.m2Nf d).1 + (r.trees.map f).sum := by
  have := ((R.trees_perm hu hI hA h).map f).sum_eq
  simp only [List.map_append, List.map_cons, List.map_nil, List.sum_append, List.sum_cons, List.sum_nil] at this
  omega

/-! ## Leaves of the merged tree -/

theorem rerootAt_corners {r : Record} {B j : ℕ}
    (hk : (r.treeAt j).1 ≠ j → r.graph.cornerNames.getD j 0 ∈ (r.treeAt j).2.cornerNames) :
    (r.rerootAt B j).corners = (r.treeAt j).2.corners := by
  unfold Record.rerootAt
  split
  · rfl
  · have := RTree.corners_rerootIn_counts B _ _ (.corner (r.graph.cornerNames.getD (r.treeAt j).1 0)) (hk ‹_›)
    simp only [RTree.corners] at this
    omega

theorem rerootAt_readouts {r : Record} {B j : ℕ}
    (hk : (r.treeAt j).1 ≠ j → r.graph.cornerNames.getD j 0 ∈ (r.treeAt j).2.cornerNames) :
    (r.rerootAt B j).readouts = (r.treeAt j).2.readouts := by
  unfold Record.rerootAt
  split
  · rfl
  · have := RTree.readouts_rerootIn B _ _ (.corner (r.graph.cornerNames.getD (r.treeAt j).1 0)) (hk ‹_›)
    simp only [RTree.readoutKeys, List.length_nil] at this
    simp only [RTree.readouts]
    omega

/-- **The merged tree has the corner and readout leaves of the trees of the two neighbours.** -/
theorem M2Run.m2Nf_leaves (hu : UInv Kt letters decs PM st) (R : M2Run Kt K letters decs PM r nm d st)
    {r₁ : Record} (hA : M2RotAgree r r₁) :
    (r₁.m2Nf d).1.corners = (r.treeAt (r.m2Ra d)).2.corners + (r.treeAt (r.graph.R (r.graph.L (r.m2z d)))).2.corners ∧
    (r₁.m2Nf d).1.readouts =
      (r.treeAt (r.m2Ra d)).2.readouts + (r.treeAt (r.graph.R (r.graph.L (r.m2z d)))).2.readouts := by
  obtain ⟨-, -, -, -, -, hc, hr⟩ := RTree.norm_counts
    (m2Merge (intervalPieces (r₁.m2Fz d)) (2 * r₁.keyBound) (r₁.m2Wy d).2 (r₁.m2Tx d) (r₁.m2Tx' d))
    ((r₁.m2Wy d).1, 2 * r₁.keyBound + 1)
  have ha₁ := rerootAt_corners (B := r.keyBound) (j := r.m2Ra d) (R.corner_in_ra hu)
  have hc₁ := rerootAt_corners (B := r.keyBound) (R.corner_in_rc hu)
  have ha₂ := rerootAt_readouts (B := r.keyBound) (j := r.m2Ra d) (R.corner_in_ra hu)
  have hc₂ := rerootAt_readouts (B := r.keyBound) (R.corner_in_rc hu)
  have e₁ : r₁.m2Tx d = r.rerootAt r.keyBound (r.m2Ra d) := hA.m2Tx d
  have e₂ : r₁.m2Tx' d = r.rerootAt r.keyBound (r.graph.R (r.graph.L (r.m2z d))) := hA.m2Tx' d
  unfold Record.m2Nf
  refine ⟨?_, ?_⟩
  · rw [hc]
    unfold m2Merge
    rw [e₁, e₂]
    split_ifs <;> simp only [m2Raw, RTree.corners, RForest.corners, Nat.add_zero] <;> rw [ha₁, hc₁]
  · simp only [RTree.readouts] at ha₂ hc₂ ⊢
    rw [hr]
    unfold m2Merge
    rw [e₁, e₂]
    split_ifs <;> simp only [m2Raw, RTree.readoutKeys, RForest.readoutKeys, List.append_nil, List.length_append] <;>
      rw [ha₂, hc₂]

/-! ## The counts -/

/-- **The counts after the contraction**: as many corner leaves, readout leaves and leaves, two vertex trees and four
darts fewer. -/
theorem M2Run.m2Core_counts (hu : UInv Kt letters decs PM st) (hI : RunInv K r)
    (R : M2Run Kt K letters decs PM r nm d st) {r₁ : Record} (hA : M2RotAgree r r₁) (h : m2Core r₁ d = some r') :
    r'.treeCorners = r.treeCorners ∧ r'.treeReadouts = r.treeReadouts ∧ r'.treeLeaves = r.treeLeaves ∧
      r'.vertexTrees.length + 2 = r.vertexTrees.length ∧ r'.graph.count + 4 = r.graph.count := by
  obtain ⟨hc, hr⟩ := R.m2Nf_leaves hu hA
  have sc := R.trees_sum hu hI hA h RTree.corners
  have sr := R.trees_sum hu hI hA h RTree.readouts
  have z₀ : ∀ f : RTree → ℕ, f (.equality .nil) = 0 → ((r.m2ZDead d).map f).sum = 0 := by
    intro f hf
    unfold Record.m2ZDead
    split_ifs with hd
    · simp [eq_of_isEmptyEquality hd, hf]
    · rfl
  have zc := z₀ RTree.corners rfl
  have zr := z₀ RTree.readouts rfl
  have e₁ : r'.treeCorners = r.treeCorners := by unfold Record.treeCorners; omega
  have e₂ : r'.treeReadouts = r.treeReadouts := by unfold Record.treeReadouts; omega
  refine ⟨e₁, e₂, by rw [Record.treeLeaves_eq, Record.treeLeaves_eq, e₁, e₂], ?_, ?_⟩
  · have := (R.vertexTrees_perm hu).length_eq
    rw [m2Core_vertexTrees h, hA.m2Ra, hA.m2z, hA.graph, hA.vertexTrees, hA.atVertex]
    simp only [List.length_cons, List.length_map] at this ⊢
    omega
  · rw [m2Core_graph h, hA.m2z, hA.graph, ← R.hx]
    exact m2Code_count st.C R.move r.graph R.e R.hL R.hR

/-- **The vertex tree re-rooted at a dart is in normal form or a leg that ends nowhere**, when the corner of the
dart is a corner leaf of the tree unless it is its root. -/
theorem rerootAt_vnormal {r : Record} {B j : ℕ} (hn : (r.treeAt j).2.VertexNormal)
    (hk : (r.treeAt j).1 ≠ j → r.graph.cornerNames.getD j 0 ∈ (r.treeAt j).2.cornerNames) :
    (r.rerootAt B j).Normal ∨ r.rerootAt B j = .equality .nil := by
  unfold Record.rerootAt
  split
  · exact hn
  · rcases hn with hn | hd
    · exact Or.inl (RTree.normal_rerootIn_corner _ _ _ _ hn (hk ‹_›))
    · have := hk ‹_›
      rw [hd] at this
      simp [RTree.cornerNames, RForest.cornerNames] at this

/-- **The bounds of the core of the contraction**, taken at the record `r₁` with the rotated content: the program
grows by at most `82 g + 14` nodes and the expressions by at most `7 (36 g + 20)`, `g = |V| + |E|`; the readout leaves
do not grow; the leaves stay at most `2 g`; the identity `2 (corners + vertices) = darts` is kept, and so are
`darts ≤ 2|E|` and `4 · readouts + darts ≤ 4|V| + 2|E|`. -/
theorem M2Run.m2Core_bounds (hu : UInv Kt letters decs PM st) (hI : RunInv K r)
    (R : M2Run Kt K letters decs PM r nm d st) {r₁ : Record} (hA : M2RotAgree r r₁) (hI₁ : RunInvCore K r₁)
    (h : m2Core r₁ d = some r') {v e : ℕ} (hl : r.treeLeaves ≤ 2 * (v + e))
    (hcr : 2 * (r.treeCorners + r.vertexTrees.length) = r.graph.count) (hce : r.graph.count ≤ 2 * e)
    (hm : 4 * r.treeReadouts + r.graph.count ≤ 4 * v + 2 * e) (hv : 0 < v) :
    r'.programNodes ≤ r₁.programNodes + 82 * (v + e) + 14 ∧ r'.exprNodes ≤ r₁.exprNodes + 7 * (36 * (v + e) + 20) ∧
      r'.treeReadouts ≤ r.treeReadouts + 1 ∧ r'.treeLeaves ≤ 2 * (v + e) ∧
      2 * (r'.treeCorners + r'.vertexTrees.length) = r'.graph.count ∧ r'.graph.count ≤ 2 * e ∧
      4 * r'.treeReadouts + r'.graph.count ≤ 4 * v + 2 * e := by
  have hT := Record.treeNodes_lt hI.normal hcr hce hm hv
  have hT₁ : r₁.treeNodes = r.treeNodes := by unfold Record.treeNodes; rw [hA.vertexTrees, hA.stretches]
  obtain ⟨e₁, e₂, e₃, e₄, e₅⟩ := R.m2Core_counts hu hI hA h
  obtain ⟨hthree, -, -, -⟩ := R.vertexTrees_three hu
  have hx : ∃ v ∈ r.vertexTrees, r.atVertex v.1 (r.m2Ra d) = true := hthree (r.graph.m2ra (r.m2z d)) (by simp)
  have hx' := hthree (r.graph.R (r.graph.L (r.m2z d))) (by simp)
  have hn₁ := rerootAt_vnormal (B := r.keyBound) (hI.normal.1 _ (SymPlGH.Paper.Section14Record.treeAt_mem hx))
    (R.corner_in_ra hu)
  have hn₂ := rerootAt_vnormal (B := r.keyBound) (hI.normal.1 _ (SymPlGH.Paper.Section14Record.treeAt_mem hx'))
    (R.corner_in_rc hu)
  have hps := m2Pieces_below (d := d) hI₁
  rw [← hA.rerootAt, ← hA.keyBound] at hn₁ hn₂
  rw [← hA.m2Ra d] at hn₁
  rw [← hA.m2z d, ← hA.graph] at hn₂
  have hp := m2Core_program_le h hI₁.backward hn₁ hn₂ hps
  have he := m2Core_exprs_le h
  rw [hT₁] at hp he
  refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩

end SymPlGH.Paper.Section14Record
