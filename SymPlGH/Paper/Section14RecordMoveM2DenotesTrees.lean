module

public import SymPlGH.Paper.Section14RecordMoveM2DenotesRest

/-!
# The trees of the record after the contraction, other than the merged one (Lemma 14.8)

The vertex records of the state after the contraction other than the merged one match, in some order, the vertex trees
of the record after the move other than the merged one, at their root darts (`M2Run.next_rest`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Source SymPlGH.Decision.Even.Open
open SymPlGH.Paper.Section14OpenUnmarked

variable {Kt : OpenKit} {K : RecordKit} {letters : List ℕ} {decs : Bool → List ℕ}
  {PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ} {Dt : Type} [Fintype Dt] [DecidableEq Dt]
  {r r' : Record} {nm : Naming} {d : ℕ} {st : OState Dt}

/-- A dart of a record other than those of the vertices of `R x₀`, `x₀` and `R (L x₀)` is the root of a record that
survives the contraction. -/
theorem M2Run.root_survives (hu : UInv Kt letters decs PM st) (R : M2Run Kt K letters decs PM r nm d st)
    {v : VRec Dt} (hv : v ∈ st.verts)
    (hP : (!recordHas (st.S.right R.x₀) v && !recordHas R.x₀ v && !recordHas (st.S.right (st.S.left R.x₀)) v)
      = true) :
    ∃ y, (R.move₁.cut ((st.liftAt R.c).m2Norm R.x₀).C).flag y = v.root := by
  simp only [Bool.and_eq_true, Bool.not_eq_true', recordHas, decide_eq_false_iff_not] at hP
  obtain ⟨⟨hb, hz⟩, hc⟩ := hP
  refine (R.move₁.cut_flag_iff _ v.root).2 ⟨fun e => hz (e ▸ List.mem_cons_self), fun e => hz ?_,
    fun e => hb (e ▸ List.mem_cons_self), fun e => hc (e ▸ List.mem_cons_self)⟩
  refine uinv_mem_vert_of_sameCycle hu hv ?_
  have e' : v.root = st.S.left R.x₀ := e
  rw [e']
  exact ⟨-1, by simp⟩

/-- **The vertex records after the contraction other than the merged one match the record's vertex trees other than
the merged one.** -/
theorem M2Run.next_rest (hu : UInv Kt letters decs PM st) (hI : RunInv K r)
    (R : M2Run Kt K letters decs PM r nm d st) {r₁ : Record} (hA : M2RotAgree r r₁) (hI₁ : RunInvCore K r₁)
    (h : m2Core r₁ d = some r')
    (e' : (R.move₁.cut ((st.liftAt R.c).m2Norm R.x₀).C).Dart ≃ Fin r'.graph.count)
    (he' : ∀ y, (e' y).val = rankBelow (r.graph.m2Keep (r.m2z d))
      (R.e ((R.move₁.cut ((st.liftAt R.c).m2Norm R.x₀).C).flag y))) :
    ∃ vs : List (VRec (R.move₁.cut ((st.liftAt R.c).m2Norm R.x₀).C).Dart), vs.Perm R.next.verts.tail ∧
      List.Forall₂ (fun (v : VRec _) (w : ℕ × RTree) => (e' v.root).val = w.1 ∧
        CTree.Matches Kt (R.next.C.shore v.root) v.tree (w.2.toCTree r'.program (r₁.m2Naming nm d R.yf R.ys)))
        vs r'.vertexTrees.tail := by
  obtain ⟨hx, hx', hz'⟩ := R.record_facts hu
  obtain ⟨hzm, hz1⟩ := R.treeAt_z hu
  have eb : r.graph.R (r.m2z d) = (R.e (st.S.right R.x₀)).val := by
    rw [enum_right r.graph R.e R.hR, R.hx]
  have ec : r.graph.R (r.graph.L (r.m2z d)) = (R.e (st.S.right (st.S.left R.x₀))).val := by
    rw [enum_right r.graph R.e R.hR, enum_left r.graph R.e R.hL, R.hx]
  rw [m2Core_vertexTrees_d h, List.tail_cons, hA.m2z, hA.graph, hA.vertexTrees, hA.atVertex, R.next_verts_tail,
    R.rest₃_eq hu]
  obtain ⟨vs, hvs, hF⟩ := R.hV
  -- the filters agree
  have hPq : ∀ a ∈ vs, ∀ b : ℕ × RTree, ((R.e a.root).val = b.1 ∧
      CTree.Matches Kt (st.C.shore a.root) a.tree (b.2.toCTree r.program nm)) →
      (!recordHas (st.S.right R.x₀) a && !recordHas R.x₀ a && !recordHas (st.S.right (st.S.left R.x₀)) a) =
        !(r.atVertex b.1 (r.graph.R (r.m2z d)) || b.1 == r.m2z d ||
          r.atVertex b.1 (r.graph.R (r.graph.L (r.m2z d)))) := by
    intro a ha b hab
    have hav : a ∈ st.verts := hvs.mem_iff.mp ha
    have h₁ : r.atVertex b.1 (r.graph.R (r.m2z d)) = recordHas (st.S.right R.x₀) a := by
      rw [← hab.1, eb]
      exact Bool.eq_iff_iff.mpr (by rw [R.atVertex_iff hu hav]; simp [recordHas])
    have h₃ : r.atVertex b.1 (r.graph.R (r.graph.L (r.m2z d))) = recordHas (st.S.right (st.S.left R.x₀)) a := by
      rw [← hab.1, ec]
      exact Bool.eq_iff_iff.mpr (by rw [R.atVertex_iff hu hav]; simp [recordHas])
    have h₂ : (b.1 == r.m2z d) = recordHas R.x₀ a := by
      rw [← hab.1, ← R.hx]
      refine Bool.eq_iff_iff.mpr ?_
      simp only [beq_iff_eq, recordHas, decide_eq_true_eq]
      constructor
      · intro e
        have : a.root = R.x₀ := R.e.injective (Fin.ext e)
        rw [this]; exact List.mem_cons_self
      · intro hm
        rw [(R.z_record hu hav hm).1]
    rw [h₁, h₂, h₃]
    cases recordHas (st.S.right R.x₀) a <;> cases recordHas R.x₀ a <;>
      cases recordHas (st.S.right (st.S.left R.x₀)) a <;> rfl
  have hF₂ := forall₂_filter_m2d _ _ hF hPq
  -- the filtered lists, with what is known of their members
  have hF₃ := forall₂_imp_mem_m2d hF₂ fun a ha b hb hab => by
    obtain ⟨ha₁, ha₂⟩ := List.mem_filter.mp ha
    obtain ⟨hb₁, hb₂⟩ := List.mem_filter.mp hb
    exact And.intro hab (And.intro (hvs.mem_iff.mp ha₁) (And.intro ha₂ (And.intro hb₁ hb₂)))
  refine ⟨_, ((hvs.filter _).map _).filterMap _ |>.map _, ?_⟩
  revert hF₃
  generalize vs.filter (fun v => !recordHas (st.S.right R.x₀) v && !recordHas R.x₀ v &&
    !recordHas (st.S.right (st.S.left R.x₀)) v) = A
  generalize r.vertexTrees.filter (fun w => !(r.atVertex w.1 (r.graph.R (r.m2z d)) || w.1 == r.m2z d ||
    r.atVertex w.1 (r.graph.R (r.graph.L (r.m2z d))))) = Bs
  intro hF₃
  induction hF₃ with
  | nil => exact .nil
  | @cons v w A Bs hvw _ ih =>
    obtain ⟨hR₀, hv, hPv, hw, hPw⟩ := hvw
    obtain ⟨y, hy⟩ := R.root_survives hu hv hPv
    have hroot : (if R.c ∈ v.ds then (⟨v.root, v.ds, st.liftTree v R.c⟩ : VRec Dt) else v).root =
        (R.move₁.cut ((st.liftAt R.c).m2Norm R.x₀).C).flag y := by
      rw [hy]; split_ifs <;> rfl
    have hpull : VRec.pullTo (R.move₁.cut ((st.liftAt R.c).m2Norm R.x₀).C).flag
        (if R.c ∈ v.ds then (⟨v.root, v.ds, st.liftTree v R.c⟩ : VRec Dt) else v) =
        some ⟨y, pullList (R.move₁.cut ((st.liftAt R.c).m2Norm R.x₀).C).flag
          (if R.c ∈ v.ds then (⟨v.root, v.ds, st.liftTree v R.c⟩ : VRec Dt) else v).ds,
          (if R.c ∈ v.ds then (⟨v.root, v.ds, st.liftTree v R.c⟩ : VRec Dt) else v).tree⟩ := by
      unfold VRec.pullTo
      rw [hroot, pullList_cons_image]
    simp only [List.map_cons, List.filterMap_cons_some hpull]
    refine .cons ⟨?_, ?_⟩ ih
    · rw [he', hy, hR₀.1]
    · have hne : w ≠ r.treeAt (r.m2z d) := by
        intro e
        have : (w.1 == r.m2z d) = true := by rw [e, hz1]; exact beq_self_eq_true _
        simp [this] at hPw
      have hwr : w.2 ∈ r.rtrees := List.mem_append_left _ (List.mem_map_of_mem hw)
      rw [hA.toCTree_keep hI.toCore hI₁ h hx hx' hz' Kt nm R.yf R.ys hwr (vertex_keys_not_moved hI.toCore hzm hw hne)]
      have hs : R.next.C.shore y = st.C.shore v.root := by
        rw [← hy]; exact (R.move₁.cut ((st.liftAt R.c).m2Norm R.x₀).C).shore y
      rw [hs]
      exact hR₀.2.of_clean (lift_strip_clean hu R.spot hv)

end SymPlGH.Paper.Section14Record
