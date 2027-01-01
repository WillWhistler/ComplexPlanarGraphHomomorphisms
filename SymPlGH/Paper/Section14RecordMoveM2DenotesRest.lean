module

public import SymPlGH.Paper.Section14RecordMoveM2DenotesKeys
public import SymPlGH.Paper.Section14RecordMoveM2Lift
public import SymPlGH.Paper.Section14RecordCleanLeglessDenotes

/-!
# The vertices other than the merged one after the contraction (Lemma 14.8)

After the contraction at `d` the records of the state other than the merged vertex are those of the old records off
the vertices of `x₀` and of its two neighbours, lifted, stripped of the marks and read on the surviving darts
(`M2Run.next_verts_tail`, `M2Run.rest₃_eq`); their trees clean to the old trees (`lift_strip_clean`), and a state tree
that cleans as a matching tree matches too (`CTree.Matches.of_clean`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Source SymPlGH.Decision.Even.Open
open SymPlGH.Paper.Section14OpenUnmarked

/-! ## Generic facts -/

theorem forall₂_imp_mem_m2d {α β : Type} {P Q : α → β → Prop} :
    ∀ {l : List α} {m : List β}, List.Forall₂ P l m → (∀ a ∈ l, ∀ b ∈ m, P a b → Q a b) → List.Forall₂ Q l m
  | _, _, .nil, _ => .nil
  | a :: _, b :: _, .cons h hs, H =>
    .cons (H a List.mem_cons_self b List.mem_cons_self h)
      (forall₂_imp_mem_m2d hs fun a' ha b' hb => H a' (List.mem_cons_of_mem _ ha) b' (List.mem_cons_of_mem _ hb))

theorem forall₂_filter_m2d {α β : Type} {P : α → β → Prop} (p : α → Bool) (q : β → Bool) :
    ∀ {l : List α} {m : List β}, List.Forall₂ P l m → (∀ a ∈ l, ∀ b, P a b → p a = q b) →
      List.Forall₂ P (l.filter p) (m.filter q)
  | _, _, .nil, _ => .nil
  | a :: _, b :: _, .cons h hs, H => by
    have ih := forall₂_filter_m2d p q hs fun a' ha => H a' (List.mem_cons_of_mem _ ha)
    simp only [List.filter_cons]
    rw [H a List.mem_cons_self b h]
    split
    · exact .cons h ih
    · exact ih

theorem lookup_rank_m2d (keep : ℕ → Bool) {β : Type} (F : ℕ → β) {i₀ : ℕ} (hk : keep i₀ = true) :
    ∀ l : List ℕ, (∀ j ∈ l, keep j = true) → i₀ ∈ l →
      (l.map fun i => (rankBelow keep i, F i)).lookup (rankBelow keep i₀) = some (F i₀)
  | [], _, h => absurd h List.not_mem_nil
  | j :: l, hl, h => by
    simp only [List.map_cons, List.lookup_cons]
    by_cases e : rankBelow keep i₀ = rankBelow keep j
    · have := rankBelow_injective keep hk (hl j List.mem_cons_self) e
      subst this
      simp
    · have hne : i₀ ≠ j := fun h => e (by rw [h])
      have hb : (rankBelow keep i₀ == rankBelow keep j) = false := by simpa using e
      rw [hb]
      exact lookup_rank_m2d keep F hk l (fun j' h' => hl j' (List.mem_cons_of_mem _ h'))
        ((List.mem_cons.mp h).resolve_left hne)

variable {Kt : OpenKit} {K : RecordKit} {letters : List ℕ} {decs : Bool → List ℕ}
  {PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ} {Dt : Type} [Fintype Dt] [DecidableEq Dt]

theorem lookup_rank_none_m2d (keep : ℕ → Bool) {β : Type} (F : ℕ → β) {i₀ : ℕ} (hk : keep i₀ = true) :
    ∀ l : List ℕ, (∀ j ∈ l, keep j = true) → i₀ ∉ l →
      (l.map fun i => (rankBelow keep i, F i)).lookup (rankBelow keep i₀) = none
  | [], _, _ => rfl
  | j :: l, hl, h => by
    simp only [List.map_cons, List.lookup_cons]
    have hne : i₀ ≠ j := fun e => h (e ▸ List.mem_cons_self)
    have hb : (rankBelow keep i₀ == rankBelow keep j) = false := by
      simpa using fun e => hne (rankBelow_injective keep hk (hl j List.mem_cons_self) e)
    rw [hb]
    exact lookup_rank_none_m2d keep F hk l (fun j' h' => hl j' (List.mem_cons_of_mem _ h'))
      (fun h' => h (List.mem_cons_of_mem _ h'))

/-- **A lifted root tree, stripped of the marks, cleans to the old tree.** -/
theorem lift_strip_clean {st : OState Dt} (hu : UInv Kt letters decs PM st) {ds : List Dt} {c : Dt}
    (spot : LiftSpot st ds c) {v : VRec Dt} (hv : v ∈ st.verts) :
    (if c ∈ v.ds then (⟨v.root, v.ds, st.liftTree v c⟩ : VRec Dt) else v).tree.stripMarks.clean = v.tree.clean := by
  have n₁ : markOne ∉ v.tree.leaves := fun h => uinv_leaf_ne_mark hu hv h (Or.inl rfl) rfl
  have n₂ : markTwo ∉ v.tree.leaves := fun h => uinv_leaf_ne_mark hu hv h (Or.inr rfl) rfl
  split_ifs
  · have hb : st.black (st.S.left c) = true := by
      have h₁ : st.black (st.S.left c) = !st.black c := by
        unfold OState.black; exact st.C.colour_at_next_vertex (st.S.left c)
      rw [h₁, spot.white]; rfl
    have hk := hu.cname_mark (st.S.left c) hb
    exact liftTree_stripMarks_clean st v c n₁ n₂ hk.1 hk.2
  · rw [CTree.stripMarks_of_not n₁ n₂]

section Run

variable {r r' : Record} {nm : Naming} {d : ℕ} {st : OState Dt}

/-- The vertex of the state holding a dart, read on the record. -/
theorem M2Run.atVertex_iff (hu : UInv Kt letters decs PM st) (R : M2Run Kt K letters decs PM r nm d st)
    {v : VRec Dt} (hv : v ∈ st.verts) (y : Dt) :
    r.atVertex (R.e v.root).val (R.e y).val = true ↔ y ∈ v.root :: v.ds := by
  constructor
  · intro h
    have hf : ∀ z, r.graph.L (R.e z).val = (R.e (st.S.left z)).val := fun z => (R.hL z).symm
    exact uinv_mem_vert_of_sameCycle hu hv (sameCycle_of_read' R.e hf h)
  · intro h
    have cyc : IsCycleList st.S.left⁻¹ (v.root :: v.ds) :=
      hu.records.vertCycle (v.root, v.ds) (List.mem_map.mpr ⟨v, hv, rfl⟩)
    exact sameCycle_code_of_left R.e R.hL (Equiv.Perm.sameCycle_inv.mp (cyc.sameCycle_of_mem List.mem_cons_self h))

/-- The record's tree of `z` is the tree of the vertex of `x₀`, rooted at `z`. -/
theorem M2Run.treeAt_z (hu : UInv Kt letters decs PM st) (R : M2Run Kt K letters decs PM r nm d st) :
    r.treeAt (r.m2z d) ∈ r.vertexTrees ∧ (r.treeAt (r.m2z d)).1 = r.m2z d := by
  obtain ⟨v, hv, hxv, hmem, hroot, -⟩ := R.treeAt_spec hu R.x₀
  rw [R.hx] at hmem hroot
  refine ⟨hmem, ?_⟩
  rw [← hroot, (R.z_record hu hv hxv).1, R.hx]

/-- The facts on the record used by the naming. -/
theorem M2Run.record_facts (hu : UInv Kt letters decs PM st) (R : M2Run Kt K letters decs PM r nm d st) :
    (∃ v ∈ r.vertexTrees, r.atVertex v.1 (r.graph.m2ra (r.m2z d)) = true) ∧
    (∃ v ∈ r.vertexTrees, r.atVertex v.1 (r.graph.R (r.graph.L (r.m2z d))) = true) ∧
    (∃ v ∈ r.vertexTrees, r.atVertex v.1 (r.m2z d) = true) := by
  have three := (R.vertexTrees_three hu).1
  exact ⟨three _ (by simp), three _ (by simp), three _ (by simp)⟩

/-! ## The other vertices -/

/-- The records of the normal form of the lift other than those of the move: the old records off the vertices of
`R x₀`, `x₀` and `R (L x₀)`, lifted. -/
theorem M2Run.rest₃_eq (hu : UInv Kt letters decs PM st) (R : M2Run Kt K letters decs PM r nm d st) :
    (st.liftAt R.c).m2Rest₃ R.x₀ =
      (st.verts.filter fun v => !recordHas (st.S.right R.x₀) v && !recordHas R.x₀ v &&
        !recordHas (st.S.right (st.S.left R.x₀)) v).map
        fun v => if R.c ∈ v.ds then (⟨v.root, v.ds, st.liftTree v R.c⟩ : VRec Dt) else v := by
  let lv : VRec Dt → VRec Dt := fun v => if R.c ∈ v.ds then ⟨v.root, v.ds, st.liftTree v R.c⟩ else v
  let rr : VRec Dt → VRec Dt := fun v => v.reroot st.cname (m2Roots st.S R.x₀ v)
  have e0 : (st.liftAt R.c).m2Rest₃ R.x₀ =
      ((((st.verts.map lv).map rr).filter fun v => !recordHas (st.S.right R.x₀) v).filter
        fun v => !recordHas R.x₀ v).filter fun v => !recordHas (st.S.right (st.S.left R.x₀)) v := rfl
  have hlift : ∀ v : VRec Dt, ∀ y, recordHas y (lv v) = recordHas y v := by
    intro v y; simp only [lv]; split_ifs <;> rfl
  have hrr : ∀ v : VRec Dt, ∀ y, recordHas y (rr (lv v)) = recordHas y v := by
    intro v y; simp only [rr]; rw [VRec.reroot_has, hlift]
  have hfix : ∀ v ∈ st.verts, recordHas (st.S.right R.x₀) v = false →
      recordHas (st.S.right (st.S.left R.x₀)) v = false → rr (lv v) = lv v := by
    intro v hv hb hc
    have hb' := hlift v (st.S.right R.x₀)
    have hc' := hlift v (st.S.right (st.S.left R.x₀))
    rw [hb] at hb'
    rw [hc] at hc'
    have nb : st.S.right R.x₀ ∉ (lv v).root :: (lv v).ds := by simpa [recordHas] using hb'
    have nc : st.S.right (st.S.left R.x₀) ∉ (lv v).root :: (lv v).ds := by simpa [recordHas] using hc'
    have hnd : (v.root :: v.ds).Nodup := (hu.records.vertCycle (v.root, v.ds) (List.mem_map_of_mem hv)).2.1
    simp only [rr]
    unfold m2Roots
    simp only [nb, nc, ↓reduceIte]
    apply VRec.reroot_of_not_mem
    simp only [lv]
    split_ifs <;> exact (List.nodup_cons.mp hnd).1
  have key : ∀ l : List (VRec Dt), (∀ v ∈ l, v ∈ st.verts) →
      ((((l.map lv).map rr).filter fun v => !recordHas (st.S.right R.x₀) v).filter
        fun v => !recordHas R.x₀ v).filter (fun v => !recordHas (st.S.right (st.S.left R.x₀)) v) =
      (l.filter fun v => !recordHas (st.S.right R.x₀) v && !recordHas R.x₀ v &&
        !recordHas (st.S.right (st.S.left R.x₀)) v).map lv := by
    intro l
    induction l with
    | nil => intro _; rfl
    | cons v l ih =>
      intro hl
      have ih' := ih fun w hw => hl w (List.mem_cons_of_mem _ hw)
      have hv := hl v List.mem_cons_self
      cases hb : recordHas (st.S.right R.x₀) v <;> cases hz : recordHas R.x₀ v <;>
        cases hc : recordHas (st.S.right (st.S.left R.x₀)) v <;>
        simp only [List.map_cons, List.filter_cons, hrr, hb, hz, hc, Bool.not_true, Bool.not_false,
          Bool.and_true, Bool.and_false, Bool.true_and, Bool.false_and, Bool.false_eq_true, ↓reduceIte, ih']
      rw [hfix v hv hb hc]
  rw [e0, key st.verts fun v hv => hv]

/-- The merged record survives the cut: its root `ra` survives. -/
theorem M2Run.next_verts_tail (R : M2Run Kt K letters decs PM r nm d st) :
    R.next.verts.tail = (((st.liftAt R.c).m2Rest₃ R.x₀).filterMap
      (VRec.pullTo (R.move₁.cut ((st.liftAt R.c).m2Norm R.x₀).C).flag)).map
        fun v => ⟨v.root, v.ds, v.tree.stripMarks⟩ := by
  obtain ⟨y₀, hy₀⟩ := m2ra_survives ((st.liftAt R.c).m2Norm R.x₀).C R.move₁
  show List.tail (List.map (fun v => (⟨v.root, v.ds, v.tree.stripMarks⟩ : VRec _))
      ((((st.liftAt R.c).m2Norm R.x₀).m2Merged Kt R.x₀ R.ys :: (st.liftAt R.c).m2Rest₃ R.x₀).filterMap
        (VRec.pullTo (R.move₁.cut ((st.liftAt R.c).m2Norm R.x₀).C).flag))) = _
  have hpull : VRec.pullTo (R.move₁.cut ((st.liftAt R.c).m2Norm R.x₀).C).flag
      (((st.liftAt R.c).m2Norm R.x₀).m2Merged Kt R.x₀ R.ys) =
      some ⟨y₀, pullList (R.move₁.cut ((st.liftAt R.c).m2Norm R.x₀).C).flag
        (((st.liftAt R.c).m2Norm R.x₀).m2Merged Kt R.x₀ R.ys).ds,
        (((st.liftAt R.c).m2Norm R.x₀).m2Merged Kt R.x₀ R.ys).tree⟩ := by
    unfold VRec.pullTo
    have : (((st.liftAt R.c).m2Norm R.x₀).m2Merged Kt R.x₀ R.ys).root =
        (R.move₁.cut ((st.liftAt R.c).m2Norm R.x₀).C).flag y₀ := hy₀.symm
    rw [this, pullList_cons_image]
  rw [List.filterMap_cons_some hpull]
  rfl

end Run

end SymPlGH.Paper.Section14Record
