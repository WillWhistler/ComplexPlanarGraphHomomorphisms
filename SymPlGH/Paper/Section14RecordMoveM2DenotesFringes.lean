module

public import SymPlGH.Paper.Section14RecordMoveM2DenotesTrees
public import SymPlGH.Paper.Section14RecordMoveM2DenotesFields
public import SymPlGH.Paper.Section14RecordMoveM2DenotesGhosts

/-!
# The cleaned state after the contraction: darts, vertices and fringes (Lemma 14.8)

The record after the contraction describes the cleaned state after the move (`OState.clean₃` of `M2Run.next`), when
the state before is clean (`OState.Clean`):

* the darts, with the same enumeration as for the state before cleaning (`M2Run.clean_darts`);
* the vertex records other than the merged one, whose trees clean as before and match the record's trees
  (`M2Run.clean_rest`);
* on every surviving dart the fringe: on a dart other than `a` the old fringe and the old stretch; on `a` the old fringe
  and stretch followed by the moved interval with its old legs renamed to `yf`, the tree of `z` dropped on both sides
  when it is an empty equality tensor (`M2Run.clean_fringes`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Source SymPlGH.Decision.Even.Open
open SymPlGH.Paper.Section14OpenUnmarked

theorem forall₂_comp_m2d {α β γ : Type} {A : α → β → Prop} {B : α → γ → Prop} {C : γ → β → Prop}
    (H : ∀ a b c, A a b → B a c → C c b) :
    ∀ {l : List α} {m : List β} {n : List γ}, List.Forall₂ A l m → List.Forall₂ B l n → List.Forall₂ C n m
  | [], [], [], .nil, .nil => .nil
  | a :: _, b :: _, c :: _, .cons h₁ t₁, .cons h₂ t₂ => .cons (H a b c h₁ h₂) (forall₂_comp_m2d H t₁ t₂)

theorem forall₂_tail_m2d {α β : Type} {R : α → β → Prop} :
    ∀ {l : List α} {m : List β}, List.Forall₂ R l m → List.Forall₂ R l.tail m.tail
  | [], [], .nil => .nil
  | _ :: _, _ :: _, .cons _ t => t

variable {Kt : OpenKit} {K : RecordKit} {letters : List ℕ} {decs : Bool → List ℕ}
  {PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ} {Dt : Type} [Fintype Dt] [DecidableEq Dt]
  {r r' : Record} {nm : Naming} {d : ℕ} {st : OState Dt}

/-- The dart `a` lies on a black face. -/
theorem M2Run.faceColour_a (R : M2Run Kt K letters decs PM r nm d st) :
    st.C.faceColour (st.S.right (st.S.left⁻¹ (st.S.right R.x₀))) = true := by
  have hv : ∀ w, st.C.faceColour (st.S.left w) = !st.C.faceColour w := fun w => st.C.colour_at_next_vertex w
  have hb := R.black
  unfold OState.black at hb
  have h₀ : st.C.faceColour R.x₀ = false := by
    have := hv R.x₀; rw [hb] at this
    revert this; cases st.C.faceColour R.x₀ <;> decide
  have h₁ : st.C.faceColour (st.S.right R.x₀) = true := by rw [st.C.colourAcrossEdge, h₀]; rfl
  have h₂ : st.C.faceColour (st.S.left⁻¹ (st.S.right R.x₀)) = false := by
    have := hv (st.S.left⁻¹ (st.S.right R.x₀))
    have e : st.S.left (st.S.left⁻¹ (st.S.right R.x₀)) = st.S.right R.x₀ := by simp
    rw [e, h₁] at this
    revert this; cases st.C.faceColour (st.S.left⁻¹ (st.S.right R.x₀)) <;> decide
  rw [st.C.colourAcrossEdge, h₂]; rfl

/-! ## The darts -/

/-- **The darts of the record after the contraction enumerate the cleaned state.** -/
theorem M2Run.clean_darts (R : M2Run Kt K letters decs PM r nm d st) {r₁ : Record} (hA : M2RotAgree r r₁)
    (h : m2Core r₁ d = some r') :
    ∃ e' : (R.move₁.cut ((st.liftAt R.c).m2Norm R.x₀).C).Dart ≃ Fin r'.graph.count,
      (∀ y, (e' y).val = rankBelow (r.graph.m2Keep (r.m2z d))
        (R.e ((R.move₁.cut ((st.liftAt R.c).m2Norm R.x₀).C).flag y))) ∧
      (∀ y, (e' ((R.next.clean₃ Kt).S.left y)).val = r'.graph.left.getD (e' y) 0) ∧
      (∀ y, (e' ((R.next.clean₃ Kt).S.right y)).val = r'.graph.right.getD (e' y) 0) ∧
      (∀ y, (R.next.clean₃ Kt).C.shore y = r'.graph.shore.getD (e' y) false) ∧
      (∀ y, (R.next.clean₃ Kt).C.faceColour y = r'.graph.shaded.getD (e' y) false) ∧
      (∀ y, (R.next.clean₃ Kt).black y = true →
        (R.next.clean₃ Kt).cname y = r'.graph.cornerNames.getD (e' y) 0) := by
  obtain ⟨e', he', hL', hR', hS', hC', hN'⟩ := R.next_darts hA h
  obtain ⟨kS, -, -, kN, -, -, kSh, kC⟩ := clean₃_kept Kt R.next
  have kl : ∀ y, (R.next.clean₃ Kt).S.left y = R.next.S.left y := fun y => congrArg (fun S => S.left y) kS
  have kr : ∀ y, (R.next.clean₃ Kt).S.right y = R.next.S.right y := fun y => congrArg (fun S => S.right y) kS
  have hblack : ∀ y, (R.next.clean₃ Kt).black y = R.next.black y := by
    intro y
    show (R.next.clean₃ Kt).C.faceColour ((R.next.clean₃ Kt).S.left y) = R.next.C.faceColour (R.next.S.left y)
    rw [kl, kC]
  refine ⟨e', he', fun y => ?_, fun y => ?_, fun y => ?_, fun y => ?_, fun y hy => ?_⟩
  · rw [kl]; exact hL' y
  · rw [kr]; exact hR' y
  · rw [kSh]; exact hS' y
  · rw [kC]; exact hC' y
  · have : (R.next.clean₃ Kt).cname y = R.next.cname y := congrArg (fun f => f y) kN
    rw [this]; exact hN' y (by rw [← hblack]; exact hy)

/-! ## The other vertices -/

/-- A record after the contraction other than the merged one carries a lifted tree of the state with the marks made
trivial. -/
theorem M2Run.mem_next_tail (hu : UInv Kt letters decs PM st) (R : M2Run Kt K letters decs PM r nm d st)
    {v : VRec (R.move₁.cut ((st.liftAt R.c).m2Norm R.x₀).C).Dart} (hv : v ∈ R.next.verts.tail) :
    ∃ u ∈ st.verts, v.tree =
      (if R.c ∈ u.ds then (⟨u.root, u.ds, st.liftTree u R.c⟩ : VRec Dt) else u).tree.stripMarks := by
  rw [R.next_verts_tail, R.rest₃_eq hu] at hv
  obtain ⟨v₁, hv₁, rfl⟩ := List.mem_map.mp hv
  obtain ⟨v₂, hv₂, hp⟩ := List.mem_filterMap.mp hv₁
  obtain ⟨u, hu', rfl⟩ := List.mem_map.mp hv₂
  refine ⟨u, (List.mem_filter.mp hu').1, ?_⟩
  unfold VRec.pullTo at hp
  split at hp
  · cases hp
  · simp only [Option.some.injEq] at hp
    rw [← hp]

/-- **The trees of the records after the contraction other than the merged one have no ghost strip**, when the state
before is clean. -/
theorem M2Run.next_tail_noGhostStrip (hc : st.Clean) (hu : UInv Kt letters decs PM st)
    (R : M2Run Kt K letters decs PM r nm d st)
    {v : VRec (R.move₁.cut ((st.liftAt R.c).m2Norm R.x₀).C).Dart} (hv : v ∈ R.next.verts.tail) :
    v.tree.NoGhostStrip := by
  obtain ⟨u, hu', e⟩ := R.mem_next_tail hu hv
  rw [e]
  have n₁ : markOne ∉ u.tree.leaves := fun h => uinv_leaf_ne_mark hu hu' h (Or.inl rfl) rfl
  have n₂ : markTwo ∉ u.tree.leaves := fun h => uinv_leaf_ne_mark hu hu' h (Or.inr rfl) rfl
  split_ifs
  · have hb : st.black (st.S.left R.c) = true := by
      have h₁ : st.black (st.S.left R.c) = !st.black R.c := by
        unfold OState.black; exact st.C.colour_at_next_vertex (st.S.left R.c)
      rw [h₁, R.spot.white]; rfl
    have hk := hu.cname_mark (st.S.left R.c) hb
    exact noGhostStrip_liftStrip st u R.c n₁ n₂ hk.1 hk.2 (hc.2 u hu')
  · rw [CTree.stripMarks_of_not n₁ n₂]; exact hc.2 u hu'

/-- **The vertex records of the cleaned state after the contraction other than the merged one match the record's
vertex trees other than the merged one.** -/
theorem M2Run.clean_rest (hc : st.Clean) (hu : UInv Kt letters decs PM st) (hI : RunInv K r)
    (R : M2Run Kt K letters decs PM r nm d st) {r₁ : Record} (hA : M2RotAgree r r₁) (hI₁ : RunInvCore K r₁)
    (h : m2Core r₁ d = some r')
    (e' : (R.move₁.cut ((st.liftAt R.c).m2Norm R.x₀).C).Dart ≃ Fin r'.graph.count)
    (he' : ∀ y, (e' y).val = rankBelow (r.graph.m2Keep (r.m2z d))
      (R.e ((R.move₁.cut ((st.liftAt R.c).m2Norm R.x₀).C).flag y))) :
    ∃ vs : List (VRec (R.move₁.cut ((st.liftAt R.c).m2Norm R.x₀).C).Dart), vs.Perm (R.next.clean₃ Kt).verts.tail ∧
      List.Forall₂ (fun (v : VRec _) (w : ℕ × RTree) => (e' v.root).val = w.1 ∧
        CTree.Matches Kt ((R.next.clean₃ Kt).C.shore v.root) v.tree
          (w.2.toCTree r'.program (r₁.m2Naming nm d R.yf R.ys))) vs r'.vertexTrees.tail := by
  obtain ⟨vs₀, hvs₀, hF₀⟩ := R.next_rest hu hI hA hI₁ h e' he'
  have hF₁ := forall₂_imp_mem_m2d hF₀ fun a ha _ _ hab => And.intro hab (hvs₀.mem_iff.mp ha)
  have hcl := clean₃_verts_clean Kt R.next
  have htail : List.Forall₂ VClean R.next.verts.tail (R.next.clean₃ Kt).verts.tail := forall₂_tail_m2d hcl
  obtain ⟨vs, hvs, hFc⟩ := perm_forall₂ hvs₀ htail
  refine ⟨vs, hvs, forall₂_comp_m2d ?_ hF₁ hFc⟩
  intro v₀ w v hR hV
  obtain ⟨⟨hr, hm⟩, hv₀⟩ := hR
  obtain ⟨hcl₁, hcln⟩ := hV.2.2 (R.next_tail_noGhostStrip hc hu hv₀)
  refine ⟨by rw [hV.1]; exact hr, ?_⟩
  rw [hV.1, (clean₃_kept Kt R.next).2.2.2.2.2.2.1]
  exact hm.of_clean hcl₁

/-! ## The fringes -/

/-- The tree of `z` in the normal form of the lift, its interval and its match. -/
theorem M2Run.z_tree (hu : UInv Kt letters decs PM st) (R : M2Run Kt K letters decs PM r nm d st) :
    ∃ u ∈ st.verts, ((st.liftAt R.c).m2Norm R.x₀).m2Fz R.x₀ =
        st.fringes (st.S.right R.x₀) ++ [(st.C.shore R.x₀, u.tree)] ++ st.fringes (st.S.left R.x₀) ∧
      CTree.Matches Kt (st.C.shore R.x₀) u.tree ((r.treeAt (r.m2z d)).2.toCTree r.program nm) ∧
      u.root = R.x₀ := by
  obtain ⟨u, hu', hxu, he⟩ := m2PZ_liftAt hu R.pieces R.spot R.move R.away R.black
  have hF : ((st.liftAt R.c).m2Norm R.x₀).m2Fz R.x₀ =
      st.fringes (st.S.right R.x₀) ++ [(st.C.shore R.x₀, u.tree)] ++ st.fringes (st.S.left R.x₀) := by
    unfold OState.m2Fz
    rw [he]
    rfl
  obtain ⟨v, hv, hxv, -, -, hM⟩ := R.treeAt_spec hu R.x₀
  have hvu := uinv_vert_unique hu hv hu' hxv hxu
  subst hvu
  have hroot := (R.z_record hu hv hxv).1
  rw [hroot, R.hx] at hM
  exact ⟨v, hv, hF, hM, hroot⟩

theorem filter_notGhostF_of {L : List (Bool × CTree)} (h : L.any fringeHasGhost = false) :
    L.filter notGhostF = L := by
  rw [List.filter_eq_self]
  intro f hf
  have : fringeHasGhost f = false := by
    by_contra hc
    have : L.any fringeHasGhost = true := List.any_eq_true.mpr ⟨f, hf, by simpa using hc⟩
    rw [h] at this; exact absurd this (by decide)
  simp only [fringeHasGhost, Bool.or_eq_false_iff] at this
  simp [notGhostF, this.1]

theorem hasGhost_of_fringe {L : List (Bool × CTree)} (h : L.any fringeHasGhost = false) :
    ∀ f ∈ L, f.2.hasGhost = false := fun f hf => by
  have : fringeHasGhost f = false := by
    by_contra hc
    have : L.any fringeHasGhost = true := List.any_eq_true.mpr ⟨f, hf, by simpa using hc⟩
    rw [h] at this; exact absurd this (by decide)
  simp only [fringeHasGhost, Bool.or_eq_false_iff] at this
  exact this.2

/-- **The fringes of the cleaned state after the contraction match the stretches of the record after the move**, at
every surviving dart, when the state before is clean. -/
theorem M2Run.clean_fringes (hc : st.Clean) (hu : UInv Kt letters decs PM st) (hI : RunInv K r)
    (laws : KitLaws Kt letters decs) (R : M2Run Kt K letters decs PM r nm d st) {r₁ : Record}
    (hA : M2RotAgree r r₁) (hI₁ : RunInvCore K r₁) (h : m2Core r₁ d = some r')
    (e' : (R.move₁.cut ((st.liftAt R.c).m2Norm R.x₀).C).Dart ≃ Fin r'.graph.count)
    (he' : ∀ y, (e' y).val = rankBelow (r.graph.m2Keep (r.m2z d))
      (R.e ((R.move₁.cut ((st.liftAt R.c).m2Norm R.x₀).C).flag y))) :
    ∀ y, List.Forall₂ (fun (f : Bool × CTree) (g : Bool × RTree) => f.1 = g.1 ∧
      CTree.Matches Kt f.1 f.2 (g.2.toCTree r'.program (r₁.m2Naming nm d R.yf R.ys)))
      ((R.next.clean₃ Kt).fringes y) ((r'.stretches.lookup (e' y).val).getD []) := by
  intro y
  obtain ⟨hx, hx', hz'⟩ := R.record_facts hu
  obtain ⟨hzm, -⟩ := R.treeAt_z hu
  have hu' := (R.next_spec hu laws).1
  have hk : r.graph.m2Keep (r.m2z d) (R.e ((R.move₁.cut ((st.liftAt R.c).m2Norm R.x₀).C).flag y)) = true := by
    rw [← R.hx]
    exact (m2Keep_flag ((st.liftAt R.c).m2Norm R.x₀).C R.move₁ r.graph R.e R.hL R.hR _).1 ⟨y, rfl⟩
  have hkeepl : ∀ j ∈ (List.range r.graph.count).filter (fun i => r.graph.m2Keep (r.m2z d) i && r.graph.shadedAt i),
      r.graph.m2Keep (r.m2z d) j = true := fun j hj => by
    have := (List.mem_filter.mp hj).2
    simp only [Bool.and_eq_true] at this
    exact this.1
  have hfl₀ : st.C.faceColour ((R.move₁.cut ((st.liftAt R.c).m2Norm R.x₀).C).flag y) =
      r.graph.shadedAt (R.e ((R.move₁.cut ((st.liftAt R.c).m2Norm R.x₀).C).flag y)) := R.hC _
  by_cases hsh : r.graph.shadedAt (R.e ((R.move₁.cut ((st.liftAt R.c).m2Norm R.x₀).C).flag y)) = false
  · -- a dart off the black faces: no stretch on either side
    rw [m2Core_stretches_d h, hA.m2z, hA.graph, hA.stretchOf, hA.m2Interval, he', lookup_rank_none_m2d _ _ hk _ hkeepl (fun hm => by
      have := (List.mem_filter.mp hm).2
      simp only [Bool.and_eq_true] at this
      rw [hsh] at this; exact absurd this.2 (by decide)), Option.getD_none]
    have hu' := (R.next_spec hu laws).1
    have hnb : y ∉ R.next.blacks.flatten := fun hb => by
      have h₁ := (mem_blacks_iff_m2d hu' y).1 hb
      have h₂ : st.C.faceColour ((R.move₁.cut ((st.liftAt R.c).m2Norm R.x₀).C).flag y) = true :=
        ((R.move₁.cut ((st.liftAt R.c).m2Norm R.x₀).C).faceColour y).symm.trans h₁
      rw [hfl₀, hsh] at h₂
      exact absurd h₂ (by decide)
    have hya : (R.move₁.cut ((st.liftAt R.c).m2Norm R.x₀).C).flag y ≠
        st.S.right (st.S.left⁻¹ (st.S.right R.x₀)) := fun e => by
      have := R.faceColour_a
      rw [← e, hfl₀, hsh] at this; exact absurd this (by decide)
    have hfr : R.next.fringes y = Function.update st.fringes (st.S.right (st.S.left⁻¹ (st.S.right R.x₀)))
        (st.fringes (st.S.right (st.S.left⁻¹ (st.S.right R.x₀))) ++
          m2Renamed (((st.liftAt R.c).m2Norm R.x₀).m2Fz R.x₀) R.yf)
        ((R.move₁.cut ((st.liftAt R.c).m2Norm R.x₀).C).flag y) := rfl
    rw [clean₃_fringes_of_not Kt R.next hnb, hfr, Function.update_of_ne hya]
    have hF := R.hFr ((R.move₁.cut ((st.liftAt R.c).m2Norm R.x₀).C).flag y)
    have hn : r.stretches.lookup (R.e ((R.move₁.cut ((st.liftAt R.c).m2Norm R.x₀).C).flag y)).val = none :=
      lookup_eq_none_of_not_mem fun hm => by
        obtain ⟨s, hs, hse⟩ := List.mem_map.mp hm
        have := hI.stretchesShaded s hs
        rw [hse] at this
        have h₂ : r.graph.shadedAt (R.e ((R.move₁.cut ((st.liftAt R.c).m2Norm R.x₀).C).flag y)) = true := this
        rw [hsh] at h₂; exact absurd h₂ (by decide)
    rw [hn, Option.getD_none, List.forall₂_nil_right_iff] at hF
    rw [hF]
    exact .nil
  have hshT : r.graph.shadedAt (R.e ((R.move₁.cut ((st.liftAt R.c).m2Norm R.x₀).C).flag y)) = true := by
    simpa using hsh
  rw [m2Core_stretches_d h, hA.m2z, hA.graph, hA.stretchOf, hA.m2Interval, he', lookup_rank_m2d _ _ hk _ hkeepl
    (List.mem_filter.mpr ⟨List.mem_range.mpr (R.e _).isLt, by simp [hk, hshT]⟩), Option.getD_some]
  have hold : ∀ x : Dt, (R.e x).val ≠ r.graph.R (r.m2z d) → (R.e x).val ≠ r.graph.L (r.m2z d) →
      List.Forall₂ (fun (f : Bool × CTree) (g : Bool × RTree) => f.1 = g.1 ∧
        CTree.Matches Kt f.1 f.2 (g.2.toCTree r'.program (r₁.m2Naming nm d R.yf R.ys)))
        (st.fringes x) (r.stretchOf (R.e x)) := fun x hb hc' =>
    forall₂_imp_mem_m2d (R.hFr x) fun f _ g hg hfg => ⟨hfg.1, by
      have hg' : g ∈ r.stretchOf (R.e x) := hg
      rw [hA.toCTree_keep hI.toCore hI₁ h hx hx' hz' Kt nm R.yf R.ys (stretch_mem_rtrees_d hg')
        (stretch_keys_not_moved hI.toCore hzm hb hc' hg')]
      exact hfg.2⟩
  have hkk := (r.graph.m2Keep_iff _ _).1 hk
  have ea : (R.e (st.S.right (st.S.left⁻¹ (st.S.right R.x₀)))).val = r.graph.R (r.graph.m2ra (r.m2z d)) := by
    rw [enum_right r.graph R.e R.hR, ← m2ra_enum r.graph R.e R.hL R.hR, R.hx]
  have hfr : R.next.fringes y = Function.update st.fringes (st.S.right (st.S.left⁻¹ (st.S.right R.x₀)))
      (st.fringes (st.S.right (st.S.left⁻¹ (st.S.right R.x₀))) ++
        m2Renamed (((st.liftAt R.c).m2Norm R.x₀).m2Fz R.x₀) R.yf)
      ((R.move₁.cut ((st.liftAt R.c).m2Norm R.x₀).C).flag y) := rfl
  have hblk : y ∈ R.next.blacks.flatten ↔
      (R.move₁.cut ((st.liftAt R.c).m2Norm R.x₀).C).flag y ∈ st.blacks.flatten := by
    rw [mem_blacks_iff_m2d hu', mem_blacks_iff_m2d hu]
    exact Eq.congr_left ((R.move₁.cut ((st.liftAt R.c).m2Norm R.x₀).C).faceColour y)
  have haB : st.S.right (st.S.left⁻¹ (st.S.right R.x₀)) ∈ st.blacks.flatten :=
    (mem_blacks_iff_m2d hu _).2 R.faceColour_a
  by_cases hy : (R.move₁.cut ((st.liftAt R.c).m2Norm R.x₀).C).flag y =
      st.S.right (st.S.left⁻¹ (st.S.right R.x₀))
  · have hb := hkk.2.2.1
    have hc' := hkk.2.1
    rw [hy] at hb hc'
    obtain ⟨u, hu₁, hF, hM, -⟩ := R.z_tree hu
    have hbB : st.S.right R.x₀ ∈ st.blacks.flatten := by
      refine (mem_blacks_iff_m2d hu _).2 ?_
      have hb' := R.black
      unfold OState.black at hb'
      rw [st.C.colourAcrossEdge]
      have := st.C.colour_at_next_vertex R.x₀
      rw [hb'] at this
      revert this; cases st.C.faceColour R.x₀ <;> decide
    have hcB : st.S.left R.x₀ ∈ st.blacks.flatten := (mem_blacks_iff_m2d hu _).2 R.black
    have gfa := hc.1.2 _ haB
    have gfb := hc.1.2 _ hbB
    have gfc := hc.1.2 _ hcB
    have gu : u.tree.hasGhost = false := hc.1.1 u hu₁
    have nu : u.tree.NoGhostStrip := hc.2 u hu₁
    have hg : ∀ f ∈ R.next.fringes y, f.2.hasGhost = false := by
      rw [hfr, hy, Function.update_self]
      intro f hf
      rcases List.mem_append.mp hf with hf | hf
      · exact hasGhost_of_fringe gfa f hf
      · unfold m2Renamed at hf
        obtain ⟨g, hg', rfl⟩ := List.mem_map.mp hf
        show (g.2.mapLegs _).hasGhost = false
        rw [CTree.hasGhost_mapLegs]
        rw [hF] at hg'
        simp only [List.mem_append, List.mem_singleton] at hg'
        rcases hg' with (hg' | rfl) | hg'
        · exact hasGhost_of_fringe gfb g hg'
        · exact gu
        · exact hasGhost_of_fringe gfc g hg'
    rw [clean₃_fringes Kt R.next y hg, if_pos (hblk.2 (by rw [hy]; exact haB)), hfr, hy,
      Function.update_self, if_pos ea, List.filter_append, filter_notGhostF_of gfa]
    refine List.rel_append (hold _ hb hc') ?_
    have hzr : (r.treeAt (r.m2z d)).2 ∈ r.rtrees := List.mem_append_left _ (List.mem_map_of_mem hzm)
    have OL : r.m2OldLegs nm d = intervalLegs (((st.liftAt R.c).m2Norm R.x₀).m2Fz R.x₀) := by
      rw [hF]
      exact m2OldLegs_eq_intervalLegs (K := K) R.e R.hR R.hL R.hFr hI.fit d R.hx u.tree hM.1.legs (hI.fit _ hzr)
    have hmapf : (m2Renamed (((st.liftAt R.c).m2Norm R.x₀).m2Fz R.x₀) R.yf).filter notGhostF =
        ((((st.liftAt R.c).m2Norm R.x₀).m2Fz R.x₀).filter notGhostF).map fun f =>
          (f.1, f.2.mapLegs (renameTo (intervalLegs (((st.liftAt R.c).m2Norm R.x₀).m2Fz R.x₀)) R.yf)) := by
      unfold m2Renamed
      rw [List.filter_map]
      congr 1
      apply List.filter_congr
      intro f _
      simp [notGhostF, CTree.isGhost_mapLegs]
    rw [hmapf, List.forall₂_map_left_iff]
    have hB : List.Forall₂ (fun (f : Bool × CTree) (g : Bool × RTree) => f.1 = g.1 ∧
        CTree.Matches Kt f.1 f.2 (g.2.toCTree r.program nm))
        ((((st.liftAt R.c).m2Norm R.x₀).m2Fz R.x₀).filter notGhostF) (r.m2Interval (r.m2z d)) := by
      have eR : r.graph.R (r.m2z d) = (R.e (st.S.right R.x₀)).val := by rw [enum_right r.graph R.e R.hR, R.hx]
      have eL : r.graph.L (r.m2z d) = (R.e (st.S.left R.x₀)).val := by rw [enum_left r.graph R.e R.hL, R.hx]
      rw [hF, List.filter_append, List.filter_append, filter_notGhostF_of gfb, filter_notGhostF_of gfc]
      unfold Record.m2Interval
      rw [eR, eL]
      refine List.rel_append (List.rel_append (R.hFr _) ?_) (R.hFr _)
      have hiff := matches_nil_iff hM gu nu
      by_cases hd : (r.treeAt (r.m2z d)).2.isEmptyEquality = true
      · have htd : (r.treeAt (r.m2z d)).2 = .equality .nil := by
          revert hd
          cases (r.treeAt (r.m2z d)).2 with
          | equality cs => cases cs <;> simp [RTree.isEmptyEquality]
          | _ => simp [RTree.isEmptyEquality]
        have hun : u.tree = .copy .nil := hiff.2 htd
        rw [if_pos hd, List.filter_cons_of_neg (by simp [notGhostF, hun, CTree.isGhost])]
        exact .nil
      · have hnd : (r.treeAt (r.m2z d)).2 ≠ .equality .nil := fun e => hd (by rw [e]; rfl)
        have hug : u.tree.isGhost = false := by
          cases hig : u.tree.isGhost
          · rfl
          · exact absurd (hiff.1 (CTree.eq_nil_of_isGhost nu hig)) hnd
        rw [if_neg hd, List.filter_cons_of_pos (by simp [notGhostF, hug]), List.filter_nil]
        refine .cons ⟨?_, hM⟩ .nil
        rw [R.hS, R.hx]
    refine forall₂_imp_mem_m2d hB fun f _ g hg hfg => ⟨hfg.1, ?_⟩
    rw [hA.toCTree_moved hI.toCore hI₁ h hx hx' hz' Kt nm R.yf R.ys (interval_mem_d hz' hg) (moved_keys hg), OL]
    exact CTree.Matches.mapLegs _ hfg.2
  · rw [if_neg (fun e => hy (R.e.injective (Fin.ext (e.trans ea.symm)))), List.append_nil]
    by_cases hB : y ∈ R.next.blacks.flatten
    · have gf := hc.1.2 _ (hblk.1 hB)
      have hfr' : R.next.fringes y = st.fringes ((R.move₁.cut ((st.liftAt R.c).m2Norm R.x₀).C).flag y) := by
        rw [hfr, Function.update_of_ne hy]
      rw [clean₃_fringes Kt R.next y (by rw [hfr']; exact hasGhost_of_fringe gf), if_pos hB, hfr',
        filter_notGhostF_of gf]
      exact hold _ hkk.2.2.1 hkk.2.1
    · rw [clean₃_fringes_of_not Kt R.next hB, hfr, Function.update_of_ne hy]
      exact hold _ hkk.2.2.1 hkk.2.1

end SymPlGH.Paper.Section14Record
