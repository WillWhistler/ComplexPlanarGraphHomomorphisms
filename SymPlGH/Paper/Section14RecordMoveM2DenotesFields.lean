module

public import SymPlGH.Paper.Section14RecordMoveM2DenotesKeys

/-!
# The letters, legs and corners of a record from its trees (proof of Lemma 14.23)

When the trees of a record match the root trees and the fringes of an unmarked open state with the invariant, at the
darts of an enumeration (the darts clauses of `Denotes`), the other fields follow from the invariant of the state:

* the letters of the legs of every tree are those of its contour word (`letters_of_darts`);
* the corners of the state are the corner leaves of the trees and the root corners of the vertices
  (`corners_of_darts`);
* when the fringes on the white faces have no legs, the legs of the state are the legs of the trees
  (`legs_of_darts`); a record that the state is the diagram of has no legs on the white faces
  (`white_fringeLegs`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Source SymPlGH.Decision.Even.Open
open SymPlGH.Paper.Section14OpenUnmarked

/-! ## Lists -/

theorem mem_zip_map_self {α β : Type} (f : α → β) : ∀ (l : List α) {a : α × β}, a ∈ l.zip (l.map f) → f a.1 = a.2
  | [], _, h => by simp at h
  | x :: l, a, h => by
    simp only [List.map_cons, List.zip_cons_cons, List.mem_cons] at h
    rcases h with rfl | h
    · rfl
    · exact mem_zip_map_self f l h

theorem lookup_of_mem_nodup {β : Type} : ∀ {l : List (ℕ × β)} {k : ℕ} {b : β}, (l.map Prod.fst).Nodup →
    (k, b) ∈ l → l.lookup k = some b
  | [], _, _, _, h => absurd h List.not_mem_nil
  | (j, c) :: l, k, b, hnd, h => by
    simp only [List.map_cons, List.nodup_cons] at hnd
    rcases List.mem_cons.mp h with e | h
    · simp only [Prod.mk.injEq] at e
      obtain ⟨rfl, rfl⟩ := e
      simp
    · have hkj : k ≠ j := fun e => hnd.1 (e ▸ List.mem_map_of_mem (f := Prod.fst) h)
      have : (k == j) = false := by simpa using hkj
      rw [List.lookup_cons, this]
      exact lookup_of_mem_nodup hnd.2 h

theorem lookup_eq_none_of_not_mem {β : Type} : ∀ {l : List (ℕ × β)} {k : ℕ}, k ∉ l.map Prod.fst → l.lookup k = none
  | [], _, _ => rfl
  | (j, c) :: l, k, h => by
    simp only [List.map_cons, List.mem_cons, not_or] at h
    have : (k == j) = false := by simpa using h.1
    rw [List.lookup_cons, this]
    exact lookup_eq_none_of_not_mem h.2

theorem forall₂_mem_right_m2d {α β : Type} {R : α → β → Prop} :
    ∀ {l : List α} {m : List β}, List.Forall₂ R l m → ∀ b ∈ m, ∃ a ∈ l, R a b
  | [], [], .nil, _, h => by simp at h
  | a :: _, _ :: _, .cons h₁ h₂, b, hb => by
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ⟨a, List.mem_cons_self, h₁⟩
    · obtain ⟨a', ha', h'⟩ := forall₂_mem_right_m2d h₂ b hb
      exact ⟨a', List.mem_cons_of_mem _ ha', h'⟩


/-- **A flattening over a complete list is one over a part of it**, when the rest maps to nothing. -/
theorem flatMap_perm_of_vanish {α β : Type} [DecidableEq α] {J U : List α} (f : α → List β) (hJ : J.Nodup)
    (hU : U.Nodup) (hsub : ∀ y ∈ J, y ∈ U) (hz : ∀ y ∈ U, y ∉ J → f y = []) :
    (U.flatMap f).Perm (J.flatMap f) := by
  have hp : U.Perm (J ++ U.filter fun y => y ∉ J) := by
    refine (List.perm_ext_iff_of_nodup hU ?_).2 fun a => ?_
    · refine List.nodup_append.mpr ⟨hJ, hU.filter _, ?_⟩
      intro a ha b hb e
      subst e
      simp [ha] at hb
    · simp only [List.mem_append, List.mem_filter, decide_eq_true_eq]
      constructor
      · intro h; by_cases hj : a ∈ J
        · exact Or.inl hj
        · exact Or.inr ⟨h, hj⟩
      · rintro (h | ⟨h, -⟩)
        · exact hsub a h
        · exact h
  refine (hp.flatMap_right f).trans ?_
  rw [List.flatMap_append]
  have : (U.filter fun y => y ∉ J).flatMap f = [] := by
    refine List.flatMap_eq_nil_iff.mpr fun y hy => ?_
    obtain ⟨h₁, h₂⟩ := List.mem_filter.mp hy
    exact hz y h₁ (by simpa using h₂)
  rw [this, List.append_nil]

variable {Kt : OpenKit} {letters : List ℕ} {decs : Bool → List ℕ}
  {PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ} {D : Type} [Fintype D] [DecidableEq D]


/-! ## Facts of the invariant -/

section Inv

variable {st : OState D} (hu : UInv Kt letters decs PM st)
include hu

/-- **The darts of the black faces are the darts of black colour.** -/
theorem mem_blacks_iff_m2d (y : D) : y ∈ st.blacks.flatten ↔ st.C.faceColour y = true := by
  constructor
  · intro h
    obtain ⟨L, hL, hy⟩ := List.mem_flatten.mp h
    exact (hu.records.blackCycle L hL).2 y hy
  · intro hc
    have := hu.records.face_cover y
    simp only [List.flatten_append, List.mem_append] at this
    rcases this with (h | h) | h
    · exact h
    · obtain ⟨L, hL, hy⟩ := List.mem_flatten.mp h
      rw [(hu.records.whiteCycle L hL).2 y hy] at hc; exact absurd hc (by decide)
    · obtain ⟨L, hL, hy⟩ := List.mem_flatten.mp h
      rw [(hu.records.outerCycle L hL).2 y hy] at hc; exact absurd hc (by decide)

theorem blacks_nodup_m2d : st.blacks.flatten.Nodup := by
  have := hu.records.faceNodup
  simp only [List.flatten_append] at this
  exact (List.nodup_append.mp (List.nodup_append.mp this).1).1

/-- The corner after a dart of a black face is black. -/
theorem black_right_iff (y : D) : st.black (st.S.right y) = st.C.faceColour y := by
  unfold OState.black
  have := st.C.colourAtFace y
  rw [Equiv.Perm.mul_apply] at this
  exact this

/-- **The leaves of a root tree are the names of its black corners.** -/
theorem leaves_eq_blacks {v : VRec D} (hv : v ∈ st.verts) :
    v.tree.leaves = (v.ds.filter st.black).map st.cname := by
  rw [CTree.leaves_eq_items, hu.items v hv]
  have key : ∀ l : List D, ((l.map st.cornerItems).flatten.filterMap Sum.getRight?) =
      (l.filter st.black).map st.cname := by
    intro l
    induction l with
    | nil => rfl
    | cons x l ih =>
      simp only [List.map_cons, List.flatten_cons, List.filterMap_append, ih, List.filter_cons]
      unfold OState.cornerItems
      cases hb : st.black x
      · simp only [Bool.false_eq_true, ↓reduceIte, List.nil_append]
        refine (List.filterMap_eq_nil_iff.mpr fun a ha => ?_).symm ▸ rfl
        obtain ⟨n, rfl⟩ := hu.seg_legs x hb a ha
        rfl
      · simp
  exact key v.ds

theorem verts_darts_perm : (st.verts.flatMap fun v => v.root :: v.ds).Perm (Finset.univ : Finset D).toList := by
  have hnd : (st.verts.flatMap fun v => v.root :: v.ds).Nodup := by
    have h := hu.records.vertNodup
    simpa [List.flatMap_map] using h
  refine (List.perm_ext_iff_of_nodup hnd (Finset.nodup_toList _)).2 fun a => ?_
  have h := hu.records.vertCover a
  simp only [List.flatMap_map] at h
  simp [h]

end Inv

section Darts

variable {st : OState D} (hu : UInv Kt letters decs PM st) {r : Record} {nm : Naming}
  (e : D ≃ Fin r.graph.count)
  (hV : ∃ vs : List (VRec D), vs.Perm st.verts ∧ List.Forall₂ (fun (v : VRec D) (w : ℕ × RTree) =>
      (e v.root).val = w.1 ∧ CTree.Matches Kt (st.C.shore v.root) v.tree (w.2.toCTree r.program nm))
        vs r.vertexTrees)
  (hFr : ∀ x, List.Forall₂ (fun (f : Bool × CTree) (g : Bool × RTree) => f.1 = g.1 ∧
      CTree.Matches Kt f.1 f.2 (g.2.toCTree r.program nm)) (st.fringes x)
        ((r.stretches.lookup (e x).val).getD []))
  (hkeyed : (r.stretches.map Prod.fst).Nodup ∧ ∀ s ∈ r.stretches, s.1 < r.graph.count)

include hkeyed in
/-- The dart of a stretch reads the stretch. -/
theorem stretch_dart {s : ℕ × List (Bool × RTree)} (hs : s ∈ r.stretches) :
    (r.stretches.lookup (e (e.symm ⟨s.1, hkeyed.2 s hs⟩)).val).getD [] = s.2 := by
  rw [Equiv.apply_symm_apply]
  exact congrArg (·.getD []) (lookup_of_mem_nodup hkeyed.1 hs)

include hu hV hFr hkeyed in
/-- **The letters of the legs of every tree of the record are those of its contour word.** -/
theorem letters_of_darts (hS : ∀ x, st.C.shore x = r.graph.shore.getD (e x) false) :
    ∀ t ∈ r.strandTrees nm, ∀ a ∈ t.2.legs.zip (t.2.word (Kt.strand t.1)), st.ltr a.1 = a.2 := by
  intro t ht a ha
  simp only [Record.strandTrees, List.mem_append, List.mem_map, List.mem_flatMap] at ht
  rcases ht with ⟨w, hw, rfl⟩ | ⟨s, hs, g, hg, rfl⟩
  · obtain ⟨vs, hvs, hF⟩ := hV
    obtain ⟨v, hv, hvw⟩ := forall₂_mem_right_m2d hF w hw
    have hv' := hvs.mem_iff.mp hv
    have hsh : r.graph.shore.getD w.1 false = st.C.shore v.root := by rw [hS, hvw.1]
    simp only [hsh] at ha
    rw [← hvw.2.1.legs, ← hvw.2.1.2.1, (hu.tree_ok v hv').2.1] at ha
    exact mem_zip_map_self _ _ ha
  · have hF := hFr (e.symm ⟨s.1, hkeyed.2 s hs⟩)
    rw [stretch_dart e hkeyed hs] at hF
    obtain ⟨f, hf, hfg⟩ := forall₂_mem_right_m2d hF g hg
    simp only at ha
    rw [← hfg.1, ← hfg.2.1.legs, ← hfg.2.1.2.1,
      (hu.fringe_ok _ f hf).2.2.1] at ha
    exact mem_zip_map_self _ _ ha

include hu hFr hkeyed in
/-- The trees of the stretches have no leaves. -/
theorem stretch_leaves_nil : ∀ t ∈ r.stretches.flatMap (fun s => s.2.map fun g => g.2.toCTree r.program nm),
    t.leaves = [] := by
  intro t ht
  simp only [List.mem_flatMap, List.mem_map] at ht
  obtain ⟨s, hs, g, hg, rfl⟩ := ht
  have hF := hFr (e.symm ⟨s.1, hkeyed.2 s hs⟩)
  rw [stretch_dart e hkeyed hs] at hF
  obtain ⟨f, hf, hfg⟩ := forall₂_mem_right_m2d hF g hg
  rw [← hfg.2.1.leaves]
  exact (hu.fringe_ok _ f hf).1

include hV in
theorem vertex_flatMap_eq {β : Type} (F : CTree → List β) (hF : ∀ {s : Bool} {T t : CTree}, CTree.Agrees Kt s T t → F T = F t) :
    ∃ vs : List (VRec D), vs.Perm st.verts ∧
      vs.flatMap (fun v => F v.tree) = (r.vertexTrees.map fun w => w.2.toCTree r.program nm).flatMap F := by
  obtain ⟨vs, hvs, hFv⟩ := hV
  refine ⟨vs, hvs, ?_⟩
  have key : ∀ {A : List (VRec D)} {B : List (ℕ × RTree)}, List.Forall₂ (fun (v : VRec D) (w : ℕ × RTree) =>
      (e v.root).val = w.1 ∧ CTree.Matches Kt (st.C.shore v.root) v.tree (w.2.toCTree r.program nm)) A B →
      A.flatMap (fun v => F v.tree) = (B.map fun w => w.2.toCTree r.program nm).flatMap F := by
    intro A B h
    induction h with
    | nil => rfl
    | cons h _ ih => simp only [List.flatMap_cons, List.map_cons, ih, hF h.2.1]
  exact key hFv

include hu hV hFr hkeyed in
/-- **The corners of the state are the corner leaves of the trees and the root corners of the vertices.** -/
theorem corners_of_darts :
    st.corners.Perm ((r.ctrees nm).flatMap CTree.leaves ++ st.verts.map fun v => st.cname v.root) := by
  obtain ⟨vs, hvs, hve⟩ := vertex_flatMap_eq e hV CTree.leaves fun h => h.leaves
  have hct : (r.ctrees nm).flatMap CTree.leaves = vs.flatMap fun v => v.tree.leaves := by
    unfold Record.ctrees
    rw [List.flatMap_append, ← hve, List.flatMap_eq_nil_iff.mpr (stretch_leaves_nil hu e hFr hkeyed),
      List.append_nil]
  rw [hct]
  -- both sides are the names of the black corners
  have hU : ∀ l : List (VRec D), (∀ v ∈ l, v ∈ st.verts) →
      (l.flatMap (fun v => v.tree.leaves) ++ l.map fun v => st.cname v.root).Perm
        (((l.flatMap fun v => v.root :: v.ds).filter st.black).map st.cname) := by
    intro l
    induction l with
    | nil => intro _; exact List.Perm.refl _
    | cons v l ih =>
      intro hl
      have hv := hl v List.mem_cons_self
      have hb : st.black v.root = true := hu.records.rootBlack (v.root, v.ds) (List.mem_map_of_mem hv)
      simp only [List.flatMap_cons, List.map_cons, List.filter_append, List.filter_cons, hb, ↓reduceIte,
        List.map_append, List.cons_append, leaves_eq_blacks hu hv]
      have ih' := ih fun w hw => hl w (List.mem_cons_of_mem _ hw)
      refine List.perm_middle.trans (List.Perm.cons _ ?_)
      rw [List.append_assoc]
      exact List.Perm.append_left _ (by simpa using ih')
  have h₁ := hU st.verts fun v hv => hv
  have h₂ : (vs.flatMap (fun v => v.tree.leaves) ++ st.verts.map fun v => st.cname v.root).Perm
      (st.verts.flatMap (fun v => v.tree.leaves) ++ st.verts.map fun v => st.cname v.root) :=
    (hvs.flatMap_right _).append_right _
  refine List.Perm.trans ?_ (h₂.trans h₁).symm
  refine hu.corners.trans ?_
  have hmap : (st.blacks.flatten.map fun x => st.cname (st.S.right x)) =
      (st.blacks.flatten.map st.S.right).map st.cname := by simp [List.map_map, Function.comp_def]
  rw [hmap]
  refine List.Perm.map _ ?_
  have hR : (st.blacks.flatten.map st.S.right).Perm ((Finset.univ : Finset D).toList.filter st.black) := by
    refine (List.perm_ext_iff_of_nodup ((blacks_nodup_m2d hu).map st.S.right.injective)
      ((Finset.nodup_toList _).filter _)).2 fun y => ?_
    simp only [List.mem_map, List.mem_filter, Finset.mem_toList, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨x, hx, rfl⟩
      rw [black_right_iff hu]; exact (mem_blacks_iff_m2d hu x).1 hx
    · intro hy
      refine ⟨st.S.right y, (mem_blacks_iff_m2d hu _).2 ?_, st.C.pairInvolutive y⟩
      rw [← black_right_iff hu, st.C.pairInvolutive y]; exact hy
  exact hR.trans (((verts_darts_perm hu).filter _).symm)

include hV hFr hkeyed in
/-- **The legs of the trees of a record**: those of the root trees of the state and of the fringes of the darts of
its stretches; the other darts have fringes without legs. -/
theorem ctrees_legs_split : ∃ (vs : List (VRec D)) (J : List D), vs.Perm st.verts ∧ J.Nodup ∧
    (∀ y, y ∉ J → st.deco.fringeLegs y = []) ∧
    (r.ctrees nm).flatMap CTree.legs = vs.flatMap (fun v => v.tree.legs) ++ J.flatMap st.deco.fringeLegs := by
  obtain ⟨vs, hvs, hve⟩ := vertex_flatMap_eq e hV CTree.legs fun h => h.legs
  -- the stretches read the fringes of their darts
  let J : List D := dartsOf e (r.stretches.map Prod.fst)
  have hJ : ∀ l : List (ℕ × List (Bool × RTree)), (∀ s ∈ l, s ∈ r.stretches) →
      l.flatMap (fun s => (s.2.map fun g => g.2.toCTree r.program nm).flatMap CTree.legs) =
        (dartsOf e (l.map Prod.fst)).flatMap st.deco.fringeLegs := by
    intro l
    induction l with
    | nil => intro _; rfl
    | cons s l ih =>
      intro hl
      have hs := hl s List.mem_cons_self
      have hlt := hkeyed.2 s hs
      have hd : dartsOf e ((s :: l).map Prod.fst) = e.symm ⟨s.1, hlt⟩ :: dartsOf e (l.map Prod.fst) := by
        simp [dartsOf, hlt]
      rw [hd, List.flatMap_cons, List.flatMap_cons, ih fun s' h' => hl s' (List.mem_cons_of_mem _ h')]
      congr 1
      have hF := hFr (e.symm ⟨s.1, hlt⟩)
      rw [stretch_dart e hkeyed hs] at hF
      rw [List.flatMap_map]
      exact (fringeLegs_of_matches r.program nm hF).symm
  have hJnd : J.Nodup := by
    refine List.Nodup.filterMap ?_ hkeyed.1
    intro i j y hi hj
    simp only [Option.mem_def] at hi hj
    split at hi <;> split at hj <;> simp_all
    subst hi
    have := congrArg (fun x => (e x).val) hj
    exact (by simpa using this : j = i).symm
  have hmemJ : ∀ y, y ∈ J ↔ (e y).val ∈ r.stretches.map Prod.fst := by
    intro y
    simp only [J, dartsOf, List.mem_filterMap]
    constructor
    · rintro ⟨i, hi, hy⟩
      split at hy
      · simp only [Option.some.injEq] at hy
        subst hy; simpa using hi
      · simp at hy
    · intro h
      exact ⟨(e y).val, h, by simp⟩
  have hempty : ∀ y, y ∉ J → st.deco.fringeLegs y = [] := by
    intro y hy
    have hn := lookup_eq_none_of_not_mem (fun h => hy ((hmemJ y).2 h))
    have hF := hFr y
    rw [hn, Option.getD_none, List.forall₂_nil_right_iff] at hF
    show (st.fringes y).flatMap _ = []
    rw [hF]; rfl
  have hst : (r.stretches.flatMap fun s => (s.2.map fun g => g.2.toCTree r.program nm).flatMap CTree.legs) =
      J.flatMap st.deco.fringeLegs := hJ r.stretches fun s h => h
  have hct : (r.ctrees nm).flatMap CTree.legs =
      vs.flatMap (fun v => v.tree.legs) ++ J.flatMap st.deco.fringeLegs := by
    unfold Record.ctrees
    rw [List.flatMap_append, ← hve, ← hst, List.flatMap_assoc]
  exact ⟨vs, J, hvs, hJnd, hempty, hct⟩

include hu hV hFr hkeyed in
/-- **The legs of the state are the legs of the trees**, when the fringes on the white faces have no legs. -/
theorem legs_of_darts (hW : ∀ x, st.C.faceColour x = false → st.deco.fringeLegs x = []) :
    st.legs.Perm ((r.ctrees nm).flatMap CTree.legs) := by
  obtain ⟨vs, J, hvs, hJnd, hempty, hct⟩ := ctrees_legs_split e hV hFr hkeyed
  rw [hct]
  have hU := Finset.nodup_toList (Finset.univ : Finset D)
  have hpJ := flatMap_perm_of_vanish st.deco.fringeLegs hJnd hU (fun y _ => Finset.mem_toList.mpr (Finset.mem_univ y))
    fun y _ hy => hempty y hy
  have hpB := flatMap_perm_of_vanish st.deco.fringeLegs (blacks_nodup_m2d hu) hU
    (fun y _ => Finset.mem_toList.mpr (Finset.mem_univ y)) fun y _ hy => hW y (by
      cases hc : st.C.faceColour y
      · rfl
      · exact absurd ((mem_blacks_iff_m2d hu y).2 hc) hy)
  have htp : treePieces st.pieces = [] := by
    rcases hu.pieces_face with ⟨ds, h⟩ | ⟨h, -⟩ <;> rw [h] <;> rfl
  refine hu.legs_obj.symm.trans ?_
  unfold OState.objLegs
  rw [htp, List.flatMap_nil, List.append_nil]
  exact (hvs.flatMap_right _).symm.append (hpB.symm.trans hpJ)

include hu hV hFr hkeyed in
/-- **A state that is the diagram of a record has no fringe legs on its white faces.** -/
theorem white_fringeLegs (hlegs : st.legs.Perm ((r.ctrees nm).flatMap CTree.legs)) :
    ∀ x, st.C.faceColour x = false → st.deco.fringeLegs x = [] := by
  obtain ⟨vs, J, hvs, hJnd, hempty, hct⟩ := ctrees_legs_split e hV hFr hkeyed
  rw [hct] at hlegs
  have htp : treePieces st.pieces = [] := by
    rcases hu.pieces_face with ⟨ds, h⟩ | ⟨h, -⟩ <;> rw [h] <;> rfl
  have hobj := hu.legs_obj
  unfold OState.objLegs at hobj
  rw [htp, List.flatMap_nil, List.append_nil] at hobj
  have hp : (st.verts.flatMap (fun v => v.tree.legs) ++ J.flatMap st.deco.fringeLegs).Perm
      (st.verts.flatMap (fun v => v.tree.legs) ++ st.blacks.flatten.flatMap st.deco.fringeLegs) :=
    (((hvs.flatMap_right _).append_right _).symm.trans hlegs.symm).trans hobj.symm
  have hJB := (List.perm_append_left_iff _).mp hp
  have hnd : (J.flatMap st.deco.fringeLegs).Nodup :=
    hJB.nodup_iff.mpr (List.Nodup.of_append_right (hobj.nodup_iff.mpr hu.legs_nodup))
  intro x hx
  by_contra hne
  obtain ⟨n, hn⟩ := List.exists_mem_of_ne_nil _ hne
  have hxJ : x ∈ J := by by_contra h; exact hne (hempty x h)
  have hnB : n ∈ st.blacks.flatten.flatMap st.deco.fringeLegs :=
    hJB.mem_iff.mp (List.mem_flatMap.mpr ⟨x, hxJ, hn⟩)
  obtain ⟨y, hy, hny⟩ := List.mem_flatMap.mp hnB
  have hyJ : y ∈ J := by
    by_contra h; rw [hempty y h] at hny; exact absurd hny List.not_mem_nil
  have hxy : x ≠ y := by
    rintro rfl
    rw [(mem_blacks_iff_m2d hu x).1 hy] at hx
    exact absurd hx (by decide)
  exact keys_disjoint_m2d hnd hxJ hyJ hxy hn hny

end Darts

end SymPlGH.Paper.Section14Record
