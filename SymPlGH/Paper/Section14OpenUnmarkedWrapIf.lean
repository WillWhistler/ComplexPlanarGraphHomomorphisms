module

public import SymPlGH.Paper.Section14OpenUnmarkedCanonUSimilar

/-!
# Wrapping the roots that become ghost strips (proof of Theorem 14.10)

`OState.wrapIf p` puts every root tree `t` with `p t` as the only child of a COPY vertex. For `CTree.ghostStripRoot`,
the strips whose child is a ghost once every ghost below it is removed, the cleaning after a move (`OState.clean₃`) is
similar to the state with these roots wrapped and every ghost removed at once (`clean₃_similar_canonU_wrapIf`): along
the removal of the ghosts one at a time the wrapped state keeps its cleaned state up to similarity, and once no ghost is
left the wrapping is that of the ghost roots.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Even.Open

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Source
open SymPlGH.Paper.Section14OpenUnmarked SymPlGH.Paper.Section14Record
open SymPlGH.Decision.Even (PlaneMaps)

variable {D : Type} [Fintype D] [DecidableEq D]

/-! ## Trees -/

/-- The tree `t` as the only child of a COPY vertex when `p t`. -/
def CTree.wrapIf (p : CTree → Bool) (t : CTree) : CTree := if p t then .copy (.cons t .nil) else t

/-- **A root strip whose child is a ghost once every ghost below it is removed.** -/
def CTree.ghostStripRoot : CTree → Bool
  | .strip _ _ _ c => c.gclean.isGhost
  | _ => false

section WrapTree

variable {K : StrandKit} {letters : List ℕ}

theorem CTree.wrapIf_cases (p : CTree → Bool) (t : CTree) :
    t.wrapIf p = t ∨ t.wrapIf p = .copy (.cons t .nil) := by
  unfold CTree.wrapIf
  by_cases h : p t = true
  · right; simp [h]
  · left; simp [h]

theorem CTree.items_wrapIf (p : CTree → Bool) (t : CTree) : (t.wrapIf p).items = t.items := by
  rcases t.wrapIf_cases p with h | h <;> rw [h]
  simp [CTree.items, CForest.items]

theorem CTree.legs_wrapIf (p : CTree → Bool) (t : CTree) : (t.wrapIf p).legs = t.legs := by
  rcases t.wrapIf_cases p with h | h <;> rw [h]
  simp [CTree.legs, CForest.legs]

theorem CTree.leaves_wrapIf (p : CTree → Bool) (t : CTree) : (t.wrapIf p).leaves = t.leaves := by
  rcases t.wrapIf_cases p with h | h <;> rw [h]
  simp [CTree.leaves, CForest.leaves]

theorem CTree.word_wrapIf (p : CTree → Bool) (t : CTree) : (t.wrapIf p).word K = t.word K := by
  rcases t.wrapIf_cases p with h | h <;> rw [h]
  simp [CTree.word, CForest.word]

theorem CTree.wf_wrapIf (p : CTree → Bool) (t : CTree) : (t.wrapIf p).WF K letters ↔ t.WF K letters := by
  rcases t.wrapIf_cases p with h | h <;> rw [h]
  simp [CTree.WF, CForest.WF]

theorem CTree.decsIn_wrapIf (p : CTree → Bool) (dd : List ℕ) (t : CTree) :
    (t.wrapIf p).DecsIn dd ↔ t.DecsIn dd := by
  rcases t.wrapIf_cases p with h | h <;> rw [h]
  simp [CTree.DecsIn, CForest.DecsIn]

theorem CTree.val_wrapIf (p : CTree → Bool) (t : CTree) (q : ℕ) (κ ℓ : ℕ → ℕ) :
    (t.wrapIf p).val K q κ ℓ = t.val K q κ ℓ := by
  rcases t.wrapIf_cases p with h | h <;> rw [h]
  simp [CTree.val, CForest.val]

end WrapTree

theorem CTree.isGhost_false_of_hasGhost {t : CTree} (h : t.hasGhost = true) : t.isGhost = false := by
  cases hg : t.isGhost with
  | false => rfl
  | true => rw [CTree.hasGhost_of_isGhost hg] at h; exact absurd h (by decide)

theorem CTree.ghostStripRoot_dropGhost {t : CTree} (h : t.hasGhost = true) :
    t.dropGhost.ghostStripRoot = t.ghostStripRoot := by
  cases t with
  | strip W a b c =>
      have hc : c.hasGhost = true := h
      simp only [CTree.dropGhost, CTree.ghostStripRoot, (CTree.gclean_dropGhost' hc).1]
  | copy cs => rfl
  | decoder _ _ => rfl
  | leaf _ => rfl

theorem CTree.hasGhost_wrapIf {p : CTree → Bool} {t : CTree} (h : t.hasGhost = true) :
    (t.wrapIf p).hasGhost = true := by
  rcases t.wrapIf_cases p with e | e <;> rw [e]
  · exact h
  · simp [CTree.hasGhost, CForest.hasGhost, h]

theorem CTree.dropGhost_wrapIf {t : CTree} (h : t.hasGhost = true) :
    (t.wrapIf CTree.ghostStripRoot).dropGhost = t.dropGhost.wrapIf CTree.ghostStripRoot ∧
      (t.wrapIf CTree.ghostStripRoot).theGhost = t.theGhost := by
  have hi := CTree.isGhost_false_of_hasGhost h
  have hq := CTree.ghostStripRoot_dropGhost h
  unfold CTree.wrapIf
  rw [hq]
  by_cases hp : t.ghostStripRoot = true
  · simp only [hp, ↓reduceIte, CTree.dropGhost, CForest.dropGhost, hi, h, CTree.theGhost, CForest.theGhost,
      Bool.false_eq_true]
    exact ⟨trivial, trivial⟩
  · simp only [hp, ↓reduceIte, Bool.false_eq_true]
    exact ⟨trivial, trivial⟩

theorem CTree.wrapIf_eq_wrapGhost {t : CTree} (h : t.hasGhost = false) :
    t.wrapIf CTree.ghostStripRoot = t.wrapGhost := by
  cases t with
  | strip W a b c =>
      have hc : c.hasGhost = false := h
      simp only [CTree.wrapIf, CTree.ghostStripRoot, (CTree.gclean_of_noGhost hc).1, CTree.wrapGhost]
  | copy cs => simp [CTree.wrapIf, CTree.ghostStripRoot, CTree.wrapGhost]
  | decoder _ _ => simp [CTree.wrapIf, CTree.ghostStripRoot, CTree.wrapGhost]
  | leaf _ => simp [CTree.wrapIf, CTree.ghostStripRoot, CTree.wrapGhost]

theorem CTree.stripMarks_wrapIf (p : CTree → Bool) (t : CTree) :
    (t.wrapIf fun s => p s.stripMarks).stripMarks = t.stripMarks.wrapIf p := by
  unfold CTree.wrapIf
  by_cases h : p t.stripMarks = true
  · simp only [h, ↓reduceIte]
    rfl
  · simp only [h, ↓reduceIte, Bool.false_eq_true]

/-! ## States -/

namespace OState

/-- **The state with the roots `t` with `p t` wrapped**, each the only child of a COPY vertex. -/
def wrapIf (p : CTree → Bool) (st : OState D) : OState D :=
  { st with verts := st.verts.map fun v => ⟨v.root, v.ds, v.tree.wrapIf p⟩ }

end OState

section WrapState

variable {Kt : OpenKit} {letters : List ℕ} {decs : Bool → List ℕ} {PM : PlaneMaps Kt.dim ℂ} {st : OState D}

theorem mem_wrapIf_verts {p : CTree → Bool} {u : VRec D} (hu : u ∈ (st.wrapIf p).verts) :
    ∃ v ∈ st.verts, u = ⟨v.root, v.ds, v.tree.wrapIf p⟩ := by
  obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hu
  exact ⟨v, hv, rfl⟩

theorem wrapIf_recs (p : CTree → Bool) :
    ((st.wrapIf p).verts.map fun v => (v.root, v.ds)) = st.verts.map fun v => (v.root, v.ds) := by
  simp [OState.wrapIf, List.map_map, Function.comp_def]

theorem wrapIf_leaves (p : CTree → Bool) :
    ((st.wrapIf p).verts.flatMap fun v => v.tree.leaves) = st.verts.flatMap fun v => v.tree.leaves := by
  simp [OState.wrapIf, List.flatMap_map, CTree.leaves_wrapIf]

theorem wrapIf_objLegs (p : CTree → Bool) : (st.wrapIf p).objLegs = st.objLegs := by
  simp [OState.objLegs, OState.wrapIf, List.flatMap_map, CTree.legs_wrapIf]
  rfl

/-- **Wrapping roots keeps the unmarked invariant.** -/
theorem uinv_wrapIf (p : CTree → Bool) (hu : UInv Kt letters decs PM st) :
    UInv Kt letters decs PM (st.wrapIf p) :=
  { records := by rw [wrapIf_recs]; exact hu.records
    cname_inj := hu.cname_inj
    cname_mark := hu.cname_mark
    corners := hu.corners
    items := fun u hu' => by
      obtain ⟨v, hv, rfl⟩ := mem_wrapIf_verts hu'
      rw [CTree.items_wrapIf]
      exact hu.items v hv
    seg_legs := hu.seg_legs
    tree_ok := fun u hu' => by
      obtain ⟨v, hv, rfl⟩ := mem_wrapIf_verts hu'
      obtain ⟨h₁, h₂, h₃⟩ := hu.tree_ok v hv
      refine ⟨(CTree.wf_wrapIf _ _).2 h₁, ?_, (CTree.decsIn_wrapIf _ _ _).2 h₃⟩
      rw [CTree.word_wrapIf, CTree.legs_wrapIf]
      exact h₂
    leaves_nodup := by rw [wrapIf_leaves]; exact hu.leaves_nodup
    fringe_ok := hu.fringe_ok
    legs_nodup := hu.legs_nodup
    legs_obj := by rw [wrapIf_objLegs]; exact hu.legs_obj
    region_mem := hu.region_mem
    pieces_face := hu.pieces_face
    outer_plane := hu.outer_plane
    sel := hu.sel
    supply := hu.supply }

theorem markedP_wrapIf (p : CTree → Bool) : (st.wrapIf p).markedP = st.markedP := by
  funext d
  apply propext
  constructor
  · rintro ⟨u, hu, hd, hm⟩
    obtain ⟨v, hv, rfl⟩ := mem_wrapIf_verts hu
    exact ⟨v, hv, hd, by rw [CTree.items_wrapIf] at hm; exact hm⟩
  · rintro ⟨v, hv, hd, hm⟩
    exact ⟨⟨v.root, v.ds, v.tree.wrapIf p⟩, List.mem_map_of_mem hv, hd, by rw [CTree.items_wrapIf]; exact hm⟩

/-- **Wrapping roots keeps the invariant.** -/
theorem StateInv.wrapIf (p : CTree → Bool) (inv : StateInv Kt letters decs PM st) :
    StateInv Kt letters decs PM (st.wrapIf p) :=
  { records := by rw [wrapIf_recs]; exact inv.records
    cname_inj := inv.cname_inj
    cname_mark := inv.cname_mark
    corners := inv.corners
    items := fun u hu' => by
      obtain ⟨v, hv, rfl⟩ := mem_wrapIf_verts hu'
      rw [CTree.items_wrapIf]
      exact inv.items v hv
    seg_items := inv.seg_items
    tree_ok := fun u hu' => by
      obtain ⟨v, hv, rfl⟩ := mem_wrapIf_verts hu'
      obtain ⟨h₁, h₂, h₃⟩ := inv.tree_ok v hv
      refine ⟨(CTree.wf_wrapIf _ _).2 h₁, ?_, (CTree.decsIn_wrapIf _ _ _).2 h₃⟩
      rw [CTree.word_wrapIf, CTree.legs_wrapIf]
      exact h₂
    leaves_nodup := by rw [wrapIf_leaves]; exact inv.leaves_nodup
    marks_left := fun u hu' hm => by
      obtain ⟨v, hv, rfl⟩ := mem_wrapIf_verts hu'
      rw [CTree.items_wrapIf] at hm
      exact inv.marks_left v hv hm
    fringe_ok := inv.fringe_ok
    piece_ok := inv.piece_ok
    legs_nodup := inv.legs_nodup
    legs_obj := by rw [wrapIf_objLegs]; exact inv.legs_obj
    region_mem := inv.region_mem
    inner_marks := inv.inner_marks
    pieces_shape := inv.pieces_shape
    outer_ok := inv.outer_ok
    sel := by rw [markedP_wrapIf]; exact inv.sel }

/-- **Stripping the marks after wrapping** is wrapping, for the predicate read on the stripped trees, after stripping. -/
theorem strip_wrapIf (p : CTree → Bool) (st : OState D) :
    (st.wrapIf fun s => p s.stripMarks).strip = st.strip.wrapIf p := by
  simp only [OState.strip, OState.wrapIf, List.map_map, Function.comp_def, CTree.stripMarks_wrapIf]
  rfl

end WrapState

/-! ## States with their records listed in another order -/

theorem similar_relistV {dim : ℕ → ℕ} (s : OState D) {vs : List (VRec D)} (hp : vs.Perm s.verts)
    (hw : ∀ L ∈ s.whites.map (·.ds) ++ facePieces s.pieces, ∀ w ∈ L, s.C.faceColour w = false) :
    ({ s with verts := vs } : OState D).Similar dim s :=
  ⟨rfl, hp, List.Perm.refl _, rfl, rfl, fun _ _ => rfl, rfl, rfl, List.Perm.refl _,
    List.Perm.refl _, hw, fun _ _ => rfl,
    ⟨s.whites, List.Perm.refl _, List.forall₂_same.mpr fun _ _ => ⟨rfl, fun _ _ => rfl⟩⟩⟩

theorem similar_relistV' {dim : ℕ → ℕ} (s : OState D) {vs : List (VRec D)} (hp : s.verts.Perm vs)
    (hw : ∀ L ∈ s.whites.map (·.ds) ++ facePieces s.pieces, ∀ w ∈ L, s.C.faceColour w = false) :
    s.Similar dim ({ s with verts := vs } : OState D) :=
  ⟨rfl, hp, List.Perm.refl _, rfl, rfl, fun _ _ => rfl, rfl, rfl, List.Perm.refl _,
    List.Perm.refl _, hw, fun _ _ => rfl,
    ⟨s.whites, List.Perm.refl _, List.forall₂_same.mpr fun _ _ => ⟨rfl, fun _ _ => rfl⟩⟩⟩

/-! ## Removing the ghosts one at a time -/

section Steps

variable {Kt : OpenKit} {letters : List ℕ} {decs : Bool → List ℕ} {PM : PlaneMaps Kt.dim ℂ}

theorem uinv_white {st : OState D} (hu : UInv Kt letters decs PM st) :
    ∀ L ∈ st.whites.map (·.ds) ++ facePieces st.pieces, ∀ w ∈ L, st.C.faceColour w = false :=
  fun L hL w hw => uinv_face_white hu hL w hw

/-- **Removing the first ghost, then wrapping, keeps the cleaned state of the wrapped state**, up to similarity. -/
theorem canonU_wrapIf_dropGhost {st : OState D} (hu : UInv Kt letters decs PM st) {ds₀ : List D}
    (hp : st.pieces = [.face ds₀]) :
    (((st.dropGhost Kt).wrapIf CTree.ghostStripRoot).canonU Kt).Similar Kt.dim
      ((st.wrapIf CTree.ghostStripRoot).canonU Kt) := by
  set q := CTree.ghostStripRoot with hq
  have huA : UInv Kt letters decs PM (st.wrapIf q) := uinv_wrapIf q hu
  have hpA : (st.wrapIf q).pieces = [.face ds₀] := hp
  unfold OState.dropGhost
  split
  · rename_i h
    obtain ⟨pre, post, v, hv, hg, hgv, hgo⟩ := ghostVerts_split (List.any_eq_true.mp h)
    set wr : VRec D → VRec D := fun v => ⟨v.root, v.ds, v.tree.wrapIf q⟩ with hwr
    set A := st.wrapIf q with hA
    have hAv : A.verts = pre.map wr ++ wr v :: post.map wr := by
      show st.verts.map wr = _
      rw [hv, List.map_append, List.map_cons]
    set A' : OState D := { A with verts := wr v :: (pre.map wr ++ post.map wr) } with hA'
    have hperm : (wr v :: (pre.map wr ++ post.map wr)).Perm A.verts := by
      rw [hAv]; exact List.perm_middle.symm
    have hwA := uinv_white huA
    have hAA' : A.Similar Kt.dim A' := similar_relistV' A hperm.symm hwA
    have hA'A : A'.Similar Kt.dim A := similar_relistV A hperm hwA
    have huA' : UInv Kt letters decs PM A' := UInv.of_similar hAA' huA
    have hpA' : A'.pieces = [.face ds₀] := hp
    have hgw : (wr v).tree.hasGhost = true := CTree.hasGhost_wrapIf hg
    obtain ⟨hdw, htw⟩ := CTree.dropGhost_wrapIf hg
    have hgv' : ghostVerts A'.verts = [] ++ ⟨(wr v).root, (wr v).ds, (wr v).tree.dropGhost⟩ ::
        (pre.map wr ++ post.map wr) := by
      show ghostVerts (wr v :: _) = _
      simp only [ghostVerts, hgw, ↓reduceIte, List.nil_append]
    have hgo' : ghostOf A'.verts = (wr v).tree.theGhost := by
      show ghostOf (wr v :: _) = _
      simp only [ghostOf, hgw, ↓reduceIte]
    have h₁ := canonU_dropGhost₁ huA' (pre := []) (post := pre.map wr ++ post.map wr) (v := wr v) rfl hgw hgv'
      hgo' hpA'
    -- the state after the removal, wrapped, is the removal from `A'` with the records listed in another order
    have hL : A'.ghostLegs = st.ghostLegs := by
      unfold OState.ghostLegs; rw [hgo', hgo]; exact congrArg CTree.legs htw
    have hY : A'.ghostY = st.ghostY := by
      unfold OState.ghostY; rw [hgo', hgo]; exact congrArg CTree.ghostWord htw
    have hO : A'.ghostOuter Kt = st.ghostOuter Kt := by
      unfold OState.ghostOuter; rw [hL, hY]; rfl
    have hE : A'.dropGhost₁ Kt = { ((st.dropGhost₁ Kt).wrapIf q) with
        verts := ⟨(wr v).root, (wr v).ds, (wr v).tree.dropGhost⟩ :: (pre.map wr ++ post.map wr) } := by
      unfold OState.dropGhost₁
      rw [hgv', hL, hY, hO]
      rfl
    have hpermB : ((st.dropGhost₁ Kt).wrapIf q).verts.Perm
        (⟨(wr v).root, (wr v).ds, (wr v).tree.dropGhost⟩ :: (pre.map wr ++ post.map wr)) := by
      show (ghostVerts st.verts).map wr |>.Perm _
      rw [hgv, List.map_append, List.map_cons]
      have : wr ⟨v.root, v.ds, v.tree.dropGhost⟩ = ⟨(wr v).root, (wr v).ds, (wr v).tree.dropGhost⟩ := by
        show (⟨v.root, v.ds, v.tree.dropGhost.wrapIf CTree.ghostStripRoot⟩ : VRec D) =
          ⟨v.root, v.ds, (v.tree.wrapIf CTree.ghostStripRoot).dropGhost⟩
        rw [hdw]
      rw [this]
      exact List.perm_middle
    have huB : UInv Kt letters decs PM ((st.dropGhost₁ Kt).wrapIf q) := by
      have hu₁ := uinv_dropGhost' hu hp
      unfold OState.dropGhost at hu₁
      rw [ite_eq_left_iff.mpr (fun hn => absurd h hn)] at hu₁
      exact uinv_wrapIf q hu₁
    have hpB : ((st.dropGhost₁ Kt).wrapIf q).pieces = [.face ds₀] := hp
    have hB : ((st.dropGhost₁ Kt).wrapIf q).Similar Kt.dim (A'.dropGhost₁ Kt) := by
      rw [hE]; exact similar_relistV' _ hpermB (uinv_white huB)
    exact ((hB.canonU huB hpB).trans h₁).trans (hA'A.canonU huA' hpA')
  · cases hge : st.ghostEdge with
    | none =>
        exact OState.Similar.refl _ fun L hL w hw => uinv_face_white (uinv_canonU huA hpA) hL w hw
    | some e =>
        obtain ⟨he, hg⟩ := ghostEdge_some hge
        exact canonU_dropFringe₁ huA (e := e) he hg hpA

/-- **Removing the ghosts one at a time, then wrapping, keeps the cleaned state of the wrapped state**, up to
similarity. -/
theorem canonU_wrapIf_iterate :
    ∀ (n : ℕ) {st : OState D} (_ : UInv Kt letters decs PM st) {ds₀ : List D} (_ : st.pieces = [.face ds₀]),
      ((((OState.dropGhost Kt)^[n] st).wrapIf CTree.ghostStripRoot).canonU Kt).Similar Kt.dim
        ((st.wrapIf CTree.ghostStripRoot).canonU Kt)
  | 0, st, hu, _, hp => by
    show ((st.wrapIf CTree.ghostStripRoot).canonU Kt).Similar Kt.dim _
    exact OState.Similar.refl _ fun L hL w hw =>
      uinv_face_white (uinv_canonU (uinv_wrapIf CTree.ghostStripRoot hu) hp) hL w hw
  | n + 1, st, hu, ds₀, hp => by
      rw [Function.iterate_succ_apply]
      have hu₁ := uinv_dropGhost' hu hp
      exact (canonU_wrapIf_iterate n hu₁ (by rw [(dropGhost_kept Kt st).2.2.1]; exact hp)).trans
        (canonU_wrapIf_dropGhost hu hp)

/-- **The cleaning after a move is similar to the state with the roots that become ghost strips wrapped and every
ghost removed at once.** -/
theorem clean₃_similar_canonU_wrapIf {st : OState D} (hu : UInv Kt letters decs PM st) {ds₀ : List D}
    (hp : st.pieces = [.face ds₀]) :
    (st.clean₃ Kt).Similar Kt.dim ((st.wrapIf CTree.ghostStripRoot).canonU Kt) := by
  have h₁ := canonU_wrapIf_iterate (ghostSize st) hu hp
  have e : ((OState.dropGhost Kt)^[ghostSize st] st).wrapIf CTree.ghostStripRoot = (st.dropGhosts Kt).wrapRoot := by
    show (st.dropGhosts Kt).wrapIf CTree.ghostStripRoot = _
    have hng := (dropGhosts_noGhost Kt st).1
    unfold OState.wrapIf OState.wrapRoot
    congr 1
    refine List.map_congr_left fun v hv => ?_
    rw [CTree.wrapIf_eq_wrapGhost (hng v hv)]
  rw [e] at h₁
  exact (clean₃_similar_canon₃ hu hp).trans h₁

end Steps

end SymPlGH.Decision.Even.Open
