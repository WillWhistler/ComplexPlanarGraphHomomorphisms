module

public import SymPlGH.Paper.Section14RecordMoveShadedDenotesRest
public import SymPlGH.Paper.Section14RecordMoveShadedEnds
public import SymPlGH.Paper.Section14RecordMoveShadedGraftIn

/-!
# The vertex records after the shaded bigon (Lemma 14.9(a), proof of Lemma 14.23)

The records of `x` and `y` of the normal form of the lift are old records lifted and re-rooted, and their trees with
the marks made trivial clean like the old trees re-rooted as the record re-roots them (`sb_end_data`); the hanging
trees of the bigon are the inputs of the grafts (`sbGraftIn_of_denotes`). So the trees of `x` and `y` of the state
after the shaded bigon match the new trees of `x` and `y` of the record after the move (`SbAt.xy_ends`), and every
vertex record of that state matches a vertex tree of that record, at the renumbered root, under its program with the
forms and the naming of the move (`SbAt.after_verts`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH.TwoSorted SymPlGH SymPlGH.NativeOwner SymPlGH.Source SymPlGH.Source.Permutation
open SymPlGH.Decision.Even.Open hiding stackOn StripStack
open SymPlGH.Paper.Section14OpenUnmarked

namespace SbAt

variable {Kt : OpenKit} {K : RecordKit} {letters : List ℕ} {decs : Bool → List ℕ}
  {PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ} {r : Record} {d : ℕ} {nm : Naming} {D : Type} [Fintype D]
  [DecidableEq D] {e : D ≃ Fin r.graph.count} {st : OState D} {ds : List D} {c e₀ : D}

/-- The legs of a vertex record of the state are no legs of the hanging trees of the bigon. -/
theorem legs_off_JI (h : SbAt Kt K letters decs PM r d nm e st ds c e₀) {v : VRec D} (hv : v ∈ st.verts)
    {t : RTree} {sd : Bool} (hm : CTree.Matches Kt sd v.tree (t.toCTree r.program nm)) :
    ∀ n ∈ (t.toCTree r.program nm).legs, n ∉ stretchLegs r.program nm ((r.sbParts d).J ++ (r.sbParts d).I) := by
  have hd' := h.den
  obtain ⟨-, ⟨hL, hR, -⟩, -⟩ := hd'
  have hF : ∀ v, (e (SymPlGH.Decision.Even.Open.facePerm st.S v)).val = r.graph.F (e v) := sb_enum_face hL hR
  have hJ : (r.sbParts d).J = (r.stretches.lookup (e (SymPlGH.Decision.Even.Open.facePerm st.S e₀)).val).getD [] := by
    show (r.stretches.lookup (r.graph.sbE₂ d)).getD [] = _
    rw [hF, h.dart]; rfl
  have hI' : (r.sbParts d).I = (r.stretches.lookup (e e₀).val).getD [] := by
    show (r.stretches.lookup (r.graph.sbE₁ d)).getD [] = _
    rw [h.dart]
  have hJI : stretchLegs r.program nm ((r.sbParts d).J ++ (r.sbParts d).I) =
      st.deco.fringeLegs (SymPlGH.Decision.Even.Open.facePerm st.S e₀) ++ st.deco.fringeLegs e₀ := by
    rw [stretchLegs_append, hJ, hI', stretchLegs_lookup h.den, stretchLegs_lookup h.den]
  intro n hn hnJI
  have hnv : n ∈ v.tree.legs := by
    rw [CTree.legs_eq_items, hm.1.1, ← CTree.legs_eq_items]; exact hn
  rw [hJI] at hnJI
  have side : ∀ z : D, n ∈ st.deco.fringeLegs z → False := by
    intro z hz
    by_cases hb : z ∈ st.blacks.flatten
    · exact vert_fringe_disjoint h.uinv hv hb hnv hz
    · have hw' : st.C.faceColour z = false := by
        cases hcol : st.C.faceColour z
        · rfl
        · exact absurd ((mem_blacks_iff_m2d h.uinv _).mpr hcol) hb
      rw [deco_fringeLegs_m2d, show st.fringes z = [] from fringes_nil_of_white h.den h.run hw'] at hz
      simp at hz
  rcases List.mem_append.mp hnJI with h₁ | h₁
  · exact side _ h₁
  · exact side _ h₁

/-- The inverse rotation read on the record. -/
theorem linv_enum (h : SbAt Kt K letters decs PM r d nm e st ds c e₀) (z : D) :
    r.graph.sbLinv (e z).val = (e (st.S.left⁻¹ z)).val := by
  obtain ⟨-, ⟨hL, hR, -⟩, -⟩ := h.den
  show r.graph.Lpre (e z) = _
  rw [Lpre_enum r.graph e hL hR]

theorem mem_set_set_sb {α : Type} (l : List α) {i j : ℕ} (hi : i < l.length) (hij : i ≠ j) (x y : α) :
    x ∈ (l.set i x).set j y := by
  have hi' : i < ((l.set i x).set j y).length := by simpa using hi
  have : ((l.set i x).set j y)[i]'hi' = x := by
    rw [List.getElem_set_ne (Ne.symm hij), List.getElem_set_self]
  exact List.mem_iff_getElem.mpr ⟨i, hi', this⟩

theorem mem_set_sb {α : Type} (l : List α) {j : ℕ} (hj : j < l.length) (y : α) : y ∈ l.set j y := by
  have hj' : j < (l.set j y).length := by simpa using hj
  have : (l.set j y)[j]'hj' = y := List.getElem_set_self _
  exact List.mem_iff_getElem.mpr ⟨j, hj', this⟩

/-- **The trees of `x` and `y` after the shaded bigon match the new trees of the record**, and the records of the
state after the move are those of `x` and `y`, at the renumbered roots of the new trees, then records matching the
vertex trees of the record off the two ends, renumbered. -/
theorem xy_ends (h : SbAt Kt K letters decs PM r d nm e st ds c e₀) {k : SBCase D}
    (hv : SBCase.Valid Kt st c e₀ k) {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}
    (ops : KitFormOps K Kt letters bank Gen) (e' : k.Dart ≃ Fin (r.sbF d ops).graph.count)
    (he' : ∀ z, (e' z).val = rankBelow (ubKeep r.graph d) (e ((k.move₁.cut k.S₀.C).flag z))) :
    ∃ u₁ u₂ rest vs, (k.final Kt).verts = u₁ :: u₂ :: rest ∧ vs.Perm rest ∧
      List.Forall₂ (fun (v : VRec k.Dart) (w : ℕ × RTree) =>
        (e' v.root).val = w.1 ∧ CTree.Matches Kt ((k.final Kt).C.shore v.root) v.tree
          (w.2.toCTree (r.sbF d ops).program (sbNaming r d nm k.pl.zpx k.pl.zpy k.pl.zLx k.pl.zLy))) vs
        ((r.vertexTrees.filter (slRestP r d)).map fun w => (rankBelow (ubKeep r.graph d) w.1, w.2)) ∧
      (e' u₁.root).val = rankBelow (ubKeep r.graph d) (r.sbParts d).vx.1.1 ∧
      (∀ s : Bool, CTree.Matches Kt s u₁.tree ((r.sbParts d).nx.1.toCTree (r.sbF d ops).program
        (sbNaming r d nm k.pl.zpx k.pl.zpy k.pl.zLx k.pl.zLy))) ∧
      (e' u₂.root).val = rankBelow (ubKeep r.graph d) (r.sbParts d).vy.1.1 ∧
      (∀ s : Bool, CTree.Matches Kt s u₂.tree ((r.sbParts d).ny.1.toCTree (r.sbF d ops).program
        (sbNaming r d nm k.pl.zpx k.pl.zpy k.pl.zLx k.pl.zLy))) := by
  obtain ⟨inv, core, he, hverts, fresh, hfr⟩ := SBCase.Valid.inv_core h.uinv h.pieces h.spot h.bigon h.black hv
  obtain ⟨a, b, u₁, u₂, rest, hpa, hra, hpb, hrb, hfin, hu₁, hu₂, vs, hvs, hF⟩ :=
    h.final_split hv ops k.pl.zpx k.pl.zpy k.pl.zLx k.pl.zLy e' he'
  obtain ⟨hS, -, hcol, hcn⟩ := SBCase.Valid.base hv
  have hblack : ∀ x, k.S₀.black x = st.black x := fun x => by
    unfold OState.black; rw [hcol, hS]
  have hd' := h.den
  obtain ⟨-, ⟨hL, hR, -, -, hN, -⟩, -⟩ := hd'
  have hFe : ∀ z, (e (SymPlGH.Decision.Even.Open.facePerm st.S z)).val = r.graph.F (e z) := sb_enum_face hL hR
  -- the corners of the bigon
  have hRe₂ : k.S₀.bbRe₂ k.pl = st.S.right (SymPlGH.Decision.Even.Open.facePerm st.S e₀) := by
    show k.S₀.S.right (SymPlGH.Decision.Even.Open.facePerm k.S₀.S k.pl.e₁) = _; rw [hS, he]
  have hRe₁ : k.S₀.bbRe₁ k.pl = st.S.right e₀ := by
    show k.S₀.S.right k.pl.e₁ = _; rw [hS, he]
  have hP : (e (k.S₀.bbRe₂ k.pl)).val = r.graph.sbP d := by rw [hRe₂, hR, hFe, h.dart]; rfl
  have hQ : (e (k.S₀.bbRe₁ k.pl)).val = r.graph.sbQ d := by rw [hRe₁, hR, h.dart]; rfl
  have hRx : (e (k.S₀.bbRx k.pl)).val = r.graph.sbLinv (r.graph.sbLinv (r.graph.sbP d)) := by
    show (e (k.S₀.S.left⁻¹ (k.S₀.S.left⁻¹ (k.S₀.bbRe₂ k.pl)))).val = _
    rw [hS, ← h.linv_enum, ← h.linv_enum, hP]
  have hRy : (e (k.S₀.bbRy k.pl)).val = r.graph.sbLinv (r.graph.sbLinv (r.graph.sbQ d)) := by
    show (e (k.S₀.S.left⁻¹ (k.S₀.S.left⁻¹ (k.S₀.bbRe₁ k.pl)))).val = _
    rw [hS, ← h.linv_enum, ← h.linv_enum, hQ]
  have bRe₂ : st.black (k.S₀.bbRe₂ k.pl) = true := by rw [← hblack]; exact core.black_re₂ inv
  have bRe₁ : st.black (k.S₀.bbRe₁ k.pl) = true := by rw [← hblack]; exact core.black_re₁ inv
  have hcP : k.S₀.cname (k.S₀.bbRe₂ k.pl) = r.graph.sbCname (r.graph.sbP d) := by
    rw [hcn, hN _ bRe₂, ← hP]; rfl
  have hcQ : k.S₀.cname (k.S₀.bbRe₁ k.pl) = r.graph.sbCname (r.graph.sbQ d) := by
    rw [hcn, hN _ bRe₁, ← hQ]; rfl
  have hmP : r.graph.sbCname (r.graph.sbP d) ≠ markOne ∧ r.graph.sbCname (r.graph.sbP d) ≠ markTwo := by
    rw [← hcP, hcn]; exact h.uinv.cname_mark _ bRe₂
  have hmQ : r.graph.sbCname (r.graph.sbQ d) ≠ markOne ∧ r.graph.sbCname (r.graph.sbQ d) ≠ markTwo := by
    rw [← hcQ, hcn]; exact h.uinv.cname_mark _ bRe₁
  have hgl := StateInv.bb_graft_leaves (pl := k.pl) inv
  have hgX : markOne ∉ (k.S₀.bbXg k.pl Kt).leaves ∧ markTwo ∉ (k.S₀.bbXg k.pl Kt).leaves := by
    rw [hgl.1]; simp
  have hgY : markOne ∉ (k.S₀.bbYg k.pl Kt).leaves ∧ markTwo ∉ (k.S₀.bbYg k.pl Kt).leaves := by
    rw [hgl.2]; simp
  -- the records of `x` and `y` of the normal form of the lift
  have hcv := core.verts
  rw [hverts] at hcv
  obtain ⟨hX, hcv'⟩ := List.cons.inj hcv
  obtain ⟨hY, -⟩ := List.cons.inj hcv'
  have hwX : (⟨k.S₀.bbRx k.pl, k.pl.dsX ++ [k.pl.e₁, k.S₀.bbRe₂ k.pl, k.S₀.bbH₂ k.pl], k.pl.Tx⟩ : VRec D) ∈
      ((st.liftAt c).bbRerooted e₀).verts := by
    rw [← hX]; exact bbVX_mem _ _ (by rw [hX]; simp)
  have hwY : (⟨k.S₀.bbRy k.pl, k.pl.dsY ++ [k.S₀.bbE₂ k.pl, k.S₀.bbRe₁ k.pl, k.S₀.bbH₁ k.pl], k.pl.Ty⟩ : VRec D) ∈
      ((st.liftAt c).bbRerooted e₀).verts := by
    rw [← hY]; exact bbVY_mem _ _ (by rw [hY]; simp)
  have bRx : st.black (k.S₀.bbRx k.pl) = true := by
    rw [← hblack]; exact inv.root_black (v := ⟨k.S₀.bbRx k.pl, _, k.pl.Tx⟩) (by rw [core.verts]; exact List.mem_cons_self)
  have bRy : st.black (k.S₀.bbRy k.pl) = true := by
    rw [← hblack]
    exact inv.root_black (v := ⟨k.S₀.bbRy k.pl, _, k.pl.Ty⟩)
      (by rw [core.verts]; exact List.mem_cons_of_mem _ List.mem_cons_self)
  obtain ⟨-, vX, hvX, -, -, hMX, hclX⟩ := sb_end_data h.den h.uinv h.pieces h.spot hwX (z := e₀)
    (by rw [← he]; simp) bRx
  have hE₂ : (e (k.S₀.bbE₂ k.pl)).val = r.graph.sbE₂ d := by
    show (e (SymPlGH.Decision.Even.Open.facePerm k.S₀.S k.pl.e₁)).val = _
    rw [hS, he, hFe, h.dart]; rfl
  obtain ⟨-, vY, hvY, -, -, hMY, hclY⟩ := sb_end_data h.den h.uinv h.pieces h.spot hwY (z := k.S₀.bbE₂ k.pl)
    (by simp) bRy
  rw [h.dart] at hMX hclX
  rw [hE₂] at hMY hclY
  simp only at hclX hclY
  rw [hRx] at hclX
  rw [hRy] at hclY
  -- the inputs of the grafts
  have hne : SymPlGH.Decision.Even.Open.facePerm st.S e₀ ≠ e₀ := fun h' => h.bigon.1.1 h'.symm
  have hbI : k.S₀.bbI k.pl = st.fringes e₀ := by show k.S₀.fringes k.pl.e₁ = _; rw [hfr, he]
  have hbJ : k.S₀.bbJ k.pl = st.fringes (SymPlGH.Decision.Even.Open.facePerm st.S e₀) := by
    show k.S₀.fringes (SymPlGH.Decision.Even.Open.facePerm k.S₀.S k.pl.e₁) = _; rw [hfr, hS, he]
  have H := sbGraftIn_of_denotes h.den h.uinv h.run h.dart h.black hne h.shape.hangFree h.shape.hangNormal
    (by rw [fresh.len_px, hbI]) (by rw [fresh.len_py, hbI]) (by rw [fresh.len_Lx, hbJ, hbI])
    (by rw [fresh.len_Ly, hbJ, hbI]) (zpx := k.pl.zpx) (zpy := k.pl.zpy) (zLx := k.pl.zLx) (zLy := k.pl.zLy)
  rw [← hbI, ← hbJ] at H
  obtain ⟨u₁', u₂', rest', hfin', hr₁, -, hr₂, -, hMt⟩ := SBCase.final_trees h.run k H vX.tree vY.tree hMX.2 hMY.2
    (h.legs_off_JI hvX hMX) (h.legs_off_JI hvY hMY) h.shape.rootX h.shape.rootY hclX hclY hcP hcQ hmP hmQ hgX hgY
    hpa hpb
  rw [hfin] at hfin'
  obtain ⟨rfl, hfin''⟩ := List.cons.inj hfin'
  obtain ⟨rfl, rfl⟩ := List.cons.inj hfin''
  -- the new trees on the program with the forms
  have hix := h.shape.ix_lt
  have hiy := h.shape.iy_lt
  have hnx : (r.sbParts d).nx.1 ∈ (r.sb d).trees := by
    unfold Record.trees
    refine List.mem_append_left _ ?_
    rw [Record.sb_vertexTrees, List.map_map]
    exact List.mem_map.mpr ⟨_, mem_set_set_sb _ hix h.shape.ix_ne _ ((r.sbParts d).vy.1.1, (r.sbParts d).ny.1), rfl⟩
  have hny : (r.sbParts d).ny.1 ∈ (r.sb d).trees := by
    unfold Record.trees
    refine List.mem_append_left _ ?_
    rw [Record.sb_vertexTrees, List.map_map]
    exact List.mem_map.mpr ⟨_, mem_set_sb _ (by simpa using hiy) _, rfl⟩
  have hpr : (r.sbParts d).ny.2.1.1 = (r.sb d).program := (Record.sb_program r d).symm
  refine ⟨u₁, u₂, rest, vs, hfin, hvs, hF, ?_, fun s => ?_, ?_, fun s => ?_⟩
  · rw [he', hu₁.1, hra, hRx]; exact congrArg _ (sbRerootAt_root _ _ _ _).symm
  · rw [Record.sbF_toCTree h.run ops _ hnx, ← hpr]; exact (hMt s).1
  · rw [he', hu₂.1, hrb, hRy]; exact congrArg _ (sbRerootAt_root _ _ _ _).symm
  · rw [Record.sbF_toCTree h.run ops _ hny, ← hpr]; exact (hMt s).2

/-- **The vertex records of the state after the shaded bigon match the vertex trees of the record after the move**,
at the renumbered roots, under its program with the forms and the naming of the move. -/
theorem after_verts (h : SbAt Kt K letters decs PM r d nm e st ds c e₀) {k : SBCase D}
    (hv : SBCase.Valid Kt st c e₀ k) {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}
    (ops : KitFormOps K Kt letters bank Gen) (e' : k.Dart ≃ Fin (r.sbF d ops).graph.count)
    (he' : ∀ z, (e' z).val = rankBelow (ubKeep r.graph d) (e ((k.move₁.cut k.S₀.C).flag z))) :
    ∃ vs : List (VRec k.Dart), vs.Perm (k.final Kt).verts ∧ List.Forall₂ (fun (v : VRec k.Dart) (w : ℕ × RTree) =>
      (e' v.root).val = w.1 ∧ CTree.Matches Kt ((k.final Kt).C.shore v.root) v.tree
        (w.2.toCTree (r.sbF d ops).program (sbNaming r d nm k.pl.zpx k.pl.zpy k.pl.zLx k.pl.zLy)))
      vs (r.sbF d ops).vertexTrees := by
  obtain ⟨u₁, u₂, rest, vs, hfin, hvs, hF, hr₁, hm₁, hr₂, hm₂⟩ := h.xy_ends hv ops e' he'
  set X : ℕ × RTree := ((r.sbParts d).vx.1.1, (r.sbParts d).nx.1) with hX
  set Y : ℕ × RTree := ((r.sbParts d).vy.1.1, (r.sbParts d).ny.1) with hY
  set rk : ℕ × RTree → ℕ × RTree := fun v => (rankBelow (ubKeep r.graph d) v.1, v.2) with hrk
  have hperm : ((r.vertexTrees.set (r.sbParts d).ix X).set (r.sbParts d).iy Y).Perm
      (X :: Y :: r.vertexTrees.filter (slRestP r d)) :=
    set_set_perm_sb _ X Y _ _ _ h.shape.ix_lt h.shape.iy_lt h.shape.ix_ne fun i hi => h.restP_iff i hi
  have hcons : List.Forall₂ (fun (v : VRec k.Dart) (w : ℕ × RTree) =>
      (e' v.root).val = w.1 ∧ CTree.Matches Kt ((k.final Kt).C.shore v.root) v.tree
        (w.2.toCTree (r.sbF d ops).program (sbNaming r d nm k.pl.zpx k.pl.zpy k.pl.zLx k.pl.zLy)))
      (u₁ :: u₂ :: vs) (rk X :: rk Y :: (r.vertexTrees.filter (slRestP r d)).map rk) :=
    .cons ⟨hr₁, hm₁ _⟩ (.cons ⟨hr₂, hm₂ _⟩ hF)
  have hvt : (r.sbF d ops).vertexTrees = ((r.vertexTrees.set (r.sbParts d).ix X).set (r.sbParts d).iy Y).map rk :=
    Record.sb_vertexTrees r d
  obtain ⟨vs', hvs', hF'⟩ := forall₂_perm_right_sl hcons (by
    have := (hperm.map rk).symm
    simpa only [List.map_cons] using this)
  rw [hvt]
  exact ⟨vs', hvs'.trans (by rw [hfin]; exact (hvs.cons u₂).cons u₁), hF'⟩

end SbAt

end SymPlGH.Paper.Section14Record
