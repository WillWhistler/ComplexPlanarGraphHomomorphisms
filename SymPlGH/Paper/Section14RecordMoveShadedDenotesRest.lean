module

public import SymPlGH.Paper.Section14RecordMoveShadedDenotesAfter
public import SymPlGH.Paper.Section14RecordMoveShadedLeafVerts

/-!
# The records after the shaded bigon off the two ends of the bigon (Lemma 14.9(a), proof of Lemma 14.23)

In each valid case the normalized lifted state keeps the invariant of the state and the core data of its black bigon
(`SBCase.Valid.inv_core`); its records other than those of `x` and `y` are the old records off the bigon, lifted
(`SBCase.Valid.restV_eq`). The library's state after the move has as records those of `x` and `y`, read on the
surviving darts, then the other records read on them (`SBCase.Valid.next_verts`). So the state after the shaded
bigon has the records of `x` and `y` first, with the roots and darts of the library's ones and trees that clean like
them without dead strips, then, in some order, records matching the vertex trees of the record off the two ends,
renumbered, under the program and the naming after the move (`SbAt.final_split`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH.TwoSorted SymPlGH SymPlGH.NativeOwner SymPlGH.Source SymPlGH.Source.Permutation
open SymPlGH.Decision.Even.Open hiding stackOn StripStack
open SymPlGH.Paper.Section14OpenUnmarked

/-- **A list with two places replaced** is, up to order, the two new entries and the entries off the two places. -/
theorem set_set_perm_sb {α : Type} (p : α → Bool) (x y : α) :
    ∀ (l : List α) (i j : ℕ), i < l.length → j < l.length → i ≠ j →
      (∀ k (hk : k < l.length), p l[k] = false ↔ k = i ∨ k = j) →
      ((l.set i x).set j y).Perm (x :: y :: l.filter p)
  | [], _, _, hi, _, _, _ => absurd hi (by simp)
  | _ :: _, 0, 0, _, _, hij, _ => absurd rfl hij
  | a :: l, 0, j + 1, _, hj, _, h => by
    have ha : p a = false := (h 0 (by simp)).2 (.inl rfl)
    simp only [List.set_cons_zero, List.set_cons_succ, List.filter_cons, ha, Bool.false_eq_true, ↓reduceIte]
    refine (set_perm_filter_sl p y l j (by simpa using hj) fun k hk => ?_).cons x
    have := h (k + 1) (by simp; omega)
    simp only [List.getElem_cons_succ] at this
    rw [this]; omega
  | a :: l, i + 1, 0, hi, _, _, h => by
    have ha : p a = false := (h 0 (by simp)).2 (.inr rfl)
    simp only [List.set_cons_succ, List.set_cons_zero, List.filter_cons, ha, Bool.false_eq_true, ↓reduceIte]
    refine ((set_perm_filter_sl p x l i (by simpa using hi) fun k hk => ?_).cons y).trans (List.Perm.swap x y _)
    have := h (k + 1) (by simp; omega)
    simp only [List.getElem_cons_succ] at this
    rw [this]; omega
  | a :: l, i + 1, j + 1, hi, hj, hij, h => by
    have ha : p a = true := by
      have := h 0 (by simp)
      simp only [List.getElem_cons_zero] at this
      cases hp : p a <;> simp_all
    simp only [List.set_cons_succ, List.filter_cons, ha, ↓reduceIte]
    have ih := set_set_perm_sb p x y l i j (by simpa using hi) (by simpa using hj) (by omega) fun k hk => by
      have := h (k + 1) (by simp; omega)
      simp only [List.getElem_cons_succ] at this
      rw [this]; omega
    exact (ih.cons a).trans ((List.Perm.swap x a _).trans ((List.Perm.swap y a _).cons x))

namespace Record

/-- **An old tree reads the same tree of the diagram on the program of the move with or without its forms.** -/
theorem sbF_toCTree_old {K : RecordKit} {r : Record} {d : ℕ} (hI : RunInv K r) {Kt : OpenKit} {letters : List ℕ}
    {bank : Bool → ℕ → Prop} {Gen : NVal → Prop} (ops : KitFormOps K Kt letters bank Gen) (g : Naming) {t : RTree}
    (ht : t ∈ r.trees) : t.toCTree (r.sbF d ops).program g = t.toCTree (r.sb d).program g := by
  obtain ⟨more, hm, -⟩ := sbF_program r d ops
  obtain ⟨m₀, hm₀⟩ := (Record.sb_extends hI d).program
  rw [hm]
  refine RTree.toCTree_append _ more (Record.sb_backward hI d) g g t ?_ fun _ _ _ _ => rfl
  exact RTree.nodesBelow_mono (by rw [hm₀]; simp) t (hI.treesBelow t ht)

end Record

section State

variable {Kt : OpenKit} {letters : List ℕ} {decs : Bool → List ℕ} {PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ}
  {D : Type} [Fintype D] [DecidableEq D] {st : OState D}

/-- **The normalized lifted state of a valid case** keeps the invariant of the state and the core data of the black
bigon of its plan, at the dart `e₀`, and its records are those of the normal form of the lift. -/
theorem SBCase.Valid.inv_core (hu : UInv Kt letters decs PM st) {ds : List D} (hp : st.pieces = [.face ds])
    {c : D} (spot : LiftSpot st ds c) {e₀ : D} (move : BigonAt st.S st.OuterP e₀) (hb : st.C.faceColour e₀ = true)
    {k : SBCase D} (h : SBCase.Valid Kt st c e₀ k) :
    StateInv Kt letters decs PM k.S₀ ∧ BBCore k.S₀ k.pl ∧ k.pl.e₁ = e₀ ∧
      k.S₀.verts = (st.liftAt c).bbVX e₀ :: (st.liftAt c).bbVY e₀ :: (st.liftAt c).bbVRest₂ e₀ ∧
      BBFresh Kt k.S₀ k.pl ∧ k.S₀.fringes = st.fringes := by
  have hst := OState.openInv_liftAt hu hp spot
  have mv : BigonAt (st.liftAt c).S (st.liftAt c).OuterP e₀ := move
  cases h with
  | inner pl _ h₁ h₂ dat fresh he => exact ⟨hst.inv.bbNorm mv hb h₁ h₂, dat.toBBCore, he, rfl, fresh, rfl⟩
  | out₁ pl _ h₁ h₂ dat fresh _ _ _ _ he => exact ⟨hst.inv.bbNormO₁ hb h₁ h₂, dat.toBBCore, he, rfl, fresh, rfl⟩
  | out₂ pl _ h₁ h₂ dat fresh _ _ _ _ he => exact ⟨hst.inv.bbNormO₂ hb h₁, dat.toBBCore, he, rfl, fresh, rfl⟩

/-- **The records of the plan off `x` and `y` are the old records off the bigon, lifted.** -/
theorem SBCase.Valid.restV_eq (hu : UInv Kt letters decs PM st) {ds : List D} (hp : st.pieces = [.face ds])
    {c : D} (spot : LiftSpot st ds c) {e₀ : D} (move : BigonAt st.S st.OuterP e₀) (hb : st.C.faceColour e₀ = true)
    {k : SBCase D} (h : SBCase.Valid Kt st c e₀ k) :
    k.pl.restV = (st.verts.filter fun v => !recordHas e₀ v && !recordHas (SymPlGH.Decision.Even.Open.facePerm st.S e₀) v).map
      fun v => if c ∈ v.ds then (⟨v.root, v.ds, st.liftTree v c⟩ : VRec D) else v := by
  obtain ⟨-, core, -, hv, -⟩ := SBCase.Valid.inv_core hu hp spot move hb h
  rw [← sl_rest_eq hu c e₀]
  have := core.verts
  rw [hv] at this
  exact (List.cons.inj (List.cons.inj this).2).2.symm

/-- **The records of the library's state after the shaded bigon**: those of `x` and `y`, read on the surviving darts,
then the other records read on them; every dart of the other records survives. -/
theorem SBCase.Valid.next_verts (hu : UInv Kt letters decs PM st) {ds : List D} (hp : st.pieces = [.face ds])
    {c : D} (spot : LiftSpot st ds c) {e₀ : D} (move : BigonAt st.S st.OuterP e₀) (hb : st.C.faceColour e₀ = true)
    {k : SBCase D} (h : SBCase.Valid Kt st c e₀ k) :
    ∃ a b, (k.next Kt).verts = a :: b :: k.pl.restV.filterMap (VRec.pullTo (k.move₁.cut k.S₀.C).flag) ∧
      (k.S₀.bbX' k.pl Kt).pullTo (k.move₁.cut k.S₀.C).flag = some a ∧
      (k.move₁.cut k.S₀.C).flag a.root = k.S₀.bbRx k.pl ∧
      (k.S₀.bbY' k.pl Kt).pullTo (k.move₁.cut k.S₀.C).flag = some b ∧
      (k.move₁.cut k.S₀.C).flag b.root = k.S₀.bbRy k.pl ∧
      ∀ v ∈ k.pl.restV, ∀ z ∈ v.root :: v.ds, ∃ e, (k.move₁.cut k.S₀.C).flag e = z := by
  obtain ⟨inv, core, -, -, -⟩ := SBCase.Valid.inv_core hu hp spot move hb h
  have hK : k.S₀.BBCut k.pl (k.move₁.cut k.S₀.C) := k.move₁.bbCut
  obtain ⟨a₀, ha₀⟩ := core.surv_x inv hK (z := k.S₀.bbRx k.pl) List.mem_cons_self
  obtain ⟨b₀, hb₀⟩ := core.surv_y inv hK (z := k.S₀.bbRy k.pl) List.mem_cons_self
  have hpa := pullTo_of_root_sl (k.move₁.cut k.S₀.C).flag (k.S₀.bbX' k.pl Kt) a₀ ha₀
  have hpb := pullTo_of_root_sl (k.move₁.cut k.S₀.C).flag (k.S₀.bbY' k.pl Kt) b₀ hb₀
  refine ⟨_, _, ?_, hpa, ha₀, hpb, hb₀, fun v hv z hz => core.surv_rest inv hK hv hz⟩
  show (k.S₀.bbX' k.pl Kt :: k.S₀.bbY' k.pl Kt :: k.pl.restV).filterMap _ = _
  rw [List.filterMap_cons_some hpa, List.filterMap_cons_some hpb]

end State

namespace SbAt

variable {Kt : OpenKit} {K : RecordKit} {letters : List ℕ} {decs : Bool → List ℕ}
  {PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ} {r : Record} {d : ℕ} {nm : Naming} {D : Type} [Fintype D]
  [DecidableEq D] {e : D ≃ Fin r.graph.count} {st : OState D} {ds : List D} {c e₀ : D}

/-- **The entries of the vertex trees off the two ends of the bigon are those at the places other than `ix` and
`iy`.** -/
theorem restP_iff (h : SbAt Kt K letters decs PM r d nm e st ds c e₀) (i : ℕ) (hi : i < r.vertexTrees.length) :
    slRestP r d r.vertexTrees[i] = false ↔ i = (r.sbParts d).ix ∨ i = (r.sbParts d).iy := by
  have hd' := h.den
  obtain ⟨-, ⟨hL, hR, -⟩, -⟩ := hd'
  have he₂ : r.graph.sbE₂ d = (e (SymPlGH.Decision.Even.Open.facePerm st.S e₀)).val := by
    rw [sb_enum_face hL hR, h.dart]; rfl
  have hx := sl_findIdx_unique h.den h.uinv e₀ i hi
  have hy := sl_findIdx_unique h.den h.uinv (SymPlGH.Decision.Even.Open.facePerm st.S e₀) i hi
  rw [h.dart] at hx
  rw [← he₂] at hy
  unfold slRestP
  show _ ↔ i = r.vertexTrees.findIdx (fun v => decide (r.graph.SameCycle r.graph.L v.1 (r.graph.sbE₁ d))) ∨
    i = r.vertexTrees.findIdx (fun v => decide (r.graph.SameCycle r.graph.L v.1 (r.graph.sbE₂ d)))
  rw [← hx, ← hy]
  simp only [Bool.and_eq_false_iff, Bool.not_eq_eq_eq_not, Bool.not_false, decide_eq_true_eq]

/-- **A state record is off the two ends of the bigon exactly when its entry is.** -/
theorem restP_state (h : SbAt Kt K letters decs PM r d nm e st ds c e₀) {v : VRec D} (hv : v ∈ st.verts)
    (w : ℕ × RTree) (hw : (e v.root).val = w.1) :
    (!recordHas e₀ v && !recordHas (SymPlGH.Decision.Even.Open.facePerm st.S e₀) v) = slRestP r d w := by
  have hd' := h.den
  obtain ⟨-, ⟨hL, hR, -⟩, -⟩ := hd'
  have he₂ : r.graph.sbE₂ d = (e (SymPlGH.Decision.Even.Open.facePerm st.S e₀)).val := by
    rw [sb_enum_face hL hR, h.dart]; rfl
  have hc : ∀ z, decide (r.graph.SameCycle r.graph.L w.1 (e z).val) = recordHas z v := by
    intro z
    unfold recordHas
    exact Bool.eq_iff_iff.mpr (by simpa using sl_sameCycle_iff h.den h.uinv hv hw z)
  unfold slRestP
  rw [← h.dart, he₂, hc, hc]

/-- **A vertex tree of a state record stands for the same tree after the move**, on the program of the move with its
forms and the naming after the move: its legs are no legs of the hanging trees of the bigon. -/
theorem vert_keep (h : SbAt Kt K letters decs PM r d nm e st ds c e₀) {v : VRec D} (hv : v ∈ st.verts)
    {w : ℕ × RTree} (hw : w ∈ r.vertexTrees) {sd : Bool} (hm : CTree.Matches Kt sd v.tree (w.2.toCTree r.program nm))
    {bank : Bool → ℕ → Prop} {Gen : NVal → Prop} (ops : KitFormOps K Kt letters bank Gen) (zpx zpy zLx zLy : List ℕ) :
    w.2.toCTree (r.sbF d ops).program (sbNaming r d nm zpx zpy zLx zLy) = w.2.toCTree r.program nm := by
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
  have hwt : w.2 ∈ r.trees := by
    unfold Record.trees
    exact List.mem_append_left _ (List.mem_map_of_mem hw)
  rw [Record.sbF_toCTree_old h.run ops _ hwt]
  refine sb_toCTree_keep h.run d nm zpx zpy zLx zLy hwt fun n hn hnJI => ?_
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

/-- **The records of the state after the shaded bigon**: the records of `x` and `y` first, with the roots and darts of
the library's records of `x` and `y` and trees that clean like them without dead strips; then, in some order, records
matching the vertex trees of the record off the two ends of the bigon, renumbered, under the program of the move with
its forms and the naming after the move. -/
theorem final_split (h : SbAt Kt K letters decs PM r d nm e st ds c e₀) {k : SBCase D}
    (hv : SBCase.Valid Kt st c e₀ k) {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}
    (ops : KitFormOps K Kt letters bank Gen) (zpx zpy zLx zLy : List ℕ)
    (e' : k.Dart ≃ Fin (r.sbF d ops).graph.count)
    (he' : ∀ z, (e' z).val = rankBelow (ubKeep r.graph d) (e ((k.move₁.cut k.S₀.C).flag z))) :
    ∃ a b u₁ u₂ rest, (k.S₀.bbX' k.pl Kt).pullTo (k.move₁.cut k.S₀.C).flag = some a ∧
      (k.move₁.cut k.S₀.C).flag a.root = k.S₀.bbRx k.pl ∧
      (k.S₀.bbY' k.pl Kt).pullTo (k.move₁.cut k.S₀.C).flag = some b ∧
      (k.move₁.cut k.S₀.C).flag b.root = k.S₀.bbRy k.pl ∧
      (k.final Kt).verts = u₁ :: u₂ :: rest ∧
      (u₁.root = a.root ∧ u₁.ds = a.ds ∧ u₁.tree.clean = (CTree.clearDead a.tree.stripMarks).clean) ∧
      (u₂.root = b.root ∧ u₂.ds = b.ds ∧ u₂.tree.clean = (CTree.clearDead b.tree.stripMarks).clean) ∧
      ∃ vs : List (VRec k.Dart), vs.Perm rest ∧ List.Forall₂ (fun (v : VRec k.Dart) (w : ℕ × RTree) =>
        (e' v.root).val = w.1 ∧ CTree.Matches Kt ((k.final Kt).C.shore v.root) v.tree
          (w.2.toCTree (r.sbF d ops).program (sbNaming r d nm zpx zpy zLx zLy))) vs
        ((r.vertexTrees.filter (slRestP r d)).map fun w => (rankBelow (ubKeep r.graph d) w.1, w.2)) := by
  obtain ⟨a, b, hnv, hpa, hra, hpb, hrb, hsurv⟩ :=
    SBCase.Valid.next_verts h.uinv h.pieces h.spot h.bigon h.black hv
  have hrest := SBCase.Valid.restV_eq h.uinv h.pieces h.spot h.bigon h.black hv
  set F := (k.move₁.cut k.S₀.C).flag with hFdef
  set lv : VRec D → VRec D := fun v => if c ∈ v.ds then (⟨v.root, v.ds, st.liftTree v c⟩ : VRec D) else v with hlv
  set sf : VRec k.Dart → VRec k.Dart := fun v => ⟨v.root, v.ds, CTree.stripMarks v.tree⟩ with hsf
  set P : VRec D → Bool := fun v => !recordHas e₀ v &&
    !recordHas (SymPlGH.Decision.Even.Open.facePerm st.S e₀) v with hP
  have hsv : (k.next Kt).strip.verts = sf a :: sf b :: (k.pl.restV.filterMap (VRec.pullTo F)).map sf := by
    show (k.next Kt).verts.map sf = _
    rw [hnv]; rfl
  have hfc := final_verts_clean Kt (k.next Kt).strip
  have hvc := clean₃_verts_clean Kt (k.next Kt).strip
  rw [hsv] at hfc hvc
  obtain ⟨u₁, rest₁, hu₁, hrest₁, e₁⟩ := List.forall₂_cons_left_iff.mp hfc
  obtain ⟨u₂, rest, hu₂, hrestF, e₂⟩ := List.forall₂_cons_left_iff.mp hrest₁
  have hfin : (k.final Kt).verts = u₁ :: u₂ :: rest := by rw [← e₂]; exact e₁
  have hvc' : List.Forall₂ VClean ((k.pl.restV.filterMap (VRec.pullTo F)).map sf) rest := by
    have : (k.next Kt).strip.clean₃ Kt = k.final Kt := rfl
    rw [this, hfin] at hvc
    exact (List.forall₂_cons.mp (List.forall₂_cons.mp hvc).2).2
  refine ⟨a, b, u₁, u₂, rest, hpa, hra, hpb, hrb, hfin, ⟨hu₁.1.symm, hu₁.2.1.symm, hu₁.2.2⟩,
    ⟨hu₂.1.symm, hu₂.2.1.symm, hu₂.2.2⟩, ?_⟩
  -- the other records
  have hd₀ := h.den
  obtain ⟨-, ⟨-, -, -, -, -, ⟨vs₀, hvs₀, hF₀⟩, -⟩, -⟩ := hd₀
  have hF₂ := forall₂_filter_m2d P (slRestP r d) hF₀ fun v hv w hvw =>
    h.restP_state (hvs₀.mem_iff.mp hv) w hvw.1
  have hF₃ := forall₂_imp_mem_m2d hF₂ fun v hv w hw hvw => by
    obtain ⟨hv₁, hv₂⟩ := List.mem_filter.mp hv
    obtain ⟨hw₁, -⟩ := List.mem_filter.mp hw
    exact And.intro hvw (And.intro (hvs₀.mem_iff.mp hv₁) (And.intro hv₂ hw₁))
  have hperm : (((vs₀.filter P).map lv).filterMap (VRec.pullTo F)).map sf |>.Perm
      ((k.pl.restV.filterMap (VRec.pullTo F)).map sf) := by
    rw [hrest]
    exact (((hvs₀.filter P).map lv).filterMap _).map _
  have hmemR : ∀ v ∈ st.verts, P v = true → lv v ∈ k.pl.restV := fun v hv hPv => by
    rw [hrest]; exact List.mem_map_of_mem (List.mem_filter.mpr ⟨hv, hPv⟩)
  have hR₁ : List.Forall₂ (fun (x : VRec k.Dart) (w : ℕ × RTree) => (e' x.root).val = w.1 ∧ x.tree.NoGhostStrip ∧
      CTree.Matches Kt ((k.final Kt).C.shore x.root) x.tree
        (w.2.toCTree (r.sbF d ops).program (sbNaming r d nm zpx zpy zLx zLy)))
      ((((vs₀.filter P).map lv).filterMap (VRec.pullTo F)).map sf)
      ((r.vertexTrees.filter (slRestP r d)).map fun w => (rankBelow (ubKeep r.graph d) w.1, w.2)) := by
    revert hF₃
    generalize vs₀.filter P = A
    generalize r.vertexTrees.filter (slRestP r d) = Bs
    intro hF₃
    induction hF₃ with
    | nil => exact .nil
    | @cons v w A Bs hvw _ ih =>
      obtain ⟨⟨hroot, hm⟩, hvm, hPv, hw⟩ := hvw
      have hlr : (lv v).root = v.root := by simp only [hlv]; split_ifs <;> rfl
      obtain ⟨y', hy'⟩ := hsurv (lv v) (hmemR v hvm hPv) (lv v).root List.mem_cons_self
      rw [hlr] at hy'
      have hpull := pullTo_of_root_sl F (lv v) y' (by rw [hy', hlr])
      simp only [List.map_cons, List.filterMap_cons_some hpull]
      refine .cons ⟨?_, ?_, ?_⟩ ih
      · show (e' y').val = rankBelow (ubKeep r.graph d) w.1
        rw [he', ← hroot]
        exact congrArg _ (congrArg Fin.val (congrArg e hy'))
      · show ((lv v).tree).stripMarks.NoGhostStrip
        have n₁ : markOne ∉ v.tree.leaves := fun h' => uinv_leaf_ne_mark h.uinv hvm h' (Or.inl rfl) rfl
        have n₂ : markTwo ∉ v.tree.leaves := fun h' => uinv_leaf_ne_mark h.uinv hvm h' (Or.inr rfl) rfl
        simp only [hlv]
        split_ifs
        · have hbl : st.black (st.S.left c) = true := by
            have h₁ : st.black (st.S.left c) = !st.black c := by
              unfold OState.black; exact st.C.colour_at_next_vertex (st.S.left c)
            rw [h₁, h.spot.white]; rfl
          have hk := h.uinv.cname_mark (st.S.left c) hbl
          exact noGhostStrip_liftStrip st v c n₁ n₂ hk.1 hk.2 (h.clean.2 v hvm)
        · rw [CTree.stripMarks_of_not n₁ n₂]; exact h.clean.2 v hvm
      · have hs : (k.final Kt).C.shore y' = st.C.shore v.root := by
          rw [(SBCase.final_kept (Kt := Kt) k).2.1, ← hy']
          show (k.move₁.cut k.S₀.C).colouring.shore y' = _
          rw [(k.move₁.cut k.S₀.C).shore y', (SBCase.Valid.base hv).2.1]
        show CTree.Matches Kt ((k.final Kt).C.shore y') ((lv v).tree).stripMarks _
        rw [hs, h.vert_keep hvm hw hm ops zpx zpy zLx zLy]
        exact hm.of_clean (lift_strip_clean h.uinv h.spot hvm)
  obtain ⟨vs, hvs, hVc⟩ := _root_.SymPlGH.Paper.Section14Record.perm_forall₂ hperm hvc'
  refine ⟨vs, hvs, forall₂_comp_m2d ?_ hR₁ hVc⟩
  intro x w v hx hxv
  obtain ⟨h₁, h₂, h₃⟩ := hx
  obtain ⟨hr, -, hcln⟩ := hxv
  obtain ⟨hcl', -⟩ := hcln h₂
  refine ⟨by rw [hr]; exact h₁, ?_⟩
  rw [hr]
  exact h₃.of_clean hcl'

end SbAt

end SymPlGH.Paper.Section14Record
