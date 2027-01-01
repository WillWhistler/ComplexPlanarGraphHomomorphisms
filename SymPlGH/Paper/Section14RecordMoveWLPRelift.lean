module

public import SymPlGH.Paper.Section14OpenUnmarkedWLPNorm
public import SymPlGH.Paper.Section14RecordCleanRecords
public import SymPlGH.Paper.Section14OpenUnmarkedLiftAlike
public import SymPlGH.Paper.Section14RecordMoveWBOneTerm
public import SymPlGH.Paper.Section14RecordMoveWBTermMergeRelist
public import SymPlGH.Paper.Section14OpenUnmarkedBL

/-!
# The cleaned cleared state of an unshaded doubled leaf (Lemma 14.11, Lemma 14.23)

The lift of a clean unmarked state at a spot of its outer face, cleared at a white leaf petal at `d`, with its marks
made trivial and cleaned (`Y = clean₃ (strip (wlpClear d))`), has the unmarked invariant and the value of the state;
it has the map, the colouring, the corner names and the darts of the inner white faces of the lift; its white corners
hold no marks; the record of the hub keeps the stack of `P_i` as the first child of its root COPY vertex, and the record
of the vertex `u` of the petal keeps its root and darts (`wlp_cleaned`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Decision.Even.Open

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Paper.Section14OpenUnmarked

variable {D : Type} [Fintype D] [DecidableEq D] (Kt : OpenKit)

/-! ## Trees and records -/

theorem copy_cons_substAt {A : CTree} {k : ℕ} (hA : k ∉ A.leaves) (s : CTree) (rest : CForest) :
    (CTree.copy (.cons A rest)).substAt k s = .copy (.cons A (rest.substAt k s)) := by
  show CTree.copy (CForest.substAt (.cons A rest) k s) = _
  simp only [CForest.substAt, CTree.substAt_of_not_mem k s A hA]

theorem copy_cons_stripMarks {A : CTree} (h₁ : markOne ∉ A.leaves) (h₂ : markTwo ∉ A.leaves) (rest : CForest) :
    ∃ rest', (CTree.copy (.cons A rest)).stripMarks = .copy (.cons A rest') := by
  unfold CTree.stripMarks
  rw [copy_cons_substAt h₁, copy_cons_substAt h₂]
  exact ⟨_, rfl⟩

/-! ## What the cleaning keeps -/

theorem base_dropGhost (st : OState D) : (st.dropGhost Kt).base = st.base := by
  unfold OState.dropGhost
  split
  · rfl
  · cases st.ghostEdge with
    | none => rfl
    | some e => rfl

theorem base_dropGhosts_iter : ∀ (n : ℕ) (st : OState D), ((OState.dropGhost Kt)^[n] st).base = st.base
  | 0, _ => rfl
  | n + 1, st => by rw [Function.iterate_succ_apply, base_dropGhosts_iter n, base_dropGhost]

theorem base_clean₃ (st : OState D) : (st.clean₃ Kt).base = st.base := by
  unfold OState.clean₃
  rw [show ((st.dropGhosts Kt).wrapRoot.dropGhosts Kt).base = (st.dropGhosts Kt).wrapRoot.base from
    base_dropGhosts_iter Kt _ _]
  exact base_dropGhosts_iter Kt _ _

theorem seg_dropGhost_sub (st : OState D) (y : D) : ∀ x ∈ (st.dropGhost Kt).seg y, x ∈ st.seg y := by
  intro x hx
  unfold OState.dropGhost at hx
  split at hx
  · exact (List.mem_filter.mp hx).1
  · cases h : st.ghostEdge with
    | none => rw [h] at hx; exact hx
    | some e => rw [h] at hx; exact hx

theorem seg_dropGhosts_iter_sub : ∀ (n : ℕ) (st : OState D) (y : D),
    ∀ x ∈ ((OState.dropGhost Kt)^[n] st).seg y, x ∈ st.seg y
  | 0, _, _, _, hx => hx
  | n + 1, st, y, x, hx => by
    rw [Function.iterate_succ_apply] at hx
    exact seg_dropGhost_sub Kt st y x (seg_dropGhosts_iter_sub n _ y x hx)

/-- **The cleaning keeps no new item in a corner.** -/
theorem seg_clean₃_sub (st : OState D) (y : D) : ∀ x ∈ (st.clean₃ Kt).seg y, x ∈ st.seg y := by
  intro x hx
  unfold OState.clean₃ at hx
  have h₁ := seg_dropGhosts_iter_sub Kt _ ((st.dropGhosts Kt).wrapRoot) y x hx
  exact seg_dropGhosts_iter_sub Kt (ghostSize st) st y x h₁

/-! ## Listing the records of a state -/

/-- Listing a white face from another dart reads its map alike with the marks of the corners dropped. -/
theorem WRec.rotate_stripSeg (dc : Deco D) (w : WRec D) (k : ℕ) : w.rotate dc.stripSeg k = w.rotate dc k := by
  unfold WRec.rotate
  congr 1
  funext l
  have e : itemLegs (dc.stripSeg.tailBlock (w.ds.take k) (w.ds.drop k)) =
      itemLegs (dc.tailBlock (w.ds.take k) (w.ds.drop k)) := by
    unfold Deco.tailBlock
    split
    · rfl
    · rw [Deco.stripSeg_chain, itemLegs_filter_notMark]
  rw [e]


/-! ## The lift of the cleaned state -/

theorem CForest.ofList_toList_wlp : ∀ cs : CForest, CForest.ofList cs.toList = cs
  | .nil => rfl
  | .cons t rest => by
    show CForest.cons t (CForest.ofList rest.toList) = _
    rw [CForest.ofList_toList_wlp rest]

section Lift

variable {Kt : OpenKit} {letters : List ℕ} {decs : Bool → List ℕ} {PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ}
  {Y : OState D} (hu : UInv Kt letters decs PM Y) {ds : List D} {c : D} (spot : LiftSpot Y ds c)

include hu spot in
/-- **The lift keeps the stack of `P_i` first in the root COPY vertex of the hub**, when the marks go elsewhere. -/
theorem LiftSpot.lift_hub {r ki : D} {dsH : List D} {ps : StripStack} {rest : CForest}
    (hH : (⟨r, dsH, .copy (.cons (stackOn ps (.leaf (Y.cname ki))) rest)⟩ : VRec D) ∈ Y.verts)
    (hki : Y.S.left c ≠ ki) (hr : Y.S.left c ≠ r) (hbki : Y.black ki = true) :
    ∃ Th : List CTree, (⟨r, dsH, .copy (CForest.ofList (stackOn ps (.leaf (Y.cname ki)) :: Th))⟩ : VRec D) ∈
      (Y.liftAt c).verts := by
  have hbl : Y.black (Y.S.left c) = true := by
    have h₁ := Y.C.colour_at_next_vertex (Y.S.left c)
    have h₂ := spot.white
    unfold OState.black at h₂ ⊢
    rw [h₁, h₂]; rfl
  have hk : Y.cname (Y.S.left c) ∉ (stackOn ps (.leaf (Y.cname ki))).leaves := by
    rw [leaves_stackOn]
    simp only [CTree.leaves, List.mem_singleton]
    exact fun e => hki (hu.cname_inj _ _ hbl hbki e)
  by_cases hc : c ∈ dsH
  · refine ⟨(rest.substAt (Y.cname (Y.S.left c)) (.copy (.cons (.leaf (Y.cname (Y.S.left c)))
      (.cons (.leaf markOne) (.cons (.leaf markTwo) .nil))))).toList, ?_⟩
    refine List.mem_map.mpr ⟨_, hH, ?_⟩
    simp only [if_pos hc]
    show (⟨r, dsH, Y.liftTree ⟨r, dsH, _⟩ c⟩ : VRec D) = _
    unfold OState.liftTree
    rw [if_neg (by simpa using hr), copy_cons_substAt hk, show CForest.ofList (_ :: _) = CForest.cons _ _ from rfl,
      CForest.ofList_toList_wlp]
  · refine ⟨rest.toList, List.mem_map.mpr ⟨_, hH, ?_⟩⟩
    simp only [if_neg hc]
    show (⟨r, dsH, _⟩ : VRec D) = ⟨r, dsH, CTree.copy (CForest.cons _ (CForest.ofList rest.toList))⟩
    rw [CForest.ofList_toList_wlp]

/-- **The lift keeps every record with its root and its darts.** -/
theorem lift_root {v : VRec D} (hv : v ∈ Y.verts) :
    ∃ T, (⟨v.root, v.ds, T⟩ : VRec D) ∈ (Y.liftAt c).verts := by
  by_cases hc : c ∈ v.ds
  · exact ⟨Y.liftTree v c, List.mem_map.mpr ⟨v, hv, by simp [hc]⟩⟩
  · exact ⟨v.tree, List.mem_map.mpr ⟨v, hv, by simp [hc]⟩⟩

end Lift

end SymPlGH.Decision.Even.Open

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner
open SymPlGH.Decision.Even.Open hiding Item
open SymPlGH.Paper.Section14OpenUnmarked

variable {D : Type} [Fintype D] [DecidableEq D]
  {Kt : OpenKit} {letters : List ℕ} {decs : Bool → List ℕ} {PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ}

/-- **The cleaned cleared state of an unshaded doubled leaf.** -/
theorem wlp_cleaned (laws : KitLaws Kt letters decs) {st : OState D} (hu : UInv Kt letters decs PM st)
    {ds : List D} (hp : st.pieces = [.face ds]) {c : D} (spot : LiftSpot st ds c) {d : D}
    (h : WLPAt (st.liftAt c) d) :
    UInv Kt letters decs PM (((st.liftAt c).wlpClear d).strip.clean₃ Kt) ∧
      (((st.liftAt c).wlpClear d).strip.clean₃ Kt).pieces = [.face ds] ∧
      (∀ m₁ m₂, st.value Kt m₁ m₂ = (((st.liftAt c).wlpClear d).strip.clean₃ Kt).value Kt m₁ m₂) ∧
      (((st.liftAt c).wlpClear d).strip.clean₃ Kt).base = (st.liftAt c).base ∧
      (((st.liftAt c).wlpClear d).strip.clean₃ Kt).cname = (st.liftAt c).cname ∧
      (((st.liftAt c).wlpClear d).strip.clean₃ Kt).whites.map (·.ds) = (st.liftAt c).whites.map (·.ds) ∧
      (∀ y, ∀ x ∈ (((st.liftAt c).wlpClear d).strip.clean₃ Kt).seg y, notMark x = true) ∧
      (∃ rest, (⟨(st.liftAt c).S.right ((st.liftAt c).S.left d), (st.liftAt c).wlpDsH d,
        .copy (.cons (Decision.Even.Open.stackOn ((st.liftAt c).wlpPs d)
          (.leaf ((st.liftAt c).cname ((st.liftAt c).S.left⁻¹ ((st.liftAt c).S.right d))))) rest)⟩ : VRec D) ∈
          (((st.liftAt c).wlpClear d).strip.clean₃ Kt).verts) ∧
      ∃ T, (⟨d, [(st.liftAt c).S.left d], T⟩ : VRec D) ∈ (((st.liftAt c).wlpClear d).strip.clean₃ Kt).verts := by
  set L := st.liftAt c with hLdef
  have hL : OpenInv Kt letters decs PM L := OState.openInv_liftAt hu hp spot
  obtain ⟨hX, valX, baseX, -, cnameX, whitesX, hHX, hUX⟩ := h.wlpClear_spec laws hL
  set X := L.wlpClear d with hXdef
  have hpX : X.pieces = [.face ds] := by
    show (L.wlpClear d).pieces = _
    dsimp only [OState.wlpClear, OState.graftOutNext, OState.graftOut, OState.wlpStage₂, OState.bigonRootNext,
      OState.rootBareNext, OState.vertCups, OState.vertCups₁, OState.wlpRooted, OState.reroot, OState.withRecords]
    exact hp
  obtain ⟨huS, hvS⟩ := OState.step_strip hu hp spot hX hpX 0 fun m₁ m₂ _ _ => by
    rw [valX m₁ m₂, pow_zero, one_mul]
  obtain ⟨huD, hvD⟩ := uinv_dropGhosts laws huS (show X.strip.pieces = _ from hpX)
  obtain ⟨huY, hvY⟩ := uinv_clean₃_of_dropGhosts laws huD
  obtain ⟨-, -, kP, kN, -, -, -, -⟩ := clean₃_kept Kt X.strip
  -- the leaf of `P_i`
  have hbki : L.black (L.S.left⁻¹ (L.S.right d)) = true := by
    unfold OState.black
    have e : L.S.left (L.S.left⁻¹ (L.S.right d)) = L.S.right d := by simp
    rw [e, L.C.colourAcrossEdge, h.white]; rfl
  obtain ⟨hk₁, hk₂⟩ := hL.inv.cname_mark _ hbki
  set A := Decision.Even.Open.stackOn (L.wlpPs d) (.leaf (L.cname (L.S.left⁻¹ (L.S.right d)))) with hA
  have hAl : A.leaves = [L.cname (L.S.left⁻¹ (L.S.right d))] := by rw [hA, Decision.Even.Open.leaves_stackOn]; rfl
  have hm₁ : markOne ∉ A.leaves := by rw [hAl]; simpa using fun e => hk₁ e.symm
  have hm₂ : markTwo ∉ A.leaves := by rw [hAl]; simpa using fun e => hk₂ e.symm
  refine ⟨huY, by rw [kP]; exact hpX, fun m₁ m₂ => ?_, ?_, ?_, ?_, fun y x hx => ?_, ?_, ?_⟩
  · rw [hvS m₁ m₂, pow_zero, one_mul, ← hvD m₁ m₂, hvY m₁ m₂]
  · rw [base_clean₃]; exact baseX
  · rw [kN]; exact cnameX
  · rw [whites_ds_clean₃]; exact whitesX
  · have hx' := seg_clean₃_sub Kt X.strip y x hx
    exact (List.mem_filter.mp hx').2
  · have hm : (⟨L.S.right (L.S.left d), L.wlpDsH d, (CTree.copy (.cons A (CForest.ofList
        (L.wlpParts d).2.2))).stripMarks⟩ : VRec D) ∈ X.strip.verts :=
      List.mem_map_of_mem (f := fun v : VRec D => (⟨v.root, v.ds, CTree.stripMarks v.tree⟩ : VRec D)) hHX
    obtain ⟨rest', e⟩ := copy_cons_stripMarks hm₁ hm₂ (CForest.ofList (L.wlpParts d).2.2)
    rw [e] at hm
    exact mem_clean₃_first Kt (stackOn_leaf_isGhost _ _) (stackOn_leaf_hasGhost _ _) hm
  · have hm : (⟨d, [L.S.left d], (L.wlpTreeU d).stripMarks⟩ : VRec D) ∈ X.strip.verts :=
      List.mem_map_of_mem (f := fun v : VRec D => (⟨v.root, v.ds, CTree.stripMarks v.tree⟩ : VRec D)) hUX
    obtain ⟨⟨wr, wds, wt⟩, hw, hr, hds⟩ := mem_clean₃_root Kt hm
    simp only at hr hds
    subst hr hds
    exact ⟨wt, hw⟩

/-- **A record describes the state with its records listed otherwise**, its marks made trivial: the vertex records
permuted and the inner white faces listed from other darts and permuted. -/
theorem denotesE_withRecords_strip {K : RecordKit} {r : Record} {nm : Naming} {e : D ≃ Fin r.graph.count}
    {s : OState D} (h : DenotesE Kt K r nm e s.strip) {vs : List (VRec D)} {bs : List (List D)} {ws : List (WRec D)}
    {kw : WRec D → ℕ} (hvp : vs.Perm s.verts) (hwp : ws.Perm (s.whites.map fun w => w.rotate s.deco (kw w))) :
    DenotesE Kt K r nm e (s.withRecords vs bs ws).strip := by
  obtain ⟨hdim, ⟨hL, hR, hSh, hC, hN, ⟨vs₀, hvp₀, hvf⟩, hfr, ⟨outer, inner, hfaces, ⟨ds₀, hp, hfo⟩, ws₀, hwp₀, hwf⟩⟩,
    hlet, hro, hlegs, hcor⟩ := h
  have hv' : (s.withRecords vs bs ws).strip.verts.Perm s.strip.verts := hvp.map _
  refine ⟨hdim, ⟨hL, hR, hSh, hC, hN, ⟨vs₀, hvp₀.trans hv'.symm, hvf⟩, hfr, ⟨outer, inner, hfaces, ⟨ds₀, hp, hfo⟩,
    ws₀.map fun w => w.rotate s.strip.deco (kw w), ?_, ?_⟩⟩, hlet, hro, hlegs, ?_⟩
  · show (ws₀.map fun w => w.rotate s.strip.deco (kw w)).Perm ws
    refine ((hwp₀.map _).trans ?_).trans hwp.symm
    show (s.whites.map fun w => w.rotate s.deco.stripSeg (kw w)).Perm _
    simp only [WRec.rotate_stripSeg]
    exact List.Perm.refl _
  · rw [List.forall₂_map_right_iff]
    exact hwf.imp fun f w hf => FaceMatch.wrotate s.strip.deco w (kw w) hf
  · refine hcor.trans (List.Perm.append_left _ ?_)
    show (s.strip.verts.map fun v => s.cname v.root).Perm ((vs.map fun v => (⟨v.root, v.ds, CTree.stripMarks v.tree⟩ : VRec D)).map
      fun v => s.cname v.root)
    exact (hv'.map _).symm

/-- **The re-lifted cleaned state listed as the move reads it.** For an unmarked state `Y` with a white leaf petal at
`d` whose hub is already cleared, lifted at a spot `c'` of its outer face away from the vertex of the petal, the root of
the hub and the corner of `P_i`: the lift with its records listed as the move reads them has the invariant of the open
induction, the data of the move for the bare plan, and the value of the lift; a record describing `Y` describes it
with its marks made trivial. It is the lift with its records listed otherwise, the vertex records permuted. -/
theorem wlp_relift_norm {K : RecordKit} {r : Record} {nm : Naming} {Y : OState D} {e : D ≃ Fin r.graph.count}
    (hD : DenotesE Kt K r nm e Y) (hu : UInv Kt letters decs PM Y) {ds : List D} (hp : Y.pieces = [.face ds])
    {c' : D} (spot : LiftSpot Y ds c') (hseg : ∀ y, ∀ x ∈ Y.seg y, notMark x = true) {d : D}
    (move : LeafAt Y.S Y.OuterP (fun _ => False) d) (hwhite : Y.C.faceColour d = false)
    (hcd : ¬ Y.S.left.SameCycle c' d) {dsH : List D} {ps : StripStack} {rest : CForest}
    (hH : (⟨Y.S.right (Y.S.left d), Y.S.right d :: Y.S.left⁻¹ (Y.S.right d) :: dsH,
      .copy (.cons (Decision.Even.Open.stackOn ps (.leaf (Y.cname (Y.S.left⁻¹ (Y.S.right d))))) rest)⟩ : VRec D) ∈
        Y.verts)
    {T : CTree} (hU : (⟨d, [Y.S.left d], T⟩ : VRec D) ∈ Y.verts)
    (hki : Y.S.left c' ≠ Y.S.left⁻¹ (Y.S.right d)) (hr : Y.S.left c' ≠ Y.S.right (Y.S.left d)) :
    ∃ (c₀ : OState D) (pl : LeafPlan D), OpenInv Kt letters decs PM c₀ ∧ LeafData Kt decs c₀ pl ∧
      DenotesE Kt K r nm e c₀.strip ∧ (∀ m₁ m₂, c₀.value Kt m₁ m₂ = (Y.liftAt c').value Kt m₁ m₂) ∧
      c₀.blacks.length = Y.blacks.length ∧ pl.d = d ∧ pl.dsH = dsH ∧ pl.ps = ps ∧ pl.n = [] ∧ pl.Tdec = [] ∧
      c₀.base = Y.base ∧ c₀.pieces = Y.pieces ∧ LeafAt c₀.S c₀.OuterP c₀.markedP pl.d ∧
      ∃ (vs : List (VRec D)) (bs : List (List D)) (ws : List (WRec D)),
        c₀ = (Y.liftAt c').withRecords vs bs ws ∧ vs.Perm (Y.liftAt c').verts := by
  have hL : OpenInv Kt letters decs PM (Y.liftAt c') := OState.openInv_liftAt hu hp spot
  have hbki : Y.black (Y.S.left⁻¹ (Y.S.right d)) = true := by
    unfold OState.black
    have e₀ : Y.S.left (Y.S.left⁻¹ (Y.S.right d)) = Y.S.right d := by simp
    rw [e₀, Y.C.colourAcrossEdge, hwhite]; rfl
  obtain ⟨Th, hH₁⟩ := spot.lift_hub hu hH hki hr hbki
  obtain ⟨T', hU₁⟩ := lift_root (c := c') hU
  have h₀ : WLPAt (Y.liftAt c') d := ⟨spot.leafAt hu move hcd, hwhite⟩
  obtain ⟨c₀, pl, hc₀, dat, val, bl, hd, hdsH, hps, -, -, hn, hT, ⟨vs, bs, ws, kw, rfl, hvp, hwp⟩, hm⟩ :=
    h₀.leafNorm hL hH₁ hU₁
  have hDS : DenotesE Kt K r nm e (Y.liftAt c').strip := (denotesE_strip_liftAt hu hp spot hseg).mp hD
  exact ⟨_, pl, hc₀, dat, denotesE_withRecords_strip hDS hvp hwp, val, bl, hd, hdsH, hps, hn, hT, rfl, rfl, hm,
    vs, bs, ws, rfl, hvp⟩

theorem forall₂_imp_mem_right {α β : Type} {R S : α → β → Prop} :
    ∀ {a : List α} {b : List β}, List.Forall₂ R a b → (∀ x y, y ∈ b → R x y → S x y) → List.Forall₂ S a b
  | [], [], .nil, _ => .nil
  | _ :: _, y :: _, .cons h t, H =>
    .cons (H _ y List.mem_cons_self h) (forall₂_imp_mem_right t fun x z hz h' => H x z (List.mem_cons_of_mem _ hz) h')

/-- A valid index list rotated is valid for the rotated word. -/
theorem valid_rotate {dim : ℕ → ℕ} {w : Word} {l : List ℕ} (h : Valid dim w l) (t : ℕ) :
    Valid dim (w.rotate t) (l.rotate t) := by
  have hl : l.length = w.length := (List.Forall₂.length_eq h).symm
  rcases Nat.eq_zero_or_pos w.length with h0 | h0
  · have hw : w = [] := List.eq_nil_of_length_eq_zero h0
    subst hw
    cases h
    exact List.Forall₂.nil
  rw [← List.rotate_mod l t, ← List.rotate_mod w t, hl]
  have hle : t % w.length ≤ w.length := (Nat.mod_lt _ h0).le
  rw [List.rotate_eq_drop_append_take (l := w) hle, List.rotate_eq_drop_append_take (l := l) (by rw [hl]; exact hle)]
  exact List.rel_append (List.forall₂_drop _ h) (List.forall₂_take _ h)

/-- A face matches with a map agreeing on the valid index lists of its reading. -/
theorem FaceMatch.of_map_valid {K : RecordKit} {r : Record} {nm : Naming} {Dt : Type} {m : ℕ} {e : Dt ≃ Fin m}
    {entry : Dt → Dt → List SymPlGH.Decision.Even.Open.Item} {ltr : ℕ → Letter}
    {f : List ℕ × List (List RItem) × ℕ} {ds : List Dt} {R R' : List ℕ → ℂ}
    {rd : List SymPlGH.Decision.Even.Open.Item} (h : FaceMatch K r nm e entry ltr f ds R rd)
    (hR : ∀ l, Valid K.A.dim ((itemLegs rd).map ltr) l → R' l = R l) : FaceMatch K r nm e entry ltr f ds R' rd := by
  obtain ⟨hent, j, t, hds, hrd, hval⟩ := h
  refine ⟨hent, j, t, hds, hrd, fun l hl => ?_⟩
  rw [hR (l.rotate t) ?_]
  · exact hval l hl
  · rw [hrd, ← List.map_rotate, itemLegs_map_inl, List.map_rotate]
    exact valid_rotate hl t

/-- **A record describes the state with the map of one inner white face changed off its valid index lists.** -/
theorem denotesE_withDisk_strip {K : RecordKit} {r : Record} {nm : Naming} {e : D ≃ Fin r.graph.count}
    {s : OState D} (h : DenotesE Kt K r nm e s.strip) {ds : List D} {R' : List ℕ → ℂ}
    (hR : ∀ w ∈ s.whites, w.ds = ds → ∀ l, Valid K.A.dim ((itemLegs (s.strip.deco.reading ds)).map s.ltr) l →
      R' l = w.R l) :
    DenotesE Kt K r nm e (s.withDisk ds R').strip := by
  obtain ⟨hdim, ⟨hL, hR', hSh, hC, hN, hvs, hfr, ⟨outer, inner, hfaces, hout, ws₀, hwp₀, hwf⟩⟩,
    hlet, hro, hlegs, hcor⟩ := h
  refine ⟨hdim, ⟨hL, hR', hSh, hC, hN, hvs, hfr, ⟨outer, inner, hfaces, hout,
    ws₀.map fun w => if w.ds = ds then ⟨ds, R'⟩ else w, hwp₀.map _, ?_⟩⟩, hlet, hro, hlegs, hcor⟩
  rw [List.forall₂_map_right_iff]
  refine forall₂_imp_mem_right hwf ?_
  intro f w hw hf
  by_cases hd : w.ds = ds
  · simp only [if_pos hd]
    subst hd
    exact hf.of_map_valid fun l hl => hR w (hwp₀.subset hw) rfl l hl
  · simp only [if_neg hd]
    exact hf

end SymPlGH.Paper.Section14Record
