module

public import SymPlGH.Paper.Section14CompositeSourcesWLPMove
public import SymPlGH.Paper.Section14CompositeSourcesConcrete
public import SymPlGH.Paper.Section14RecordMoveWLPResidualSpec
public import SymPlGH.Paper.Section14RecordMoveScalarsClear

/-!
# The sources at the unshaded doubled leaf at the matrix of the datum (Lemma 14.11; Section 14.10, Lemma 14.43)

The clearing of the hub writes cups only and extends the program (`clearVertex_crit`). The record that the move for
the term reads, the cleared record or in the residual configuration the subdivided one, keeps the invariants between
the stages, has sound forms and is cleared at the leaf (`LeafShape`), so the stored forms of the bigon and of the face
beyond are stored forms with their sources (`leafForms_formW`). With the emission of the kit the unshaded doubled leaf
checks the sources (`concrete_wlp_moveSpecSrc`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Composite

open SymPlGH.Record.Direct SymPlGH.TwoSorted SymPlGH SymPlGH.NativeOwner SymPlGH.Paper.Section14Record
open SymPlGH.Paper.Section14RecordKit SymPlGH.Paper.WireSystemRoute
open SymPlGH.Decision.Even.Open (OpenKit)

/-! ## The clearing -/

theorem placeOneCup_srcNew (s : CupState) (c : ℕ × ℕ) :
    ∃ l, (placeOneCup s c).1 = s.1 ++ l ∧ ∀ e ∈ l, ¬ ENode.Critical e := by
  unfold placeOneCup
  split
  · refine ⟨_, rfl, fun e he => ?_⟩
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at he
    rcases he with rfl | rfl <;> simp [ENode.Critical]
  · exact ⟨_, rfl, fun e he => by simp at he; subst he; simp [ENode.Critical]⟩

theorem placeCups_srcNew : ∀ (cups : List (ℕ × ℕ)) (s : CupState),
    ∃ l, (placeCups s cups).1 = s.1 ++ l ∧ ∀ e ∈ l, ¬ ENode.Critical e
  | [], s => ⟨[], by simp [placeCups], by simp⟩
  | c :: cs, s => by
      obtain ⟨l₁, e₁, s₁⟩ := placeOneCup_srcNew s c
      obtain ⟨l₂, e₂, s₂⟩ := placeCups_srcNew cs (placeOneCup s c)
      refine ⟨l₁ ++ l₂, ?_, fun e he => (List.mem_append.mp he).elim (s₁ e) (s₂ e)⟩
      show (placeCups (placeOneCup s c) cs).1 = _
      rw [e₂, e₁, List.append_assoc]

theorem clearFaces_srcNew (r : Record) (ws : WordProgram) (x : ℕ) (secs : List (List CTok)) :
    ∀ (fs : List (List ℕ × List (List RItem) × ℕ)) (s : List ENode × List BVForm),
      ∃ l, (clearFaces r ws x secs fs s).2.1 = s.1 ++ l ∧ ∀ e ∈ l, ¬ ENode.Critical e
  | [], s => ⟨[], by simp [clearFaces], by simp⟩
  | f :: fs, s => by
      obtain ⟨l₁, e₁, s₁⟩ := placeCups_srcNew (clearFaceCups r ws x secs f) (s.1, s.2, f.2.2)
      obtain ⟨l₂, e₂, s₂⟩ := clearFaces_srcNew r ws x secs fs
        ((placeCups (s.1, s.2, f.2.2) (clearFaceCups r ws x secs f)).1,
          (placeCups (s.1, s.2, f.2.2) (clearFaceCups r ws x secs f)).2.1)
      refine ⟨l₁ ++ l₂, ?_, fun e he => (List.mem_append.mp he).elim (s₁ e) (s₂ e)⟩
      show (clearFaces r ws x secs fs _).2.1 = _
      rw [e₂, e₁]
      simp

/-- **The clearing of a vertex extends the record and writes no critical node.** -/
theorem clearVertex_crit {K : RecordKit} {r : Record} (hB : Backward r.program)
    (hbelow : ∀ t ∈ r.trees, t.NodesBelow r.program.length) (hfit : ∀ t ∈ r.trees, t.ReadoutsFit r.program)
    (x : ℕ) : r.Extends (r.clearVertex x) ∧ ∀ Rf, (r.clearVertex x).Extends Rf → CritOK K Rf r (r.clearVertex x) := by
  unfold Record.clearVertex
  split
  · exact ⟨extends_refl r, fun _ _ j h1 h2 => absurd h2 (by omega)⟩
  next ρ ch gp ws hcd =>
  obtain ⟨-, more, hm⟩ := clearData_program hcd hB hbelow hfit
  obtain ⟨l, el, sl⟩ := clearFaces_srcNew r ws x (splitCorners (chainToks ch gp)) r.faces (r.exprs, r.forms)
  exact ⟨⟨⟨more, hm⟩, ⟨l, el⟩⟩, fun Rf hR => critOK_of_none el hR sl⟩

/-! ## The stored forms read by the move -/

/-- **A stored form of a record between the stages with sound forms has its sources.** -/
theorem formW_of_stage {K : RecordKit} {Kt : OpenKit} {letters : List ℕ} (hK : K.DetachedLocal)
    (hbase : ∀ b, (K.base b).tgt = [K.wire b]) {r : Record} (hI : StageInv K letters r) (hF : r.FormsSound K Kt)
    {R : Record} (h : r.Extends R) {fm : BVForm} (hfm : fm ∈ r.forms) : FormW K R fm := by
  obtain ⟨hn, hm, hsrc, -, -⟩ := hF.1 fm hfm
  obtain ⟨more, hmore⟩ := h.program
  refine ⟨fun S T hL => ?_, fun S T hL => ?_⟩
  · rw [exprLegs_extend hK h hI.backward hI.exprsBelow (itemsOn_of_wellTyped hI.typed) _ hm] at hL
    obtain ⟨src, tgt, he, hs, -, hon⟩ := hI.typed _ hm
    rw [hL] at he; cases he
    have e : itemsWord R.program S = (fm.right.toList ++ fm.left.toList).map K.wire := by
      rw [hmore, itemsWord_append_prog _ _ _ fun it hit => hon it (List.mem_append_left _ hit), hs, hsrc,
        baseOf_tgt_wires hbase]
    refine wireSrc_of_word e ?_
    cases fm.right <;> cases fm.left <;> simp
  · rw [exprLegs_extend hK h hI.backward hI.exprsBelow (itemsOn_of_wellTyped hI.typed) _ hn] at hL
    obtain ⟨src, tgt, he, he'⟩ := hI.formItems fm hfm
    rw [hL] at he; cases he
    exact wireSrc_nil K _ 0

/-- **The stored form of the content of a face of a record with sound forms is a stored form.** -/
theorem find_form_mem {K : RecordKit} {Kt : OpenKit} {r : Record} (hF : r.FormsSound K Kt)
    {f : List ℕ × List (List RItem) × ℕ} (hf : f ∈ r.faces) (dflt : BVForm) :
    (r.forms.find? fun h => decide (h.node = f.2.2)).getD dflt ∈ r.forms := by
  obtain ⟨g, hg, hgn⟩ := hF.2 f hf
  cases hfd : r.forms.find? (fun h => decide (h.node = f.2.2)) with
  | none =>
      rw [List.find?_eq_none] at hfd
      exact absurd (by simpa using hgn) (hfd g hg)
  | some g' => exact List.mem_of_find?_eq_some hfd

/-- **The stored forms of the bigon and of the face beyond** of a cleared record with sound forms have their sources.
-/
theorem leafForms_formW {K : RecordKit} {Kt : OpenKit} {letters : List ℕ} (hK : K.DetachedLocal)
    (hbase : ∀ b, (K.base b).tgt = [K.wire b]) {s₁ s : Record} (hI : StageInv K letters s₁)
    (hF : s₁.FormsSound K Kt) (hsf : s.forms = s₁.forms) (hse : s₁.Extends s)
    (hfaces : ∀ f ∈ s.faces, ∃ f' ∈ s₁.faces, f'.2.2 = f.2.2) {d : ℕ} (hS : LeafShape s d) {R : Record}
    (h : s.Extends R) : FormW K R (s.bigonForm d) ∧ FormW K R (s.wlpFρ d) := by
  have hF' : ∀ f ∈ s.faces, (s.forms.find? fun g => decide (g.node = f.2.2)).getD ⟨f.2.2, none, none, 0⟩ ∈ s₁.forms :=
    by
    intro f hf
    obtain ⟨f', hf', hc⟩ := hfaces f hf
    have := find_form_mem hF hf' ⟨f.2.2, none, none, 0⟩
    rw [hsf, ← hc]; rw [← hc] at this; exact this
  have hR := extends_trans hse h
  exact ⟨formW_of_stage hK hbase hI hF hR (hF' _ hS.faces.bigon.1),
    formW_of_stage hK hbase hI hF hR (hF' _ hS.faces.beyond.1)⟩

/-! ## The move -/

/-- **A step extends a record and checks its new critical nodes**, read in every final record. -/
def CGrow (K : RecordKit) (s s' : Record) : Prop :=
  s.Extends s' ∧ ∀ Rf, s'.Extends Rf → (∀ i, i < s'.exprs.length → RotAt Rf i) → CritOK K Rf s s'

theorem CGrow.trans {K : RecordKit} {s s' s'' : Record} (h : CGrow K s s') (h' : CGrow K s' s'') : CGrow K s s'' := by
  refine ⟨extends_trans h.1 h'.1, fun Rf hR hrot => ?_⟩
  have hl := h'.1.length_le
  exact critOK_trans hl (h.2 Rf (extends_trans h'.1 hR) (fun i hi => hrot i (by omega))) (h'.2 Rf hR hrot)

theorem CGrow.of_same {K : RecordKit} {s s' : Record} (hp : ∃ more, s'.program = s.program ++ more)
    (he : s'.exprs = s.exprs) : CGrow K s s' :=
  ⟨⟨hp, ⟨[], by simp [he]⟩⟩, fun _ _ _ j h1 h2 => absurd h2 (by rw [he]; omega)⟩

theorem cGrow_normRec {K : RecordKit} (s : Record) : CGrow K s (normRec s) := by
  obtain ⟨more, hm⟩ := normList_grow_rs s.trees (s.program, s.normKey)
  exact CGrow.of_same ⟨more, hm⟩ rfl

theorem cGrow_m2Op {K : RecordKit} {Kt : OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}
    (ops : KitFormOps K Kt letters bank Gen) {s s' : Record} {i : ℕ} (hI : RunInv K s) (h : m2Op ops s i = some s') :
    CGrow K s s' := by
  obtain ⟨hext, new, hn, hc⟩ := m2Op_new ops hI h
  exact ⟨hext, fun Rf hR _ => critOK_of_none hn hR hc⟩

section Route

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]
  (rk : ℕ)

open SymPlGH.Paper.Section14OpenUnmarked SymPlGH.Decision.Even.Open in
/-- **The unshaded doubled leaf checks the sources** (Lemma 14.11 with Lemma 14.23), at the matrix of the datum with
the emission of the kit. -/
theorem concrete_wlp_moveSpecSrc (W : RouteWireSystem X) :
    MoveSpecSrc D (recordKit X rk) (concreteKt X) (routeBlocks X).letters (routeBlocks X).decs (concretePM X)
      .unshadedLeaf (wlpOp (concreteFormOps X rk) (leafEmission (concreteFormOps X rk) vacScalar routeDecoder)
        normRec) := by
  intro x r r' d hH hA _ _ hop hrs'
  have hK := recordKit_detachedLocal X rk
  have hbase : ∀ b, ((recordKit X rk).base b).tgt = [(recordKit X rk).wire b] := fun _ => rfl
  have hrot := recordKit_rotSrc X rk
  have laws : KitLaws (kit (routeBlocks X)) (routeBlocks X).letters (routeBlocks X).decs := kitLaws W (routeBlocks X)
  have hH' := hH
  obtain ⟨hrun, -, hleaves, hcnt, hcnt4, hkq, hn, hcr, hrd, nm, Dt, _, _, st, hden, hu, hcl, hon, hfs, hval⟩ := hH'
  have hu' : UInv (kit (routeBlocks X)) (routeBlocks X).letters (routeBlocks X).decs (plane (routeBlocks X)) st := hu
  obtain ⟨e, hde⟩ := hden.exists_e
  obtain ⟨y, hmove, hwhite, hy, hhub⟩ := wlpLeafAt_of_applies hde hA
  subst hy
  obtain ⟨ds, hp⟩ : ∃ ds, st.pieces = [.face ds] :=
    hu.pieces_face.resolve_right fun ⟨_, hE⟩ => IsEmpty.false y
  obtain ⟨c, spot, hcy⟩ := exists_spot_leaf hu hp hmove (.inr hhub)
  have hoi := OState.openInv_liftAt hu hp spot
  have hwl : WLPAt (st.liftAt c) y := ⟨spot.leafAt hu hmove hcy, hwhite⟩
  obtain ⟨nm₁, e₁, hd₁, he₁, hs₁, hfs₁, hg₁, hq₁, hc₁, hr₁, hv₁, hl₁, hsh₁, hsp₁, hp₁, hx₁, hX₁⟩ :=
    concrete_wlpClearSpec X rk st r nm e ds c y laws hde hu hcl hrun hon hfs hp spot hoi hwl
  have he₁y : (e₁ y).val = (e y).val := he₁ y
  have hC : CGrow (recordKit X rk) r (wlpClear r (e y).val) := by
    have h := clearVertex_crit (K := recordKit X rk) hrun.backward hrun.treesBelow hrun.fit
      (r.graph.R (r.graph.L (e y).val))
    exact ⟨h.1, fun Rf hR _ => h.2 Rf hR⟩
  have hrot' : ∀ Rf, r'.Extends Rf → ∀ i, i < r'.exprs.length → RotAt Rf i :=
    fun Rf hR => rotAt_of_rotSides hrs' hR
  have finish : CGrow (recordKit X rk) r r' → r.Extends r' ∧ ∀ Rf, r'.Extends Rf → ∀ j, r.exprs.length ≤ j →
      j < r'.exprs.length → (∀ i, i < j → Record.SrcOK (recordKit X rk) Rf i) → ∀ e, Rf.exprs[j]? = some e →
        ENode.Critical e → Record.SrcOK (recordKit X rk) Rf j :=
    fun hG => ⟨hG.1, fun Rf hR j h1 h2 _ e he hce => hG.2 Rf hR (hrot' Rf hR) j h1 h2 e he hce⟩
  unfold wlpOp at hop
  split_ifs at hop with hR
  · -- the residual configuration
    obtain ⟨r₃, h₃, rfl⟩ := Option.map_eq_some_iff.mp hop
    set Lf := st.liftAt c
    set Y := ((Lf.wlpClear y).strip).clean₃ (kit (routeBlocks X))
    obtain ⟨huY, hpY, hvY, -, hcnY, -, hsegY, ⟨rest, hH₀⟩, ⟨Tu, hUv⟩⟩ := wlp_cleaned laws hu' hp spot hwl
    obtain ⟨hmoveY, hwhiteY, hSY⟩ := wlp_cleaned_leaf laws hu' hp spot hwl
    have hHY : (⟨Y.S.right (Y.S.left y), Y.S.right y :: Y.S.left⁻¹ (Y.S.right y) :: (Lf.wlpRecH y).1,
        .copy (.cons (Decision.Even.Open.stackOn (Lf.wlpPs y) (.leaf (Y.cname (Y.S.left⁻¹ (Y.S.right y))))) rest)⟩ :
          VRec Dt) ∈ Y.verts := by
      rw [hSY, hcnY]; exact hH₀
    have hUY : (⟨y, [Y.S.left y], Tu⟩ : VRec Dt) ∈ Y.verts := by rw [hSY]; exact hUv
    have hd₁' : DenotesE (kit (routeBlocks X)) (recordKit X rk) (wlpClear r (e y).val) nm₁ e₁ Y := hd₁
    have hhubY : Y.S.left (Y.S.left (Y.S.right y)) ≠ Y.S.right y := by
      intro h
      have eL : ∀ z, (e₁ (Y.S.left z)).val = (wlpClear r (e y).val).graph.L (e₁ z) := hd₁'.2.1.1
      have eR : ∀ z, (e₁ (Y.S.right z)).val = (wlpClear r (e y).val).graph.R (e₁ z) := hd₁'.2.1.2.1
      have h' : (wlpClear r (e y).val).graph.L ((wlpClear r (e y).val).graph.L ((wlpClear r (e y).val).graph.R (e₁ y).val)) = (wlpClear r (e y).val).graph.R (e₁ y).val := by
        rw [← eR, ← eL, ← eL, h]
      rw [he₁y, hg₁] at h'
      have := cycle_two_le r.graph (r.graph.R (e y).val) h'
      have := hA.2.2.2.2.2.2
      omega
    have hsh₁' : LeafShape (wlpClear r (e y).val) (e₁ y).val := by rw [he₁y]; exact hsh₁
    have hsp₁' : ∃ U cz th, hubSplit ((wlpClear r (e y).val).vertexTreeAt ((wlpClear r (e y).val).graph.leafR₂ (e₁ y).val)) = some (U, cz, th) := by
      rw [he₁y]; exact hsp₁
    have htail₁ : ∀ U cz th, hubSplit ((wlpClear r (e y).val).vertexTreeAt ((wlpClear r (e y).val).graph.leafR₂ (e₁ y).val)) = some (U, cz, th) →
        th.NoEquality ∧ (0 < th.leaves ∨ th = .nil) := by
      rw [he₁y]
      intro U cz th hs
      exact ⟨wlpClear_hubSplit_noEquality hrun.normal _ _ hs, wlpClear_hubRest hrun.normal.1 U cz th hs⟩
    have hXr := Record.treeCrossings_le hrun.normal
    have hLr := Record.treeLeaves_eq r
    have hro₁ : (wlpClear r (e y).val).treeReadouts ≤ r.treeLeaves := by rw [hr₁]; omega
    have hX₁' : (wlpClear r (e y).val).treeCrossings ≤ 4 * r.treeLeaves := by omega
    have hres₁ : (wlpClear r (e y).val).wlpResidual (e₁ y).val = true := by rw [he₁y]; exact hR
    obtain ⟨-, hIs, hSs, -⟩ :=
      wlp_route_residual X rk W Y (wlpClear r (e y).val) nm₁ e₁ ds y r.treeLeaves huY (clean_clean₃ (Kt := kit (routeBlocks X)) _) hpY
        hsegY hmoveY hwhiteY hhubY hHY hUY hd₁' hs₁ hfs₁ hsh₁' hsp₁' htail₁ hX₁' hro₁ hres₁
    rw [he₁y] at hIs hSs
    obtain ⟨r₂, hstep, -, hrun₂, -⟩ := wlp_residual_contractible X rk W x r (e y).val hH hA hR
    obtain ⟨r₀, h₀, hr₂⟩ := Option.map_eq_some_iff.mp hstep
    unfold wlpResidualOp at h₃
    rw [h₀] at h₃
    change m2Op (concreteFormOps X rk) (normRec (wlpDead ((wlpClear r (e y).val).wlpSub (e y).val) (e y).val r₀))
      ((wlpClear r (e y).val).wlpSubZ (e y).val) = some r₃ at h₃
    rw [hr₂] at h₃
    set sb := (wlpClear r (e y).val).wlpSub (e y).val
    have hsb : CGrow (recordKit X rk) (wlpClear r (e y).val) sb := CGrow.of_same ⟨[], by simp [sb, Record.wlpSub]⟩ rfl
    obtain ⟨hWe, hWc⟩ := wlpStep_crit (concreteFormOps X rk) hrot vacScalar routeDecoder h₀
    have hW : CGrow (recordKit X rk) sb r₀ := by
      refine ⟨hWe, fun Rf hR' hrA => hWc Rf hR' hrA ?_ ?_⟩ <;>
      · have := leafForms_formW hK hbase hs₁ hfs₁ (s := sb) rfl
            ⟨⟨[], by simp [sb, Record.wlpSub]⟩, ⟨[], by simp [sb, Record.wlpSub]⟩⟩
            (fun f hf => by
              have hf' : f ∈ (wlpClear r (e y).val).faces.map
                  (Record.subFace (wlpClear r (e y).val).graph.count ((wlpClear r (e y).val).wlpSubDart (e y).val)) := hf
              obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hf'
              exact ⟨g, hg, rfl⟩) hSs (extends_trans hWe hR')
        first | exact this.1 | exact this.2
    have hD : CGrow (recordKit X rk) r₀ (wlpDead sb (e y).val r₀) := CGrow.of_same ⟨[], by simp [wlpDead]⟩ rfl
    have hN := cGrow_normRec (K := recordKit X rk) (wlpDead sb (e y).val r₀)
    rw [hr₂] at hN
    have hM := cGrow_m2Op (concreteFormOps X rk) hrun₂ h₃
    exact finish ((((((hC.trans hsb).trans hW).trans hD).trans hN).trans hM).trans (cGrow_normRec r₃))
  · -- the move for the term
    obtain ⟨r₃, h₃, rfl⟩ := Option.map_eq_some_iff.mp hop
    obtain ⟨r₀, h₀, rfl⟩ := Option.map_eq_some_iff.mp h₃
    obtain ⟨hWe, hWc⟩ := wlpStep_crit (concreteFormOps X rk) hrot vacScalar routeDecoder h₀
    have hW : CGrow (recordKit X rk) (wlpClear r (e y).val) r₀ := by
      refine ⟨hWe, fun Rf hR' hrA => hWc Rf hR' hrA ?_ ?_⟩ <;>
      · have := leafForms_formW hK hbase hs₁ hfs₁ (s := (wlpClear r (e y).val)) rfl (extends_refl _)
          (fun f hf => ⟨f, hf, rfl⟩) hsh₁ (extends_trans hWe hR')
        first | exact this.1 | exact this.2
    have hD : CGrow (recordKit X rk) r₀ (wlpDead (wlpClear r (e y).val) (e y).val r₀) := CGrow.of_same ⟨[], by simp [wlpDead]⟩ rfl
    exact finish (((hC.trans hW).trans hD).trans (cGrow_normRec _))

end Route

end SymPlGH.Paper.Section14Composite
