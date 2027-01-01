module

public import SymPlGH.Paper.Section14CompositeDiscsStagesRot
public import SymPlGH.Paper.Section14CompositeSourcesEntranceRun
public import SymPlGH.Paper.Section14RecordRotSidesEntrance
public import SymPlGH.Paper.Section14RecordEntranceFormsSoundFaces

/-!
# The discs of the nodes of the entrance (Lemma 14.15; Section 14.10, Lemma 14.43)

The record of `D₀` with its forms (`entranceWithForms`) is written by boxes with their completed maps, cups,
rotations, closings, fixed scalars and juxtapositions with the gathering maps of the kit. Read in a final record, each
step grows a node with its form (`Record.DPGrow`, `Record.DBGrow`): the map of the form is an earlier node that is not
loose, its wires are bank wires, and the new critical nodes are checked. These are the composite of the gathering map
with the tensor product of two maps of forms in a juxtaposition, and the map of a rotation, whose sides are read
(`RotReadSpec`); each rotation turns by one letter across a node of the program of `D₀`. So the record of `D₀` has
its nodes checked and its stored forms are banked with maps that are not loose (`entranceWithForms_discs`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Composite

open SymPlGH.Record.Direct SymPlGH.TwoSorted SymPlGH.Record SymPlGH SymPlGH.NativeOwner SymPlGH.Paper.Section14Record
open SymPlGH.Decision.Even.Open (OpenKit)

variable {P : PlusData} (Cat : PlusCatalogue P) (dimE : ℕ → ℕ) (K : RecordKit) (wk : ℕ → Word) (m : ℕ)
  (leg : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature) (bank : Bool → ℕ → Prop)

/-- **The map of a form is an earlier node that is not loose**, read in `Rf`. -/
def PF (Rf : Record) (rf : Record × BVForm) : Prop := rf.2.map < rf.1.exprs.length ∧ ¬ Record.Loose Rf rf.2.map

/-- **A step writes a node with its form from a record**, read in every final record. -/
structure Record.DBGrow (r : Record) (rf' : Record × BVForm) : Prop where
  ext : r.Extends rf'.1
  banked : rf'.2.Banked bank
  zero : r.exprs = [] → ∃ e, rf'.1.exprs[0]? = some e ∧ ENode.Firm e
  prog : rf'.1.program = r.program
  step : ∀ Rf, rf'.1.Extends Rf → Record.DiscHyps Cat dimE K wk m leg Rf → PF Rf rf' ∧ DCrit Cat K leg Rf r rf'.1

/-- **A step grows a node with its form**, read in every final record. -/
structure Record.DPGrow (rf rf' : Record × BVForm) : Prop where
  ext : rf.1.Extends rf'.1
  banked : rf.2.Banked bank → rf'.2.Banked bank
  prog : rf'.1.program = rf.1.program
  step : rf.2.Banked bank → ∀ Rf, rf'.1.Extends Rf → Record.DiscHyps Cat dimE K wk m leg Rf → PF Rf rf →
    PF Rf rf' ∧ DCrit Cat K leg Rf rf.1 rf'.1

variable {Cat dimE K wk m leg bank}

theorem dCrit_trans {Rf s s' s'' : Record} (hl : s'.exprs.length ≤ s''.exprs.length)
    (h : DCrit Cat K leg Rf s s') (h' : DCrit Cat K leg Rf s' s'') : DCrit Cat K leg Rf s s'' := by
  intro j hj1 hj2 hlt e he hce
  by_cases hj : j < s'.exprs.length
  · exact h j hj1 hj hlt e he hce
  · exact h' j (by omega) hj2 hlt e he hce

theorem Record.DPGrow.refl (rf : Record × BVForm) : Record.DPGrow Cat dimE K wk m leg bank rf rf :=
  ⟨extends_refl _, id, rfl, fun _ _ _ _ h => ⟨h, fun _ h1 h2 => absurd h2 (by omega)⟩⟩

theorem Record.DPGrow.trans {rf rf' rf'' : Record × BVForm} (h : Record.DPGrow Cat dimE K wk m leg bank rf rf')
    (h' : Record.DPGrow Cat dimE K wk m leg bank rf' rf'') : Record.DPGrow Cat dimE K wk m leg bank rf rf'' := by
  refine ⟨extends_trans h.ext h'.ext, fun hb => h'.banked (h.banked hb), h'.prog.trans h.prog, fun hb Rf hR hH hF => ?_⟩
  obtain ⟨hF', hc⟩ := h.step hb Rf (extends_trans h'.ext hR) hH hF
  obtain ⟨hF'', hc'⟩ := h'.step (h.banked hb) Rf hR hH hF'
  exact ⟨hF'', dCrit_trans h'.ext.length_le hc hc'⟩

theorem zero_extend {s s' : Record} (h : s.Extends s') {e : ENode} (he : s.exprs[0]? = some e) :
    s'.exprs[0]? = some e := by
  rw [extends_getElem? h (lt_of_getElem?_some he)]; exact he

theorem Record.DBGrow.then {r : Record} {rf' rf'' : Record × BVForm} (h : Record.DBGrow Cat dimE K wk m leg bank r rf')
    (h' : Record.DPGrow Cat dimE K wk m leg bank rf' rf'') : Record.DBGrow Cat dimE K wk m leg bank r rf'' := by
  refine ⟨extends_trans h.ext h'.ext, h'.banked h.banked, fun h0 => ?_, h'.prog.trans h.prog, fun Rf hR hH => ?_⟩
  · obtain ⟨e, he, hf⟩ := h.zero h0
    exact ⟨e, zero_extend h'.ext he, hf⟩
  · obtain ⟨hF', hc⟩ := h.step Rf (extends_trans h'.ext hR) hH
    obtain ⟨hF'', hc'⟩ := h'.step h.banked Rf hR hH hF'
    exact ⟨hF'', dCrit_trans h'.ext.length_le hc hc'⟩

/-! ## The steps -/

theorem pushExprs_ext (r : Record) (es : List ENode) : r.Extends (r.pushExprs es) :=
  ⟨⟨[], by simp [Record.pushExprs_program]⟩, ⟨es, Record.pushExprs_exprs r es⟩⟩

theorem dBGrow_boxStep (banks : List ℕ) (base₀ : ℕ) {Rw Lw : Option ℕ} (hR : OptBank bank true Rw)
    (hL : OptBank bank false Lw) (tag t : ℕ) (g : List ℕ) (r : Record) :
    Record.DBGrow Cat dimE K wk m leg bank r (boxStep banks base₀ Rw Lw tag t g r) := by
  have hn : (r.pushExprs [.fixedMap tag (bankNodes banks base₀ Rw Lw) g, .fixed t [] g]).exprs =
      r.exprs ++ [.fixedMap tag (bankNodes banks base₀ Rw Lw) g, .fixed t [] g] := Record.pushExprs_exprs _ _
  refine ⟨pushExprs_ext _ _, ⟨hR, hL⟩, fun h0 => ⟨.fixedMap tag (bankNodes banks base₀ Rw Lw) g, ?_, trivial⟩,
    by simp [boxStep, Record.pushExprs_program], fun Rf hR' _ => ⟨?_, dCrit_of_none hn hR' ?_⟩⟩
  · show (r.pushExprs _).exprs[0]? = some (.fixedMap tag (bankNodes banks base₀ Rw Lw) g)
    rw [hn, h0]; rfl
  · have a0 := at_new hn hR' (i := 0) (by simp)
    simp only [List.getElem_cons_zero, Nat.add_zero] at a0
    exact ⟨by show r.exprs.length < (r.pushExprs _).exprs.length; rw [hn]; simp,
      not_loose_of_kind a0 trivial⟩
  · intro e he
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at he
    rcases he with rfl | rfl <;> simp [ENode.DiscCritical]

theorem dBGrow_cupStep (p : ℕ) (r : Record) : Record.DBGrow Cat dimE K wk m leg bank r (cupStep p r) := by
  have hn : (r.pushExprs [.cup p, .cup p]).exprs = r.exprs ++ [.cup p, .cup p] := Record.pushExprs_exprs _ _
  refine ⟨pushExprs_ext _ _, ⟨fun b hb => by simp [cupStep] at hb, fun b hb => by simp [cupStep] at hb⟩,
    fun h0 => ⟨.cup p, ?_, trivial⟩, by simp [cupStep, Record.pushExprs_program],
    fun Rf hR' _ => ⟨?_, dCrit_of_none hn hR' ?_⟩⟩
  · show (r.pushExprs _).exprs[0]? = some (.cup p)
    rw [hn, h0]; rfl
  · have a0 := at_new hn hR' (i := 0) (by simp)
    simp only [List.getElem_cons_zero, Nat.add_zero] at a0
    exact ⟨by show r.exprs.length < (r.pushExprs _).exprs.length; rw [hn]; simp,
      not_loose_of_kind a0 trivial⟩
  · intro e he
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at he
    rcases he with rfl | rfl <;> simp [ENode.DiscCritical]

theorem dPGrow_closeStep (i p : ℕ) (rf : Record × BVForm) :
    Record.DPGrow Cat dimE K wk m leg bank rf (closeStep i p rf) := by
  have hn : (rf.1.pushExprs [.close rf.2.map i p, .close rf.2.node i p]).exprs =
      rf.1.exprs ++ [.close rf.2.map i p, .close rf.2.node i p] := Record.pushExprs_exprs _ _
  refine ⟨pushExprs_ext _ _, fun hb => ⟨hb.1, hb.2⟩, by simp [closeStep, Record.pushExprs_program],
    fun _ Rf hR _ hF => ⟨?_, dCrit_of_none hn hR ?_⟩⟩
  · have a0 := at_new hn hR (i := 0) (by simp)
    simp only [List.getElem_cons_zero, Nat.add_zero] at a0
    exact ⟨by show rf.1.exprs.length < (rf.1.pushExprs _).exprs.length; rw [hn]; simp,
      not_loose_close a0 hF.2⟩
  · intro e he
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at he
    rcases he with rfl | rfl <;> simp [ENode.DiscCritical]

theorem dPGrow_scalarStep (c : ℕ) (rf : Record × BVForm) :
    Record.DPGrow Cat dimE K wk m leg bank rf (scalarStep c rf) := by
  have hn : (rf.1.pushExprs [.scalar c rf.2.map, .scalar c rf.2.node]).exprs =
      rf.1.exprs ++ [.scalar c rf.2.map, .scalar c rf.2.node] := Record.pushExprs_exprs _ _
  refine ⟨pushExprs_ext _ _, fun hb => ⟨hb.1, hb.2⟩, by simp [scalarStep, Record.pushExprs_program],
    fun _ Rf hR _ hF => ⟨?_, dCrit_of_none hn hR ?_⟩⟩
  · have a0 := at_new hn hR (i := 0) (by simp)
    simp only [List.getElem_cons_zero, Nat.add_zero] at a0
    exact ⟨by show rf.1.exprs.length < (rf.1.pushExprs _).exprs.length; rw [hn]; simp,
      not_loose_scalar a0 hF.2⟩
  · intro e he
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at he
    rcases he with rfl | rfl <;> simp [ENode.DiscCritical]

theorem dPGrow_scalarsStep : ∀ (cs : List ℕ) (rf : Record × BVForm),
    Record.DPGrow Cat dimE K wk m leg bank rf (scalarsStep cs rf)
  | [], rf => Record.DPGrow.refl rf
  | c :: cs, rf => by
      show Record.DPGrow Cat dimE K wk m leg bank rf (scalarsStep cs (scalarStep c rf))
      exact (dPGrow_scalarStep c rf).trans (dPGrow_scalarsStep cs _)

section Ops

variable {Kt : OpenKit} {letters : List ℕ} {Gen : NVal → Prop} (ops : KitFormOps K Kt letters bank Gen)

/-- **A rotation by one letter across a node of the program** grows the node with its form, when the sides of the
rotations are read. -/
theorem dPGrow_rotStep (hR : RotReadSpec Cat dimE wk m leg ops) {p : ℕ} (rf : Record × BVForm)
    (hp : p < rf.1.program.length) (hk : 1 = (rf.1.program.word p).length)
    (hon : MagicBlocks.OnWord letters (rf.1.program.word p)) :
    Record.DPGrow Cat dimE K wk m leg bank rf (rotStep ops p 1 rf) := by
  have hn : (rf.1.pushExprs (rotateNodes ops rf.1 rf.2 p 1)).exprs = rf.1.exprs ++ rotateNodes ops rf.1 rf.2 p 1 :=
    Record.pushExprs_exprs _ _
  refine ⟨pushExprs_ext _ _, fun hb => rotateForm_banked' rf.1 rf.2 p hon hb, by simp [rotStep, Record.pushExprs_program],
    fun hb Rf hRf hH hF => ⟨?_, ?_⟩⟩
  · have a2 := at_new hn hRf (i := 2) (by simp [rotateNodes])
    have a3 := at_new hn hRf (i := 3) (by simp [rotateNodes])
    simp only [rotateNodes, List.getElem_cons_succ, List.getElem_cons_zero] at a2 a3
    exact ⟨by show rf.1.exprs.length + 3 < (rf.1.pushExprs _).exprs.length; rw [hn]; simp [rotateNodes],
      not_loose_scalar a3 (not_loose_of_kind a2 trivial)⟩
  · intro j hj1 hj2 hlt e he hce
    obtain ⟨i, hi, rfl, hie⟩ := new_mem hn hRf hj1 hj2 he
    simp only [rotateNodes, List.length_cons, List.length_nil] at hi
    have a2 := at_new hn hRf (i := 2) (by simp [rotateNodes])
    simp only [rotateNodes, List.getElem_cons_succ, List.getElem_cons_zero] at a2
    match i, hi, hie with
    | 0, _, hie =>
        simp only [rotateNodes, List.getElem_cons_zero] at hie
        exact absurd (hie ▸ hce) (rotSideNode_not_discCritical _ _ _ _)
    | 1, _, hie =>
        simp only [rotateNodes, List.getElem_cons_succ, List.getElem_cons_zero] at hie
        exact absurd (hie ▸ hce) (rotSideNode_not_discCritical _ _ _ _)
    | 2, _, _ =>
        have hJ := (hlt rf.2.map (by have := hF.1; omega)).1 hF.2
        exact nodeDisc_rotMap hH.run.typed hH.run.exprLinear hH.shape a2 hJ
          (hR rf.1 rf.2 p 1 hp hk hb hon Rf hRf hH)
    | 3, _, hie =>
        simp only [rotateNodes, List.getElem_cons_succ, List.getElem_cons_zero] at hie
        exact absurd (hie ▸ hce) (by simp [ENode.DiscCritical])
    | 4, _, hie =>
        simp only [rotateNodes, List.getElem_cons_succ, List.getElem_cons_zero] at hie
        exact absurd (hie ▸ hce) (by simp [ENode.DiscCritical])

variable (banks : List ℕ) (base₀ : ℕ)

theorem juxtStep_ext (f₁ : BVForm) (rf : Record × BVForm) : rf.1.Extends (juxtStep banks base₀ ops f₁ rf).1 :=
  ⟨⟨[], by simp [juxtStep, Record.pushExprs_program, Record.pushExpr]⟩,
    ⟨_, by simp only [juxtStep, Record.pushExprs_exprs, Record.pushExpr, List.append_assoc]; rfl⟩⟩

theorem juxtStep_program (f₁ : BVForm) (rf : Record × BVForm) :
    (juxtStep banks base₀ ops f₁ rf).1.program = rf.1.program := by
  simp [juxtStep, Record.pushExprs_program, Record.pushExpr]

/-- **The juxtaposition of two nodes with their forms**, by the gathering map. -/
theorem juxtStep_dgrow (f₁ : BVForm) (rf : Record × BVForm) (hb₁ : f₁.Banked bank) (hb₂ : rf.2.Banked bank) :
    rf.1.Extends (juxtStep banks base₀ ops f₁ rf).1 ∧ (juxtStep banks base₀ ops f₁ rf).2.Banked bank ∧
      ∀ Rf, (juxtStep banks base₀ ops f₁ rf).1.Extends Rf → Record.DiscHyps Cat dimE K wk m leg Rf →
        (f₁.map < rf.1.exprs.length ∧ ¬ Record.Loose Rf f₁.map) → PF Rf rf →
        PF Rf (juxtStep banks base₀ ops f₁ rf) ∧ DCrit Cat K leg Rf rf.1 (juxtStep banks base₀ ops f₁ rf).1 := by
  set gR := ops.gatherR f₁.right f₁.left rf.2.right rf.2.left
  set gL := ops.gatherL f₁.right f₁.left rf.2.right rf.2.left
  set new : List ENode := [.fixedMap (ops.gatherTag f₁.right f₁.left rf.2.right rf.2.left) (bankNodes banks base₀ gR gL)
      (bankNodes banks base₀ f₁.right f₁.left ++ bankNodes banks base₀ rf.2.right rf.2.left)] ++
    juxtNodes (rf.1.exprs.length + 1) f₁ rf.2 rf.1.exprs.length (ops.gatherConst f₁.right f₁.left rf.2.right rf.2.left)
  have hn : (juxtStep banks base₀ ops f₁ rf).1.exprs = rf.1.exprs ++ new := by
    simp [juxtStep, Record.pushExprs_exprs, Record.pushExpr, new, gR, gL]
  have hp : (juxtStep banks base₀ ops f₁ rf).1.program = rf.1.program := by
    simp [juxtStep, Record.pushExprs_program, Record.pushExpr]
  have hf : (juxtStep banks base₀ ops f₁ rf).2 = ⟨rf.1.exprs.length + 4, gR, gL, rf.1.exprs.length + 3⟩ := by
    simp [juxtStep, Record.pushExpr, gR, gL]
  refine ⟨⟨⟨[], by simp [hp]⟩, ⟨_, hn⟩⟩, ?_, fun Rf hR hH hF₁ hF₂ => ?_⟩
  · rw [hf]
    exact ⟨ops.gather_bankR _ _ _ _ hb₁.1 hb₁.2 hb₂.1 hb₂.2, ops.gather_bankL _ _ _ _ hb₁.1 hb₁.2 hb₂.1 hb₂.2⟩
  set g := rf.1.exprs.length
  have a0 := at_new hn hR (i := 0) (by simp [new, juxtNodes])
  have a1 := at_new hn hR (i := 1) (by simp [new, juxtNodes])
  have a2 := at_new hn hR (i := 2) (by simp [new, juxtNodes])
  have a3 := at_new hn hR (i := 3) (by simp [new, juxtNodes])
  simp only [new, juxtNodes, List.cons_append, List.nil_append, List.getElem_cons_succ, List.getElem_cons_zero,
    Nat.add_zero] at a0 a1 a2 a3
  have hl : (juxtStep banks base₀ ops f₁ rf).1.exprs.length = g + 5 := by rw [hn]; simp [new, juxtNodes, g]
  refine ⟨by unfold PF; rw [hf, hl]; exact ⟨show g + 3 < g + 5 by omega, not_loose_scalar a3 (not_loose_of_kind a2 trivial)⟩,
    fun j hj1 hj2 hlt e he hce => ?_⟩
  obtain ⟨i, hi, rfl, hie⟩ := new_mem hn hR hj1 hj2 he
  simp only [new, juxtNodes, List.cons_append, List.nil_append, List.length_cons, List.length_nil] at hi
  match i, hi, hie with
  | 0, _, hie => simp only [new, juxtNodes, List.cons_append, List.getElem_cons_zero] at hie
                 subst hie; exact absurd hce (by simp [ENode.DiscCritical])
  | 1, _, hie => simp only [new, juxtNodes, List.cons_append, List.nil_append, List.getElem_cons_succ,
                   List.getElem_cons_zero] at hie
                 subst hie; exact absurd hce (by simp [ENode.DiscCritical])
  | 2, _, _ =>
      have hB₁ := bodied_of_nodeDisc (hlt f₁.map (by have := hF₁.1; omega)) hF₁.2
      have hB₂ := bodied_of_nodeDisc (hlt rf.2.map (by have := hF₂.1; omega)) hF₂.2
      exact nodeDisc_mcomp a2 (by omega) (by omega) (portPos_fixedMap hH.covered a0).1
        (bodied_mtensor a1 (by have := hF₁.1; omega) (by have := hF₂.1; omega) hB₁ hB₂)
  | 3, _, hie => simp only [new, juxtNodes, List.cons_append, List.nil_append, List.getElem_cons_succ,
                   List.getElem_cons_zero] at hie
                 subst hie; exact absurd hce (by simp [ENode.DiscCritical])
  | 4, _, hie => simp only [new, juxtNodes, List.cons_append, List.nil_append, List.getElem_cons_succ,
                   List.getElem_cons_zero] at hie
                 subst hie; exact absurd hce (by simp [ENode.DiscCritical])

/-- A juxtaposition of a node with its form after a step that writes a form. -/
theorem dBGrow_juxt {r₀ : Record} {a : Record × BVForm} (ha : Record.DBGrow Cat dimE K wk m leg bank r₀ a)
    {b : Record × BVForm} (hb : Record.DBGrow Cat dimE K wk m leg bank a.1 b) :
    Record.DBGrow Cat dimE K wk m leg bank r₀ (juxtStep banks base₀ ops a.2 b) := by
  obtain ⟨hJe, hJb, hJ⟩ := juxtStep_dgrow ops banks base₀ a.2 b ha.banked hb.banked
  refine ⟨extends_trans (extends_trans ha.ext hb.ext) hJe, hJb, fun h0 => ?_,
    (juxtStep_program ops banks base₀ a.2 b).trans (hb.prog.trans ha.prog), fun Rf hR hH => ?_⟩
  · obtain ⟨e, he, hf⟩ := ha.zero h0
    exact ⟨e, zero_extend hJe (zero_extend hb.ext he), hf⟩
  have hRb : b.1.Extends Rf := extends_trans hJe hR
  obtain ⟨hFb, hcb⟩ := hb.step Rf hRb hH
  obtain ⟨hFa, hca⟩ := ha.step Rf (extends_trans hb.ext hRb) hH
  obtain ⟨hFj, hcj⟩ := hJ Rf hR hH ⟨by have := hFa.1; have := hb.ext.length_le; omega, hFa.2⟩ hFb
  exact ⟨hFj, dCrit_trans hJe.length_le (dCrit_trans hb.ext.length_le hca hcb) hcj⟩

/-- The juxtaposition with a node with its form written first. -/
theorem dPGrow_juxt {rf : Record × BVForm} {b : Record × BVForm} (hb : Record.DBGrow Cat dimE K wk m leg bank rf.1 b) :
    Record.DPGrow Cat dimE K wk m leg bank rf (juxtStep banks base₀ ops rf.2 b) := by
  refine ⟨extends_trans hb.ext (juxtStep_ext ops banks base₀ rf.2 b), fun hb₁ => (juxtStep_dgrow (Cat := Cat) (dimE := dimE) (wk := wk) (m := m) (leg := leg) ops banks base₀ rf.2 b hb₁ hb.banked).2.1,
    (juxtStep_program ops banks base₀ rf.2 b).trans hb.prog, fun hb₁ Rf hR hH hF => ?_⟩
  obtain ⟨hJe, -, hJ⟩ := juxtStep_dgrow ops banks base₀ rf.2 b hb₁ hb.banked
  have hRb : b.1.Extends Rf := extends_trans hJe hR
  obtain ⟨hFb, hcb⟩ := hb.step Rf hRb hH
  obtain ⟨hFj, hcj⟩ := hJ Rf hR hH ⟨by have := hF.1; have := hb.ext.length_le; omega, hF.2⟩ hFb
  exact ⟨hFj, dCrit_trans hJe.length_le hcb hcj⟩

end Ops

/-! ## The record of `D₀` -/

section Instance

variable {n : ℕ} {Pr : Presentation n n} {Rp : ResiduePalette Pr} {D : FramedProductData Pr Rp}
variable (C : EntranceCodes) (x : Input D) (wt : PublicExteriorSite (seedGraph x) → ℕ)
variable {Kt : OpenKit} {letters : List ℕ} {Gen : NVal → Prop}
  (ops : KitFormOps K Kt letters bank Gen) (B : EntranceBoxData) (banks : List ℕ)
variable {ws : WordProgram} (hR : RotReadSpec Cat dimE wk m leg ops) (hbf : EntranceBoxForms C x wt K Kt bank Gen B)
  (hone : ∀ p < (entranceAt C x wt).program.length, p < ws.length ∧ 1 = (ws.word p).length ∧
    MagicBlocks.OnWord letters (ws.word p))

theorem boxStep_program (Rw Lw : Option ℕ) (tag t : ℕ) (g : List ℕ) (base₀ : ℕ) (r : Record) :
    (boxStep banks base₀ Rw Lw tag t g r).1.program = r.program := by
  simp [boxStep, Record.pushExprs_program]

theorem rotStep_program (p k : ℕ) (rf : Record × BVForm) : (rotStep ops p k rf).1.program = rf.1.program := by
  simp [rotStep, Record.pushExprs_program]

include hR hbf hone

omit hbf in
theorem dPGrow_rotStep_at {p : ℕ} (hp : p < (entranceAt C x wt).program.length) (rf : Record × BVForm)
    (hw : rf.1.program = ws) : Record.DPGrow Cat dimE K wk m leg bank rf (rotStep ops p 1 rf) := by
  obtain ⟨h1, h2, h3⟩ := hone p hp
  exact dPGrow_rotStep ops hR rf (by rw [hw]; exact h1) (by rw [hw]; exact h2) (by rw [hw]; exact h3)

theorem dBGrow_sectorStep (v : PublicExteriorSite (seedGraph x)) (k : ℕ) {r : Record} (hr : r.program = ws) :
    Record.DBGrow Cat dimE K wk m leg bank r
      (sectorStep C x wt ops B banks (shoreSide v) (wt v) (halfDegree x v) (siteOffset x v) k r) := by
  have hs := site_lt' C x wt v
  have hm1 := halfDegree_pos x v
  set mm := halfDegree x v with hm
  set o := siteOffset x v with ho
  unfold nodesPerSite at hs
  unfold sectorStep
  split_ifs with h1 h0 h2
  · exact dBGrow_boxStep banks _ (hbf.wbox v).1 (hbf.wbox v).2.1 _ _ _ r
  · exact dBGrow_cupStep _ r
  · obtain ⟨bR, bL, -, -⟩ := hbf.split v (k + 1) (by omega) (by omega)
    exact (dBGrow_boxStep (Cat := Cat) (dimE := dimE) (wk := wk) (m := m) (leg := leg) banks (bankBase C x wt)
      bR bL (B.sTag (shoreSide v) mm (k + 1)) (C.split (shoreSide v) (k + 1)) [o + k + 1, keepDual mm o k, o + mm + k]
      r).then (dPGrow_rotStep_at C x wt ops hR hone (p := o + mm + (k + 1)) (by omega) _
        (by rw [boxStep_program]; exact hr))
  · obtain ⟨bR, bL, -, -⟩ := hbf.split v mm (by omega) le_rfl
    obtain ⟨wR, wL, -, -⟩ := hbf.wbox v
    have ha := (dBGrow_boxStep (Cat := Cat) (dimE := dimE) (wk := wk) (m := m) (leg := leg) banks (bankBase C x wt)
      bR bL (B.sTag (shoreSide v) mm mm) (C.split (shoreSide v) mm) [o + mm, keepDual mm o k, o + 2 * mm - 1] r).then
      (dPGrow_rotStep_at C x wt ops hR hone (p := o + 2 * mm) (by omega) _ (by rw [boxStep_program]; exact hr))
    have hb := dBGrow_boxStep (Cat := Cat) (dimE := dimE) (K := K) (wk := wk) (m := m) (leg := leg) banks (bankBase C x wt)
      wR wL (B.wTag (wt v)) (C.wbox (wt v)) [o + 2 * mm, o] (rotStep ops (o + 2 * mm) 1 (boxStep banks (bankBase C x wt)
        (B.sR (shoreSide v) mm mm) (B.sL (shoreSide v) mm mm) (B.sTag (shoreSide v) mm mm) (C.split (shoreSide v) mm)
        [o + mm, keepDual mm o k, o + 2 * mm - 1] r)).1
    exact (dBGrow_juxt ops banks (bankBase C x wt) ha hb).then (dPGrow_closeStep _ _ _)

theorem dBGrow_dartStep (d : Fin (board D x).dartCount) {r : Record} (hr : r.program = ws) :
    Record.DBGrow Cat dimE K wk m leg bank r (dartStep C x wt ops B banks d r) :=
  dBGrow_sectorStep C x wt ops B banks hR hbf hone (dartSite x d) (sectorIndex x d) hr

theorem dBGrow_pairStep (dR dL : Fin (board D x).dartCount) (hRc : icol x dR = false) (hLc : icol x dL = false)
    {r : Record} (hr : r.program = ws) :
    Record.DBGrow Cat dimE K wk m leg bank r (pairStep C x wt ops B banks dR dL r) := by
  unfold Section14Record.pairStep
  dsimp only
  have qR := dartKeepDual_lt' C x wt dR hRc
  have qL := dartKeepDual_lt' C x wt dL hLc
  have hb₀ := dBGrow_boxStep (Cat := Cat) (dimE := dimE) (K := K) (wk := wk) (m := m) (leg := leg) banks (bankBase C x wt)
    hbf.edge.1 hbf.edge.2.1 B.eTag C.edgeBox [dartKeep x dR, dartKeep x dL] r
  have he := hb₀.then (dPGrow_rotStep_at C x wt ops hR hone qR _ (by rw [hb₀.prog]; exact hr))
  have hsR := dBGrow_dartStep C x wt ops B banks hR hbf hone dR (r := (rotStep ops (dartKeepDual x dR) 1
    (boxStep banks (bankBase C x wt) B.eR B.eL B.eTag C.edgeBox [dartKeep x dR, dartKeep x dL] r)).1)
    (by rw [he.prog]; exact hr)
  have hc₁ := (dBGrow_juxt ops banks (bankBase C x wt) he hsR).then (dPGrow_closeStep 1 (dartKeep x dR) _)
  have hr₁ := hc₁.then (dPGrow_rotStep_at C x wt ops hR hone qL _ (by rw [hc₁.prog]; exact hr))
  have hsL := dBGrow_dartStep C x wt ops B banks hR hbf hone dL (by rw [hr₁.prog]; exact hr)
  exact (dBGrow_juxt ops banks (bankBase C x wt) hr₁ hsL).then (dPGrow_closeStep _ _ _)

theorem dPGrow_pairsRest : ∀ (l : List (Fin (board D x).dartCount)), (∀ d ∈ l, icol x d = false) →
    ∀ (rf : Record × BVForm), rf.1.program = ws →
      Record.DPGrow Cat dimE K wk m leg bank rf (pairsRest C x wt ops B banks l rf)
  | dR :: dL :: l, hl, rf, hr => by
      show Record.DPGrow Cat dimE K wk m leg bank rf (pairsRest C x wt ops B banks l
        (juxtStep banks (bankBase C x wt) ops rf.2 (pairStep C x wt ops B banks dR dL rf.1)))
      have h1 := dPGrow_juxt (Cat := Cat) (dimE := dimE) (wk := wk) (m := m) (leg := leg) ops banks (bankBase C x wt)
        (rf := rf) (dBGrow_pairStep C x wt ops B banks hR hbf hone dR dL (hl dR (by simp)) (hl dL (by simp)) hr)
      exact h1.trans (dPGrow_pairsRest l (fun d hd => hl d (by simp [hd])) _ (by rw [h1.prog]; exact hr))
  | [], _, rf, _ => by simp only [pairsRest]; exact Record.DPGrow.refl rf
  | [_], _, rf, _ => by simp only [pairsRest]; exact Record.DPGrow.refl rf

theorem dBGrow_faceStep (d : Fin (board D x).dartCount) (hd : icol x d = false) {r : Record} (hr : r.program = ws) :
    Record.DBGrow Cat dimE K wk m leg bank r (faceStep C x wt ops B banks d r) := by
  have hcol : ∀ e ∈ (faceWalk x d).reverse, icol x e = false :=
    fun e he => icol_faceWalk x d hd e (List.mem_reverse.mp he)
  unfold faceStep
  split
  next dR dL l heq =>
    rw [heq] at hcol
    have hp := dBGrow_pairStep C x wt ops B banks hR hbf hone dR dL (hcol dR (by simp)) (hcol dL (by simp)) hr
    exact hp.then (dPGrow_pairsRest C x wt ops B banks hR hbf hone l (fun e he => hcol e (by simp [he])) _
      (by rw [hp.prog]; exact hr))
  next => exact dBGrow_boxStep banks _ (fun b hb => by simp at hb) (fun b hb => by simp at hb) _ _ _ r

/-- **The faces of `D₀` with their forms**: the stored forms are banked with maps that are not loose, the new
critical nodes are checked, and the first node is not loose. -/
theorem facesStep_discs : ∀ (first : Bool) (ds : List (Fin (board D x).dartCount)) (r : Record),
    (∀ d ∈ ds, icol x d = false) → r.program = ws →
    r.Extends (facesStep C x wt ops B banks first ds r).1 ∧
      (∀ f ∈ (facesStep C x wt ops B banks first ds r).2.2, f.Banked bank) ∧
      (r.exprs = [] → ds ≠ [] → ∃ e, (facesStep C x wt ops B banks first ds r).1.exprs[0]? = some e ∧ ENode.Firm e) ∧
      ∀ Rf, (facesStep C x wt ops B banks first ds r).1.Extends Rf → Record.DiscHyps Cat dimE K wk m leg Rf →
        DCrit Cat K leg Rf r (facesStep C x wt ops B banks first ds r).1 ∧
        ∀ f ∈ (facesStep C x wt ops B banks first ds r).2.2,
          f.map < (facesStep C x wt ops B banks first ds r).1.exprs.length ∧ ¬ Record.Loose Rf f.map
  | _, [], r, _, _ => ⟨extends_refl r, fun f hf => by simp [facesStep] at hf, fun _ h => absurd rfl h,
      fun _ _ _ => ⟨fun j h1 h2 => absurd h2 (by simp [facesStep]; omega), fun f hf => by simp [facesStep] at hf⟩⟩
  | first, d :: ds, r, hds, hr => by
      have hF : Record.DBGrow Cat dimE K wk m leg bank r (if first then scalarsStep (entranceScalars C x wt)
          (faceStep C x wt ops B banks d r) else faceStep C x wt ops B banks d r) := by
        split
        · exact (dBGrow_faceStep C x wt ops B banks hR hbf hone d (hds d (by simp)) hr).then
            (dPGrow_scalarsStep _ _)
        · exact dBGrow_faceStep C x wt ops B banks hR hbf hone d (hds d (by simp)) hr
      set rf := if first then scalarsStep (entranceScalars C x wt) (faceStep C x wt ops B banks d r)
        else faceStep C x wt ops B banks d r
      obtain ⟨he, hbk, -, hst⟩ := facesStep_discs false ds rf.1 (fun d' hd' => hds d' (by simp [hd']))
        (by rw [hF.prog]; exact hr)
      have e1 : (facesStep C x wt ops B banks first (d :: ds) r).1 = (facesStep C x wt ops B banks false ds rf.1).1 := rfl
      have e2 : (facesStep C x wt ops B banks first (d :: ds) r).2.2 =
          rf.2 :: (facesStep C x wt ops B banks false ds rf.1).2.2 := rfl
      rw [e1, e2]
      refine ⟨extends_trans hF.ext he, fun f hf => ?_, fun h0 _ => ?_, fun Rf hR' hH => ?_⟩
      · rcases List.mem_cons.mp hf with rfl | hf
        · exact hF.banked
        · exact hbk f hf
      · obtain ⟨e, he0, hfe⟩ := hF.zero h0
        exact ⟨e, zero_extend he he0, hfe⟩
      · obtain ⟨hPF, hc₁⟩ := hF.step Rf (extends_trans he hR') hH
        obtain ⟨hc, hfs⟩ := hst Rf hR' hH
        refine ⟨dCrit_trans he.length_le hc₁ hc, fun f hf => ?_⟩
        rcases List.mem_cons.mp hf with rfl | hf
        · exact ⟨by have := hPF.1; have := he.length_le; omega, hPF.2⟩
        · exact hfs f hf

end Instance

section Entrance

variable {n : ℕ} {Pr : Presentation n n} {Rp : ResiduePalette Pr} {D : FramedProductData Pr Rp}
variable (C : EntranceCodes) (x : Input D) (wt : PublicExteriorSite (seedGraph x) → ℕ)
variable {Kt : OpenKit} {letters : List ℕ} {Gen : NVal → Prop}
  (ops : KitFormOps K Kt letters bank Gen) (B : EntranceBoxData) (banks : List ℕ)

/-- **The nodes of the program of `D₀` have strings of one letter on the listed letters**, when the program of the
record of `D₀` with forms is on the listed letters. -/
theorem entrance_hone
    (hon : ∀ p < (entranceWithForms C x wt ops B banks).program.length,
      MagicBlocks.OnWord letters ((entranceWithForms C x wt ops B banks).program.word p)) :
    ∀ p < (entranceAt C x wt).program.length, p < (entranceBase C x wt K banks).program.length ∧
      1 = ((entranceBase C x wt K banks).program.word p).length ∧
      MagicBlocks.OnWord letters ((entranceBase C x wt K banks).program.word p) := by
  have hEp : (entranceWithForms C x wt ops B banks).program = (entranceBase C x wt K banks).program := by
    rw [entranceWithForms_program C x wt K ops B banks]; rfl
  have hP : ProgramOfLeaves (entranceBase C x wt K banks).program := by
    have h := entranceWithForms_programOfLeaves C x wt K ops B banks
    rw [hEp] at h
    exact h
  intro p hp
  have hl : p < (entranceBase C x wt K banks).program.length := by
    simp only [entranceBase, List.length_append]; omega
  refine ⟨hl, (length_word_of_leaves _ hP p hl).symm, ?_⟩
  have := hon p (by rw [hEp]; exact hl)
  rwa [hEp] at this

/-- **The record of `D₀` with forms has its nodes checked, and its stored forms are banked with maps that are not
loose**, read in every final record that extends it, when the sides of the rotations are read. -/
theorem entranceWithForms_discs (hR : RotReadSpec Cat dimE wk m leg ops) (hbf : EntranceBoxForms C x wt K Kt bank Gen B)
    (hon : ∀ p < (entranceWithForms C x wt ops B banks).program.length,
      MagicBlocks.OnWord letters ((entranceWithForms C x wt ops B banks).program.word p)) :
    Record.Through (Record.DiscOK Cat dimE K wk m leg) (entranceWithForms C x wt ops B banks) ∧
      Record.FormsFirm Cat dimE K wk m leg bank (entranceWithForms C x wt ops B banks) := by
  have hone := entrance_hone C x wt ops B banks hon
  set base := entranceBase C x wt K banks
  obtain ⟨hext, hbk, hz, hst⟩ := facesStep_discs C x wt ops B banks hR hbf hone true (faceStarts x) base
    (fun d hd => by
      simp only [faceStarts, List.mem_filter, decide_eq_true_eq] at hd
      exact hd.2.1) rfl
  set E := entranceWithForms C x wt ops B banks
  have hEe : E.exprs = (facesStep C x wt ops B banks true (faceStarts x) base).1.exprs := rfl
  have hEp : E.program = (facesStep C x wt ops B banks true (faceStarts x) base).1.program := rfl
  have hEf : E.forms = (facesStep C x wt ops B banks true (faceStarts x) base).2.2 := rfl
  have hE' : ∀ Rf, E.Extends Rf → (facesStep C x wt ops B banks true (faceStarts x) base).1.Extends Rf := by
    intro Rf hR'
    obtain ⟨⟨mm, hmm⟩, ⟨nw, hnw⟩⟩ := hR'
    exact ⟨⟨mm, by rw [hmm, hEp]⟩, ⟨nw, by rw [hnw, hEe]⟩⟩
  have hb0 : base.exprs = [] := rfl
  refine ⟨fun Rf hRf => ?_, fun fm hfm => ⟨hbk fm (hEf ▸ hfm), fun R hR' hH => ?_⟩, fun R hR' hH => ?_⟩
  · intro j hj hH
    obtain ⟨hc, -⟩ := hst Rf (hE' Rf hRf) hH
    have main : ∀ j, j < E.exprs.length → Record.NodeDisc Cat leg K Rf j := by
      intro j
      induction j using Nat.strong_induction_on with
      | _ j ih =>
        intro hj
        have hlt : ∀ i, i < j → Record.NodeDisc Cat leg K Rf i := fun i hi => ih i hi (by omega)
        obtain ⟨e, he⟩ : ∃ e, Rf.exprs[j]? = some e :=
          ⟨_, (extends_getElem? hRf hj).trans (List.getElem?_eq_getElem hj)⟩
        by_cases hce : ENode.DiscCritical e
        · exact hc j (by rw [hb0]; simp) (by rw [← hEe]; exact hj) hlt e he hce
        · exact nodeDisc_of_not_critical hH.run.typed hH.covered hH.shape.noBend he hce hlt
    exact main j hj
  · exact ((hst R (hE' R hR') hH).2 fm (hEf ▸ hfm)).2
  · obtain ⟨d₀, ds, hS⟩ := faceStarts_cons x
    obtain ⟨e, he, hfe⟩ := hz hb0 (by rw [hS]; simp)
    have he' : E.exprs[0]? = some e := by rw [hEe]; exact he
    exact not_loose_of_kind (zero_extend hR' he') hfe

end Entrance

end SymPlGH.Paper.Section14Composite
