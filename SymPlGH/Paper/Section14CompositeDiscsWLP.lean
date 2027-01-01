module

public import SymPlGH.Paper.Section14CompositeDiscsStagesRot
public import SymPlGH.Paper.Section14CompositeSourcesWLP
public import SymPlGH.Paper.Section14RecordMoveWLPInvProgOn
public import SymPlGH.Paper.Section14RecordMoveWLPEmissionLegs
public import SymPlGH.Paper.Section14RecordRotSidesStageWLP

/-!
# The discs along the steps of the unshaded doubled leaf (Lemma 14.11; Section 14.10, Lemma 14.43)

The content of the face beyond an unshaded doubled leaf is written by steps on a record with a form that is not yet
stored: rotations of the node of the form (`wlpRotStep`), the emission (`emitStep`), the juxtaposition with the
gathering map (`wlpJuxtStep`) and the closing along `U` (`wlpCloseStep`). Read in a final record `Rf`, such a step
**grows** the record with its form (`Record.FDGrow`): it extends the record, keeps the program referring backwards on
words of the listed letters and the form banked, and, when the map of the form is an earlier node and the map and the
node of the form are not loose (`FDF`), so are those of the new form, and the new critical nodes are checked.

The rotation finds the disc of its map since the map of the form is not loose and the sides of the rotations of
banked forms are read (`RotReadSpec`); it turns across the node written for the dual of the string of its items, of
the length of that string. The emission writes two critical nodes: the composite of the gathering map of the other
wire alone beside the cup (or of the cup alone) with the tensor product of the identity of a wire and the map of the
form, whose first node has a part in its port and whose second node has discs and legs; and the bent map applied to
the base vector, a local tensor. The juxtaposition writes
the composite of the gathering map, a local tensor, with the tensor product of the two maps.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Composite

open SymPlGH.Record.Direct SymPlGH.TwoSorted SymPlGH SymPlGH.NativeOwner SymPlGH.Decision.Even.Open
open SymPlGH.Paper.Section14Record

section Defs

variable {P : PlusData} (Cat : PlusCatalogue P) (dimE : ℕ → ℕ) (K : RecordKit) (wk : ℕ → Word) (m : ℕ)
  (leg : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature) (letters : List ℕ) (bank : Bool → ℕ → Prop)

/-- **The map of a form is an earlier node, and its map and its node are not loose**, read in `Rf`. -/
def FDF (Rf s : Record) (f : BVForm) : Prop :=
  f.map < s.exprs.length ∧ ¬ Record.Loose Rf f.map ∧ ¬ Record.Loose Rf f.node

/-- **A step grows a record with a form**, read in every final record. -/
structure Record.FDGrow (x x' : Record × BVForm) : Prop where
  ext : x.1.Extends x'.1
  good : ProgGood letters x.1.program → x.2.Banked bank → ProgGood letters x'.1.program ∧ x'.2.Banked bank
  step : ProgGood letters x.1.program → x.2.Banked bank → ∀ Rf, x'.1.Extends Rf →
    Record.DiscHyps Cat dimE K wk m leg Rf → FDF Rf x.1 x.2 → FDF Rf x'.1 x'.2 ∧ DCrit Cat K leg Rf x.1 x'.1

end Defs

variable {P : PlusData} {Cat : PlusCatalogue P} {dimE : ℕ → ℕ} {K : RecordKit} {wk : ℕ → Word} {m : ℕ}
  {leg : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature} {letters : List ℕ} {bank : Bool → ℕ → Prop}

theorem FDF.mono {Rf s s' : Record} {f : BVForm} (h : FDF Rf s f) (hl : s.exprs.length ≤ s'.exprs.length) :
    FDF Rf s' f :=
  ⟨by have := h.1; omega, h.2⟩

theorem Record.FDGrow.refl (x : Record × BVForm) : Record.FDGrow Cat dimE K wk m leg letters bank x x :=
  ⟨extends_refl x.1, fun hg hb => ⟨hg, hb⟩, fun _ _ _ _ _ h => ⟨h, fun _ h1 h2 => absurd h2 (by omega)⟩⟩

theorem Record.FDGrow.trans {x x' x'' : Record × BVForm} (h : Record.FDGrow Cat dimE K wk m leg letters bank x x')
    (h' : Record.FDGrow Cat dimE K wk m leg letters bank x' x'') :
    Record.FDGrow Cat dimE K wk m leg letters bank x x'' := by
  refine ⟨extends_trans h.ext h'.ext, fun hg hb => h'.good (h.good hg hb).1 (h.good hg hb).2,
    fun hg hb Rf hR hH hF => ?_⟩
  obtain ⟨hF', hc⟩ := h.step hg hb Rf (extends_trans h'.ext hR) hH hF
  obtain ⟨hF'', hc'⟩ := h'.step (h.good hg hb).1 (h.good hg hb).2 Rf hR hH hF'
  refine ⟨hF'', fun j hj1 hj2 hlt e he hce => ?_⟩
  by_cases hj : j < x'.1.exprs.length
  · exact hc j hj1 hj hlt e he hce
  · exact hc' j (by omega) hj2 hlt e he hce

/-- A step that keeps the expressions, the program and the form. -/
theorem Record.FDGrow.of_same {s s' : Record} (f : BVForm) (hp : s'.program = s.program) (he : s'.exprs = s.exprs) :
    Record.FDGrow Cat dimE K wk m leg letters bank (s, f) (s', f) := by
  refine ⟨⟨⟨[], by simp [hp]⟩, ⟨[], by simp [he]⟩⟩, fun hg hb => ⟨by simpa [hp] using hg, hb⟩,
    fun _ _ Rf _ _ hF => ⟨hF.mono (by simp [he]), fun j h1 h2 => by dsimp only at h1 h2; rw [he] at h2; omega⟩⟩

/-- **A map with discs and legs**: the map of a form that is an earlier node and not loose. -/
theorem bodied_of_fdf {Rf s : Record} {f : BVForm} {j : ℕ} (hF : FDF Rf s f) (hj : s.exprs.length ≤ j)
    (hlt : ∀ i, i < j → Record.NodeDisc Cat leg K Rf i) : Record.Bodied Cat leg K Rf f.map :=
  bodied_of_nodeDisc (hlt f.map (by have := hF.1; omega)) hF.2.1

/-! ## The rotation -/

section Rot

variable {Kt : OpenKit} {Gen : NVal → Prop} (ops : KitFormOps K Kt letters bank Gen)

/-- **The rotation of the node of a form by the letters of items grows the record with its form**, when the items
are nodes of the program and the sides of the rotations of banked forms are read. -/
theorem fdGrow_wlpRotStep (hR : RotReadSpec Cat dimE wk m leg ops) (s : Record) (fm : BVForm)
    (l : List (ℕ × Bool)) (hl : ∀ x ∈ l, x.1 < s.program.length) :
    Record.FDGrow Cat dimE K wk m leg letters bank (s, fm) (wlpRotStep ops s fm l) := by
  cases l with
  | nil => exact Record.FDGrow.refl _
  | cons y l =>
  set s' : Record := { s with program := (wlpDualNode s.program (y :: l)).2 } with hs'
  set p := (wlpDualNode s.program (y :: l)).1 with hp
  set k := (itemsString s.program (y :: l)).length with hk
  have hdef : wlpRotStep ops s fm (y :: l) = (s'.pushExprs (rotateNodes ops s' fm p k), rotateForm ops s' fm p) := rfl
  rw [hdef]
  obtain ⟨mo, hmo⟩ := wlpDualNode_ext s.program (y :: l)
  have hn : (s'.pushExprs (rotateNodes ops s' fm p k)).exprs = s.exprs ++ rotateNodes ops s' fm p k :=
    Record.pushExprs_exprs _ _
  have hl5 : (s'.pushExprs (rotateNodes ops s' fm p k)).exprs.length = s.exprs.length + 5 := by
    rw [hn]; simp [rotateNodes]
  have hl' : ∀ x ∈ wlpDualPairs (y :: l), x.1 < s.program.length := fun x hx => by
    simp only [wlpDualPairs, List.mem_map, List.mem_reverse] at hx
    obtain ⟨z, hz, rfl⟩ := hx
    exact hl z hz
  -- the facts of the program on a program that refers backwards on words of the listed letters
  have facts : ProgGood letters s.program → ProgGood letters s'.program ∧ p < s'.program.length ∧
      k = (s'.program.word p).length ∧ MagicBlocks.OnWord letters (s'.program.word p) := by
    intro hg
    obtain ⟨hB', -, hplt⟩ := wlpDualNode_spec hg.1 (y :: l) (by simp) hl
    have hP : ProgAll (MagicBlocks.OnWord letters) s'.program := progAll_onWord_pushAll hg.1 hg.2 _ hl'
    have hw := wlpDualNode_word hg.1 (y :: l) (by simp) hl
    refine ⟨⟨hB', hP⟩, hplt, ?_, hP p hplt⟩
    show k = ((wlpDualNode s.program (y :: l)).2.word (wlpDualNode s.program (y :: l)).1).length
    rw [hw, length_dualWord']
  refine ⟨⟨⟨mo, by rw [Record.pushExprs_program]; exact hmo⟩, ⟨_, hn⟩⟩, fun hg hb => ?_, fun hg hb Rf hRf hH hF => ?_⟩
  · obtain ⟨hg', -, -, hon⟩ := facts hg
    exact ⟨by rw [Record.pushExprs_program]; exact hg', rotateForm_banked' s' fm p hon hb⟩
  obtain ⟨-, hplt, hkw, hon⟩ := facts hg
  dsimp only at hF hRf ⊢
  have a2 := at_new hn hRf (i := 2) (by simp [rotateNodes])
  have a3 := at_new hn hRf (i := 3) (by simp [rotateNodes])
  have a4 := at_new hn hRf (i := 4) (by simp [rotateNodes])
  simp only [rotateNodes, List.getElem_cons_succ, List.getElem_cons_zero] at a2 a3 a4
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · show s.exprs.length + 3 < _
    rw [hl5]; omega
  · exact not_loose_scalar a3 (not_loose_of_kind a2 trivial)
  · exact not_loose_of_kind a4 trivial
  · intro j hj1 hj2 hlt e he hce
    obtain ⟨i, hi, rfl, hie⟩ := new_mem hn hRf hj1 hj2 he
    simp only [rotateNodes, List.length_cons, List.length_nil] at hi
    match i, hi, hie with
    | 0, _, hie =>
        simp only [rotateNodes, List.getElem_cons_zero] at hie
        exact absurd (hie ▸ hce) (rotSideNode_not_discCritical _ _ _ _)
    | 1, _, hie =>
        simp only [rotateNodes, List.getElem_cons_succ, List.getElem_cons_zero] at hie
        exact absurd (hie ▸ hce) (rotSideNode_not_discCritical _ _ _ _)
    | 2, _, _ =>
        have hJ := (hlt fm.map (by have := hF.1; omega)).1 hF.2.1
        exact nodeDisc_rotMap hH.run.typed hH.run.exprLinear hH.shape a2 hJ
          (hR s' fm p k hplt hkw hb hon Rf hRf hH)
    | 3, _, hie =>
        simp only [rotateNodes, List.getElem_cons_succ, List.getElem_cons_zero] at hie
        exact absurd (hie ▸ hce) (by simp [ENode.DiscCritical])
    | 4, _, hie =>
        simp only [rotateNodes, List.getElem_cons_succ, List.getElem_cons_zero] at hie
        exact absurd (hie ▸ hce) (by simp [ENode.DiscCritical])

end Rot

/-! ## The closing -/

/-- **A closing of the node of a form grows the record with its form**, on a record with the same expressions whose
program extends the program and keeps it good. -/
theorem fdGrow_closePush {s s₀ : Record} (fm : BVForm) (pos q : ℕ) (hp : ∃ more, s₀.program = s.program ++ more)
    (he : s₀.exprs = s.exprs) (hg : ProgGood letters s.program → ProgGood letters s₀.program) :
    Record.FDGrow Cat dimE K wk m leg letters bank (s, fm)
      (s₀.pushExprs [.close fm.map pos q, .close fm.node pos q],
        ⟨s₀.exprs.length + 1, fm.right, fm.left, s₀.exprs.length⟩) := by
  obtain ⟨more, hmore⟩ := hp
  have hn : (s₀.pushExprs [.close fm.map pos q, .close fm.node pos q]).exprs =
      s.exprs ++ [.close fm.map pos q, .close fm.node pos q] := by rw [Record.pushExprs_exprs, he]
  refine ⟨⟨⟨more, by rw [Record.pushExprs_program]; exact hmore⟩, ⟨_, hn⟩⟩,
    fun h hb => ⟨by rw [Record.pushExprs_program]; exact hg h, hb⟩, fun _ _ Rf hRf _ hF => ⟨?_, ?_⟩⟩
  · have a0 := at_new hn hRf (i := 0) (by simp)
    have a1 := at_new hn hRf (i := 1) (by simp)
    simp only [List.getElem_cons_zero, List.getElem_cons_succ, Nat.add_zero] at a0 a1
    refine ⟨?_, ?_, ?_⟩
    · show s₀.exprs.length < _
      rw [hn, he]; simp
    · rw [he]; exact not_loose_close a0 hF.2.1
    · rw [he]; exact not_loose_close a1 hF.2.2
  · exact dCrit_of_none hn hRf fun e he' => by
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at he'
      rcases he' with rfl | rfl <;> simp [ENode.DiscCritical]

/-- **The closing of the node of a form along `U` grows the record with its form.** -/
theorem fdGrow_wlpCloseStep (s : Record) (fm : BVForm) (pos : ℕ) (U : Option (ℕ × ℕ × Bool))
    (hU : ∀ k p inv, U = some (k, p, inv) → p < s.program.length) :
    Record.FDGrow Cat dimE K wk m leg letters bank (s, fm) (wlpCloseStep s fm pos U) := by
  rcases U with _ | ⟨k, p, inv⟩
  · exact Record.FDGrow.refl _
  have hp := hU k p inv rfl
  cases inv
  · exact fdGrow_closePush (s₀ := ({ s with program := s.program ++ [.dual p] } : Record)) fm pos s.program.length
      ⟨_, rfl⟩ rfl fun hg => ⟨backwardS_snoc hg.1 (fun _ _ e => by cases e) (fun a e => by cases e; exact hp),
        hg.2.snoc (by
          have e : (WordNode.dual p).read s.program.word = WordNode.dualWord (s.program.word p) := rfl
          rw [e]; exact Section14Record.onWord_dualWord (hg.2 p hp))⟩
  · exact fdGrow_closePush (s₀ := s) fm pos p ⟨[], by simp⟩ rfl id

/-! ## The juxtaposition -/

section Juxt

variable {Kt : OpenKit} {Gen : NVal → Prop} (ops : KitFormOps K Kt letters bank Gen)
  (hbl : ∀ σ b, bank σ b → (K.wire b).1 ∈ letters)

include hbl in
/-- **The juxtaposition of the nodes of two forms grows the record**: the gathering map, a local tensor, is composed
with the tensor product of the two maps, which have discs and legs. -/
theorem wlpJuxtStep_fdGrow (s : Record) (f₁ f₂ : BVForm) :
    s.Extends (wlpJuxtStep ops s f₁ f₂).1 ∧
      (ProgGood letters s.program → f₁.Banked bank → f₂.Banked bank →
        ProgGood letters (wlpJuxtStep ops s f₁ f₂).1.program ∧ (wlpJuxtStep ops s f₁ f₂).2.Banked bank) ∧
      ∀ Rf, (wlpJuxtStep ops s f₁ f₂).1.Extends Rf → Record.DiscHyps Cat dimE K wk m leg Rf → FDF Rf s f₁ →
        FDF Rf s f₂ → FDF Rf (wlpJuxtStep ops s f₁ f₂).1 (wlpJuxtStep ops s f₁ f₂).2 ∧
          DCrit Cat K leg Rf s (wlpJuxtStep ops s f₁ f₂).1 := by
  set R := ops.gatherR f₁.right f₁.left f₂.right f₂.left
  set L := ops.gatherL f₁.right f₁.left f₂.right f₂.left
  set src := wlpOptWires R L
  set tgt := wlpOptWires f₁.right f₁.left ++ wlpOptWires f₂.right f₂.left
  set g := s.exprs.length
  set NL : List ENode := [.fixedMap (ops.gatherTag f₁.right f₁.left f₂.right f₂.left)
      ((List.range src.length).map (s.program.length + ·))
      ((List.range tgt.length).map (s.program.length + src.length + ·))] ++
    juxtNodes (g + 1) f₁ f₂ g (ops.gatherConst f₁.right f₁.left f₂.right f₂.left) with hNL
  have hdef : wlpJuxtStep ops s f₁ f₂ =
      (({ s with program := s.program ++ wlpWireNodes K (src ++ tgt) } : Record).pushExprs NL, ⟨g + 4, R, L, g + 3⟩) :=
    rfl
  rw [hdef]
  have hn : (({ s with program := s.program ++ wlpWireNodes K (src ++ tgt) } : Record).pushExprs NL).exprs =
      s.exprs ++ NL := Record.pushExprs_exprs _ _
  have hl5 : (({ s with program := s.program ++ wlpWireNodes K (src ++ tgt) } : Record).pushExprs NL).exprs.length =
      g + 5 := by rw [hn]; simp [hNL, juxtNodes, g]
  refine ⟨⟨⟨_, by rw [Record.pushExprs_program]⟩, ⟨_, hn⟩⟩, fun hg h₁ h₂ => ?_, fun Rf hRf hH hF₁ hF₂ => ?_⟩
  · have gR := ops.gather_bankR f₁.right f₁.left f₂.right f₂.left h₁.1 h₁.2 h₂.1 h₂.2
    have gL := ops.gather_bankL f₁.right f₁.left f₂.right f₂.left h₁.1 h₁.2 h₂.1 h₂.2
    have hO : ∀ {R' L' : Option ℕ}, OptBank bank true R' → OptBank bank false L' →
        ∀ b ∈ wlpOptWires R' L', (K.wire b).1 ∈ letters := by
      intro R' L' hR' hL' b hb
      simp only [wlpOptWires, List.mem_append, Option.mem_toList] at hb
      rcases hb with hb | hb
      · exact hbl true b (hR' b hb)
      · exact hbl false b (hL' b hb)
    have hW : ∀ b ∈ src ++ tgt, (K.wire b).1 ∈ letters := by
      intro b hb
      simp only [src, tgt, List.mem_append] at hb
      rcases hb with hb | hb | hb
      · exact hO gR gL b hb
      · exact hO h₁.1 h₁.2 b hb
      · exact hO h₂.1 h₂.2 b hb
    refine ⟨⟨?_, ?_⟩, gR, gL⟩
    · rw [Record.pushExprs_program]
      exact backward_append_letters hg.1 _ fun n hn => by
        simp only [wlpWireNodes, List.mem_map] at hn
        obtain ⟨b, -, rfl⟩ := hn
        exact ⟨_, _, rfl⟩
    · rw [Record.pushExprs_program]
      exact progAll_wlpWireNodes hg.2 _ hW
  dsimp only at hRf hF₁ hF₂ ⊢
  have a0 := at_new hn hRf (i := 0) (by simp [hNL, juxtNodes])
  have a1 := at_new hn hRf (i := 1) (by simp [hNL, juxtNodes])
  have a2 := at_new hn hRf (i := 2) (by simp [hNL, juxtNodes])
  have a3 := at_new hn hRf (i := 3) (by simp [hNL, juxtNodes])
  have a4 := at_new hn hRf (i := 4) (by simp [hNL, juxtNodes])
  simp only [hNL, juxtNodes, List.cons_append, List.nil_append, List.getElem_cons_succ,
    List.getElem_cons_zero, Nat.add_zero] at a0 a1 a2 a3 a4
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · show g + 3 < _
    rw [hl5]; omega
  · exact not_loose_scalar a3 (not_loose_of_kind a2 trivial)
  · exact not_loose_juxt a4 hF₁.2.2 hF₂.2.2
  · intro j hj1 hj2 hlt e he hce
    obtain ⟨i, hi, rfl, hie⟩ := new_mem hn hRf hj1 hj2 he
    have hi5 : i < 5 := by simpa [hNL, juxtNodes] using hi
    have hie' := hie ▸ hce
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4) with rfl | rfl | rfl | rfl | rfl
    · simp [hNL, juxtNodes, ENode.DiscCritical] at hie'
    · simp [hNL, juxtNodes, ENode.DiscCritical] at hie'
    · have hb₁ := bodied_of_fdf hF₁ (j := g + 1) (by omega) (fun i hi => hlt i (by omega))
      have hb₂ := bodied_of_fdf hF₂ (j := g + 1) (by omega) (fun i hi => hlt i (by omega))
      have hm := bodied_mtensor a1 (by have := hF₁.1; omega) (by have := hF₂.1; omega) hb₁ hb₂
      exact nodeDisc_mcomp a2 (by omega) (by omega) (portPos_fixedMap hH.covered a0).1 hm
    · simp [hNL, juxtNodes, ENode.DiscCritical] at hie'
    · simp [hNL, juxtNodes, ENode.DiscCritical] at hie'

end Juxt

/-! ## The emission -/

section Emit

variable {Kt : OpenKit} {Gen : NVal → Prop} (ops : KitFormOps K Kt letters bank Gen)
  (hbl : ∀ σ b, bank σ b → (K.wire b).1 ∈ letters)

include hbl in
/-- **The emission grows the record with its form**: the composite of the placed cup (or of the cup) with the tensor
product of an identity and the map of the aligned form, and the bent map applied to the base vector, are checked. -/
theorem fdGrow_emitStep (cT : ℕ → ℕ) (side : Bool) (s : Record) (f : BVForm) :
    Record.FDGrow Cat dimE K wk m leg letters bank (s, f) (emitStep ops cT side s f) := by
  have hext := (pGrow_emitStep (K := K) ops cT side s f).ext
  have hgood : ProgGood letters s.program → f.Banked bank →
      ProgGood letters (emitStep ops cT side s f).1.program ∧ (emitStep ops cT side s f).2.Banked bank := by
    intro hg hb
    obtain ⟨h1, h2, h3, h4⟩ := emitStep_progOn ops cT hbl side hg.1 hg.2 hb.1 hb.2
    exact ⟨⟨h1, h2⟩, h3, h4⟩
  rcases hw : f.sideWire side with _ | mw
  · have e : emitStep ops cT side s f = (s, f) := by unfold emitStep; rw [hw]
    rw [e]; exact Record.FDGrow.refl _
  have e : emitStep ops cT side s f =
      ((({ s with program := s.program ++ emitWords K s.program.length mw (f.sideWire !side) } : Record)).pushExprs
        (emitNodes ops side (cT mw) s.exprs.length f.map s.program.length (s.program.length + 1)
          (s.program.length + 2) (f.sideWire !side)),
      emitForm side s.exprs.length (f.sideWire !side)) := by unfold emitStep; rw [hw]
  rw [e] at hext hgood
  rw [e]
  refine ⟨hext, hgood, fun _ _ Rf hR hH hF => ?_⟩
  dsimp only at hR hF ⊢
  generalize ho : f.sideWire (!side) = o at hR ⊢
  set n := s.exprs.length
  set b := s.program.length
  have hn : (({ s with program := s.program ++ emitWords K b mw o } : Record).pushExprs
      (emitNodes ops side (cT mw) n f.map b (b + 1) (b + 2) o)).exprs =
      s.exprs ++ emitNodes ops side (cT mw) n f.map b (b + 1) (b + 2) o := Record.pushExprs_exprs _ _
  have hfm : f.map < n := hF.1
  cases o with
  | some a =>
    have hlen : (emitNodes ops side (cT mw) n f.map b (b + 1) (b + 2) (some a)).length = 9 := by
      cases side <;> simp [emitNodes]
    have hat := fun i (hi : i < 9) => at_new hn hR (i := i) (by rw [hlen]; exact hi)
    have a0 : Rf.exprs[n]? = some (.fixedMap (ops.holdTag (!side) a) [b + 2] [b + 2]) := by
      simpa [emitNodes] using hat 0 (by omega)
    have a3 : Rf.exprs[n + 3]? = some (.ident (b + 1)) := by simpa [emitNodes] using hat 3 (by omega)
    have a5 : Rf.exprs[n + 5]? = some (.mcomp (n + 2) (n + 4)) := by
      cases side <;> simpa [emitNodes] using hat 5 (by omega)
    have a6 : Rf.exprs[n + 6]? = some (.scalar (cT mw) (n + 5)) := by
      cases side <;> simpa [emitNodes] using hat 6 (by omega)
    have a7 : Rf.exprs[n + 7]? = some (.fixed (ops.baseTag a) [] [b + 2]) := by
      cases side <;> simpa [emitNodes] using hat 7 (by omega)
    have a8 : Rf.exprs[n + 8]? = some (.apply (n + 6) (n + 7)) := by
      cases side <;> simpa [emitNodes] using hat 8 (by omega)
    obtain ⟨⟨l0, hl0, hp0⟩, -⟩ := portPos_fixedMap (Cat := Cat) (leg := leg) hH.covered a0
    have hP2 : Record.PortPos Cat leg K Rf (n + 2) := by
      cases side
      · have a1 : Rf.exprs[n + 1]? = some (.cup b) := by simpa [emitNodes] using hat 1 (by omega)
        obtain ⟨⟨l1, hl1, -⟩, -⟩ := portPos_cup (Cat := Cat) (leg := leg) (K := K) a1
        exact portPos_mtensor (by simpa [emitNodes] using hat 2 (by omega)) (by omega) (by omega) hl0 hl1
          (.inl hp0)
      · have a1 : Rf.exprs[n + 1]? = some (.cup (b + 1)) := by simpa [emitNodes] using hat 1 (by omega)
        obtain ⟨⟨l1, hl1, -⟩, -⟩ := portPos_cup (Cat := Cat) (leg := leg) (K := K) a1
        exact portPos_mtensor (by simpa [emitNodes] using hat 2 (by omega)) (by omega) (by omega) hl1 hl0
          (.inr hp0)
    have hB4 : (∀ i, i < n + 4 → Record.NodeDisc Cat leg K Rf i) → Record.Bodied Cat leg K Rf (n + 4) := by
      intro hlt
      have hbj := bodied_of_fdf hF (j := n) le_rfl (fun i hi => hlt i (by omega))
      cases side
      · exact bodied_mtensor (by simpa [emitNodes] using hat 4 (by omega)) (by omega) (by omega) hbj
          (portId_ident a3).2
      · exact bodied_mtensor (by simpa [emitNodes] using hat 4 (by omega)) (by omega) (by omega)
          (portId_ident a3).2 hbj
    have hfo : (emitForm side n (some a)).map = n + 6 ∧ (emitForm side n (some a)).node = n + 8 := by
      cases side <;> exact ⟨rfl, rfl⟩
    refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
    · rw [hfo.1, hn, List.length_append, hlen]; omega
    · rw [hfo.1]; exact not_loose_scalar a6 (not_loose_of_kind a5 trivial)
    · rw [hfo.2]; exact not_loose_of_kind a8 trivial
    · intro j hj1 hj2 hlt e he hce
      rw [hn, List.length_append, hlen] at hj2
      have hj1' : n ≤ j := hj1
      obtain ⟨i, hi, rfl, hie⟩ := new_mem hn hR hj1 (by rw [hn, List.length_append, hlen]; exact hj2) he
      rw [hlen] at hi
      have hcrit : i = 5 ∨ i = 8 := by
        have hie' := hie ▸ hce
        rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8) with
          rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          first | omega | (cases side <;> simp [emitNodes, ENode.DiscCritical] at hie')
      rcases hcrit with rfl | rfl
      · exact nodeDisc_mcomp a5 (by omega) (by omega) hP2 (hB4 fun i hi => hlt i (by omega))
      · have hB5 : Record.Bodied Cat leg K Rf (n + 5) :=
          bodied_of_nodeDisc (hlt (n + 5) (by omega)) (not_loose_of_kind a5 trivial)
        have hB6 : Record.Bodied Cat leg K Rf (n + 6) := by
          unfold Record.Bodied; rw [partsAt_scalar' a6 (by omega)]; exact hB5
        exact nodeDisc_apply a8 (by omega) (by omega) (portPos_fixed hH.covered a7).1 hB6
  | none =>
    have hlen : (emitNodes ops side (cT mw) n f.map b (b + 1) (b + 2) none).length = 7 := by
      cases side <;> simp [emitNodes]
    have hat := fun i (hi : i < 7) => at_new hn hR (i := i) (by rw [hlen]; exact hi)
    have a1 : Rf.exprs[n + 1]? = some (.ident (b + 1)) := by simpa [emitNodes] using hat 1 (by omega)
    have a3 : Rf.exprs[n + 3]? = some (.mcomp n (n + 2)) := by
      cases side <;> simpa [emitNodes] using hat 3 (by omega)
    have a4 : Rf.exprs[n + 4]? = some (.scalar (cT mw) (n + 3)) := by
      cases side <;> simpa [emitNodes] using hat 4 (by omega)
    have a5 : Rf.exprs[n + 5]? = some (.fixed ops.unitTag [] []) := by
      cases side <;> simpa [emitNodes] using hat 5 (by omega)
    have a6 : Rf.exprs[n + 6]? = some (.apply (n + 4) (n + 5)) := by
      cases side <;> simpa [emitNodes] using hat 6 (by omega)
    have hP0 : Record.PortPos Cat leg K Rf n := by
      cases side
      · exact (portPos_cup (by simpa [emitNodes] using hat 0 (by omega))).1
      · exact (portPos_cup (by simpa [emitNodes] using hat 0 (by omega))).1
    have hB2 : (∀ i, i < n + 2 → Record.NodeDisc Cat leg K Rf i) → Record.Bodied Cat leg K Rf (n + 2) := by
      intro hlt
      have hbj := bodied_of_fdf hF (j := n) le_rfl (fun i hi => hlt i (by omega))
      cases side
      · exact bodied_mtensor (by simpa [emitNodes] using hat 2 (by omega)) (by omega) (by omega) hbj
          (portId_ident a1).2
      · exact bodied_mtensor (by simpa [emitNodes] using hat 2 (by omega)) (by omega) (by omega)
          (portId_ident a1).2 hbj
    have hfo : (emitForm side n none).map = n + 4 ∧ (emitForm side n none).node = n + 6 := ⟨rfl, rfl⟩
    refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
    · rw [hfo.1, hn, List.length_append, hlen]; omega
    · rw [hfo.1]; exact not_loose_scalar a4 (not_loose_of_kind a3 trivial)
    · rw [hfo.2]; exact not_loose_of_kind a6 trivial
    · intro j hj1 hj2 hlt e he hce
      rw [hn, List.length_append, hlen] at hj2
      obtain ⟨i, hi, rfl, hie⟩ := new_mem hn hR hj1 (by rw [hn, List.length_append, hlen]; exact hj2) he
      rw [hlen] at hi
      have hcrit : i = 3 ∨ i = 6 := by
        have hie' := hie ▸ hce
        rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6) with
          rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          first | omega | (cases side <;> simp [emitNodes, ENode.DiscCritical] at hie')
      rcases hcrit with rfl | rfl
      · exact nodeDisc_mcomp a3 (by omega) (by omega) hP0 (hB2 fun i hi => hlt i (by omega))
      · have hB3 : Record.Bodied Cat leg K Rf (n + 3) :=
          bodied_of_nodeDisc (hlt (n + 3) (by omega)) (not_loose_of_kind a3 trivial)
        have hB4 : Record.Bodied Cat leg K Rf (n + 4) := by
          unfold Record.Bodied; rw [partsAt_scalar' a4 (by omega)]; exact hB3
        exact nodeDisc_apply a6 (by omega) (by omega) (portPos_fixed hH.covered a5).1 hB4

end Emit

/-! ## The run of the emission -/

section Run

variable {Kt : OpenKit} {Gen : NVal → Prop} (ops : KitFormOps K Kt letters bank Gen)
  (hR : RotReadSpec Cat dimE wk m leg ops) (hbl : ∀ σ b, bank σ b → (K.wire b).1 ∈ letters)

include hR hbl in
/-- **The run of the emission grows the record with the form of the bigon**, when the items of the reading of the
bigon before `U` and the near side of `U` are nodes of the program. -/
theorem fdGrow_leafRun (cT : ℕ → ℕ) (r : Record) (d : ℕ)
    (hpre : ∀ it ∈ r.bigonPre d, it.node < r.program.length)
    (hU : ∀ it ∈ leafNear (r.leafU d), it.node < r.program.length) :
    Record.FDGrow Cat dimE K wk m leg letters bank (r, r.bigonForm d) (r.leafRun ops cT d) := by
  have g₁ := fdGrow_wlpRotStep (Cat := Cat) (dimE := dimE) (wk := wk) (m := m) (leg := leg) ops hR r (r.bigonForm d)
    ((r.bigonPre d).map r.wlpItemPair)
    (by intro x hx; obtain ⟨it, hit, rfl⟩ := List.mem_map.mp hx; exact hpre it hit)
  have g₂ := fdGrow_emitStep (Cat := Cat) (dimE := dimE) (wk := wk) (m := m) (leg := leg) ops hbl cT (r.hubSide d)
    (r.leafAligned ops d).1 (r.leafAligned ops d).2
  obtain ⟨-, hlen₂⟩ := Record.emitStep_mgGrow ops cT (r.hubSide d) (r.leafAligned ops d).1 (r.leafAligned ops d).2
  have hle₁ : r.program.length ≤ (r.leafAligned ops d).1.program.length := g₁.ext.programLength_le
  have g₃ := fdGrow_wlpRotStep (Cat := Cat) (dimE := dimE) (wk := wk) (m := m) (leg := leg) ops hR
    (emitStep ops cT (r.hubSide d) (r.leafAligned ops d).1 (r.leafAligned ops d).2).1
    (emitStep ops cT (r.hubSide d) (r.leafAligned ops d).1 (r.leafAligned ops d).2).2
    (r.emitMoved d (r.hubSide d) ((r.leafAligned ops d).2.sideWire (r.hubSide d))
      ((r.leafAligned ops d).1.program.length + 1)) (by
      intro x hx
      unfold Record.emitMoved at hx
      rcases List.mem_append.mp hx with hx | hx
      · split at hx
        · next hs =>
          simp only [List.mem_singleton] at hx
          subst hx
          simp only [Bool.and_eq_true, Option.isSome_iff_exists] at hs
          obtain ⟨-, mw, hmw⟩ := hs
          have := hlen₂ mw hmw
          show _ < _
          omega
        · simp at hx
      · obtain ⟨it, hit, rfl⟩ := List.mem_map.mp hx
        have := hU it hit
        have : (r.leafAligned ops d).1.program.length ≤
            (emitStep ops cT (r.hubSide d) (r.leafAligned ops d).1 (r.leafAligned ops d).2).1.program.length :=
          g₂.ext.programLength_le
        show it.node < _
        omega)
  exact (g₁.trans g₂).trans g₃

end Run

end SymPlGH.Paper.Section14Composite
