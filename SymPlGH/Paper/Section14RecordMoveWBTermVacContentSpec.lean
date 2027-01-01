module

public import SymPlGH.Paper.Section14RecordMoveWBTermVacContentSteps

/-!
# The unshaded bigon on records: the record after the vacuum step, as a whole (Theorem 14.10, `The content`)

`Record.vacTrees` appends the nodes of the joined crossing to the program, which still refers backwards
(`vacTrees_vacProg`), and keeps the expressions and the forms. With the disk step and the step of the face beyond, the
record after the vacuum step extends the old one (`vacFull_spec`): its faces are those of `Record.vacTrees` with
the contents of the disk and of the face beyond replaced, the old nodes keep their values, and the two new forms are
sound.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item

theorem vacTrees_exprs (r : Record) (i : ℕ) (M : Letter) : (r.vacTrees i M).exprs = r.exprs := rfl
theorem vacTrees_forms (r : Record) (i : ℕ) (M : Letter) : (r.vacTrees i M).forms = r.forms := rfl
theorem vacTrees_graph (r : Record) (i : ℕ) (M : Letter) : (r.vacTrees i M).graph = r.graph := rfl

theorem vacNodes_length_le (n : ℕ) (M : Letter) (cr : Option (ℕ × ℕ × Bool)) : (vacNodes n M cr).length ≤ 3 := by
  rcases cr with _ | ⟨κ, p, _ | _⟩ <;> simp [vacNodes]

theorem vacNodes_refs (n : ℕ) (M : Letter) :
    ∀ cr : Option (ℕ × ℕ × Bool), (∀ x ∈ cr, x.2.1 < n) →
      ∀ k (hk : k < (vacNodes n M cr).length), vacRefsBelow (n + k) (vacNodes n M cr)[k]
  | none, _, k, hk => by
    simp only [vacNodes, List.length_singleton] at hk
    rcases (by omega : k = 0) with rfl; trivial
  | some (κ, p, false), h, k, hk => by
    have hp : p < n := h _ rfl
    simp only [vacNodes, List.length_cons, List.length_nil] at hk
    rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl
    · trivial
    · show n < n + 1 ∧ p < n + 1; omega
  | some (κ, p, true), h, k, hk => by
    have hp : p < n := h _ rfl
    simp only [vacNodes, List.length_cons, List.length_nil] at hk
    rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2) with rfl | rfl | rfl
    · trivial
    · show p < n + 1; omega
    · show n < n + 2 ∧ n + 1 < n + 2; omega

/-- **The program with the joined crossing still refers backwards.** -/
theorem vacTrees_vacProg {r : Record} (hP : VacProg r) {i : ℕ} (M : Letter)
    (hcr : ∀ x ∈ r.vacCross i, x.2.1 < r.program.length) : VacProg (r.vacTrees i M) :=
  vacProg_pushWords (ns := vacNodes r.program.length M (r.vacCross i)) hP (vacNodes_refs _ M _ hcr)

theorem vacTrees_extends (r : Record) (i : ℕ) (M : Letter) : r.Extends (r.vacTrees i M) :=
  ⟨⟨_, vacTrees_program r i M⟩, ⟨[], by simp [vacTrees_exprs]⟩⟩

section Full

variable {K : RecordKit} {Kt : OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}

/-- **The record after the vacuum step, unfolded**, when the disk and the face beyond have stored forms and the form
of the disk has the left wire `N`. -/
theorem vacFull_eq (ops : KitFormOps K Kt letters bank Gen) {r : Record} {i N : ℕ} {fm fm₂ : BVForm}
    (hfm : r.formOfNode (r.faces.getD (r.vacFaceIdx i) ([], [], 0)).2.2 = some fm) (hL : fm.left = some N)
    (hfm₂ : r.formOfNode (r.faces.getD (r.vacFaceIdx (r.graph.vacKb i)) ([], [], 0)).2.2 = some fm₂) :
    r.vacFull ops i = vacBeyondStep ops r N r.program.length (r.vacFaceIdx (r.graph.vacKb i)) fm₂
      (r.vacSplit i (K.wire N)).1 (r.vacSplit i (K.wire N)).2
      (vacDiskStep ops ops.unitTag r.program.length (r.vacFaceIdx i) fm (r.vacTrees i (K.wire N))) := by
  simp only [Record.vacFull, hfm, hL, hfm₂]

/-- The record is kept when the form of the disk has no left wire. -/
theorem vacFull_eq_none (ops : KitFormOps K Kt letters bank Gen) {r : Record} {i : ℕ} {fm : BVForm}
    (hfm : r.formOfNode (r.faces.getD (r.vacFaceIdx i) ([], [], 0)).2.2 = some fm) (hL : fm.left = none) :
    r.vacFull ops i = r := by
  simp only [Record.vacFull, hfm, hL]

theorem vacSetContent_program (r : Record) (fi c : ℕ) : (r.vacSetContent fi c).program = r.program := rfl
theorem vacSetContent_exprs (r : Record) (fi c : ℕ) : (r.vacSetContent fi c).exprs = r.exprs := rfl
theorem vacSetForm_program (r : Record) (c : ℕ) (g : BVForm) : (r.vacSetForm c g).program = r.program := rfl
theorem vacSetForm_exprs (r : Record) (c : ℕ) (g : BVForm) : (r.vacSetForm c g).exprs = r.exprs := rfl

theorem nodeValue_congr_pe (K : RecordKit) {r r' : Record} (hp : r'.program = r.program) (he : r'.exprs = r.exprs)
    (j : ℕ) : nodeValue K r' j = nodeValue K r j := by
  unfold nodeValue; rw [hp, he]

theorem FormSoundAt_congr_pe {r r' : Record} (hp : r'.program = r.program) (he : r'.exprs = r.exprs) {f : BVForm}
    (h : r.FormSoundAt K Kt f) : r'.FormSoundAt K Kt f := by
  obtain ⟨hn, hm, hb, hf⟩ := h
  refine ⟨by rw [he]; exact hn, by rw [he]; exact hm, ?_⟩
  rw [nodeValue_congr_pe K hp he, nodeValue_congr_pe K hp he]
  exact ⟨hb, hf⟩

theorem VacProg_congr_pe {r r' : Record} (hp : r'.program = r.program) (he : r'.exprs = r.exprs) (h : VacProg r) :
    VacProg r' := by
  unfold VacProg; rw [hp, he]; exact h

end Full

section Facts

variable {K : RecordKit} {Kt : OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}

/-- **The disk step, whatever the right wire**: the emitted vector with its sound form; its value at `o x` is the sum,
over the index of the right wire, of the map `J` of the old form at `o` and that index followed by `x`, times the
vacuum of the right wire (the base vectors being the vacua). -/
theorem vacDiskStep_facts (hK : K.DetachedLocal) (hdim : K.A.dim = Kt.dim) (PL : PassLaws Kt letters)
    (ops : KitFormOps K Kt letters bank Gen) (M : MapClosure K.A.dim letters Gen)
    (hbl : ∀ s b, bank s b → (K.wire b).1 ∈ letters) {vac : Letter → ℕ → ℂ}
    (hvac : ∀ b, bank true b → ∀ a, (K.base b).f [a] [] = vac (K.wire b) a)
    {r : Record} (hP : VacProg r) {fm : BVForm} (hf : r.FormSoundAt K Kt fm) (hR : OptBank bank true fm.right)
    {N : ℕ} (hL : fm.left = some N) (hN : bank false N) {pA : ℕ} (hpA : pA < r.program.length)
    (hpw : r.program.word pA = [K.wire N]) (hg : Gen (nodeValue K r fm.map)) (fi : ℕ) :
    let r₂ := vacDiskStep ops ops.unitTag pA fi fm r
    r₂.FormSoundAt K Kt ⟨vacDiskNode r.exprs.length fm.right, fm.right, none, vacDiskMap r.exprs.length fm.right⟩ ∧
      (∀ o : List ℕ, ∀ x : ℕ, o.length = (nodeValue K r fm.map).tgt.length → x < K.A.dim (K.wire N).1 →
        (nodeValue K r₂ (vacDiskNode r.exprs.length fm.right)).f (o ++ [x]) [] =
          sumOver K.A.dim (fm.right.map K.wire).toList (fun b => (nodeValue K r fm.map).f o (b ++ [x]) *
            vacProd vac (fm.right.map K.wire).toList b)) ∧
      (nodeValue K r₂ (vacDiskNode r.exprs.length fm.right)).tgt =
        (nodeValue K r fm.map).tgt ++ WordNode.dualWord [K.wire N] ∧
      (nodeValue K r₂ (vacDiskMap r.exprs.length fm.right)).tgt =
        (nodeValue K r fm.map).tgt ++ WordNode.dualWord [K.wire N] ∧
      Gen (nodeValue K r₂ (vacDiskMap r.exprs.length fm.right)) ∧ VacProg r₂ ∧ r.Extends r₂ ∧
      r₂.program.length ≤ r.program.length + 2 ∧ r₂.exprs.length ≤ r.exprs.length + 8 ∧
      r₂.faces = r.faces.modify fi (fun f => (f.1, f.2.1, vacDiskNode r.exprs.length fm.right)) ∧
      r₂.forms = r.forms.map fun h => if h.node = fm.node then
        ⟨vacDiskNode r.exprs.length fm.right, fm.right, none, vacDiskMap r.exprs.length fm.right⟩ else h := by
  intro r₂
  have hNo : OptBank bank false fm.left := by rw [hL]; intro y hy; cases hy; exact hN
  have hJs0 := (vacBaseOf_shape ops hR hNo).2
  rcases hRc : fm.right with _ | b
  · obtain ⟨a₁, a₂, a₃, a₄, a₅, a₆, a₇, a₈⟩ := vacDisk_sound_none hK hdim PL ops M hbl hP hf hRc hL hN hpA hpw hg
    have hp : r₂.program = ((r.vacPushWords [WordNode.dual pA]).pushExprs
        (vacDiskNodes ops ops.unitTag r.exprs.length fm.map pA r.program.length (r.program.length + 1) none)).program := by
      simp [r₂, vacDiskStep, hRc, vacSetForm_program, vacSetContent_program, Record.vacPushWords]
    have he : r₂.exprs = ((r.vacPushWords [WordNode.dual pA]).pushExprs
        (vacDiskNodes ops ops.unitTag r.exprs.length fm.map pA r.program.length (r.program.length + 1) none)).exprs := by
      simp [r₂, vacDiskStep, hRc, vacSetForm_exprs, vacSetContent_exprs, Record.vacPushWords]
    refine ⟨FormSoundAt_congr_pe hp he a₁, fun o x ho hx => ?_, ?_, ?_, ?_, VacProg_congr_pe hp he a₅, ?_, ?_, ?_, ?_, ?_⟩
    · rw [nodeValue_congr_pe K hp he, a₃]
      have hJs : (nodeValue K r fm.map).src = [K.wire N] := by
        rw [hf.2.2.1, hJs0, hRc, hL]; rfl
      rw [emitted_f_none K.A.dim (nodeValue K r fm.map) (K.fixedVal ops.unitTag [] []) hJs rfl ops.unit_fixed o ho x hx]
      simp [sumOver, vacProd]
    · rw [nodeValue_congr_pe K hp he, a₃]; rfl
    · rw [nodeValue_congr_pe K hp he, a₂]; rfl
    · rw [nodeValue_congr_pe K hp he, a₂]; exact a₄
    · obtain ⟨⟨m₁, e₁⟩, ⟨m₂, e₂⟩⟩ := a₆; exact ⟨⟨m₁, hp.trans e₁⟩, ⟨m₂, he.trans e₂⟩⟩
    · rw [hp, a₇]; omega
    · rw [he, a₈]; omega
    · simp [r₂, vacDiskStep, hRc, Record.vacSetForm, Record.vacSetContent, Record.pushExprs_faces, Record.vacPushWords]
    · simp [r₂, vacDiskStep, hRc, Record.vacSetForm, Record.vacSetContent, Record.pushExprs_forms, Record.vacPushWords]
  · have hbB : bank true b := hR b (by rw [hRc]; rfl)
    obtain ⟨a₁, a₂, a₃, a₄, a₅, a₆, a₇, a₈⟩ :=
      vacDisk_sound_some hK hdim PL ops M hbl ops.unitTag hP hf hRc hbB hL hN hpA hpw hg
    have hp : r₂.program = ((r.vacPushWords ([WordNode.dual pA] ++ [WordNode.letter (K.wire b).1 (K.wire b).2])).pushExprs
        (vacDiskNodes ops ops.unitTag r.exprs.length fm.map pA r.program.length (r.program.length + 1) (some b))).program := by
      simp [r₂, vacDiskStep, hRc, vacSetForm_program, vacSetContent_program, Record.vacPushWords]
    have he : r₂.exprs = ((r.vacPushWords ([WordNode.dual pA] ++ [WordNode.letter (K.wire b).1 (K.wire b).2])).pushExprs
        (vacDiskNodes ops ops.unitTag r.exprs.length fm.map pA r.program.length (r.program.length + 1) (some b))).exprs := by
      simp [r₂, vacDiskStep, hRc, vacSetForm_exprs, vacSetContent_exprs, Record.vacPushWords]
    refine ⟨FormSoundAt_congr_pe hp he a₁, fun o x ho hx => ?_, ?_, ?_, ?_, VacProg_congr_pe hp he a₅, ?_, ?_, ?_, ?_, ?_⟩
    · rw [nodeValue_congr_pe K hp he, a₃]
      have hJs : (nodeValue K r fm.map).src = [K.wire b, K.wire N] := by
        rw [hf.2.2.1, hJs0, hRc, hL]; rfl
      rw [comp_tensor_end_sends K.A.dim (β := K.fixedVal (ops.baseTag b) [] [K.wire b])
        (H := K.fixedVal (ops.holdTag true b) [K.wire b] [K.wire b]) (C := NVal.cupOf [K.wire N]) (W := [K.wire b])
        rfl rfl rfl rfl rfl (ops.hold_sends_fixed hbB), List.length_singleton]
      rw [emitted_f K.A.dim (nodeValue K r fm.map) _ hJs rfl o ho x hx]
      simp only [Option.map_some, Option.toList_some]
      rw [vacSumOver_single]
      refine Finset.sum_congr rfl fun c hc => ?_
      have hvc : Valid K.A.dim [K.wire b] [c] := List.Forall₂.cons (Finset.mem_range.mp hc) List.Forall₂.nil
      rw [ops.base_fixed true b hbB [c] [] hvc List.Forall₂.nil, hvac b hbB c]
      simp [vacProd]
    · rw [nodeValue_congr_pe K hp he, a₃]; rfl
    · rw [nodeValue_congr_pe K hp he, a₂]; rfl
    · rw [nodeValue_congr_pe K hp he, a₂]; exact a₄
    · obtain ⟨⟨m₁, e₁⟩, ⟨m₂, e₂⟩⟩ := a₆; exact ⟨⟨m₁, hp.trans e₁⟩, ⟨m₂, he.trans e₂⟩⟩
    · rw [hp, a₇]
    · rw [he, a₈]
    · simp [r₂, vacDiskStep, hRc, Record.vacSetForm, Record.vacSetContent, Record.pushExprs_faces, Record.vacPushWords]
    · simp [r₂, vacDiskStep, hRc, Record.vacSetForm, Record.vacSetContent, Record.pushExprs_forms, Record.vacPushWords]

theorem vacRotStep_parts (ops : KitFormOps K Kt letters bank Gen) (r₀ : Record) (Y : List RItem)
    (rf : Record × BVForm) :
    (vacRotStep ops r₀ Y rf).1.faces = rf.1.faces ∧ (vacRotStep ops r₀ Y rf).1.forms = rf.1.forms ∧
      ((vacRotStep ops r₀ Y rf).2.node = rf.2.node ∨ rf.1.exprs.length ≤ (vacRotStep ops r₀ Y rf).2.node) := by
  unfold vacRotStep
  split
  · exact ⟨rfl, rfl, Or.inl rfl⟩
  · refine ⟨by rw [Record.pushExprs_faces]; rfl, by rw [Record.pushExprs_forms]; rfl, Or.inr ?_⟩
    simp [rotateForm, Record.vacPushWords]

theorem vacJuxtStep_parts (ops : KitFormOps K Kt letters bank Gen) (N pA : ℕ) (rf : Record × BVForm) :
    (vacJuxtStep ops N pA rf).1.faces = rf.1.faces ∧ (vacJuxtStep ops N pA rf).1.forms = rf.1.forms ∧
      rf.1.exprs.length ≤ (vacJuxtStep ops N pA rf).2.node := by
  refine ⟨by simp [vacJuxtStep, Record.pushExprs_faces, Record.vacPushWords, Record.pushExpr],
    by simp [vacJuxtStep, Record.pushExprs_forms, Record.vacPushWords, Record.pushExpr], ?_⟩
  simp [vacJuxtStep, Record.pushExprs_length, Record.vacPushWords, Record.pushExpr]; omega

/-- The letter node of the joined crossing reads `[M]`. -/
theorem vacTrees_word_pA (r : Record) (i : ℕ) (M : Letter) :
    (r.vacTrees i M).program.word r.program.length = [M] := by
  rw [vacTrees_program]
  rcases hc : r.vacCross i with _ | ⟨κ, p, _ | _⟩ <;>
  · simp only [vacNodes]
    rw [show ∀ l : List (WordNode ℕ ℕ), r.program ++ WordNode.letter M.1 M.2 :: l =
      (r.program ++ [WordNode.letter M.1 M.2]) ++ l by simp, WordProgram.word_append _ _ (by simp), word_snoc]
    simp [WordNode.read]

/-- **The record after the vacuum step, its facts**: it extends the old one and refers backwards; its faces are those of
`Record.vacTrees` with the contents of the disk (the emitted vector) and of the face beyond replaced; the old nodes keep
their values; the two new forms are sound, with their values; and it writes at most `9 + 2|Y₁| + 2|Y₂|` program nodes
and `25` expression nodes. -/
theorem vacFull_facts (hK : K.DetachedLocal) (hdim : K.A.dim = Kt.dim) (PL : PassLaws Kt letters)
    (ops : KitFormOps K Kt letters bank Gen) (M : MapClosure K.A.dim letters Gen)
    (hbl : ∀ s b, bank s b → (K.wire b).1 ∈ letters) {vac : Letter → ℕ → ℂ}
    (hvac : ∀ b, bank true b → ∀ a, (K.base b).f [a] [] = vac (K.wire b) a)
    {r : Record} {i N : ℕ} {fm fm₂ : BVForm} (hP : VacProg r)
    (hcr : ∀ x ∈ r.vacCross i, x.2.1 < r.program.length)
    (hfm : r.formOfNode (r.faces.getD (r.vacFaceIdx i) ([], [], 0)).2.2 = some fm) (hL : fm.left = some N)
    (hfm₂ : r.formOfNode (r.faces.getD (r.vacFaceIdx (r.graph.vacKb i)) ([], [], 0)).2.2 = some fm₂)
    (hf : r.FormSoundAt K Kt fm) (hR : OptBank bank true fm.right) (hN : bank false N)
    (hg : Gen (nodeValue K r fm.map))
    (hf₂ : r.FormSoundAt K Kt fm₂) (hR₂ : OptBank bank true fm₂.right) (hL₂ : OptBank bank false fm₂.left)
    (hg₂ : Gen (nodeValue K r fm₂.map))
    (hYn : ∀ it ∈ (r.vacSplit i (K.wire N)).1 ++ (r.vacSplit i (K.wire N)).2, it.node < r.program.length)
    (hon₁ : MagicBlocks.OnWord letters ((r.vacSplit i (K.wire N)).1.flatMap r.itemWord))
    (hon₂ : MagicBlocks.OnWord letters ((r.vacSplit i (K.wire N)).2.flatMap r.itemWord))
    (hv₂ : (nodeValue K r fm₂.node).tgt =
      (r.vacSplit i (K.wire N)).1.flatMap r.itemWord ++ (r.vacSplit i (K.wire N)).2.flatMap r.itemWord)
    (hJ₂ : (nodeValue K r fm₂.map).tgt =
      (r.vacSplit i (K.wire N)).1.flatMap r.itemWord ++ (r.vacSplit i (K.wire N)).2.flatMap r.itemWord) :
    ∃ (dV dM bV : ℕ) (fb : BVForm),
      (r.vacFull ops i).faces = (((r.vacTrees i (K.wire N)).faces.modify (r.vacFaceIdx i)
        (fun f => (f.1, f.2.1, dV))).modify (r.vacFaceIdx (r.graph.vacKb i)) (fun f => (f.1, f.2.1, bV))) ∧
      (r.vacFull ops i).forms = ((r.forms.map fun h => if h.node = fm.node then ⟨dV, fm.right, none, dM⟩ else h).map
        fun h => if h.node = fm₂.node then fb else h) ∧
      fb.node = bV ∧ r.exprs.length ≤ dV ∧ dV < bV ∧
      (r.vacFull ops i).FormSoundAt K Kt ⟨dV, fm.right, none, dM⟩ ∧ (r.vacFull ops i).FormSoundAt K Kt fb ∧
      OptBank bank true fb.right ∧ OptBank bank false fb.left ∧
      Gen (nodeValue K (r.vacFull ops i) dM) ∧ Gen (nodeValue K (r.vacFull ops i) fb.map) ∧
      r.Extends (r.vacFull ops i) ∧ VacProg (r.vacFull ops i) ∧
      (∀ j < r.exprs.length, nodeValue K (r.vacFull ops i) j = nodeValue K r j) ∧
      (∀ o : List ℕ, ∀ x : ℕ, o.length = (nodeValue K r fm.map).tgt.length → x < K.A.dim (K.wire N).1 →
        (nodeValue K (r.vacFull ops i) dV).f (o ++ [x]) [] =
          sumOver K.A.dim (fm.right.map K.wire).toList (fun b => (nodeValue K r fm.map).f o (b ++ [x]) *
            vacProd vac (fm.right.map K.wire).toList b)) ∧
      (nodeValue K (r.vacFull ops i) dV).tgt = (nodeValue K r fm.map).tgt ++ WordNode.dualWord [K.wire N] ∧
      (nodeValue K (r.vacFull ops i) dM).tgt = (nodeValue K r fm.map).tgt ++ WordNode.dualWord [K.wire N] ∧
      (∀ L₁ L₂ : List ℕ, ∀ x : ℕ, L₁.length = ((r.vacSplit i (K.wire N)).1.flatMap r.itemWord).length →
        L₂.length = ((r.vacSplit i (K.wire N)).2.flatMap r.itemWord).length →
        (nodeValue K (r.vacFull ops i) bV).f (L₁ ++ x :: L₂) [] =
          (nodeValue K r fm₂.node).f (L₁ ++ L₂) [] * (K.fixedVal (ops.baseTag N) [] [K.wire N]).f [x] []) ∧
      (nodeValue K (r.vacFull ops i) bV).tgt = (r.vacSplit i (K.wire N)).1.flatMap r.itemWord ++
        K.wire N :: (r.vacSplit i (K.wire N)).2.flatMap r.itemWord ∧
      (nodeValue K (r.vacFull ops i) fb.map).tgt = (r.vacSplit i (K.wire N)).1.flatMap r.itemWord ++
        K.wire N :: (r.vacSplit i (K.wire N)).2.flatMap r.itemWord ∧
      (r.vacFull ops i).program.length ≤ r.program.length + 9 + 2 * (r.vacSplit i (K.wire N)).1.length +
        2 * (r.vacSplit i (K.wire N)).2.length ∧
      (r.vacFull ops i).exprs.length ≤ r.exprs.length + 25 := by
  set M' := K.wire N with hM'
  set r₁ := r.vacTrees i M' with hr₁
  have hP₁ : VacProg r₁ := vacTrees_vacProg hP M' hcr
  have ext₁ : r.Extends r₁ := vacTrees_extends r i M'
  have hpe : r₁.program = (r.vacPushWords (vacNodes r.program.length M' (r.vacCross i))).program := rfl
  have hee : r₁.exprs = (r.vacPushWords (vacNodes r.program.length M' (r.vacCross i))).exprs := rfl
  have keep₁ : ∀ j < r.exprs.length, nodeValue K r₁ j = nodeValue K r j := fun j hj => by
    rw [nodeValue_congr_pe K hpe hee, nodeValue_vacPushWords hK hP _ hj]
  have hf₁ : r₁.FormSoundAt K Kt fm := FormSoundAt_congr_pe hpe.symm hee.symm (hf.vacPushWords hK hP _)
  have hf₂₁ : r₁.FormSoundAt K Kt fm₂ := FormSoundAt_congr_pe hpe.symm hee.symm (hf₂.vacPushWords hK hP _)
  have hpA : r.program.length < r₁.program.length := by
    rw [vacTrees_program]; rcases r.vacCross i with _ | ⟨κ, p, _ | _⟩ <;> simp [vacNodes]
  obtain ⟨d₁, d₂, d₃, d₄, d₅, d₆, d₇, d₈, d₉, d₁₀, d₁₁⟩ := vacDiskStep_facts hK hdim PL ops M hbl hvac (vac := vac)
    hP₁ hf₁ hR hL hN hpA (vacTrees_word_pA r i M') (by rw [keep₁ _ hf.2.1]; exact hg) (r.vacFaceIdx i)
  set r₂ := vacDiskStep ops ops.unitTag r.program.length (r.vacFaceIdx i) fm r₁ with hr₂
  rw [keep₁ _ hf.2.1] at d₂ d₃ d₄
  have hl₀ : r₁.exprs.length = r.exprs.length := rfl
  rw [hl₀] at d₁ d₂ d₃ d₄ d₅ d₉ d₁₀ d₁₁
  have ext₁₂ : r.Extends r₂ := ⟨by
      obtain ⟨m₁, e₁⟩ := ext₁.program; obtain ⟨m₂, e₂⟩ := d₇.program
      exact ⟨m₁ ++ m₂, by rw [e₂, e₁, List.append_assoc]⟩, by
      obtain ⟨m₁, e₁⟩ := ext₁.exprs; obtain ⟨m₂, e₂⟩ := d₇.exprs
      exact ⟨m₁ ++ m₂, by rw [e₂, e₁, List.append_assoc]⟩⟩
  have keep₂ : ∀ j < r₁.exprs.length, nodeValue K r₂ j = nodeValue K r₁ j := fun j hj =>
    nodeValue_extend hK d₇ hP₁.1 hP₁.2 j hj
  have hf₂₂ : r₂.FormSoundAt K Kt fm₂ := by
    obtain ⟨hn, hm, hb, hfo⟩ := hf₂₁
    refine ⟨lt_of_lt_of_le hn d₇.length_le, lt_of_lt_of_le hm d₇.length_le, ?_⟩
    rw [keep₂ _ hn, keep₂ _ hm]; exact ⟨hb, hfo⟩
  have hpA₂ : r.program.length < r₂.program.length := lt_of_lt_of_le hpA d₇.programLength_le
  have hpw₂ : r₂.program.word r.program.length = [M'] := by rw [d₇.word _ hpA, vacTrees_word_pA]
  set Y₁ := (r.vacSplit i M').1
  set Y₂ := (r.vacSplit i M').2
  have hYn₂ : ∀ it ∈ Y₁ ++ Y₂, it.node < r₂.program.length ∧ r₂.program.word it.node = r.program.word it.node :=
    fun it hit => ⟨lt_of_lt_of_le (hYn it hit) ext₁₂.programLength_le, ext₁₂.word _ (hYn it hit)⟩
  have kv : nodeValue K r₂ fm₂.node = nodeValue K r fm₂.node := by
    rw [keep₂ _ hf₂₁.1, keep₁ _ hf₂.1]
  have km : nodeValue K r₂ fm₂.map = nodeValue K r fm₂.map := by
    rw [keep₂ _ hf₂₁.2.1, keep₁ _ hf₂.2.1]
  obtain ⟨b₁, b₂, b₃, b₄, b₅, b₆, b₇, b₈, b₉, b₁₀, b₁₁⟩ := vacBeyond_sound hK hdim PL ops M hbl r Y₁ Y₂ (N := N)
    (pA := r.program.length) d₆ hf₂₂ hR₂ hL₂ hN hpA₂ hpw₂ hYn₂ hon₁ hon₂ (by rw [kv]; exact hv₂) (by rw [km]; exact hJ₂)
    (by rw [km]; exact hg₂)
  set rf := vacRotStep ops r Y₂ (vacJuxtStep ops N r.program.length (vacRotStep ops r Y₁ (r₂, fm₂))) with hrf
  have hR_eq : r.vacFull ops i = (rf.1.vacSetContent (r.vacFaceIdx (r.graph.vacKb i)) rf.2.node).vacSetForm fm₂.node rf.2 :=
    vacFull_eq ops hfm hL hfm₂
  have hpR : (r.vacFull ops i).program = rf.1.program := by rw [hR_eq]; rfl
  have heR : (r.vacFull ops i).exprs = rf.1.exprs := by rw [hR_eq]; rfl
  have keep₃ : ∀ j < r₂.exprs.length, nodeValue K (r.vacFull ops i) j = nodeValue K r₂ j := fun j hj => by
    rw [nodeValue_congr_pe K hpR heR]; exact nodeValue_extend hK b₉ d₆.1 d₆.2 j hj
  have hl₁ : r₁.exprs.length = r.exprs.length := rfl
  have hdV : vacDiskNode r.exprs.length fm.right < r₂.exprs.length := d₁.1
  have hdM : vacDiskMap r.exprs.length fm.right < r₂.exprs.length := d₁.2.1
  obtain ⟨p₁f, p₁o, p₁n⟩ := vacRotStep_parts ops r Y₁ (r₂, fm₂)
  obtain ⟨p₂f, p₂o, p₂n⟩ := vacJuxtStep_parts ops N r.program.length (vacRotStep ops r Y₁ (r₂, fm₂))
  obtain ⟨p₃f, p₃o, p₃n⟩ := vacRotStep_parts ops r Y₂ (vacJuxtStep ops N r.program.length (vacRotStep ops r Y₁ (r₂, fm₂)))
  have l₁₂ : r₂.exprs.length ≤ (vacRotStep ops r Y₁ (r₂, fm₂)).1.exprs.length := by
    rcases hY : Y₁ with _ | ⟨y, ys⟩
    · simp [vacRotStep]
    · simp only [vacRotStep, List.cons_ne_nil, ↓reduceIte, Record.pushExprs_length]
      simp [Record.vacPushWords]
  have l₂₃ : (vacRotStep ops r Y₁ (r₂, fm₂)).1.exprs.length ≤
      (vacJuxtStep ops N r.program.length (vacRotStep ops r Y₁ (r₂, fm₂))).1.exprs.length := by
    simp [vacJuxtStep, Record.pushExprs_length, Record.vacPushWords, Record.pushExpr]; omega
  have hbV : r₂.exprs.length ≤ rf.2.node := by
    rcases p₃n with h | h
    · rw [hrf, h]; omega
    · rw [hrf]; omega
  refine ⟨vacDiskNode r.exprs.length fm.right, vacDiskMap r.exprs.length fm.right, rf.2.node, rf.2, ?_, ?_, rfl, ?_,
    lt_of_lt_of_le hdV hbV, ?_, FormSoundAt_congr_pe hpR heR b₁, b₃, b₄, ?_, by rw [nodeValue_congr_pe K hpR heR]; exact b₇,
    ?_, VacProg_congr_pe hpR heR b₈, fun j hj => ?_, fun o x ho hx => ?_, ?_, ?_, fun L₁ L₂ x h₁ h₂ => ?_, ?_, ?_, ?_, ?_⟩
  · rw [hR_eq]
    show (rf.1.faces.modify _ _) = _
    rw [p₃f, p₂f, p₁f]
    show (r₂.faces).modify _ _ = _
    rw [d₁₀]
  · rw [hR_eq]
    show rf.1.forms.map _ = _
    rw [p₃o, p₂o, p₁o]
    show r₂.forms.map _ = _
    rw [d₁₁]; rfl
  · rcases fm.right <;> simp [vacDiskNode]
  · obtain ⟨hn, hm, hb, hfo⟩ := d₁
    refine ⟨by rw [heR]; exact lt_of_lt_of_le hn b₉.length_le, by rw [heR]; exact lt_of_lt_of_le hm b₉.length_le, ?_⟩
    rw [keep₃ _ hn, keep₃ _ hm]; exact ⟨hb, hfo⟩
  · rw [keep₃ _ hdM]; exact d₅
  · obtain ⟨⟨m₁, e₁⟩, ⟨m₂, e₂⟩⟩ := ext₁₂
    obtain ⟨⟨m₃, e₃⟩, ⟨m₄, e₄⟩⟩ := b₉
    exact ⟨⟨m₁ ++ m₃, by rw [hpR, e₃, e₁, List.append_assoc]⟩, ⟨m₂ ++ m₄, by rw [heR, e₄, e₂, List.append_assoc]⟩⟩
  · rw [keep₃ _ (lt_of_lt_of_le hj ext₁₂.length_le), keep₂ _ (by rw [hl₁]; exact hj), keep₁ _ hj]
  · rw [keep₃ _ hdV]; exact d₂ o x ho hx
  · rw [keep₃ _ hdV]; exact d₃
  · rw [keep₃ _ hdM]; exact d₄
  · rw [nodeValue_congr_pe K hpR heR, b₂ L₁ L₂ x h₁ h₂, kv]
  · rw [nodeValue_congr_pe K hpR heR]; exact b₅
  · rw [nodeValue_congr_pe K hpR heR]; exact b₆
  · have h₁ : r₁.program.length ≤ r.program.length + 3 := by
      rw [vacTrees_program, List.length_append]; have := vacNodes_length_le r.program.length M' (r.vacCross i); omega
    rw [hpR]; omega
  · rw [heR]; omega

end Facts

end SymPlGH.Paper.Section14Record
