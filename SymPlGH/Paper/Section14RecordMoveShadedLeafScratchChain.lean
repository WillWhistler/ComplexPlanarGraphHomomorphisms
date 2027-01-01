module

public import SymPlGH.Paper.Section14RecordMoveShadedLeafScratchSteps
public import SymPlGH.Paper.Section14RecordMoveShadedFormsWords
public import SymPlGH.Paper.Section14RecordMoveShadedLeafStubValue
public import SymPlGH.Paper.Section14RecordMoveShadedLeafBoxTree

/-!
# The pipeline of the shaded doubled leaf through the contents of the scratch record (proof of Lemma 14.23, `Boxes`)

Each part of the pipeline of the shaded doubled leaf, read on the scratch record (`Record.slScratch`), keeps the
invariants of the expressions and forms through the contents (`Record.GState`) and moves the words of the content of
the face (`Record.FaceW`): the rotations by a list of items move their strings to the end (`sl_rotItems_chain`), the box
of a closed tree is a new first face spelling the dual items of the tree (`sl_boxOf_chain`), with the old faces one
place further (`Record.FaceW.consFace`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item

variable {K : RecordKit} {Kt : OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}

/-! ## The scratch record -/

theorem slScratch_faces_length (F : List (List ℕ × List (List RItem) × ℕ)) (iW : ℕ) (forms₀ : List BVForm)
    (rf : Record × BVForm) : (Record.slScratch F iW forms₀ rf).faces.length = F.length := by
  simp [Record.slScratch]

/-- The stored forms of the scratch record are of nodes other than the node carried. -/
theorem slScratch_hn {F : List (List ℕ × List (List RItem) × ℕ)} {iW : ℕ} {forms₀ : List BVForm}
    {rf : Record × BVForm} (hg : (Record.slScratch F iW forms₀ rf).GState K Kt letters bank Gen) :
    ∀ g ∈ forms₀, g.node ≠ rf.2.node := by
  intro g hg' e
  have hnd := hg.formsNodup.1
  simp only [Record.slScratch, List.map_append, List.map_cons, List.map_nil] at hnd
  exact (List.nodup_append.mp hnd).2.2 _ (List.mem_map_of_mem hg') _ (List.mem_singleton_self _) e

/-- The stored forms of the scratch record are of earlier nodes. -/
theorem slScratch_hlt {F : List (List ℕ × List (List RItem) × ℕ)} {iW : ℕ} {forms₀ : List BVForm}
    {rf : Record × BVForm} (hg : (Record.slScratch F iW forms₀ rf).GState K Kt letters bank Gen) :
    ∀ g ∈ forms₀, g.node < rf.1.exprs.length := fun g hg' =>
  (hg.below.forms g (List.mem_append_left _ hg')).1

theorem Item.word_node_cross (ws : WordProgram) (p : ℕ) (inv : Bool) :
    (Item.node p inv).word ws = crossWord ws p inv := by
  cases inv <;> rfl

theorem crossWord_append_sl {ws : WordProgram} (more : WordProgram) {p : ℕ} (hp : p < ws.length) (inv : Bool) :
    crossWord (ws ++ more) p inv = crossWord ws p inv := by
  unfold crossWord; rw [WordProgram.word_append _ _ hp]

/-- A program extension is a step on any face. -/
theorem Record.FaceStep.ofProgram (s : Record) (more : WordProgram) {fi : ℕ} (hfi : fi < s.faces.length) :
    s.FaceStep ({ s with program := s.program ++ more } : Record) fi := by
  have h := Record.FaceStep.refl s fi hfi
  exact ⟨⟨⟨more, rfl⟩, ⟨[], by simp⟩⟩, h.faces, h.forms, h.content⟩

/-- **The words of a content survive a program extension.** -/
theorem Record.FaceW.ofProgram {s : Record} (hg : s.GState K Kt letters bank Gen) (more : WordProgram) {fi : ℕ}
    {W : List Word} (h : s.FaceW K fi W)
    (_hg' : ({ s with program := s.program ++ more } : Record).GState K Kt letters bank Gen) :
    ({ s with program := s.program ++ more } : Record).FaceW K fi W := by
  obtain ⟨fm, hfo, S, G, h₁, h₂, h₃, h₄⟩ := h
  obtain ⟨hmem, -⟩ := Record.formOfNode_mem_node hfo
  have hext : s.Extends ({ s with program := s.program ++ more } : Record) := ⟨⟨more, rfl⟩, ⟨[], by simp⟩⟩
  have hon := itemsOn_of_wellTyped hg.old.typed
  refine ⟨fm, hfo, S, G, ?_, ?_, ?_, ?_⟩
  · rw [exprLegs_extend hg.old.detached hext hg.old.backward hg.old.below hon _ (hg.sound fm hmem).1, h₁]
  · rw [exprLegs_extend hg.old.detached hext hg.old.backward hg.old.below hon _ (hg.sound fm hmem).2.1, h₂]
  · show W = G.map (itemsWord (s.program ++ more))
    rw [h₃, map_itemsWord_append_prog fun l hl x hx => (h₄ l hl x hx).1]
  · exact items_append_prog h₄

/-- **The program of the scratch record extended**: the invariants and the words of every face survive. -/
theorem slScratch_ofProgram {F : List (List ℕ × List (List RItem) × ℕ)} {iW : ℕ} {forms₀ : List BVForm}
    {rf : Record × BVForm} (hg : (Record.slScratch F iW forms₀ rf).GState K Kt letters bank Gen)
    {P : WordProgram} (hP : ∃ more, P = rf.1.program ++ more) (hB : Backward P) (hne : ∀ p < P.length, P.word p ≠ [])
    (hon : ∀ p < P.length, MagicBlocks.OnWord letters (P.word p)) :
    (Record.slScratch F iW forms₀ ({ rf.1 with program := P }, rf.2)).GState K Kt letters bank Gen ∧
      ∀ fi < F.length, ∀ W, (Record.slScratch F iW forms₀ rf).FaceW K fi W →
        (Record.slScratch F iW forms₀ ({ rf.1 with program := P }, rf.2)).FaceW K fi W := by
  obtain ⟨more, rfl⟩ := hP
  obtain ⟨g', -, -⟩ := hg.ofProgram more hB hne hon
  exact ⟨g', fun fi hfi W h => Record.FaceW.ofProgram hg more h g'⟩

/-! ## The rotations -/

theorem flatten_map_singleton_sl {α β : Type} (f : α → β) : ∀ l : List α, (l.map fun x => [f x]).flatten = l.map f
  | [] => rfl
  | a :: l => by simp [flatten_map_singleton_sl f l]

/-- **The rotations by a list of items** (`slRotItems`) on the scratch record: when the content spells the strings of
the items and then `L`, it spells `L` and then the strings of the items. -/
theorem sl_rotItems_chain (hK : K.DetachedLocal) (hdim : K.A.dim = Kt.dim) (PL : PassLaws Kt letters)
    (ops : KitFormOps K Kt letters bank Gen) (hrot : ops.rotInv = true) (M : MapClosure K.A.dim letters Gen)
    (hbl : ∀ s b, bank s b → (K.wire b).1 ∈ letters) {F : List (List ℕ × List (List RItem) × ℕ)} (hF : 0 < F.length)
    {forms₀ : List BVForm} {ws : WordProgram} (xs : List (ℕ × Bool)) (rf : Record × BVForm) (L : List Word)
    (hg : (Record.slScratch F 0 forms₀ rf).GState K Kt letters bank Gen)
    (hW : (Record.slScratch F 0 forms₀ rf).FaceW K 0 (xs.map (fun x => crossWord ws x.1 x.2) ++ L))
    (hp : ∃ more, rf.1.program = ws ++ more) (hx : ∀ x ∈ xs, x.1 < ws.length) :
    (Record.slScratch F 0 forms₀ (slRotItems ops xs rf)).GState K Kt letters bank Gen ∧
      (Record.slScratch F 0 forms₀ (slRotItems ops xs rf)).FaceW K 0 (L ++ xs.map (fun x => crossWord ws x.1 x.2)) ∧
      ∃ more, (slRotItems ops xs rf).1.program = ws ++ more := by
  obtain ⟨more, hmore⟩ := hp
  rw [slRotItems_scratch ops hF xs rf (slScratch_hn hg) (slScratch_hlt hg)]
  have hfi : 0 < (Record.slScratch F 0 forms₀ rf).faces.length := by rw [slScratch_faces_length]; exact hF
  have hW' : (Record.slScratch F 0 forms₀ rf).FaceW K 0
      ((xs.map fun x => [crossWord ws x.1 x.2]).flatten ++ L) := by
    rw [flatten_map_singleton_sl]; exact hW
  have hF₂ : List.Forall₂ (fun (x : List Word) (it : Item) => it.InProgram (Record.slScratch F 0 forms₀ rf).program ∧
      (∀ a, it = .wire a → a.1 ∈ letters) ∧ it.word (Record.slScratch F 0 forms₀ rf).program = x.flatten)
      (xs.map fun x => [crossWord ws x.1 x.2]) (xs.map fun x => Item.node x.1 x.2) := by
    rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff]
    refine List.forall₂_same.mpr fun x hxm => ⟨?_, fun a h => (by cases h), ?_⟩
    · show x.1 < rf.1.program.length
      rw [hmore, List.length_append]; have := hx x hxm; omega
    · show (Item.node x.1 x.2).word rf.1.program = _
      rw [Item.word_node_cross, hmore, crossWord_append_sl _ (hx x hxm)]; simp
  obtain ⟨g₁, f₁, -, ⟨m₁, -, hp₁⟩, -⟩ := Record.FaceW.rotItems hK hdim PL ops hrot M hbl _ _ _ L hg hfi hW' hF₂
  refine ⟨g₁, by rw [flatten_map_singleton_sl] at f₁; exact f₁, more ++ m₁, ?_⟩
  have : (Record.rotItems ops 0 (xs.map fun x => Item.node x.1 x.2) (Record.slScratch F 0 forms₀ rf)).program =
      (slRotItems ops xs rf).1.program := by
    rw [← slRotItems_scratch ops hF xs rf (slScratch_hn hg) (slScratch_hlt hg)]; rfl
  rw [← this, hp₁]
  show rf.1.program ++ m₁ = _
  rw [hmore, List.append_assoc]

/-! ## The box -/

/-- **The words of a content survive a new first face**, one place further. -/
theorem Record.FaceW.consFace {s s' : Record} (hg : s.GState K Kt letters bank Gen)
    (hg' : s'.GState K Kt letters bank Gen) (hext : s.Extends s') {x : List ℕ × List (List RItem) × ℕ}
    (hf : s'.faces = x :: s.faces) (hfo : ∀ h ∈ s.forms, h ∈ s'.forms) {fj : ℕ} {W : List Word}
    (h : s.FaceW K fj W) : s'.FaceW K (fj + 1) W := by
  obtain ⟨fm, hfo', S, G, hc, hm, hW, hG⟩ := h
  obtain ⟨hmem, hnode⟩ := Record.formOfNode_mem_node hfo'
  have hcon : s'.contentOf (fj + 1) = s.contentOf fj := by
    unfold Record.contentOf; rw [hf]; rfl
  obtain ⟨more, hmore⟩ := hext.program
  have hon := itemsOn_of_wellTyped hg.old.typed
  refine ⟨fm, ?_, S, G, ?_, ?_, ?_, ?_⟩
  · rw [hcon, ← hnode]; exact Record.FaceAt.formOfNode_of_mem hg'.formsNodup.1 (hfo fm hmem)
  · rw [exprLegs_extend hg.old.detached hext hg.old.backward hg.old.below hon _ (hg.sound fm hmem).1, hc]
  · rw [exprLegs_extend hg.old.detached hext hg.old.backward hg.old.below hon _ (hg.sound fm hmem).2.1, hm]
  · rw [hmore, hW, map_itemsWord_append_prog fun l hl x hx => (hG l hl x hx).1]
  · rw [hmore]; exact items_append_prog hG

theorem slBoxStep_scratch_eq (ops : KitFormOps K Kt letters bank Gen) (scale : ℕ → ℕ) (σ : Bool) (t : RTree) (N : ℕ)
    (F : List (List ℕ × List (List RItem) × ℕ)) (forms₀ : List BVForm) (rf : Record × BVForm) :
    Record.slScratch (([], [], 0) :: (Record.slScratch F 0 forms₀ rf).faces) 0 (forms₀ ++ [rf.2])
      (slBoxStep ops scale σ t N rf.1) =
      Record.slBoxFace ops scale σ t N (Record.slScratch F 0 forms₀ rf) := by
  rw [slBoxFace_eq_scratch ops scale σ t N _ ([], [], 0) ⟨rfl, rfl⟩]; rfl

theorem slUnitBox_scratch_eq (ops : KitFormOps K Kt letters bank Gen)
    (F : List (List ℕ × List (List RItem) × ℕ)) (forms₀ : List BVForm) (rf : Record × BVForm) :
    Record.slScratch (([], [], 0) :: (Record.slScratch F 0 forms₀ rf).faces) 0 (forms₀ ++ [rf.2])
      (slUnitBox ops rf.1) = Record.slUnitFace ops (Record.slScratch F 0 forms₀ rf) := by
  rw [slUnitFace_eq_scratch ops _ ([], [], 0) ⟨rfl, rfl⟩]; rfl

/-- **The box of a closed tree** (`slBoxOf`) on the scratch record, as a new first face: the invariants hold, the box
spells the dual items of the tree (nothing for a tree with no legs), and the content of the old face `0` keeps its
words at the face `1`. -/
theorem sl_boxOf_chain (ops : KitFormOps K Kt letters bank Gen) (M : MapClosure K.A.dim letters Gen)
    (hbl : ∀ s b, bank s b → (K.wire b).1 ∈ letters) (scale : ℕ → ℕ) (σ : Bool) (t : RTree) (N : ℕ)
    {F : List (List ℕ × List (List RItem) × ℕ)} {forms₀ : List BVForm} {rf : Record × BVForm}
    (hg : (Record.slScratch F 0 forms₀ rf).GState K Kt letters bank Gen)
    (ht : t.NodesBelow rf.1.program.length) (hN : bank σ N)
    (hsrc : (K.detached t rf.1.program N).src = [K.wire N])
    (hnat : NaturalVal Kt (NVal.smul (K.const (scale N)) (K.detached t rf.1.program N)))
    (hgen : Gen (NVal.smul (K.const (scale N)) (K.detached t rf.1.program N))) {l : List Item}
    (hitems : t.isEmptyEquality = false → t.items = some l)
    (htgt : t.isEmptyEquality = false → (K.detached t rf.1.program N).tgt = itemsWord rf.1.program (dualItems l))
    (hl : ∀ x ∈ dualItems l, x.InProgram rf.1.program ∧ x.word rf.1.program ≠ []) {W : List Word}
    (hW : (Record.slScratch F 0 forms₀ rf).FaceW K 0 W) :
    let X := ([], [], 0) :: (Record.slScratch F 0 forms₀ rf).faces
    (Record.slScratch X 0 (forms₀ ++ [rf.2]) (slBoxOf ops scale σ t N rf.1)).GState K Kt letters bank Gen ∧
      (Record.slScratch X 0 (forms₀ ++ [rf.2]) (slBoxOf ops scale σ t N rf.1)).FaceW K 0
        (if t.isEmptyEquality then [] else (dualItems l).map fun x => x.word rf.1.program) ∧
      (Record.slScratch X 0 (forms₀ ++ [rf.2]) (slBoxOf ops scale σ t N rf.1)).FaceW K 1 W ∧
      (∃ more, (slBoxOf ops scale σ t N rf.1).1.program = rf.1.program ++ more) := by
  intro X
  set s := Record.slScratch F 0 forms₀ rf with hs
  have hforms : ∀ h ∈ s.forms, h ∈ (forms₀ ++ [rf.2]) ++ [(slBoxOf ops scale σ t N rf.1).2] := fun h hh =>
    List.mem_append_left _ hh
  unfold slBoxOf
  by_cases hu : t.isEmptyEquality = true
  · simp only [hu, ↓reduceIte]
    rw [slUnitBox_scratch_eq]
    obtain ⟨g', f'⟩ := hg.unitFace ops M
    have hext : s.Extends (Record.slUnitFace ops s) :=
      ⟨⟨[], by simp [Record.slUnitFace, slUnitBox, Record.pushExprs_program]⟩,
        ⟨_, by simp only [Record.slUnitFace, slUnitBox]; exact Record.pushExprs_exprs _ _⟩⟩
    refine ⟨g', f', Record.FaceW.consFace hg g' hext rfl (fun h hh => List.mem_append_left _ hh) hW,
      ⟨[], by simp [slUnitBox, Record.pushExprs_program]⟩⟩
  · have hu' : t.isEmptyEquality = false := by simpa using hu
    simp only [hu', Bool.false_eq_true, ↓reduceIte]
    rw [slBoxStep_scratch_eq]
    obtain ⟨g', f'⟩ := hg.boxFace ops hbl scale σ t N ht hN hsrc hnat hgen (hitems hu') (htgt hu') hl
    have hext : s.Extends (Record.slBoxFace ops scale σ t N s) :=
      ⟨⟨[.letter (K.wire N).1 (K.wire N).2], by simp [Record.slBoxFace, slBoxStep, Record.pushExprs_program]⟩,
        ⟨_, by simp only [Record.slBoxFace, slBoxStep]; exact Record.pushExprs_exprs _ _⟩⟩
    refine ⟨g', f', Record.FaceW.consFace hg g' hext rfl (fun h hh => List.mem_append_left _ hh) hW,
      ⟨[.letter (K.wire N).1 (K.wire N).2], by simp [slBoxStep, Record.pushExprs_program]⟩⟩

/-! ## The regrouping -/

theorem flatten_eq_nil_of_ne {L : List Word} (h : L.flatten = []) (hne : ∀ w ∈ L, w ≠ []) : L = [] := by
  cases L with
  | nil => rfl
  | cons w L =>
    simp only [List.flatten_cons, List.append_eq_nil_iff] at h
    exact absurd h.1 (hne w List.mem_cons_self)

/-- **The regrouping of the box** (`slRegroup`) on the scratch record: when the box spells, in nonempty groups, the
duals of the strings of the entries `cs`, it then spells them one entry each; the content at the face `1` keeps its
words. -/
theorem sl_regroup_chain (hK : K.DetachedLocal) (hdim : K.A.dim = Kt.dim) (M : MapClosure K.A.dim letters Gen)
    {X : List (List ℕ × List (List RItem) × ℕ)} (hX : 2 ≤ X.length) {forms₀ : List BVForm} {rf : Record × BVForm}
    (hg : (Record.slScratch X 0 forms₀ rf).GState K Kt letters bank Gen) {ws : WordProgram}
    (hp : ∃ more, rf.1.program = ws ++ more) (cs : List (ℕ × Bool)) (hcs : ∀ x ∈ cs, x.1 < ws.length)
    {Wb W₁ : List Word} (hW : (Record.slScratch X 0 forms₀ rf).FaceW K 0 Wb) (hWne : ∀ w ∈ Wb, w ≠ [])
    (hWb : Wb.flatten = (cs.map fun x => WordNode.dualWord (crossWord ws x.1 x.2)).flatten)
    (h₁ : (Record.slScratch X 0 forms₀ rf).FaceW K 1 W₁) :
    (Record.slScratch X 0 forms₀ (slRegroup cs rf)).GState K Kt letters bank Gen ∧
      (Record.slScratch X 0 forms₀ (slRegroup cs rf)).FaceW K 0
        (cs.map fun x => WordNode.dualWord (crossWord ws x.1 x.2)) ∧
      (Record.slScratch X 0 forms₀ (slRegroup cs rf)).FaceW K 1 W₁ ∧
      ∃ more, (slRegroup cs rf).1.program = ws ++ more := by
  obtain ⟨more, hmore⟩ := hp
  have hX0 : 0 < X.length := by omega
  by_cases hc : cs = []
  · subst hc
    have hWb0 : Wb = [] := flatten_eq_nil_of_ne (by simpa using hWb) hWne
    subst hWb0
    exact ⟨hg, hW, h₁, more, by rw [slRegroup_program]; exact hmore⟩
  have hcs' : ∀ x ∈ cs, x.1 < rf.1.program.length := fun x hx => by
    rw [hmore, List.length_append]; have := hcs x hx; omega
  obtain ⟨nB, -, non, nne, nlt, nw, ⟨m, hm⟩, -⟩ := slRegroupNodes_spec (letters := letters) hK cs (r := rf.1) hg.old.backward
    hg.old.below hg.on hg.ne hcs'
  set nq := slRegroupNodes rf.1.program cs with hnq
  rw [slRegroup_scratch (slScratch_hn hg) hc]
  obtain ⟨g₁, hW₁⟩ := slScratch_ofProgram hg ⟨m, hm⟩ nB nne non
  set s₁ := Record.slScratch X 0 forms₀ ({ rf.1 with program := nq.2 }, rf.2) with hs₁
  have hfo : s₁.formOfNode (s₁.contentOf 0) = some rf.2 := slScratch_formOf hX0 (fun g h => slScratch_hn hg g h)
  have f₀ := hW₁ 0 hX0 Wb hW
  have f₁ := hW₁ 1 (by omega) W₁ h₁
  obtain ⟨fm, hfo', S, G, hc', hm', hWG, hG⟩ := f₀
  have hfm : fm = rf.2 := (Option.some.inj (hfo.symm.trans hfo')).symm
  subst hfm
  have hlen : nq.1.length = cs.length := by
    have := congrArg List.length nw; simpa using this
  have hqs : nq.1 ≠ [] := by
    intro e; rw [e] at hlen; exact hc (List.eq_nil_of_length_eq_zero hlen.symm)
  have hcw : ∀ x ∈ cs, crossWord rf.1.program x.1 x.2 = crossWord ws x.1 x.2 := fun x hx => by
    rw [hmore]; exact crossWord_append_sl _ (hcs x hx) _
  have hnw : nq.1.map s₁.program.word = cs.map fun x => WordNode.dualWord (crossWord ws x.1 x.2) := by
    show nq.1.map nq.2.word = _
    rw [nw]
    exact List.map_congr_left fun x hx => by rw [hcw x hx]
  have hTw : itemsWord s₁.program G.flatten = nq.1.flatMap s₁.program.word := by
    rw [itemsWord_flatten_map, ← hWG, hWb, List.flatMap_def, hnw]
  have hfi : 0 < s₁.faces.length := by rw [slScratch_faces_length]; exact hX0
  obtain ⟨g₂, f₂, hp₂, -, hst⟩ := g₁.slRegroupAt hdim M hfi hfo hc' hm' hqs (fun q hq => nlt q hq) hTw
  refine ⟨g₂, by rw [← hnw]; exact f₂, Record.FaceW.frame g₁ g₂ hst hfi (by omega)
    (by rw [slScratch_faces_length]; omega) f₁, more ++ m, ?_⟩
  rw [slRegroup_program, hm, hmore, List.append_assoc]

/-! ## The cups -/

theorem slCupChain_append (ws : WordProgram) :
    ∀ (l₁ l₂ : List (ℕ × ℕ × ℕ × Bool)) (rf : Record × BVForm),
      slCupChain ws (l₁ ++ l₂) rf = slCupChain ws l₂ (slCupChain ws l₁ rf)
  | [], _, _ => rfl
  | (_, _, _, _) :: l₁, l₂, _ => slCupChain_append ws l₁ l₂ _

/-- **One cup** (`slCupChain` of one cup) on the scratch record: placed after the groups `A`, it inserts the near and
the far side of its crossing; the content at the face `1` keeps its words. -/
theorem sl_cup_step (hK : K.DetachedLocal) (hdim : K.A.dim = Kt.dim) (PL : PassLaws Kt letters)
    (M : MapClosure K.A.dim letters Gen)
    {X : List (List ℕ × List (List RItem) × ℕ)} (hX : 2 ≤ X.length) {forms₀ : List BVForm} {rf : Record × BVForm}
    (hg : (Record.slScratch X 0 forms₀ rf).GState K Kt letters bank Gen) {ws : WordProgram}
    (hp : ∃ more, rf.1.program = ws ++ more) (c : ℕ × ℕ × ℕ × Bool) (hc : c.2.2.1 < ws.length)
    {A B W₁ : List Word} (hW : (Record.slScratch X 0 forms₀ rf).FaceW K 0 (A ++ B))
    (hk : c.2.1 = (A.map List.length).sum)
    (h₁ : (Record.slScratch X 0 forms₀ rf).FaceW K 1 W₁) (ws' : WordProgram) :
    (Record.slScratch X 0 forms₀ (slCupChain ws' [c] rf)).GState K Kt letters bank Gen ∧
      (Record.slScratch X 0 forms₀ (slCupChain ws' [c] rf)).FaceW K 0
        (A ++ [WordNode.dualWord (crossWord ws c.2.2.1 c.2.2.2), crossWord ws c.2.2.1 c.2.2.2] ++ B) ∧
      (Record.slScratch X 0 forms₀ (slCupChain ws' [c] rf)).FaceW K 1 W₁ ∧
      ∃ more, (slCupChain ws' [c] rf).1.program = ws ++ more := by
  obtain ⟨more, hmore⟩ := hp
  obtain ⟨z, k, p, inv⟩ := c
  simp only at hc hk ⊢
  have hX0 : 0 < X.length := by omega
  have hp' : p < rf.1.program.length := by rw [hmore, List.length_append]; omega
  obtain ⟨qB, -, qon, qne, qlt, qw, ⟨m, hm⟩, -⟩ :=
    slNear_spec (letters := letters) hK (r := rf.1) hg.old.backward hg.old.below hg.on hg.ne hp' inv
  set q := slNearNode rf.1.program p inv with hq
  obtain ⟨g₁, hW₁⟩ := slScratch_ofProgram hg ⟨m, hm⟩ qB qne qon
  set s₁ := Record.slScratch X 0 forms₀ ({ rf.1 with program := q.2 }, rf.2) with hs₁
  have hfi : 0 < s₁.faces.length := by rw [slScratch_faces_length]; exact hX0
  have hrw : slCupChain ws' [(z, k, p, inv)] rf = cupAtStep k q.1 ({ rf.1 with program := q.2 }, rf.2) := rfl
  rw [hrw, cupAtStep_scratch (rf := ({ rf.1 with program := q.2 }, rf.2)) hX0 (fun g h => slScratch_hn hg g h)]
  obtain ⟨g₂, f₂, -, hp₂, hst⟩ := Record.FaceW.cupFace g₁ hdim PL M hfi (hW₁ 0 hX0 _ hW) (P := q.1) qlt
  rw [← hk] at g₂ f₂ hp₂ hst
  have hw : s₁.program.word q.1 = WordNode.dualWord (crossWord ws p inv) := by
    show q.2.word q.1 = _
    rw [qw, hmore, crossWord_append_sl _ hc]
  rw [hw, dualWord_dualWord] at f₂
  refine ⟨g₂, f₂, Record.FaceW.frame g₁ g₂ hst hfi (by omega) (by rw [slScratch_faces_length]; omega)
    (hW₁ 1 (by omega) _ h₁), more ++ m, ?_⟩
  simp only [cupAtStep, Record.pushExprs_program]
  show q.2 = _
  rw [hm, hmore, List.append_assoc]

/-- **The cups of the peeled crossings** (`slCupChain` of `peelCups`) on the scratch record: when the box spells the
duals of the entries of `J` backwards, one entry each, and `I` peels to `J`, the box then spells the duals of the
entries of `I` backwards; the content at the face `1` keeps its words. -/
theorem sl_peelCups_chain (hK : K.DetachedLocal) (hdim : K.A.dim = Kt.dim) (PL : PassLaws Kt letters)
    (M : MapClosure K.A.dim letters Gen)
    {X : List (List ℕ × List (List RItem) × ℕ)} (hX : 2 ≤ X.length) {forms₀ : List BVForm} {ws ws' : WordProgram}
    {nm : Naming} {W₁ : List Word} {I J : List (RItem × (ℕ × Bool))} {T : List ((ℕ × ℕ × Bool) × ℕ)}
    (h : Peel ws nm I T J) (hal : ZAligned I) (hT : ∀ y ∈ T, y.1.2.1 < ws.length) :
    ∀ (rf : Record × BVForm), (Record.slScratch X 0 forms₀ rf).GState K Kt letters bank Gen →
      (∃ more, rf.1.program = ws ++ more) → (Record.slScratch X 0 forms₀ rf).FaceW K 0 (dualWords ws J) →
      (Record.slScratch X 0 forms₀ rf).FaceW K 1 W₁ →
      (Record.slScratch X 0 forms₀ (slCupChain ws' (peelCups T) rf)).GState K Kt letters bank Gen ∧
        (Record.slScratch X 0 forms₀ (slCupChain ws' (peelCups T) rf)).FaceW K 0 (dualWords ws I) ∧
        (Record.slScratch X 0 forms₀ (slCupChain ws' (peelCups T) rf)).FaceW K 1 W₁ ∧
        ∃ more, (slCupChain ws' (peelCups T) rf).1.program = ws ++ more := by
  induction h with
  | nil I => intro _ hg hp hW h₁; exact ⟨hg, hW, h₁, hp⟩
  | @cons I A B J T x k hI hk _ ih =>
    intro rf hg hp hW h₁
    subst hI hk
    have halAB : ZAligned (A ++ B) := fun z hz => hal z (by
      rcases List.mem_append.mp hz with h | h
      · exact List.mem_append_left _ (List.mem_append_left _ h)
      · exact List.mem_append_right _ h)
    have halB : ZAligned B := fun z hz => hal z (List.mem_append_right _ hz)
    obtain ⟨g₁, f₁, h₁', hp₁⟩ := ih halAB (fun y hy => hT y (List.mem_cons_of_mem _ hy)) rf hg hp hW h₁
    have e : peelCups ((x, (readingLegs ws nm (B.map Prod.fst)).length) :: T) =
        peelCups T ++ [(0, (readingLegs ws nm (B.map Prod.fst)).length, x.2.1, x.2.2)] := by
      simp [peelCups]
    rw [e, slCupChain_append]
    rw [dualWords_append] at f₁
    obtain ⟨g₂, f₂, h₂, hp₂⟩ := sl_cup_step hK hdim PL M hX g₁ hp₁ (0, (readingLegs ws nm (B.map Prod.fst)).length,
      x.2.1, x.2.2) (hT _ List.mem_cons_self) f₁ (dualWords_sum ws nm B halB).symm h₁' ws'
    refine ⟨g₂, ?_, h₂, hp₂⟩
    have hI : dualWords ws (A ++ [(nearItem x, (x.2.1, !x.2.2)), (farItem x, (x.2.1, x.2.2))] ++ B) =
        dualWords ws B ++ [WordNode.dualWord (crossWord ws x.2.1 x.2.2), crossWord ws x.2.1 x.2.2] ++
          dualWords ws A := by
      simp only [dualWords_append]
      simp [dualWords, dualWord_crossWord_not]
    rw [hI]; exact f₂

/-! ## The juxtaposition -/

/-- **The juxtaposition of the content with the box** (`slJuxtStep`) on the scratch record: on the scratch record of
the box over the faces of the content, with a longer program, the content spells its words and then those of the
box. -/
theorem sl_juxt_chain (hdim : K.A.dim = Kt.dim) (ops : KitFormOps K Kt letters bank Gen)
    (M : MapClosure K.A.dim letters Gen) (hbl : ∀ σ b, bank σ b → (K.wire b).1 ∈ letters)
    {F : List (List ℕ × List (List RItem) × ℕ)} (hF : 0 < F.length) {forms₀ : List BVForm} {rf rb : Record × BVForm}
    (hg : (Record.slScratch (([], [], 0) :: (Record.slScratch F 0 forms₀ rf).faces) 0 (forms₀ ++ [rf.2]) rb).GState
      K Kt letters bank Gen)
    {W₁ W₂ : List Word}
    (h₁ : (Record.slScratch (([], [], 0) :: (Record.slScratch F 0 forms₀ rf).faces) 0 (forms₀ ++ [rf.2]) rb).FaceW K 1 W₁)
    (h₂ : (Record.slScratch (([], [], 0) :: (Record.slScratch F 0 forms₀ rf).faces) 0 (forms₀ ++ [rf.2]) rb).FaceW K 0 W₂)
    {P : WordProgram} (hP : ∃ more, P = rb.1.program ++ more) (hB : Backward P) (hne : ∀ p < P.length, P.word p ≠ [])
    (hon : ∀ p < P.length, MagicBlocks.OnWord letters (P.word p)) :
    (Record.slScratch F 0 forms₀ (slJuxtStep ops rb.2 ({ rb.1 with program := P }, rf.2))).GState K Kt letters bank Gen ∧
      (Record.slScratch F 0 forms₀ (slJuxtStep ops rb.2 ({ rb.1 with program := P }, rf.2))).FaceW K 0 (W₁ ++ W₂) ∧
      ∃ more, (slJuxtStep ops rb.2 ({ rb.1 with program := P }, rf.2)).1.program = P ++ more := by
  have hn := slScratch_hn hg
  have hnd := hg.formsNodup.1
  simp only [Record.slScratch, List.map_append, List.map_cons, List.map_nil] at hnd
  have hnd₁ := (List.nodup_append.mp hnd).1
  have hn₁ : ∀ g ∈ forms₀, g.node ≠ rf.2.node := fun g hg' e =>
    (List.nodup_append.mp hnd₁).2.2 _ (List.mem_map_of_mem hg') _ (List.mem_singleton_self _) e
  have hn₂ : ∀ g ∈ forms₀, g.node ≠ rb.2.node := fun g hg' => hn g (List.mem_append_left _ hg')
  have h12 : rf.2.node ≠ rb.2.node := hn rf.2 (List.mem_append_right _ (List.mem_singleton_self _))
  have e := slJuxtStep_scratch ops hF (R := { rb.1 with program := P }) hn₁ hn₂ h12
  rw [e]
  obtain ⟨g₁, hW⟩ := slScratch_ofProgram hg hP hB hne hon
  have h2 : 2 ≤ (Record.slScratch (([], [], 0) :: F.modify 0 (fun f => (f.1, f.2.1, rf.2.node))) 0 (forms₀ ++ [rf.2])
      ({ rb.1 with program := P }, rb.2)).faces.length := by
    rw [slScratch_faces_length]; simp; omega
  obtain ⟨g₂, f₂, -, ⟨more, hm⟩, -⟩ := Record.FaceW.juxt g₁ hdim ops M hbl h2
    (hW 1 (by rw [List.length_cons, slScratch_faces_length]; omega) _ h₁)
    (hW 0 (by simp) _ h₂)
  refine ⟨g₂, f₂, more, ?_⟩
  have := congrArg Record.program e
  exact this.trans hm

/-! ## The closings of a block against its dual -/

theorem closeWord_not (ws : WordProgram) (p : ℕ) (inv : Bool) :
    closeWord ws p (!inv) = WordNode.dualWord (crossWord ws p inv) := by
  cases inv <;> simp [closeWord, crossWord, dualWord_dualWord]

theorem slLetters_eq_dual_sum (ws more : WordProgram) (xs : List (ℕ × Bool)) (hx : ∀ x ∈ xs, x.1 < ws.length) :
    slLetters (ws ++ more) xs = (((xs.map fun x => WordNode.dualWord (crossWord ws x.1 x.2)).reverse).map
      List.length).sum := by
  unfold slLetters itemsString
  rw [List.map_reverse, List.sum_reverse, List.length_flatMap, List.map_map]
  congr 1
  refine List.map_congr_left fun x hx' => ?_
  simp only [Function.comp_apply, length_dualWord']
  rw [crossWord_append_sl _ (hx x hx')]

/-- **The closings of a block against its dual** (`slCloseItems`) on the scratch record: when the content spells,
after groups of `i₀` letters, the duals of the strings of the items backwards and then their strings, the two are
taken out. -/
theorem sl_closeItems_chain (hdim : K.A.dim = Kt.dim) (PL : PassLaws Kt letters) (M : MapClosure K.A.dim letters Gen)
    {F : List (List ℕ × List (List RItem) × ℕ)} (hF : 0 < F.length) {forms₀ : List BVForm} {ws : WordProgram}
    (i₀ : ℕ) (N₀ C : List Word) (hN₀ : (N₀.map List.length).sum = i₀) :
    ∀ (xs : List (ℕ × Bool)) (rf : Record × BVForm), (∀ x ∈ xs, x.1 < ws.length) →
      (Record.slScratch F 0 forms₀ rf).GState K Kt letters bank Gen → (∃ more, rf.1.program = ws ++ more) →
      (Record.slScratch F 0 forms₀ rf).FaceW K 0 (N₀ ++ (xs.map fun x => WordNode.dualWord (crossWord ws x.1 x.2)).reverse ++
        xs.map (fun x => crossWord ws x.1 x.2) ++ C) →
      (Record.slScratch F 0 forms₀ (slCloseItems i₀ xs rf)).GState K Kt letters bank Gen ∧
        (Record.slScratch F 0 forms₀ (slCloseItems i₀ xs rf)).FaceW K 0 (N₀ ++ C) ∧
        ∃ more, (slCloseItems i₀ xs rf).1.program = ws ++ more
  | [], rf, _, hg, hp, hW => ⟨hg, by simp only [slCloseItems]; simpa using hW, hp⟩
  | x :: xs, rf, hx, hg, ⟨more, hmore⟩, hW => by
    have hfi : 0 < (Record.slScratch F 0 forms₀ rf).faces.length := by rw [slScratch_faces_length]; exact hF
    have hxl : x.1 < ws.length := hx x List.mem_cons_self
    have hps : x.1 < (Record.slScratch F 0 forms₀ rf).program.length := by
      show x.1 < rf.1.program.length
      rw [hmore, List.length_append]; omega
    set N := N₀ ++ (xs.map fun x => WordNode.dualWord (crossWord ws x.1 x.2)).reverse with hN
    have hcw : closeWord (Record.slScratch F 0 forms₀ rf).program x.1 (!x.2) =
        WordNode.dualWord (crossWord ws x.1 x.2) := by
      rw [closeWord_not]; show WordNode.dualWord (crossWord rf.1.program x.1 x.2) = _
      rw [hmore, crossWord_append_sl _ hxl]
    have hW' : (Record.slScratch F 0 forms₀ rf).FaceW K 0 (N ++
        [closeWord (Record.slScratch F 0 forms₀ rf).program x.1 (!x.2),
          WordNode.dualWord (closeWord (Record.slScratch F 0 forms₀ rf).program x.1 (!x.2))] ++
        (xs.map (fun x => crossWord ws x.1 x.2) ++ C)) := by
      rw [hcw, dualWord_dualWord]; simpa [hN, List.append_assoc] using hW
    obtain ⟨g₁, f₁, -, ⟨m₁, -, hp₁⟩, -⟩ := Record.FaceW.sbClose hg hdim PL M hfi hps (!x.2) hW'
    have hpos : (N.map List.length).sum = i₀ + slLetters rf.1.program xs := by
      rw [hN, List.map_append, List.sum_append, hN₀, hmore,
        slLetters_eq_dual_sum ws more xs fun y hy => hx y (List.mem_cons_of_mem _ hy)]
    have hstep : Record.slScratch F 0 forms₀ (closeStep (i₀ + slLetters rf.1.program xs)
        (slNearNode rf.1.program x.1 x.2).1 ({ rf.1 with program := (slNearNode rf.1.program x.1 x.2).2 }, rf.2)) =
        (Record.slScratch F 0 forms₀ rf).sbClose 0 (N.map List.length).sum x.1 (!x.2) := by
      rw [hpos]; exact closeStep_scratch hF (slScratch_hn hg) _ x.1 x.2
    rw [← hstep] at g₁ f₁ hp₁
    have hrw : slCloseItems i₀ (x :: xs) rf = slCloseItems i₀ xs (closeStep (i₀ + slLetters rf.1.program xs)
        (slNearNode rf.1.program x.1 x.2).1 ({ rf.1 with program := (slNearNode rf.1.program x.1 x.2).2 }, rf.2)) :=
      rfl
    rw [hrw]
    refine sl_closeItems_chain hdim PL M hF i₀ N₀ C hN₀ xs _ (fun y hy => hx y (List.mem_cons_of_mem _ hy)) g₁
      ⟨more ++ m₁, ?_⟩ (by simpa [hN, List.append_assoc] using f₁)
    rw [show (closeStep _ _ _).1.program = (Record.slScratch F 0 forms₀ (closeStep (i₀ + slLetters rf.1.program xs)
        (slNearNode rf.1.program x.1 x.2).1 ({ rf.1 with program := (slNearNode rf.1.program x.1 x.2).2 }, rf.2))).program
        from rfl, hp₁]
    show rf.1.program ++ m₁ = _
    rw [hmore, List.append_assoc]

/-! ## The closings of the removed crossings -/

theorem length_crossWord_node (ws : WordProgram) (p : ℕ) (inv : Bool) :
    (crossWord ws p inv).length = (ws.word p).length := by
  unfold crossWord; split <;> simp [length_dualWord']

/-- **The closings of the removed crossings** (`slStubCloses`) on the scratch record: when the content spells the
reading `its` item by item and the two sides of every removed crossing stand next to each other in it, the near side
reading the dual of the string of the crossing, once the earlier crossings are taken out (`SbClosesItems`), the
content then spells the reading without the removed crossings. -/
theorem sl_stubCloses_chain (hdim : K.A.dim = Kt.dim) (PL : PassLaws Kt letters) (M : MapClosure K.A.dim letters Gen)
    {F : List (List ℕ × List (List RItem) × ℕ)} (hF : 0 < F.length) {forms₀ : List BVForm} {ws : WordProgram}
    (V : RItem → Word) :
    ∀ (l : List (ℕ × ℕ × Bool)) (its : List RItem) (rf : Record × BVForm),
      (Record.slScratch F 0 forms₀ rf).GState K Kt letters bank Gen → (∃ more, rf.1.program = ws ++ more) →
      (∀ x ∈ l, x.2.1 < ws.length) → (Record.slScratch F 0 forms₀ rf).FaceW K 0 (its.map V) →
      (∀ x ∈ its, x.node < ws.length ∧ (V x).length = (ws.word x.node).length) → SbClosesItems ws V l its →
      (Record.slScratch F 0 forms₀ ((slStubCloses l its rf).1, (slStubCloses l its rf).2.1)).GState
          K Kt letters bank Gen ∧
        (Record.slScratch F 0 forms₀ ((slStubCloses l its rf).1, (slStubCloses l its rf).2.1)).FaceW K 0
          ((stubsFilter l its).map V) ∧
        ∃ more, (slStubCloses l its rf).1.program = ws ++ more
  | [], its, rf, hg, hp, _, hW, _, _ => ⟨hg, hW, hp⟩
  | (key, p, inv) :: rest, its, rf, hg, ⟨more, hmore⟩, hl, hW, hV,
      ⟨N, a, b, C, hits, hN, ha, hb, hC, hVa, hVb, hrest⟩ => by
    subst hits
    have hfi : 0 < (Record.slScratch F 0 forms₀ rf).faces.length := by rw [slScratch_faces_length]; exact hF
    have hpl : p < ws.length := hl _ List.mem_cons_self
    have hps : p < (Record.slScratch F 0 forms₀ rf).program.length := by
      show p < rf.1.program.length
      rw [hmore, List.length_append]; omega
    have hcw : closeWord (Record.slScratch F 0 forms₀ rf).program p (!inv) = closeWord ws p (!inv) := by
      show closeWord rf.1.program p (!inv) = _
      rw [hmore]; exact closeWord_append _ _ hpl _
    have hW' : (Record.slScratch F 0 forms₀ rf).FaceW K 0 (N.map V ++
        [closeWord (Record.slScratch F 0 forms₀ rf).program p (!inv),
          WordNode.dualWord (closeWord (Record.slScratch F 0 forms₀ rf).program p (!inv))] ++ C.map V) := by
      rw [hcw, ← hVa, show WordNode.dualWord (V a) = V b by rw [hVa, hVb]]; simpa [List.append_assoc] using hW
    obtain ⟨g₁, f₁, -, ⟨m₁, -, hp₁⟩, -⟩ := Record.FaceW.sbClose hg hdim PL M hfi hps (!inv) hW'
    have hpos : slLetters rf.1.program (((N ++ a :: b :: C).takeWhile fun it => decide (it.key ≠ key)).map
        fun it => ({ rf.1 with program := rf.1.program } : Record).slItemFlag it) = ((N.map V).map List.length).sum := by
      rw [takeWhile_split hN ha, slLetters, itemsString, List.length_flatMap, List.map_map, List.map_map]
      congr 1
      refine List.map_congr_left fun x hx => ?_
      have hx' := hV x (by simp [hx])
      simp only [Function.comp_apply]
      rw [length_crossWord_node, Record.slItemFlag_node, hmore, WordProgram.word_append _ _ hx'.1, hx'.2]
    have hstep : Record.slScratch F 0 forms₀ (closeStep (slLetters rf.1.program
        (((N ++ a :: b :: C).takeWhile fun it => decide (it.key ≠ key)).map
          fun it => ({ rf.1 with program := rf.1.program } : Record).slItemFlag it))
        (slNearNode rf.1.program p inv).1 ({ rf.1 with program := (slNearNode rf.1.program p inv).2 }, rf.2)) =
        (Record.slScratch F 0 forms₀ rf).sbClose 0 ((N.map V).map List.length).sum p (!inv) := by
      rw [hpos]; exact closeStep_scratch hF (slScratch_hn hg) _ p inv
    rw [← hstep] at g₁ f₁ hp₁
    have hrw : slStubCloses ((key, p, inv) :: rest) (N ++ a :: b :: C) rf =
        slStubCloses rest ((N ++ a :: b :: C).filter fun it => decide (it.key ≠ key))
          (closeStep (slLetters rf.1.program (((N ++ a :: b :: C).takeWhile fun it => decide (it.key ≠ key)).map
            fun it => ({ rf.1 with program := rf.1.program } : Record).slItemFlag it))
          (slNearNode rf.1.program p inv).1 ({ rf.1 with program := (slNearNode rf.1.program p inv).2 }, rf.2)) := rfl
    rw [hrw, filter_split hN ha hb hC]
    have hsf : stubsFilter ((key, p, inv) :: rest) (N ++ a :: b :: C) = stubsFilter rest (N ++ C) := by
      rw [stubsFilter, filter_split hN ha hb hC]
    rw [hsf]
    refine sl_stubCloses_chain hdim PL M hF V rest (N ++ C) _ g₁ ⟨more ++ m₁, ?_⟩
      (fun x hx => hl x (List.mem_cons_of_mem _ hx)) (by rw [List.map_append]; exact f₁)
      (fun x hx => hV x (by simp at hx ⊢; tauto)) hrest
    rw [show (closeStep _ _ _).1.program = (Record.slScratch F 0 forms₀ (closeStep (slLetters rf.1.program
        (((N ++ a :: b :: C).takeWhile fun it => decide (it.key ≠ key)).map
          fun it => ({ rf.1 with program := rf.1.program } : Record).slItemFlag it))
        (slNearNode rf.1.program p inv).1 ({ rf.1 with program := (slNearNode rf.1.program p inv).2 }, rf.2))).program
        from rfl, hp₁]
    show rf.1.program ++ m₁ = _
    rw [hmore, List.append_assoc]

/-! ## The retirement of a closed tree -/

theorem slLetters_append_sl (ws : WordProgram) (a b : List (ℕ × Bool)) :
    slLetters ws (a ++ b) = slLetters ws a + slLetters ws b := by
  simp [slLetters, itemsString, List.flatMap_append]

theorem slLetters_eq_of_map {ws : WordProgram} {a b : List (ℕ × Bool)}
    (h : a.map (fun x => crossWord ws x.1 x.2) = b.map (fun x => crossWord ws x.1 x.2)) :
    slLetters ws a = slLetters ws b := by
  unfold slLetters itemsString; rw [List.flatMap_def, List.flatMap_def, h]

theorem sum_dual_reverse (ws : WordProgram) (l : List (ℕ × Bool)) :
    (((l.map fun x => WordNode.dualWord (crossWord ws x.1 x.2)).reverse).map List.length).sum = slLetters ws l := by
  unfold slLetters itemsString
  rw [List.map_reverse, List.sum_reverse, List.length_flatMap, List.map_map]
  congr 1
  exact List.map_congr_left fun x _ => by simp [length_dualWord']

/-- The words that the content left by a retirement reads after `X`: the duals of the entries `Cr` backwards, or the
entries of an output list. -/
def slCoutWords (ws : WordProgram) (Cr : List (ℕ × Bool)) : Option (List (ℕ × Bool)) → List Word
  | none => Cr.reverse.map fun x => WordNode.dualWord (crossWord ws x.1 x.2)
  | some C => C.map fun x => crossWord ws x.1 x.2

theorem map_dual_toggle_sl (ws : WordProgram) (C : List (ℕ × Bool)) :
    (C.map fun x => (x.1, !x.2)).map (fun x => WordNode.dualWord (crossWord ws x.1 x.2)) =
      C.map fun x => crossWord ws x.1 x.2 := by
  rw [List.map_map]
  refine List.map_congr_left fun x _ => ?_
  exact dualWord_crossWord_not ws x.1 x.2

theorem flatten_map_cross_sl (ws : WordProgram) (C : List (ℕ × Bool)) :
    (C.map fun x => crossWord ws x.1 x.2).flatten = itemsString ws C := by
  unfold itemsString; rw [List.flatMap_def]

/-- **The retirement of a closed tree** (`slRetire`) on the scratch record: when the content spells the strings of the
items `V` and then the words `Xw` (of `nX` letters), and the contour of the closed tree before its normal form is
`Vc Cr` with `Vc` reading the strings of `V` item by item, the content then spells `Xw` and the duals of the entries
of `Cr`, backwards, one entry each. -/
theorem sl_retire_chain (hK : K.DetachedLocal) (hdim : K.A.dim = Kt.dim) (PL : PassLaws Kt letters)
    (ops : KitFormOps K Kt letters bank Gen) (hrot : ops.rotInv = true) (M : MapClosure K.A.dim letters Gen)
    (hbl : ∀ s b, bank s b → (K.wire b).1 ∈ letters) (scale : ℕ → ℕ) (σ : Bool) (t t₀ : RTree) (N : ℕ)
    (stubs : List (ℕ × ℕ × Bool)) (V : List (ℕ × Bool)) (nX : ℕ) (nm : Naming)
    {F : List (List ℕ × List (List RItem) × ℕ)} (hF : 0 < F.length) {forms₀ : List BVForm} {rf : Record × BVForm}
    (hg : (Record.slScratch F 0 forms₀ rf).GState K Kt letters bank Gen) {Xw : List Word}
    (hW : (Record.slScratch F 0 forms₀ rf).FaceW K 0 (V.map (fun x => crossWord rf.1.program x.1 x.2) ++ Xw))
    (hXw : (Xw.map List.length).sum = nX) (hV : ∀ x ∈ V, x.1 < rf.1.program.length)
    (ht : t.NodesBelow rf.1.program.length) (hN : bank σ N)
    (hsrc : (K.detached t rf.1.program N).src = [K.wire N])
    (hnat : NaturalVal Kt (NVal.smul (K.const (scale N)) (K.detached t rf.1.program N)))
    (hgen : Gen (NVal.smul (K.const (scale N)) (K.detached t rf.1.program N))) {l : List Item}
    (hitems : t.isEmptyEquality = false → t.items = some l)
    (htgt : t.isEmptyEquality = false → (K.detached t rf.1.program N).tgt = itemsWord rf.1.program (dualItems l))
    (hl : ∀ x ∈ dualItems l, x.InProgram rf.1.program ∧ x.word rf.1.program ≠ [])
    (hDet : t.isEmptyEquality = false →
      itemsWord rf.1.program (dualItems l) = WordNode.dualWord (itemsString rf.1.program t₀.clearStubs.contour))
    (hU : t.isEmptyEquality = true → t₀.clearStubs.contour = [])
    (ht₀ : t₀.NodesBelow rf.1.program.length) (hc₀ : ∀ x ∈ t₀.contour, x.1 < rf.1.program.length)
    (hc₀' : ∀ x ∈ t₀.clearStubs.contour, x.1 < rf.1.program.length)
    (hk : t₀.keys.Nodup) (hmine : stubs.filter (fun x => decide (x.1 ∈ t₀.keys)) = t₀.deadCross)
    {Vc Cr : List (ℕ × Bool)} (hcon : t₀.contour = Vc ++ Cr)
    (hVc : Vc.map (fun x => crossWord rf.1.program x.1 x.2) = V.map (fun x => crossWord rf.1.program x.1 x.2))
    (cf : Option (List (ℕ × Bool)))
    (hcf : ∀ C, cf = some C → (∀ x ∈ C, x.1 < rf.1.program.length) ∧
      itemsString rf.1.program C = WordNode.dualWord (itemsString rf.1.program Cr)) :
    (Record.slScratch F 0 forms₀ (slRetire ops scale σ t t₀ N stubs V nX cf rf)).GState K Kt letters bank Gen ∧
      (Record.slScratch F 0 forms₀ (slRetire ops scale σ t t₀ N stubs V nX cf rf)).FaceW K 0
        (Xw ++ slCoutWords rf.1.program Cr cf) ∧
      ∃ more, (slRetire ops scale σ t t₀ N stubs V nX cf rf).1.program = rf.1.program ++ more := by
  set ws := rf.1.program with hws
  set cw : ℕ × Bool → Word := fun x => crossWord ws x.1 x.2 with hcw
  -- the box
  obtain ⟨gb, fb, fb₁, ⟨mb, hmb⟩⟩ := sl_boxOf_chain ops M hbl scale σ t N hg ht hN hsrc hnat hgen hitems htgt hl hW
  set X := ([], [], 0) :: (Record.slScratch F 0 forms₀ rf).faces with hX
  have hX2 : 2 ≤ X.length := by rw [hX, List.length_cons, slScratch_faces_length]; omega
  set rb := slBoxOf ops scale σ t N rf.1 with hrb
  -- the regrouping
  set cs := t₀.clearStubs.contour.reverse with hcs
  have hcsl : ∀ x ∈ cs, x.1 < ws.length := fun x hx => hc₀' x (List.mem_reverse.mp hx)
  have hWb : (if t.isEmptyEquality then [] else (dualItems l).map fun x => x.word ws).flatten =
      (cs.map fun x => WordNode.dualWord (crossWord ws x.1 x.2)).flatten := by
    split
    · next hu => rw [hcs, hU hu]; rfl
    · next hu =>
      have hu' : t.isEmptyEquality = false := by simpa using hu
      rw [← List.flatMap_def, ← itemsWord, hDet hu', dualWord_itemsString_rev]
  have hWne : ∀ w ∈ (if t.isEmptyEquality then [] else (dualItems l).map fun x => x.word ws), w ≠ [] := by
    split
    · simp
    · intro w hw
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hw
      exact (hl x hx).2
  obtain ⟨gg, fg, fg₁, hpg⟩ := sl_regroup_chain hK hdim M hX2 gb ⟨mb, hmb⟩ cs hcsl fb hWne hWb fb₁
  set rbg := slRegroup cs rb with hrbg
  -- the cups
  have hpeel := RTree.peel ws nm t₀ [] []
  simp only [List.nil_append, List.append_nil] at hpeel
  have hT : ∀ y ∈ t₀.deadPeel ws nm [], y.1.2.1 < ws.length := fun y hy =>
    RTree.deadCross_node t₀ ht₀ y.1 (by rw [← RTree.deadPeel_fst ws nm t₀ []]; exact List.mem_map_of_mem hy)
  have hJ : dualWords ws t₀.clearStubs.zitems = cs.map fun x => WordNode.dualWord (crossWord ws x.1 x.2) := by
    rw [dualWords, RTree.zitems_snd]
  rw [← hJ] at fg
  obtain ⟨gc, fc, fc₁, hpc⟩ := sl_peelCups_chain hK hdim PL M hX2 (ws' := ws) hpeel (RTree.zitems_aligned t₀) hT rbg
    gg hpg fg fg₁
  have hsc : slCupChain ws (slStubCups ws t₀ stubs) rbg = slCupChain ws (peelCups (t₀.deadPeel ws nm [])) rbg :=
    slCupChain_snd ws ws _ _ (slStubCups_snd ws nm t₀ stubs hk hmine) rbg
  set rbc := slCupChain ws (slStubCups ws t₀ stubs) rbg with hrbc
  rw [← hsc] at gc fc fc₁ hpc
  -- the box reads the duals of the contour backwards
  have hdw : dualWords ws t₀.zitems = (Cr.reverse.map fun x => WordNode.dualWord (cw x)) ++
      (V.map fun x => WordNode.dualWord (cw x)).reverse := by
    rw [dualWords, RTree.zitems_snd, hcon, List.reverse_append, List.map_append]
    congr 1
    have := congrArg (fun L : List Word => (L.map WordNode.dualWord).reverse) hVc
    simp only [List.map_map] at this
    rw [List.map_reverse]
    exact this
  rw [hdw] at fc
  -- the regrouping along the output list
  have hout : (Record.slScratch X 0 (forms₀ ++ [rf.2]) (slRegroupOut V cf rbc)).GState K Kt letters bank Gen ∧
      (Record.slScratch X 0 (forms₀ ++ [rf.2]) (slRegroupOut V cf rbc)).FaceW K 0
        (slCoutWords ws Cr cf ++ (V.map fun x => WordNode.dualWord (cw x)).reverse) ∧
      (Record.slScratch X 0 (forms₀ ++ [rf.2]) (slRegroupOut V cf rbc)).FaceW K 1
        (V.map (fun x => crossWord ws x.1 x.2) ++ Xw) ∧
      ∃ more, (slRegroupOut V cf rbc).1.program = ws ++ more := by
    cases cf with
    | none => exact ⟨gc, fc, fc₁, hpc⟩
    | some C =>
      obtain ⟨hCl, hCs⟩ := hcf C rfl
      have hne₀ : ∀ x : ℕ × Bool, x.1 < ws.length → WordNode.dualWord (cw x) ≠ [] := fun x hx e' => by
        have := congrArg List.length e'
        rw [length_dualWord', length_crossWord_node] at this
        exact hg.ne x.1 hx (List.eq_nil_of_length_eq_zero this)
      have hcsl' : ∀ x ∈ (C.map fun x => (x.1, !x.2)) ++ V.reverse, x.1 < ws.length := fun x hx => by
        rcases List.mem_append.mp hx with hx | hx
        · obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx; exact hCl y hy
        · exact hV x (List.mem_reverse.mp hx)
      have hwords : ((C.map fun x => (x.1, !x.2)) ++ V.reverse).map (fun x => WordNode.dualWord (crossWord ws x.1 x.2)) =
          slCoutWords ws Cr (some C) ++ (V.map fun x => WordNode.dualWord (cw x)).reverse := by
        rw [List.map_append, map_dual_toggle_sl, List.map_reverse]; rfl
      obtain ⟨g₁, f₁, f₁', hp₁⟩ := sl_regroup_chain hK hdim M hX2 gc hpc _ hcsl' fc (fun w hw => by
          rcases List.mem_append.mp hw with hw | hw
          · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hw
            exact hne₀ x (hc₀ x (by rw [hcon]; exact List.mem_append_right _ (List.mem_reverse.mp hx)))
          · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp (List.mem_reverse.mp hw)
            exact hne₀ x (hV x hx))
        (by rw [hwords, List.flatten_append, List.flatten_append]
            simp only [slCoutWords]
            rw [flatten_map_cross_sl, hCs, dualWord_itemsString_rev]) fc₁
      rw [hwords] at f₁
      exact ⟨g₁, f₁, f₁', hp₁⟩
  obtain ⟨go, fo, fo₁, hpo⟩ := hout
  set rbo := slRegroupOut V cf rbc with hrbo
  -- the nodes of the block
  obtain ⟨mc, hmc⟩ := hpo
  have hVc' : ∀ x ∈ V, x.1 < rbo.1.program.length := fun x hx => by
    rw [hmc, List.length_append]; have := hV x hx; omega
  obtain ⟨nB, -, non, nne, nlt, nw, ⟨mn, hmn⟩, -⟩ := slRegroupNodes_spec (letters := letters) hK V (r := rbo.1)
    go.old.backward go.old.below go.on go.ne hVc'
  set nV := slRegroupNodes rbo.1.program V with hnV
  set V' := nV.1.map fun q => (q, true) with hV'
  set P₁ := nV.2 with hP₁
  have hP₁ws : ∃ more, P₁ = ws ++ more := ⟨mc ++ mn, by rw [hmn, hmc, List.append_assoc]⟩
  -- the juxtaposition
  obtain ⟨gj, fj, ⟨mj, hmj⟩⟩ := sl_juxt_chain hdim ops M hbl hF go fo₁ fo ⟨mn, hmn⟩ nB nne non
  set rj := slJuxtStep ops rbo.2 ({ rbo.1 with program := P₁ }, rf.2) with hrj
  -- the strings of the nodes of the block
  have hV'w : V'.map (fun x => crossWord P₁ x.1 x.2) = V.map cw := by
    have hcwr : ∀ x ∈ V, crossWord rbo.1.program x.1 x.2 = cw x := fun x hx => by
      rw [hmc]; exact crossWord_append_sl _ (hV x hx) _
    rw [hV', List.map_map]
    have e₁ : (nV.1.map ((fun x : ℕ × Bool => crossWord P₁ x.1 x.2) ∘ fun q => (q, true))) =
        (nV.1.map P₁.word).map WordNode.dualWord := by
      rw [List.map_map]; rfl
    rw [e₁, nw, List.map_map]
    exact List.map_congr_left fun x hx => by
      simp only [Function.comp_apply, dualWord_dualWord]; exact hcwr x hx
  have hV'l : ∀ x ∈ V', x.1 < P₁.length := fun x hx => by
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hx; exact nlt q hq
  have hP₁r : ∃ more, rj.1.program = P₁ ++ more := ⟨mj, hmj⟩
  -- the rotation by the block
  have fj' : (Record.slScratch F 0 forms₀ rj).FaceW K 0
      (V'.map (fun x => crossWord P₁ x.1 x.2) ++ (Xw ++ (slCoutWords ws Cr cf ++
        (V.map fun x => WordNode.dualWord (cw x)).reverse))) := by
    rw [hV'w, ← List.append_assoc]; exact fj
  obtain ⟨gr, fr, hpr⟩ := sl_rotItems_chain hK hdim PL ops hrot M hbl hF V' rj _ gj fj' hP₁r hV'l
  set rr := slRotItems ops V' rj with hrr
  -- the closings
  have hdV : (V.map fun x => WordNode.dualWord (cw x)).reverse =
      (V'.map fun x => WordNode.dualWord (crossWord P₁ x.1 x.2)).reverse := by
    congr 1
    have := congrArg (fun L : List Word => L.map WordNode.dualWord) hV'w
    simp only [List.map_map] at this
    exact this.symm
  have fr' : (Record.slScratch F 0 forms₀ rr).FaceW K 0
      ((Xw ++ slCoutWords ws Cr cf) ++
        (V'.map fun x => WordNode.dualWord (crossWord P₁ x.1 x.2)).reverse ++
        V'.map (fun x => crossWord P₁ x.1 x.2) ++ []) := by
    rw [List.append_nil, ← hdV]; simpa [List.append_assoc] using fr
  have hi₀ : (((Xw ++ slCoutWords ws Cr cf)).map List.length).sum =
      nX + (slLetters ws t₀.contour - slLetters ws V) := by
    rw [List.map_append, List.sum_append, hXw, hcon, slLetters_append_sl, slLetters_eq_of_map hVc]
    congr 1
    rw [Nat.add_sub_cancel_left]
    cases cf with
    | none =>
      simp only [slCoutWords, slLetters, itemsString, List.length_flatMap, List.map_map, List.map_reverse,
        List.sum_reverse, Function.comp_def, length_dualWord']
    | some C =>
      obtain ⟨-, hCs⟩ := hcf C rfl
      have : ((slCoutWords ws Cr (some C)).map List.length).sum = (itemsString ws C).length := by
        rw [← flatten_map_cross_sl, List.length_flatten]; rfl
      rw [this, hCs, length_dualWord']; rfl
  obtain ⟨gk, fk, hpk⟩ := sl_closeItems_chain hdim PL M hF (nX + (slLetters ws t₀.contour - slLetters ws V))
    _ [] hi₀ V' rr hV'l gr hpr fr'
  obtain ⟨mk, hmk⟩ := hpk
  obtain ⟨m₁, hm₁⟩ := hP₁ws
  have e : slRetire ops scale σ t t₀ N stubs V nX cf rf =
      slCloseItems (nX + (slLetters ws t₀.contour - slLetters ws V)) V' rr := rfl
  rw [List.append_nil] at fk
  rw [e]
  refine ⟨gk, fk, m₁ ++ mk, ?_⟩
  rw [hmk, hm₁, List.append_assoc]

end SymPlGH.Paper.Section14Record
