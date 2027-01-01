module

public import SymPlGH.Paper.Section14RecordPlusRunsEntranceLabelFold

/-!
# The labels of the steps of the entrance with forms

Each step of the entrance with forms writes a node whose expansion keeps the labels of its letters at every join, the
labels of its target letters being those of the ports of its items (`LabOf`, `LabIs`): a box, given that the codes of
its legs carry the labels of the ports of its word; a cup, a rotation, a juxtaposition, a fixed scalar; and a closing,
given that the two items it closes carry the labels of the cap.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record SymPlGH.Decision.Even.Open

variable {P : PlusData} {Cat : PlusCatalogue P} {K : RecordKit} {L : ℕ → Option (List Item × List Item)}
variable {W : Type} (pl : ℕ × Bool → ℕ → W) (mk : ℕ → W) (none₀ : W)

variable (Cat) in
/-- **A port of the expansion**: on the empty node, on a flattened node of the program, or on the leaf of a letter. -/
def PortOK (ws : WordProgram) (w : ℕ × Bool) : Prop :=
  w.1 = Cat.emptyAddr ws ∨ (∃ p < ws.length, w.1 = Cat.flatAddr ws p) ∨ ∃ a ∈ Cat.letters, w.1 = Cat.leafAddr ws a

variable (Cat) in
/-- **A leaf on ports of the expansion**, a marker on leaves of letters. -/
def LeafOK (ws : WordProgram) : CExpr P.R.signature → Prop
  | .identity w => PortOK Cat ws w
  | .cup w => PortOK Cat ws w
  | .cap w => PortOK Cat ws w
  | .table _ s t => (∃ a ∈ Cat.letters, s.1 = Cat.leafAddr ws a) ∧ ∃ a ∈ Cat.letters, t.1 = Cat.leafAddr ws a
  | _ => True

variable (Cat) in
/-- **An expression whose leaves lie on ports of the expansion.** -/
def LeavesOK (ws : WordProgram) (c : CExpr P.R.signature) : Prop := ∀ o, ∀ e ∈ leavesFrom c o, LeafOK Cat ws e.2

variable (Cat) in
/-- **The labels of an expansion with items**: its leaves lie on ports of the expansion; wherever its leaves are
numbered from, its joins keep the labels, and its target letters carry the labels of the ports of its items. -/
def LabOf (ws : WordProgram) (c : CExpr P.R.signature) (items : List Item) : Prop :=
  LeavesOK Cat ws c ∧ ∀ (o : ℕ) (lf : ℕ → Option (CExpr P.R.signature)), AgreeLf lf c o →
    JoinsPres lf pl mk none₀ (Cat.plusProgram ws) c o ∧
    (tgtL (Cat.plusProgram ws) c o).map (leafLab lf pl mk none₀) =
      portLetters pl (Cat.plusProgram ws) (Cat.ports ws items)

variable (Cat K L) in
/-- **A node with its items, an anchored state with labels.** -/
def LabIs (r : Record) (i : ℕ) (items : List Item) : Prop :=
  NodeIs Cat K L r i items ∧ ∀ c, EL Cat K L r i = some c → LabOf Cat pl mk none₀ r.program c items

variable (Cat K L) in
/-- **The juxtaposition of a state with labels and a cup.** -/
def JCLab (r : Record) (i : ℕ) (items : List Item) (p : ℕ) : Prop :=
  JCIs Cat K L r i items p ∧ ∀ c, EL Cat K L r i = some (.tensor c (.cup (Cat.flatAddr r.program p, false))) →
    LabOf Cat pl mk none₀ r.program c items

variable {pl mk none₀}

theorem LabIs.ext {r r' : Record} (h : Extends r r') {i : ℕ} {items : List Item}
    (hn : LabIs Cat K L pl mk none₀ r i items) : LabIs Cat K L pl mk none₀ r' i items := by
  refine ⟨hn.1.ext h, fun c hc => ?_⟩
  obtain ⟨es, rfl⟩ := h
  rw [EL_push_lt r es hn.1.1] at hc
  rw [Record.pushExprs_program]
  exact hn.2 c hc

section Leaves

variable {ws : WordProgram}

theorem LeavesOK.tensor {f g : CExpr P.R.signature} (hf : LeavesOK Cat ws f) (hg : LeavesOK Cat ws g) :
    LeavesOK Cat ws (.tensor f g) := by
  intro o e he
  simp only [leavesFrom, List.mem_append] at he
  rcases he with he | he
  · exact hf _ e he
  · exact hg _ e he

theorem LeavesOK.comp {f g : CExpr P.R.signature} (hf : LeavesOK Cat ws f) (hg : LeavesOK Cat ws g) :
    LeavesOK Cat ws (.comp f g) := by
  intro o e he
  simp only [leavesFrom, List.mem_append] at he
  rcases he with he | he
  · exact hf _ e he
  · exact hg _ e he

theorem leavesOK_identity {w : ℕ × Bool} (h : PortOK Cat ws w) : LeavesOK Cat ws (.identity w) := by
  intro o e he; simp [leavesFrom] at he; subst he; exact h

theorem leavesOK_cup {w : ℕ × Bool} (h : PortOK Cat ws w) : LeavesOK Cat ws (.cup w) := by
  intro o e he; simp [leavesFrom] at he; subst he; exact h

theorem leavesOK_cap {w : ℕ × Bool} (h : PortOK Cat ws w) : LeavesOK Cat ws (.cap w) := by
  intro o e he; simp [leavesFrom] at he; subst he; exact h

theorem leavesOK_occ (k : Fin P.R.signature.coupons) : LeavesOK Cat ws (.occ k) := by
  intro o e he; simp [leavesFrom] at he; subst he; trivial

theorem portOK_empty (b : Bool) : PortOK Cat ws (Cat.emptyAddr ws, b) := Or.inl rfl

theorem portOK_node {p : ℕ} (hp : p < ws.length) (b : Bool) : PortOK Cat ws (Cat.flatAddr ws p, b) :=
  Or.inr (Or.inl ⟨p, hp, rfl⟩)

theorem leavesOK_idPorts : ∀ ps : List (ℕ × Bool), (∀ w ∈ ps, PortOK Cat ws w) → LeavesOK Cat ws (Cat.idPorts ws ps)
  | [], _ => leavesOK_identity (portOK_empty false)
  | [w], h => leavesOK_identity (h w (by simp))
  | w :: v :: ps, h => (leavesOK_identity (h w (by simp))).tensor
      (leavesOK_idPorts (v :: ps) (fun w' hw' => h w' (by simp at hw' ⊢; tauto)))

theorem portOK_ports {items : List Item} (h : ∀ it ∈ items, it.InProgram ws) :
    ∀ w ∈ Cat.ports ws items, PortOK Cat ws w := by
  intro w hw
  simp only [PlusCatalogue.ports, List.mem_flatMap] at hw
  obtain ⟨it, hit, hw⟩ := hw
  cases it with
  | node i b =>
    simp only [PlusCatalogue.itemPorts, List.mem_singleton] at hw
    subst hw
    exact portOK_node (h _ hit) b
  | wire a =>
    simp only [PlusCatalogue.itemPorts, List.mem_map] at hw
    obtain ⟨l, hl, rfl⟩ := hw
    exact Or.inr (Or.inr ⟨l, Cat.wl_listed a l hl, rfl⟩)

theorem leavesOK_readsAt (i : ℕ) : ∀ (off : ℕ) (v : Word), (∀ a ∈ v, a ∈ Cat.letters) →
    LeavesOK Cat ws (Cat.readsAt ws (Cat.legTag ws i 0) off v)
  | off, [], _ => leavesOK_identity (portOK_empty false)
  | off, a :: v, h => by
    refine LeavesOK.tensor ?_ (leavesOK_readsAt i (off + 1) v (fun a' ha' => h a' (by simp [ha'])))
    intro o e he
    simp [leavesFrom, PlusCatalogue.legTag] at he
    subst he
    have ha := h a (by simp)
    exact ⟨⟨a, ha, rfl⟩, ⟨a, ha, rfl⟩⟩

end Leaves

theorem ports_cons_node (ws : WordProgram) (q : ℕ) (b : Bool) (rest : List Item) :
    Cat.ports ws (Item.node q b :: rest) = (Cat.flatAddr ws q, b) :: Cat.ports ws rest := by
  simp [PlusCatalogue.ports, PlusCatalogue.itemPorts]

/-- **The labels of a cup.** -/
theorem labOf_cup (ws : WordProgram) (hs : DualSymm (Cat.plusProgram ws) pl) {p : ℕ} (hp : p < ws.length) :
    LabOf Cat pl mk none₀ ws (.cup (Cat.flatAddr ws p, false)) [Item.node p false, Item.node p true] := by
  refine ⟨leavesOK_cup (portOK_node hp false), ?_⟩
  intro o lf h
  refine ⟨joinsPres_cup _ _, ?_⟩
  rw [labels_cup _ o h]
  have hdr := dual_range (portLab := pl) hs (Cat.flatAddr ws p) false
  simp only [Bool.not_false] at hdr
  simp only [PlusCatalogue.ports, PlusCatalogue.itemPorts, List.flatMap_cons, List.flatMap_nil, List.append_nil]
  rw [show [(Cat.flatAddr ws p, false)] ++ [(Cat.flatAddr ws p, true)] =
    [(Cat.flatAddr ws p, false)] ++ [(Cat.flatAddr ws p, true)] from rfl, portLetters_append, portLetters_single,
    portLetters_single, hdr]

/-- **The labels of a juxtaposition.** -/
theorem labOf_tensor {ws : WordProgram} {x y : CExpr P.R.signature} {l₁ l₂ : List Item}
    (hx : LabOf Cat pl mk none₀ ws x l₁) (hy : LabOf Cat pl mk none₀ ws y l₂) :
    LabOf Cat pl mk none₀ ws (.tensor x y) (l₁ ++ l₂) := by
  refine ⟨hx.1.tensor hy.1, ?_⟩
  intro o lf h
  obtain ⟨j1, t1⟩ := hx.2 o lf h.tleft
  obtain ⟨j2, t2⟩ := hy.2 (o + leafCount x) lf h.tright
  refine ⟨joinsPres_tensor j1 j2, ?_⟩
  rw [tgtL_tensor, List.map_append, t1, t2, ports_append', portLetters_append]

section Steps

variable (banks : List ℕ) (base₀ : ℕ)

theorem boxStep_lab (R Lo : Option ℕ) (tag t : ℕ) (g : List ℕ) (r : Record) (k : Fin P.R.signature.coupons)
    (hk : Cat.fixed t (legWord r.program []) (legWord r.program g) = some k)
    (hg : ∀ q ∈ g, (r.program.word q).length = 1)
    (hbox : portLetters pl (Cat.plusProgram r.program) (Cat.ports r.program (g.map (Item.node · false))) =
      (List.range (Cat.flatW (legWord r.program g)).length).map fun j => mk (legCode (r.exprs.length + 1) 0 j)) :
    LabIs Cat K L pl mk none₀ (boxStep banks base₀ R Lo tag t g r).1 (boxStep banks base₀ R Lo tag t g r).2.node
      (g.map (Item.node · false)) := by
  refine ⟨boxStep_is banks base₀ R Lo tag t g r k hk hg, fun c hc => ?_⟩
  have e1 : (boxStep banks base₀ R Lo tag t g r).1 =
      r.pushExprs ([.fixedMap tag (bankNodes banks base₀ R Lo) g] ++ .fixed t [] g :: []) := rfl
  have e2 : (boxStep banks base₀ R Lo tag t g r).2.node =
      r.exprs.length + [ENode.fixedMap tag (bankNodes banks base₀ R Lo) g].length := rfl
  rw [e1, e2, EL_push_mid, nodePlus_box K L _ _ t g k hk] at hc
  simp only [List.length_singleton, Option.some.injEq] at hc
  subst hc
  rw [e1, Record.pushExprs_program]
  have hlet : ∀ a ∈ Cat.flatW (legWord r.program g), a ∈ Cat.letters := by
    intro a ha
    simp only [PlusCatalogue.flatW, List.mem_flatMap] at ha
    obtain ⟨b, -, hb⟩ := ha
    exact Cat.wl_listed b a hb
  refine ⟨(leavesOK_identity (portOK_empty false)).comp ((leavesOK_occ k).comp (leavesOK_readsAt _ _ _ hlet)), ?_⟩
  intro o lf h
  set ws := r.program
  obtain ⟨hin, hout⟩ := Cat.fixed_words t _ _ k hk
  have hE : portWordAt (Cat.plusProgram ws) (Cat.emptyAddr ws, false) = [] := by
    simp [portWordAt, Cat.word_emptyAddr ws]
  have hv : ∀ a ∈ Cat.flatW (legWord ws g), (portWordAt (Cat.plusProgram ws) (Cat.leafAddr ws a, true)).length = 1 := by
    intro a ha
    have hal : a ∈ Cat.letters := by
      simp only [PlusCatalogue.flatW, List.mem_flatMap] at ha
      obtain ⟨b, -, hb⟩ := ha
      exact Cat.wl_listed b a hb
    simp [portWordAt, Cat.word_leafAddr ws a hal, WordNode.dualWord]
  have hin' : P.R.signature.input k = [] := by simp [hin, legWord]
  have hout' : (P.R.signature.output k).length = (Cat.flatW (legWord ws g)).length := by
    simp [hout, PlusCatalogue.flatW]
  obtain ⟨j, t'⟩ := labels_box (Cat := Cat) (ws := ws) (portLab := pl) (mk := mk) (none₀ := none₀) (r.exprs.length + 1)
    hE _ hv k hin' hout' o h
  exact ⟨j, t'.trans hbox.symm⟩

variable {Kt : OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}
  (ops : KitFormOps K Kt letters bank Gen)

theorem rotStep_lab (p : ℕ) {rf : Record × BVForm} {q : ℕ} {b : Bool} {rest : List Item}
    (hs : DualSymm (Cat.plusProgram rf.1.program) pl)
    (hn : LabIs Cat K L pl mk none₀ rf.1 rf.2.node (Item.node q b :: rest)) (hA : Agree K L (rotStep ops p 1 rf).1) :
    LabIs Cat K L pl mk none₀ (rotStep ops p 1 rf).1 (rotStep ops p 1 rf).2.node (rest ++ [Item.node q b]) := by
  refine ⟨rotStep_is ops p hn.1 hA, fun c hc => ?_⟩
  obtain ⟨hi, hl, ho, x, hx, hst⟩ := hn.1
  have hlab := hn.2 x hx
  set a : List ENode := [rotSideNode ops true (rf.1.program.word p) p rf.2.right,
    rotSideNode ops false (rf.1.program.word p) p rf.2.left, .rotMap rf.1.exprs.length (rf.1.exprs.length + 1) rf.2.map 1,
    .scalar (ops.rotConst rf.2.right rf.2.left (rf.1.program.word p)) (rf.1.exprs.length + 2)]
  have e1 : (rotStep ops p 1 rf).1 = rf.1.pushExprs (a ++ ENode.rotate rf.2.node 1 :: []) := rfl
  have e2 : (rotStep ops p 1 rf).2.node = rf.1.exprs.length + a.length := rfl
  have hw : (rf.1.program.word q).length = 1 := by
    have := ho (Item.node q b) (by simp); cases b <;> simpa [Item.word, WordNode.dualWord] using this
  have hL : L rf.2.node = some ([], Item.node q b :: rest) := by
    rw [hA _ (by rw [e1]; simp [Record.pushExprs_length]; omega), e1, exprLegs_pushExprs_lt K _ _ hi, hl]
  rw [e1, e2, EL_push_mid, nodePlus_rotate K L _ _ rf.2.node (by rw [EL_push_lt _ _ hi]; exact hx) hL hw] at hc
  simp only [Option.some.injEq] at hc
  subst hc
  rw [e1, Record.pushExprs_program]
  have hq : q < rf.1.program.length := ho.inProgram (Item.node q b) (by simp)
  have hrest : ∀ it ∈ rest ++ [Item.node q b], it.InProgram rf.1.program := fun it h => by
    rcases List.mem_append.mp h with h | h
    · exact ho.inProgram it (by simp [h])
    · simp only [List.mem_singleton] at h; subst h; exact hq
  have hpr : Cat.ports rf.1.program rest ++ [(Cat.flatAddr rf.1.program q, b)] =
      Cat.ports rf.1.program (rest ++ [Item.node q b]) := by simp [PlusCatalogue.ports, PlusCatalogue.itemPorts]
  refine ⟨(leavesOK_cup (portOK_node hq _)).comp (((leavesOK_identity (portOK_node hq _)).tensor
    (hlab.1.tensor (leavesOK_identity (portOK_node hq _)))).comp ((leavesOK_cap (portOK_node hq _)).tensor
      (by rw [hpr]; exact leavesOK_idPorts _ (portOK_ports hrest)))), ?_⟩
  intro o lf h
  have hxs : runSrc (Cat.plusProgram rf.1.program) x (o + 1 + 1) = [] := by
    obtain ⟨-, π, hπ, -⟩ := hst (o + 1 + 1)
    exact hπ.src
  have := labels_rot (Cat := Cat) (ws := rf.1.program) hs h hxs (fun h' => by
    rw [← ports_cons_node]; exact hlab.2 _ lf h')
  refine ⟨this.1, ?_⟩
  rw [this.2, ports_append']
  simp [PlusCatalogue.ports, PlusCatalogue.itemPorts]

theorem scalarStep_lab (c : ℕ) {rf : Record × BVForm} {items : List Item}
    (hn : LabIs Cat K L pl mk none₀ rf.1 rf.2.node items) :
    LabIs Cat K L pl mk none₀ (scalarStep c rf).1 (scalarStep c rf).2.node items := by
  refine ⟨scalarStep_is c hn.1, fun x hx => ?_⟩
  obtain ⟨hi, -, -, -, -, -⟩ := hn.1
  have e1 : (scalarStep c rf).1 = rf.1.pushExprs ([.scalar c rf.2.map] ++ ENode.scalar c rf.2.node :: []) := rfl
  have e2 : (scalarStep c rf).2.node = rf.1.exprs.length + [ENode.scalar c rf.2.map].length := rfl
  rw [e1, e2, EL_push_mid, nodePlus_scalar, EL_push_lt _ _ hi] at hx
  rw [e1, Record.pushExprs_program]
  exact hn.2 x hx

theorem juxtStep_lab (f₁ : BVForm) {rf : Record × BVForm} {l₁ l₂ : List Item}
    (h₁ : LabIs Cat K L pl mk none₀ rf.1 f₁.node l₁) (h₂ : LabIs Cat K L pl mk none₀ rf.1 rf.2.node l₂) :
    LabIs Cat K L pl mk none₀ (juxtStep banks base₀ ops f₁ rf).1 (juxtStep banks base₀ ops f₁ rf).2.node (l₁ ++ l₂) := by
  refine ⟨juxtStep_is banks base₀ ops f₁ h₁.1 h₂.1, fun c hc => ?_⟩
  obtain ⟨hi₁, -, -, x₁, hx₁, -⟩ := h₁.1
  obtain ⟨hi₂, -, -, x₂, hx₂, -⟩ := h₂.1
  obtain ⟨e1, e2⟩ := juxtStep_eq banks base₀ ops f₁ rf
  rw [e1, e2, EL_push_mid, nodePlus_juxt K L _ _ _ _ (by rw [EL_push_lt _ _ hi₁]; exact hx₁)
    (by rw [EL_push_lt _ _ hi₂]; exact hx₂)] at hc
  simp only [Option.some.injEq] at hc
  subst hc
  rw [e1, Record.pushExprs_program]
  exact labOf_tensor (h₁.2 x₁ hx₁) (h₂.2 x₂ hx₂)

theorem juxtCup_lab (f₁ : BVForm) {rf : Record × BVForm} {l₁ : List Item} {p : ℕ}
    (h₁ : LabIs Cat K L pl mk none₀ rf.1 f₁.node l₁) (h₂ : CupIs Cat K L rf.1 rf.2.node p) :
    JCLab Cat K L pl mk none₀ (juxtStep banks base₀ ops f₁ rf).1 (juxtStep banks base₀ ops f₁ rf).2.node l₁ p := by
  refine ⟨juxtCup_is banks base₀ ops f₁ h₁.1 h₂, fun c hc => ?_⟩
  obtain ⟨hi₁, -, -, x₁, hx₁, -⟩ := h₁.1
  obtain ⟨hi₂, -, -, -, hx₂⟩ := h₂
  obtain ⟨e1, e2⟩ := juxtStep_eq banks base₀ ops f₁ rf
  rw [e1, e2, EL_push_mid, nodePlus_juxt K L _ _ _ _ (by rw [EL_push_lt _ _ hi₁]; exact hx₁)
    (by rw [EL_push_lt _ _ hi₂]; exact hx₂)] at hc
  simp only [Option.some.injEq, CExpr.tensor.injEq] at hc
  obtain ⟨rfl, -⟩ := hc
  rw [e1, Record.pushExprs_program]
  exact h₁.2 _ hx₁

theorem closeStep_lab (i p : ℕ) {rf : Record × BVForm} {c1 d1 d2 : List Item}
    (hn : LabIs Cat K L pl mk none₀ rf.1 rf.2.node (c1 ++ d1 ++ d2)) (hA : Agree K L (closeStep i p rf).1)
    (hi : i = c1.length) (hp : p < rf.1.program.length)
    (hd1 : itemsWord rf.1.program d1 = rf.1.program.word p ++ WordNode.dualWord (rf.1.program.word p))
    (hd1L : portLetters pl (Cat.plusProgram rf.1.program) (Cat.ports rf.1.program d1) =
      capLabels (Cat.plusProgram rf.1.program) pl (Cat.flatAddr rf.1.program p, true)) :
    LabIs Cat K L pl mk none₀ (closeStep i p rf).1 (closeStep i p rf).2.node (c1 ++ d2) := by
  refine ⟨closeStep_is i p hn.1 hA hi hp hd1, fun c hc => ?_⟩
  obtain ⟨hj, hl, ho, x, hx, -⟩ := hn.1
  have e1 : (closeStep i p rf).1 = rf.1.pushExprs ([.close rf.2.map i p] ++ ENode.close rf.2.node i p :: []) := rfl
  have e2 : (closeStep i p rf).2.node = rf.1.exprs.length + [ENode.close rf.2.map i p].length := rfl
  have hod : OneLetter rf.1.program (d1 ++ d2) := fun it h => ho it (by
    rcases List.mem_append.mp h with h | h <;> simp [h])
  have hod1 : OneLetter rf.1.program d1 := fun it h => ho it (by simp [h])
  have hld1 : d1.length = 2 * (rf.1.program.word p).length := by
    rw [← length_itemsWord_ones _ d1 hod1, hd1, List.length_append, length_dualWord']; ring
  have hc' : splitItems rf.1.program i (c1 ++ d1 ++ d2) = some (c1, d1 ++ d2) := by
    rw [splitItems_ones _ i _ ho (by simp; omega), hi, List.append_assoc, List.take_left, List.drop_left]
  have hd : splitItems rf.1.program (2 * (rf.1.program.word p).length) (d1 ++ d2) = some (d1, d2) := by
    rw [splitItems_ones _ _ _ hod (by simp; omega), ← hld1, List.take_left, List.drop_left]
  have hL : L rf.2.node = some ([], c1 ++ d1 ++ d2) := by
    rw [hA _ (by rw [e1]; simp [Record.pushExprs_length]; omega), e1, exprLegs_pushExprs_lt K _ _ hj, hl]
  rw [e1, e2, EL_push_mid, nodePlus_close K L _ _ rf.2.node i p (by rw [EL_push_lt _ _ hj]; exact hx) hL hc' hd] at hc
  simp only [Option.some.injEq] at hc
  subst hc
  rw [e1, Record.pushExprs_program]
  have hlab := hn.2 x hx
  refine ⟨hlab.1.comp ((leavesOK_idPorts _ (portOK_ports fun it h => ho.inProgram it (by simp [h]))).tensor
    ((leavesOK_cap (portOK_node hp _)).tensor
      (leavesOK_idPorts _ (portOK_ports fun it h => ho.inProgram it (by simp [h]))))), ?_⟩
  intro o lf h
  exact labels_close (Cat := Cat) (ws := rf.1.program) (d1 := d1) h (fun h' => hlab.2 o lf h') hd1L

theorem closeCup_lab (i p : ℕ) {rf : Record × BVForm} {l₀ : List Item} {it : Item} {p' : ℕ}
    (hs : DualSymm (Cat.plusProgram rf.1.program) pl)
    (hn : JCLab Cat K L pl mk none₀ rf.1 rf.2.node (l₀ ++ [it]) p') (hA : Agree K L (closeStep i p rf).1)
    (hi : i = l₀.length) (hp : p < rf.1.program.length)
    (hd1 : itemsWord rf.1.program [it, Item.node p' false] =
      rf.1.program.word p ++ WordNode.dualWord (rf.1.program.word p))
    (hd1L : portLetters pl (Cat.plusProgram rf.1.program) (Cat.ports rf.1.program [it, Item.node p' false]) =
      capLabels (Cat.plusProgram rf.1.program) pl (Cat.flatAddr rf.1.program p, true)) :
    LabIs Cat K L pl mk none₀ (closeStep i p rf).1 (closeStep i p rf).2.node (l₀ ++ [Item.node p' true]) := by
  refine ⟨closeCup_is i p hn.1 hA hi hp hd1, fun c hc => ?_⟩
  obtain ⟨hj, hl, ho, hp', hw', x, hx, -⟩ := hn.1
  have e1 : (closeStep i p rf).1 = rf.1.pushExprs ([.close rf.2.map i p] ++ ENode.close rf.2.node i p :: []) := rfl
  have e2 : (closeStep i p rf).2.node = rf.1.exprs.length + [ENode.close rf.2.map i p].length := rfl
  have hwt : (it.word rf.1.program).length = 1 := ho it (by simp)
  have hwp : (rf.1.program.word p).length = 1 := by
    have h2 : (itemsWord rf.1.program [it, Item.node p' false]).length = 2 := by
      simp only [itemsWord, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.length_append, hwt]
      simp [Item.word, hw']
    have h3 : (rf.1.program.word p ++ WordNode.dualWord (rf.1.program.word p)).length =
        2 * (rf.1.program.word p).length := by
      simp [length_dualWord']; ring
    rw [hd1, h3] at h2
    omega
  have hall : OneLetter rf.1.program (l₀ ++ [it] ++ [Item.node p' false, Item.node p' true]) := by
    intro j hj
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hj
    rcases hj with (hj | hj) | hj | hj
    · exact ho j (by simp [hj])
    · subst hj; exact hwt
    · subst hj; simpa [Item.word] using hw'
    · subst hj; simpa [Item.word, WordNode.dualWord] using hw'
  have hc' : splitItems rf.1.program i (l₀ ++ [it] ++ [Item.node p' false, Item.node p' true]) =
      some (l₀, [it, Item.node p' false, Item.node p' true]) := by
    rw [splitItems_ones _ i _ hall (by simp; omega), hi]; simp
  have hd : splitItems rf.1.program (2 * (rf.1.program.word p).length) [it, Item.node p' false, Item.node p' true] =
      some ([it, Item.node p' false], [Item.node p' true]) := by
    rw [splitItems_ones _ _ _ (fun j hj => hall j (by simp at hj ⊢; tauto)) (by simp; omega), hwp]; rfl
  have hL : L rf.2.node = some ([], l₀ ++ [it] ++ [Item.node p' false, Item.node p' true]) := by
    rw [hA _ (by rw [e1]; simp [Record.pushExprs_length]; omega), e1, exprLegs_pushExprs_lt K _ _ hj, hl]
  rw [e1, e2, EL_push_mid, nodePlus_close K L _ _ rf.2.node i p (by rw [EL_push_lt _ _ hj]; exact hx) hL hc' hd] at hc
  simp only [Option.some.injEq] at hc
  subst hc
  rw [e1, Record.pushExprs_program]
  have hlab := hn.2 x hx
  have h1 := leavesOK_idPorts _ (portOK_ports (ws := rf.1.program) (Cat := Cat) (items := l₀)
    fun j h => ho.inProgram j (by simp [h]))
  have h2 := leavesOK_idPorts _ (portOK_ports (ws := rf.1.program) (Cat := Cat) (items := [Item.node p' true])
    fun j h => by simp only [List.mem_singleton] at h; subst h; exact hp')
  refine ⟨(hlab.1.tensor (leavesOK_cup (portOK_node hp' _))).comp
    (h1.tensor ((leavesOK_cap (portOK_node hp _)).tensor h2)), ?_⟩
  intro o lf h
  exact labels_closeCup (Cat := Cat) (ws := rf.1.program) hs (it := it) h
    (fun h' => hlab.2 o lf h') hd1L

variable (Cat pl mk) in
/-- **The codes of the legs of the boxes carry the labels of the ports of their words.** -/
def MkBox (r : Record) : Prop :=
  ∀ (i t : ℕ) (g : List ℕ), r.exprs[i]? = some (ENode.fixed t [] g) → (∀ q ∈ g, (r.program.word q).length = 1) →
    portLetters pl (Cat.plusProgram r.program) (Cat.ports r.program (g.map (Item.node · false))) =
      (List.range (Cat.flatW (legWord r.program g)).length).map fun j => mk (legCode i 0 j)

theorem MkBox.of_extends {r r' : Record} (h : Extends r r') (hM : MkBox Cat pl mk r') : MkBox Cat pl mk r := by
  obtain ⟨es, rfl⟩ := h
  intro i t g hi hg
  have := hM i t g (by
    rw [Record.pushExprs_exprs, List.getElem?_append_left (List.getElem?_eq_some_iff.mp hi).1]; exact hi)
    (by rw [Record.pushExprs_program]; exact hg)
  rwa [Record.pushExprs_program] at this

theorem boxStep_labM (banks : List ℕ) (base₀ : ℕ) (R Lo : Option ℕ) (tag t : ℕ) (g : List ℕ) (r : Record)
    (k : Fin P.R.signature.coupons)
    (hk : Cat.fixed t (legWord r.program []) (legWord r.program g) = some k)
    (hg : ∀ q ∈ g, (r.program.word q).length = 1) (hM : MkBox Cat pl mk (boxStep banks base₀ R Lo tag t g r).1) :
    LabIs Cat K L pl mk none₀ (boxStep banks base₀ R Lo tag t g r).1 (boxStep banks base₀ R Lo tag t g r).2.node
      (g.map (Item.node · false)) := by
  have e1 : (boxStep banks base₀ R Lo tag t g r).1 =
      r.pushExprs ([.fixedMap tag (bankNodes banks base₀ R Lo) g] ++ .fixed t [] g :: []) := rfl
  have := hM (r.exprs.length + 1) t g (by rw [e1, Record.pushExprs_exprs]; simp)
    (by rw [e1, Record.pushExprs_program]; exact hg)
  rw [e1, Record.pushExprs_program] at this
  exact boxStep_lab banks base₀ R Lo tag t g r k hk hg this

end Steps

end SymPlGH.Paper.Section14Record
