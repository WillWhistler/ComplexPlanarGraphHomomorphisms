module

public import SymPlGH.Paper.Section14RecordPlusRunsEntranceNodes
public import SymPlGH.Paper.Section14RecordEntranceFormsSound
public import SymPlGH.Paper.Section14RecordPlusCloseFold
public import SymPlGH.Paper.Section14RecordPushExprs

/-!
# The strands of the steps of the entrance with forms

The record of the entrance with forms is written by steps (a box, a cup, a rotation, a juxtaposition, a closing, a
fixed scalar), each appending nodes to the expressions. The expansion with markers of a node depends only on the nodes
before it, read with the items of the final record (`EL`). Each step writes its node with its items, and its expansion
is an anchored state (`NodeIs`); the cup of the first corner is a cup (`CupIs`), and the juxtaposition of a state with
a cup (`JCIs`) is closed at their junction into an anchored state.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record SymPlGH.Decision.Even.Open

variable {P : PlusData} (Cat : PlusCatalogue P) (K : RecordKit) (L : ℕ → Option (List Item × List Item))

/-! ## The expansion of a node from the nodes before it -/

/-- **The expansion with markers of the node `i`** of a record, read with the items `L`. -/
def EL (r : Record) (i : ℕ) : Option (CExpr P.R.signature) :=
  (Cat.plusFrom r.program (Cat.legTag r.program) K L 0 [] r.exprs).getD i none

theorem plusFrom_append' (ws : WordProgram) (leg : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature) :
    ∀ (a b : List ENode) (i : ℕ) (acc : List (Option (CExpr P.R.signature))),
      Cat.plusFrom ws leg K L i acc (a ++ b) = Cat.plusFrom ws leg K L (i + a.length) (Cat.plusFrom ws leg K L i acc a) b
  | [], b, i, acc => rfl
  | e :: a, b, i, acc => by
      simp only [List.cons_append, PlusCatalogue.plusFrom, List.length_cons]
      rw [plusFrom_append' ws leg a b (i + 1)]
      congr 1; omega

theorem length_plusFrom' (ws : WordProgram) (leg : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature) :
    ∀ (es : List ENode) (i : ℕ) (acc : List (Option (CExpr P.R.signature))),
      (Cat.plusFrom ws leg K L i acc es).length = acc.length + es.length :=
  fun es i acc => plusFrom_length Cat ws leg K L i acc es

variable {Cat K L}

theorem EL_push_lt (r : Record) (es : List ENode) {i : ℕ} (hi : i < r.exprs.length) :
    EL Cat K L (r.pushExprs es) i = EL Cat K L r i := by
  simp only [EL, Record.pushExprs_exprs, Record.pushExprs_program, plusFrom_append', Nat.zero_add]
  rw [plusFrom_prefix Cat _ _ K L _ _ es i (by rw [length_plusFrom']; simpa using hi)]

theorem EL_push_mid (r : Record) (a : List ENode) (e : ENode) (b : List ENode) :
    EL Cat K L (r.pushExprs (a ++ e :: b)) (r.exprs.length + a.length) =
      Cat.nodePlus r.program (Cat.legTag r.program) K L (EL Cat K L (r.pushExprs a)) (r.exprs.length + a.length) e := by
  rw [Record.pushExprs_snoc, EL_push_lt _ b (by simp [Record.pushExprs_length, Record.pushExpr])]
  have hlen : (r.pushExprs a).exprs.length = r.exprs.length + a.length := Record.pushExprs_length r a
  simp only [EL, Record.pushExpr, Record.pushExprs_program, plusFrom_append', Nat.zero_add]
  rw [← hlen]
  simp only [PlusCatalogue.plusFrom]
  rw [List.getD_eq_getElem _ _ (by rw [List.length_append, length_plusFrom']; simp),
    List.getElem_append_right (by rw [length_plusFrom']; simp)]
  simp only [length_plusFrom', List.length_nil, Nat.zero_add, Nat.sub_self, List.getElem_cons_zero]
  congr 1
  funext j
  simp only [EL, Record.pushExprs_program]

/-! ## The items agree -/

variable (K L) in
/-- **The items `L` agree with those of the record** on its nodes. -/
def Agree (r : Record) : Prop := ∀ i < r.exprs.length, L i = r.exprLegs K i

theorem Agree.of_extends {r r' : Record} (h : Extends r r') (hA : Agree K L r') : Agree K L r := by
  obtain ⟨es, rfl⟩ := h
  intro i hi
  rw [hA i (by simp [Record.pushExprs_length]; omega), exprLegs_pushExprs_lt K r es hi]

/-! ## Nodes, cups and juxtapositions with a cup -/

variable (Cat K L) in
/-- **A node with its items whose expansion is an anchored state.** -/
def NodeIs (r : Record) (i : ℕ) (items : List Item) : Prop :=
  i < r.exprs.length ∧ r.exprLegs K i = some ([], items) ∧ OneLetter r.program items ∧
    ∃ c, EL Cat K L r i = some c ∧ AState (Cat.plusProgram r.program) c (flatLenItems (Cat := Cat) (ws := r.program) items)

variable (Cat K L) in
/-- **A cup of the node `p`** with its items. -/
def CupIs (r : Record) (i p : ℕ) : Prop :=
  i < r.exprs.length ∧ r.exprLegs K i = some ([], [Item.node p false, Item.node p true]) ∧ p < r.program.length ∧
    (r.program.word p).length = 1 ∧ EL Cat K L r i = some (.cup (Cat.flatAddr r.program p, false))

variable (Cat K L) in
/-- **The juxtaposition of an anchored state and the cup of the node `p`.** -/
def JCIs (r : Record) (i : ℕ) (items : List Item) (p : ℕ) : Prop :=
  i < r.exprs.length ∧ r.exprLegs K i = some ([], items ++ [Item.node p false, Item.node p true]) ∧
    OneLetter r.program items ∧ p < r.program.length ∧ (r.program.word p).length = 1 ∧
    ∃ c, EL Cat K L r i = some (.tensor c (.cup (Cat.flatAddr r.program p, false))) ∧
      AState (Cat.plusProgram r.program) c (flatLenItems (Cat := Cat) (ws := r.program) items)

theorem NodeIs.ext {r r' : Record} (h : Extends r r') {i : ℕ} {items : List Item} (hn : NodeIs Cat K L r i items) :
    NodeIs Cat K L r' i items := by
  obtain ⟨es, rfl⟩ := h
  obtain ⟨hi, hl, ho, c, hc, hs⟩ := hn
  refine ⟨by simp [Record.pushExprs_length]; omega, by rw [exprLegs_pushExprs_lt K r es hi, hl], ?_, c, ?_, ?_⟩
  · rw [Record.pushExprs_program]; exact ho
  · rw [EL_push_lt r es hi, hc]
  · rw [Record.pushExprs_program]; exact hs

theorem CupIs.ext {r r' : Record} (h : Extends r r') {i p : ℕ} (hn : CupIs Cat K L r i p) : CupIs Cat K L r' i p := by
  obtain ⟨es, rfl⟩ := h
  obtain ⟨hi, hl, hp, hw, hc⟩ := hn
  refine ⟨by simp [Record.pushExprs_length]; omega, by rw [exprLegs_pushExprs_lt K r es hi, hl], ?_, ?_, ?_⟩
  · rw [Record.pushExprs_program]; exact hp
  · rw [Record.pushExprs_program]; exact hw
  · rw [EL_push_lt r es hi, hc, Record.pushExprs_program]

/-! ## The steps -/

section Steps

variable (banks : List ℕ) (base₀ : ℕ)

theorem itemsWord_nodes' (ws : WordProgram) (g : List ℕ) : itemsWord ws (g.map (Item.node · false)) = legWord ws g := by
  induction g with
  | nil => rfl
  | cons q g ih => simp only [List.map_cons, itemsWord, List.flatMap_cons, legWord] at ih ⊢; rw [ih]; rfl

theorem boxStep_is (R Lo : Option ℕ) (tag t : ℕ) (g : List ℕ) (r : Record) (k : Fin P.R.signature.coupons)
    (hk : Cat.fixed t (legWord r.program []) (legWord r.program g) = some k)
    (hg : ∀ q ∈ g, (r.program.word q).length = 1) :
    NodeIs Cat K L (boxStep banks base₀ R Lo tag t g r).1 (boxStep banks base₀ R Lo tag t g r).2.node
      (g.map (Item.node · false)) := by
  have e1 : (boxStep banks base₀ R Lo tag t g r).1 =
      r.pushExprs ([.fixedMap tag (bankNodes banks base₀ R Lo) g] ++ .fixed t [] g :: []) := rfl
  have e2 : (boxStep banks base₀ R Lo tag t g r).2.node = r.exprs.length + [ENode.fixedMap tag (bankNodes banks base₀ R Lo) g].length := rfl
  rw [e1, e2]
  refine ⟨by simp [Record.pushExprs_length], ?_, ?_,
    Cat.wrapOcc r.program (Cat.legTag r.program (r.exprs.length + 1) 0) k [] (Cat.flatW (legWord r.program g)), ?_, ?_⟩
  · rw [exprLegs_pushExprs_mid]; rfl
  · rw [Record.pushExprs_program]
    exact oneLetter_nodes hg
  · rw [EL_push_mid, nodePlus_box K L _ _ t g k hk]; rfl
  · rw [Record.pushExprs_program, flatLenItems, itemsWord_nodes']
    exact aState_box _ t g k hk

theorem cupStep_is (p : ℕ) (r : Record) (hp : p < r.program.length) (hw : (r.program.word p).length = 1) :
    CupIs Cat K L (cupStep p r).1 (cupStep p r).2.node p := by
  have e1 : (cupStep p r).1 = r.pushExprs ([.cup p] ++ .cup p :: []) := rfl
  have e2 : (cupStep p r).2.node = r.exprs.length + [ENode.cup p].length := rfl
  rw [e1, e2]
  refine ⟨by simp [Record.pushExprs_length], ?_, by rw [Record.pushExprs_program]; exact hp,
    by rw [Record.pushExprs_program]; exact hw, ?_⟩
  · rw [exprLegs_pushExprs_mid]; rfl
  · rw [EL_push_mid, nodePlus_cup, Record.pushExprs_program]

theorem flatLenItems_comm (ws : WordProgram) (a b : List Item) :
    flatLenItems (Cat := Cat) (ws := ws) (a ++ b) = flatLenItems (Cat := Cat) (ws := ws) (b ++ a) := by
  rw [flatLenItems_append, flatLenItems_append]; omega

theorem splitItems_one (ws : WordProgram) {it : Item} {rest : List Item} (h : OneLetter ws (it :: rest)) :
    splitItems ws 1 (it :: rest) = some ([it], rest) :=
  splitItems_ones ws 1 (it :: rest) h (by simp)

variable {Kt : OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}
  (ops : KitFormOps K Kt letters bank Gen)

theorem rotStep_is (p : ℕ) {rf : Record × BVForm} {q : ℕ} {b : Bool} {rest : List Item}
    (hn : NodeIs Cat K L rf.1 rf.2.node (Item.node q b :: rest)) (hA : Agree K L (rotStep ops p 1 rf).1) :
    NodeIs Cat K L (rotStep ops p 1 rf).1 (rotStep ops p 1 rf).2.node (rest ++ [Item.node q b]) := by
  obtain ⟨hi, hl, ho, x, hx, hs⟩ := hn
  set a : List ENode := [rotSideNode ops true (rf.1.program.word p) p rf.2.right,
    rotSideNode ops false (rf.1.program.word p) p rf.2.left, .rotMap rf.1.exprs.length (rf.1.exprs.length + 1) rf.2.map 1,
    .scalar (ops.rotConst rf.2.right rf.2.left (rf.1.program.word p)) (rf.1.exprs.length + 2)]
  have e1 : (rotStep ops p 1 rf).1 = rf.1.pushExprs (a ++ ENode.rotate rf.2.node 1 :: []) := rfl
  have e2 : (rotStep ops p 1 rf).2.node = rf.1.exprs.length + a.length := rfl
  have hw : (rf.1.program.word q).length = 1 := by
    have := ho (Item.node q b) (by simp); cases b <;> simpa [Item.word, WordNode.dualWord] using this
  have hq : q < rf.1.program.length := (ho.inProgram) (Item.node q b) (by simp)
  have hrest : ∀ it ∈ rest, it.InProgram rf.1.program := fun it h => ho.inProgram it (by simp [h])
  have hL : L rf.2.node = some ([], Item.node q b :: rest) := by
    rw [hA _ (by rw [e1]; simp [Record.pushExprs_length]; omega), e1, exprLegs_pushExprs_lt K _ _ hi, hl]
  rw [e1, e2]
  refine ⟨by simp [Record.pushExprs_length], ?_, ?_, rotExpr (Cat := Cat) (ws := rf.1.program) x q b rest, ?_, ?_⟩
  · rw [exprLegs_pushExprs_mid]
    simp only [ENode.legs, exprLegs_pushExprs_lt K _ _ hi, hl, Option.bind_some, if_true, splitItems_one _ ho,
      Option.map_some]
  · rw [Record.pushExprs_program]
    intro it hit
    rcases List.mem_append.mp hit with h | h
    · exact ho it (by simp [h])
    · simp only [List.mem_singleton] at h; subst h; exact ho _ (by simp)
  · rw [EL_push_mid]
    exact nodePlus_rotate K L _ _ rf.2.node (by rw [EL_push_lt _ _ hi]; exact hx) hL hw
  · rw [Record.pushExprs_program, flatLenItems_comm]
    exact aState_rot hq hrest hs

theorem scalarStep_is (c : ℕ) {rf : Record × BVForm} {items : List Item}
    (hn : NodeIs Cat K L rf.1 rf.2.node items) :
    NodeIs Cat K L (scalarStep c rf).1 (scalarStep c rf).2.node items := by
  obtain ⟨hi, hl, ho, x, hx, hs⟩ := hn
  have e1 : (scalarStep c rf).1 = rf.1.pushExprs ([.scalar c rf.2.map] ++ ENode.scalar c rf.2.node :: []) := rfl
  have e2 : (scalarStep c rf).2.node = rf.1.exprs.length + [ENode.scalar c rf.2.map].length := rfl
  rw [e1, e2]
  refine ⟨by simp [Record.pushExprs_length], ?_, by rw [Record.pushExprs_program]; exact ho, x, ?_,
    by rw [Record.pushExprs_program]; exact hs⟩
  · rw [exprLegs_pushExprs_mid]
    simp only [ENode.legs, exprLegs_pushExprs_lt K _ _ hi, hl]
  · rw [EL_push_mid, nodePlus_scalar, EL_push_lt _ _ hi, hx]

/-- The nodes that a juxtaposition writes before the node of the juxtaposition. -/
def juxtPre (f₁ : BVForm) (rf : Record × BVForm) : List ENode :=
  [.fixedMap (ops.gatherTag f₁.right f₁.left rf.2.right rf.2.left)
    (bankNodes banks base₀ (ops.gatherR f₁.right f₁.left rf.2.right rf.2.left)
      (ops.gatherL f₁.right f₁.left rf.2.right rf.2.left))
    (bankNodes banks base₀ f₁.right f₁.left ++ bankNodes banks base₀ rf.2.right rf.2.left),
    .mtensor f₁.map rf.2.map, .mcomp rf.1.exprs.length (rf.1.exprs.length + 1),
    .scalar (ops.gatherConst f₁.right f₁.left rf.2.right rf.2.left) (rf.1.exprs.length + 1 + 1)]

theorem juxtStep_eq (f₁ : BVForm) (rf : Record × BVForm) :
    (juxtStep banks base₀ ops f₁ rf).1 = rf.1.pushExprs (juxtPre banks base₀ ops f₁ rf ++ ENode.juxt f₁.node rf.2.node :: []) ∧
    (juxtStep banks base₀ ops f₁ rf).2.node = rf.1.exprs.length + (juxtPre banks base₀ ops f₁ rf).length := by
  refine ⟨?_, by simp [juxtStep, juxtPre, Record.pushExpr]⟩
  simp only [juxtStep, juxtNodes, juxtPre, Record.pushExpr, List.length_append, List.length_singleton]
  rfl

theorem juxtStep_is (f₁ : BVForm) {rf : Record × BVForm} {l₁ l₂ : List Item}
    (h₁ : NodeIs Cat K L rf.1 f₁.node l₁) (h₂ : NodeIs Cat K L rf.1 rf.2.node l₂) :
    NodeIs Cat K L (juxtStep banks base₀ ops f₁ rf).1 (juxtStep banks base₀ ops f₁ rf).2.node (l₁ ++ l₂) := by
  obtain ⟨hi₁, hl₁, ho₁, x₁, hx₁, hs₁⟩ := h₁
  obtain ⟨hi₂, hl₂, ho₂, x₂, hx₂, hs₂⟩ := h₂
  obtain ⟨e1, e2⟩ := juxtStep_eq banks base₀ ops f₁ rf
  rw [e1, e2]
  refine ⟨by simp [Record.pushExprs_length], ?_, by rw [Record.pushExprs_program]; exact ho₁.append ho₂,
    .tensor x₁ x₂, ?_, ?_⟩
  · rw [exprLegs_pushExprs_mid]
    simp only [ENode.legs, exprLegs_pushExprs_lt K _ _ hi₁, exprLegs_pushExprs_lt K _ _ hi₂, hl₁, hl₂,
      Option.bind_some, Option.map_some, List.append_nil]
  · rw [EL_push_mid]
    exact nodePlus_juxt K L _ _ _ _ (by rw [EL_push_lt _ _ hi₁]; exact hx₁) (by rw [EL_push_lt _ _ hi₂]; exact hx₂)
  · rw [Record.pushExprs_program, flatLenItems_append]
    exact hs₁.tensor hs₂

theorem juxtCup_is (f₁ : BVForm) {rf : Record × BVForm} {l₁ : List Item} {p : ℕ}
    (h₁ : NodeIs Cat K L rf.1 f₁.node l₁) (h₂ : CupIs Cat K L rf.1 rf.2.node p) :
    JCIs Cat K L (juxtStep banks base₀ ops f₁ rf).1 (juxtStep banks base₀ ops f₁ rf).2.node l₁ p := by
  obtain ⟨hi₁, hl₁, ho₁, x₁, hx₁, hs₁⟩ := h₁
  obtain ⟨hi₂, hl₂, hp, hw, hx₂⟩ := h₂
  obtain ⟨e1, e2⟩ := juxtStep_eq banks base₀ ops f₁ rf
  rw [e1, e2]
  refine ⟨by simp [Record.pushExprs_length], ?_, by rw [Record.pushExprs_program]; exact ho₁,
    by rw [Record.pushExprs_program]; exact hp, by rw [Record.pushExprs_program]; exact hw, x₁, ?_, ?_⟩
  · rw [exprLegs_pushExprs_mid]
    simp only [ENode.legs, exprLegs_pushExprs_lt K _ _ hi₁, exprLegs_pushExprs_lt K _ _ hi₂, hl₁, hl₂,
      Option.bind_some, Option.map_some, List.append_nil]
  · rw [EL_push_mid, Record.pushExprs_program]
    exact nodePlus_juxt K L _ _ _ _ (by rw [EL_push_lt _ _ hi₁]; exact hx₁) (by rw [EL_push_lt _ _ hi₂]; exact hx₂)
  · rw [Record.pushExprs_program]; exact hs₁

theorem length_flatW_close (ws : WordProgram) (p : ℕ) :
    (Cat.flatW (ws.word p ++ WordNode.dualWord (ws.word p))).length = 2 * (Cat.flatW (ws.word p)).length := by
  rw [Cat.flatW_append, List.length_append, length_flatW_dualWord]; ring

theorem closeStep_is (i p : ℕ) {rf : Record × BVForm} {c1 d1 d2 : List Item}
    (hn : NodeIs Cat K L rf.1 rf.2.node (c1 ++ d1 ++ d2)) (hA : Agree K L (closeStep i p rf).1)
    (hi : i = c1.length) (hp : p < rf.1.program.length)
    (hd1 : itemsWord rf.1.program d1 = rf.1.program.word p ++ WordNode.dualWord (rf.1.program.word p)) :
    NodeIs Cat K L (closeStep i p rf).1 (closeStep i p rf).2.node (c1 ++ d2) := by
  obtain ⟨hj, hl, ho, x, hx, hs⟩ := hn
  have e1 : (closeStep i p rf).1 = rf.1.pushExprs ([.close rf.2.map i p] ++ ENode.close rf.2.node i p :: []) := rfl
  have e2 : (closeStep i p rf).2.node = rf.1.exprs.length + [ENode.close rf.2.map i p].length := rfl
  have hod : OneLetter rf.1.program (d1 ++ d2) := fun it h => ho it (by
    rcases List.mem_append.mp h with h | h <;> simp [h])
  have hod1 : OneLetter rf.1.program d1 := fun it h => ho it (by simp [h])
  have hld1 : d1.length = 2 * (rf.1.program.word p).length := by
    rw [← length_itemsWord_ones _ d1 hod1, hd1, List.length_append, length_dualWord']; ring
  have hc : splitItems rf.1.program i (c1 ++ d1 ++ d2) = some (c1, d1 ++ d2) := by
    rw [splitItems_ones _ i _ ho (by simp; omega), hi, List.append_assoc, List.take_left, List.drop_left]
  have hd : splitItems rf.1.program (2 * (rf.1.program.word p).length) (d1 ++ d2) = some (d1, d2) := by
    rw [splitItems_ones _ _ _ hod (by simp; omega), ← hld1, List.take_left, List.drop_left]
  have hL : L rf.2.node = some ([], c1 ++ d1 ++ d2) := by
    rw [hA _ (by rw [e1]; simp [Record.pushExprs_length]; omega), e1, exprLegs_pushExprs_lt K _ _ hj, hl]
  rw [e1, e2]
  refine ⟨by simp [Record.pushExprs_length], ?_, ?_, closeExpr (Cat := Cat) (ws := rf.1.program) x p c1 d2, ?_, ?_⟩
  · rw [exprLegs_pushExprs_mid]
    simp only [ENode.legs, exprLegs_pushExprs_lt K _ _ hj, hl, Option.bind_some, hc, hd, hd1, if_true]
  · rw [Record.pushExprs_program]
    intro it hit
    rcases List.mem_append.mp hit with h | h
    · exact ho it (by simp [h])
    · exact ho it (by simp [h])
  · rw [EL_push_mid]
    exact nodePlus_close K L _ _ rf.2.node i p (by rw [EL_push_lt _ _ hj]; exact hx) hL hc hd
  · rw [Record.pushExprs_program, flatLenItems_append]
    refine aState_close hp (fun it h => ho.inProgram it (by simp [h])) (fun it h => ho.inProgram it (by simp [h]))
      ?_ hs
    rw [flatLenItems, hd1, length_flatW_close]

theorem closeCup_is (i p : ℕ) {rf : Record × BVForm} {l₀ : List Item} {it : Item} {p' : ℕ}
    (hn : JCIs Cat K L rf.1 rf.2.node (l₀ ++ [it]) p') (hA : Agree K L (closeStep i p rf).1)
    (hi : i = l₀.length) (hp : p < rf.1.program.length)
    (hd1 : itemsWord rf.1.program [it, Item.node p' false] =
      rf.1.program.word p ++ WordNode.dualWord (rf.1.program.word p)) :
    NodeIs Cat K L (closeStep i p rf).1 (closeStep i p rf).2.node (l₀ ++ [Item.node p' true]) := by
  obtain ⟨hj, hl, ho, hp', hw', x, hx, hs⟩ := hn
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
  have hc : splitItems rf.1.program i (l₀ ++ [it] ++ [Item.node p' false, Item.node p' true]) =
      some (l₀, [it, Item.node p' false, Item.node p' true]) := by
    rw [splitItems_ones _ i _ hall (by simp; omega), hi]; simp
  have hd : splitItems rf.1.program (2 * (rf.1.program.word p).length) [it, Item.node p' false, Item.node p' true] =
      some ([it, Item.node p' false], [Item.node p' true]) := by
    rw [splitItems_ones _ _ _ (fun j hj => hall j (by simp at hj ⊢; tauto)) (by simp; omega), hwp]; rfl
  have hL : L rf.2.node = some ([], l₀ ++ [it] ++ [Item.node p' false, Item.node p' true]) := by
    rw [hA _ (by rw [e1]; simp [Record.pushExprs_length]; omega), e1, exprLegs_pushExprs_lt K _ _ hj, hl]
  have hlen1 : (Cat.flatW (it.word rf.1.program)).length = (Cat.flatW (rf.1.program.word p)).length ∧
      (Cat.flatW (rf.1.program.word p')).length = (Cat.flatW (rf.1.program.word p)).length := by
    have e : it.word rf.1.program ++ rf.1.program.word p' = rf.1.program.word p ++ WordNode.dualWord (rf.1.program.word p) := by
      simpa [itemsWord, Item.word] using hd1
    have e' := List.append_inj e (by rw [hwt, hwp])
    rw [e'.1]
    refine ⟨rfl, ?_⟩
    rw [e'.2, length_flatW_dualWord]
  rw [e1, e2]
  refine ⟨by simp [Record.pushExprs_length], ?_, ?_,
    closeExpr (Cat := Cat) (ws := rf.1.program) (.tensor x (.cup (Cat.flatAddr rf.1.program p', false))) p l₀ [Item.node p' true], ?_, ?_⟩
  · rw [exprLegs_pushExprs_mid]
    simp only [ENode.legs, exprLegs_pushExprs_lt K _ _ hj, hl, Option.bind_some, hc, hd, hd1, if_true]
  · rw [Record.pushExprs_program]
    intro j hj
    rcases List.mem_append.mp hj with h | h
    · exact ho j (by simp [h])
    · simp only [List.mem_singleton] at h; subst h; simpa [Item.word, WordNode.dualWord] using hw'
  · rw [EL_push_mid]
    exact nodePlus_close K L _ _ rf.2.node i p (by rw [EL_push_lt _ _ hj]; exact hx) hL hc hd
  · rw [Record.pushExprs_program]
    have hn1 : flatLenItems (Cat := Cat) (ws := rf.1.program) (l₀ ++ [it]) =
        flatLenItems (Cat := Cat) (ws := rf.1.program) l₀ + (Cat.flatW (rf.1.program.word p)).length := by
      rw [flatLenItems_append]; simp [flatLenItems, itemsWord, hlen1.1]
    have hn2 : flatLenItems (Cat := Cat) (ws := rf.1.program) (l₀ ++ [Item.node p' true]) =
        flatLenItems (Cat := Cat) (ws := rf.1.program) (l₀ ++ [it]) - (Cat.flatW (rf.1.program.word p)).length +
          (Cat.flatW (rf.1.program.word p)).length := by
      rw [flatLenItems_append, hn1]
      simp [flatLenItems, itemsWord, Item.word, length_flatW_dualWord, hlen1.2]
    rw [hn2]
    refine aState_closeCup hp hp' (fun j h => ho.inProgram j (by simp [h])) ?_ hlen1.2 (by rw [hn1]; omega)
      (by rw [hn1]; omega) ?_ hs
    · intro j h; simp only [List.mem_singleton] at h; subst h; exact hp'
    · simp [flatLenItems, itemsWord, Item.word, length_flatW_dualWord, hlen1.2]

end Steps

end SymPlGH.Paper.Section14Record
