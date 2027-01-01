module

public import SymPlGH.Paper.Section14RecordEntranceFormsValues
public import SymPlGH.Paper.Section14RecordEntranceRunInvExprs
public import SymPlGH.Paper.Section14RecordPushExprs

/-!
# The forms of the steps of the entrance with forms are sound (Lemma 14.21, proof of Lemma 14.23, `Boxes`)

A form of a record is **good** (`Record.GoodForm`) when it is sound (`Record.FormSoundAt`), its node and its map have
the same target, its wires are bank wires, its map is generated, and its node and map have their items: the node
on no source and the map on the items of its base vectors, both with the same target items, every item of one
letter (`Record.FormLegs`); and every node of the record has its items (`Record.WellTyped`). Every step of the
entrance with forms returns a good form, and a good form stays good in a longer record whose nodes have their items.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH.TwoSorted SymPlGH SymPlGH.NativeOwner SymPlGH.Decision.Even.Open
open SymPlGH.Paper.WireSystemRoute
open scoped BigOperators

/-! ## The items of appended nodes -/

theorem legsFrom_append' (K : RecordKit) (ws : WordProgram) :
    ∀ (acc : List (Option (List Item × List Item))) (a b : List ENode),
      legsFrom K ws acc (a ++ b) = legsFrom K ws (legsFrom K ws acc a) b
  | _, [], _ => rfl
  | _, _ :: a, b => legsFrom_append' K ws _ a b

theorem length_legsFrom' (K : RecordKit) (ws : WordProgram) :
    ∀ (acc : List (Option (List Item × List Item))) (es : List ENode),
      (legsFrom K ws acc es).length = acc.length + es.length
  | acc, [] => by simp [legsFrom]
  | acc, e :: rest => by
    rw [legsFrom, length_legsFrom']
    simp only [List.length_append, List.length_cons, List.length_nil]
    omega

theorem legsFrom_snoc' (K : RecordKit) (ws : WordProgram) (es : List ENode) (e : ENode) :
    legsFrom K ws [] (es ++ [e]) =
      legsFrom K ws [] es ++ [e.legs K ws fun j => (legsFrom K ws [] es).getD j none] := by
  rw [legsFrom_append']
  rfl

theorem exprLegs_pushExpr_lt (K : RecordKit) (r : Record) (e : ENode) {i : ℕ} (hi : i < r.exprs.length) :
    (r.pushExpr e).exprLegs K i = r.exprLegs K i := by
  simp only [Record.exprLegs, Record.pushExpr]
  rw [legsFrom_snoc']
  have hl : i < (legsFrom K r.program [] r.exprs).length := by
    rw [length_legsFrom']; simpa using hi
  simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hl]

theorem exprLegs_pushExpr_last (K : RecordKit) (r : Record) (e : ENode) :
    (r.pushExpr e).exprLegs K r.exprs.length = e.legs K r.program (r.exprLegs K) := by
  simp only [Record.exprLegs, Record.pushExpr]
  rw [legsFrom_snoc']
  have hl : (legsFrom K r.program [] r.exprs).length = r.exprs.length := by
    rw [length_legsFrom']; simp
  rw [← hl]
  simp only [List.getD_eq_getElem?_getD, List.getElem?_concat_length, Option.getD_some]
  rfl

theorem exprLegs_pushExprs_lt (K : RecordKit) : ∀ (r : Record) (es : List ENode) {i : ℕ}, i < r.exprs.length →
    (r.pushExprs es).exprLegs K i = r.exprLegs K i
  | _, [], _, _ => rfl
  | r, e :: es, i, hi => by
    rw [Record.pushExprs, exprLegs_pushExprs_lt K (r.pushExpr e) es (by simp; omega), exprLegs_pushExpr_lt K r e hi]

theorem exprLegs_pushExprs_mid (K : RecordKit) (r : Record) (a : List ENode) (e : ENode) (b : List ENode) :
    (r.pushExprs (a ++ e :: b)).exprLegs K (r.exprs.length + a.length) =
      e.legs K r.program ((r.pushExprs a).exprLegs K) := by
  rw [Record.pushExprs_snoc, exprLegs_pushExprs_lt K _ b (by simp [Record.pushExprs_length]),
    show r.exprs.length + a.length = (r.pushExprs a).exprs.length from (Record.pushExprs_length r a).symm,
    exprLegs_pushExpr_last, Record.pushExprs_program]

/-! ## Items of one letter -/

/-- **Items of one letter each.** -/
def OneLetter (ws : WordProgram) (l : List Item) : Prop := ∀ it ∈ l, (it.word ws).length = 1

theorem itemsWord_cons (ws : WordProgram) (it : Item) (l : List Item) :
    itemsWord ws (it :: l) = it.word ws ++ itemsWord ws l := by
  simp [itemsWord]

theorem OneLetter.tail {ws : WordProgram} {it : Item} {l : List Item} (h : OneLetter ws (it :: l)) :
    OneLetter ws l := fun j hj => h j (by simp [hj])

theorem OneLetter.append {ws : WordProgram} {a b : List Item} (ha : OneLetter ws a) (hb : OneLetter ws b) :
    OneLetter ws (a ++ b) := by
  intro it hit
  rcases List.mem_append.mp hit with h | h
  · exact ha it h
  · exact hb it h

theorem OneLetter.take {ws : WordProgram} {a : List Item} (ha : OneLetter ws a) (n : ℕ) :
    OneLetter ws (a.take n) := fun it hit => ha it (List.mem_of_mem_take hit)

theorem OneLetter.drop {ws : WordProgram} {a : List Item} (ha : OneLetter ws a) (n : ℕ) :
    OneLetter ws (a.drop n) := fun it hit => ha it (List.mem_of_mem_drop hit)

theorem oneLetter_wires (ws : WordProgram) (A : Word) : OneLetter ws (A.map Item.wire) := by
  intro it hit
  obtain ⟨a, _, rfl⟩ := List.mem_map.mp hit
  rfl

theorem itemsWord_wires (ws : WordProgram) (A : Word) : itemsWord ws (A.map Item.wire) = A := by
  induction A with
  | nil => rfl
  | cons a A ih => rw [List.map_cons, itemsWord_cons, ih]; rfl

theorem length_itemsWord_ones (ws : WordProgram) : ∀ (l : List Item), OneLetter ws l →
    (itemsWord ws l).length = l.length
  | [], _ => rfl
  | it :: l, h => by
    rw [itemsWord_cons, List.length_append, h it (by simp), length_itemsWord_ones ws l h.tail]
    simp only [List.length_cons]
    omega

theorem itemsWord_take_ones (ws : WordProgram) : ∀ (n : ℕ) (l : List Item), OneLetter ws l →
    itemsWord ws (l.take n) = (itemsWord ws l).take n
  | 0, l, _ => by simp [itemsWord]
  | _ + 1, [], _ => by simp [itemsWord]
  | n + 1, it :: l, h => by
    obtain ⟨a, ha⟩ := List.length_eq_one_iff.mp (h it (by simp))
    rw [List.take_succ_cons, itemsWord_cons, itemsWord_cons, itemsWord_take_ones ws n l h.tail, ha]
    rfl

theorem itemsWord_drop_ones (ws : WordProgram) : ∀ (n : ℕ) (l : List Item), OneLetter ws l →
    itemsWord ws (l.drop n) = (itemsWord ws l).drop n
  | 0, l, _ => by simp [itemsWord]
  | _ + 1, [], _ => by simp [itemsWord]
  | n + 1, it :: l, h => by
    obtain ⟨a, ha⟩ := List.length_eq_one_iff.mp (h it (by simp))
    rw [List.drop_succ_cons, itemsWord_cons, itemsWord_drop_ones ws n l h.tail, ha]
    rfl

/-- **The items of a closing**, on items of one letter whose word is `Y₁ Y Y^∨ Y₂`, `Y` the string of `p`. -/
theorem close_legs (K : RecordKit) (ws : WordProgram) (env : ℕ → Option (List Item × List Item)) (a p : ℕ)
    {S T : List Item} {Y₁ Y₂ : Word} (ha : env a = some (S, T)) (hT : OneLetter ws T)
    (hw : itemsWord ws T = Y₁ ++ ((ws.word p ++ WordNode.dualWord (ws.word p)) ++ Y₂)) :
    (ENode.close a Y₁.length p).legs K ws env =
      some (S, T.take Y₁.length ++ (T.drop Y₁.length).drop (2 * (ws.word p).length)) := by
  have lT : (itemsWord ws T).length = T.length := length_itemsWord_ones ws T hT
  have lY : (ws.word p ++ WordNode.dualWord (ws.word p)).length = 2 * (ws.word p).length := by
    simp [length_dualWord']; ring
  have l1 : Y₁.length ≤ T.length := by rw [← lT, hw]; simp
  have h1 := splitItems_ones ws Y₁.length T hT l1
  have l2 : 2 * (ws.word p).length ≤ (T.drop Y₁.length).length := by
    rw [List.length_drop, ← lT, hw, ← lY]; simp
  have h2 := splitItems_ones ws (2 * (ws.word p).length) (T.drop Y₁.length) (hT.drop _) l2
  have h3 : itemsWord ws ((T.drop Y₁.length).take (2 * (ws.word p).length)) =
      ws.word p ++ WordNode.dualWord (ws.word p) := by
    rw [itemsWord_take_ones ws _ _ (hT.drop _), itemsWord_drop_ones ws _ _ hT, hw, List.drop_left, ← lY,
      List.take_left]
  simp only [ENode.legs, ha, Option.bind_some, h1, h2, h3, if_true]

theorem itemsWord_close (ws : WordProgram) {T : List Item} (hT : OneLetter ws T) (i m : ℕ) :
    itemsWord ws (T.take i ++ (T.drop i).drop m) = (itemsWord ws T).take i ++ (itemsWord ws T).drop (i + m) := by
  rw [entranceItemsWord_append, itemsWord_take_ones ws _ _ hT, itemsWord_drop_ones ws _ _ (hT.drop _),
    itemsWord_drop_ones ws _ _ hT, List.drop_drop]

/-! ## Good forms -/

section Good

variable (K : RecordKit) (Kt : OpenKit) (bank : Bool → ℕ → Prop) (Gen : NVal → Prop)

/-- **The items of a form**: the node on no source and the map on the source items, with the same target items, whose
words are the target and the source of their values; every item of one letter. -/
def Record.FormLegs (r : Record) (f : BVForm) : Prop :=
  ∃ S T, r.exprLegs K f.node = some ([], T) ∧ r.exprLegs K f.map = some (S, T) ∧
    itemsWord r.program T = (nodeValue K r f.node).tgt ∧ itemsWord r.program S = (nodeValue K r f.map).src ∧
    OneLetter r.program S ∧ OneLetter r.program T

/-- **A good form** of a record: sound, its node and map with one target, its wires in the banks, its map generated,
with its items; and every node of the record has its items. -/
def Record.GoodForm (r : Record) (f : BVForm) : Prop :=
  r.FormSoundAt K Kt f ∧ (nodeValue K r f.node).tgt = (nodeValue K r f.map).tgt ∧ OptBank bank true f.right ∧
    OptBank bank false f.left ∧ Gen (nodeValue K r f.map) ∧ r.FormLegs K f ∧ r.WellTyped K

variable {K Kt bank Gen}

/-- **Items of one letter are items of the program.** -/
theorem OneLetter.inProgram {ws : WordProgram} {l : List Item} (h : OneLetter ws l) : ∀ it ∈ l, it.InProgram ws := by
  intro it hit
  have h1 := h it hit
  cases it with
  | wire a => trivial
  | node p b =>
    show p < ws.length
    by_contra hp
    have e := word_eq_nil ws p (by omega)
    cases b <;> simp [Item.word, e, WordNode.dualWord] at h1

/-- **Appending nodes with their items keeps every node with its items.** -/
theorem wellTyped_pushExprs {r : Record} (hw : r.WellTyped K) (es : List ENode)
    (hnew : ∀ j < es.length, ∃ src tgt, (r.pushExprs es).exprLegs K (r.exprs.length + j) = some (src, tgt) ∧
      itemsWord r.program src = (nodeValue K (r.pushExprs es) (r.exprs.length + j)).src ∧
      itemsWord r.program tgt = (nodeValue K (r.pushExprs es) (r.exprs.length + j)).tgt ∧
      OneLetter r.program src ∧ OneLetter r.program tgt) :
    (r.pushExprs es).WellTyped K := by
  intro i hi
  rw [Record.pushExprs_length] at hi
  rw [Record.pushExprs_program]
  by_cases hlt : i < r.exprs.length
  · obtain ⟨s, t, h1, h2, h3, h4⟩ := hw i hlt
    exact ⟨s, t, by rw [exprLegs_pushExprs_lt K r es hlt]; exact h1, by rw [nodeValue_pushExprs_lt K r es hlt]; exact h2,
      by rw [nodeValue_pushExprs_lt K r es hlt]; exact h3, h4⟩
  · obtain ⟨s, t, h1, h2, h3, o1, o2⟩ := hnew (i - r.exprs.length) (by omega)
    rw [show r.exprs.length + (i - r.exprs.length) = i by omega] at h1 h2 h3
    exact ⟨s, t, h1, h2, h3, (o1.append o2).inProgram⟩

theorem Record.GoodForm.ext {r r' : Record} {f : BVForm} (h : r.GoodForm K Kt bank Gen f) (e : Extends r r')
    (hw : r'.WellTyped K) : r'.GoodForm K Kt bank Gen f := by
  obtain ⟨es, rfl⟩ := e
  obtain ⟨hs, ht, hR, hL, hG, ⟨S, T, l1, l2, w1, w2, o1, o2⟩, -⟩ := h
  have hn := hs.1
  have hm := hs.2.1
  refine ⟨hs.pushExprs es, ?_, hR, hL, ?_, ⟨S, T, ?_, ?_, ?_, ?_, ?_, ?_⟩, hw⟩
  · rw [nodeValue_pushExprs_lt K r es hn, nodeValue_pushExprs_lt K r es hm]; exact ht
  · rw [nodeValue_pushExprs_lt K r es hm]; exact hG
  · rw [exprLegs_pushExprs_lt K r es hn]; exact l1
  · rw [exprLegs_pushExprs_lt K r es hm]; exact l2
  · rw [nodeValue_pushExprs_lt K r es hn, Record.pushExprs_program]; exact w1
  · rw [nodeValue_pushExprs_lt K r es hm, Record.pushExprs_program]; exact w2
  · rw [Record.pushExprs_program]; exact o1
  · rw [Record.pushExprs_program]; exact o2

theorem Record.GoodForm.typed {r : Record} {f : BVForm} (h : r.GoodForm K Kt bank Gen f) : r.WellTyped K :=
  h.2.2.2.2.2.2

end Good

/-! ## The shapes of base vectors and bank leaves -/

section Steps

variable {K : RecordKit} {Kt : OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}
  (banks : List ℕ) (base₀ : ℕ)

theorem baseOf_shape (ops : KitFormOps K Kt letters bank Gen) {R L : Option ℕ} (hR : OptBank bank true R) (hL : OptBank bank false L) :
    (K.baseOf R L).src = [] ∧ (K.baseOf R L).tgt = K.baseWordOf R L := by
  obtain ⟨a1, a2⟩ := optBase_shape ops hR
  obtain ⟨b1, b2⟩ := optBase_shape ops hL
  rw [optBase_baseOf]
  refine ⟨?_, ?_⟩
  · show (optBase K R).src ++ (optBase K L).src = []
    rw [a1, b1]; rfl
  · show (optBase K R).tgt ++ (optBase K L).tgt = _
    rw [a2, b2]; rfl

variable {ws : WordProgram}

theorem legWord_bankNodes (hbw : ∀ s b, bank s b → b ∈ banks → ws.word (bankNode banks base₀ b) = [K.wire b])
    {R L : Option ℕ} (hR : OptBank bank true R) (hL : OptBank bank false L)
    (hm : ∀ b ∈ R.toList ++ L.toList, b ∈ banks) :
    legWord ws (bankNodes banks base₀ R L) = K.baseWordOf R L := by
  rcases R with _ | b <;> rcases L with _ | c
  · rfl
  · simp [bankNodes, legWord, RecordKit.baseWordOf, hbw _ _ (hL c rfl) (hm c (by simp))]
  · simp [bankNodes, legWord, RecordKit.baseWordOf, hbw _ _ (hR b rfl) (hm b (by simp))]
  · simp [bankNodes, legWord, RecordKit.baseWordOf, hbw _ _ (hR b rfl) (hm b (by simp)),
      hbw _ _ (hL c rfl) (hm c (by simp))]

theorem oneLetter_bankNodes (hbw : ∀ s b, bank s b → b ∈ banks → ws.word (bankNode banks base₀ b) = [K.wire b])
    {R L : Option ℕ} (hR : OptBank bank true R) (hL : OptBank bank false L)
    (hm : ∀ b ∈ R.toList ++ L.toList, b ∈ banks) :
    OneLetter ws ((bankNodes banks base₀ R L).map (Item.node · false)) := by
  intro it hit
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hit
  simp only [bankNodes, List.mem_map, List.mem_append] at hq
  obtain ⟨b, hb, rfl⟩ := hq
  rcases hb with hb | hb
  · have : b ∈ R := by simpa using hb
    show (ws.word _).length = 1
    rw [hbw _ _ (hR b this) (hm b (List.mem_append_left _ hb))]; rfl
  · have : b ∈ L := by simpa using hb
    show (ws.word _).length = 1
    rw [hbw _ _ (hL b this) (hm b (List.mem_append_right _ hb))]; rfl

theorem oneLetter_nodes {g : List ℕ} (hg : ∀ q ∈ g, (ws.word q).length = 1) :
    OneLetter ws (g.map (Item.node · false)) := by
  intro it hit
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hit
  exact hg q hq

end Steps

/-! ## The cup of a string -/

theorem natural_cupOf {Kt : OpenKit} {letters : List ℕ} (PL : PassLaws Kt letters) {Y : Word}
    (hY : MagicBlocks.OnWord letters Y) : NaturalVal Kt (NVal.cupOf Y) := fun s =>
  isNaturalMap_ofState (by
    refine (isNaturalState_cup (PL.magic s) Y hY fun x hx => PL.mate s x (hY x hx)).congr_valid ?_
    intro l _
    simp [NVal.cupOf])

theorem gen_cupOf {dim : ℕ → ℕ} {letters : List ℕ} {Gen : NVal → Prop} (M : MapClosure dim letters Gen) {Y : Word}
    (hY : MagicBlocks.OnWord letters Y) : Gen (NVal.cupOf Y) := by
  have h := M.cup (A := identVal []) (Y₁ := []) (Y₂ := []) hY rfl (M.ident [] (fun x hx => by simp at hx))
  refine M.congr (A := NVal.insertOut ([] : Word).length (NVal.cupOf Y) (identVal [])) rfl ?_ ?_ h
  · show ([] : Word).take 0 ++ (NVal.cupOf Y).tgt ++ ([] : Word).drop 0 = (NVal.cupOf Y).tgt
    simp
  · intro o i vo vi
    have hi : i = [] := valid_nil_iff_sectors.mp vi
    subst hi
    have lo : o.length = (NVal.cupOf Y).tgt.length := by
      have := valid_length vo
      simpa [NVal.insertOut, identVal] using this
    show (NVal.cupOf Y).f ((o.drop 0).take (NVal.cupOf Y).tgt.length) [] *
      (identVal []).f (o.take 0 ++ o.drop (0 + (NVal.cupOf Y).tgt.length)) [] = (NVal.cupOf Y).f o []
    rw [List.drop_zero, List.take_of_length_le (le_of_eq lo), Nat.zero_add,
      List.drop_of_length_le (le_of_eq lo)]
    simp [identVal]

end SymPlGH.Paper.Section14Record
