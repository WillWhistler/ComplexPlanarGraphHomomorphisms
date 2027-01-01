module

public import SymPlGH.Paper.Section14RecordFormsNodes
public import SymPlGH.Paper.Section14RecordEntranceRunInvExprs

/-!
# Nodes referred to at most once along the writing of a record (proof of Lemma 14.23)

A record is written by appending nodes to its expressions. `Record.RefsFree r fr`: every node of the expressions
is referred to at most once, only nodes of the expressions are referred to, and the nodes `fr` (the free nodes:
the contents and maps written so far and not yet used) are nodes of the expressions that no node refers to.

`Record.RefsFree.pushExprs`: appending nodes that refer, each at most once, to some of the free nodes (`used`) and
to nodes appended before them keeps the property, with any list of free nodes made of the unused old ones and of
appended nodes that the appended nodes do not refer to.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

/-- The expressions after appended nodes. -/
theorem Record.exprs_after_push (r : Record) : ∀ es : List ENode, (r.pushExprs es).exprs = r.exprs ++ es
  | [] => by simp [Record.pushExprs]
  | e :: es => by
    rw [Record.pushExprs, Record.exprs_after_push _ es]
    simp [Record.pushExpr]

/-- **The references of a record are free of repetitions**, and the nodes `fr` are referred to by no node. -/
def Record.RefsFree (r : Record) (fr : List ℕ) : Prop :=
  (r.exprs.flatMap ENode.refs).Nodup ∧ (∀ c ∈ r.exprs.flatMap ENode.refs, c < r.exprs.length) ∧
    ∀ c ∈ fr, c < r.exprs.length ∧ c ∉ r.exprs.flatMap ENode.refs

/-- **Appending nodes keeps the references free**: the appended nodes refer, each node at most once, to free nodes
in `used` or to appended nodes; the new free nodes are unused old free nodes or appended nodes not referred to. -/
theorem Record.RefsFree.pushExprs {r : Record} {fr : List ℕ} (h : r.RefsFree fr) (es : List ENode) (used : List ℕ)
    (hu : ∀ c ∈ used, c ∈ fr) (hes : (es.flatMap ENode.refs).Nodup)
    (hin : ∀ c ∈ es.flatMap ENode.refs, c ∈ used ∨ (r.exprs.length ≤ c ∧ c < r.exprs.length + es.length))
    (keep : List ℕ)
    (hk : ∀ c ∈ keep, (c ∈ fr ∧ c ∉ used) ∨
      (r.exprs.length ≤ c ∧ c < r.exprs.length + es.length ∧ c ∉ es.flatMap ENode.refs)) :
    (r.pushExprs es).RefsFree keep := by
  obtain ⟨n1, b1, f1⟩ := h
  rw [Record.RefsFree, Record.exprs_after_push, List.flatMap_append, List.length_append]
  refine ⟨List.nodup_append.mpr ⟨n1, hes, fun a ha b hb hab => ?_⟩, fun c hc => ?_, fun c hc => ?_⟩
  · subst hab
    rcases hin a hb with hu' | ⟨hlo, -⟩
    · exact (f1 a (hu a hu')).2 ha
    · have := b1 a ha; omega
  · rcases List.mem_append.mp hc with hc | hc
    · have := b1 c hc; omega
    · rcases hin c hc with hu' | ⟨-, hhi⟩
      · have := (f1 c (hu c hu')).1; omega
      · exact hhi
  · rcases hk c hc with ⟨hf, hnu⟩ | ⟨hlo, hhi, hne⟩
    · obtain ⟨hlt, hno⟩ := f1 c hf
      refine ⟨by omega, fun hm => ?_⟩
      rcases List.mem_append.mp hm with hm | hm
      · exact hno hm
      · rcases hin c hm with hu' | ⟨hlo, -⟩
        · exact hnu hu'
        · omega
    · refine ⟨hhi, fun hm => ?_⟩
      rcases List.mem_append.mp hm with hm | hm
      · have := b1 c hm; omega
      · exact hne hm

/-- The references of a record free of repetitions: each node is referred to at most once. -/
theorem Record.RefsFree.linear {r : Record} {fr : List ℕ} (h : r.RefsFree fr) : r.ExprsLinear := by
  have sub : ∀ (f : ENode → List ℕ), (∀ e, (f e).Sublist e.refs) → ∀ l : List ENode,
      (l.flatMap f).Sublist (l.flatMap ENode.refs) := by
    intro f hf l
    induction l with
    | nil => exact List.Sublist.slnil
    | cons a l ih => simp only [List.flatMap_cons]; exact (hf a).append ih
  intro j
  have hc := List.nodup_iff_count_le_one.mp h.1 j
  exact ⟨((sub ENode.argRefs (fun e => by cases e <;> simp [ENode.argRefs, ENode.refs]) r.exprs).count_le j).trans hc,
    ((sub ENode.mapRefs (fun e => by cases e <;> simp [ENode.mapRefs, ENode.refs]) r.exprs).count_le j).trans hc⟩

/-- The empty record of expressions. -/
theorem Record.refsFree_nil (r : Record) (h : r.exprs = []) : r.RefsFree [] := by
  refine ⟨?_, ?_, ?_⟩ <;> simp [h]

/-- Fewer free nodes. -/
theorem Record.RefsFree.mono {r : Record} {fr fr' : List ℕ} (h : r.RefsFree fr) (hs : ∀ c ∈ fr', c ∈ fr) :
    r.RefsFree fr' :=
  ⟨h.1, h.2.1, fun c hc => h.2.2 c (hs c hc)⟩

/-! ## Nodes with their items -/

/-- **A node with its items**: its source and target items, whose words are the source and the target of its value,
items of the program. -/
def Record.NodeTyped (K : RecordKit) (r : Record) (i : ℕ) : Prop :=
  ∃ src tgt, r.exprLegs K i = some (src, tgt) ∧ itemsWord r.program src = (nodeValue K r i).src ∧
    itemsWord r.program tgt = (nodeValue K r i).tgt ∧ ∀ it ∈ src ++ tgt, it.InProgram r.program

theorem Record.wellTyped_iff_nodeTyped (K : RecordKit) (r : Record) :
    r.WellTyped K ↔ ∀ i < r.exprs.length, r.NodeTyped K i := Iff.rfl

/-- The items of an earlier node do not change when a node is appended. -/
theorem exprLegs_after_push (K : RecordKit) (r : Record) (e : ENode) {i : ℕ} (hi : i < r.exprs.length) :
    (r.pushExpr e).exprLegs K i = r.exprLegs K i := by
  unfold Record.exprLegs
  rw [show (r.pushExpr e).program = r.program from rfl, legsFrom_eq_scan, legsFrom_eq_scan]
  show (scanFrom _ none [] (r.exprs ++ [e])).getD i none = _
  rw [scanFrom_append]
  obtain ⟨more, hm⟩ := scanFrom_prefix (fun e env => e.legs K r.program env) none
    (scanFrom (fun e env => e.legs K r.program env) none [] r.exprs) [e]
  rw [hm]
  have hl : i < (scanFrom (fun e env => e.legs K r.program env) none [] r.exprs).length := by
    rw [length_scanFrom]; simpa using hi
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hl]

theorem Record.NodeTyped.pushExpr {K : RecordKit} {r : Record} {i : ℕ} (h : r.NodeTyped K i)
    (hi : i < r.exprs.length) (e : ENode) : (r.pushExpr e).NodeTyped K i := by
  obtain ⟨s, t, h1, h2, h3, h4⟩ := h
  exact ⟨s, t, by rw [exprLegs_after_push K r e hi]; exact h1,
    by rw [nodeValue_pushExpr_lt K r e hi]; exact h2, by rw [nodeValue_pushExpr_lt K r e hi]; exact h3, h4⟩

/-- **The items of the appended node**, from those of the earlier nodes. -/
theorem Record.nodeTyped_push_last (K : RecordKit) (r : Record) (e : ENode)
    (h : ∃ src tgt, e.legs K r.program (r.exprLegs K) = some (src, tgt) ∧
      itemsWord r.program src = (e.value K r.program (nodeValue K r)).src ∧
      itemsWord r.program tgt = (e.value K r.program (nodeValue K r)).tgt ∧
      ∀ it ∈ src ++ tgt, it.InProgram r.program) :
    (r.pushExpr e).NodeTyped K r.exprs.length := by
  obtain ⟨s, t, h1, h2, h3, h4⟩ := h
  have hl : (r.pushExpr e).exprLegs K r.exprs.length = e.legs K r.program (r.exprLegs K) := by
    unfold Record.exprLegs
    rw [show (r.pushExpr e).program = r.program from rfl, legsFrom_eq_scan, legsFrom_eq_scan]
    show (scanFrom _ none [] (r.exprs ++ [e])).getD r.exprs.length none = _
    rw [scanFrom_append]
    have hlen : (scanFrom (fun e env => e.legs K r.program env) none [] r.exprs).length = r.exprs.length := by
      rw [length_scanFrom]; simp
    have := scanFrom_getD (fun e env => e.legs K r.program env) none
      (scanFrom (fun e env => e.legs K r.program env) none [] r.exprs) [e] 0 (by simp)
    rw [hlen, Nat.add_zero] at this
    rw [this]
    rfl
  exact ⟨s, t, hl.trans h1, by rw [nodeValue_pushExpr_last]; exact h2, by rw [nodeValue_pushExpr_last]; exact h3, h4⟩

theorem dualWord_dualWord_entrance (w : List (ℕ × Bool)) :
    SymPlGH.NativeOwner.WordNode.dualWord (SymPlGH.NativeOwner.WordNode.dualWord w) = w := by
  simp only [SymPlGH.NativeOwner.WordNode.dualWord, List.map_reverse, List.reverse_reverse, List.map_map]
  conv_rhs => rw [← List.map_id w]
  exact List.map_congr_left fun x _ => by simp

/-- The cut of a list of items, on words: the letters before the cut and after it. -/
theorem splitItems_words_cut {ws : SymPlGH.Record.Direct.WordProgram} {n : ℕ} {l : List Item} {c : List Item × List Item}
    (h : splitItems ws n l = some c) :
    itemsWord ws c.1 = (itemsWord ws l).take n ∧ itemsWord ws c.2 = (itemsWord ws l).drop n ∧
      n ≤ (itemsWord ws l).length := by
  obtain ⟨e, hl⟩ := splitItems_parts ws n l c h
  have hw : itemsWord ws l = itemsWord ws c.1 ++ itemsWord ws c.2 := by
    rw [← e]; simp only [itemsWord, List.flatMap_append]
  rw [hw]
  refine ⟨?_, ?_, ?_⟩
  · rw [List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]
  · rw [List.drop_append_of_le_length (by omega), List.drop_of_length_le (by omega), List.nil_append]
  · rw [List.length_append]; omega

/-- **The composites typecheck when every node has its items**, the nodes refer backwards and every snake bends at
most the letters of the target of its right transport. -/
theorem exprTyped_of_wellTyped (K : RecordKit) (r : Record) (hw : r.WellTyped K) (hb : r.ExprsBackward)
    (hrot : ∀ (i : ℕ) (hi : i < r.exprs.length) (tR tL j k : ℕ), r.exprs[i] = .rotMap tR tL j k →
      k ≤ (nodeValue K r tR).tgt.length) :
    r.ExprTyped K := by
  intro i hi
  obtain ⟨si, ti, ei, -, -, -⟩ := hw i hi
  have hL : r.exprLegs K i = r.exprs[i].legs K r.program
      (fun j => (scanFrom (fun e env => e.legs K r.program env) none [] (r.exprs.take i)).getD j none) := by
    unfold Record.exprLegs; rw [legsFrom_eq_scan]; exact scanFrom_nil_getD _ _ _ i hi
  have hE : (fun j => (scanFrom (fun e env => e.legs K r.program env) none [] (r.exprs.take i)).getD j none) =
      fun j => if j < i then r.exprLegs K j else none := by
    funext c
    split_ifs with hc
    · unfold Record.exprLegs; rw [legsFrom_eq_scan]; exact scanFrom_take_getD _ _ _ _ _ hc (by omega)
    · have hlen : (scanFrom (fun e env => e.legs K r.program env) none [] (r.exprs.take i)).length = i := by
        rw [length_scanFrom]; simp; omega
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]
      rfl
  have hk := hb i hi
  have hr := hrot i hi
  rw [hL, hE] at ei
  generalize r.exprs[i] = e at ei hk hr ⊢
  cases e with
  | apply m a =>
    have ha : a < i := hk a (by simp [ENode.refs])
    have hm : m < i := hk m (by simp [ENode.refs])
    obtain ⟨sa, ta, ea, -, wa, -⟩ := hw a (by omega)
    obtain ⟨sm, tm, em, wm, -, -⟩ := hw m (by omega)
    simp only [ENode.legs, if_pos ha, if_pos hm, ea, em, Option.bind_some] at ei
    split_ifs at ei with hc
    show (nodeValue K r a).tgt = _
    rw [← wa, ← wm]; exact hc
  | mcomp a b =>
    have ha : a < i := hk a (by simp [ENode.refs])
    have hb' : b < i := hk b (by simp [ENode.refs])
    obtain ⟨sa, ta, ea, -, wa, -⟩ := hw a (by omega)
    obtain ⟨sb, tb, eb, wb, -, -⟩ := hw b (by omega)
    simp only [ENode.legs, if_pos ha, if_pos hb', ea, eb, Option.bind_some] at ei
    split_ifs at ei with hc
    show (nodeValue K r a).tgt = _
    rw [← wa, ← wb]; exact hc
  | rotate a k =>
    have ha : a < i := hk a (by simp [ENode.refs])
    obtain ⟨sa, ta, ea, wa, -, -⟩ := hw a (by omega)
    simp only [ENode.legs, if_pos ha, ea, Option.bind_some] at ei
    split_ifs at ei with hc
    show (nodeValue K r a).src = []
    rw [← wa, hc]; rfl
  | rotMap tR tL j k =>
    have h1 : tR < i := hk tR (by simp [ENode.refs])
    have h2 : tL < i := hk tL (by simp [ENode.refs])
    have h3 : j < i := hk j (by simp [ENode.refs])
    have hkR := hr tR tL j k rfl
    obtain ⟨sR, tRi, eR, wRs, wRt, -⟩ := hw tR (by omega)
    obtain ⟨sL, tLi, eL', wLs, wLt, -⟩ := hw tL (by omega)
    obtain ⟨sJ, tJ, eJ, wJs, wJt, -⟩ := hw j (by omega)
    simp only [ENode.legs, if_pos h1, if_pos h2, if_pos h3, eR, eL', eJ, Option.bind_some] at ei
    cases hcJ : splitItems r.program k tJ with
    | none => rw [hcJ] at ei; cases ei
    | some cJ =>
    rw [hcJ, Option.bind_some] at ei
    cases hcR : splitItems r.program ((itemsWord r.program sR).length - k) sR with
    | none => rw [hcR] at ei; cases ei
    | some cR =>
    rw [hcR, Option.bind_some] at ei
    cases hc_l : splitItems r.program ((itemsWord r.program sL).length - k) sL with
    | none => rw [hc_l] at ei; cases ei
    | some cL =>
    rw [hc_l, Option.bind_some] at ei
    cases hcLt : splitItems r.program k tLi with
    | none => rw [hcLt] at ei; cases ei
    | some cLt =>
    rw [hcLt, Option.bind_some] at ei
    cases hcRt : splitItems r.program k tRi with
    | none => rw [hcRt] at ei; cases ei
    | some cRt =>
    rw [hcRt, Option.bind_some] at ei
    split_ifs at ei with hc
    obtain ⟨hA, hB, hC, -⟩ := hc
    obtain ⟨j1, -, jl⟩ := splitItems_words_cut hcJ
    obtain ⟨r1, -, -⟩ := splitItems_words_cut hcR
    obtain ⟨-, l2, -⟩ := splitItems_words_cut hc_l
    obtain ⟨-, lt2, ltl⟩ := splitItems_words_cut hcLt
    rw [wJt] at j1 jl
    rw [wRs] at r1
    rw [wLs] at l2
    rw [wLt] at lt2 ltl
    rw [l2, j1] at hA
    rw [r1, wLt, wRs, lt2] at hB
    rw [wRt, lt2, j1, wJs] at hC
    show _ ∧ _
    set Rs := (nodeValue K r tR).src
    set Rt := (nodeValue K r tR).tgt
    set Ls := (nodeValue K r tL).src
    set Lt := (nodeValue K r tL).tgt
    set Js := (nodeValue K r j).src
    set Jt := (nodeValue K r j).tgt
    set Dw := SymPlGH.NativeOwner.WordNode.dualWord (Jt.take k) with hDw
    have lJ : Dw.length = k := by
      rw [hDw, length_dualWord', List.length_take]; omega
    have hT : Rt.take k = Dw := by
      have := congrArg (List.take k) hC
      rwa [List.take_append_of_le_length hkR, List.take_append_of_le_length (l₁ := Dw) (by omega),
        List.take_of_length_le (l := Dw) (by omega)] at this
    have hD : Rt.drop k ++ Lt.drop k = Js := by
      have := congrArg (List.drop k) hC
      rwa [List.drop_append_of_le_length hkR, List.drop_append_of_le_length (l₁ := Dw) (by omega),
        List.drop_of_length_le (l := Dw) (by omega), List.nil_append] at this
    have lA := congrArg List.length hA
    rw [List.length_drop, lJ] at lA
    refine ⟨hB, by rw [List.length_take]; omega, by omega, by rw [hA, hT], hD, ?_⟩
    rw [hT, dualWord_dualWord_entrance]
  | _ => trivial

end SymPlGH.Paper.Section14Record
