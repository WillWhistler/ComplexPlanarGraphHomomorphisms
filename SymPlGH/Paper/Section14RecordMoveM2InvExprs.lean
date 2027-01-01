module

public import SymPlGH.Paper.Section14RecordStepInterface
public import SymPlGH.Paper.Section14RecordPlusValueFold

/-!
# The expressions of a record after nodes are appended (proof of Lemma 14.23)

A move appends nodes to the program and to the expressions of a record. The old nodes of the expressions keep their
values (`nodeValue_extend`) and their items (`exprLegs_extend`), so the invariants of the run at the old nodes carry
over: the items are typed (`wellTyped_extend`), the nodes refer to earlier nodes (`exprsBackward_extend`), each node
at most once (`exprsLinear_extend`), they typecheck at their composites (`exprTyped_extend`), and the fixed tensors
stand at few letters (`fixedArity_extend`). The new nodes are checked one by one.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner

/-! ## Lists written node after node -/

section Fold

variable {α β : Type} (g : List α → β → α)

theorem foldApp_append : ∀ (acc : List α) (a b : List β), foldApp g acc (a ++ b) = foldApp g (foldApp g acc a) b
  | _, [], _ => rfl
  | acc, e :: a, b => foldApp_append _ a b

/-- **An entry of the old nodes is kept when nodes are appended.** -/
theorem foldApp_getD_append (a b : List β) (i : ℕ) (hi : i < a.length) (d : α) :
    (foldApp g [] (a ++ b)).getD i d = (foldApp g [] a).getD i d := by
  rw [foldApp_append]
  obtain ⟨more, h1, -⟩ := foldApp_prefix g b (foldApp g [] a)
  rw [h1, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
    List.getElem?_append_left (by rw [length_foldApp]; exact hi)]

end Fold

/-! ## Items read on a longer program -/

theorem Item.word_append (ws more : WordProgram) (it : Item) (h : it.InProgram ws) :
    it.word (ws ++ more) = it.word ws := by
  cases it with
  | node i b => cases b <;> simp [Item.word, WordProgram.word_append ws more (show i < ws.length from h)]
  | wire a => rfl

theorem itemsWord_append_prog (ws more : WordProgram) (l : List Item) (h : ∀ it ∈ l, it.InProgram ws) :
    itemsWord (ws ++ more) l = itemsWord ws l := by
  simp only [itemsWord]
  exact List.flatMap_congr fun it hit => Item.word_append ws more it (h it hit)

theorem Item.InProgram.append {ws : WordProgram} (more : WordProgram) {it : Item} (h : it.InProgram ws) :
    it.InProgram (ws ++ more) := by
  cases it with
  | node i b => show i < (ws ++ more).length; simp only [List.length_append]; exact Nat.lt_add_right _ h
  | wire a => trivial

theorem splitItems_append' (ws more : WordProgram) :
    ∀ (n : ℕ) (l : List Item), (∀ it ∈ l, it.InProgram ws) → splitItems (ws ++ more) n l = splitItems ws n l
  | n, [], _ => rfl
  | n, it :: l, h => by
    simp only [splitItems, Item.word_append ws more it (h it List.mem_cons_self),
      splitItems_append' ws more _ l fun x hx => h x (List.mem_cons_of_mem _ hx)]

theorem splitItems_spec' (ws : WordProgram) : ∀ (n : ℕ) (l : List Item) (c : List Item × List Item),
    splitItems ws n l = some c → l = c.1 ++ c.2 ∧ (itemsWord ws c.1).length = n
  | n, [], c, h => by
      unfold splitItems at h
      split at h
      · simp only [Option.some.injEq] at h; subst h; simp_all [itemsWord]
      · simp at h
  | n, it :: l, c, h => by
      unfold splitItems at h
      split at h
      · simp only [Option.some.injEq] at h; subst h; simp_all [itemsWord]
      · split at h
        · simp only [Option.map_eq_some_iff] at h
          obtain ⟨q, hq, rfl⟩ := h
          obtain ⟨h1, h2⟩ := splitItems_spec' ws _ l q hq
          refine ⟨by simp [h1], ?_⟩
          show (itemsWord ws (it :: q.1)).length = n
          simp only [itemsWord, List.flatMap_cons, List.length_append] at h2 ⊢
          omega
        · simp at h

/-- The parts of a cut of a list of items are parts of the list. -/
theorem mem_of_splitItems {ws : WordProgram} {n : ℕ} {l : List Item} {c : List Item × List Item}
    (h : splitItems ws n l = some c) : ∀ it, it ∈ c.1 ∨ it ∈ c.2 → it ∈ l := by
  intro it hit
  rw [(splitItems_spec' ws n l c h).1]; simp only [List.mem_append]; exact hit

/-- The items of a list, all on the program. -/
def ItemsOn (ws : WordProgram) (x : List Item × List Item) : Prop := ∀ it ∈ x.1 ++ x.2, it.InProgram ws

/-- **The items of a node do not change when nodes are appended to the program**, when the items of the nodes
below it lie on the program and its own program nodes do. -/
theorem ENode.legs_append (K : RecordKit) (hK : K.DetachedLocal) (ws more : WordProgram) (hB : Backward ws)
    (env : ℕ → Option (List Item × List Item)) (henv : ∀ j x, env j = some x → ItemsOn ws x) (e : ENode)
    (h : e.NodesBelow ws.length) : e.legs K (ws ++ more) env = e.legs K ws env := by
  have on1 : ∀ j x, env j = some x → ∀ it ∈ x.1, it.InProgram ws :=
    fun j x hx it hit => henv j x hx it (List.mem_append_left _ hit)
  have on2 : ∀ j x, env j = some x → ∀ it ∈ x.2, it.InProgram ws :=
    fun j x hx it hit => henv j x hx it (List.mem_append_right _ hit)
  cases e with
  | fixed t s g => rfl
  | cup p => rfl
  | juxt a b => rfl
  | placeCup p a i =>
    simp only [ENode.legs]
    cases ha : env a with
    | none => rfl
    | some x => simp only [Option.bind_some, splitItems_append' ws more i x.2 (on2 a x ha)]
  | rotate a k =>
    simp only [ENode.legs]
    cases ha : env a with
    | none => rfl
    | some x => simp only [Option.bind_some, splitItems_append' ws more k x.2 (on2 a x ha)]
  | close a i p =>
    simp only [ENode.legs]
    cases ha : env a with
    | none => rfl
    | some x =>
      simp only [Option.bind_some, splitItems_append' ws more i x.2 (on2 a x ha)]
      cases hc : splitItems ws i x.2 with
      | none => rfl
      | some c =>
        have hc2 : ∀ it ∈ c.2, it.InProgram ws := fun it hit =>
          on2 a x ha it (mem_of_splitItems hc it (Or.inr hit))
        simp only [Option.bind_some, WordProgram.word_append ws more (show p < ws.length from h),
          splitItems_append' ws more _ c.2 hc2]
        cases hd : splitItems ws (2 * (ws.word p).length) c.2 with
        | none => rfl
        | some d =>
          have hd1 : ∀ it ∈ d.1, it.InProgram ws := fun it hit => hc2 it (mem_of_splitItems hd it (Or.inl hit))
          simp only [Option.bind_some, itemsWord_append_prog ws more d.1 hd1]
  | apply m a =>
    simp only [ENode.legs]
    cases ha : env a with
    | none => rfl
    | some x =>
      cases hm : env m with
      | none => rfl
      | some y =>
        simp only [Option.bind_some, itemsWord_append_prog ws more x.2 (on2 a x ha),
          itemsWord_append_prog ws more y.1 (on1 m y hm)]
  | scalar c a => rfl
  | fixedMap t s g => rfl
  | transport p w inv =>
    simp only [ENode.legs, kitItems, WordProgram.word_append ws more (show p < ws.length from h)]
  | detached t w =>
    simp only [ENode.legs, hK t ws more w hB h]
  | mtensor a b => rfl
  | mcomp a b =>
    simp only [ENode.legs]
    cases ha : env a with
    | none => rfl
    | some x =>
      cases hm : env b with
      | none => rfl
      | some y =>
        simp only [Option.bind_some, itemsWord_append_prog ws more x.2 (on2 a x ha),
          itemsWord_append_prog ws more y.1 (on1 b y hm)]
  | bend a k =>
    simp only [ENode.legs]
    cases ha : env a with
    | none => rfl
    | some x => simp only [Option.bind_some, splitItems_append' ws more k x.1 (on1 a x ha)]
  | ident p => rfl
  | rotMap tR tL j k =>
    simp only [ENode.legs]
    cases hR : env tR with
    | none => rfl
    | some xR =>
    cases hL : env tL with
    | none => rfl
    | some xL =>
    cases hJ : env j with
    | none => rfl
    | some xJ =>
    simp only [Option.bind_some, splitItems_append' ws more k xJ.2 (on2 j xJ hJ),
      itemsWord_append_prog ws more xR.1 (on1 tR xR hR), itemsWord_append_prog ws more xL.1 (on1 tL xL hL),
      splitItems_append' ws more _ xR.1 (on1 tR xR hR), splitItems_append' ws more _ xL.1 (on1 tL xL hL),
      splitItems_append' ws more k xL.2 (on2 tL xL hL), itemsWord_append_prog ws more xL.2 (on2 tL xL hL),
      itemsWord_append_prog ws more xR.2 (on2 tR xR hR), itemsWord_append_prog ws more xJ.1 (on1 j xJ hJ)]
    cases hcJ : splitItems ws k xJ.2 with
    | none => rfl
    | some cJ =>
    cases hcR : splitItems ws ((itemsWord ws xR.1).length - k) xR.1 with
    | none => rfl
    | some cR =>
    cases hc_l : splitItems ws ((itemsWord ws xL.1).length - k) xL.1 with
    | none => rfl
    | some cL =>
    cases hcLt : splitItems ws k xL.2 with
    | none => rfl
    | some cLt =>
    simp only [Option.bind_some, splitItems_append' ws more k xR.2 (on2 tR xR hR)]
    cases hcRt : splitItems ws k xR.2 with
    | none => rfl
    | some cRt =>
    have e1 : ∀ it ∈ cJ.1, it.InProgram ws := fun it hit => on2 j xJ hJ it (mem_of_splitItems hcJ it (Or.inl hit))
    have e2 : ∀ it ∈ cR.1, it.InProgram ws := fun it hit => on1 tR xR hR it (mem_of_splitItems hcR it (Or.inl hit))
    have e3 : ∀ it ∈ cL.2, it.InProgram ws := fun it hit => on1 tL xL hL it (mem_of_splitItems hc_l it (Or.inr hit))
    have e4 : ∀ it ∈ cLt.2, it.InProgram ws :=
      fun it hit => on2 tL xL hL it (mem_of_splitItems hcLt it (Or.inr hit))
    have e5 : ∀ it ∈ cR.2, it.InProgram ws := fun it hit => on1 tR xR hR it (mem_of_splitItems hcR it (Or.inr hit))
    have e6 : ∀ it ∈ cLt.1, it.InProgram ws :=
      fun it hit => on2 tL xL hL it (mem_of_splitItems hcLt it (Or.inl hit))
    have e7 : ∀ it ∈ cRt.1, it.InProgram ws :=
      fun it hit => on2 tR xR hR it (mem_of_splitItems hcRt it (Or.inl hit))
    simp only [Option.bind_some, itemsWord_append_prog ws more cJ.1 e1, itemsWord_append_prog ws more cR.1 e2,
      itemsWord_append_prog ws more cL.2 e3, itemsWord_append_prog ws more cLt.2 e4,
      itemsWord_append_prog ws more cR.2 e5, itemsWord_append_prog ws more cLt.1 e6,
      itemsWord_append_prog ws more cRt.1 e7]

/-! ## A record with appended nodes -/

/-- **A record extends another**: its program and its expressions are those of the other with nodes appended. -/
structure Record.Extends (r r' : Record) : Prop where
  program : ∃ more, r'.program = r.program ++ more
  exprs : ∃ new, r'.exprs = r.exprs ++ new

variable {K : RecordKit} {r r' : Record}

theorem Record.Extends.length_le (h : r.Extends r') : r.exprs.length ≤ r'.exprs.length := by
  obtain ⟨new, hn⟩ := h.exprs; rw [hn, List.length_append]; omega

theorem Record.Extends.programLength_le (h : r.Extends r') : r.program.length ≤ r'.program.length := by
  obtain ⟨more, hm⟩ := h.program; rw [hm, List.length_append]; omega

theorem Record.Extends.getElem (h : r.Extends r') (i : ℕ) (hi : i < r.exprs.length) :
    r'.exprs[i]'(lt_of_lt_of_le hi h.length_le) = r.exprs[i] := by
  obtain ⟨new, hn⟩ := h.exprs
  simp only [hn, List.getElem_append_left hi]

theorem Record.Extends.word (h : r.Extends r') (p : ℕ) (hp : p < r.program.length) :
    r'.program.word p = r.program.word p := by
  obtain ⟨more, hm⟩ := h.program; rw [hm]; exact WordProgram.word_append _ _ hp

/-- **The old nodes keep their values.** -/
theorem nodeValue_extend (hK : K.DetachedLocal) (h : r.Extends r') (hB : Backward r.program)
    (hbelow : ∀ e ∈ r.exprs, e.NodesBelow r.program.length) (i : ℕ) (hi : i < r.exprs.length) :
    nodeValue K r' i = nodeValue K r i := by
  obtain ⟨more, hm⟩ := h.program
  obtain ⟨new, hn⟩ := h.exprs
  unfold nodeValue
  rw [hm, hn, valuesFrom_eq, foldApp_getD_append _ _ _ _ hi, ← valuesFrom_eq,
    valuesFrom_append K hK r.program more hB [] r.exprs hbelow]

/-- The items of the old nodes, on the old program, from the items below them. -/
theorem legsFrom_append_program (hK : K.DetachedLocal) (more : WordProgram) (hB : Backward r.program)
    (hbelow : ∀ e ∈ r.exprs, e.NodesBelow r.program.length) (hon : ∀ i x, r.exprLegs K i = some x → ItemsOn r.program x) :
    ∀ i < r.exprs.length, (legsFrom K (r.program ++ more) [] r.exprs).getD i none = r.exprLegs K i := by
  intro i hi
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    rw [legsFrom_eq, foldApp_getD _ _ _ hi, exprLegs_eq K r i hi]
    have henv : (fun j => ((foldApp (fun acc e => e.legs K (r.program ++ more) fun j => acc.getD j none) []
        r.exprs).take i).getD j none) = fun j => if j < i then r.exprLegs K j else none := by
      funext j
      rw [getD_take]
      split
      · rw [← legsFrom_eq]; exact ih j (by omega) (by omega)
      · rfl
    rw [henv]
    refine ENode.legs_append K hK r.program more hB _ (fun j x hx => ?_) _ (hbelow _ (List.getElem_mem hi))
    split at hx
    · exact hon j x hx
    · cases hx

/-- **The old nodes keep their items.** -/
theorem exprLegs_extend (hK : K.DetachedLocal) (h : r.Extends r') (hB : Backward r.program)
    (hbelow : ∀ e ∈ r.exprs, e.NodesBelow r.program.length) (hon : ∀ i x, r.exprLegs K i = some x → ItemsOn r.program x)
    (i : ℕ) (hi : i < r.exprs.length) : r'.exprLegs K i = r.exprLegs K i := by
  obtain ⟨more, hm⟩ := h.program
  obtain ⟨new, hn⟩ := h.exprs
  unfold Record.exprLegs
  rw [hm, hn, legsFrom_eq, foldApp_getD_append _ _ _ _ hi, ← legsFrom_eq]
  exact legsFrom_append_program hK more hB hbelow hon i hi

/-- The items of a well-typed record lie on its program. -/
theorem itemsOn_of_wellTyped (hT : r.WellTyped K) : ∀ i x, r.exprLegs K i = some x → ItemsOn r.program x := by
  intro i x hx
  by_cases hi : i < r.exprs.length
  · obtain ⟨src, tgt, he, -, -, hon⟩ := hT i hi
    rw [hx] at he; cases he; exact hon
  · exfalso
    unfold Record.exprLegs at hx
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by
      rw [legsFrom_eq, length_foldApp]; omega)] at hx
    cases hx

/-- **The invariants at the old nodes, for a record with appended nodes.** -/
structure OldExprs (K : RecordKit) (r : Record) : Prop where
  backward : Backward r.program
  below : ∀ e ∈ r.exprs, e.NodesBelow r.program.length
  typed : r.WellTyped K
  detached : K.DetachedLocal

/-- **The record with appended nodes is well typed** when the new nodes are. -/
theorem wellTyped_extend (hO : OldExprs K r) (h : r.Extends r')
    (hnew : ∀ i, r.exprs.length ≤ i → i < r'.exprs.length → ∃ src tgt, r'.exprLegs K i = some (src, tgt) ∧
      itemsWord r'.program src = (nodeValue K r' i).src ∧ itemsWord r'.program tgt = (nodeValue K r' i).tgt ∧
        ∀ it ∈ src ++ tgt, it.InProgram r'.program) :
    r'.WellTyped K := by
  intro i hi
  by_cases hold : i < r.exprs.length
  · obtain ⟨src, tgt, he, hs, ht, hon⟩ := hO.typed i hold
    obtain ⟨more, hm⟩ := h.program
    refine ⟨src, tgt, ?_, ?_, ?_, ?_⟩
    · rw [exprLegs_extend hO.detached h hO.backward hO.below (itemsOn_of_wellTyped hO.typed) i hold, he]
    · rw [nodeValue_extend hO.detached h hO.backward hO.below i hold, hm,
        itemsWord_append_prog _ _ _ fun it hit => hon it (List.mem_append_left _ hit), hs]
    · rw [nodeValue_extend hO.detached h hO.backward hO.below i hold, hm,
        itemsWord_append_prog _ _ _ fun it hit => hon it (List.mem_append_right _ hit), ht]
    · intro it hit; rw [hm]; exact (hon it hit).append more
  · exact hnew i (by omega) hi

/-- **The record with appended nodes typechecks at its composites** when the new nodes are placed cups. -/
theorem exprTyped_extend (hO : OldExprs K r) (h : r.Extends r') (hT : r.ExprTyped K)
    (hBk : r.ExprsBackward)
    (hnew : ∀ i (hi : i < r'.exprs.length), r.exprs.length ≤ i → ∃ p a j, r'.exprs[i] = .placeCup p a j) :
    r'.ExprTyped K := by
  intro i hi
  by_cases hold : i < r.exprs.length
  · have hv : ∀ c ∈ (r.exprs[i]).refs, nodeValue K r' c = nodeValue K r c := fun c hc =>
      nodeValue_extend hO.detached h hO.backward hO.below c (lt_trans (hBk i hold c hc) hold)
    have hT' := hT i hold
    rw [h.getElem i hold]
    revert hv hT'
    cases r.exprs[i] <;> simp only [ENode.refs, List.mem_cons, forall_eq_or_imp,
      List.not_mem_nil, false_implies, implies_true] <;> intros <;> simp_all
  · obtain ⟨p, a, j, he⟩ := hnew i hi (by omega)
    simp only [he]

/-- **The nodes of the record with appended nodes refer to earlier nodes** when the new nodes do. -/
theorem exprsBackward_extend (h : r.Extends r') (hBk : r.ExprsBackward)
    (hnew : ∀ i (hi : i < r'.exprs.length), r.exprs.length ≤ i → ∀ c ∈ (r'.exprs[i]).refs, c < i) :
    r'.ExprsBackward := by
  intro i hi c hc
  by_cases hold : i < r.exprs.length
  · rw [h.getElem i hold] at hc; exact hBk i hold c hc
  · exact hnew i hi (by omega) c hc

theorem argRefs_sub_refs (e : ENode) : ∀ c ∈ e.argRefs, c ∈ e.refs := by
  intro c hc
  cases e <;> simp_all [ENode.argRefs, ENode.refs]

/-- **Each node of the record with appended nodes is referred to at most once as an argument and at most once as a
map** when the new nodes refer as arguments to distinct nodes that no old node refers to as an argument, and to no
node as a map. -/
theorem exprsLinear_extend {new : List ENode} (hn : r'.exprs = r.exprs ++ new) (hL : r.ExprsLinear)
    (hnodup : (new.flatMap ENode.argRefs).Nodup)
    (hfresh : ∀ c ∈ new.flatMap ENode.argRefs, c ∉ r.exprs.flatMap ENode.argRefs)
    (hmap : new.flatMap ENode.mapRefs = []) : r'.ExprsLinear := by
  intro j
  rw [hn, List.flatMap_append, List.flatMap_append, List.count_append, List.count_append, hmap]
  refine ⟨?_, by simpa using (hL j).2⟩
  by_cases hj : j ∈ new.flatMap ENode.argRefs
  · have h0 : (r.exprs.flatMap ENode.argRefs).count j = 0 := List.count_eq_zero.mpr (hfresh j hj)
    have h1 := List.nodup_iff_count_le_one.mp hnodup j
    omega
  · have h0 : (new.flatMap ENode.argRefs).count j = 0 := List.count_eq_zero.mpr hj
    have h1 := (hL j).1
    omega

/-- **The fixed tensors of the record with appended nodes stand at few letters** when the new ones do. -/
theorem fixedArity_extend (h : r.Extends r') (hbelow : ∀ e ∈ r.exprs, e.NodesBelow r.program.length)
    (hA : ∀ e ∈ r.exprs, match e with
      | .fixed _ s g => (legWord r.program s).length + (legWord r.program g).length ≤ K.arity
      | .fixedMap _ s g => (legWord r.program s).length + (legWord r.program g).length ≤ K.arity
      | _ => True)
    {new : List ENode} (hn : r'.exprs = r.exprs ++ new)
    (hnew : ∀ e ∈ new, match e with
      | .fixed _ s g => (legWord r'.program s).length + (legWord r'.program g).length ≤ K.arity
      | .fixedMap _ s g => (legWord r'.program s).length + (legWord r'.program g).length ≤ K.arity
      | _ => True) :
    ∀ e ∈ r'.exprs, match e with
      | .fixed _ s g => (legWord r'.program s).length + (legWord r'.program g).length ≤ K.arity
      | .fixedMap _ s g => (legWord r'.program s).length + (legWord r'.program g).length ≤ K.arity
      | _ => True := by
  obtain ⟨more, hm⟩ := h.program
  intro e he
  rw [hn, List.mem_append] at he
  rcases he with he | he
  · have ha := hA e he
    have hb := hbelow e he
    cases e with
    | fixed t s g =>
      show (legWord r'.program s).length + (legWord r'.program g).length ≤ K.arity
      rw [hm, legWord_append _ _ s hb.1, legWord_append _ _ g hb.2]; exact ha
    | fixedMap t s g =>
      show (legWord r'.program s).length + (legWord r'.program g).length ≤ K.arity
      rw [hm, legWord_append _ _ s hb.1, legWord_append _ _ g hb.2]; exact ha
    | _ => trivial
  · exact hnew e he

end SymPlGH.Paper.Section14Record
