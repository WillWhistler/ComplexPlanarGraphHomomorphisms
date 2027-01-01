module

public import SymPlGH.Paper.Section14RecordPlusLegs

/-!
# The nodes of an expression list, one after the other

The values of the nodes of the expressions of a record (`valuesFrom`), their items (`legsFrom`) and their expansions
(`PlusCatalogue.plusFrom`) are written node after node, each from those before it (`foldApp`). So the entry at the
address `i` is the entry of the node `i` computed from the entries at the addresses below `i`, the others being the
unit (`nodeValue_eq`, `exprLegs_eq`). The fixed scalars of a node of the expressions are those of its `scalar` nodes,
following its operands (`Record.scalarsBelow`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner

section Fold

variable {α β : Type} (g : List α → β → α)

/-- **The entries of a list, each from those before it.** -/
def foldApp : List α → List β → List α
  | acc, [] => acc
  | acc, e :: rest => foldApp (acc ++ [g acc e]) rest

theorem foldApp_prefix : ∀ (es : List β) (acc : List α), ∃ more, foldApp g acc es = acc ++ more ∧ more.length = es.length
  | [], acc => ⟨[], by simp [foldApp], rfl⟩
  | e :: rest, acc => by
      obtain ⟨more, h1, h2⟩ := foldApp_prefix rest (acc ++ [g acc e])
      exact ⟨g acc e :: more, by simp [foldApp, h1], by simp [h2]⟩

theorem foldApp_get : ∀ (es : List β) (acc : List α) (i : ℕ) (hi : i < es.length),
    (foldApp g acc es)[acc.length + i]? = some (g ((foldApp g acc es).take (acc.length + i)) es[i])
  | [], _, i, hi => absurd hi (by simp)
  | e :: rest, acc, 0, _ => by
      obtain ⟨more, h1, _⟩ := foldApp_prefix g rest (acc ++ [g acc e])
      simp only [foldApp, h1, Nat.add_zero, List.getElem_cons_zero]
      rw [List.append_assoc, List.getElem?_append_right (le_refl _), Nat.sub_self, List.take_left' rfl]
      rfl
  | e :: rest, acc, i + 1, hi => by
      have := foldApp_get rest (acc ++ [g acc e]) i (by simpa using hi)
      simp only [List.length_append, List.length_singleton] at this
      simp only [foldApp, List.getElem_cons_succ]
      rw [show acc.length + (i + 1) = acc.length + 1 + i by omega]
      exact this

theorem foldApp_getD (es : List β) (i : ℕ) (hi : i < es.length) (d : α) :
    (foldApp g [] es).getD i d = g ((foldApp g [] es).take i) es[i] := by
  have := foldApp_get g es [] i hi
  simp only [List.length_nil, Nat.zero_add] at this
  rw [List.getD_eq_getElem?_getD, this]
  rfl

theorem getD_take (l : List α) (i j : ℕ) (d : α) : (l.take i).getD j d = if j < i then l.getD j d else d := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_take]
  split <;> rfl

theorem length_foldApp (es : List β) : (foldApp g [] es).length = es.length := by
  obtain ⟨more, h1, h2⟩ := foldApp_prefix g es []
  rw [h1, List.nil_append, h2]

end Fold

theorem valuesFrom_eq (K : RecordKit) (ws : WordProgram) :
    ∀ (acc : List NVal) (es : List ENode),
      valuesFrom K ws acc es = foldApp (fun acc e => e.value K ws fun j => acc.getD j NVal.unit) acc es
  | _, [] => rfl
  | acc, e :: rest => valuesFrom_eq K ws _ rest

theorem legsFrom_eq (K : RecordKit) (ws : WordProgram) :
    ∀ (acc : List (Option (List Item × List Item))) (es : List ENode),
      legsFrom K ws acc es = foldApp (fun acc e => e.legs K ws fun j => acc.getD j none) acc es
  | _, [] => rfl
  | acc, e :: rest => legsFrom_eq K ws _ rest

/-- **The value of a node** is computed from the values of the nodes below it. -/
theorem nodeValue_eq (K : RecordKit) (r : Record) (i : ℕ) (hi : i < r.exprs.length) :
    nodeValue K r i = (r.exprs[i]).value K r.program fun j => if j < i then nodeValue K r j else NVal.unit := by
  unfold nodeValue
  rw [valuesFrom_eq, foldApp_getD _ _ _ hi]
  congr 1
  funext j
  rw [getD_take]

/-- **The items of a node** are computed from the items of the nodes below it. -/
theorem exprLegs_eq (K : RecordKit) (r : Record) (i : ℕ) (hi : i < r.exprs.length) :
    r.exprLegs K i = (r.exprs[i]).legs K r.program fun j => if j < i then r.exprLegs K j else none := by
  unfold Record.exprLegs
  rw [legsFrom_eq, foldApp_getD _ _ _ hi]
  congr 1
  funext j
  rw [getD_take]

/-! ## The fixed scalars below a node -/

/-- **The fixed scalars of a node**, given those of the earlier nodes: a `scalar` node adds its scalar to those of its
operand; a node with operands has the scalars of its operands; the other nodes have none. -/
def ENode.scalars (env : ℕ → List ℕ) : ENode → List ℕ
  | .scalar c a => c :: env a
  | .juxt a b => env a ++ env b
  | .mtensor a b => env a ++ env b
  | .apply m a => env a ++ env m
  | .mcomp a b => env a ++ env b
  | .placeCup _ a _ => env a
  | .rotate a _ => env a
  | .close a _ _ => env a
  | .bend a _ => env a
  | .rotMap tR tL j _ => env tR ++ env tL ++ env j
  | _ => []

/-- **The fixed scalars below the node at an address**, with multiplicity. -/
def Record.scalarsBelow (r : Record) (i : ℕ) : List ℕ :=
  (foldApp (fun acc e => e.scalars fun j => acc.getD j []) [] r.exprs).getD i []

theorem scalarsBelow_eq (r : Record) (i : ℕ) (hi : i < r.exprs.length) :
    r.scalarsBelow i = (r.exprs[i]).scalars fun j => if j < i then r.scalarsBelow j else [] := by
  unfold Record.scalarsBelow
  rw [foldApp_getD _ _ _ hi]
  congr 1
  funext j
  rw [getD_take]

/-- **Every fixed scalar is taken out once** (the expansion of Section 14.10: "a sub-expression occurs in the expression
once"): the scalars below the content of the plane are among the first `m` fixed scalars of the kit, each as often as
the record has `scalar` nodes for it. -/
def Record.ScalarsOnce (r : Record) (root m : ℕ) : Prop :=
  (∀ c ∈ r.scalarsBelow root, c < m) ∧ ∀ c < m, (r.scalarsBelow root).count c = r.scalarExponents c

end SymPlGH.Paper.Section14Record
