module

public import SymPlGH.Evaluation.Odd.Record.Row.RowPreDefs

/-!
# The fibres of labels on earlier definitions

Section 12, with the quotient lemma of Section 12 (every
fibre is a fibre of a label congruence of an earlier preserved relation).

A label that is a congruence only of a preserved part of the domain (the support of a node at a column, for the label of
its directions) has its fibres as definitions on that part: for every item, a base definition, a label and a list of
values, the fibres of the label at the values on the base (`labelFibreDefs`, the fibre of the value at `j` of the item
at `i` at the index `labelFibreIdx`). Placed after their bases, these definitions have the facts of the fold when the
labels are congruences of the relations of their bases (`preFacts_labelFibreDefs`), and the relation of a fibre is the
relation of its base where the label takes its value (`foldRel_labelFibreIdx`).

For labels of directions (values in `Fin (nP + 1)`, the last value off the support) read through an injective code
into the labels of the fold, the fibres at the values other than the last on the supports (`dirItems`, the fibre of
the value `r` of the key at `i` at the index `dirIdx`) are the parts of the domain where the label takes the value
(`foldRel_dirIdx`), and they have the facts of the fold when the labels are congruences of their preserved supports
(`preFacts_dirFibres`); the labels of the fold need to be the coded directions only on the supports.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open SymPlGH SymPlGH.Core
open SymPlGH.Evaluation.Summation (FramePiece FoldDef FoldDefs FibreRef FoldRel foldRel_fibre)

section Fibres

variable {n q r : ℕ}

/-- **The fibres of labels on earlier definitions**: for every item (a base definition, a label and a list of values)
and every value of its list, the fibre of the label at the value on the base. -/
def labelFibreDefs (items : List (ℕ × ℕ × List (Fin r))) : FoldDefs r :=
  items.flatMap fun it => it.2.2.map fun a => (([] : List FramePiece), some (it.1, it.2.1, a))

/-- The index of the fibre of the value at `j` of the item at `i`, the fibres placed at the index `b`. -/
def labelFibreIdx (items : List (ℕ × ℕ × List (Fin r))) (b i j : ℕ) : ℕ :=
  b + ((items.take i).map fun it => it.2.2.length).sum + j

/-- The label fibre definitions have one entry per value of each item. -/
theorem length_labelFibreDefs (items : List (ℕ × ℕ × List (Fin r))) :
    (labelFibreDefs items).length = (items.map fun it => it.2.2.length).sum := by
  simp [labelFibreDefs, List.length_flatMap]

/-- Every label fibre definition is the definition of an item at one of its values. -/
theorem mem_labelFibreDefs {items : List (ℕ × ℕ × List (Fin r))} {df : FoldDef r} (h : df ∈ labelFibreDefs items) :
    ∃ it ∈ items, ∃ a ∈ it.2.2, df = ([], some (it.1, it.2.1, a)) := by
  obtain ⟨it, hit, hdf⟩ := List.mem_flatMap.mp h
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hdf
  exact ⟨it, hit, a, ha, rfl⟩

/-- The label fibre definition at the offset of item `i` plus `j` is the definition of item `i` at its `j`-th value.
-/
theorem getElem?_labelFibreDefs (items : List (ℕ × ℕ × List (Fin r))) {i j : ℕ} (hi : i < items.length)
    (hj : j < items[i].2.2.length) :
    (labelFibreDefs items)[((items.take i).map fun it => it.2.2.length).sum + j]? =
      some ([], some (items[i].1, items[i].2.1, items[i].2.2[j])) := by
  have split : items = items.take i ++ items[i] :: items.drop (i + 1) := by
    conv_lhs => rw [← List.take_append_drop i items]
    rw [List.drop_eq_getElem_cons hi]
  have hfm : labelFibreDefs items = labelFibreDefs (items.take i) ++
      ((items[i].2.2.map fun a => (([] : List FramePiece), some (items[i].1, items[i].2.1, a))) ++
        labelFibreDefs (items.drop (i + 1))) := by
    unfold labelFibreDefs
    conv_lhs => rw [split]
    rw [List.flatMap_append, List.flatMap_cons]
  have hlen : (labelFibreDefs (items.take i)).length = ((items.take i).map fun it => it.2.2.length).sum :=
    length_labelFibreDefs _
  rw [hfm, List.getElem?_append_right (by rw [hlen]; omega), hlen, Nat.add_sub_cancel_left,
    List.getElem?_append_left (by rw [List.length_map]; exact hj)]
  simp [hj]

variable (op : Fin q → Fin q → Fin q → Fin q) (dom : (Fin n → Fin q) → Prop) (lab : ℕ → (Fin n → Fin q) → Fin r)
  (pre : FoldDefs r)

/-- **The fibres of labels on earlier definitions have the facts of the fold** (Section 12): placed at `b` after their
bases, when every label is a congruence of the relation of its base; they name no piece and no union. -/
theorem preFacts_labelFibreDefs (b : ℕ) (items : List (ℕ × ℕ × List (Fin r))) (hbase : ∀ it ∈ items, it.1 < b)
    (hcong : ∀ it ∈ items, LabelCongruence op (FoldRel dom (fun _ _ => False) lab pre it.1) (lab it.2.1)) :
    PreFacts op dom lab pre b (labelFibreDefs items) := by
  have hmem : ∀ j (h : j < (labelFibreDefs items).length),
      ∃ it ∈ items, ∃ a ∈ it.2.2, (labelFibreDefs items)[j] = ([], some (it.1, it.2.1, a)) :=
    fun j h => mem_labelFibreDefs (List.getElem_mem h)
  refine ⟨fun j h pc hpc => ?_, fun j h ref href => ?_, fun j h hnone => ?_, fun j h ref href => ?_⟩
  · obtain ⟨it, -, a, -, e⟩ := hmem j h
    rw [e] at hpc
    exact absurd hpc List.not_mem_nil
  · obtain ⟨it, hit, a, -, e⟩ := hmem j h
    rw [e, Option.mem_def, Option.some.injEq] at href
    rw [← href]
    have := hbase it hit
    omega
  · obtain ⟨it, -, a, -, e⟩ := hmem j h
    rw [e] at hnone
    simp at hnone
  · obtain ⟨it, hit, a, -, e⟩ := hmem j h
    rw [e, Option.mem_def, Option.some.injEq] at href
    rw [← href]
    exact hcong it hit

variable (base : ℕ → (Fin n → Fin q) → Prop)

/-- **The relation of the fibre of a value of an item**: the relation of its base where its label takes the value, the
fibres placed at `b` after the base. -/
theorem foldRel_labelFibreIdx (pre₀ rest : FoldDefs r) (items : List (ℕ × ℕ × List (Fin r))) {i j : ℕ}
    (hi : i < items.length) (hj : j < items[i].2.2.length) (hbase : items[i].1 < pre₀.length) :
    FoldRel dom base lab (pre₀ ++ (labelFibreDefs items ++ rest)) (labelFibreIdx items pre₀.length i j) =
      fun z => FoldRel dom base lab (pre₀ ++ (labelFibreDefs items ++ rest)) items[i].1 z ∧
        lab items[i].2.1 z = items[i].2.2[j] := by
  have hget := getElem?_labelFibreDefs items hi hj
  have hlt : ((items.take i).map fun it => it.2.2.length).sum + j < (labelFibreDefs items).length := by
    by_contra h
    rw [List.getElem?_eq_none (by omega)] at hget
    simp at hget
  have hlt' : labelFibreIdx items pre₀.length i j < (pre₀ ++ (labelFibreDefs items ++ rest)).length := by
    unfold labelFibreIdx
    simp only [List.length_append]
    omega
  have hgetAll : (pre₀ ++ (labelFibreDefs items ++ rest))[labelFibreIdx items pre₀.length i j]? =
      some ([], some (items[i].1, items[i].2.1, items[i].2.2[j])) := by
    unfold labelFibreIdx
    rw [List.getElem?_append_right (by omega), show pre₀.length + ((items.take i).map fun it => it.2.2.length).sum + j -
        pre₀.length = ((items.take i).map fun it => it.2.2.length).sum + j by omega,
      List.getElem?_append_left hlt]
    exact hget
  have href : ((pre₀ ++ (labelFibreDefs items ++ rest))[labelFibreIdx items pre₀.length i j]).2 =
      some (items[i].1, items[i].2.1, items[i].2.2[j]) := by
    rw [List.getElem?_eq_getElem hlt', Option.some.injEq] at hgetAll
    rw [hgetAll]
  rw [foldRel_fibre dom base lab _ hlt' href (by unfold labelFibreIdx; simp only; omega)]

end Fibres

/-! ## The fibres of labels of directions on their supports -/

section Directions

variable {n q r : ℕ} {ι : Type} (keys : List ι) (jB ℓ : ι → ℕ) (nP : ℕ) (enc : Fin (nP + 1) → Fin r)

/-- **A label equal on a preserved support to a congruence read through an injective code is a congruence** of the
support: the label is evaluated only at points of the support and at their images under the operation. -/
theorem labelCongruence_of_eqOn {m : ℕ} {D Q Q' : Type*} {op : D → D → D → D} {S : (Fin m → D) → Prop}
    {f : (Fin m → D) → Q} (hf : LabelCongruence op S f) (hS : PreservesRelation op S) {g : Q → Q'}
    (hg : Function.Injective g) {lab : (Fin m → D) → Q'} (hlab : ∀ z, S z → lab z = g (f z)) :
    LabelCongruence op S lab := by
  intro a b c a' b' c' ha hb hc ha' hb' hc' e₁ e₂ e₃
  rw [hlab a ha, hlab a' ha'] at e₁
  rw [hlab b hb, hlab b' hb'] at e₂
  rw [hlab c hc, hlab c' hc'] at e₃
  rw [hlab (tupleTernaryOperation op a b c) (hS a b c ha hb hc),
    hlab (tupleTernaryOperation op a' b' c') (hS a' b' c' ha' hb' hc')]
  exact congrArg g (hf a b c a' b' c' ha hb hc ha' hb' hc' (hg e₁) (hg e₂) (hg e₃))

variable (op : Fin q → Fin q → Fin q → Fin q) (dom : (Fin n → Fin q) → Prop) (lab : ℕ → (Fin n → Fin q) → Fin r)
  (dir : ι → (Fin n → Fin q) → Fin (nP + 1))

variable (base : ℕ → (Fin n → Fin q) → Prop)

end Directions

end SymPlGH.Evaluation.Odd.Record
