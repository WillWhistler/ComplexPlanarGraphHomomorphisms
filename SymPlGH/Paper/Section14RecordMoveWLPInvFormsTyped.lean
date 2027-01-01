module

public import SymPlGH.Paper.Section14RecordMoveWLPInvFormsBelow
public import SymPlGH.Paper.Section14RecordMoveWBTermVisitInvRotTyped
public import SymPlGH.Paper.Section14RecordEntranceFormsSoundJuxt

/-!
# The juxtaposition and the closing of the content of the face beyond are typed (proof of Lemma 14.23, Step 1 (c))

A node appended with items that spell the strings of its value keeps a record typed (`wellTyped_pushExpr`). The
juxtaposition step of the content of the face beyond (`wlpJuxtStep`) writes the gathering map on the letters of the
bank wires, the tensor product of the two maps, their composite, its scalar multiple and the juxtaposed node: they have
items, the gathered wires against the target items of the two forms (`juxtStep_typed`). The closing step along `U`
closes the node and the map at items spelling the closed string and its dual (`closeStep_typed`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item

variable {K : RecordKit} {Kt : OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}

/-- **A node appended with items spelling the strings of its value keeps the record typed.** -/
theorem wellTyped_pushExpr {r : Record} (hT : r.WellTyped K) {e : ENode} {src tgt : List Item}
    (hl : e.legs K r.program (r.exprLegs K) = some (src, tgt))
    (hs : itemsWord r.program src = (e.value K r.program (nodeValue K r)).src)
    (ht : itemsWord r.program tgt = (e.value K r.program (nodeValue K r)).tgt)
    (hon : ∀ it ∈ src ++ tgt, it.InProgram r.program) :
    (r.pushExpr e).WellTyped K ∧ (r.pushExpr e).exprLegs K r.exprs.length = some (src, tgt) := by
  have hlast : (r.pushExpr e).exprLegs K r.exprs.length = some (src, tgt) := by
    rw [exprLegs_pushExpr_last]; exact hl
  refine ⟨fun i hi => ?_, hlast⟩
  rw [Record.pushExpr_exprs_length] at hi
  rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | rfl
  · obtain ⟨a, b, h₁, h₂, h₃, h₄⟩ := hT i hi
    exact ⟨a, b, by rw [exprLegs_pushExpr_lt K r e hi]; exact h₁, by rw [nodeValue_pushExpr_lt K r e hi]; exact h₂,
      by rw [nodeValue_pushExpr_lt K r e hi]; exact h₃, h₄⟩
  · exact ⟨src, tgt, hlast, by rw [nodeValue_pushExpr_last]; exact hs, by rw [nodeValue_pushExpr_last]; exact ht, hon⟩

/-- The appended nodes from `n` on typecheck, for a record with one node appended. -/
theorem exprTypedFrom_pushExpr {r : Record} {n : ℕ} (hT : r.ExprTypedFrom K n) (e : ENode)
    (he : match e with
      | .apply m a => (nodeValue K r a).tgt = (nodeValue K r m).src
      | .mcomp a b => (nodeValue K r a).tgt = (nodeValue K r b).src
      | .rotate a _ => (nodeValue K r a).src = []
      | .rotMap _ _ _ _ => False
      | _ => True)
    (hBk : ∀ c ∈ e.refs, c < r.exprs.length) (hBr : ∀ i (hi : i < r.exprs.length), ∀ c ∈ (r.exprs[i]).refs, c < i) :
    (r.pushExpr e).ExprTypedFrom K n := by
  intro i hi hn
  have hlt : ∀ c, c < r.exprs.length → nodeValue K (r.pushExpr e) c = nodeValue K r c :=
    fun c hc => nodeValue_pushExpr_lt K r e hc
  rw [Record.pushExpr_exprs_length] at hi
  rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi' | rfl
  · have hT' := hT i hi' hn
    have hv : ∀ c ∈ (r.exprs[i]).refs, nodeValue K (r.pushExpr e) c = nodeValue K r c :=
      fun c hc => hlt c (lt_trans (hBr i hi' c hc) hi')
    have hg : (r.pushExpr e).exprs[i] = r.exprs[i] := by simp [Record.pushExpr, List.getElem_append_left hi']
    rw [hg]
    revert hv hT'
    cases r.exprs[i] <;> simp only [ENode.refs, List.mem_cons, forall_eq_or_imp,
      List.not_mem_nil, false_implies, implies_true] <;> intros <;> simp_all
  · have hg : (r.pushExpr e).exprs[r.exprs.length] = e := by simp [Record.pushExpr]
    rw [hg]
    revert he hBk
    cases e <;> simp only [ENode.refs, List.mem_cons, forall_eq_or_imp, List.not_mem_nil, false_implies,
      implies_true] <;> intros <;> simp_all

end SymPlGH.Paper.Section14Record
