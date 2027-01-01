module

public import SymPlGH.Paper.Section14RecordMoveWLPValue
public import SymPlGH.Paper.Section14RecordPlusValueFold

/-!
# The content of the face beyond the leg of `P_z` after the move: the nodes (Lemma 14.11)

The four nodes that the move writes for the content of the face beyond the leg of `P_z` (`beyondNodes`) have the
value of `beyond_value`: the old content rotated, the emitted vector beside it, the closing along `U` and the rotation
back (`beyondNodes_value`); without `U` the closing is over the empty string (`beyondNodes_value_none`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner

/-- **The value of a node from its operation**, at a node of the list. -/
theorem nodeValue_at (K : RecordKit) (r : Record) {i : ℕ} {x : ENode} (h : r.exprs[i]? = some x) :
    nodeValue K r i = x.value K r.program fun j => if j < i then nodeValue K r j else NVal.unit := by
  obtain ⟨hi, he⟩ := List.getElem?_eq_some_iff.mp h
  rw [nodeValue_eq K r i hi, he]

section Nodes

variable (K : RecordKit) (r : Record) (pre : List ENode) (ρ E k₁ k₂ k₃ : ℕ)

/-- **The content of the face beyond after the move**, with `U`. -/
theorem beyondNodes_value (key pU : ℕ) (inv : Bool)
    (h : r.exprs = pre ++ beyondNodes pre.length ρ E k₁ k₂ k₃ (some (key, pU, inv)))
    (hρ : ρ < pre.length) (hE : E < pre.length) :
    nodeValue K r (pre.length + 3) = NVal.rotateOut k₃ (NVal.closeOut K.A.dim k₂ (r.program.word pU).length
      (NVal.tensor (nodeValue K r E) (NVal.rotateOut k₁ (nodeValue K r ρ)))) := by
  have g : ∀ j (hj : j < 4), r.exprs[pre.length + j]? =
      (beyondNodes pre.length ρ E k₁ k₂ k₃ (some (key, pU, inv)))[j]? := by
    intro j _
    rw [h, List.getElem?_append_right (by omega), Nat.add_sub_cancel_left]
  have v₀ : nodeValue K r pre.length = NVal.rotateOut k₁ (nodeValue K r ρ) := by
    have := g 0 (by omega)
    simp only [Nat.add_zero, beyondNodes, List.getElem?_cons_zero] at this
    rw [nodeValue_at K r this]
    simp only [ENode.value, if_pos hρ]
  have v₁ : nodeValue K r (pre.length + 1) =
      NVal.tensor (nodeValue K r E) (NVal.rotateOut k₁ (nodeValue K r ρ)) := by
    have := g 1 (by omega)
    simp only [beyondNodes] at this
    rw [nodeValue_at K r this]
    simp only [ENode.value, if_pos (show E < pre.length + 1 by omega), if_pos (show pre.length < pre.length + 1 by omega),
      v₀]
  have v₂ : nodeValue K r (pre.length + 2) = NVal.closeOut K.A.dim k₂ (r.program.word pU).length
      (NVal.tensor (nodeValue K r E) (NVal.rotateOut k₁ (nodeValue K r ρ))) := by
    have := g 2 (by omega)
    simp only [beyondNodes] at this
    rw [nodeValue_at K r this]
    simp only [ENode.value, if_pos (show pre.length + 1 < pre.length + 2 by omega), v₁]
  have := g 3 (by omega)
  simp only [beyondNodes] at this
  rw [nodeValue_at K r this]
  simp only [ENode.value, if_pos (show pre.length + 2 < pre.length + 3 by omega), v₂]

/-- **The content of the face beyond after the move**, without `U`. -/
theorem beyondNodes_value_none (h : r.exprs = pre ++ beyondNodes pre.length ρ E k₁ k₂ k₃ none)
    (hρ : ρ < pre.length) (hE : E < pre.length) :
    nodeValue K r (pre.length + 3) = NVal.rotateOut k₃ (NVal.rotateOut 0
      (NVal.tensor (nodeValue K r E) (NVal.rotateOut k₁ (nodeValue K r ρ)))) := by
  have g : ∀ j (hj : j < 4), r.exprs[pre.length + j]? =
      (beyondNodes pre.length ρ E k₁ k₂ k₃ none)[j]? := by
    intro j _
    rw [h, List.getElem?_append_right (by omega), Nat.add_sub_cancel_left]
  have v₀ : nodeValue K r pre.length = NVal.rotateOut k₁ (nodeValue K r ρ) := by
    have := g 0 (by omega)
    simp only [Nat.add_zero, beyondNodes, List.getElem?_cons_zero] at this
    rw [nodeValue_at K r this]
    simp only [ENode.value, if_pos hρ]
  have v₁ : nodeValue K r (pre.length + 1) =
      NVal.tensor (nodeValue K r E) (NVal.rotateOut k₁ (nodeValue K r ρ)) := by
    have := g 1 (by omega)
    simp only [beyondNodes] at this
    rw [nodeValue_at K r this]
    simp only [ENode.value, if_pos (show E < pre.length + 1 by omega), if_pos (show pre.length < pre.length + 1 by omega),
      v₀]
  have v₂ : nodeValue K r (pre.length + 2) = NVal.rotateOut 0
      (NVal.tensor (nodeValue K r E) (NVal.rotateOut k₁ (nodeValue K r ρ))) := by
    have := g 2 (by omega)
    simp only [beyondNodes] at this
    rw [nodeValue_at K r this]
    simp only [ENode.value, if_pos (show pre.length + 1 < pre.length + 2 by omega), v₁]
  have := g 3 (by omega)
  simp only [beyondNodes] at this
  rw [nodeValue_at K r this]
  simp only [ENode.value, if_pos (show pre.length + 2 < pre.length + 3 by omega), v₂]

end Nodes

/-- **The value without `U`**: the emitted vector beside the old content, nothing summed. -/
theorem beyond_value_none (dim : ℕ → ℕ) (E V : NVal) (a b p s : ℕ) (hE : E.tgt.length = a + b)
    (hV : V.tgt.length = p + s) (xp y nn xs : List ℕ) (hp : xp.length = p) (hy : y.length = a)
    (hn : nn.length = b) (hs : xs.length = s) :
    (NVal.rotateOut (a + b + s) (NVal.rotateOut 0 (NVal.tensor E (NVal.rotateOut p V)))).f
        (xp ++ y ++ nn ++ xs) [] =
      sumOver dim (E.tgt.drop (a + b)) fun w => E.f (y ++ nn ++ w) [] * V.f (xp ++ w.reverse ++ xs) [] := by
  rw [List.drop_of_length_le (by omega)]
  simp only [sumOver, List.reverse_nil, List.append_nil]
  have l1 : (NVal.rotateOut p V).tgt.length = p + s := by
    simp only [NVal.rotateOut, List.length_append, List.length_drop, List.length_take, hV]; omega
  have l2 : (NVal.tensor E (NVal.rotateOut p V)).tgt.length = a + b + (p + s) := by
    simp only [NVal.tensor, List.length_append, l1, hE]
  have l3 : (NVal.rotateOut 0 (NVal.tensor E (NVal.rotateOut p V))).tgt.length = a + b + (p + s) := by
    show ((NVal.tensor E (NVal.rotateOut p V)).tgt.drop 0 ++ (NVal.tensor E (NVal.rotateOut p V)).tgt.take 0).length = _
    rw [List.drop_zero, List.take_zero, List.append_nil, l2]
  show (NVal.rotateOut 0 (NVal.tensor E (NVal.rotateOut p V))).f
    ((xp ++ y ++ nn ++ xs).drop (_ - (a + b + s)) ++ (xp ++ y ++ nn ++ xs).take (_ - (a + b + s))) [] = _
  rw [l3, show a + b + (p + s) - (a + b + s) = p by omega, List.append_assoc, List.append_assoc,
    List.drop_left' hp, List.take_left' hp]
  show (NVal.tensor E (NVal.rotateOut p V)).f
    ((y ++ (nn ++ xs) ++ xp).drop (_ - 0) ++ (y ++ (nn ++ xs) ++ xp).take (_ - 0)) [] = _
  rw [l2, Nat.sub_zero, List.drop_of_length_le (by simp; omega), List.take_of_length_le (by simp; omega),
    List.nil_append]
  show E.f ((y ++ (nn ++ xs) ++ xp).take E.tgt.length) ([].take E.src.length) *
    (NVal.rotateOut p V).f ((y ++ (nn ++ xs) ++ xp).drop E.tgt.length) ([].drop E.src.length) = _
  rw [hE, ← List.append_assoc, List.append_assoc (y ++ nn), List.take_left' (by simp; omega),
    List.drop_left' (by simp; omega), List.take_nil, List.drop_nil]
  congr 1
  show V.f ((xs ++ xp).drop (V.tgt.length - p) ++ (xs ++ xp).take (V.tgt.length - p)) [] = _
  rw [hV, show p + s - p = s by omega, List.drop_left' hs, List.take_left' hs]

end SymPlGH.Paper.Section14Record
