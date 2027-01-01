module

public import SymPlGH.Problem.Spectator.SpectatorRankFactorProgram
public import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Two framed coordinate slots per spectator vertex

The second slot at a diagonal vertex is a zero row or column. The
matrix has its rectangular edge block in the left-to-right corner,
with a zero entry at every other position.
-/

@[expose] public section

namespace SymPlGH.TwoSorted.Spectator

open scoped Classical BigOperators

noncomputable section

private theorem dimension_le_two (restricted : Bool) : spinDimension restricted ≤ 2 := by
  cases restricted <;> decide

private def slotEmbedding {V : Type} (restricted : V → Bool) :
    Coordinates restricted ↪ (V × Fin 2) where
  toFun i := (i.1,⟨i.2.val,i.2.isLt.trans_le (dimension_le_two (restricted i.1))⟩)
  inj' := by
    rintro ⟨v,i⟩ ⟨w,j⟩ equal
    have vertices : v = w := congrArg Prod.fst equal
    subst w
    have slots : i = j := Fin.ext (congrArg (fun s : V × Fin 2 => s.2.val) equal)
    subst j
    rfl

/-- The basis coefficient addressed by a physical slot. For a
restricted spin the first slot reads the diagonal vector and the
second has coefficient zero. -/
def slotBasis (restricted : Bool) (bit slot : Fin 2) : ZMod 2 :=
  if restricted then (if slot = 0 then 1 else 0) else (if bit = slot then 1 else 0)

/-- The ordinary binary dot product of two given slot basis vectors. -/
def slotPair (leftRestricted rightRestricted : Bool) (i j : Fin 2) : ZMod 2 :=
  ∑ bit : Fin 2, slotBasis leftRestricted bit i * slotBasis rightRestricted bit j

private def embeddingMatrix {I U : Type} (entry : I ↪ U) : Matrix U I (ZMod 2) :=
  fun u i => if u = entry i then 1 else 0

/-- The two slots on every vertex, in the same two-shore order as the input. -/
abbrev Slots (g : GraphCode) :=
  (Fin g.leftVertices × Fin 2) ⊕ (Fin g.rightVertices × Fin 2)

private def leftEmbedding (g : GraphCode) (left : Fin g.leftVertices → Bool) :
    Coordinates left ↪ Slots g :=
  (slotEmbedding left).trans ⟨Sum.inl,Sum.inl_injective⟩

private def rightEmbedding (g : GraphCode) (right : Fin g.rightVertices → Bool) :
    Coordinates right ↪ Slots g :=
  (slotEmbedding right).trans ⟨Sum.inr,Sum.inr_injective⟩

end
end SymPlGH.TwoSorted.Spectator
