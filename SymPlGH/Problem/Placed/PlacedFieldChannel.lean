module

public import SymPlGH.Problem.Placed.PlacedFieldRange
public import SymPlGH.Problem.Marked.MarkedChannelRotation
public import SymPlGH.Core.AdjacentGramChoi

/-!
# The native neutral channel cut of a field reader

The field reader has two neutral left ports and one charged right
port. Sewing to its mate on the right gives the Gram. A cyclic
rotation of the surviving four left ports gives the Choi map.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.FieldReaderCycle

open SymPlGH.Envelope SymPlGH
open scoped Matrix Classical

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P}
  {p : Fin 1 → R.PortCurrent}
  (F : MarkedRectangularOperator R rightControl leftOutputs p (fun _ => 0))
  (M : MarkedMirrorPlacement R)

abbrev PlacedFieldChannel.channelWord := MarkedRectangularOperator.neutralChannelWord false
open PlacedFieldChannel

theorem leftOutputs_eq_channelWord : leftOutputs = channelWord := by
  funext i
  fin_cases i <;> rfl

def recastFieldHost {u v : Fin 2 → Bool} {a b : Fin 2 → R.PortCurrent}
    (word : u = v) (currents : a = b)
    (G : MarkedRectangularOperator R u u a a) :
    MarkedRectangularOperator R v v b b :=
  currents ▸ word ▸ G

private theorem table_recastFieldHost {u v : Fin 2 → Bool} {a b : Fin 2 → R.PortCurrent}
    (word : u = v) (currents : a = b) (G : MarkedRectangularOperator R u u a a) :
    (recastFieldHost word currents G).table = G.table := by
  subst v b
  rfl

/-- The neutral channel on the physical left word. Its coefficients
read the conjugated Kraus matrices when the right pin is summed. -/
def placedConjugateFieldChannel :
    MarkedRectangularOperator R channelWord channelWord (fun _ => 0) (fun _ => 0) :=
  (recastFieldHost leftOutputs_eq_channelWord (neg_zero : -(0 : Fin 2 → R.PortCurrent) = 0)
    (placedFieldHostReturn F M)).rotateNeutralChannel

/-- Ordered neutral channel pins for a physical matrix entry. -/
def fieldChannelPins (l r : ℕ) (p : Fin l × Fin l) : Fin 2 → Fin l ⊕ Fin r :=
  outputEmbedding l r p.swap

/-- Number the Kraus matrices for the adjacent-Choi convention. The
first slot in the Gram is the column input and the second the row
output of a Kraus matrix. -/
def fieldChannelFactor (embed : P.field.K →+* ℂ)
    (V : Fin r → Fin l × Fin l → P.field.K) : Matrix (Fin l × Fin l) (Fin r) ℂ :=
  conjugatedFieldMatrix embed V |>.submatrix Prod.swap id

variable
  (embed : P.field.K →+* ℂ) (conj : P.field.K →+* P.field.K)
  (compatible : ∀ z, embed (conj z) = star (embed z))
  (edge : ∀ x y, P.block x y ^ (M.period-1) = conj (P.block x y))
  (left : ∀ m x, P.leftFields.get (M.leftLabel m) x = conj (P.leftFields.get m x))
  (right : ∀ m y, P.rightFields.get (M.rightLabel m) y = conj (P.rightFields.get m y))
  (V : Fin r → Fin l × Fin l → P.field.K) (scale : P.field.K)
  (read : ∀ y x, F.table (outputEmbedding l r x) (controlEmbedding l r y) = scale * V y x)

include compatible edge left right read in
/-- Exact read of the underlying actual channel, including the
scalar squared norm from the literal reader. -/
theorem placedConjugateFieldChannel_table :
    ((placedConjugateFieldChannel F M).table.submatrix (fieldChannelPins l r) (fieldChannelPins l r)).map embed =
      embed (conj scale * scale) • adjacentChoiOperator
        (fieldChannelFactor embed V * (fieldChannelFactor embed V)ᴴ) := by
  ext a b
  rcases a with ⟨x,x'⟩
  rcases b with ⟨z,z'⟩
  change embed ((placedConjugateFieldChannel F M).table ![.inl x,.inl x'] ![.inl z,.inl z']) = _
  unfold placedConjugateFieldChannel
  rw [MarkedRectangularOperator.table_rotateNeutralChannel,table_recastFieldHost]
  have h := congrArg (fun G : Matrix (Fin l × Fin l) (Fin l × Fin l) ℂ => G (x,z) (x',z'))
    (placedFieldHostReturn_gram F M embed conj compatible edge left right V scale read)
  exact h

end SymPlGH.TwoSorted.FieldReaderCycle
