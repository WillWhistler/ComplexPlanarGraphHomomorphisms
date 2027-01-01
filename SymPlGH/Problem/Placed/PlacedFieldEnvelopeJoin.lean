module

public import SymPlGH.Problem.Marked.MarkedEnvelopeDecoder
public import SymPlGH.Problem.Marked.MarkedParallelEnvelope
public import SymPlGH.Problem.Placed.PlacedFieldDecoderCut

/-!
# The original field decoder with any placed square word

The square word may land on either shore. The second input
keeps the original charge of the field inclusion. Gluing the
marked adjoints lands on the original neutral output.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.FieldReaderCycle

open SymPlGH.TwoSorted.MarkedRectangularOperator
open scoped Matrix Classical Kronecker

variable {l r n : ℕ} {P : Presentation l r} {R : ResiduePalette P}
  {p : Fin 1 → R.PortCurrent} {word : Fin n → Bool} {grade : Fin n → R.PortCurrent}
  {X J A : Type*} [Fintype J] [Fintype A]

/-- A square word and a field range on the two original decoder
inputs give its complete supported table on the new ordered word. -/
theorem table_placedFieldDecoder_onEnvelope
    (G : MarkedRectangularOperator R rightControl word p grade)
    (F : MarkedRectangularOperator R rightControl leftOutputs p 0)
    (S : MarkedRectangularOperator R rightControl rightControl p p)
    (M : MarkedMirrorPlacement R) (embed : P.field.K →+* ℂ)
    (edge : ∀ x y, embed (P.block x y ^ (M.period-1)) = star (embed (P.block x y)))
    (left : ∀ m x, embed (P.leftFields.get (M.leftLabel m) x) = star (embed (P.leftFields.get m x)))
    (right : ∀ m y, embed (P.rightFields.get (M.rightLabel m) y) = star (embed (P.rightFields.get m y)))
    (pins : X → Fin n → Fin l ⊕ Fin r)
    (K : Matrix (Fin r) J ℂ) (U : Matrix X J ℂ)
    (V : Matrix (Fin r) A ℂ) (Y : Matrix (Fin l × Fin l) A ℂ)
    (s t d : ℂ) (D : Matrix (Fin r) (J×A) ℂ)
    (squareRead : (G.table.submatrix pins (controlEmbedding l r)).map embed = s • (U*Kᴴ))
    (fieldRead : ((F.conjugate M).table.submatrix (outputEmbedding l r) (controlEmbedding l r)).map embed =
      t • (Y*Vᴴ))
    (decode : occupiedFieldDecoder S (placedReaderGram F M) embed K V = d • D) :
    let E := G.parallel (F.conjugate M)
    let S₀ := placedFieldDecoder S (placedReaderGram F M)
    let input := fun x : X × (Fin l × Fin l) => Fin.append (pins x.1) (outputEmbedding l r x.2)
    (((E.adjoint M).series S₀).table.submatrix (controlEmbedding l r) input).map embed =
      (star (s*t)*d) • (D*(U ⊗ₖ Y)ᴴ) := by
  dsimp only
  have envelope := table_parallelEnvelope G (F.conjugate M) embed pins (controlEmbedding l r)
    (outputEmbedding l r) (controlEmbedding l r) K U V Y s t squareRead fieldRead
  have readDecoder := (occupiedFieldDecoder_eq_cut S (placedReaderGram F M) embed K V).symm.trans decode
  exact table_decoderAfterEnvelope (G.parallel (F.conjugate M)) (placedFieldDecoder S (placedReaderGram F M))
    M embed edge left right (decoderControlEmbedding l r) _ _ decoderControlEmbedding_complete
    (K ⊗ₖ V) (U ⊗ₖ Y) D (s*t) d envelope readDecoder

end SymPlGH.TwoSorted.FieldReaderCycle
