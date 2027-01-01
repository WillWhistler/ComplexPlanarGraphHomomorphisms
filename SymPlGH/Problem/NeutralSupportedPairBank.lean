module

public import SymPlGH.Problem.Marked.MarkedParallelReturnPair
public import SymPlGH.Problem.Marked.MarkedRecordCollar
public import SymPlGH.Problem.Marked.MarkedReturnGram
public import SymPlGH.Problem.SupportedCodePair
/-!
# Neutral exterior of a supported pair of codes

Attaching the two neutral support collars leaves a neutral exterior.
The sewn return keeps this exterior and its conjugate, so the whole
family belongs to the neutral bank on the doubled code word.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open Matrix SymPlGH
open scoped Classical BigOperators

variable {l r a b : ℕ} {P : Presentation l r} {R : ResiduePalette P}

/-- Each port has zero current in its own shore modulus. -/
def ResidueBoundaryGadget.HasNeutralPorts {word : Fin a → Bool} (G : ResidueBoundaryGadget R word) : Prop :=
  ∀ i, R.CurrentNeutral (word i) (G.portCurrent i)

variable {u v : Fin 1 → Bool} {wire : Fin b → Bool}
  {I J : Type} [Fintype I] [Fintype J]

namespace FramedProductData

variable (D : FramedProductData P R)
  {c d : Fin 1 → D.residuePalette.PortCurrent} {hostCurrent : Fin b → D.residuePalette.PortCurrent}
  (A : MarkedTwoSidedReturn D.residuePalette u c) (B : MarkedTwoSidedReturn D.residuePalette v d)
  (T : MarkedTwoSidedReturn D.residuePalette wire hostCurrent)
  (G : ResidueBoundaryGadget D.residuePalette (Fin.append (Fin.append u v) wire))
  (balanced : ∀ j : Fin 2, D.residuePalette.CurrentNeutral (Fin.append u v j)
    (G.portCurrent (Fin.castAdd b j) + Fin.append c d j))
  (collarNeutral : ∀ j : Fin 2, D.residuePalette.CurrentNeutral (Fin.append u v j) (Fin.append c d j))
  (host : ∀ j : Fin b, D.residuePalette.CurrentNeutral (wire j)
    (G.portCurrent (Fin.natAdd 2 j) + hostCurrent j))
  (L : Matrix (Fin l ⊕ Fin r) I ℂ) (M : Matrix (Fin l ⊕ Fin r) J ℂ)
  (left : ∀ x y, D.presentation.field.complexEmbedding (A.table (fun _ => x) (fun _ => y)) =
    (L * Lᴴ) y x)
  (right : ∀ x y, D.presentation.field.complexEmbedding (B.table (fun _ => x) (fun _ => y)) =
    (M * Mᴴ) y x)
  (period : ℕ) (positive : 0 < period)
  (periodic : ∀ x y, D.presentation.block x y ^ period = 1)

end FramedProductData
end SymPlGH.TwoSorted
