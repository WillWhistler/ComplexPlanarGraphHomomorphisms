module

public import SymPlGH.Problem.Marked.MarkedLabelThroughCarrierWord
public import SymPlGH.Problem.Field.FieldDecoderCutNumbering
public import SymPlGH.Problem.Marked.MarkedRectangularAdjoint
public import Mathlib.LinearAlgebra.Matrix.Kronecker

/-!
# The full colour table of a neutral right cable

All intermediate assignments in a serial contraction are right
colours. The parallel product uses the original consecutive cuts.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.UniformNeutralMarkedOperator

open scoped Classical Matrix Kronecker

variable {l r a b c e d : ℕ} {P : Presentation l r} {R : ResiduePalette P}

local notation "K" => P.field.K
local notation "Labels[" n "]" => (Fin n → Fin r)
local notation "Op[" a "," b "]" => UniformNeutralMarkedOperator R true a b
local notation "pins" => (fun x => (Sum.inr : Fin r → Fin l ⊕ Fin r) ∘ x)

/-- Use every single-shore colour in its original order. -/
def rightCableTable (G : Op[a,b]) : Matrix Labels[b] Labels[a] K := G.table.submatrix pins pins

/-- The cable table of a series composition is the product of the cable tables. -/
@[simp] theorem rightCableTable_series (G : Op[a,b]) (H : Op[b,c]) :
    rightCableTable (G.series H) = H.rightCableTable * G.rightCableTable :=
  let number := TypedCutNumbering.rightWord (l := l) (r := r) (n := b)
  G.table_series_submatrix H pins ⟨pins,number.injective⟩ pins number.complete

/-- The cable table of a parallel composition is the Kronecker product of the cable tables. -/
@[simp] theorem rightCableTable_parallel (G : Op[a,b]) (H : Op[c,e]) :
    (G.parallel H).rightCableTable.submatrix (Fin.appendEquiv b e) (Fin.appendEquiv a c) =
      G.rightCableTable ⊗ₖ H.rightCableTable := by
  ext ⟨y₀,y₁⟩ ⟨x₀,x₁⟩
  have append {m n : ℕ} (x : Labels[m]) (y : Labels[n]) :
      pins (Fin.append x y) = Fin.append (pins x) (pins y) := by
    funext i
    exact Fin.addCases (fun j => by simp only [Function.comp_apply,Fin.append_left])
      (fun j => by simp only [Function.comp_apply,Fin.append_right]) i
  change (G.parallel H).table (pins (Fin.append y₀ y₁)) (pins (Fin.append x₀ x₁)) = _
  rw [append,append,table_parallel]
  rfl

end SymPlGH.TwoSorted.UniformNeutralMarkedOperator
