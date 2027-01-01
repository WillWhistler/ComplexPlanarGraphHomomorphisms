module

public import SymPlGH.Problem.Marked.MarkedSeriesNamedSeam
public import SymPlGH.Problem.Native.NativeRailSeamOrigins
public import SymPlGH.Problem.Marked.MarkedTypedCutRead

/-!
# Read a fixed colour at the literal joint of a marked series
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.TwoSorted.MarkedRectangularOperator

open SymPlGH SymPlGH.TwoSorted.NativeRailPiece PlanarHom.MultiGraph
open scoped Classical BigOperators

variable {l r a b c : ℕ} {P : Presentation l r} {R : ResiduePalette P}
  {u : Fin a → Bool} {v : Fin b → Bool} {w : Fin c → Bool}
  {p : Fin a → R.PortCurrent} {q : Fin b → R.PortCurrent} {s : Fin c → R.PortCurrent}
  (G : MarkedRectangularOperator R u v p q) (H : MarkedRectangularOperator R v w q s)

/-- Resolve the contraction of the actual shared row by the colour
of one of its named joint vertices. -/
theorem table_series_sumAtJoint (j : Fin b) (out : Fin c → Fin l ⊕ Fin r) (input : Fin a → Fin l ⊕ Fin r) :
    (G.series H).table out input =
      ∑ colour : Fin l ⊕ Fin r,
        ∑ mid : Fin b → Fin l ⊕ Fin r with mid j = colour, H.table out mid * G.table mid input := by
  rw [table_series,Matrix.mul_apply]
  exact (Finset.sum_fiberwise Finset.univ (fun mid : Fin b → Fin l ⊕ Fin r => mid j)
    (fun mid => H.table out mid * G.table mid input)).symm

/-- A square presentation contracts this physical joint over the
single colour index of its actual shore. -/
theorem table_series_sumAtTypedJoint {n : ℕ} {P₀ : Presentation n n} {R₀ : ResiduePalette P₀}
    {p₀ : Fin a → R₀.PortCurrent} {q₀ : Fin b → R₀.PortCurrent} {s₀ : Fin c → R₀.PortCurrent}
    (A : MarkedRectangularOperator R₀ u v p₀ q₀) (B : MarkedRectangularOperator R₀ v w q₀ s₀)
    (j : Fin b) (out : Fin c → Fin n ⊕ Fin n) (input : Fin a → Fin n ⊕ Fin n) :
    (A.series B).table out input =
      ∑ i : Fin n, ∑ mid : Fin b → Fin n ⊕ Fin n with mid j = (if v j then .inr i else .inl i),
        B.table out mid * A.table mid input := by
  have wrong (colour : Fin n ⊕ Fin n) (off : shoreSide colour ≠ v j) :
      (∑ mid : Fin b → Fin n ⊕ Fin n with mid j = colour, B.table out mid * A.table mid input) = 0 := by
    apply Finset.sum_eq_zero
    intro mid atColour
    have pin := (Finset.mem_filter.mp atColour).2
    rw [A.table_eq_zero_of_wrong_output input mid (fun typed => off ((congrArg shoreSide pin).symm.trans (typed j))),
      mul_zero]
  rw [A.table_series_sumAtJoint B j out input,Fintype.sum_sum_type]
  cases side : v j
  · have off (i : Fin n) : shoreSide (.inr i : Fin n ⊕ Fin n) ≠ v j := side.symm ▸ (by decide : true ≠ false)
    have drops (i : Fin n) := wrong (.inr i) (off i)
    simp only [Bool.false_eq_true,ite_false,drops,Finset.sum_const_zero,add_zero]
  · have off (i : Fin n) : shoreSide (.inl i : Fin n ⊕ Fin n) ≠ v j := side.symm ▸ Bool.false_ne_true
    have drops (i : Fin n) := wrong (.inl i) (off i)
    simp only [ite_true,drops,Finset.sum_const_zero,zero_add]

end SymPlGH.TwoSorted.MarkedRectangularOperator
