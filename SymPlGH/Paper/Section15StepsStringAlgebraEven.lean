module

public import SymPlGH.Paper.Section15StepsStringAlgebra
public import SymPlGH.Evaluation.Odd.Record.Whole.WholeReadingPrefix

/-!
# Lemma 15.75 ((T2) transport along a string): the maps of the lifts read into the even part

The algebra of a string `T` cut by `e` is the whole graded tensor product of the algebras of its letters
(`string_chart_bijective`): its source has elements of both parities. The vectors in it that are maps of
the lifts from the unit (the neutral states at `e`) are read by the signed coordinates at `e` faithfully,
multiplicatively and into the even part.

* `string_lifts_read_even`: for a reading `ρ` at `e` with its laws and vectors `x`, `y` of the string that
  are maps of the lifts at `e`, the product `x y` (formed with the passages of the factors) is again a map of
  the lifts at `e`; the operator of `x y` is the product of the operators of `x`
  and `y`; two such vectors with the same operator are equal; and the operator of `x` is even: its entries
  between indices of different parity vanish.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section15Steps

open SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Record.RecordDatum
  SymPlGH.Evaluation.Odd.Record.RecordDatum.WholeLifts
open PlanarCounting.Statement (ExactFieldPresentation)

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {W : R.WholeLifts laws}
  {V : VerShared R laws} {base : Fin V.pieces → Fin R.letters} {rd : R.PieceReaders base}

/-- **The maps of the lifts read into the even part** (Lemma 15.75): in the algebra of a string `U` cut by
`e`, the vectors that are maps of the lifts at `e` are closed under the product of the string algebra, and
the signed coordinates at `e` read them injectively and multiplicatively as even operators on `S_U`. -/
theorem string_lifts_read_even {Ch : W.LocalCharts rd} (hW : W.Laws) (U : List (Fin V.pieces)) {e : W.Atom}
    {ρ : W.AtomReading Ch.ty V.spin V.parity e} (hρ : ρ.Laws) :
    (∀ x ∈ stringSource Ch e U, ∀ y ∈ stringSource Ch e U, W.NeutralAt e (U := []) x →
        W.NeutralAt e (U := []) y →
      W.NeutralAt e (U := []) (W.stateMul (U.map Ch.ty) x y) ∧
        ρ.op U (W.stateMul (U.map Ch.ty) x y) = ρ.op U x * ρ.op U y) ∧
    (∀ x ∈ stringSource Ch e U, ∀ y ∈ stringSource Ch e U, W.NeutralAt e (U := []) x →
        W.NeutralAt e (U := []) y → ρ.op U x = ρ.op U y → x = y) ∧
    (∀ x ∈ stringSource Ch e U, W.NeutralAt e (U := []) x →
      ∀ r c, ρ.op U x r c ≠ 0 → VerShared.idxParity r = VerShared.idxParity c) := by
  exact ⟨fun x _ y _ hx hy => ⟨neutralAt_stateMul hW U hx hy, AtomReading.op_stateMul hW hρ U hx hy⟩,
    fun x _ y _ hx hy h => AtomReading.op_injective hρ U hx hy h,
    fun x _ hx => AtomReading.op_even hρ U hx⟩

end SymPlGH.Paper.Section15Steps
