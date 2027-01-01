module

public import SymPlGH.Paper.Section15PieceTransportClauses
public import SymPlGH.Paper.Section15Pieces

/-!
# Lemma 15.72(ii): the algebra of a cut piece

Let `Y` be a piece of the whole lifts with its chart `ch` (`LocalCharts`), and `e` an atom of the lifts (a cut).

* `lemma_15_72_ii_core`: **Lemma 15.72(ii)** in the whole lifts: the chart `ch` is a bimodule map carrying the product
  and the unit of the algebra `𝖠` of the whole type of the piece to those of the algebra of the piece, with
  `ch^* ch` the projection of the whole type cut by the left end projection and `ch ch^*` the corner of the piece, so
  that `ch` is a unitary isomorphism of algebras, respecting adjoints, onto the algebra of the cut piece; in the signed
  coordinates at `e` (which exist when the field splits the scalars) the algebra of a piece under `e` is `End(S)`,
  `S = ℂ^(p|q)`, `p + q = d`, its trace of a projection is its rank; and the closure of an operator of the cut piece
  by the cups of the piece from the right is read at `e` as the trace of its matrix.

Paper: Lemma 15.72(ii).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section15Steps

open CategoryTheory MonoidalCategory Idempotents SymPlGH.Evaluation.Symmetric
open SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Record.RecordDatum
  SymPlGH.Evaluation.Odd.Record.RecordDatum.WholeLifts SymPlGH.Evaluation.Odd.Record.AtomWord
open SymPlGH.Evaluation.Odd.Overlap (sgn)
open PlanarCounting.Statement (ExactFieldPresentation)

attribute [local instance] karoubiLinear IdempotentCompletion.monoidal SymPlGH.CompactOpening.karoubi_monoidal_preadditive
  SymPlGH.CompactOpening.karoubi_monoidal_linear IdempotentCompletion.symmetric


/-! ### Two facts of linear algebra for clause (ii) -/

section Linear

open scoped Matrix ComplexOrder

/-- **A projection whose trace is the dimension is the identity** (the chart is onto, Lemma 15.72(ii)): a self-adjoint
idempotent matrix of trace `card ι` is `1`. -/
theorem proj_eq_one_of_trace {ι : Type} [Fintype ι] [DecidableEq ι] {P : Matrix ι ι ℂ} (hP : P * P = P)
    (hH : Pᴴ = P) (ht : P.trace = (Fintype.card ι : ℂ)) : P = 1 := by
  have hQ : (1 - P)ᴴ * (1 - P) = 1 - P := by
    rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, hH, sub_mul, mul_sub, mul_sub, one_mul, mul_one,
      one_mul, hP]
    abel
  have h0 : ((1 - P)ᴴ * (1 - P)).trace = 0 := by
    rw [hQ, Matrix.trace_sub, ht, Matrix.trace_one, sub_self]
  exact (sub_eq_zero.mp (Matrix.trace_conjTranspose_mul_self_eq_zero_iff.mp h0)).symm

/-- **A linear form vanishing on commutators, with the value `card n` at `1`, is the trace** (closures are traces,
Lemma 15.72(ii)). -/
theorem linearForm_eq_trace {n : Type} [Fintype n] [DecidableEq n] (τ : Matrix n n ℂ →ₗ[ℂ] ℂ)
    (hc : ∀ X Y : Matrix n n ℂ, τ (X * Y) = τ (Y * X)) (h1 : τ 1 = (Fintype.card n : ℂ)) (X : Matrix n n ℂ) :
    τ X = X.trace := by
  have hoff : ∀ i j : n, i ≠ j → τ (Matrix.single i j 1) = 0 := fun i j hij => by
    have e := hc (Matrix.single i i 1) (Matrix.single i j 1)
    rw [Matrix.single_mul_single_same, Matrix.single_mul_single_of_ne (h := Ne.symm hij), map_zero, mul_one] at e
    exact e
  have hdiag : ∀ i j : n, τ (Matrix.single i i 1) = τ (Matrix.single j j 1) := fun i j => by
    have e := hc (Matrix.single i j 1) (Matrix.single j i 1)
    rwa [Matrix.single_mul_single_same, Matrix.single_mul_single_same, mul_one] at e
  have hsum : ∀ Y : Matrix n n ℂ, τ Y = ∑ i, ∑ j, Y i j * τ (Matrix.single i j 1) := fun Y => by
    conv_lhs => rw [Y.matrix_eq_sum_single]
    simp only [map_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [← smul_eq_mul, ← map_smul, Matrix.smul_single, smul_eq_mul, mul_one]
  have hred : ∀ Y : Matrix n n ℂ, τ Y = ∑ i, Y i i * τ (Matrix.single i i 1) := fun Y => by
    rw [hsum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_eq_single i (fun j _ hj => by rw [hoff i j (Ne.symm hj), mul_zero]) (by simp)]
  rcases isEmpty_or_nonempty n with hn | ⟨⟨i₀⟩⟩
  · rw [hred]; simp [Matrix.trace]
  · have hc1 : τ (Matrix.single i₀ i₀ 1) = 1 := by
      have e := hred 1
      simp only [Matrix.one_apply_eq, one_mul] at e
      rw [Finset.sum_congr rfl (fun i _ => hdiag i i₀), Finset.sum_const, Finset.card_univ, nsmul_eq_mul, h1] at e
      have : Nonempty n := ⟨i₀⟩
      have hne : (Fintype.card n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
      exact (mul_eq_left₀ hne).mp e.symm
    rw [hred, Matrix.trace]
    exact Finset.sum_congr rfl fun i _ => by rw [hdiag i i₀, hc1, mul_one, Matrix.diag_apply]

end Linear

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {W : R.WholeLifts laws}
  {V : VerShared R laws} {base : Fin V.pieces → Fin R.letters} {rd : R.PieceReaders base}
  {Ch : W.LocalCharts rd}

/-- The atom datum of the pieces of a family of charts at an atom `e`: the lifts, the types of the pieces and `e`. -/
abbrev chartsAtomDatum (hW : W.Laws) (Ch : W.LocalCharts rd) (e : W.Atom) : AtomDatum laws :=
  ⟨W, hW, V.pieces, Ch.ty, e.1, e.2⟩

/-- **Lemma 15.72(ii)** (the algebra of a cut piece), in the whole lifts. For every piece `a`:
the chart `ch` is a bimodule map that carries the product and the unit of `𝖠` to those of the algebra of the piece,
`ch^* ch` is the projection of `𝖠` cut by the left end projection and `ch ch^*` is the corner of the piece (`ch` is a
unitary isomorphism of algebras, respecting adjoints, onto the algebra of the cut piece). At every atom `e`, in the
signed coordinates at `e` (a unitary super fibre, which exists when the field splits the scalars), passages are read
as the super flip, and the algebra of a piece under `e` has a fibre of dimension `d²` and is `End(S)`,
`S = ℂ^(p|q)`, `p + q = d`, with the trace of every projection its rank; and the closure of an operator `x` of the
cut piece by the cups of the piece, from the right, is read at `e` as the trace of the matrix of `x`. -/
theorem lemma_15_72_ii_core (hCh : Ch.Laws) (hW : W.Laws) (hsplit : W.Split) :
    (∀ a : Fin V.pieces,
      R.OBimod laws (Ch.chart a) ∧
      ocomp laws (Ch.chart a) (W.mul (Ch.ty a)) =
        ocomp laws (pieceMul laws (base a)) (otensor laws (Ch.chart a) (Ch.chart a)) ∧
      ocomp laws (Ch.chart a) (W.unit (Ch.ty a)) = pieceCup laws rd a ∧
      ocomp laws (oadj laws (Ch.chart a)) (Ch.chart a) = ocut R (Ch.leftSupp a) (W.proj (Ch.ty a)) ∧
      ocomp laws (Ch.chart a) (oadj laws (Ch.chart a)) = pieceCorner laws rd a) ∧
    (∀ e : W.Atom,
      Nonempty (UnitarySuperFibre (Ranges (chartsAtomDatum hW Ch e)) (rangesDagger (chartsAtomDatum hW Ch e))) ∧
      ∀ ω : UnitarySuperFibre (Ranges (chartsAtomDatum hW Ch e)) (rangesDagger (chartsAtomDatum hW Ch e)),
      (∀ X Y : Ranges (chartsAtomDatum hW Ch e), ω.map (β_ X Y).hom * ω.J X Y =
        ω.J Y X * SymPlGH.Evaluation.Symmetric.superFlipFin (ω.γ X) (ω.γ Y)) ∧
      ∀ a : Fin V.pieces, R.prod e.1 (W.inc (Ch.ty a)) = e.1 →
        ω.n (XR (chartsAtomDatum hW Ch e) [a]) = W.dim (Ch.ty a) ^ 2 ∧
        (∀ f : XR (chartsAtomDatum hW Ch e) [a] ⟶ XR (chartsAtomDatum hW Ch e) [a], f ≫ f = f →
          (ω.map f).trace = ((ω.map f).rank : ℂ)) ∧
        ∃ t : ℕ, t ≤ W.dim (Ch.ty a) ∧ Even (W.dim (Ch.ty a) + t) ∧
          (ω.γ (XR (chartsAtomDatum hW Ch e) [a])).trace = (t : ℂ) ^ 2 ∧
          Nonempty (AtomChart ω a (evenFirst (W.dim (Ch.ty a)) t))) ∧
    (∀ (a : Fin V.pieces) (e : W.Atom) {ρ : W.AtomReading Ch.ty V.spin V.parity e} (_hρ : ρ.Laws)
        {x : R.OMap [] (W.wword (([] ++ [a] ++ []).map Ch.ty))} (_hx : W.NeutralAt e (U := []) x),
        W.NeutralAt e (U := []) (W.midTraceP Ch.ty [] [a] [] (ocut R e.1 (W.unitWord ([a].map Ch.ty))) x) ∧
        ρ.op ([] ++ []) (W.midTraceP Ch.ty [] [a] [] (ocut R e.1 (W.unitWord ([a].map Ch.ty))) x) () () =
          Matrix.trace (ρ.op ([] ++ [a] ++ []) x)) := by
  refine ⟨fun a => ?_, fun e => Section15.pieces_c (chartsAtomDatum hW Ch e) hsplit,
    fun a e {ρ} hρ {x} hx => ?_⟩
  · obtain ⟨h1, h2, h3, h4, h5, -⟩ := LocalCharts.chart_laws hCh a
    exact ⟨h1, h2, h3, h4, h5⟩
  · have hu := neutralAt_cutUnit hW e ([a].map Ch.ty)
    have hz := neutralAt_midTraceP hW Ch.ty [] [a] [] hu hx
    refine ⟨hz, ?_⟩
    have h1 := AtomReading.op_midTraceP hW hρ [] [a] [] hu hx
    have hone : ρ.op [a] (ocut R e.1 (W.unitWord ([a].map Ch.ty))) = 1 := by
      show opOf [a] (ρ.omega [] [a] (cplx (ocut R e.1 (W.unitWord ([a].map Ch.ty))))) = 1
      rw [AtomReading.omega_unitWord hW hρ [a], ← VerShared.opCoords_one V [a], VerShared.opCoords_eq_opCoordsOf,
        opOf_opCoordsOf]
    have hmid : VerificationData.midOp (V := V) [] [] [a] 1 = 1 := by
      ext i j
      simp [VerificationData.midOp, Matrix.one_apply]
    refine (congrFun (congrFun h1 ()) ()).trans ?_
    erw [hone]
    rw [hmid, one_mul]
    simp [VerShared.mptr, Matrix.trace, VerShared.idxParity, appendEquiv, sgn]

end SymPlGH.Paper.Section15Steps
