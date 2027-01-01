module

public import SymPlGH.Assembly.Final
public import SymPlGH.Paper.Section15PiecesCounts
public import SymPlGH.Paper.Section15PiecesEveryCell
public import SymPlGH.Evaluation.Odd.Record.Atom.AtomLetterFibre
public import SymPlGH.Evaluation.Odd.Record.Atom.AtomSetup

/-!
# Lemma 15.17: the pieces

At every cell of every support pair of a two-power cyclic presentation of finite type (with conjugation roots), with
the codes of the cell (`cellCodes`) at the four sorts `RNatSort`: the grades, the centre of the grade-zero algebra and
the two comparison sorts, whose labels are the piece labels.

* `pieces_a`: **Lemma 15.17(a)**: the codes of the four sorts are equality structures (special dagger Frobenius
  codes) that pass every string of legs and one another, whose copied points act in the same way from the left and
  from the right (`RNatCodesAtCells`); and the piece labels act on the doubled wire by slices that multiply as the
  labels, add up to the identity and are carried to their adjoints by the cup (`PlaceAction`), that is by orthogonal
  projections with the sum `1` in the basis of the labels.
* `pieces_b`: **Lemma 15.17(b)**: the grades permute the summands of the grade-zero algebra, an element of the grade
  `γ` carrying each summand to one summand; the grades fixing a summand form one group `Γ₀`, the same for every
  summand; `|Γ| = s_R s_L` and `Σ_a |tr A_a|² = d ct` with `ct = |Γ₀| |S| |T| / (d |Γ|)` (`RNatCell.pieces_b_grades`,
  for every choice of the letter data of the sorts of the cell); the Gram matrix
  of the slices `ρ_λ` is `d` times a projection (`cellsJLegs_gram`); both partial traces of every head piece are `d`
  times central projections, at head cuts refined at the copied points by the action of the centre, whose place cuts
  commute with the readers (`cellsJFrameCounts`).
* `pieces_c`: **Lemma 15.17(c)**: in signed coordinates (a unitary super fibre, which exists) the algebra of a piece of
  dimension `b` has a fibre of dimension `b²` and is the graded matrix algebra `End(ℂ^(p|q))`, `p + q = b`, with the
  `p` even indices first: a unitary chart carries the matrix product, the identity and the parity `X ↦ Γ X Γ` to the
  product, the unit and the parity of the algebra, and the trace of the parity is `(p - q)²`; passages are read as
  the super flip, and the trace of a projection is its rank.
* `pieces_d`: **Lemma 15.17(d)** (`rnatBentWholePieces_of`).
* `lemma_15_13`: **Lemma 15.17**, the four parts together.

Paper: Lemma 15.17; Section 15.12.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section15

open PlanarCounting.Statement SymPlGH

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
open SymPlGH.Assembly.OuterJoin SymPlGH.Evaluation.Odd.Record SymPlGH.Assembly.Final in
/-- **Lemma 15.17(a)**: at every cell, the codes of the grades, of the centre of the grade-zero algebra and of the two
structures of piece labels are equality structures (special dagger Frobenius codes) passing every string of legs and
one another, with copied-point patterns acting in the same way on both sides (`RNatCodesAtCells`); and at every cell
the piece labels act on the doubled wire by a dagger action of their code (`cellsJLegs_placeAction`). -/
theorem pieces_a : RNatCodesAtCells ∧ type_of% @cellsJLegs_placeAction :=
  ⟨(cellCodesPartsOf jCutDataEvery
      (cellsJBinderOf jCutDataEvery cellsJWholeDiag (cellsJBaseCrossLaws jCutDataEvery)
        (cells_j_legs_words_base jCutDataEvery)
        (cells_j_legs_words_diag jCutDataEvery cellsJWholeDiag)
        (cellsJLegsLam jCutDataEvery cellsJWholeDiag (cells_j_legs_words_diag jCutDataEvery cellsJWholeDiag))
        cellsJLegs_placeAction
        (fun C hs finite roots pair _ _ S cell L =>
          cell.jScaledPieceCountsAt_of_frames L (cells_j_legs_words_diag jCutDataEvery cellsJWholeDiag C hs finite roots
            pair S cell) _ (cellsJFrameCounts C hs finite roots pair S cell L))
        (fun C hs finite roots pair _ _ S cell L =>
          cellsJReadersSelector C hs finite roots pair S cell L))).rnatCodesAtCells,
    cellsJLegs_placeAction⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
open SymPlGH.Assembly.Final in
/-- **Lemma 15.17(b)**: the grades and the first count at every cell (`RNatCell.pieces_b_grades`); at every cell the
Gram matrix of the slices of the piece labels is `d` times the projection off its kernel (`cellsJLegs_gram`); and at
every cell both partial traces of every head piece are `d` times central projections, at head cuts refined at the
copied points by the action of the centre, whose place cuts commute with the readers (`cellsJFrameCounts`). -/
theorem pieces_b : type_of% @RNatCell.pieces_b_grades ∧ type_of% @cellsJLegs_gram ∧ type_of% @cellsJFrameCounts :=
  ⟨@RNatCell.pieces_b_grades, @cellsJLegs_gram, @cellsJFrameCounts⟩

/-- **The trace of a projection is its rank**: an idempotent matrix has the trace of its rank. -/
theorem trace_eq_rank_of_idem {n : Type} [Fintype n] [DecidableEq n] {P : Matrix n n ℂ} (h : P * P = P) :
    P.trace = (P.rank : ℂ) := by
  have he : IsIdempotentElem P.mulVecLin := by
    unfold IsIdempotentElem
    rw [Module.End.mul_eq_comp, ← Matrix.mulVecLin_mul, h]
  have h2 := LinearMap.IsProj.trace ((LinearMap.isProj_range_iff_isIdempotentElem _).mpr he)
  rw [LinearMap.trace_eq_matrix_trace ℂ (Pi.basisFun ℂ n), LinearMap.toMatrix_eq_toMatrix',
    ← Matrix.toLin'_apply', LinearMap.toMatrix'_toLin'] at h2
  rw [h2, ← Matrix.finrank_range_mulVecLin, Matrix.toLin'_apply']

section PiecesC

open CategoryTheory MonoidalCategory Idempotents SymPlGH.Evaluation.Symmetric SymPlGH.Evaluation.Odd.Record
  SymPlGH.Evaluation.Odd.Record.AtomWord

attribute [local instance] karoubiLinear IdempotentCompletion.monoidal SymPlGH.CompactOpening.karoubi_monoidal_preadditive
  SymPlGH.CompactOpening.karoubi_monoidal_linear IdempotentCompletion.symmetric

/-- **Lemma 15.17(c)**: for the pieces of a family at an atom of the whole lifts, with the lifts split, signed
coordinates exist (a unitary super fibre); and in any signed coordinates the algebra of a piece of dimension `b` has a
fibre of dimension `b²` and is `End(S)`, `S = ℂ^(p|q)`, `p + q = b`, with `p = (b + t)/2` even indices first: a
unitary chart carries the matrix product, the identity and the parity of `End(S)` to the product, the unit and the
parity of the algebra of the piece, and the trace of the parity is `t² = (p - q)²`; passages are read as the super
flip (`UnitarySuperFibre.braiding`); and the reading of every projection on a piece has the trace of its rank. -/
theorem pieces_c {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} (D : AtomDatum laws)
    (hsplit : D.W.Split) :
    Nonempty (UnitarySuperFibre (Ranges D) (rangesDagger D)) ∧
    ∀ ω : UnitarySuperFibre (Ranges D) (rangesDagger D),
    (∀ X Y : Ranges D, ω.map (β_ X Y).hom * ω.J X Y =
      ω.J Y X * SymPlGH.Evaluation.Symmetric.superFlipFin (ω.γ X) (ω.γ Y)) ∧
    ∀ a : Fin D.p, R.prod D.ev (D.W.inc (D.ty a)) = D.ev →
      ω.n (XR D [a]) = D.W.dim (D.ty a) ^ 2 ∧
      (∀ f : XR D [a] ⟶ XR D [a], f ≫ f = f → (ω.map f).trace = ((ω.map f).rank : ℂ)) ∧
      ∃ t : ℕ, t ≤ D.W.dim (D.ty a) ∧ Even (D.W.dim (D.ty a) + t) ∧ (ω.γ (XR D [a])).trace = (t : ℂ) ^ 2 ∧
        Nonempty (AtomChart ω a (evenFirst (D.W.dim (D.ty a)) t)) :=
  ⟨exists_unitarySuperFibre hsplit, fun ω => ⟨ω.braiding, fun a hinc => ⟨letter_dim ω a hinc, fun f hf =>
    trace_eq_rank_of_idem (by rw [← ω.map_comp, hf]), exists_atomChart a hinc⟩⟩⟩

end PiecesC

/-- **Lemma 15.17(d)** for whole pieces at every cell: for minimal realisable central projections `h` and `k'` under
the two supports, either `hY = Yk' ≠ 0` or `hYk' = 0`; for every `h` with `hY ≠ 0` exactly one `k'` with `hY = Yk'`
and for every `k'` with `Yk' ≠ 0` exactly one `h`; and the classes generated by these equations give central
projections that pass every piece. -/
theorem pieces_d : RNatBentWholePieces := rnatBentWholePieces_of

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- **Lemma 15.17**: the four parts (a)–(d) (`pieces_a`, `pieces_b`, `pieces_c`, `pieces_d`). -/
theorem lemma_15_13 :
    type_of% @pieces_a ∧ type_of% @pieces_b ∧ type_of% @pieces_c ∧ RNatBentWholePieces :=
  ⟨pieces_a, pieces_b, @pieces_c, pieces_d⟩

end SymPlGH.Paper.Section15
