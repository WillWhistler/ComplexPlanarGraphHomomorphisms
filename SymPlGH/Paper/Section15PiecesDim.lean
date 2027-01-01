module

public import SymPlGH.Paper.Section15PiecesClose

/-!
# Lemma 15.17(c) at the cells: the pieces have the residual dimension

At every cell, for the inputs of the data of its host at every record frame (`RNatCell.CellBentInputs`), the whole
lifts of the host (the pieces of the cell, `WireCell.lifts`) all have the block dimension `d = hostDB` of the host of
the cell, the residual dimension of Lemma 15.17(b) (`residualDimension`).

* `cellLifts_dim`: every piece of the host of the cell has the dimension `d`.
* `cellLifts_split`: the scalars of the pieces split when the record field splits the centre of the charged datum.
* `pieces_c_cells`: **Lemma 15.17(c) at the cells**: for every atom datum on the pieces of the host of the cell, signed
  coordinates exist when the record field splits the centre; in signed coordinates the algebra of every piece has a
  fibre of dimension `d²` and is the graded matrix algebra `End(ℂ^(p|q))` with `p + q = d`, the `p` even indices first;
  passages are read as the super flip, and the trace of a projection is its rank.
* `lemma_15_13_cells`: **Lemma 15.17**, every part, with (c) at the cells.

Paper: Lemma 15.17; Section 15.12.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section15

open CategoryTheory MonoidalCategory Idempotents
open Matrix SymPlGH.TwoSorted SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Odd.Record
open SymPlGH.Evaluation.Odd.Record.AtomWord SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Codes
open SymPlGH.Even.Record (pointReaders)
open SymPlGH.Evaluation.Symmetric (UnitarySuperFibre)

attribute [local instance] karoubiLinear IdempotentCompletion.monoidal SymPlGH.CompactOpening.karoubi_monoidal_preadditive
  SymPlGH.CompactOpening.karoubi_monoidal_linear IdempotentCompletion.symmetric

section Cells

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {Dp : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette Dp period)}
  {S : ChargedSupportInputs Dp period pair} {C : FramedCyclicPresentation Dp period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport]
  {Y : RNatCell S C finite} {N : FrobNewCodes S} {Np : N.Placement} {Cd : N.family.Coords} {k' : ℕ}
  {R' : Cd.FrameResolution k'}
  {X : ResolvedChargedData Dp period R'.toSlotFrame (R'.carrierLetters N.charged) N.letterSort
    (pointReaders R'.toSlotFrame (N.points R') (N.readers R'))}
  {E : X.ExtendedReaders} {hK : MatOverL X.L (FrameChain.frameChainOf S.outer N.G N.mixed Cd Y.O R').K}
  {hO : MatOverL X.L Y.O.res.ι}
  (B : RNatCell.CellBentInputs Y Np R' X E hK hO)

/-- **Every piece of the host of the cell has the block dimension `d` of the host**: the whole lifts of the host of
the cell at the inputs of its data all have the dimension `hostDB`. -/
theorem cellLifts_dim (t : (RecordDatum.WireCell.lifts B.data.cw).T) :
    (RecordDatum.WireCell.lifts B.data.cw).dim t = Y.hostDB :=
  B.data_dB

/-- **The scalars of the pieces of the host of the cell split** when the record field splits the centre of the
charged datum: every scalar of the whole lifts is a multiple of each atom on it. -/
theorem cellLifts_split (hmin : ∀ a, X.base.IsAtomIdem a → X.base.MinimalCentral a) :
    (RecordDatum.WireCell.lifts B.data.cw).Split :=
  RecordDatum.WholeLifts.split _ (RecordDatum.WireCell.lifts_laws B.data.laws) hmin

/-- An atom datum on whole lifts all of whose types have the dimension `b` has pieces of dimension `b`. -/
theorem atomDatum_dim_of_eq {L : PlanarCounting.Statement.ExactFieldPresentation} {R : RecordDatum L}
    {laws : R.Laws} (Dt : AtomDatum laws) {W : R.WholeLifts laws} (hD : Dt.W = W) {b : ℕ}
    (hb : ∀ t, W.dim t = b) (a : Fin Dt.p) : Dt.W.dim (Dt.ty a) = b := by
  obtain ⟨W', hW', p, ty, ev, hev⟩ := Dt
  subst hD
  exact hb _

set_option maxHeartbeats 4000000 in
/-- **Lemma 15.17(c) at the cells**: for every atom datum on the pieces of the host of the cell (the whole lifts of
the host at the inputs of its data), signed coordinates (a unitary super fibre) exist when the record field splits the
centre of the charged datum; and in any signed coordinates passages are read as the super flip, and for every piece
`a` at the atom the dimension of the piece is the residual dimension `d = hostDB`, the algebra of the piece has a fibre
of dimension `d²`, the reading of every projection on it has the trace of its rank, and it is `End(S)`,
`S = ℂ^(p|q)`, `p + q = d`, with `p = (d + t)/2` even indices first: a unitary chart carries the matrix product, the
identity and the parity of `End(S)` to the product, the unit and the parity of the algebra of the piece, and the
trace of the parity is `t² = (p - q)²`. -/
theorem pieces_c_cells (Dt : AtomDatum (X.bendWireDatum_laws E false))
    (hD : Dt.W = RecordDatum.WireCell.lifts B.data.cw) :
    ((∀ a, X.base.IsAtomIdem a → X.base.MinimalCentral a) →
      Nonempty (UnitarySuperFibre (Ranges Dt) (rangesDagger Dt))) ∧
    ∀ ω : UnitarySuperFibre (Ranges Dt) (rangesDagger Dt),
    (∀ U V : Ranges Dt, ω.map (β_ U V).hom * ω.J U V =
      ω.J V U * SymPlGH.Evaluation.Symmetric.superFlipFin (ω.γ U) (ω.γ V)) ∧
    ∀ a : Fin Dt.p, (X.bendWireDatum E false).prod Dt.ev (Dt.W.inc (Dt.ty a)) = Dt.ev →
      Dt.W.dim (Dt.ty a) = Y.hostDB ∧
      ω.n (XR Dt [a]) = Y.hostDB ^ 2 ∧
      (∀ f : XR Dt [a] ⟶ XR Dt [a], f ≫ f = f → (ω.map f).trace = ((ω.map f).rank : ℂ)) ∧
      ∃ t : ℕ, t ≤ Y.hostDB ∧ Even (Y.hostDB + t) ∧ (ω.γ (XR Dt [a])).trace = (t : ℂ) ^ 2 ∧
        Nonempty (AtomChart ω a (evenFirst (Dt.W.dim (Dt.ty a)) t)) := by
  have hdim := atomDatum_dim_of_eq Dt hD (cellLifts_dim B)
  refine ⟨fun hmin => exists_unitarySuperFibre (hD ▸ cellLifts_split B hmin),
    fun ω => ⟨ω.braiding, fun a hinc => ?_⟩⟩
  have hc : ∃ t : ℕ, t ≤ Dt.W.dim (Dt.ty a) ∧ Even (Dt.W.dim (Dt.ty a) + t) ∧
      (ω.γ (XR Dt [a])).trace = (t : ℂ) ^ 2 ∧ Nonempty (AtomChart ω a (evenFirst (Dt.W.dim (Dt.ty a)) t)) :=
    exists_atomChart a hinc
  have hn : ω.n (XR Dt [a]) = Dt.W.dim (Dt.ty a) ^ 2 := letter_dim ω a hinc
  obtain ⟨t, ht, hev, hγ, hch⟩ := hc
  rw [hdim a] at hn ht hev
  exact ⟨hdim a, hn, fun f hf => trace_eq_rank_of_idem (by rw [← ω.map_comp, hf]), t, ht, hev, hγ, hch⟩

end Cells

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- **Lemma 15.17**, every part as printed (`lemma_15_13_full`), with (c) at the cells: the pieces of the host of
every cell have the residual dimension `d`, and their algebras in signed coordinates are `End(ℂ^(p|q))` with
`p + q = d` (`pieces_c_cells`). -/
theorem lemma_15_13_cells : type_of% lemma_15_13_full ∧ type_of% @pieces_c_cells :=
  ⟨lemma_15_13_full, @pieces_c_cells⟩

end SymPlGH.Paper.Section15
