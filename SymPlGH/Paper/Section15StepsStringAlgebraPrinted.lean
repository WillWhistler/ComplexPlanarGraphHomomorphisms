module

public import SymPlGH.Paper.Section15StepsStringAlgebraWhole
public import SymPlGH.Evaluation.Odd.Record.InsertPass
public import SymPlGH.Evaluation.Odd.Record.Piece.PieceUnitAct
public import SymPlGH.Evaluation.Odd.Record.BendingDensityRead

/-!
# Lemma 15.75 (T2e) at the readers of the pieces

The readers of the setting are the readers of the pieces (Lemma 15.17): the reader of a piece is the reader of its
letter at its reader slot, one of the orthogonal realisable projections of Lemma 15.17(a) that commute with the two
actions, or the identity on a letter without readers. So each is a bimodule map (`VerShared.obimod_reader`), an
idempotent (`VerShared.reader_idem`) and self-adjoint (`VerShared.oadj_reader`), and Lemma 15.75 (T2e) holds at them
with no further hypothesis on the readers.

* `lemma_15_75_T2e_readers`: the three laws of the readers of the pieces.
* `lemma_15_75_T2e_printed`: Lemma 15.75 (T2e) at the readers of the pieces.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace SymPlGH.Paper.Section15Steps

open Matrix
open SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Record.RecordDatum
  SymPlGH.Evaluation.Odd.Record.RecordDatum.WholeLifts
open SymPlGH.Evaluation.Odd.Overlap (SiteMatrix siteKron WordSiteIdx sgn)
open PlanarCounting.Statement (ExactFieldPresentation)

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {W : R.WholeLifts laws}

/-- **The readers of the pieces** (Lemma 15.17): each is a bimodule map, idempotent and self-adjoint. -/
theorem lemma_15_75_T2e_readers (V : VerShared R laws) :
    (∀ a, R.OBimod laws (V.reader a)) ∧ (∀ a, ocomp laws (V.reader a) (V.reader a) = V.reader a) ∧
      (∀ a, oadj laws (V.reader a) = V.reader a) :=
  ⟨V.obimod_reader, V.reader_idem, V.oadj_reader⟩

/-- **Lemma 15.75 (T2e)** at the readers of the pieces: the coordinates at `e`, carried by the transport, are signed
coordinates at the cut reached; the factors of the letters of a string `T` live from `e` act on `e T` together by an
isomorphism `ch_T` of algebras, which keeps inner products and adjoints, from their product onto the operators on
`e T` that commute with the right action; in the coordinates at `e` this product, with its multiplication, is the
graded tensor product of the algebras `End(S_i)`, the algebra of all matrices of `S_1 ⊗ ⋯ ⊗ S_N`, of both
parities; for `T = T₁ T'`, `ω_e(1 ⊗ X) = 1 ⊗ ω(X)` in the carried coordinates, and the closure of the letters of
`T₁` from the left is the partial trace over their factors. The clauses are those of `lemma_15_75_T2e`. -/
theorem lemma_15_75_T2e_printed (V : VerShared R laws)
    {Ch : W.LocalCharts V.reader} (hC : Ch.Laws) (hW : W.Laws) (snake : R.Snake) (hR : W.ReaderLaws V.reader)
    (U : List (Fin V.pieces)) {e k : W.Atom} (he : W.trm V.reader e U = some k)
    {ρ : W.AtomReading Ch.ty V.spin V.parity e} (hρ : ρ.Laws) :
    (∀ {T₁ : List (Fin V.pieces)} {k₁ : W.Atom}, W.trm V.reader e T₁ = some k₁ → (carriedReading Ch T₁ ρ k₁).Laws) ∧
    (((∀ x ∈ stringSourceR Ch e U, W.act Ch U x ∈ stringTargetR laws V.reader e.1 U) ∧
      (∀ B ∈ stringTargetR laws V.reader e.1 U, ocut R e.1 (W.bend Ch U B) ∈ stringSourceR Ch e U ∧
        W.act Ch U (ocut R e.1 (W.bend Ch U B)) = B) ∧
      (∀ x ∈ stringSourceR Ch e U, ocut R e.1 (W.bend Ch U (W.act Ch U x)) = x)) ∧
    ocast R (W.wword_map_append_ty Ch.ty U U).symm rfl
      (ocut R e.1 (ocomp laws (oadj laws (W.pathChart Ch U))
        (ocomp laws (nestMul laws V.base U) (otensor laws (W.pathChart Ch U) (W.pathChart Ch U))))) =
      (Diag.wordMul (G := readingGens Ch.ty V.spin V.parity) U).phys e.1 ∧
    (∀ x ∈ stringSourceR Ch e U, ∀ y ∈ stringSourceR Ch e U,
      W.act Ch U (ocomp laws ((Diag.wordMul (G := readingGens Ch.ty V.spin V.parity) U).phys e.1)
        (ocast R (u' := W.wword (([] : List (Fin V.pieces)).map Ch.ty)) (by simp [wword])
          (W.wword_map_append_ty Ch.ty U U).symm (otensor laws x y))) =
        ocomp laws (W.act Ch U x) (W.act Ch U y)) ∧
    (ocut R e.1 (W.unitWord (U.map Ch.ty)) ∈ stringSourceR Ch e U ∧
      W.act Ch U (ocut R e.1 (W.unitWord (U.map Ch.ty))) = ocut R e.1 (readerWord laws V.reader U))) ∧
    ((∀ x ∈ stringSourceR Ch e U, ∀ y ∈ stringSourceR Ch e U,
      bendTrace laws (U.map V.base) (ocomp laws (oadj laws (W.act Ch U x)) (W.act Ch U y)) =
        ocomp laws (oadj laws x) y) ∧
      (∀ x ∈ stringSourceR Ch e U, W.stateAdj (U.map Ch.ty) x ∈ stringSourceR Ch e U ∧
        W.act Ch U (W.stateAdj (U.map Ch.ty) x) = oadj laws (W.act Ch U x)) ∧
      (∀ B ∈ stringTargetR laws V.reader e.1 U, oadj laws B ∈ stringTargetR laws V.reader e.1 U)) ∧
    ((∀ x ∈ stringSource Ch e U, W.act Ch U x ∈ stringTarget laws V.reader e.1 U) ∧
      (∀ B ∈ stringTarget laws V.reader e.1 U, ocut R e.1 (W.bend Ch U B) ∈ stringSource Ch e U ∧
        W.act Ch U (ocut R e.1 (W.bend Ch U B)) = B)) ∧
    ((∀ A B : SiteMatrix ℂ (pieceSites V.spin V.parity) [] U,
      opOf U (ρ.omega (U ++ U) U (cplx ((Diag.wordMul (G := readingGens Ch.ty V.spin V.parity) U).phys e.1)) *
        siteKron A B) = opOf U A * opOf U B) ∧
      Function.Bijective (opOf (spin := V.spin) (parity := V.parity) (𝕜 := ℂ) U)) ∧
    (∀ {T₁ M : List (Fin V.pieces)} {k₁ : W.Atom}, W.trm V.reader e T₁ = some k₁ →
      ∀ {b : R.OMap [] (W.wword (M.map Ch.ty))}, W.NeutralAt k₁ (U := []) b →
      tpAlong Ch T₁ (U := []) (W.transportPath Ch T₁ (U := []) b) = b ∧
      W.NeutralAt e (U := []) (W.placeMidP Ch.ty T₁ M [] (W.transportPath Ch T₁ (U := []) b)) ∧
      ocut R e.1 (W.act Ch (T₁ ++ M ++ []) (W.placeMidP Ch.ty T₁ M [] (W.transportPath Ch T₁ (U := []) b))) =
        ocut R e.1 (ocast R (by simp) (by simp)
          (otensor laws (otensor laws (readerWord laws V.reader T₁) (W.act Ch M b)) (readerWord laws V.reader []))) ∧
      ρ.op (T₁ ++ M ++ []) (W.placeMidP Ch.ty T₁ M [] (W.transportPath Ch T₁ (U := []) b)) =
        VerificationData.midOp T₁ [] M ((carriedReading Ch T₁ ρ k₁).op M b)) ∧
    (∀ {T₁ T' : List (Fin V.pieces)} {k₁ : W.Atom}, W.trm V.reader e T₁ = some k₁ →
      ∀ {x : R.OMap [] (W.wword (([] ++ T₁ ++ T').map Ch.ty))}, W.NeutralAt e (U := []) x →
      W.NeutralAt e (U := []) (W.midTraceP Ch.ty [] T₁ T' (ocut R e.1 (W.unitWord (T₁.map Ch.ty))) x) ∧
      (carriedReading Ch T₁ ρ k₁).op T'
          (tpAlong Ch T₁ (U := []) (W.midTraceP Ch.ty [] T₁ T' (ocut R e.1 (W.unitWord (T₁.map Ch.ty))) x)) =
        V.mptr [] T₁ T' (ρ.op ([] ++ T₁ ++ T') x)) :=
  lemma_15_75_T2e hC hW snake hR V.obimod_reader V.reader_idem V.oadj_reader U he hρ

end SymPlGH.Paper.Section15Steps
