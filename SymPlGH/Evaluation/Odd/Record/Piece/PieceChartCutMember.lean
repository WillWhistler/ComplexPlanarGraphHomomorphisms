module

public import SymPlGH.Evaluation.Odd.Record.Opened.OpenedCutsOn
public import SymPlGH.Evaluation.Odd.Record.HostFactorMoves
public import SymPlGH.Evaluation.Odd.Record.Piece.PieceChartCut
public import SymPlGH.Evaluation.Odd.Record.Piece.PieceRangeReading
public import SymPlGH.Evaluation.Odd.Record.Turned.TurnedFusedWhole

/-!
# The cut of a slot piece by a central member through the vacuum projection (Theorem 15.1 and Lemma 15.17)

Theorem 15.1 and Lemma 15.17.

The whole turned left action on a pair word applies the vacuum projection `E` of the host first, `W = D (E ⊗ 1)`.
For a central `z` with `z E = E z`, `E ⊗ (z P) = (E z) ⊗ P = (z E) ⊗ P = z (E ⊗ P)`, so the cut by `z` on the pair
word, carried through the host, is the cut after `W` (`RecordDatum.chartCommL_cut_of_factor`,
`RecordDatum.RecordVacua.chartCommL_cut_wholeFused_true`); no passage of the pair word by `z` enters. The right action
carries the cut on its first factor directly (`RecordDatum.chartCommR_cut_no_passage`). With these, the cut factor of a
slot piece commutes when the uncut one does (`RecordDatum.chartCommL_pieceConj_member`,
`RecordDatum.chartCommR_pieceConj_member`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
namespace SymPlGH.Evaluation.Odd.Record.RecordDatum
open CategoryTheory MonoidalCategory Matrix SymPlGH.Evaluation.Odd
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped Matrix Kronecker
variable {L : ExactFieldPresentation} {R : RecordDatum L} (laws : R.Laws)

/-- The left chart commutation of a factorised map holds for the cut by a central member. -/
theorem chartCommL_cut_of_factor {h v : List (Fin R.letters)}
    (W : (⟨h⟩ : WordCat laws) ⊗ (⟨v⟩ : WordCat laws) ⟶ ⟨v⟩)
    {E : R.OMap h h} (hE : R.OBimod laws E)
    (D : (⟨h⟩ : WordCat laws) ⊗ (⟨v⟩ : WordCat laws) ⟶ ⟨v⟩)
    (hW : (wordRd laws E ▷ (⟨v⟩ : WordCat laws)) ≫ D = W)
    {z : R.Reg → L.K} (hz : R.IsCentral z) (hp : ocut R z E = rcut laws z E) :
    ChartCommL (wordMatChart laws W) (R.wordPassC laws h) (appendEquiv R.letterDim h v)
      (R.leftMulC z ⊗ₖ (1 : Matrix (WordIdx R.letterDim v) (WordIdx R.letterDim v) ℂ)) := by
  have hi := obimod_oid laws v
  have hc := obimod_ocut hz hi
  have he := obimod_otensor hE hi
  have hid : R.unitValC laws (ocut R z (oid laws v)) =
      R.leftMulC z ⊗ₖ (1 : Matrix (WordIdx R.letterDim v) (WordIdx R.letterDim v) ℂ) := by
    rw [unitValC_ocut, ← wordMatChart_wordRd laws hi, wordRd_oid, wordMatChart_id, Matrix.mul_one]
  have hs : wordRd laws (otensor laws E (oid laws v)) ≫ D = W := by
    rw [wordRd_otensor laws hE hi, wordRd_oid, MonoidalCategory.tensorHom_id, hW]
  have hk : ((⟨h⟩ : WordCat laws) ◁ wordRd laws (ocut R z (oid laws v))) ≫ W =
      wordRd laws (ocut R z (otensor laws E (oid laws v))) ≫ D := by
    rw [← otensor_ocut_left laws hz, hp, otensor_rcut_left laws hz E _ hi.1,
      wordRd_otensor laws hE hc, MonoidalCategory.tensorHom_def', Category.assoc, hW]
  have hh := congrArg (wordMatChart laws) hk
  rw [wordMatChart_comp, wordMatChart_comp, wordMatChart_whiskerLeft_wordRd laws h hc, hid,
    wordMatChart_wordRd laws (obimod_ocut hz he), unitValC_ocut, ← wordMatChart_wordRd laws he,
    ← Matrix.mul_assoc, wordMatChart_comm_leftMulC laws D z, Matrix.mul_assoc,
    ← wordMatChart_comp, hs] at hh
  exact hh

/-- The right chart commutation holds for the cut by a central member when there is no passage. -/
theorem chartCommR_cut_no_passage {h v : List (Fin R.letters)}
    (W : (⟨v⟩ : WordCat laws) ⊗ (⟨h⟩ : WordCat laws) ⟶ ⟨v⟩) (z : R.Reg → L.K) :
    ChartCommR (wordMatChart laws W) (appendEquiv R.letterDim v h)
      (R.leftMulC z ⊗ₖ (1 : Matrix (WordIdx R.letterDim v) (WordIdx R.letterDim v) ℂ)) := by
  have hl := chartRightW_sum_kron (R := R) (appendEquiv R.letterDim v h) (fun _ : Unit => R.leftMulC z)
    (fun _ => (1 : Matrix (WordIdx R.letterDim v) (WordIdx R.letterDim v) ℂ))
  simp only [Fintype.sum_unique, Matrix.one_kronecker_one, Matrix.submatrix_one_equiv] at hl
  unfold ChartCommR
  rw [hl]
  exact wordMatChart_comm_leftMulC laws W z

variable {laws}
namespace RecordVacua

/-- The left chart commutation holds for the cut of the whole fused action at the true side. -/
theorem chartCommL_cut_wholeFused_true {X : RecordVacua laws}
    {d : Fin R.letters} (B : X.BlockLetterActs d) (ξ : L.K) (v : X.V)
    (hH : X.host v = [d, R.dual d, d, R.dual d, d, R.dual d, d, R.dual d])
    {z : R.Reg → L.K} (hz : R.IsCentral z) (hp : ocut R z (X.e v) = rcut laws z (X.e v)) :
    ChartCommL (wordMatChart laws (X.wholeFusedLact B ξ v hH true))
      (R.wordPassC laws (X.host v))
      (appendEquiv R.letterDim (X.host v) [fusedX R d true, fusedY R d true])
      (R.leftMulC z ⊗ₖ (1 : Matrix (WordIdx R.letterDim [fusedX R d true, fusedY R d true])
        (WordIdx R.letterDim [fusedX R d true, fusedY R d true]) ℂ)) := by
  refine chartCommL_cut_of_factor laws _ (X.obimod_e v)
    (pairL (L.complexEmbedding ξ • wordRd laws (X.turnedSideRU B v hH))
      (⟨[R.dual d]⟩ : WordCat laws)) ?_ hz hp
  have hx := pairL_comp_whisker (y := (⟨[R.dual d]⟩ : WordCat laws)) (X.rE v)
    (L.complexEmbedding ξ • wordRd laws (X.turnedSideRU B v hH))
  rw [Linear.comp_smul] at hx
  exact hx.symm

end RecordVacua

variable (laws)

/-- Conjugating the unit by a piece commutes with left multiplication by `z`. -/
theorem pieceConj_unit_leftMul {v : List (Fin R.letters)} {Wp : Type} [Fintype Wp] [DecidableEq Wp]
    (U : Matrix (WordIdx R.letterDim v) Wp ℂ) (hUU : U * Uᴴ = 1) (z : R.Reg → L.K) :
    pieceConj (R := R) U (R.leftMulC z ⊗ₖ (1 : Matrix Wp Wp ℂ)) =
      R.leftMulC z ⊗ₖ (1 : Matrix (WordIdx R.letterDim v) (WordIdx R.letterDim v) ℂ) := by
  unfold pieceConj
  rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul,
    Matrix.mul_one, Matrix.conjTranspose_one, Matrix.mul_one, hUU]

/-- The left chart commutation holds for the piece conjugate of a member combination. -/
theorem chartCommL_pieceConj_member {h v : List (Fin R.letters)}
    (W : (⟨h⟩ : WordCat laws) ⊗ (⟨v⟩ : WordCat laws) ⟶ ⟨v⟩) (z : R.Reg → L.K)
    (hcut : ChartCommL (wordMatChart laws W) (R.wordPassC laws h) (appendEquiv R.letterDim h v)
      (R.leftMulC z ⊗ₖ (1 : Matrix (WordIdx R.letterDim v) (WordIdx R.letterDim v) ℂ)))
    {Wp T : Type} [Fintype Wp] [DecidableEq Wp] [Fintype T] (U : Matrix (WordIdx R.letterDim v) Wp ℂ)
    (hUU : U * Uᴴ = 1) (hiso : Uᴴ * U = 1) (A B : T → Matrix R.Reg R.Reg ℂ)
    (hA : ∀ t, A t * R.leftMulC z = R.leftMulC z * A t) (X : T → Matrix Wp Wp ℂ)
    (h0 : ChartCommL (wordMatChart laws W) (R.wordPassC laws h) (appendEquiv R.letterDim h v)
      (pieceConj (R := R) U (∑ t, (A t * B t) ⊗ₖ X t))) :
    ChartCommL (wordMatChart laws W) (R.wordPassC laws h) (appendEquiv R.letterDim h v)
      (pieceConj (R := R) U (∑ t, (A t * (R.leftMulC z * B t)) ⊗ₖ X t)) := by
  rw [sum_kron_leftCut (R := R) (R.leftMulC z) A B hA X, pieceConj_mul U hiso,
    pieceConj_unit_leftMul U hUU z]
  refine chartCommL_mul ?_ h0
  exact hcut

/-- The right chart commutation holds for the piece conjugate of a member combination. -/
theorem chartCommR_pieceConj_member {h v : List (Fin R.letters)}
    (W : (⟨v⟩ : WordCat laws) ⊗ (⟨h⟩ : WordCat laws) ⟶ ⟨v⟩) (z : R.Reg → L.K)
    {Wp T : Type} [Fintype Wp] [DecidableEq Wp] [Fintype T] (U : Matrix (WordIdx R.letterDim v) Wp ℂ)
    (hUU : U * Uᴴ = 1) (hiso : Uᴴ * U = 1) (A B : T → Matrix R.Reg R.Reg ℂ)
    (hA : ∀ t, A t * R.leftMulC z = R.leftMulC z * A t) (X : T → Matrix Wp Wp ℂ)
    (h0 : ChartCommR (wordMatChart laws W) (appendEquiv R.letterDim v h)
      (pieceConj (R := R) U (∑ t, (A t * B t) ⊗ₖ X t))) :
    ChartCommR (wordMatChart laws W) (appendEquiv R.letterDim v h)
      (pieceConj (R := R) U (∑ t, (A t * (R.leftMulC z * B t)) ⊗ₖ X t)) := by
  rw [sum_kron_leftCut (R := R) (R.leftMulC z) A B hA X, pieceConj_mul U hiso,
    pieceConj_unit_leftMul U hUU z]
  refine chartCommR_mul ?_ h0
  exact chartCommR_cut_no_passage laws W z

end SymPlGH.Evaluation.Odd.Record.RecordDatum
