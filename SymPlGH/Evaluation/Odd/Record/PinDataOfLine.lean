module

public import SymPlGH.Evaluation.Odd.Record.PinCrossLine
public import SymPlGH.Evaluation.Odd.Record.Piece.PieceFactorWordMoves
public import SymPlGH.Evaluation.Odd.Record.PinCrossLineWeighted

/-!
# The pinned data of a piece from the line of its code (Lemmas 13.19 and 15.17)

Lemma 13.19 (moving `γ_i(d)` from the left to the right of `Y` by `c_Y` equals passing `d` through
`Y`), Lemma 15.17 (an old passage can move the points).

A piece read as `∑ₓ R(c h_x) ⊗ σ_x`, with `c` central and the images `h_x` passing the reference through the line of
their code, and an action read on a family of pins `∑_s R(b_s) ⊗ P_s` whose pins the line carries with coefficients
`d`, gives the pinned data of the reader laws on the basis pins `e_u`: the pins move past the factors with the
coefficients of the line (`RecordDatum.pinData_cross_of_line`), the action is read on the basis pins with
`P'_u = ∑_s b_s(u) P_s`, and the pinwise law on the family with `d` gives it on the basis pins
(`RecordDatum.pinDataLeft_of_line`, `RecordDatum.pinDataRight_of_line`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Evaluation.Odd.Structure (leftMulM rightMulM)
open SymPlGH.Even.Record (ImagesPass)
open scoped Kronecker

namespace RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L} (laws : R.Laws)

/-- **The pins cross the factors of a central multiple of images passing the line** (Lemmas 13.19 and 15.17): with
`A_x = R(c h_x)` in `ℂ` and the basis pins `ρ_w = R(e_w)`, `ρ_w A_z = ∑_(x,u) c_Dᴴ((u,x),(z,w)) A_x ρ_u`. -/
theorem pinData_cross_of_line {m : Matrix R.Reg (R.Reg × R.Reg) ℂ}
    (hm : ∀ i a b d, ∑ t, m i (t, d) * m t (a, b) = ∑ t, m i (a, t) * m t (b, d))
    (hmR : ∀ i a b, L.complexEmbedding (R.mul i (a, b)) = m i (a, b)) {c : R.Reg → L.K} (hc : R.IsCentral c)
    {Λ : Type} [Fintype Λ] (h : Λ → R.Reg → L.K) {line : Matrix (Λ × R.Reg) (R.Reg × Λ) ℂ}
    (hp : ImagesPass m (fun x t => L.complexEmbedding (h x t)) line) (w : R.Reg) (z : Λ) :
    rightMulM m (Pi.single w 1) * (R.rightMul (R.prod c (h z))).map L.complexEmbedding =
      ∑ x, ∑ u, lineᴴ (u, x) (z, w) •
        ((R.rightMul (R.prod c (h x))).map L.complexEmbedding * rightMulM m (Pi.single u 1)) := by
  simp only [rightMul_prod_map hmR]
  exact rightMulM_single_mul_prod_of_imagesPass m hm hp (leftMulM_eq_rightMulM_of_central hmR hc) w z

/-- **The pinned data of the left reader law of a piece** (Lemma 15.17): the piece `Pc` read as
`∑ₓ A_x ⊗ σ_x`, pins `ρ_s` moving past the `A_x`, the host word moving the `A_x` by `Bm`, the action `W` read on the
pins and the pinned readings carrying the slices beside the factors; the premises of
`RecordDatum.pieceLeft_comm_of_pins_rev_w`. -/
def PinDataLeft {hw v : List (Fin R.letters)} (Pc : (⟨v⟩ : WordCat laws) ⟶ ⟨v⟩)
    (W : (⟨hw⟩ : WordCat laws) ⊗ (⟨v⟩ : WordCat laws) ⟶ ⟨v⟩) : Prop :=
    ∃ (Λ T : Type) (_ : Fintype Λ) (_ : Fintype T) (A : Λ → Matrix R.Reg R.Reg ℂ)
        (σ : Λ → Matrix (WordIdx R.letterDim v) (WordIdx R.letterDim v) ℂ)
        (ρ : T → Matrix R.Reg R.Reg ℂ) (c : T → Λ → Λ → T → ℂ),
        wordMatChart laws Pc = ∑ x, A x ⊗ₖ σ x ∧
        (∀ s z, ρ s * A z = ∑ x, ∑ s', c s z x s' • (A x * ρ s')) ∧
        ∃ (Bm : Λ → Λ → Matrix (WordIdx R.letterDim hw) (WordIdx R.letterDim hw) ℂ)
          (P : T → Matrix (WordIdx R.letterDim v) (WordIdx R.letterDim (hw ++ v)) ℂ),
          (∀ x, rightCutMat (R.wordPassC laws hw) (A x) = ∑ z, A z ⊗ₖ Bm z x) ∧
          wordMatChart laws W = ∑ s, ρ s ⊗ₖ P s ∧
          ∀ x s', (A x * ρ s') ⊗ₖ (∑ s, ∑ z, c s z x s' • (P s * (∑ y, Bm z y ⊗ₖ σ y).submatrix
            (appendEquiv R.letterDim hw v) (appendEquiv R.letterDim hw v))) = (A x * ρ s') ⊗ₖ (σ x * P s')

end RecordDatum

end SymPlGH.Evaluation.Odd.Record
