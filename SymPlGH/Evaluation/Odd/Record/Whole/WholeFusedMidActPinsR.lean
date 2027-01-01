module

public import SymPlGH.Evaluation.Odd.Record.Whole.WholeFusedMidActR
public import SymPlGH.Evaluation.Odd.Record.Opened.OpenedMidActPins

/-!
# A factor of a slot piece from the slices of a pinned middle action, against the whole turned right action
(Lemma 15.17)

Lemma 15.17.

The mirror of the left law. The value at the unit of a middle action on pinned factors is `Σ_(t, z) F_t Y_z ⊗ M_(t z)`
(`RecordDatum.unitValC_omidAct_pins`). If a factor of the reading of a slot piece is read on the same reference
factors, `Σ_(t, z) F_t Y_z ⊗ X_(t z)`, and its slices conjugated by the isometry of the piece are the slices `M_(t z)`
of the middle action, its conjugate is the value at the unit of the middle action, so it commutes with the chart of
the whole turned right action as soon as the whole turned right action on `dᵛ` commutes with the left leg `g`
(`RecordDatum.RecordVacua.chartCommR_pieceConj_of_midAct_slices`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped Kronecker

namespace RecordDatum

namespace RecordVacua

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {X : RecordVacua laws}
  {d : Fin R.letters}

/-- **A factor of a slot piece commutes with the whole turned right action when its slices are those of a pinned
middle action** (Lemma 15.17): with `U(f ⊗ g) = Σ_t F_t ⊗ P_t`, orthogonal pins, a bimodule
state on pinned images moving through `d`, the whole turned right action commuting with `g`, and the slice identity
`P_t Σ_i (BF BY ⊗ (E_i ⊗ 1)) = U X_(t z) U†` at every `(t, z)`, the conjugate `pieceConj U (Σ_(t, z) F_t Y_z ⊗ X_(t z))`
commutes with the chart of the whole turned right action on the side `true`. -/
theorem chartCommR_pieceConj_of_midAct_slices (B : X.BlockLetterActs d) (ξ : L.K) (v : X.V)
    (hH : X.host v = [d, R.dual d, d, R.dual d, d, R.dual d, d, R.dual d]) {x y : List (Fin R.letters)}
    {s : R.OMap [] (x ++ y)} {f : R.OMap ([d] ++ x) [d]} {g : R.OMap (y ++ [R.dual d]) [R.dual d]}
    (hs : R.OBimod laws s) (hf : R.OBimod laws f) (hg : R.OBimod laws g)
    (hA : (α_ (⟨y⟩ : WordCat laws) ⟨[R.dual d]⟩ (X.rH v)).hom ≫
        ((⟨y⟩ : WordCat laws) ◁ X.wholeTurnedL B ξ v hH) ≫ wordRd laws g =
      (wordRd laws g ▷ X.rH v) ≫ X.wholeTurnedL B ξ v hH)
    {T Z K : Type} [Fintype T] [DecidableEq T] [Fintype Z] [Fintype K] (F : T → Matrix R.Reg R.Reg ℂ)
    (horth : ∀ t t', F t * F t' = if t = t' then F t else 0) (Y : Z → Matrix R.Reg R.Reg ℂ)
    (E : (T × Z) × K → Matrix (WordIdx R.letterDim (x ++ y)) (WordIdx R.letterDim []) ℂ)
    (hsS : R.unitValC laws s = ∑ i, (F i.1.1 * Y i.1.2) ⊗ₖ E i)
    (BF : T → T → Matrix (WordIdx R.letterDim [d]) (WordIdx R.letterDim [d]) ℂ)
    (BY : Z → Z → Matrix (WordIdx R.letterDim [d]) (WordIdx R.letterDim [d]) ℂ)
    (hB : ∀ t z, rightCutMat (R.wordPassC laws [d]) (F t * Y z) =
      ∑ q : T × Z, (F q.1 * Y q.2) ⊗ₖ (BF q.1 t * BY q.2 z))
    (P : T → Matrix (WordIdx R.letterDim ([d] ++ [R.dual d]))
      (WordIdx R.letterDim (([d] ++ x) ++ (y ++ [R.dual d]))) ℂ)
    (hfg : R.unitValC laws (otensor laws f g) = ∑ t, F t ⊗ₖ P t) {Wp : Type} [Fintype Wp] [DecidableEq Wp]
    (U : Matrix (WordIdx R.letterDim [fusedX R d true, fusedY R d true]) Wp ℂ) (Xs : T × Z → Matrix Wp Wp ℂ)
    (hsl : ∀ q : T × Z, P q.1 * ∑ i,
      ((BF q.1 i.1.1 * BY q.2 i.1.2) ⊗ₖ
        (E i ⊗ₖ (1 : Matrix (WordIdx R.letterDim [R.dual d]) (WordIdx R.letterDim [R.dual d]) ℂ)).submatrix
          (appendEquiv R.letterDim (x ++ y) [R.dual d]) (appendEquiv R.letterDim [] [R.dual d])).submatrix
        ((Equiv.cast (congrArg (WordIdx R.letterDim) (midIns_word [d] x y [R.dual d]).symm)).trans
          (appendEquiv R.letterDim [d] ((x ++ y) ++ [R.dual d])))
        (appendEquiv R.letterDim [d] ([] ++ [R.dual d])) = U * Xs q * Uᴴ) :
    ChartCommR (wordMatChart laws (wholeFusedRact B ξ v hH true))
      (appendEquiv R.letterDim [fusedX R d true, fusedY R d true] (X.host v))
      (pieceConj U (∑ q : T × Z, (F q.1 * Y q.2) ⊗ₖ Xs q)) := by
  refine chartCommR_wholeFusedRact_omidAct B ξ v hH hs hf hg hA ?_
  rw [unitValC_omidAct_pins laws f g hs F horth Y E hsS BF BY hB P hfg, pieceConj_sum_kron]
  exact Finset.sum_congr rfl fun q _ => congrArg (fun M => (F q.1 * Y q.2) ⊗ₖ M) (hsl q)

end RecordVacua

end RecordDatum

end SymPlGH.Evaluation.Odd.Record
