module

public import SymPlGH.Evaluation.Odd.Record.RightBlocksOfLeft
public import SymPlGH.Evaluation.Odd.Record.RefinedPieceChart
public import SymPlGH.Evaluation.Odd.Record.RightTurnedPassed

/-!
# The middle data of the right landing (Lemma 15.17)

Packages the right block decomposition of a turned record vacuum, given by named block matrices
`Bv k`, together with the fact that the right cut operators of these blocks commute with the
reference algebra acting on the register. These are the data the right landing consumes. -/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped Kronecker
namespace RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}

/-- The right cut operator of the unit value of a bimodule map commutes with `G ⊗ 1` for every `G`
in the reference algebra of the record. -/
theorem carried_value_comm {l u : List (Fin R.letters)} {f : R.OMap u u} (hf : R.OBimod laws f)
    {G : Matrix R.Reg R.Reg ℂ} (hG : G ∈ R.refAlgebra laws) :
    rightCutOp (R.wordPassC laws l) (R.unitValC laws f) * (G ⊗ₖ 1) =
      (G ⊗ₖ 1) * rightCutOp (R.wordPassC laws l) (R.unitValC laws f) := by
  let e := (Equiv.prodCongr (Equiv.refl R.Reg) (appendEquiv R.letterDim l u)).symm
  have h : (G ⊗ₖ (1 : Matrix (WordIdx R.letterDim (l ++ u)) (WordIdx R.letterDim (l ++ u)) ℂ)).submatrix e e =
      G ⊗ₖ (1 : Matrix (WordIdx R.letterDim l × WordIdx R.letterDim u)
        (WordIdx R.letterDim l × WordIdx R.letterDim u) ℂ) := by
    change (_ ⊗ₖ _).submatrix (Equiv.prodCongr (Equiv.refl R.Reg) (appendEquiv R.letterDim l u).symm)
      (Equiv.prodCongr (Equiv.refl R.Reg) (appendEquiv R.letterDim l u).symm) = _
    rw [kronecker_submatrix_right, Matrix.submatrix_one_equiv]
  rw [rightCutOp_unitValC l hf, ← h, Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv,
    R.unitValC_left_comm laws (obimod_otensor (obimod_oid laws l) hf) hG]

namespace RecordVacua

variable {X : RecordVacua laws} {d : Fin R.letters} {B : X.BlockLetterActs d}

/-- With the right turned unit values named `Bv k`, their sum is the unit value of the right reader
`BoR`, and on a matrix `V` fixed by the `i`-th left block the right cut operators `C` of `∑ k, Bv k`
and `T k` of `Bv k` form a resolution of the identity on `V` (as in `right_blocks_of_left_landing`);
moreover `C` and every `T k` commute with `G ⊗ 1` for `G` in the reference algebra. -/
theorem right_middle_data (hX : X.RecordLaws) (hB : B.Obimod) (ξ : L.K) (v : X.V) [Fintype (X.ι v)]
    [DecidableEq (X.ι v)] (hH : X.host v = [d, R.dual d, d, R.dual d, d, R.dual d, d, R.dual d])
    (hu : R.OBimod laws (X.unit v)) (hq : ∀ k, R.OBimod laws (X.Q v k))
    (hblkL : ∀ i k, copyStateAct (wordRd laws (ξ • X.turnedSideRU B v hH)) (X.rU v ≫ X.rQ v i) ≫
        copyStateAct (wordRd laws (ξ • X.turnedSideRU B v hH)) (X.rU v ≫ X.rQ v k) =
      if i = k then copyStateAct (wordRd laws (ξ • X.turnedSideRU B v hH)) (X.rU v ≫ X.rQ v i) else 0)
    (BoL : R.OMap [d] [d]) (hBoL : R.OBimod laws BoL)
    (hsumL : ∑ k, copyStateAct (wordRd laws (ξ • X.turnedSideRU B v hH)) (X.rU v ≫ X.rQ v k) = wordRd laws BoL)
    (hblkR : ∀ i k, ((ρ_ (⟨[R.dual d]⟩ : WordCat laws)).inv ≫ ((⟨[R.dual d]⟩ : WordCat laws) ◁ (X.rU v ≫ X.rQ v i)) ≫
        wordRd laws (ξ • X.turnedSideLU B v hH)) ≫
        ((ρ_ (⟨[R.dual d]⟩ : WordCat laws)).inv ≫ ((⟨[R.dual d]⟩ : WordCat laws) ◁ (X.rU v ≫ X.rQ v k)) ≫
          wordRd laws (ξ • X.turnedSideLU B v hH)) =
      if i = k then (ρ_ (⟨[R.dual d]⟩ : WordCat laws)).inv ≫
        ((⟨[R.dual d]⟩ : WordCat laws) ◁ (X.rU v ≫ X.rQ v i)) ≫ wordRd laws (ξ • X.turnedSideLU B v hH) else 0)
    (BoR : R.OMap [R.dual d] [R.dual d]) (hBoR : R.OBimod laws BoR)
    (hsumR : ∑ k, (ρ_ (⟨[R.dual d]⟩ : WordCat laws)).inv ≫ ((⟨[R.dual d]⟩ : WordCat laws) ◁ (X.rU v ≫ X.rQ v k)) ≫
        wordRd laws (ξ • X.turnedSideLU B v hH) = wordRd laws BoR)
    (hgap : leftExtOp (WordIdx R.letterDim [R.dual d]) (R.unitValC laws BoL) =
      rightCutOp (R.wordPassC laws [d]) (R.unitValC laws BoR))
    {m : Type} (V : Matrix (R.Reg × (WordIdx R.letterDim [d] × WordIdx R.letterDim [R.dual d])) m ℂ)
    (i : X.ι v)
    (hi : leftExtOp (WordIdx R.letterDim [R.dual d])
      (R.unitValC laws (stateActO laws (ocomp laws (X.Q v i) (X.unit v)) (X.turnedSideR B ξ v i hH))) * V = V)
    (Bv : X.ι v → Matrix (R.Reg × WordIdx R.letterDim [R.dual d]) (R.Reg × WordIdx R.letterDim [R.dual d]) ℂ)
    (hv : ∀ k, R.unitValC laws (stateActRO laws (ocomp laws (X.Q v k) (X.unit v))
        (X.turnedSideL B ξ v k hH)) = Bv k) :
    let C := rightCutOp (R.wordPassC laws [d]) (∑ k, Bv k)
    let T := fun k => rightCutOp (R.wordPassC laws [d]) (Bv k)
    (∑ k, Bv k) = R.unitValC laws BoR ∧ C * V = V ∧ (∀ k, C * (T k * V) = T k * V) ∧
      (∀ k, T k * (T k * V) = T k * V) ∧ (∑ k, T k * V = V) ∧
      ∀ G ∈ R.refAlgebra laws, C * (G ⊗ₖ 1) = (G ⊗ₖ 1) * C ∧
        ∀ k, T k * (G ⊗ₖ 1) = (G ⊗ₖ 1) * T k := by
  intro C T
  have hA : ∀ k, R.OBimod laws (stateActRO laws (ocomp laws (X.Q v k) (X.unit v)) (X.turnedSideL B ξ v k hH)) :=
    fun k => obimod_stateActRO (obimod_ocomp (hq k) hu) (obimod_turnedSideL hB ξ v k hH)
  have hw := fun k => wordRd_stateActRO_turnedSideL hX hB ξ v k hH hu (hq k)
  have hS : ∑ k, stateActRO laws (ocomp laws (X.Q v k) (X.unit v)) (X.turnedSideL B ξ v k hH) = BoR := by
    refine wordRd_injective laws (obimod_finset_sum Finset.univ _ hA) hBoR ?_
    rw [wordRd_sum_bimod laws _ hA]
    simp only [hw]
    exact hsumR
  have hsum : (∑ k, Bv k) = R.unitValC laws BoR := by
    rw [← hS, unitValC_finsum]
    exact Finset.sum_congr rfl fun k _ => (hv k).symm
  have h := right_blocks_of_left_landing hX hB ξ v hH hu hq hblkL BoL hBoL hsumL hblkR
    BoR hBoR hsumR hgap V i hi
  dsimp only at h
  simp only [hv] at h
  refine ⟨hsum, ?_, ?_, h.2.2.1, h.2.2.2, ?_⟩
  · unfold C
    rw [hsum]
    exact h.1
  · unfold C
    rw [hsum]
    exact h.2.1
  · intro G hG
    constructor
    · unfold C
      rw [hsum]
      exact carried_value_comm hBoR hG
    · intro k
      unfold T
      rw [← hv]
      exact carried_value_comm (hA k) hG
end RecordVacua
end RecordDatum
end SymPlGH.Evaluation.Odd.Record
