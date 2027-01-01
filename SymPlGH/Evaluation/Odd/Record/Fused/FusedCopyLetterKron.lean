module

public import SymPlGH.Evaluation.Odd.Record.Fused.FusedCopyDichotomy
public import SymPlGH.Evaluation.Odd.Record.OTensorOidChart
public import SymPlGH.Evaluation.Odd.Record.KronEigenParts

/-!
# The whole left fused pair action at a copy read on a part through the action of the copy on one letter
(Lemma 15.17, the diagonal read at the common reference)

Lemma 15.17 (the diagonal read at the common reference: `κ(j_i ⊗ x) = x p_i`, the
inserted copy acting on one leg of the cable), Lemma 15.17 (the reading `∑_x R(h_x) ⊗ ρ_x` of a piece by its parts).

The action of a state `c` of `H` on a word `x` through `G : H ++ x → x` is the opened map `stateActO c G`
(`RecordDatum.wordRd_stateActO`). Beside the identity of a word `y` its chart is the value of `stateActO c G` at the
unit beside `1_y`, reindexed (`RecordDatum.wordMatChart_stateAct_whiskerRight`). When that value is a sum
`∑_w B_w ⊗ P_w`, the chart beside `1_y` is `∑_w B_w ⊗ (P_w ⊗ 1_y)`
(`RecordDatum.wordMatChart_stateAct_whiskerRight_kron`).

On the fused pair word `[d, dᵛ]` the whole left action of a vacuum at a copy `c` is the action of `c` on the letter
`d` through `eSideRW` beside `dᵛ`. So if the value of that letter action at the unit is `∑_w B_w ⊗ P_w`, the whole
left action at `c` is `∑_w B_w ⊗ (P_w ⊗ 1)` (`RecordDatum.RecordVacua.wordMatChart_fusedLactW_copy_kron`), and on a
part `Bb ⊗ M` with `(P_w ⊗ 1) M = λ_w M` it acts as `(∑_w λ_w B_w) ⊗ 1`
(`RecordDatum.RecordVacua.fusedLactW_copy_mul_part`, `KronEigenReads.mul_part`).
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

variable {L : ExactFieldPresentation} {R : RecordDatum L} (laws : R.Laws)

/-- **The action of a state on a word through a map**, as an opened map: `G ∘ (c ⊗ 1_x)`. -/
def stateActO {H x : List (Fin R.letters)} (c : R.OMap [] H) (G : R.OMap (H ++ x) x) : R.OMap x x :=
  ocomp laws G (otensor laws c (oid laws x))

variable {laws}

/-- The action of a state of bimodule maps is a bimodule map. -/
theorem obimod_stateActO {H x : List (Fin R.letters)} {c : R.OMap [] H} {G : R.OMap (H ++ x) x}
    (hc : R.OBimod laws c) (hG : R.OBimod laws G) : R.OBimod laws (stateActO laws c G) :=
  obimod_ocomp hG (obimod_otensor hc (obimod_oid laws x))

/-- **The action of a state through a map is the opened map `stateActO`.** -/
theorem wordRd_stateActO {H x : List (Fin R.letters)} {c : R.OMap [] H} {G : R.OMap (H ++ x) x}
    (hc : R.OBimod laws c) (hG : R.OBimod laws G) :
    (λ_ (⟨x⟩ : WordCat laws)).inv ≫ (wordRd laws c ▷ (⟨x⟩ : WordCat laws)) ≫ wordRd laws G =
      wordRd laws (stateActO laws c G) := by
  have hl : (λ_ (⟨x⟩ : WordCat laws)).inv = 𝟙 _ := rfl
  rw [hl, Category.id_comp]
  unfold stateActO
  rw [wordRd_ocomp laws (obimod_otensor hc (obimod_oid laws x)) hG, wordRd_otensor laws hc (obimod_oid laws x),
    wordRd_oid, MonoidalCategory.tensorHom_id]

/-- **The chart of the action of a state on a word beside the identity of a word** is the value at the unit of
`stateActO` beside the identity, reindexed by the splitting of the coordinates. -/
theorem wordMatChart_stateAct_whiskerRight {H x : List (Fin R.letters)} {c : R.OMap [] H} {G : R.OMap (H ++ x) x}
    (hc : R.OBimod laws c) (hG : R.OBimod laws G) (y : List (Fin R.letters)) :
    wordMatChart laws (((λ_ (⟨x⟩ : WordCat laws)).inv ≫ (wordRd laws c ▷ (⟨x⟩ : WordCat laws)) ≫
        wordRd laws G) ▷ (⟨y⟩ : WordCat laws)) =
      (R.unitValC laws (stateActO laws c G) ⊗ₖ
        (1 : Matrix (WordIdx R.letterDim y) (WordIdx R.letterDim y) ℂ)).submatrix
          (R.openedSplitIdx x y) (R.openedSplitIdx x y) := by
  have hS := obimod_stateActO hc hG
  have e : wordRd laws (stateActO laws c G) ▷ (⟨y⟩ : WordCat laws) =
      wordRd laws (otensor laws (stateActO laws c G) (oid laws y)) := by
    rw [wordRd_otensor laws hS (obimod_oid laws y), wordRd_oid, MonoidalCategory.tensorHom_id]
  rw [wordRd_stateActO hc hG, e,
    wordMatChart_wordRd laws (obimod_otensor hS (obimod_oid laws y)), unitValC_otensor_oid laws]

/-- **The chart of the action of a state on a word beside a word, from a Kronecker form of its value**: if the value
of `stateActO c G` at the unit is `∑_w B_w ⊗ P_w`, the chart beside `1_y` is `∑_w B_w ⊗ (P_w ⊗ 1_y)`. -/
theorem wordMatChart_stateAct_whiskerRight_kron {H x : List (Fin R.letters)} {c : R.OMap [] H}
    {G : R.OMap (H ++ x) x} (hc : R.OBimod laws c) (hG : R.OBimod laws G) (y : List (Fin R.letters)) {ι : Type}
    [Fintype ι] (B : ι → Matrix R.Reg R.Reg ℂ) (P : ι → Matrix (WordIdx R.letterDim x) (WordIdx R.letterDim x) ℂ)
    (hU : R.unitValC laws (stateActO laws c G) = ∑ w, B w ⊗ₖ P w) :
    wordMatChart laws (((λ_ (⟨x⟩ : WordCat laws)).inv ≫ (wordRd laws c ▷ (⟨x⟩ : WordCat laws)) ≫
        wordRd laws G) ▷ (⟨y⟩ : WordCat laws)) =
      ∑ w, B w ⊗ₖ ((P w ⊗ₖ (1 : Matrix (WordIdx R.letterDim y) (WordIdx R.letterDim y) ℂ)).submatrix
        (appendEquiv R.letterDim x y) (appendEquiv R.letterDim x y)) := by
  rw [wordMatChart_stateAct_whiskerRight hc hG y, hU]
  exact sum_kron_kron_one_submatrix_split (appendEquiv R.letterDim x y) B P

namespace RecordVacua

variable (X : RecordVacua laws) {d : Fin R.letters} {hdd : R.dual (R.dual d) = d} {ξ : L.K}

end RecordVacua

end RecordDatum

end SymPlGH.Evaluation.Odd.Record
