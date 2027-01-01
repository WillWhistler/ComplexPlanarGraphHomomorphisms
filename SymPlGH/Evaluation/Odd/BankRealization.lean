module

public import SymPlGH.Evaluation.Odd.Typed.Words
public import SymPlGH.Problem.CurrentCodeMapBank

/-!
# Members of a code-map bank as compressions of typed palette generators

See Lemma 15.16 and Theorem 15.22.

A member `M` of the code-map bank at two typed words (a marked operator `G` with
`table = s · B M A^*` for charts `A`, `B` on colour tuples) is read on the typed coordinates of the
words: with the typed charts `typedChart X A` (the rows of `A` at the typed colour tuples of `X`),
`readTable G = s · typedChart Y B · M · (typedChart X A)^*` (`readTable_eq_of_bank`). When the
typed charts are isometries, `M = s⁻¹ · (typedChart Y B)^* · readTable G · typedChart X A`
(`bank_eq_compression`): a compression of the typed generator `G`, the form `Realizes` of a typed
realization asks for.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd

open Matrix SymPlGH.TwoSorted SymPlGH.Decision.Spaces Word SymPlGH.Evaluation.Odd.Typed

variable {q : ℕ} {P : Presentation q q} {R : ResiduePalette P} {I J : Type} [Fintype I] [Fintype J]

/-- The rows of a chart on colour tuples at the typed coordinates of a word. -/
def typedChart (X : Word (Letter R)) (A : Matrix (Fin (len X) → Fin q ⊕ Fin q) I ℂ) :
    Matrix (Index (fun _ => q) X) I ℂ :=
  fun i x => A (colours X i) x

/-- A chart whose rows vanish off the typed colour tuples of a word keeps its Gram on the typed
coordinates; so an isometric chart gives an isometric typed chart. -/
theorem typedChart_gram {X : Word (Letter R)} (A : Matrix (Fin (len X) → Fin q ⊕ Fin q) I ℂ)
    (typed : ∀ z, ¬ (∀ j, shoreSide (z j) = shores X j) → ∀ x, A z x = 0) :
    (typedChart X A)ᴴ * typedChart X A = Aᴴ * A := by
  ext x x'
  simp only [Matrix.mul_apply, conjTranspose_apply, typedChart]
  symm
  apply sum_typed X (fun z => star (A z x) * A z x')
  intro z hz
  simp [typed z hz x]

/-- **A bank member read on typed coordinates.** -/
theorem readTable_eq_of_bank {X Y : Word (Letter R)} {A : Matrix (Fin (len X) → Fin q ⊕ Fin q) I ℂ}
    {B : Matrix (Fin (len Y) → Fin q ⊕ Fin q) J ℂ} {M : Matrix J I ℂ}
    (mem : M ∈ R.currentCodeMapBank (shores X) (shores Y) (currents X) (currents Y) A B) :
    ∃ (G : Op X Y) (s : P.field.K), s ≠ 0 ∧
      readTable P.field.complexEmbedding G =
        P.field.complexEmbedding s • (typedChart Y B * M * (typedChart X A)ᴴ) := by
  obtain ⟨G, s, hs, h⟩ := mem
  refine ⟨G, s, hs, ?_⟩
  ext y x
  have := congrFun (congrFun h (colours Y y)) (colours X x)
  simp only [Matrix.map_apply] at this
  simp only [readTable, this, Matrix.smul_apply, typedChart, Matrix.mul_apply, conjTranspose_apply]

/-- **A bank member is a compression of a typed generator.** -/
theorem bank_eq_compression {X Y : Word (Letter R)} {A : Matrix (Fin (len X) → Fin q ⊕ Fin q) I ℂ}
    {B : Matrix (Fin (len Y) → Fin q ⊕ Fin q) J ℂ} {M : Matrix J I ℂ} [DecidableEq I] [DecidableEq J]
    (isoA : (typedChart X A)ᴴ * typedChart X A = 1) (isoB : (typedChart Y B)ᴴ * typedChart Y B = 1)
    (mem : M ∈ R.currentCodeMapBank (shores X) (shores Y) (currents X) (currents Y) A B) :
    ∃ (G : Op X Y) (c : ℂ), M = c • ((typedChart Y B)ᴴ * readTable P.field.complexEmbedding G *
      typedChart X A) := by
  obtain ⟨G, s, hs, h⟩ := readTable_eq_of_bank mem
  have hs' : P.field.complexEmbedding s ≠ 0 := by
    rw [map_ne_zero_iff _ P.field.complexEmbedding.injective]; exact hs
  refine ⟨G, (P.field.complexEmbedding s)⁻¹, ?_⟩
  rw [h, Matrix.mul_smul, Matrix.smul_mul, smul_smul, inv_mul_cancel₀ hs', one_smul]
  simp only [← Matrix.mul_assoc, isoB, Matrix.one_mul]
  rw [Matrix.mul_assoc, isoA, Matrix.mul_one]

/-- **The range of a chart.** If the identity of the code is a bank member at the chart, the range
projection of the typed chart is a multiple of the reading of a typed generator: the `range` field
of a typed realization. -/
theorem chart_range_of_identity_bank {X : Word (Letter R)} {A : Matrix (Fin (len X) → Fin q ⊕ Fin q) I ℂ}
    [DecidableEq I]
    (mem : (1 : Matrix I I ℂ) ∈ R.currentCodeMapBank (shores X) (shores X) (currents X) (currents X) A A) :
    ∃ (G : Op X X) (c : ℂ), typedChart X A * (typedChart X A)ᴴ =
      c • readTable P.field.complexEmbedding G := by
  obtain ⟨G, s, hs, h⟩ := readTable_eq_of_bank mem
  have hs' : P.field.complexEmbedding s ≠ 0 := by
    rw [map_ne_zero_iff _ P.field.complexEmbedding.injective]; exact hs
  refine ⟨G, (P.field.complexEmbedding s)⁻¹, ?_⟩
  rw [h, smul_smul, inv_mul_cancel₀ hs', one_smul, Matrix.mul_one]

end SymPlGH.Evaluation.Odd
