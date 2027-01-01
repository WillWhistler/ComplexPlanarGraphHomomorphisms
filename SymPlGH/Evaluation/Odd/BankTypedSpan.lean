module

public import SymPlGH.Evaluation.Odd.BankTypedRealization

/-!
# The charts of a typed realization carry generated maps into generated maps

See Lemma 15.16 and Theorems 15.22 and 14.1 (supported carriers, read through the range inclusions), (Section 44).

Let `T` realize an alphabet `A` in an alphabet `B`. Every `A`-diagram is a multiple of a compression `ι_Y^* F ι_X` of a
`B`-diagram (`TypedRealization.compress`), and the range projection `ι ι^*` of every chart is a multiple of a
`B`-diagram (`TypedRealization.chart_range`). So the push-forward `ι_Y φ ι_X^*` of every generated map `φ` of `A` is a
generated map of `B` (`TypedRealization.chart_conj_mem`); for a state, `ι_Y φ` (`TypedRealization.chart_mul_mem`).

For letters placed on typed words of a palette whose specified maps are bank members at the charts
(`BankLetters.realizes_of_bank`), the push-forward of every generated map lies in the generated span of the typed
alphabet of the palette (`BankLetters.chart_conj_mem_typed`, `BankLetters.chart_mul_mem_typed`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd

open Matrix SymPlGH.Decision.Spaces SymPlGH.Decision.Spaces.Word SymPlGH.Evaluation.Odd.Typed
  SymPlGH.TwoSorted

namespace TypedRealization

variable {L M : Type} {A : Alphabet L} {B : Alphabet M} (T : TypedRealization A B)

/-- **The push-forward of a generated map by the charts is generated** (Lemma 15.16 and Theorem 14.1): for `φ` in the
generated span of `A` between `X` and `Y`, `ι_Y φ ι_X^*` lies in the generated span of `B` between the realized
words. -/
theorem chart_conj_mem (real : T.Realizes) {X Y : Word L} {φ : Mat A.dim X Y} (hφ : φ ∈ A.homSpan X Y) :
    T.chart Y * φ * (T.chart X)ᴴ ∈ B.homSpan (T.realize X) (T.realize Y) := by
  refine Submodule.span_induction (p := fun φ _ => T.chart Y * φ * (T.chart X)ᴴ ∈ B.homSpan _ _) ?_ ?_ ?_ ?_ hφ
  · rintro _ ⟨D, rfl⟩
    obtain ⟨F, c, hF⟩ := T.compress real D
    obtain ⟨FX, cX, hX⟩ := T.chart_range X
    obtain ⟨FY, cY, hY⟩ := T.chart_range Y
    have e : T.chart Y * A.read' D * (T.chart X)ᴴ = (c * cY * cX) • (B.read' FY * B.read' F * B.read' FX) := by
      calc T.chart Y * A.read' D * (T.chart X)ᴴ
          = c • (T.chart Y * (T.chart Y)ᴴ * B.read' F * (T.chart X * (T.chart X)ᴴ)) := by
            rw [hF, Matrix.mul_smul, Matrix.smul_mul]
            simp only [Matrix.mul_assoc]
        _ = c • ((cY • B.read' FY) * B.read' F * (cX • B.read' FX)) := by rw [hX, hY]
        _ = (c * cY * cX) • (B.read' FY * B.read' F * B.read' FX) := by
            rw [Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, smul_smul, mul_assoc]
    rw [e]
    exact Submodule.smul_mem _ _ (B.comp_mem (B.read_mem FX) (B.comp_mem (B.read_mem F) (B.read_mem FY)))
  · rw [Matrix.mul_zero, Matrix.zero_mul]
    exact Submodule.zero_mem _
  · intro φ₁ φ₂ _ _ h₁ h₂
    rw [Matrix.mul_add, Matrix.add_mul]
    exact Submodule.add_mem _ h₁ h₂
  · intro a φ _ h
    rw [Matrix.mul_smul, Matrix.smul_mul]
    exact Submodule.smul_mem _ a h

/-- **The push-forward of a generated state by the chart is generated**: for `φ` in the generated span of `A` from
the empty word to `Y`, `ι_Y φ` lies in the generated span of `B` from the empty word to the realized word. -/
theorem chart_mul_mem (real : T.Realizes) {Y : Word L} {φ : Mat A.dim .empty Y}
    (hφ : φ ∈ A.homSpan .empty Y) : T.chart Y * φ ∈ B.homSpan .empty (T.realize Y) := by
  have h := T.chart_conj_mem real hφ
  have e : T.chart Y * φ * (T.chart (.empty : Word L))ᴴ = T.chart Y * φ := by
    ext i j
    change ∑ k : Unit, (T.chart Y * φ) i k * star ((1 : Matrix Unit Unit ℂ) j k) = (T.chart Y * φ) i j
    obtain ⟨⟩ := (j : Unit)
    simp
  rwa [e] at h

end TypedRealization

namespace BankLetters

variable {q : ℕ} {P : Presentation q q} {R : ResiduePalette P} {L : Type} {A : Alphabet L} (B : BankLetters A R)

/-- **Placed bank members carry generated states into the typed alphabet**: the state version of
`chart_conj_mem_typed`. -/
theorem chart_mul_mem_typed
    (mem : ∀ {X Y : Word L} (g : A.Gen X Y), A.read g ∈
      R.currentCodeMapBank (shores (B.realization.realize X)) (shores (B.realization.realize Y))
        (currents (B.realization.realize X)) (currents (B.realization.realize Y))
        (B.tupleChart X) (B.tupleChart Y))
    {Y : Word L} {φ : Mat A.dim .empty Y} (hφ : φ ∈ A.homSpan .empty Y) :
    B.realization.chart Y * φ ∈
      (typedAlphabet R P.field.complexEmbedding).homSpan .empty (B.realization.realize Y) :=
  B.realization.chart_mul_mem (B.realizes_of_bank mem) hφ

end BankLetters

end SymPlGH.Evaluation.Odd
