module

public import SymPlGH.Paper.Section15StepsLiftsPassagesConcrete
public import SymPlGH.Paper.Section15StepsLiftsPassingRealisable
public import SymPlGH.Paper.Section15StepsLiftsLetterReadoutPlace
public import SymPlGH.Paper.Section15StepsLiftsRealisationsRealisableRange

/-!
# Section 15.11, Lemma 15.47 ((10c)): `c_{X,Y}` is realisable, at every list of numbers of both kinds

* `concat_one_realisable_sort`, `concat_realisable_one_sort`: `ε (1 ⊗ f) ε^*` and `ε (f ⊗ 1) ε^*` are realisable for a
  realisable `f`, at every list of numbers.
* `liftCross_realisable_sort`: the passage `c_{X,Y}`, read through the realisations of the two lifts, is realisable when
  the passages of the first lift read through its realisation are.
* `Corner.bothSides_realisations_realisable_sort`: **Lemma 15.46, the realisations are realisable**, at every place.
* `Corner.bothSides_liftCross_full`: **Lemma 15.47** in full.
* `Corner.bothSides_liftCross_realisable`: **Lemma 15.47, realisability**, at the passages of Lemma 15.39 with the
  realisations read out of the strings by the readouts at the places.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 1024

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily
  SymPlGH.Evaluation.Odd SymPlGH.TwoSorted SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Typed
  SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Fine WordChart
open scoped Matrix Kronecker ComplexOrder

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (M : pair.ShoreMatrices C finite S.charts)
  {hl : (FramedCyclicPresentation.localPalette D period).leftOrder ∣ M.X.palette.leftOrder}
  {hr : (FramedCyclicPresentation.localPalette D period).rightOrder ∣ M.X.palette.rightOrder}
  (lxfer : LocalToFine D period M.X hl hr) (xfer : FineToLocal D period M.X hl hr)
  (roots : ∀ n ≤ q, ∃ root : D.presentation.field.K,
    D.presentation.field.complexEmbedding root = balancedCopyScale n)
  (conj : D.presentation.field.K →+* D.presentation.field.K)
  (keep : ∀ a, D.presentation.field.complexEmbedding (conj a) = star (D.presentation.field.complexEmbedding a))
  (positive : 0 < q) (d : FineCodeData M.X S.charts.right S.charts.left)
  {N : ℕ} (sort : Fin (N + 1) → Bool)

local notation "G" => CodeFamily.Tup (shoreFamily M) sort
local notation "K" => shoreKindCharts M

include xfer roots conj keep positive in
/-- **A realisable map on the second string, inside the concatenation**: `ε (1 ⊗ f) ε^*` is realisable, at every list
of numbers. -/
theorem concat_one_realisable_sort (T T' : List Bool) (f : Matrix (G × strType q T') (G × strType q T') ℂ)
    (hf : (K).Realisable sort T' T' f) :
    (K).Realisable sort (T ++ T') (T ++ T')
      (strConcat (K) sort T T' * ((1 : Matrix (G × strType q T) (G × strType q T) ℂ) ⊗ₖ f) *
        (strConcat (K) sort T T')ᴴ) := by
  have hε := concatsRealisable_kinds M xfer roots conj keep sort positive T T'
  have hεa := hε.adjoint C conj keep
  have hm := (Realisable.tensor_one (listChart_wire (M := M) xfer positive sort)
    (legString_wire (M := M) C positive T)).tensor hf
  exact ((hεa.comp hm).comp hε).of_eq (by simp only [Matrix.mul_assoc])

include xfer roots conj keep positive in
/-- **A realisable map on the first string, inside the concatenation**: `ε (f ⊗ 1) ε^*` is realisable, at every list
of numbers. -/
theorem concat_realisable_one_sort (T T' : List Bool) (f : Matrix (G × strType q T) (G × strType q T) ℂ)
    (hf : (K).Realisable sort T T f) :
    (K).Realisable sort (T ++ T') (T ++ T')
      (strConcat (K) sort T T' * (f ⊗ₖ (1 : Matrix (G × strType q T') (G × strType q T') ℂ)) *
        (strConcat (K) sort T T')ᴴ) := by
  have hε := concatsRealisable_kinds M xfer roots conj keep sort positive T T'
  have hεa := hε.adjoint C conj keep
  have hm := hf.tensor (Realisable.tensor_one (listChart_wire (M := M) xfer positive sort)
    (legString_wire (M := M) C positive T'))
  exact ((hεa.comp hm).comp hε).of_eq (by simp only [Matrix.mul_assoc])

include xfer roots conj keep positive in
/-- **Lemma 15.47, realisability, at every list of numbers**: read through the realisations of the two lifts, the
passage of one lift through another is realisable, when the passages of the first lift read through its realisation
are. -/
theorem liftCross_realisable_sort {pc pc' : G → ℂ} {Xo Yo : Type} [Fintype Xo] [DecidableEq Xo]
    [Fintype Yo] [DecidableEq Yo]
    {cX : ∀ T : List Bool, Matrix ((G × strType q (padded T)) × Xo) (Xo × (G × strType q (padded T))) ℂ}
    {cY : ∀ T : List Bool, Matrix ((G × strType q (padded T)) × Yo) (Yo × (G × strType q (padded T))) ℂ}
    (Y₁ : PlaceLift (M := M) (sort := sort) (pc := pc) Xo cX)
    (Y₂ : PlaceLift (M := M) (sort := sort) (pc := pc') Yo cY)
    (n : ℕ) (ρ : Matrix (G × strType q (realPow n)) Y₂.Λ.L ℂ) (ν : ℝ)
    (n₁ : ℕ) (ρ₁ : Matrix (G × strType q (realPow n₁)) Y₁.Λ.L ℂ) (ν₁ : ℝ)
    (h₂ : IsRealisation Y₂ n ρ ν) (h₁ : IsRealisation Y₁ n₁ ρ₁ ν₁) (hp : PassagesRealised Y₁ n₁ ρ₁ ν₁) :
    (K).Realisable sort (realPow n₁ ++ realPow n) (realPow n ++ realPow n₁)
      (liftCrossRealised Y₁ Y₂ n ρ ν n₁ ρ₁ ν₁) := by
  rw [liftCrossRealised_eq Y₁ Y₂ n ρ ν n₁ ρ₁ ν₁ h₂ h₁]
  have hX1 := concat_realisable_one_sort M xfer roots conj keep positive sort (realPow n) (realPow n₁) _ h₂.2.2.2
  have hX2 := hp (realPow n)
  have hX3 := concat_one_realisable_sort M xfer roots conj keep positive sort (realPow n₁) (realPow n) _ h₂.2.2.2
  exact ((hX3.comp hX2).comp hX1).of_eq (by simp only [Matrix.mul_assoc])

namespace Corner

variable {sort}

include lxfer in
/-- **Lemma 15.47 ((10c)), realisability**, at the passages of Lemma 15.39: for objects `X`, `Y` of grade zero lifted at
places `c` and `c'`, with the realisations `ρ_X`, `ρ_Y` read out of their strings by the readouts at the places, the
passage `c_{X,Y}` read through the two realisations is realisable. -/
theorem bothSides_liftCross_realisable {pc pc' : (shoreFamily M).Tup sort → ℂ} (hpc : IsPlace M sort pc)
    (hpc' : IsPlace M sort pc')
    {X : GradeZeroRange M d sort pc (fun T => bothSidesFP M xfer roots conj keep positive d sort hpc (padded T))}
    {X' : GradeZeroRange M d sort pc' (fun T => bothSidesFP M xfer roots conj keep positive d sort hpc' (padded T))}
    (Y₁ : Lifted X) (Y₂ : Lifted X') :
    (K).Realisable sort (realPow (wordLen X.word) ++ realPow (wordLen X'.word))
      (realPow (wordLen X'.word) ++ realPow (wordLen X.word))
      (liftCrossRealised Y₁ Y₂ (wordLen X'.word)
        (realOf (placeReadout M d sort pc' (bothSidesFP M xfer roots conj keep positive d sort hpc')) Y₂)
        (placeScale pair X'.word) (wordLen X.word)
        (realOf (placeReadout M d sort pc (bothSidesFP M xfer roots conj keep positive d sort hpc)) Y₁)
        (placeScale pair X.word)) := by
  have hR := bothSides_capConcat_rows M xfer roots conj keep positive
  have hC := bothSides_capConcat_cols M xfer roots conj keep positive
  have hex := bothSides_lifts_exist M xfer roots conj keep positive d hR hC hpc
  have hex' := bothSides_lifts_exist M xfer roots conj keep positive d hR hC hpc'
  obtain ⟨Yw⟩ := hex.2 X.word
  obtain ⟨Yw'⟩ := hex'.2 X'.word
  obtain ⟨il, hil⟩ := isLiftOf_incl_exists xfer conj keep hpc Y₁ Yw
  obtain ⟨il', hil'⟩ := isLiftOf_incl_exists xfer conj keep hpc' Y₂ Yw'
  have h₁ := ((bothSides_realisations M lxfer xfer roots conj keep positive d hpc).2.1 Y₁ Yw il hil).2.1.1
  have h₂ := ((bothSides_realisations M lxfer xfer roots conj keep positive d hpc').2.1 Y₂ Yw' il' hil').2.1.1
  exact liftCross_realisable_sort M xfer roots conj keep positive sort Y₁ Y₂ _ _ _ _ _ _ h₂ h₁
    (range_passagesRealised M xfer roots conj keep d sort positive hpc X Y₁)

/-- **Lemma 15.46 ((10b)), the realisations are realisable**, at the passages of Lemma 15.39 at every place `c` of a list
of numbers of both kinds: the readouts `J = placeReadout` with the scales `ν = placeScale` form a family of readouts of
the strings, each readout is realisable from `H ⊗ W ⊗ M` to `𝒩 ⊗ (Vᵛ V Vᵛ V)^n`, and the passages of the lift of every
string and of every object of grade zero, read through its realisation, are realisable. -/
theorem bothSides_realisations_realisable_sort {pc : (shoreFamily M).Tup sort → ℂ} (hpc : IsPlace M sort pc) :
    StringReadout (bothSidesFP M xfer roots conj keep positive d sort hpc)
        (placeReadout M d sort pc (bothSidesFP M xfer roots conj keep positive d sort hpc)) (placeScale pair) ∧
      (∀ L : List FineLetter,
        ((((K).listChart sort).tensor ((K).legString [false])).tensor
            ((stringWC M (d := d) L).tensor (((K).listChart sort).tensor ((K).legString [true])))).Realisable
          (((K).listChart sort).tensor ((K).legString (realPow (wordLen L))))
          (placeReadout M d sort pc (bothSidesFP M xfer roots conj keep positive d sort hpc) L)) ∧
      (∀ (L : List FineLetter) (Yw : LiftedString (M := M) (d := d) (sort := sort) (pc := pc)
          (FP := fun T => bothSidesFP M xfer roots conj keep positive d sort hpc (padded T)) L),
        PassagesRealised Yw (wordLen L)
          (realOfString (placeReadout M d sort pc (bothSidesFP M xfer roots conj keep positive d sort hpc)) Yw)
          (placeScale pair L)) ∧
      ∀ (X : GradeZeroRange M d sort pc (fun T => bothSidesFP M xfer roots conj keep positive d sort hpc (padded T)))
        (Y : Lifted X), PassagesRealised Y (wordLen X.word)
          (realOf (placeReadout M d sort pc (bothSidesFP M xfer roots conj keep positive d sort hpc)) Y)
          (placeScale pair X.word) := by
  have hR := bothSides_capConcat_rows M xfer roots conj keep positive
  have hC := bothSides_capConcat_cols M xfer roots conj keep positive
  have hex := bothSides_lifts_exist M xfer roots conj keep positive d hR hC hpc
  obtain ⟨-, hlam0⟩ := place_legCap_gram hpc
  have hl0 : ((((pair.rightSupport.card : ℝ) * pair.leftSupport.card * (q : ℝ)⁻¹ : ℝ)) : ℂ) ≠ 0 := by
    exact_mod_cast hlam0.ne'
  have hl0K : ∃ t : D.presentation.field.K, D.presentation.field.complexEmbedding t =
      ((((pair.rightSupport.card : ℝ) * pair.leftSupport.card * (q : ℝ)⁻¹ : ℝ)) : ℂ) :=
    ⟨(pair.rightSupport.card : D.presentation.field.K) * pair.leftSupport.card * (q : D.presentation.field.K)⁻¹, by
      rw [map_mul, map_mul, map_inv₀, map_natCast, map_natCast, map_natCast]; push_cast; rfl⟩
  exact ⟨bothSides_stringReadout M xfer roots conj keep positive d hpc hex.2,
    fun L => stringJ_realisable M xfer roots conj keep d sort positive hpc _ _ hl0 hl0K L,
    fun L Yw => string_passagesRealised M xfer roots conj keep d sort positive hpc L Yw,
    fun X Y => range_passagesRealised M xfer roots conj keep d sort positive hpc X Y⟩

include lxfer in
/-- **Lemma 15.47 ((10c) The passage of one lift through another), in full**, at the passages of Lemma 15.39: for
objects `X`, `Y` of grade zero lifted at places `c` and `c'`, with the realisations read out of their strings by the
readouts at the places, the realisation of `Y` carries its lifted unit to a positive multiple of the realised units,
and `c_{X,Y}` is a unitary from `X^♮ ⊗_𝒩 Y^♮` onto `Y^♮ ⊗_𝒩 X^♮`, realisable (read through the two realisations), that
commutes with the two actions and carries both lifted units across. -/
theorem bothSides_liftCross_full {pc pc' : (shoreFamily M).Tup sort → ℂ} (hpc : IsPlace M sort pc)
    (hpc' : IsPlace M sort pc')
    {X : GradeZeroRange M d sort pc (fun T => bothSidesFP M xfer roots conj keep positive d sort hpc (padded T))}
    {X' : GradeZeroRange M d sort pc' (fun T => bothSidesFP M xfer roots conj keep positive d sort hpc' (padded T))}
    (Y₁ : Lifted X) (Y₂ : Lifted X') :
    (IsUnitRealisation Y₂ (X'.inclᴴ *ᵥ fun _ => 1) (wordLen X'.word)
        (realOf (placeReadout M d sort pc' (bothSidesFP M xfer roots conj keep positive d sort hpc')) Y₂)
        (placeScale pair X'.word) ∧
      liftCross_statement Y₁ Y₂ (wordLen X'.word)
        (realOf (placeReadout M d sort pc' (bothSidesFP M xfer roots conj keep positive d sort hpc')) Y₂)
        (placeScale pair X'.word)) ∧
    (K).Realisable sort (realPow (wordLen X.word) ++ realPow (wordLen X'.word))
      (realPow (wordLen X'.word) ++ realPow (wordLen X.word))
      (liftCrossRealised Y₁ Y₂ (wordLen X'.word)
        (realOf (placeReadout M d sort pc' (bothSidesFP M xfer roots conj keep positive d sort hpc')) Y₂)
        (placeScale pair X'.word) (wordLen X.word)
        (realOf (placeReadout M d sort pc (bothSidesFP M xfer roots conj keep positive d sort hpc)) Y₁)
        (placeScale pair X.word)) :=
  ⟨bothSides_liftCross M lxfer xfer roots conj keep positive d hpc hpc' Y₁ Y₂,
    bothSides_liftCross_realisable M lxfer xfer roots conj keep positive d hpc hpc' Y₁ Y₂⟩

end Corner

end SymPlGH.Paper.Section15Steps
