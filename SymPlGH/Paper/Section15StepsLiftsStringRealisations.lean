module

public import SymPlGH.Paper.Section15StepsLiftsStringReadoutUnit
public import SymPlGH.Paper.Section15StepsLiftsLetterPaddings
public import SymPlGH.Paper.Section15StepsLiftsLiftUnitObject

/-!
# Section 15.11, Lemma 15.46 ((10b) Realisations), for strings

At a place, with the charts of the charged supports, the readouts of the strings built letter by letter
(`stringJ`, with the scale `λ₀ = |S| |T| / q`) give realisations of the lifts of every string of fine classes,
with `ν_W` the product of the scales `k λ₀` of its letters, which carry the lift of the vector `𝟙` to the product
of the realised units; and they multiply under juxtaposition on the encodings of the lifts.

* `strConcatTo_range_realisable`: `ε (E₁ ⊗ E₂) ε^*` is realisable.
* `cutStringThrough_dual`: a dual letter passes as the letter.
* `letter_isRealisation`: the string of one letter.
* `string_realisation_unit`: the realisations carry the lifted unit.
* `string_isRealisation`, `stringReadout_holds`.
* `realisation_string_statement`, `realisation_string_holds` (Lemma 15.46, strings).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option synthInstance.maxSize 512

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd SymPlGH.TwoSorted
  SymPlGH.Evaluation.Odd.Fine
open scoped Matrix Kronecker ComplexOrder

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

open WordChart SymPlGH.Evaluation.Odd.Record

section Succ

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] (M : pair.ShoreMatrices C finite S.charts)
  {hl : (FramedCyclicPresentation.localPalette D period).leftOrder ∣ M.X.palette.leftOrder}
  {hr : (FramedCyclicPresentation.localPalette D period).rightOrder ∣ M.X.palette.rightOrder}
  (xfer : FineToLocal D period M.X hl hr)
  (roots : ∀ n ≤ q, ∃ root : D.presentation.field.K,
    D.presentation.field.complexEmbedding root = balancedCopyScale n)
  (conj : D.presentation.field.K →+* D.presentation.field.K)
  (keep : ∀ a, D.presentation.field.complexEmbedding (conj a) = star (D.presentation.field.complexEmbedding a))
  (d : FineCodeData M.X S.charts.right S.charts.left)
  {N : ℕ} (sort : Fin (N + 1) → Bool)

local notation "G" => CodeFamily.Tup (shoreFamily M) sort
local notation "K" => shoreKindCharts M
local notation "LC" => KindCharts.listChart (shoreKindCharts M) sort
local notation "Ls" => KindCharts.legString (shoreKindCharts M)

include conj keep in
/-- **`ε (E₁ ⊗ E₂) ε^*` is realisable** when `E₁`, `E₂` are, the concatenations being realisable. -/
theorem strConcatTo_range_realisable (hconc : ConcatsRealisable (M := M) (sort := sort)) (S₁ S₂ S₁₂ : List Bool)
    (h : S₁ ++ S₂ = S₁₂) (E₁ : Matrix (G × strType q S₁) (G × strType q S₁) ℂ)
    (E₂ : Matrix (G × strType q S₂) (G × strType q S₂) ℂ) (h₁ : (K).Realisable sort S₁ S₁ E₁)
    (h₂ : (K).Realisable sort S₂ S₂ E₂) :
    (K).Realisable sort S₁₂ S₁₂
      (strConcatTo (K) sort S₁ S₂ S₁₂ h * (E₁ ⊗ₖ E₂) * (strConcatTo (K) sort S₁ S₂ S₁₂ h)ᴴ) := by
  subst h
  have hε := hconc S₁ S₂
  have hεa := hε.adjoint C conj keep
  have hm := Realisable.tensor h₁ h₂
  exact ((hεa.comp hm).comp hε).of_eq (by simp only [Matrix.mul_assoc])

variable {M d sort}

/-- **A dual letter passes the padded strings as the letter**: its passage is the mate of the passage of the
letter, which is the passage itself, the blocks being self-adjoint. -/
theorem cutStringThrough_dual {pc : G → ℂ}
    {FP : ∀ T : List Bool, FinePasses (shoreKindCharts M) sort (shoreFineWires M d) pc (padded T)} (b : Bool)
    (T : List Bool) :
    cutStringThrough (M := M) (d := d) (sort := sort) (pc := pc) (FP := FP) T [(b, true)] =
      cutStringThrough (M := M) (d := d) (sort := sort) (pc := pc) (FP := FP) T [(b, false)] := by
  have e : letterPass d (paddedFinePass M d sort pc FP T) (b, true) =
      letterPass d (paddedFinePass M d sort pc FP T) (b, false) := by
    unfold letterPass
    simp only [ite_true, Bool.false_eq_true, ite_false]
    exact letterPassDual_eq_self fun a a' => finePassOf_blocks_herm M d sort pc (FP T) b a a'
  unfold cutStringThrough stringThrough stringPass
  rw [e]
  rfl

/-- The scale of a string of one letter. -/
theorem stringNu_single (lam : ℝ) (l : FineLetter) :
    stringNu (pair := pair) lam [l] = ((fineSize pair l.1 : ℕ) : ℝ) * lam := by
  simp [stringNu]

include M in
/-- The size of a fine class is positive. -/
theorem fineSize_pos (b : Bool) : 0 < fineSize pair b := by
  obtain ⟨⟨x, hx⟩⟩ := M.nonemptyS
  obtain ⟨⟨y, hy⟩⟩ := M.nonemptyT
  cases b
  · exact Nat.div_pos (by simpa using Finset.card_le_univ pair.rightSupport) (Finset.card_pos.mpr ⟨x, hx⟩)
  · exact Nat.div_pos (by simpa using Finset.card_le_univ pair.leftSupport) (Finset.card_pos.mpr ⟨y, hy⟩)

/-- **The cap of the leg at a place**: `ev ev^* = λ₀`, `λ₀ = |S| |T| / q > 0`. -/
theorem place_legCap_gram {pc : G → ℂ} (hpc : IsPlace M sort pc) :
    legCap (shoreKindCharts M) sort pc * (legCap (shoreKindCharts M) sort pc)ᴴ =
        (((pair.rightSupport.card : ℝ) * pair.leftSupport.card * (q : ℝ)⁻¹ : ℝ) : ℂ) • 1 ∧
      0 < (pair.rightSupport.card : ℝ) * pair.leftSupport.card * (q : ℝ)⁻¹ := by
  obtain ⟨lnum, rnum, hl', hr', a, b, ha, hb, hpe⟩ := hpc
  have hgram := legCap_gram_shore M sort lnum rnum hl' hr' a b ha hb
  rw [← hpe] at hgram
  exact hgram

include xfer roots conj keep in
/-- **Lemma 15.46 for the string of one letter**: `ρ = J_{[l]} A` is a realisation of every lift of `[l]` with
`ν = k λ₀`. -/
theorem letter_isRealisation (positive : 0 < q) {pc : G → ℂ} (hpc : IsPlace M sort pc)
    {FPc : ∀ T : List Bool, FinePasses (shoreKindCharts M) sort (shoreFineWires M d) pc T}
    (hSH : letI : Nonempty pair.rightSupport := M.nonemptyS; Corner.FinePassesSeedHost M d sort pc FPc)
    (l : FineLetter)
    (Y : LiftedString (M := M) (d := d) (sort := sort) (pc := pc) (FP := fun T => FPc (padded T)) [l]) :
    IsRealisation Y (wordLen [l]) (letterString M d sort pc l * liftEncoding Y)
      (stringNu (pair := pair) ((pair.rightSupport.card : ℝ) * pair.leftSupport.card * (q : ℝ)⁻¹) [l]) := by
  obtain ⟨hgram0, hlam0⟩ := place_legCap_gram hpc
  have hk := fineSize_pos (M := M) l.1
  have hk' : (0 : ℝ) < ((fineSize pair l.1 : ℕ) : ℝ) := by exact_mod_cast hk
  rw [stringNu_single]
  refine ⟨mul_pos hk' hlam0, letterString_gram FPc hSH M.hadamard positive hpc l Y,
    fun η => ⟨letterString_adjLeft l Y hpc Y.Λ.morita η, letterString_adjRight l Y hpc η⟩, ?_⟩
  obtain ⟨b, dual⟩ := l
  cases dual
  · exact letter_rangeProj_realisable M xfer roots conj keep d sort positive hpc b Y (fineSize pair b) (fineSize_pos (M := M) b)
  · obtain ⟨hP, hPh, hQ, lam, hlam, hgram, hlamK⟩ := place_leg_facts M sort hpc
    obtain ⟨hν, hνK⟩ := letterNu_field M (fineSize pair b) (fineSize_pos (M := M) b)
    have h0 := (cutStringThrough_single_realisable M xfer roots conj keep d sort positive hpc
      (FP := fun T => FPc (padded T)) b []).of_eq (cutStringThrough_dual b []).symm
    exact rangeProj_realisable M xfer conj keep sort (unitRealisable_kinds M xfer roots sort)
      (concatsRealisable_kinds M xfer roots conj keep sort positive) positive (letter_wire M xfer (d := d) b) Y 1
      (letterString M d sort pc (b, false)) (letterString_realisable M xfer roots conj keep d sort positive hpc b)
      (legHs_realisable M xfer roots conj keep sort positive hpc) (legMs_realisable M xfer roots conj keep sort positive hpc)
      h0 lam hlam hgram hP hQ _ hν hνK hlamK

variable (M d sort) in
/-- **The readouts of the strings at a place**, with the scale `λ₀ = |S| |T| / q`. -/
abbrev placeReadout (pc : G → ℂ) (FPc : ∀ T : List Bool, FinePasses (shoreKindCharts M) sort (shoreFineWires M d) pc T) :
    Readout M d sort :=
  stringJ M d sort pc (fun T => FPc (padded T)) ((((pair.rightSupport.card : ℝ) * pair.leftSupport.card *
    (q : ℝ)⁻¹ : ℝ)) : ℂ)

variable (pair) in
/-- **The scales of the strings at a place**: the products of the scales `k λ₀` of the letters. -/
abbrev placeScale : List FineLetter → ℝ :=
  stringNu (pair := pair) ((pair.rightSupport.card : ℝ) * pair.leftSupport.card * (q : ℝ)⁻¹)

include xfer roots conj keep in
/-- **Lemma 15.46, the realisations of the strings**: for every string `W` and every lift of `W` at the place,
`ρ_W = J_W A_W` is a realisation with `ν_W` the product of the scales of the letters, which carries the lift of
the vector `𝟙` to the product of the realised units. -/
theorem string_isRealisation (positive : 0 < q) {pc : G → ℂ} (hpc : IsPlace M sort pc)
    {FPc : ∀ T : List Bool, FinePasses (shoreKindCharts M) sort (shoreFineWires M d) pc T}
    (hSH : letI : Nonempty pair.rightSupport := M.nonemptyS; Corner.FinePassesSeedHost M d sort pc FPc)
    (hex : ∀ L, Nonempty (LiftedString (M := M) (d := d) (sort := sort) (pc := pc) (FP := fun T => FPc (padded T)) L))
    (hnil : ∀ Y : LiftedString (M := M) (d := d) (sort := sort) (pc := pc) (FP := fun T => FPc (padded T)) [],
      (capRow M d sort pc ((((pair.rightSupport.card : ℝ) * pair.leftSupport.card * (q : ℝ)⁻¹ : ℝ)) : ℂ) *
          liftEncoding Y)ᴴ *
        (capRow M d sort pc ((((pair.rightSupport.card : ℝ) * pair.leftSupport.card * (q : ℝ)⁻¹ : ℝ)) : ℂ) *
          liftEncoding Y) = 1 ∧
      (shoreKindCharts M).Realisable sort [] []
        ((capRow M d sort pc ((((pair.rightSupport.card : ℝ) * pair.leftSupport.card * (q : ℝ)⁻¹ : ℝ)) : ℂ) *
            liftEncoding Y) *
          (capRow M d sort pc ((((pair.rightSupport.card : ℝ) * pair.leftSupport.card * (q : ℝ)⁻¹ : ℝ)) : ℂ) *
            liftEncoding Y)ᴴ) ∧
      ∀ u, IsLiftedVector Y (fun _ => 1) u →
        (capRow M d sort pc ((((pair.rightSupport.card : ℝ) * pair.leftSupport.card * (q : ℝ)⁻¹ : ℝ)) : ℂ) *
          liftEncoding Y) * u = realUnitPow M sort pc 0) :
    ∀ (L : List FineLetter) (Yw : LiftedString (M := M) (d := d) (sort := sort) (pc := pc)
      (FP := fun T => FPc (padded T)) L),
      IsRealisation Yw (wordLen L) (realOfString (placeReadout M d sort pc FPc) Yw) (placeScale pair L) ∧
      ∀ u, IsLiftedVector Yw (fun _ => 1) u →
        ∃ c : ℝ, 0 < c ∧ realOfString (placeReadout M d sort pc FPc) Yw * u = (c : ℂ) • realUnitPow M sort pc (wordLen L)
  | [], Yw => by
    obtain ⟨hg, hre, hu⟩ := hnil Yw
    have hν : placeScale pair [] = 1 := by simp [placeScale, stringNu]
    rw [hν]
    refine ⟨⟨one_pos, by rw [Complex.ofReal_one, one_smul]; exact hg,
      fun η => capRow_realisation_actions hpc _ Yw η, by rw [Complex.ofReal_one, inv_one, one_smul]; exact hre⟩,
      fun u hu' => ⟨1, one_pos, by rw [Complex.ofReal_one, one_smul]; exact hu u hu'⟩⟩
  | [l], Yw => by
    obtain ⟨-, -, -, -, hPh, hP⟩ := isPlace_letterFacts M sort pc hpc
    refine ⟨letter_isRealisation xfer roots conj keep positive hpc hSH l Yw, fun u hu => ⟨1, one_pos, ?_⟩⟩
    exact letterString_unit l Yw M.hadamard positive hpc Yw.Λ.morita u hu
  | l :: l' :: L, Yw => by
    obtain ⟨hgram, hlam0⟩ := place_legCap_gram hpc
    have hlam : ((((pair.rightSupport.card : ℝ) * pair.leftSupport.card * (q : ℝ)⁻¹ : ℝ)) : ℂ) ≠ 0 := by
      exact_mod_cast hlam0.ne'
    obtain ⟨Yl⟩ := hex [l]
    obtain ⟨YW⟩ := hex (l' :: L)
    obtain ⟨U, hU⟩ := rule_L2_product_string hpc [l] (l' :: L) Yl YW Yw
    have h₁ : IsRealisation Yl (wordLen [l]) (placeReadout M d sort pc FPc [l] * liftEncoding Yl)
        (placeScale pair [l]) := letter_isRealisation xfer roots conj keep positive hpc hSH l Yl
    have h₂ : IsRealisation YW (wordLen (l' :: L)) (placeReadout M d sort pc FPc (l' :: L) * liftEncoding YW)
        (placeScale pair (l' :: L)) := (string_isRealisation positive hpc hSH hex hnil (l' :: L) YW).1
    have hρ := stringJ_encoding_append hpc hgram hlam hex [l] (l' :: L) Yl YW Yw U hU
    have hν : placeScale pair (l :: l' :: L) = placeScale pair [l] * placeScale pair (l' :: L) :=
      stringNu_append _ [l] (l' :: L)
    have hR : IsRealisation Yw (wordLen (l :: l' :: L)) (realOfString (placeReadout M d sort pc FPc) Yw)
        (placeScale pair (l :: l' :: L)) := by
      unfold realOfString
      erw [hρ]
      rw [hν]
      refine ⟨mul_pos h₁.1 h₂.1, realisation_product_gram _ _ _ hU _ _ h₁.2.1 h₂.2.1 (fun η => (h₁.2.2.1 η).2)
        (fun η => (h₂.2.2.1 η).1), fun η => realisation_product_actions _ _ _ hU (fun η => (h₁.2.2.1 η).1)
          (fun η => (h₂.2.2.1 η).2) η, ?_⟩
      rw [realisation_product_range _ (placeReadout M d sort pc FPc [l] * liftEncoding Yl)
        (placeReadout M d sort pc FPc (l' :: L) * liftEncoding YW) hU _ _ (fun η => (h₁.2.2.1 η).2)
        (fun η => (h₂.2.2.1 η).1)]
      exact strConcatTo_range_realisable M conj keep sort (concatsRealisable_kinds M xfer roots conj keep sort positive)
        _ _ _ _ _ _ h₁.2.2.2 h₂.2.2.2
    refine ⟨hR, fun u hu => ⟨1, one_pos, ?_⟩⟩
    rw [Complex.ofReal_one, one_smul]
    exact stringJ_realisation_unit hpc M.hadamard positive _ l (l' :: L) Yw (fun η => (hR.2.2.1 η).1) u hu

include xfer roots conj keep in
/-- **The readouts of the strings at a place form a family of readouts** (`StringReadout`): realisations of the
lifts of the strings carrying the lifted unit, multiplicative under juxtaposition. -/
theorem stringReadout_holds (positive : 0 < q) {pc : G → ℂ} (hpc : IsPlace M sort pc)
    {FPc : ∀ T : List Bool, FinePasses (shoreKindCharts M) sort (shoreFineWires M d) pc T}
    (hSH : letI : Nonempty pair.rightSupport := M.nonemptyS; Corner.FinePassesSeedHost M d sort pc FPc)
    (hex : ∀ L, Nonempty (LiftedString (M := M) (d := d) (sort := sort) (pc := pc) (FP := fun T => FPc (padded T)) L))
    (hnil : ∀ Y : LiftedString (M := M) (d := d) (sort := sort) (pc := pc) (FP := fun T => FPc (padded T)) [],
      (capRow M d sort pc ((((pair.rightSupport.card : ℝ) * pair.leftSupport.card * (q : ℝ)⁻¹ : ℝ)) : ℂ) *
          liftEncoding Y)ᴴ *
        (capRow M d sort pc ((((pair.rightSupport.card : ℝ) * pair.leftSupport.card * (q : ℝ)⁻¹ : ℝ)) : ℂ) *
          liftEncoding Y) = 1 ∧
      (shoreKindCharts M).Realisable sort [] []
        ((capRow M d sort pc ((((pair.rightSupport.card : ℝ) * pair.leftSupport.card * (q : ℝ)⁻¹ : ℝ)) : ℂ) *
            liftEncoding Y) *
          (capRow M d sort pc ((((pair.rightSupport.card : ℝ) * pair.leftSupport.card * (q : ℝ)⁻¹ : ℝ)) : ℂ) *
            liftEncoding Y)ᴴ) ∧
      ∀ u, IsLiftedVector Y (fun _ => 1) u →
        (capRow M d sort pc ((((pair.rightSupport.card : ℝ) * pair.leftSupport.card * (q : ℝ)⁻¹ : ℝ)) : ℂ) *
          liftEncoding Y) * u = realUnitPow M sort pc 0) :
    StringReadout FPc (placeReadout M d sort pc FPc) (placeScale pair) := by
  obtain ⟨hgram, hlam0⟩ := place_legCap_gram hpc
  have hlam : ((((pair.rightSupport.card : ℝ) * pair.leftSupport.card * (q : ℝ)⁻¹ : ℝ)) : ℂ) ≠ 0 := by
    exact_mod_cast hlam0.ne'
  exact ⟨⟨string_isRealisation xfer roots conj keep positive hpc hSH hex hnil,
    fun L₁ L₂ => ⟨stringNu_append _ L₁ L₂, fun Y₁₂ => stringJ_juxt_encoding hpc hgram hlam hex L₁ L₂ Y₁₂⟩⟩,
    fun b => ⟨rfl, rfl⟩⟩

end Succ

section Statement

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] (M : pair.ShoreMatrices C finite S.charts)
  {hl : (FramedCyclicPresentation.localPalette D period).leftOrder ∣ M.X.palette.leftOrder}
  {hr : (FramedCyclicPresentation.localPalette D period).rightOrder ∣ M.X.palette.rightOrder}
  (xfer : FineToLocal D period M.X hl hr)
  (roots : ∀ n ≤ q, ∃ root : D.presentation.field.K,
    D.presentation.field.complexEmbedding root = balancedCopyScale n)
  (conj : D.presentation.field.K →+* D.presentation.field.K)
  (keep : ∀ a, D.presentation.field.complexEmbedding (conj a) = star (D.presentation.field.complexEmbedding a))
  (d : FineCodeData M.X S.charts.right S.charts.left)
  {N : ℕ} (sort : Fin N → Bool) (pc : CodeFamily.Tup (shoreFamily M) sort → ℂ)
  (FPc : ∀ T : List Bool, FinePasses (shoreKindCharts M) sort (shoreFineWires M d) pc T)

/-- **Lemma 15.46 ((10b) Realisations), for strings**: at a place, for the passages of Lemma 15.39 with their
seeds and the passage of the host, the lifts of the strings of copies of `F_L`, `F_R` and their duals have
realisations read out of the strings, multiplicative under juxtaposition, which carry the lift of the vector
`𝟙` on every letter to a positive multiple of the product of the realised units `𝗎_c` (15.realunit). -/
def realisation_string_statement : Prop :=
  IsPlace M sort pc → FinePasses39 M d sort pc FPc →
    (letI : Nonempty pair.rightSupport := M.nonemptyS; Corner.FinePassesSeedHost M d sort pc FPc) →
    ∃ (J : Readout M d sort) (ν : List FineLetter → ℝ), StringReadout FPc J ν

include xfer roots conj keep in
/-- **Lemma 15.46 for strings, from the lifts of the strings**: at a place, when every string has a lift, the
readouts `placeReadout` with the scales `placeScale` form a family of readouts. -/
theorem realisation_string_of_lifts
    (hex : ∀ L, Nonempty (LiftedString (M := M) (d := d) (sort := sort) (pc := pc) (FP := fun T => FPc (padded T)) L)) :
    realisation_string_statement M d sort pc FPc := by
  intro hpc h39 hSH
  cases N with
  | zero =>
    obtain ⟨lnum, -⟩ := hpc
    exact lnum.elim0
  | succ n =>
    obtain ⟨⟨x, -⟩⟩ := M.nonemptyS
    have positive : 0 < q := Fin.pos x
    obtain ⟨hgram, hlam0⟩ := place_legCap_gram hpc
    have hlam : ((((pair.rightSupport.card : ℝ) * pair.leftSupport.card * (q : ℝ)⁻¹ : ℝ)) : ℂ) ≠ 0 := by
      exact_mod_cast hlam0.ne'
    exact ⟨placeReadout M d sort pc FPc, placeScale pair,
      stringReadout_holds xfer roots conj keep positive hpc hSH hex
        (fun Y => capRow_realisation_nil xfer positive hpc hgram hlam Y)⟩

end Statement

end SymPlGH.Paper.Section15Steps
