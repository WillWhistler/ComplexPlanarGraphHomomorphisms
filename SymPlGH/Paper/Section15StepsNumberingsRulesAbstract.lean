module

public import SymPlGH.Paper.Section15StepsNumberingsRules
public import SymPlGH.Paper.Section15Lemma1572WholeListAssembly

/-!
# Lemma 15.60 and Lemma 15.72(iii): the projection rule for restrictions, with an abstract projection and a scale

A numbered map is the restriction `E = Q F` of a map `F` with lists, realisable up to a nonzero scale, that commutes
with the two actions and with the projection `Q` (Lemma 13.28; Lemma 15.60, proof). The proof of
(15.relrule) for such a restriction uses only two properties of `Q`: it commutes with the two actions, and its padding
commutes with the passage of the object of grade zero.

* `padStringMap_smul`: the padding is linear;
* `rule_L4_numberings_abstract`: **(15.relrule) for the restriction `F Q`**, for an abstract projection `Q` and `F`
  realisable up to a nonzero scale;
* `PlaceRangePassComm`, `PlacePassesCommute`: the padding of `Q` commutes with the passage of the object of a bundle
  renumbered at a place (at one place, and at every place);
* `placeLiftK_natural_restricted`, `thetaPass_natural_place_restricted`, `oldPlaceThetaPass_sum_natural_restricted`:
  **(L4) at a place, read on the bundle, for the restriction `Q F`**.

Paper: Lemma 15.60; Lemma 15.67 (the projection rule with the larger numbering); Lemma 15.72(iii);
Lemma 13.28.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd SymPlGH.TwoSorted
  SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Typed
open scoped Matrix Kronecker ComplexOrder

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

section Abstract

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] {M : pair.ShoreMatrices C finite S.charts}
  {hl : (FramedCyclicPresentation.localPalette D period).leftOrder ∣ M.X.palette.leftOrder}
  {hr : (FramedCyclicPresentation.localPalette D period).rightOrder ∣ M.X.palette.rightOrder}
  {n : ℕ} {sort : Fin (n + 2) → Bool} {pc : CodeFamily.Tup (shoreFamily M) sort → ℂ}
  {d : FineCodeData M.X S.charts.right S.charts.left}
  {FP : ∀ T : List Bool, FinePasses (shoreKindCharts M) sort (shoreFineWires M d) pc (padded T)}

local notation "G" => CodeFamily.Tup (shoreFamily M) sort
local notation "Ks" => shoreKindCharts M
local notation "Fo" => shoreFamily M

/-- **The padding is linear in the map**: `(c f)⁺ = c f⁺`. -/
theorem padStringMap_smul (T T' : List Bool) (c : ℂ) (f : Matrix (G × strType q T') (G × strType q T) ℂ) :
    padStringMap (K := Ks) (pc := pc) T T' (c • f) = c • padStringMap (K := Ks) (pc := pc) T T' f := by
  unfold padStringMap
  rw [Matrix.kronecker_smul, Matrix.smul_kronecker, Matrix.mul_smul, Matrix.smul_mul]

/-- **Lemma 15.60, (15.relrule) for a restriction, with an abstract projection** (the rule (L4) after restriction):
let `Q` be a map of `𝒩 ⊗ T` that commutes with the two actions and whose padding commutes with the passage
`R_{X,T⁺}` of the object of grade zero. For a map `F` of `𝒩 ⊗ T` commuting with the two actions, with `c F`
realisable for a scale `c ≠ 0`, whose restriction `E = F Q` is an idempotent, `R_{X,T} (1 ⊗ E) = (E ⊗ 1) R_{X,T}`. -/
theorem rule_L4_numberings_abstract (lxfer : LocalToFine D period M.X hl hr) (xfer : FineToLocal D period M.X hl hr)
    (roots : ∀ n ≤ q, ∃ root : D.presentation.field.K,
      D.presentation.field.complexEmbedding root = balancedCopyScale n)
    (conj : D.presentation.field.K →+* D.presentation.field.K)
    (keep : ∀ a, D.presentation.field.complexEmbedding (conj a) = star (D.presentation.field.complexEmbedding a))
    (positive : 0 < q) (hpc : IsPlace M sort pc) {X : GradeZeroRange M d sort pc FP} (Y : Lifted X) (T : List Bool)
    (Q : Matrix (G × strType q T) (G × strType q T) ℂ) (hQc : ActsCommute M sort T T Q)
    (hQp : X.pass T * ((1 : Matrix X.Xo X.Xo ℂ) ⊗ₖ padStringMap (K := Ks) (pc := pc) T T Q) =
      (padStringMap (K := Ks) (pc := pc) T T Q ⊗ₖ (1 : Matrix X.Xo X.Xo ℂ)) * X.pass T)
    (Fm : Matrix (G × strType q T) (G × strType q T) ℂ) (c : ℂ) (hc : c ≠ 0)
    (hFr : (shoreKindCharts M).Realisable sort T T (c • Fm)) (hFc : ActsCommute M sort T T Fm)
    (hEE : Fm * Q * (Fm * Q) = Fm * Q) :
    relRule Y T (Fm * Q) := by
  obtain ⟨hP, hQ, hM, hH, -⟩ := isPlace_legs hpc
  have hm : legSize M ≠ 0 := shore_size_ne_zero M
  have hFl : ∀ η, Fm * adjLeft Fo sort η = adjLeft Fo sort η * Fm := fun η => (hFc η).1
  have hFr' : ∀ η, Fm * adjRight Fo sort ((shoreKindCharts M).strCarrier T) η =
      adjRight Fo sort ((shoreKindCharts M).strCarrier T) η * Fm := fun η => (hFc η).2
  have hEl : ∀ η, Fm * Q * adjLeft Fo sort η = adjLeft Fo sort η * (Fm * Q) := fun η => by
    rw [Matrix.mul_assoc, (hQc η).1, ← Matrix.mul_assoc, hFl, Matrix.mul_assoc]
  have hEr : ∀ η, Fm * Q * adjRight Fo sort ((shoreKindCharts M).strCarrier T) η =
      adjRight Fo sort ((shoreKindCharts M).strCarrier T) η * (Fm * Q) := fun η => by
    rw [Matrix.mul_assoc, (hQc η).2, ← Matrix.mul_assoc, hFr', Matrix.mul_assoc]
  set J := padStringMap (K := Ks) (pc := pc) T T Q with hJ
  set Fp := padStringMap (K := Ks) (pc := pc) T T Fm with hFp
  set Dp := padStringMap (K := Ks) (pc := pc) T T (Fm * Q) with hDp
  have hDJ : Fp * J = Dp := padStringMap_mul T T T Fm Q (fun η => (hQc η).1) (fun η => (hQc η).2) hP hQ
  have hDD : Dp * Dp = Dp := by
    rw [hDp, padStringMap_mul T T T (Fm * Q) (Fm * Q) hEl hEr hP hQ, hEE]
  have hQD : returning Ks sort pc (padded T) * Dp = Dp := returning_padStringMap hpc T T _
  have hsq : X.pass T * ((1 : Matrix X.Xo X.Xo ℂ) ⊗ₖ Dp) = (Dp ⊗ₖ (1 : Matrix X.Xo X.Xo ℂ)) * X.pass T := by
    by_cases hD0 : Dp = 0
    · rw [hD0, Matrix.kronecker_zero, Matrix.zero_kronecker, Matrix.mul_zero, Matrix.zero_mul]
    · have hF0 : Fp ≠ 0 := fun h0 => hD0 (by rw [← hDJ, h0, Matrix.zero_mul])
      have hcF0 : padStringMap (K := Ks) (pc := pc) T T (c • Fm) ≠ 0 := by
        rw [padStringMap_smul]; exact smul_ne_zero hc hF0
      obtain ⟨U, hU⟩ := GradeZeroRange.pass_map_rule lxfer xfer roots conj keep positive hpc X T T _
        (padStringMap_realisable xfer roots conj keep positive hpc T T (c • Fm) hFr)
        (returning_padStringMap hpc T T (c • Fm)) (padStringMap_returning hpc T T (c • Fm)) hcF0
      rw [padStringMap_smul, ← hFp, Matrix.kronecker_smul, Matrix.smul_kronecker, Matrix.mul_smul,
        Matrix.smul_mul, Matrix.smul_mul] at hU
      have hU' := smul_right_injective _ hc hU
      have hsqU : X.pass T * ((1 : Matrix X.Xo X.Xo ℂ) ⊗ₖ Dp) =
          (Dp ⊗ₖ (1 : Matrix X.Xo X.Xo ℂ)) * X.pass T * (U ⊗ₖ (1 : Matrix (G × strType q (padded T)) _ ℂ)) := by
        have hUJ : (U ⊗ₖ (1 : Matrix (G × strType q (padded T)) _ ℂ)) * ((1 : Matrix X.Xo X.Xo ℂ) ⊗ₖ J) =
            ((1 : Matrix X.Xo X.Xo ℂ) ⊗ₖ J) * (U ⊗ₖ (1 : Matrix (G × strType q (padded T)) _ ℂ)) := by
          rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul,
            Matrix.mul_one, Matrix.one_mul]
        calc X.pass T * ((1 : Matrix X.Xo X.Xo ℂ) ⊗ₖ Dp)
            = X.pass T * ((1 : Matrix X.Xo X.Xo ℂ) ⊗ₖ Fp) * ((1 : Matrix X.Xo X.Xo ℂ) ⊗ₖ J) := by
              rw [Matrix.mul_assoc, oneKron_mul_oneKron_pad, hDJ]
          _ = (Fp ⊗ₖ (1 : Matrix X.Xo X.Xo ℂ)) * (X.pass T * ((1 : Matrix X.Xo X.Xo ℂ) ⊗ₖ J)) *
                (U ⊗ₖ (1 : Matrix (G × strType q (padded T)) _ ℂ)) := by
              rw [hU', Matrix.mul_assoc _ (U ⊗ₖ _), hUJ]; simp only [Matrix.mul_assoc]
          _ = _ := by
              rw [hQp, ← Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, hDJ, Matrix.one_mul]
      have hU1 := unit_of_idem_square (X.pass T) (returning Ks sort pc (padded T)) Dp U hDD hQD
        (GradeZeroRange.pass_unitary (GradeZeroRange.keepsAll xfer conj keep X) T).1 hD0 hsqU
      rw [hsqU, hU1, Matrix.one_kronecker_one, Matrix.mul_one]
  exact liftPassage_anchor_of_padded Y.Λ (legSize M) (legSize M) (mul_ne_zero hm hm) hM hH hP hQ T T
    (Y.isPass T) (Y.isPass T) (Fm * Q) hEl hEr hsq

end Abstract

open SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Structure
open SymPlGH.Evaluation.Odd.Opened
open SymPlGH.Evaluation.Odd.Codes (slotPoint)
open SymPlGH.Paper.Section15Steps.FrameChainRange (thetaPassOf adjoinedThetaPass)

section Bundle

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 1024

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (M : pair.ShoreMatrices C finite S.charts)
  {hl : (FramedCyclicPresentation.localPalette D period).leftOrder ∣ M.X.palette.leftOrder}
  {hr : (FramedCyclicPresentation.localPalette D period).rightOrder ∣ M.X.palette.rightOrder}
  (xfer : FineToLocal D period M.X hl hr)
  (roots : ∀ n ≤ q, ∃ root : D.presentation.field.K,
    D.presentation.field.complexEmbedding root = balancedCopyScale n)
  (conj : D.presentation.field.K →+* D.presentation.field.K)
  (keep : ∀ a, D.presentation.field.complexEmbedding (conj a) = star (D.presentation.field.complexEmbedding a))
  (positive : 0 < q) (d : FineCodeData M.X S.charts.right S.charts.left)
  {pc : (shoreFamily M).Tup bundleSort → ℂ} {hpc : IsPlace M bundleSort pc}
  (B : BundleData (M := M) (xfer := xfer) (roots := roots) (conj := conj) (keep := keep) (positive := positive)
    (d := d) hpc)

/-- **The padding of `Q` commutes with the passage of the object of the bundle renumbered at a place**: for the
renumbering `β` of the place, onto the sort `s`, with the further numbers `rest`, the object `X̲` of the bundle read
over the longer lists and renumbered satisfies `R_{X̲,T⁺} (1 ⊗ Q⁺) = (Q⁺ ⊗ 1) R_{X̲,T⁺}`. -/
def PlaceRangePassComm {n : ℕ} (s : Fin (n + 2) → Bool) (rest : Fin n → Bool)
    (β : Matrix ((shoreFamily M).Tup s) ((shoreFamily M).Tup (CodeFamily.appendSort rest bundleSort)) ℂ)
    (hpB : IsPlace M s (β *ᵥ (shoreFamily M).appendedConst rest bundleSort pc)) (T : List Bool)
    (Q : Matrix ((shoreFamily M).Tup s × strType q T) ((shoreFamily M).Tup s × strType q T) ℂ) : Prop :=
  let X := Corner.GradeZeroRange.renumber M xfer roots conj keep positive d
    (hpA := isPlace_appended M bundleSort rest hpc) (hpB := hpB)
    (GradeZeroRange.longer M d rest B.X (fun T => Corner.bothSidesFP (N := n + 1) M xfer roots conj
      keep positive d (CodeFamily.appendSort rest bundleSort) (isPlace_appended M bundleSort rest hpc) (padded T)))
  X.pass T * ((1 : Matrix X.Xo X.Xo ℂ) ⊗ₖ
      padStringMap (K := shoreKindCharts M) (pc := β *ᵥ (shoreFamily M).appendedConst rest bundleSort pc) T T Q) =
    (padStringMap (K := shoreKindCharts M) (pc := β *ᵥ (shoreFamily M).appendedConst rest bundleSort pc) T T Q ⊗ₖ
      (1 : Matrix X.Xo X.Xo ℂ)) * X.pass T

/-- `PlaceRangePassComm` at every renumbering of a place onto the sort `s`. -/
def PlacePassesCommute {n : ℕ} (s : Fin (n + 2) → Bool) (T : List Bool)
    (Q : Matrix ((shoreFamily M).Tup s × strType q T) ((shoreFamily M).Tup s × strType q T) ℂ) : Prop :=
  ∀ (rest : Fin n → Bool)
    (β : Matrix ((shoreFamily M).Tup s) ((shoreFamily M).Tup (CodeFamily.appendSort rest bundleSort)) ℂ)
    (hpB : IsPlace M s (β *ᵥ (shoreFamily M).appendedConst rest bundleSort pc)),
    PlaceRangePassComm M xfer roots conj keep positive d B s rest β hpB T Q

section Place

variable {k : ℕ} (sort : Fin (k + 1 + 2) → Bool) (rest : Fin (k + 1) → Bool)
  {β : Matrix ((shoreFamily M).Tup sort) ((shoreFamily M).Tup (CodeFamily.appendSort rest bundleSort)) ℂ}
  (hβ : ListIso β) (hn : ListPassNatural β)
  (hreal : ((shoreKindCharts M).listChart (CodeFamily.appendSort rest bundleSort)).Realisable
    ((shoreKindCharts M).listChart sort) β)
  (hrealH : ((shoreKindCharts M).listChart sort).Realisable
    ((shoreKindCharts M).listChart (CodeFamily.appendSort rest bundleSort)) βᴴ)
  (hpB : IsPlace M sort (β *ᵥ (shoreFamily M).appendedConst rest bundleSort pc))

/-- **(L4) at the place `c`, read on the bundle, for a restriction** (Lemma 15.67, Lemma 15.60): let `Q` commute
with the two actions of `𝒩`, with padding commuting with the passage of the renumbered object. For `E = Q F` an
idempotent, with `F` commuting with `Q` and the two actions and `c F` realisable for a scale `c ≠ 0`,
`K_c (1 ⊗ E) = (E ⊗ 1) K_c`. -/
theorem placeLiftK_natural_restricted (lxfer : LocalToFine D period M.X hl hr) (T : List Bool)
    (Q : Matrix ((shoreFamily M).Tup sort × strType q T) ((shoreFamily M).Tup sort × strType q T) ℂ)
    (hQc : ActsCommute M sort T T Q) (hQp : PlaceRangePassComm M xfer roots conj keep positive d B sort rest β hpB T Q)
    (E F : Matrix ((shoreFamily M).Tup sort × strType q T) ((shoreFamily M).Tup sort × strType q T) ℂ)
    (c : ℂ) (hc : c ≠ 0) (hFr : (shoreKindCharts M).Realisable sort T T (c • F)) (hFc : ActsCommute M sort T T F)
    (hFQ : F * Q = Q * F) (hQF : Q * F = E) (hEE : E * E = E) :
    placeLiftK M xfer roots conj keep positive d B sort rest hβ hn hreal hrealH hpB T *
        ((1 : Matrix B.L B.L ℂ) ⊗ₖ E) =
      (E ⊗ₖ (1 : Matrix B.L B.L ℂ)) * placeLiftK M xfer roots conj keep positive d B sort rest hβ hn hreal hrealH hpB T := by
  have h : relRule (placeLift M xfer roots conj keep positive d B sort rest hβ hn hreal hrealH hpB) T E := by
    rw [← hQF, ← hFQ]
    exact rule_L4_numberings_abstract lxfer xfer roots conj keep positive hpB
      (X := Corner.GradeZeroRange.renumber M xfer roots conj keep positive d
        (hpA := isPlace_appended M bundleSort rest hpc) (hpB := hpB)
        (GradeZeroRange.longer M d rest B.X (fun T => Corner.bothSidesFP (N := (k + 1) + (0 + 1)) M xfer roots conj
          keep positive d (CodeFamily.appendSort rest bundleSort) (isPlace_appended M bundleSort rest hpc) (padded T))))
      (placeLift M xfer roots conj keep positive d B sort rest hβ hn hreal hrealH hpB) T Q hQc hQp F c hc hFr hFc
      (by rw [hFQ, hQF, hEE])
  unfold relRule at h
  set i := partIns (F := shoreFamily M) sort (placeW M xfer roots conj keep positive d B sort rest (β := β))
  set Rc := placePass M xfer roots conj keep positive d B sort rest hβ hn hreal hrealH hpB T
  have h' : Rc * ((1 : Matrix (B.L × (shoreFamily M).Tup rest) (B.L × (shoreFamily M).Tup rest) ℂ) ⊗ₖ E) =
      (E ⊗ₖ (1 : Matrix (B.L × (shoreFamily M).Tup rest) (B.L × (shoreFamily M).Tup rest) ℂ)) * Rc := h
  have e1 : (i ⊗ₖ (1 : Matrix ((shoreFamily M).Tup sort × strType q T) ((shoreFamily M).Tup sort × strType q T) ℂ)) *
      ((1 : Matrix B.L B.L ℂ) ⊗ₖ E) =
      ((1 : Matrix (B.L × (shoreFamily M).Tup rest) (B.L × (shoreFamily M).Tup rest) ℂ) ⊗ₖ E) *
        (i ⊗ₖ (1 : Matrix ((shoreFamily M).Tup sort × strType q T) ((shoreFamily M).Tup sort × strType q T) ℂ)) := by
    rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul, Matrix.one_mul,
      Matrix.mul_one]
  have e2 : ((1 : Matrix ((shoreFamily M).Tup sort × strType q T) ((shoreFamily M).Tup sort × strType q T) ℂ) ⊗ₖ iᴴ) *
      (E ⊗ₖ (1 : Matrix (B.L × (shoreFamily M).Tup rest) (B.L × (shoreFamily M).Tup rest) ℂ)) =
      (E ⊗ₖ (1 : Matrix B.L B.L ℂ)) *
        ((1 : Matrix ((shoreFamily M).Tup sort × strType q T) ((shoreFamily M).Tup sort × strType q T) ℂ) ⊗ₖ iᴴ) := by
    rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul, Matrix.one_mul,
      Matrix.mul_one]
  show _ * Rc * _ * _ = _ * (_ * Rc * _)
  rw [Matrix.mul_assoc _ _ ((1 : Matrix B.L B.L ℂ) ⊗ₖ E), e1, ← Matrix.mul_assoc, Matrix.mul_assoc _ Rc, h',
    ← Matrix.mul_assoc, e2]
  simp only [Matrix.mul_assoc]
  rfl

end Place

/-- **(L4) at a place, read on the bundle, for a restriction** (Lemma 15.67, Lemma 15.60): at a place
`c = (𝔩, 𝔯)` of a list algebra with at least three numbers, `K_c = (1_A ⊗ R̲_{X,T})(Θ_c τ^* ⊗ 1_T)` commutes with
every idempotent `E = Q F`, where `Q` commutes with the two actions with padding commuting with the passages of the
renumbered objects, and `F` commutes with `Q` and the two actions, with `c F` realisable for a scale `c ≠ 0`. -/
theorem thetaPass_natural_place_restricted (lxfer : LocalToFine D period M.X hl hr) {n k' : ℕ} (h : n = k' + 1)
    (s : Fin (n + 2) → Bool) (l r : Fin (n + 2)) (hls : s l = false) (hrs : s r = true) (T : List Bool)
    (Q : Matrix ((shoreFamily M).Tup s × strType q T) ((shoreFamily M).Tup s × strType q T) ℂ)
    (hQc : ActsCommute M s T T Q) (hQp : PlacePassesCommute M xfer roots conj keep positive d B s T Q)
    (E F : Matrix ((shoreFamily M).Tup s × strType q T) ((shoreFamily M).Tup s × strType q T) ℂ)
    (c : ℂ) (hc : c ≠ 0) (hFr : (shoreKindCharts M).Realisable s T T (c • F)) (hFc : ActsCommute M s T T F)
    (hFQ : F * Q = Q * F) (hQF : Q * F = E) (hEE : E * E = E) :
    adjoinedThetaPass (bundleTheta s l r hls hrs (partBim M xfer roots conj keep positive d B))
        ((shoreFamily M).framePassage (partCarrier M xfer roots conj keep positive d B) s)
        (bundlePassB M xfer roots conj keep positive d B T) * ((1 : Matrix B.L B.L ℂ) ⊗ₖ E) =
      (E ⊗ₖ (1 : Matrix B.L B.L ℂ)) *
        adjoinedThetaPass (bundleTheta s l r hls hrs (partBim M xfer roots conj keep positive d B))
          ((shoreFamily M).framePassage (partCarrier M xfer roots conj keep positive d B) s)
          (bundlePassB M xfer roots conj keep positive d B T) := by
  subst h
  obtain ⟨rest, β0, h1, h2, h3, h4, h5⟩ := placeFront_exists M xfer conj keep positive s l r hls hrs
  let β : Matrix ((shoreFamily M).Tup s) ((shoreFamily M).Tup (CodeFamily.appendSort rest bundleSort)) ℂ := β0
  have h1' : ListIso β := h1
  have h2' : ListPassNatural β := h2
  have h3' : ((shoreKindCharts M).listChart (CodeFamily.appendSort rest bundleSort)).Realisable
      ((shoreKindCharts M).listChart s) β := h3
  have sA : ∀ (a₁ : (shoreFamily M).X false) (a' : (shoreFamily M).X (s l)), HEq a₁ a' →
      β *ᵥ (shoreFamily M).appendedConst rest bundleSort (slotPoint (shoreFamily M) bundleSort 0 a₁) =
        slotPoint (shoreFamily M) s l a' := fun a₁ a' h => h4 a₁ a' h
  have sB : ∀ (b₁ : (shoreFamily M).X true) (b' : (shoreFamily M).X (s r)), HEq b₁ b' →
      β *ᵥ (shoreFamily M).appendedConst rest bundleSort (slotPoint (shoreFamily M) bundleSort 1 b₁) =
        slotPoint (shoreFamily M) s r b' := fun b₁ b' h => h5 b₁ b' h
  have hpB : IsPlace M s (β *ᵥ (shoreFamily M).appendedConst rest bundleSort pc) := by
    obtain ⟨l0, r0, hl0, hr0, a, b, ha, hb, hpc'⟩ := id hpc
    have el : l0 = 0 := by
      rcases Fin.exists_fin_two.mp ⟨l0, rfl⟩ with e | e <;> subst e
      · rfl
      · exact absurd hl0 (by decide)
    have er : r0 = 1 := by
      rcases Fin.exists_fin_two.mp ⟨r0, rfl⟩ with e | e <;> subst e
      · exact absurd hr0 (by decide)
      · rfl
    subst el er
    let a' : (shoreFamily M).X (s l) := cast (congrArg (shoreFamily M).X hls.symm) a
    let b' : (shoreFamily M).X (s r) := cast (congrArg (shoreFamily M).X hrs.symm) b
    have ha' : HEq a a' := (cast_heq _ _).symm
    have hb' : HEq b b' := (cast_heq _ _).symm
    refine ⟨l, r, hls, hrs, a', b', ha'.symm.trans ha, hb'.symm.trans hb, ?_⟩
    rw [hpc']
    show β *ᵥ (shoreFamily M).appendedConst rest bundleSort ((shoreFamily M).frameProd bundleSort
        (slotPoint (shoreFamily M) bundleSort 0 a) (slotPoint (shoreFamily M) bundleSort 1 b)) =
      (shoreFamily M).frameProd s (slotPoint (shoreFamily M) s l a') (slotPoint (shoreFamily M) s r b')
    rw [← frameProd_appendedConst, brd_listIso_frameProd h1', sA a a' ha', sB b b' hb']
  have hΘ := (bundlePart_place_bimodule M xfer roots conj keep positive d B s rest h1' h2' h3'
    (h3'.adjoint C conj keep) hpB l r hls hrs sA sB).2.1
  have hK := placeLiftK_eq M xfer roots conj keep positive d B s rest h1' h2' h3' (h3'.adjoint C conj keep) hpB T
  have hN := placeLiftK_natural_restricted M xfer roots conj keep positive d B s rest h1' h2' h3'
    (h3'.adjoint C conj keep) hpB lxfer T Q hQc (hQp rest β hpB) E F c hc hFr hFc hFQ hQF hEE
  rw [hK, hΘ] at hN
  exact hN

/-- **The passages at the old places, summed, commute with a restriction of the adjoined frame** (Lemma 15.67,
Lemma 15.60): for `E = Q F` an idempotent as in `thetaPass_natural_place_restricted`. -/
theorem oldPlaceThetaPass_sum_natural_restricted (lxfer : LocalToFine D period M.X hl hr) {ι : Type} [Fintype ι]
    [DecidableEq ι]
    (W : ι → BundleWithProduct (M := M) (xfer := xfer) (roots := roots) (conj := conj) (keep := keep)
      (positive := positive) (d := d) hpc)
    {k : ℕ} {Cs : (jointFamily lxfer W).Coords} (O : OuterOpening (shoreFamily M)) {k' : ℕ}
    (h : O.n + 2 * Fintype.card (Σ t, Cs.X (Sum.inr t)) = k' + 1)
    (Q : Matrix ((shoreFamily M).Tup (adjoinedSortOf M xfer roots conj keep positive d lxfer W Cs O) ×
        strType q (adjoinedLegs M xfer roots conj keep positive d lxfer W Cs))
      ((shoreFamily M).Tup (adjoinedSortOf M xfer roots conj keep positive d lxfer W Cs O) ×
        strType q (adjoinedLegs M xfer roots conj keep positive d lxfer W Cs)) ℂ)
    (hQc : ActsCommute M (adjoinedSortOf M xfer roots conj keep positive d lxfer W Cs O)
      (adjoinedLegs M xfer roots conj keep positive d lxfer W Cs) (adjoinedLegs M xfer roots conj keep positive d lxfer W Cs) Q)
    (hQp : PlacePassesCommute M xfer roots conj keep positive d B
      (adjoinedSortOf M xfer roots conj keep positive d lxfer W Cs O)
      (adjoinedLegs M xfer roots conj keep positive d lxfer W Cs) Q)
    (E F : Matrix ((shoreFamily M).Tup (adjoinedSortOf M xfer roots conj keep positive d lxfer W Cs O) ×
        strType q (adjoinedLegs M xfer roots conj keep positive d lxfer W Cs))
      ((shoreFamily M).Tup (adjoinedSortOf M xfer roots conj keep positive d lxfer W Cs O) ×
        strType q (adjoinedLegs M xfer roots conj keep positive d lxfer W Cs)) ℂ)
    (c : ℂ) (hc : c ≠ 0)
    (hFr : (shoreKindCharts M).Realisable (adjoinedSortOf M xfer roots conj keep positive d lxfer W Cs O)
      (adjoinedLegs M xfer roots conj keep positive d lxfer W Cs) (adjoinedLegs M xfer roots conj keep positive d lxfer W Cs)
      (c • F))
    (hFc : ActsCommute M (adjoinedSortOf M xfer roots conj keep positive d lxfer W Cs O)
      (adjoinedLegs M xfer roots conj keep positive d lxfer W Cs) (adjoinedLegs M xfer roots conj keep positive d lxfer W Cs) F)
    (hFQ : F * Q = Q * F) (hQF : Q * F = E) (hEE : E * E = E) :
    (∑ l ∈ Finset.univ.filter (fun l => O.sort l = false), ∑ r ∈ Finset.univ.filter (fun r => O.sort r = true),
        oldPlaceThetaPass M xfer roots conj keep positive d lxfer W B O l r) * ((1 : Matrix B.L B.L ℂ) ⊗ₖ E) =
      (E ⊗ₖ (1 : Matrix B.L B.L ℂ)) *
        (∑ l ∈ Finset.univ.filter (fun l => O.sort l = false), ∑ r ∈ Finset.univ.filter (fun r => O.sort r = true),
          oldPlaceThetaPass M xfer roots conj keep positive d lxfer W B O l r) := by
  refine (Matrix.sum_mul _ _ _).trans ((Finset.sum_congr rfl fun l _ => ?_).trans (Matrix.mul_sum _ _ _).symm)
  refine (Matrix.sum_mul _ _ _).trans ((Finset.sum_congr rfl fun r _ => ?_).trans (Matrix.mul_sum _ _ _).symm)
  unfold oldPlaceThetaPass
  split_ifs with hc'
  · exact thetaPass_natural_place_restricted M xfer roots conj keep positive d B lxfer h _ _ _ _ _ _ Q hQc hQp
      E F c hc hFr hFc hFQ hQF hEE
  · rw [Matrix.zero_mul, Matrix.mul_zero]

end Bundle

end SymPlGH.Paper.Section15Steps
