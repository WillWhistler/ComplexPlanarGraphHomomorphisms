module

public import SymPlGH.Paper.Section15StepsFineStringsBeside
public import SymPlGH.Paper.Section15StepsFineStringsPlaces
public import SymPlGH.Paper.Section15StepsHostPlacesCols
public import SymPlGH.Paper.Section15StepsHostPlacesRows
public import SymPlGH.Paper.Section15StepsLiftsRuleL3Concrete
public import SymPlGH.Paper.Section15StepsLiftsRuleL3CutPassages
public import SymPlGH.Paper.Section15StepsShoreChartsKinds
public import SymPlGH.Paper.Section15StepsSingleLiftsEveryPlace

/-!
# Section 15.11, Lemma 15.55 ((10k)), (K6): a fine string between two legs

At the passages `bothSidesFP` of Lemma 15.39, for a fine string of lifts of single wires at places, read through their
realisations (Lemma 15.46):

* `goodProj_fineString`: its realised projection `J_F` is a Hermitian idempotent that commutes with the two actions,
  is respected by the passages of a lift of grade zero, and on whose range the two actions of every place agree
  (Lemma 15.51).
* `betweenLegs_wireString`: the inverses of the passages of its lifts through the leg, read through the
  realisations, form a partial isometry from `V X Vᵛ` onto `X V Vᵛ` that commutes with the two actions and with the
  passages of a lift of grade zero.
* `fineString_betweenLegs`: **(K6)**, the string cut at a place `c₁` is `X` beside the doubled wire at `c₁`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd SymPlGH.TwoSorted
  SymPlGH.Evaluation.Odd.Fine
open scoped Matrix Kronecker ComplexOrder

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

section Concrete

open SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Typed
  SymPlGH.Decision.Spaces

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

namespace Corner

set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 1024

variable {N : ℕ} {sort : Fin (N + 1) → Bool}

local notation "G" => CodeFamily.Tup (shoreFamily M) sort

/-- The components of a fine string that are lifts of single wires at places, with their realisations. -/
def IsWireString (F : List (FineComp M d sort)) : Prop :=
  ∀ c ∈ F, ∃ (b : Bool) (pc' : (shoreFamily M).Tup sort → ℂ) (hpc' : IsPlace M sort pc')
    (Pw : LiftedString (M := M) (d := d) (sort := sort) (pc := pc')
      (FP := fun T => bothSidesFP M xfer roots conj keep positive d sort hpc' (padded T)) [(b, false)]),
    c = wireComp M xfer roots conj keep positive d hpc' b Pw

/-- The realised projection of a fine string: a Hermitian idempotent that commutes with the two actions, on which
the two actions of every place agree, and whose passage by a lift of grade zero at a place is respected. -/
def GoodProj {pc : (shoreFamily M).Tup sort → ℂ} {Xo : Type} [Fintype Xo] [DecidableEq Xo]
    {cX : ∀ T : List Bool, Matrix (((shoreFamily M).Tup sort × strType q (padded T)) × Xo)
      (Xo × ((shoreFamily M).Tup sort × strType q (padded T))) ℂ}
    (Y : PlaceLift (M := M) (sort := sort) (pc := pc) Xo cX) (T : List Bool)
    (E : Matrix ((shoreFamily M).Tup sort × strType q T) ((shoreFamily M).Tup sort × strType q T) ℂ) : Prop :=
  Eᴴ = E ∧ E * E = E ∧ ActsCommute M sort T T E ∧ anchorRule Y T T E ∧
    ∀ y : (shoreFamily M).Tup sort → ℂ, IsPlace M sort y →
      adjLeft (shoreFamily M) sort y * E = adjRight (shoreFamily M) sort ((shoreKindCharts M).strCarrier T) y * E


section Good

variable {M} {pc : (shoreFamily M).Tup sort → ℂ} {Xo : Type} [Fintype Xo] [DecidableEq Xo]
  {cX : ∀ T : List Bool, Matrix (((shoreFamily M).Tup sort × strType q (padded T)) × Xo)
    (Xo × ((shoreFamily M).Tup sort × strType q (padded T))) ℂ}
  (Y : PlaceLift (M := M) (sort := sort) (pc := pc) Xo cX)

/-- The empty string has a good realised projection. -/
theorem goodProj_nil : GoodProj M Y [] 1 := by
  refine ⟨conjTranspose_one, Matrix.one_mul _, fun η => ⟨by rw [Matrix.one_mul, Matrix.mul_one],
    by rw [Matrix.one_mul, Matrix.mul_one]⟩, anchorRule_one Y [], fun y hy => ?_⟩
  have hcen := (isPlace_letterFacts M sort y hy).2.1
  rw [Matrix.mul_one, Matrix.mul_one]
  ext p p'
  rw [adjLeft_nil_apply, adjRight_nil_apply]
  have h := congrFun (hcen (Pi.single p'.1 1)) p.1
  simp only [CodeFamily.frameProd, Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, if_true] at h
  rw [Finset.sum_comm] at h
  simp only [ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true] at h
  rw [← h]

/-- A realisation of a lift at which the two actions of every place agree has a good range. -/
theorem goodProj_realisation (hL4 : rule_L4 Y) {pc' : (shoreFamily M).Tup sort → ℂ} {Zo : Type} [Fintype Zo]
    [DecidableEq Zo]
    {cZ : ∀ T : List Bool, Matrix (((shoreFamily M).Tup sort × strType q (padded T)) × Zo)
      (Zo × ((shoreFamily M).Tup sort × strType q (padded T))) ℂ}
    (Pw : PlaceLift (M := M) (sort := sort) (pc := pc') Zo cZ)
    {ρ : Matrix ((shoreFamily M).Tup sort × strType q (realPow 1)) Pw.Λ.L ℂ} {ν : ℝ} (hρ : IsRealisation Pw 1 ρ ν)
    (hplace : ∀ y, IsPlace M sort y → Pw.Λ.bim.l y = Pw.Λ.bim.r y) :
    GoodProj M Y (realPow 1) (((ν : ℂ)⁻¹) • (ρ * ρᴴ)) := by
  have hν : ν ≠ 0 := ne_of_gt hρ.1
  refine ⟨?_, realisation_idem ρ ν hν hρ.2.1, fun η => ⟨(realisation_comm hρ η).1, (realisation_comm hρ η).2.2.1⟩,
    relRule_realisation hL4 hρ, fun y hy => ?_⟩
  · rw [conjTranspose_smul, conjTranspose_mul, conjTranspose_conjTranspose, star_inv₀, Complex.star_def,
      Complex.conj_ofReal]
  · rw [Matrix.mul_smul, Matrix.mul_smul, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← (hρ.2.2.1 y).1,
      ← (hρ.2.2.1 y).2, hplace y hy]

/-- **The realised projection of a juxtaposition is good** when those of the two parts are. -/
theorem goodProj_beside (hL1 : rule_L1 Y) {T T' : List Bool}
    {E : Matrix ((shoreFamily M).Tup sort × strType q T) ((shoreFamily M).Tup sort × strType q T) ℂ}
    {E' : Matrix ((shoreFamily M).Tup sort × strType q T') ((shoreFamily M).Tup sort × strType q T') ℂ}
    (hE : GoodProj M Y T E) (hE' : GoodProj M Y T' E') :
    GoodProj M Y (T ++ T') (besideTo M T T' (T ++ T') rfl T T' (T ++ T') rfl E E') := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := hE
  obtain ⟨h1', h2', h3', h4', h5'⟩ := hE'
  refine ⟨?_, ?_, besideTo_acts T T' T T' E E' h3 h3', ?_, fun y hy => ?_⟩
  · rw [besideTo_adjoint, h1, h1']
  · rw [besideTo_mul T T' (T ++ T') rfl T T' (T ++ T') rfl T T' (T ++ T') rfl E E' E E' (fun g => (h3 _).2)
      (fun g => (h3' _).1), h2, h2']
  · unfold besideTo
    exact anchor_concat Y hL1 E E' h4 h4' (fun g => (h3 _).2) (fun g => (h3' _).1)
  · unfold besideTo
    have k1 := (strConcat_adjLeft (K := shoreKindCharts M) (sort := sort) T T' y).symm
    have k2 := (strConcat_balance (K := shoreKindCharts M) (sort := sort) T T' y).symm
    have k3 := strConcat_adjRight (shoreKindCharts M) sort T T' y
    set ε := strConcat (shoreKindCharts M) sort T T' with hε
    calc adjLeft (shoreFamily M) sort y * (ε * (E ⊗ₖ E') * εᴴ)
        = ε * ((adjLeft (shoreFamily M) sort y * E) ⊗ₖ E') * εᴴ := by
          rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, k1, Matrix.mul_assoc ε, ← Matrix.mul_kronecker_mul,
            Matrix.one_mul]
      _ = ε * ((adjRight (shoreFamily M) sort ((shoreKindCharts M).strCarrier T) y ⊗ₖ
            (1 : Matrix ((shoreFamily M).Tup sort × strType q T') ((shoreFamily M).Tup sort × strType q T') ℂ)) *
            (E ⊗ₖ E')) * εᴴ := by rw [h5 y hy, ← Matrix.mul_kronecker_mul, Matrix.one_mul]
      _ = ε * (((1 : Matrix ((shoreFamily M).Tup sort × strType q T) ((shoreFamily M).Tup sort × strType q T) ℂ) ⊗ₖ
            adjLeft (shoreFamily M) sort y) * (E ⊗ₖ E')) * εᴴ := by rw [← Matrix.mul_assoc ε, k2]; simp only [Matrix.mul_assoc]
      _ = ε * (((1 : Matrix ((shoreFamily M).Tup sort × strType q T) ((shoreFamily M).Tup sort × strType q T) ℂ) ⊗ₖ
            adjRight (shoreFamily M) sort ((shoreKindCharts M).strCarrier T') y) * (E ⊗ₖ E')) * εᴴ := by
          simp only [← Matrix.mul_kronecker_mul, Matrix.one_mul, h5' y hy]
      _ = _ := by rw [← Matrix.mul_assoc ε, k3]; simp only [Matrix.mul_assoc]; rfl

end Good


/-- The two actions of every place agree on the lift of a single wire at a place (Lemma 15.51). -/
theorem wire_place_agree {pc' : (shoreFamily M).Tup sort → ℂ} (hpc' : IsPlace M sort pc') {b : Bool}
    (Pw : LiftedString (M := M) (d := d) (sort := sort) (pc := pc')
      (FP := fun T => bothSidesFP M xfer roots conj keep positive d sort hpc' (padded T)) [(b, false)])
    (y : (shoreFamily M).Tup sort → ℂ) (hy : IsPlace M sort y) : Pw.Λ.bim.l y = Pw.Λ.bim.r y := by
  have hR := stringPass_capConcat M (transfer_finitePowerRays M xfer roots conj keep positive 0 0)
  have hC := colCut_capConcat_place M xfer roots conj keep positive
  exact (everyPlace hpc' (bothSidesFP_seedHost M xfer roots conj keep positive d sort hpc')
    (bothSides_hostPlacesRows M xfer roots conj keep positive d sort hpc')
    (bothSides_hostPlacesCols M xfer roots conj keep positive d sort hpc') b Pw
    (bothSides_rule_L1_string M xfer roots conj keep positive d hR hC hpc' Pw)
    (bothSides_rule_L3_string M xfer roots conj keep positive d hR hC hpc' Pw) y hy).2.1

/-- **The realised projection of a fine string of lifts of single wires is good.** -/
theorem goodProj_fineString {pc : (shoreFamily M).Tup sort → ℂ} {Xo : Type} [Fintype Xo] [DecidableEq Xo]
    {cX : ∀ T : List Bool, Matrix (((shoreFamily M).Tup sort × strType q (padded T)) × Xo)
      (Xo × ((shoreFamily M).Tup sort × strType q (padded T))) ℂ}
    (Y : PlaceLift (M := M) (sort := sort) (pc := pc) Xo cX) (hL1 : rule_L1 Y) (hL4 : rule_L4 Y) :
    ∀ F : List (FineComp M d sort), IsWireString M xfer roots conj keep positive d F →
      GoodProj M Y (fineLegs F) (fineProj F)
  | [], _ => goodProj_nil Y
  | c :: F, hF => by
    obtain ⟨b, pc', hpc', Pw, rfl⟩ := hF c (List.mem_cons_self ..)
    have hR := stringPass_capConcat M (transfer_finitePowerRays M xfer roots conj keep positive 0 0)
    have hC := colCut_capConcat_place M xfer roots conj keep positive
    have hc := goodProj_realisation Y hL4 Pw (wireRealisation_unit M xfer roots conj keep positive d hR hC hpc' Pw).1.1
      (wire_place_agree M xfer roots conj keep positive d hpc' Pw)
    exact goodProj_beside Y hL1 hc
      (goodProj_fineString Y hL1 hL4 F fun c' hc' => hF c' (List.mem_cons_of_mem _ hc'))


theorem actsCommute_mul' {T T' T'' : List Bool}
    {f : Matrix ((shoreFamily M).Tup sort × strType q T') ((shoreFamily M).Tup sort × strType q T) ℂ}
    {g : Matrix ((shoreFamily M).Tup sort × strType q T'') ((shoreFamily M).Tup sort × strType q T') ℂ}
    (hf : ActsCommute M sort T T' f) (hg : ActsCommute M sort T' T'' g) : ActsCommute M sort T T'' (g * f) :=
  fun η => ⟨by rw [Matrix.mul_assoc, (hf η).1, ← Matrix.mul_assoc, (hg η).1, Matrix.mul_assoc],
    by rw [Matrix.mul_assoc, (hf η).2, ← Matrix.mul_assoc, (hg η).2, Matrix.mul_assoc]⟩

theorem actsCommute_one' (T : List Bool) :
    ActsCommute M sort T T (1 : Matrix ((shoreFamily M).Tup sort × strType q T) ((shoreFamily M).Tup sort × strType q T) ℂ) :=
  fun η => ⟨by rw [Matrix.one_mul, Matrix.mul_one], by rw [Matrix.one_mul, Matrix.mul_one]⟩

/-- **A fine string between two legs, uncut** (Lemma 15.55, (K6), proof): for a fine string `F` of lifts of single
wires at places and a leg `a = [v]`, `z = [!v]`, a partial isometry `D_F` from `a F z` onto `F a z`, with initial
projection `1_a ⊠ (E_F ⊠ 1_z)` and final projection `E_F ⊠ 1_{a z}`, that commutes with the two actions and with
the passages of a lift of grade zero. -/
def BetweenLegs {pc : (shoreFamily M).Tup sort → ℂ} {Xo : Type} [Fintype Xo] [DecidableEq Xo]
    {cX : ∀ T : List Bool, Matrix (((shoreFamily M).Tup sort × strType q (padded T)) × Xo)
      (Xo × ((shoreFamily M).Tup sort × strType q (padded T))) ℂ}
    (Y : PlaceLift (M := M) (sort := sort) (pc := pc) Xo cX) (v : Bool) (F : List (FineComp M d sort)) : Prop :=
  ∃ Dm : Matrix ((shoreFamily M).Tup sort × strType q (fineLegs F ++ [v, !v]))
      ((shoreFamily M).Tup sort × strType q (v :: (fineLegs F ++ [!v]))) ℂ,
    Dmᴴ * Dm = besideTo M [v] (fineLegs F ++ [!v]) (v :: (fineLegs F ++ [!v])) rfl
        [v] (fineLegs F ++ [!v]) (v :: (fineLegs F ++ [!v])) rfl 1
        (besideTo M (fineLegs F) [!v] (fineLegs F ++ [!v]) rfl (fineLegs F) [!v] (fineLegs F ++ [!v]) rfl
          (fineProj F) 1) ∧
    Dm * Dmᴴ = besideTo M (fineLegs F) [v, !v] (fineLegs F ++ [v, !v]) rfl (fineLegs F) [v, !v]
        (fineLegs F ++ [v, !v]) rfl (fineProj F) 1 ∧
    ActsCommute M sort (v :: (fineLegs F ++ [!v])) (fineLegs F ++ [v, !v]) Dm ∧
    anchorRule Y (v :: (fineLegs F ++ [!v])) (fineLegs F ++ [v, !v]) Dm

theorem betweenLegs_nil {pc : (shoreFamily M).Tup sort → ℂ} {Xo : Type} [Fintype Xo] [DecidableEq Xo]
    {cX : ∀ T : List Bool, Matrix (((shoreFamily M).Tup sort × strType q (padded T)) × Xo)
      (Xo × ((shoreFamily M).Tup sort × strType q (padded T))) ℂ}
    (Y : PlaceLift (M := M) (sort := sort) (pc := pc) Xo cX) (v : Bool) : BetweenLegs M d Y v [] := by
  refine ⟨(1 : Matrix ((shoreFamily M).Tup sort × strType q [v, !v]) ((shoreFamily M).Tup sort × strType q [v, !v]) ℂ),
    ?_, ?_, actsCommute_one' M [v, !v], anchorRule_one Y [v, !v]⟩
  · change (1 : Matrix ((shoreFamily M).Tup sort × strType q [v, !v]) ((shoreFamily M).Tup sort × strType q [v, !v]) ℂ)ᴴ *
        (1 : Matrix ((shoreFamily M).Tup sort × strType q [v, !v]) ((shoreFamily M).Tup sort × strType q [v, !v]) ℂ) =
      besideTo M [v] [!v] [v, !v] rfl [v] [!v] [v, !v] rfl 1
        (besideTo M [] [!v] [!v] rfl [] [!v] [!v] rfl (1 : Matrix ((shoreFamily M).Tup sort × strType q [])
          ((shoreFamily M).Tup sort × strType q []) ℂ) 1)
    rw [conjTranspose_one, Matrix.one_mul, besideTo_one, besideTo_one]
  · change (1 : Matrix ((shoreFamily M).Tup sort × strType q [v, !v]) ((shoreFamily M).Tup sort × strType q [v, !v]) ℂ) *
        (1 : Matrix ((shoreFamily M).Tup sort × strType q [v, !v]) ((shoreFamily M).Tup sort × strType q [v, !v]) ℂ)ᴴ =
      besideTo M [] [v, !v] [v, !v] rfl [] [v, !v] [v, !v] rfl (1 : Matrix ((shoreFamily M).Tup sort × strType q [])
          ((shoreFamily M).Tup sort × strType q []) ℂ) 1
    rw [conjTranspose_one, Matrix.one_mul, besideTo_one]


include lxfer in
set_option maxHeartbeats 3200000 in
/-- **Every fine string of lifts of single wires lies between two legs, uncut** (Lemma 15.55, (K6), proof): the
inverses of the passages of its lifts through the leg `V` (or `Vᵛ`), read through the realisations, one after the
other. -/
theorem betweenLegs_wireString {pc : (shoreFamily M).Tup sort → ℂ} (hpc : IsPlace M sort pc)
    {X : GradeZeroRange M d sort pc (fun T => bothSidesFP M xfer roots conj keep positive d sort hpc (padded T))}
    (Y : Lifted X) (v : Bool) :
    ∀ F : List (FineComp M d sort), IsWireString M xfer roots conj keep positive d F → BetweenLegs M d Y v F
  | [], _ => betweenLegs_nil M d Y v
  | c :: F, hF => by
    obtain ⟨b, pc', hpc', Pw, rfl⟩ := hF c (List.mem_cons_self ..)
    have hF' : IsWireString M xfer roots conj keep positive d F := fun c' hc' => hF c' (List.mem_cons_of_mem _ hc')
    obtain ⟨D', hD1, hD2, hD3, hD4⟩ := betweenLegs_wireString hpc Y v F hF'
    have hR := stringPass_capConcat M (transfer_finitePowerRays M xfer roots conj keep positive 0 0)
    have hC := colCut_capConcat_place M xfer roots conj keep positive
    have hL1 := bothSides_rule_L1 M xfer roots conj keep positive d hR hC hpc Y
    have hL4 := rule_L4_shore lxfer xfer roots conj keep positive hpc Y
    set ρ := wireRealisation M xfer roots conj keep positive d hpc' Pw with hρdef
    set ν := placeScale pair [(b, false)] with hνdef
    have hρ : IsRealisation Pw 1 ρ ν := (wireRealisation_unit M xfer roots conj keep positive d hR hC hpc' Pw).1.1
    set E : Matrix ((shoreFamily M).Tup sort × strType q (realPow 1)) ((shoreFamily M).Tup sort × strType q (realPow 1)) ℂ :=
      ((ν : ℂ)⁻¹) • (ρ * ρᴴ) with hEdef
    obtain ⟨hE1, hE2, hE3, hE4, -⟩ := goodProj_realisation Y hL4 Pw hρ (wire_place_agree M xfer roots conj keep positive d hpc' Pw)
    obtain ⟨hF1, hF2, hF3, hF4, -⟩ := goodProj_fineString M xfer roots conj keep positive d Y hL1 hL4 F hF'
    set S' := besideTo M (fineLegs F) [!v] ((fineLegs F) ++ [!v]) rfl (fineLegs F) [!v] ((fineLegs F) ++ [!v]) rfl (fineProj F) 1 with hS'
    have hS1 : S'ᴴ = S' := by rw [hS', besideTo_adjoint, hF1, conjTranspose_one]
    have hS3 : ActsCommute M sort ((fineLegs F) ++ [!v]) ((fineLegs F) ++ [!v]) S' := besideTo_acts (fineLegs F) [!v] (fineLegs F) [!v] (fineProj F) 1 hF3 (actsCommute_one' M [!v])
    have hS2 : S' * S' = S' := by
      rw [hS', besideTo_mul (fineLegs F) [!v] ((fineLegs F) ++ [!v]) rfl (fineLegs F) [!v] ((fineLegs F) ++ [!v]) rfl (fineLegs F) [!v] ((fineLegs F) ++ [!v]) rfl (fineProj F) 1 (fineProj F) 1
        (fun g => (hF3 _).2) (fun g => by rw [Matrix.one_mul, Matrix.mul_one]), hF2, Matrix.mul_one]
    have hS4 : anchorRule Y ((fineLegs F) ++ [!v]) ((fineLegs F) ++ [!v]) S' :=
      anchor_concat Y hL1 (fineProj F) 1 hF4 (anchorRule_one Y _) (fun g => (hF3 _).2) (fun g => by rw [Matrix.one_mul, Matrix.mul_one])
    -- the passage of the lift through the leg, read through the realisation
    set B := realisedPassage Pw ρ ν [v] with hBdef
    obtain ⟨hBB, hBB'⟩ := realisedPassage_grams Pw hρ [v]
    have hBa : ActsCommute M sort (realPow 1 ++ [v]) ([v] ++ realPow 1) B := realisedPassage_acts Pw hρ [v]
    have hBh : ActsCommute M sort ([v] ++ realPow 1) (realPow 1 ++ [v]) Bᴴ := actsCommute_conjTranspose M hBa
    have hBanc : anchorRule Y (realPow 1 ++ [v]) ([v] ++ realPow 1) B :=
      (wire_legPass_anchor M lxfer xfer roots conj keep positive d hpc Y b pc' hpc' Pw [v]).1
    have hBhanc : anchorRule Y ([v] ++ realPow 1) (realPow 1 ++ [v]) Bᴴ := anchorRule_adjoint Y hBanc hBa
    -- `W = B^* ⊠ S'` and `V = E ⊠ D'`
    have hWd : ([v] ++ realPow 1) ++ ((fineLegs F) ++ [!v]) = v :: ((realPow 1 ++ (fineLegs F)) ++ [!v]) := by
      simp only [List.singleton_append, List.cons_append, List.append_assoc, List.nil_append]
    have hWc : (realPow 1 ++ [v]) ++ ((fineLegs F) ++ [!v]) = realPow 1 ++ (v :: ((fineLegs F) ++ [!v])) := by
      simp only [List.append_assoc, List.singleton_append]
    have hVc : realPow 1 ++ ((fineLegs F) ++ [v, !v]) = (realPow 1 ++ (fineLegs F)) ++ [v, !v] := (List.append_assoc _ _ _).symm
    set W := besideTo M ([v] ++ realPow 1) ((fineLegs F) ++ [!v]) (v :: ((realPow 1 ++ (fineLegs F)) ++ [!v])) hWd
      (realPow 1 ++ [v]) ((fineLegs F) ++ [!v]) (realPow 1 ++ (v :: ((fineLegs F) ++ [!v]))) hWc Bᴴ S' with hW
    set V := besideTo M (realPow 1) (v :: ((fineLegs F) ++ [!v])) (realPow 1 ++ (v :: ((fineLegs F) ++ [!v]))) rfl
      (realPow 1) ((fineLegs F) ++ [v, !v]) ((realPow 1 ++ (fineLegs F)) ++ [v, !v]) hVc E D' with hV
    have hVV : Vᴴ * V = besideTo M (realPow 1) (v :: ((fineLegs F) ++ [!v])) (realPow 1 ++ (v :: ((fineLegs F) ++ [!v]))) rfl
        (realPow 1) (v :: ((fineLegs F) ++ [!v])) (realPow 1 ++ (v :: ((fineLegs F) ++ [!v]))) rfl E
        (besideTo M [v] ((fineLegs F) ++ [!v]) (v :: ((fineLegs F) ++ [!v])) rfl [v] ((fineLegs F) ++ [!v]) (v :: ((fineLegs F) ++ [!v])) rfl 1 S') := by
      rw [hV, besideTo_adjoint, besideTo_mul _ _ _ rfl _ _ _ hVc _ _ _ rfl _ _ E D' (fun g => (hE3 _).2)
        (fun g => (hD3 _).1), hE1, hE2, hD1]
    have hWW : W * Wᴴ = besideTo M (realPow 1 ++ [v]) ((fineLegs F) ++ [!v]) (realPow 1 ++ (v :: ((fineLegs F) ++ [!v]))) hWc
        (realPow 1 ++ [v]) ((fineLegs F) ++ [!v]) (realPow 1 ++ (v :: ((fineLegs F) ++ [!v]))) hWc
        (besideTo M (realPow 1) [v] (realPow 1 ++ [v]) rfl (realPow 1) [v] (realPow 1 ++ [v]) rfl E 1) S' := by
      rw [hW, besideTo_adjoint, besideTo_mul _ _ _ hWc _ _ _ hWd _ _ _ hWc _ _ Bᴴᴴ S'ᴴ
        (fun g => by rw [conjTranspose_conjTranspose]; exact (hBa _).2) (fun g => by rw [hS1]; exact (hS3 _).1),
        conjTranspose_conjTranspose, hBB, hS1, hS2]
    have hVW : Vᴴ * V = W * Wᴴ := by
      rw [hVV, hWW]
      exact besideTo_assoc (realPow 1) [v] ((fineLegs F) ++ [!v]) (realPow 1 ++ [v]) (v :: ((fineLegs F) ++ [!v]))
        (realPow 1 ++ (v :: ((fineLegs F) ++ [!v]))) rfl rfl rfl hWc
        (realPow 1) [v] ((fineLegs F) ++ [!v]) (realPow 1 ++ [v]) (v :: ((fineLegs F) ++ [!v]))
        (realPow 1 ++ (v :: ((fineLegs F) ++ [!v]))) rfl rfl rfl hWc E 1 S'
    -- the initial projection of `W`
    set G1 := besideTo M [v] (realPow 1) ([v] ++ realPow 1) rfl [v] (realPow 1) ([v] ++ realPow 1) rfl
      (1 : Matrix ((shoreFamily M).Tup sort × strType q [v]) ((shoreFamily M).Tup sort × strType q [v]) ℂ) E with hG1
    have hWhW : Wᴴ * W = besideTo M ([v] ++ realPow 1) ((fineLegs F) ++ [!v]) (v :: ((realPow 1 ++ (fineLegs F)) ++ [!v])) hWd
        ([v] ++ realPow 1) ((fineLegs F) ++ [!v]) (v :: ((realPow 1 ++ (fineLegs F)) ++ [!v])) hWd G1 S' := by
      rw [hW, besideTo_adjoint, besideTo_mul _ _ _ hWd _ _ _ hWc _ _ _ hWd _ _ Bᴴ S'
        (fun g => (hBh _).2) (fun g => (hS3 _).1), conjTranspose_conjTranspose, hBB', hS1, hS2]
    have hG1sq : G1 * G1 = G1 := by
      rw [hG1, besideTo_mul _ _ _ rfl _ _ _ rfl _ _ _ rfl _ _ _ _ (fun g => by rw [Matrix.one_mul, Matrix.mul_one])
        (fun g => (hE3 _).1), Matrix.one_mul, hE2]
    have hQsq : (Wᴴ * W) * (Wᴴ * W) = Wᴴ * W := by
      have hG1a : ActsCommute M sort ([v] ++ realPow 1) ([v] ++ realPow 1) G1 :=
        besideTo_acts' _ _ _ rfl _ _ _ rfl _ _ (actsCommute_one' M [v]) hE3
      rw [hWhW, besideTo_mul _ _ _ hWd _ _ _ hWd _ _ _ hWd _ _ _ _ (fun g => (hG1a _).2) (fun g => (hS3 _).1),
        hG1sq, hS2]
    have hWfix : W * Wᴴ * W = W := fixed_of_partialIsometry W hQsq
    have hVfix : V * Vᴴ * V = V := by
      refine fixed_of_partialIsometry V ?_
      rw [hVW, Matrix.mul_assoc, ← Matrix.mul_assoc Wᴴ, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hWfix]
    have hU1 : realPow 1 ++ ((fineLegs F) ++ [!v]) = (realPow 1 ++ (fineLegs F)) ++ [!v] := (List.append_assoc _ _ _).symm
    refine ⟨V * W, ?_, ?_, ?_, ?_⟩
    · -- the initial projection
      show (V * W)ᴴ * (V * W) = besideTo M [v] ((realPow 1 ++ fineLegs F) ++ [!v]) (v :: ((realPow 1 ++ fineLegs F) ++ [!v])) rfl
        [v] ((realPow 1 ++ fineLegs F) ++ [!v]) (v :: ((realPow 1 ++ fineLegs F) ++ [!v])) rfl 1
        (besideTo M (realPow 1 ++ fineLegs F) [!v] ((realPow 1 ++ fineLegs F) ++ [!v]) rfl (realPow 1 ++ fineLegs F) [!v]
          ((realPow 1 ++ fineLegs F) ++ [!v]) rfl
          (besideTo M (realPow 1) (fineLegs F) (realPow 1 ++ fineLegs F) rfl (realPow 1) (fineLegs F) (realPow 1 ++ fineLegs F)
            rfl E (fineProj F)) 1)
      have eA := besideTo_assoc (M := M) (realPow 1) (fineLegs F) [!v] (realPow 1 ++ fineLegs F) ((fineLegs F) ++ [!v])
        ((realPow 1 ++ fineLegs F) ++ [!v]) rfl hU1 rfl rfl
        (realPow 1) (fineLegs F) [!v] (realPow 1 ++ fineLegs F) ((fineLegs F) ++ [!v])
        ((realPow 1 ++ fineLegs F) ++ [!v]) rfl hU1 rfl rfl E (fineProj F) 1
      have eB := besideTo_assoc (M := M) [v] (realPow 1) ((fineLegs F) ++ [!v]) ([v] ++ realPow 1)
        ((realPow 1 ++ fineLegs F) ++ [!v]) (v :: ((realPow 1 ++ fineLegs F) ++ [!v])) hU1 rfl rfl hWd
        [v] (realPow 1) ((fineLegs F) ++ [!v]) ([v] ++ realPow 1)
        ((realPow 1 ++ fineLegs F) ++ [!v]) (v :: ((realPow 1 ++ fineLegs F) ++ [!v])) hU1 rfl rfl hWd 1 E S'
      rw [← eA, eB, ← hWhW, conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Vᴴ, hVW,
        hWfix]
    · -- the final projection
      show (V * W) * (V * W)ᴴ = besideTo M (realPow 1 ++ fineLegs F) [v, !v] ((realPow 1 ++ fineLegs F) ++ [v, !v]) rfl
        (realPow 1 ++ fineLegs F) [v, !v] ((realPow 1 ++ fineLegs F) ++ [v, !v]) rfl
        (besideTo M (realPow 1) (fineLegs F) (realPow 1 ++ fineLegs F) rfl (realPow 1) (fineLegs F) (realPow 1 ++ fineLegs F)
          rfl E (fineProj F)) 1
      have eC := besideTo_assoc (M := M) (realPow 1) (fineLegs F) [v, !v] (realPow 1 ++ fineLegs F) ((fineLegs F) ++ [v, !v])
        ((realPow 1 ++ fineLegs F) ++ [v, !v]) rfl hVc rfl rfl
        (realPow 1) (fineLegs F) [v, !v] (realPow 1 ++ fineLegs F) ((fineLegs F) ++ [v, !v])
        ((realPow 1 ++ fineLegs F) ++ [v, !v]) rfl hVc rfl rfl E (fineProj F) 1
      rw [← eC, conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc W, ← hVW, ← Matrix.mul_assoc,
        ← Matrix.mul_assoc, hVfix, hV, besideTo_adjoint,
        besideTo_mul _ _ _ hVc _ _ _ rfl _ _ _ hVc _ _ Eᴴ D'ᴴ (fun g => by rw [hE1]; exact (hE3 _).2)
          (fun g => (actsCommute_conjTranspose M hD3 _).1), hE1, hE2, hD2]
    · exact actsCommute_mul' M
        (besideTo_acts' _ _ _ hWd _ _ _ hWc _ _ hBh hS3) (besideTo_acts' _ _ _ rfl _ _ _ hVc _ _ hE3 hD3)
    · exact anchorRule_comp Y
        (besideTo_anchor Y hL1 _ _ _ hWd _ _ _ hWc _ _ hBhanc hS4 (fun g => (hBh _).2) (fun g => (hS3 _).1))
        (besideTo_anchor Y hL1 _ _ _ rfl _ _ _ hVc _ _ hE4 hD4 (fun g => (hE3 _).2) (fun g => (hD3 _).1))


/-- **The string returning to a place, beside a good projection**: `Q_{T T'} (E ⊠ 1) = E ⊠ Q_{T'}`, the left cut by
`p_y` carried across `E` by the agreement of the two actions of the place on its range. -/
theorem returning_beside {T T' : List Bool} {y : (shoreFamily M).Tup sort → ℂ}
    {E : Matrix ((shoreFamily M).Tup sort × strType q T) ((shoreFamily M).Tup sort × strType q T) ℂ}
    (hEa : ActsCommute M sort T T E)
    (hEy : adjLeft (shoreFamily M) sort y * E = adjRight (shoreFamily M) sort ((shoreKindCharts M).strCarrier T) y * E) :
    returning (shoreKindCharts M) sort y (T ++ T') * besideTo M T T' (T ++ T') rfl T T' (T ++ T') rfl E 1 =
      besideTo M T T' (T ++ T') rfl T T' (T ++ T') rfl E (returning (shoreKindCharts M) sort y T') := by
  unfold besideTo returning returnProj
  have k1 := (strConcat_adjLeft (K := shoreKindCharts M) (sort := sort) T T' y).symm
  have k2 := (strConcat_balance (K := shoreKindCharts M) (sort := sort) T T' y).symm
  have k3 := (strConcat_adjRight (shoreKindCharts M) sort T T' y).symm
  set ε := strConcat (shoreKindCharts M) sort T T' with hε
  calc adjLeft (shoreFamily M) sort y * adjRight (shoreFamily M) sort ((shoreKindCharts M).strCarrier (T ++ T')) y *
        (ε * (E ⊗ₖ (1 : Matrix ((shoreFamily M).Tup sort × strType q T') ((shoreFamily M).Tup sort × strType q T') ℂ)) * εᴴ)
      = ε * ((adjLeft (shoreFamily M) sort y * E) ⊗ₖ
          adjRight (shoreFamily M) sort ((shoreKindCharts M).strCarrier T') y) * εᴴ := by
        rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mul_assoc _ _ ε, k3, ← Matrix.mul_assoc, k1,
          Matrix.mul_assoc ε, Matrix.mul_assoc ε, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul,
          Matrix.mul_one, Matrix.mul_one]
    _ = ε * ((adjRight (shoreFamily M) sort ((shoreKindCharts M).strCarrier T) y ⊗ₖ
          (1 : Matrix ((shoreFamily M).Tup sort × strType q T') ((shoreFamily M).Tup sort × strType q T') ℂ)) *
          (E ⊗ₖ adjRight (shoreFamily M) sort ((shoreKindCharts M).strCarrier T') y)) * εᴴ := by
        rw [hEy, ← Matrix.mul_kronecker_mul, Matrix.one_mul]
    _ = _ := by
        rw [← Matrix.mul_assoc ε, k2, Matrix.mul_assoc ε, ← Matrix.mul_kronecker_mul, Matrix.one_mul]


include lxfer in
set_option maxHeartbeats 1600000 in
/-- **(K6) of Lemma 15.55, a fine string between two legs**, at the passages of Lemma 15.39: a fine string `X` of lifts
of single wires at places, between the legs `V` and `Vᵛ` (or `Vᵛ` and `V`), cut at a place `c₁`, is `X` beside the
doubled wire at `c₁`, by a unitary that commutes with the two actions and with the passages of the lift of an object
of grade zero at a place. -/
theorem fineString_betweenLegs {pc : (shoreFamily M).Tup sort → ℂ} (hpc : IsPlace M sort pc)
    {X : GradeZeroRange M d sort pc (fun T => bothSidesFP M xfer roots conj keep positive d sort hpc (padded T))}
    (Y : Lifted X) (F : List (FineComp M d sort)) (y : (shoreFamily M).Tup sort → ℂ)
    (hF : IsWireString M xfer roots conj keep positive d F) (hy : IsPlace M sort y) (v : Bool) :
    ∃ Ψ : Matrix ((shoreFamily M).Tup sort × strType q (fineLegs F ++ [v, !v]))
        ((shoreFamily M).Tup sort × strType q (v :: (fineLegs F ++ [!v]))) ℂ,
      let dom := returning (shoreKindCharts M) sort y (v :: (fineLegs F ++ [!v])) *
        (strConcatTo (shoreKindCharts M) sort [v] (fineLegs F ++ [!v]) (v :: (fineLegs F ++ [!v])) rfl *
          ((1 : Matrix ((shoreFamily M).Tup sort × strType q [v]) ((shoreFamily M).Tup sort × strType q [v]) ℂ) ⊗ₖ
            (strConcat (shoreKindCharts M) sort (fineLegs F) [!v] *
              (fineProj F ⊗ₖ (1 : Matrix ((shoreFamily M).Tup sort × strType q [!v])
                ((shoreFamily M).Tup sort × strType q [!v]) ℂ)) *
              (strConcat (shoreKindCharts M) sort (fineLegs F) [!v])ᴴ)) *
          (strConcatTo (shoreKindCharts M) sort [v] (fineLegs F ++ [!v]) (v :: (fineLegs F ++ [!v])) rfl)ᴴ)
      let cod := strConcat (shoreKindCharts M) sort (fineLegs F) [v, !v] *
        (fineProj F ⊗ₖ returning (shoreKindCharts M) sort y [v, !v]) *
        (strConcat (shoreKindCharts M) sort (fineLegs F) [v, !v])ᴴ
      Ψᴴ * Ψ = dom ∧ Ψ * Ψᴴ = cod ∧
      ActsCommute M sort (v :: (fineLegs F ++ [!v])) (fineLegs F ++ [v, !v]) Ψ ∧
      anchorRule Y (v :: (fineLegs F ++ [!v])) (fineLegs F ++ [v, !v]) Ψ := by
  have hR := stringPass_capConcat M (transfer_finitePowerRays M xfer roots conj keep positive 0 0)
  have hC := colCut_capConcat_place M xfer roots conj keep positive
  have hL1 := bothSides_rule_L1 M xfer roots conj keep positive d hR hC hpc Y
  have hL4 := rule_L4_shore lxfer xfer roots conj keep positive hpc Y
  obtain ⟨Dm, hD1, hD2, hD3, hD4⟩ := betweenLegs_wireString M lxfer xfer roots conj keep positive d hpc Y v F hF
  obtain ⟨hF1, hF2, hF3, hF4, hF5⟩ := goodProj_fineString M xfer roots conj keep positive d Y hL1 hL4 F hF
  have hcen := (isPlace_letterFacts M sort y hy).2.1
  -- the strings returning to the place `y`
  have hQ : ∀ T : List Bool, (returning (shoreKindCharts M) sort y T)ᴴ = returning (shoreKindCharts M) sort y T ∧
      returning (shoreKindCharts M) sort y T * returning (shoreKindCharts M) sort y T =
        returning (shoreKindCharts M) sort y T :=
    fun T => returning_proj_at (bothSidesFP M xfer roots conj keep positive d sort hy T)
  have hQa : ∀ T : List Bool, ActsCommute M sort T T (returning (shoreKindCharts M) sort y T) := fun T η =>
    returning_comm (shoreKindCharts M) sort y T hcen η
  have hQanc : ∀ T : List Bool, anchorRule Y T T (returning (shoreKindCharts M) sort y T) := fun T =>
    hL4 T _ (kindList_returning_realisable M xfer roots conj keep sort positive hy T) (hQ T).2 (hQa T)
  -- a map commuting with the two actions commutes with the strings returning to the place
  have hcomm : ∀ (T T' : List Bool) (f : Matrix ((shoreFamily M).Tup sort × strType q T') ((shoreFamily M).Tup sort × strType q T) ℂ),
      ActsCommute M sort T T' f →
        f * returning (shoreKindCharts M) sort y T = returning (shoreKindCharts M) sort y T' * f := by
    intro T T' f hf
    unfold returning returnProj
    rw [← Matrix.mul_assoc, (hf y).1, Matrix.mul_assoc, (hf y).2, ← Matrix.mul_assoc]
  set Q := returning (shoreKindCharts M) sort y (v :: (fineLegs F ++ [!v])) with hQdef
  refine ⟨Dm * Q, ?_, ?_, actsCommute_mul' M (hQa _) hD3, anchorRule_comp Y (hQanc _) hD4⟩
  · -- the initial projection
    have hIa : ActsCommute M sort (v :: (fineLegs F ++ [!v])) (v :: (fineLegs F ++ [!v]))
        (besideTo M [v] (fineLegs F ++ [!v]) (v :: (fineLegs F ++ [!v])) rfl
          [v] (fineLegs F ++ [!v]) (v :: (fineLegs F ++ [!v])) rfl 1
          (besideTo M (fineLegs F) [!v] (fineLegs F ++ [!v]) rfl (fineLegs F) [!v] (fineLegs F ++ [!v]) rfl
            (fineProj F) 1)) :=
      besideTo_acts' _ _ _ rfl _ _ _ rfl _ _ (actsCommute_one' M [v])
        (besideTo_acts' _ _ _ rfl _ _ _ rfl _ _ hF3 (actsCommute_one' M [!v]))
    show (Dm * Q)ᴴ * (Dm * Q) = Q * besideTo M [v] (fineLegs F ++ [!v]) (v :: (fineLegs F ++ [!v])) rfl
          [v] (fineLegs F ++ [!v]) (v :: (fineLegs F ++ [!v])) rfl 1
          (besideTo M (fineLegs F) [!v] (fineLegs F ++ [!v]) rfl (fineLegs F) [!v] (fineLegs F ++ [!v]) rfl
            (fineProj F) 1)
    rw [conjTranspose_mul, (hQ _).1, Matrix.mul_assoc, ← Matrix.mul_assoc Dmᴴ, hD1, hcomm _ _ _ hIa,
      ← Matrix.mul_assoc, (hQ _).2]
  · -- the final projection
    show (Dm * Q) * (Dm * Q)ᴴ = besideTo M (fineLegs F) [v, !v] (fineLegs F ++ [v, !v]) rfl (fineLegs F) [v, !v]
      (fineLegs F ++ [v, !v]) rfl (fineProj F) (returning (shoreKindCharts M) sort y [v, !v])
    rw [conjTranspose_mul, (hQ _).1, Matrix.mul_assoc, ← Matrix.mul_assoc Q, (hQ _).2, ← Matrix.mul_assoc,
      hcomm _ _ _ hD3, Matrix.mul_assoc, hD2]
    exact returning_beside M hF3 (hF5 y hy)

end Corner

end Concrete

end SymPlGH.Paper.Section15Steps
