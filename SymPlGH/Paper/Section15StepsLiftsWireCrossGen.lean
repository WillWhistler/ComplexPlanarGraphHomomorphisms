module

public import SymPlGH.Paper.Section15StepsSingleLiftsStatements
public import SymPlGH.Paper.Section15StepsLiftsCrossSingle
public import SymPlGH.Paper.Section15StepsLiftsInverseRange
public import SymPlGH.Paper.Section15StepsLiftsNatural
public import SymPlGH.Paper.Section15StepsLiftsRealUnitPass
public import SymPlGH.Paper.Section15StepsLiftsLetterString
public import SymPlGH.Paper.Section15StepsLiftsPlacesShore
public import SymPlGH.Paper.Section15StepsLiftsHostSupplyKeeps
public import SymPlGH.Paper.Section15StepsLiftsOfMaps
public import SymPlGH.Paper.Section15StepsLiftsCrossLawsGen
public import SymPlGH.Paper.Section15StepsLiftsCrossSingleGen
public import SymPlGH.Paper.Section15StepsLiftsFinePasses39Gen
public import SymPlGH.Paper.Section15StepsLiftsHostSupplyKeepsGen
public import SymPlGH.Paper.Section15StepsLiftsInverseRangeGen
public import SymPlGH.Paper.Section15StepsLiftsLawsGen
public import SymPlGH.Paper.Section15StepsLiftsLetterStringGen
public import SymPlGH.Paper.Section15StepsLiftsNaturalGen
public import SymPlGH.Paper.Section15StepsLiftsOfMapsGen
public import SymPlGH.Paper.Section15StepsLiftsOfMapsPassageGen
public import SymPlGH.Paper.Section15StepsLiftsPassingGen
public import SymPlGH.Paper.Section15StepsLiftsPlacesShoreGen
public import SymPlGH.Paper.Section15StepsLiftsRealUnitPassGen
public import SymPlGH.Paper.Section15StepsSingleLiftsStatementsGen
public import SymPlGH.Paper.Section15StepsLiftsWireCross
public import SymPlGH.Paper.Section15DualLegPlaceLaws

/-!
# Section 15.11, Lemma 15.54 ((10j)): one single-wire lift passes another, for charts with either leg

The declarations of `Section15StepsLiftsWireCross` that depend on the charts of the wires, restated for any charts `K`
over the coarse label wires of the shores (the charts of the shore and those with the legs exchanged, Lemma 15.17(a)), whose legs obey the laws at the place (`LegPlaceLaws`). Each name carries the suffix `Gen`.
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

section Generic

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {charts : DoubleHadamardCharts D.presentation pair.rightSupport pair.leftSupport}
  {M : pair.ShoreMatrices C finite charts} {K : KindCharts (FramedCyclicPresentation.localPalette D period) (shoreFamily M) q} {N : ℕ}
  {sort : Fin (N + 1) → Bool} {pc pc' : CodeFamily.Tup (shoreFamily M) sort → ℂ}
  {Xo Xo' Xo'' Yo : Type} [Fintype Xo] [DecidableEq Xo] [Fintype Xo'] [DecidableEq Xo'] [Fintype Xo'']
  [DecidableEq Xo''] [Fintype Yo] [DecidableEq Yo]
  {cX : ∀ T : List Bool, Matrix ((CodeFamily.Tup (shoreFamily M) sort × strType q (padded T)) × Xo)
    (Xo × (CodeFamily.Tup (shoreFamily M) sort × strType q (padded T))) ℂ}
  {cX' : ∀ T : List Bool, Matrix ((CodeFamily.Tup (shoreFamily M) sort × strType q (padded T)) × Xo')
    (Xo' × (CodeFamily.Tup (shoreFamily M) sort × strType q (padded T))) ℂ}
  {cX'' : ∀ T : List Bool, Matrix ((CodeFamily.Tup (shoreFamily M) sort × strType q (padded T)) × Xo'')
    (Xo'' × (CodeFamily.Tup (shoreFamily M) sort × strType q (padded T))) ℂ}
  {cY : ∀ T : List Bool, Matrix ((CodeFamily.Tup (shoreFamily M) sort × strType q (padded T)) × Yo)
    (Yo × (CodeFamily.Tup (shoreFamily M) sort × strType q (padded T))) ℂ}

local notation "G" => CodeFamily.Tup (shoreFamily M) sort

/-- **The lift of a nonzero vector is not zero**: on the leg `H` its padding `ψ (u ⊗ 1)` inserts the vector. -/
theorem placeLift_vector_ne_zeroGen (hpc : IsPlace M sort pc) (L : LegPlaceLaws K sort pc) (Y : PlaceLiftGen (K := K) (pc := pc) Xo cX) {v : Xo → ℂ}
    (hv : v ≠ 0) {u : Matrix Y.Λ.L G ℂ} (hu : IsLiftedVectorGen (K := K) Y v u) [Nonempty (G × strType q [false])] : u ≠ 0 := by
  have : Nonempty G := ⟨(‹Nonempty (G × strType q [false])›.some).1⟩
  obtain ⟨-, -, -, -, hcap⟩ := isPlace_legsGen (K := K) hpc L
  exact isLiftedVector_ne_zeroGen (K := K) Y hu (legHs_ne_zero_of_capGen (K := K) (shore_size_ne_zero M) hcap) hv

/-- **Lifts compose**: the composite of lifts is a lift of the composite. -/
theorem isLiftOf_comp_liftGen {Y : PlaceLiftGen (K := K) (pc := pc) Xo cX} {Y' : PlaceLiftGen (K := K) (pc := pc) Xo' cX'}
    {Y'' : PlaceLiftGen (K := K) (pc := pc) Xo'' cX''} {f : Matrix Xo' Xo ℂ} {g : Matrix Xo'' Xo' ℂ}
    {fl : Matrix Y'.Λ.L Y.Λ.L ℂ} {gl : Matrix Y''.Λ.L Y'.Λ.L ℂ} (hf : IsLiftOfGen (K := K) Y Y' f fl) (hg : IsLiftOfGen (K := K) Y' Y'' g gl) :
    IsLiftOfGen (K := K) Y Y'' (g * f) (gl * fl) := by
  refine ⟨fun η => ⟨?_, ?_⟩, ?_, ?_⟩
  · rw [Matrix.mul_assoc, (hf.1 η).1, ← Matrix.mul_assoc, (hg.1 η).1, Matrix.mul_assoc]
  · rw [Matrix.mul_assoc, (hf.1 η).2, ← Matrix.mul_assoc, (hg.1 η).2, Matrix.mul_assoc]
  · have e1 : (g * f) ⊗ₖ (1 : Matrix (G × strType q [true]) (G × strType q [true]) ℂ) =
        (g ⊗ₖ (1 : Matrix (G × strType q [true]) (G × strType q [true]) ℂ)) *
          (f ⊗ₖ (1 : Matrix (G × strType q [true]) (G × strType q [true]) ℂ)) := by
      rw [← Matrix.mul_kronecker_mul, Matrix.mul_one]
    have e2 : (1 : Matrix (G × strType q [true]) (G × strType q [true]) ℂ) ⊗ₖ (gl * fl) =
        ((1 : Matrix (G × strType q [true]) (G × strType q [true]) ℂ) ⊗ₖ gl) *
          ((1 : Matrix (G × strType q [true]) (G × strType q [true]) ℂ) ⊗ₖ fl) := by
      rw [← Matrix.mul_kronecker_mul, Matrix.mul_one]
    rw [e1, e2, ← Matrix.mul_assoc, hg.2.1, Matrix.mul_assoc, hf.2.1, Matrix.mul_assoc]
  · rw [← Matrix.mul_one (1 : Matrix (G × strType q [false]) (G × strType q [false]) ℂ), Matrix.mul_kronecker_mul,
      Matrix.mul_one, ← Matrix.mul_assoc, hg.2.2, Matrix.mul_assoc, hf.2.2, ← Matrix.mul_assoc,
      ← Matrix.mul_kronecker_mul, Matrix.mul_one]

/-- **The lift of an isometry is an isometry**: `ι^{♮*} ι^♮` lifts `ι^* ι = 1`, and the lift is unique. -/
theorem isLiftOf_isometryGen (hpc : IsPlace M sort pc) (L : LegPlaceLaws K sort pc) {Y : PlaceLiftGen (K := K) (pc := pc) Xo cX}
    {Y' : PlaceLiftGen (K := K) (pc := pc) Xo' cX'} {f : Matrix Xo' Xo ℂ} (hiso : fᴴ * f = 1) {fl : Matrix Y'.Λ.L Y.Λ.L ℂ}
    (hfl : IsLiftOfGen (K := K) Y Y' f fl) : flᴴ * fl = 1 := by
  have h1 : IsLiftOfGen (K := K) Y Y (fᴴ * f) (flᴴ * fl) := isLiftOf_comp_liftGen (K := K) hfl (isLiftOf_adjointGen (K := K) (L := L) hpc hfl)
  rw [hiso] at h1
  refine isLiftOf_uniqueGen (K := K) (L := L) hpc h1 ⟨fun η => ⟨by rw [Matrix.one_mul, Matrix.mul_one], by rw [Matrix.one_mul, Matrix.mul_one]⟩,
    ?_, ?_⟩ <;>
  rw [Matrix.one_kronecker_one, Matrix.one_kronecker_one, Matrix.mul_one, Matrix.one_mul]

/-- **At a place the passage through the empty string is the identification.** -/
theorem liftPassage_empty_of_placeGen (hpc : IsPlace M sort pc) (L : LegPlaceLaws K sort pc) (Y : PlaceLiftGen (K := K) (pc := pc) Xo cX) :
    liftPassage_empty_statementGen (K := K) Y := by
  obtain ⟨lnum, rnum, hsl, hsr, a, b, ha, hb, rfl⟩ := hpc
  exact liftPassage_empty_shoreGen (K := K) (L := L) M hsl hsr ha hb Y

/-- **`c_{X,Y}` carries the lifted unit of `Y` across**, for a lift whose passage through `T_Y` commutes with the
range projection of the realisation and passes the realised units: `c_{X,Y} (1 ⊗ u) = u ⊗ 1`. -/
theorem liftCross_carries_right_unit_of_relGen (Y₁ : PlaceLiftGen (K := K) (M := M) (sort := sort) (pc := pc) Xo cX)
    (Y₂ : PlaceLiftGen (K := K) (M := M) (sort := sort) (pc := pc') Yo cY) (n : ℕ)
    (ρ : Matrix (G × strType q (realPow n)) Y₂.Λ.L ℂ) (ν : ℝ) (v : Yo → ℂ) (hρ : IsUnitRealisationGen (K := K) Y₂ v n ρ ν)
    (hrel : relRuleGen (K := K) Y₁ (realPow n) ((ν : ℂ)⁻¹ • (ρ * ρᴴ)))
    (hpass : LiftPassesUnchangedGen (K := K) Y₁ (realPow n) (realUnitPowGen (K := K) M sort pc' n)) (u₂ : Matrix Y₂.Λ.L G ℂ)
    (hu₂ : IsLiftedVectorGen (K := K) Y₂ v u₂) :
    liftCrossGen (K := K) Y₁ Y₂ n ρ ν * ((1 : Matrix Y₁.Λ.L Y₁.Λ.L ℂ) ⊗ₖ u₂) *
        (Matrix.of fun (p : Y₁.Λ.L × G) (x : Y₁.Λ.L) => if p.1 = x then (1 : ℂ) else 0) =
      (u₂ ⊗ₖ (1 : Matrix Y₁.Λ.L Y₁.Λ.L ℂ)) * balanceWith sort (listRight (shoreFamily M) sort) Y₁.Λ.bim.l *
        (Matrix.of fun (p : G × Y₁.Λ.L) (x : Y₁.Λ.L) => if p.2 = x then (1 : ℂ) else 0) := by
  obtain ⟨hreal, hu⟩ := hρ
  obtain ⟨c, hc, hρu⟩ := hu u₂ hu₂
  have hν' : (ν : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hreal.1)
  have hc' : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hc)
  set E := (ν : ℂ)⁻¹ • (ρ * ρᴴ) with hE
  set U₀ := realUnitPowGen (K := K) M sort pc' n with hU₀
  have hEU : ρᴴ * (E * U₀) = ((ν : ℂ) / c) • u₂ := by
    have k : ρᴴ * (ρ * u₂) = (c : ℂ) • (ρᴴ * (E * U₀)) := by rw [hρu, Matrix.mul_smul]
    rw [← Matrix.mul_assoc, hreal.2.1, Matrix.smul_mul, Matrix.one_mul] at k
    rw [show ρᴴ * (E * U₀) = (c : ℂ)⁻¹ • ((c : ℂ) • (ρᴴ * (E * U₀))) by
      rw [smul_smul, inv_mul_cancel₀ hc', one_smul], ← k, smul_smul, div_eq_mul_inv, mul_comm]
  have hpass' := hpass
  unfold LiftPassesUnchangedGen at hpass'
  unfold liftCrossGen
  rw [Matrix.smul_mul, Matrix.smul_mul]
  calc (ν : ℂ)⁻¹ • ((ρᴴ ⊗ₖ (1 : Matrix Y₁.Λ.L Y₁.Λ.L ℂ)) * Y₁.R (realPow n) * ((1 : Matrix Y₁.Λ.L Y₁.Λ.L ℂ) ⊗ₖ ρ) *
        ((1 : Matrix Y₁.Λ.L Y₁.Λ.L ℂ) ⊗ₖ u₂) *
        (Matrix.of fun (p : Y₁.Λ.L × G) (x : Y₁.Λ.L) => if p.1 = x then (1 : ℂ) else 0))
      = ((ν : ℂ)⁻¹ * c) • ((ρᴴ ⊗ₖ (1 : Matrix Y₁.Λ.L Y₁.Λ.L ℂ)) *
          ((Y₁.R (realPow n) * ((1 : Matrix Y₁.Λ.L Y₁.Λ.L ℂ) ⊗ₖ E))) * (((1 : Matrix Y₁.Λ.L Y₁.Λ.L ℂ) ⊗ₖ U₀) *
          (Matrix.of fun (p : Y₁.Λ.L × G) (x : Y₁.Λ.L) => if p.1 = x then (1 : ℂ) else 0))) := by
        rw [Matrix.mul_assoc _ ((1 : Matrix Y₁.Λ.L Y₁.Λ.L ℂ) ⊗ₖ ρ), ← Matrix.mul_kronecker_mul, Matrix.one_mul, hρu,
          Matrix.kronecker_smul, Matrix.mul_smul, Matrix.smul_mul, smul_smul,
          show (1 : Matrix Y₁.Λ.L Y₁.Λ.L ℂ) ⊗ₖ (E * U₀) =
            ((1 : Matrix Y₁.Λ.L Y₁.Λ.L ℂ) ⊗ₖ E) * ((1 : Matrix Y₁.Λ.L Y₁.Λ.L ℂ) ⊗ₖ U₀) by
            rw [← Matrix.mul_kronecker_mul, Matrix.one_mul]]
        simp only [Matrix.mul_assoc]
    _ = ((ν : ℂ)⁻¹ * c) • (((ρᴴ * (E * U₀)) ⊗ₖ (1 : Matrix Y₁.Λ.L Y₁.Λ.L ℂ)) *
          balanceWith sort (listRight (shoreFamily M) sort) Y₁.Λ.bim.l *
          (Matrix.of fun (p : G × Y₁.Λ.L) (x : Y₁.Λ.L) => if p.2 = x then (1 : ℂ) else 0)) := by
        rw [hrel, ← Matrix.mul_assoc (ρᴴ ⊗ₖ _), Matrix.mul_assoc _ (Y₁.R (realPow n)),
          ← Matrix.mul_assoc (Y₁.R (realPow n)), hpass']
        simp only [← Matrix.mul_assoc]
        rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.one_mul,
          Matrix.mul_assoc ρᴴ]
    _ = _ := by
        rw [hEU, Matrix.smul_kronecker, Matrix.smul_mul, Matrix.smul_mul, smul_smul]
        refine smul_eq_self_of _ _ ?_
        field_simp

end Generic

section Shore

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {charts : DoubleHadamardCharts D.presentation pair.rightSupport pair.leftSupport}
  {M : pair.ShoreMatrices C finite charts} {K : KindCharts (FramedCyclicPresentation.localPalette D period) (shoreFamily M) q} {d : FineCodeData M.X charts.right charts.left} {N : ℕ}
  {sort : Fin (N + 1) → Bool} {pc pc' : CodeFamily.Tup (shoreFamily M) sort → ℂ}
  {FP : ∀ T : List Bool, FinePasses K sort (shoreFineWires M d) pc (padded T)}
  {Yo : Type} [Fintype Yo] [DecidableEq Yo]
  {cY : ∀ T : List Bool, Matrix ((CodeFamily.Tup (shoreFamily M) sort × strType q (padded T)) × Yo)
    (Yo × (CodeFamily.Tup (shoreFamily M) sort × strType q (padded T))) ℂ}

local notation "G" => CodeFamily.Tup (shoreFamily M) sort

/-- **The range rule for the realisation of a lift** (Lemma 15.54, from (10i)): the projection
`J_Q = ν_Q⁻¹ ρ_Q ρ_Q^*` is realisable, commutes with the two actions and fixes the realised unit `𝗎_{c'}`, which the
lift `P` passes unchanged; so `R^c_{D,T_Q}` commutes with `J_Q`. -/
theorem relRule_of_rangeRuleGen {pcL : CodeFamily.Tup (shoreFamily M) sort → ℂ} (L : LegPlaceLaws K sort pcL) {b : Bool} {Pw : LiftedStringGen (K := K) (FP := FP) [(b, false)]} (hrange : rangeRule_statementGen (K := K) b Pw)
    {Qw : PlaceLiftGen (K := K) (M := M) (sort := sort) (pc := pc') Yo cY} {ρ : Matrix (G × strType q (realPow 1)) Qw.Λ.L ℂ}
    {ν : ℝ} (h : IsRealisationGen (K := K) Qw 1 ρ ν) (y : G → ℂ)
    (hy : ∀ η, (shoreFamily M).frameProd sort y η = (shoreFamily M).frameProd sort η y)
    (hJU : ((ν : ℂ)⁻¹ • (ρ * ρᴴ)) * realUnitPowGen (K := K) M sort y 1 = realUnitPowGen (K := K) M sort y 1)
    (hU0 : realUnitPowGen (K := K) M sort y 1 ≠ 0) (hpass : LiftPassesUnchangedGen (K := K) Pw (realPow 1) (realUnitPowGen (K := K) M sort y 1)) :
    relRuleGen (K := K) Pw (realPow 1) ((ν : ℂ)⁻¹ • (ρ * ρᴴ)) :=
  hrange (realPow 1) _ _ h.2.2.2 (realisation_proj_herm ρ ν) (realisation_idem ρ ν (ne_of_gt h.1) h.2.1)
    (fun η => ⟨(realisation_commGen (K := K) h η).1, (realisation_commGen (K := K) h η).2.2.1⟩) hU0
    (fun η => realUnitPow_listLeftGen (K := K) y 1 η)
    (fun η => by rw [realUnitPow_oneGen (K := K)]; exact realUnit_listRightGen (K := K) (L := L) y hy η) hJU hpass

/-- **Lemma 15.54, the laws of `c_{P,Q}` and (PR1).** For the lift `P` of a single wire at the place `c`, with the
range rule (10i) and (L1), passing the realised unit `𝗎_{c'}` of the place `c'` and passing `T_Q` by its lifted unit,
and a realisation `ρ_Q` of the lift `Q` of a single wire at `c'` that carries its lifted unit to a positive multiple
of `𝗎_{c'}`: `c_{P,Q}` is a unitary from `P ⊗_𝒩 Q` onto `Q ⊗_𝒩 P` commuting with the two actions, with
`R^c_{D,T_Q} (1 ⊗ ρ_Q) = (ρ_Q ⊗ 1) c_{P,Q}`, and it carries both lifted units across. -/
theorem wireCross_lawsGen {b b' : Bool} {pc' : G → ℂ}
    {FP' : ∀ T : List Bool, FinePasses K sort (shoreFineWires M d) pc' (padded T)}
    (hpc : IsPlace M sort pc) (L : LegPlaceLaws K sort pc) (hpc' : IsPlace M sort pc') (L' : LegPlaceLaws K sort pc')
    (Pw : LiftedStringGen (K := K) (FP := FP) [(b, false)]) (Qw : LiftedStringGen (K := K) (FP := FP') [(b', false)])
    (hrange : rangeRule_statementGen (K := K) b Pw) (hL1 : rule_L1Gen (K := K) Pw)
    (hunit : LiftPassesUnchangedGen (K := K) Pw realString (realUnit K sort pc'))
    (hvec : ∀ uP, IsLiftedVectorGen (K := K) Pw (fun _ => 1) uP → LiftedVectorPassesGen (K := K) Pw uP (realPow 1))
    [Nonempty (G × strType q [false])]
    (ρ : Matrix (G × strType q (realPow 1)) Qw.Λ.L ℂ) (ν : ℝ)
    (hρ : IsUnitRealisationGen (K := K) Qw (fun _ => 1) 1 ρ ν)
    (hU : ∃ u, IsLiftedVectorGen (K := K) Qw (fun _ => 1) u ∧ ∃ c : ℝ, 0 < c ∧ ρ * u = (c : ℂ) • realUnitPowGen (K := K) M sort pc' 1) :
    let c := liftCrossGen (K := K) Pw Qw 1 ρ ν
    relRuleGen (K := K) Pw (realPow 1) ((ν : ℂ)⁻¹ • (ρ * ρᴴ)) ∧
    cᴴ * c = balanceWith sort Pw.Λ.bim.r Qw.Λ.bim.l ∧ c * cᴴ = balanceWith sort Qw.Λ.bim.r Pw.Λ.bim.l ∧
    (∀ η, c * (Pw.Λ.bim.l η ⊗ₖ (1 : Matrix Qw.Λ.L Qw.Λ.L ℂ)) = (Qw.Λ.bim.l η ⊗ₖ (1 : Matrix Pw.Λ.L Pw.Λ.L ℂ)) * c ∧
      c * ((1 : Matrix Pw.Λ.L Pw.Λ.L ℂ) ⊗ₖ Qw.Λ.bim.r η) = ((1 : Matrix Qw.Λ.L Qw.Λ.L ℂ) ⊗ₖ Pw.Λ.bim.r η) * c) ∧
    Pw.R (realPow 1) * ((1 : Matrix Pw.Λ.L Pw.Λ.L ℂ) ⊗ₖ ρ) * balanceWith sort Pw.Λ.bim.r Qw.Λ.bim.l =
      (ρ ⊗ₖ (1 : Matrix Pw.Λ.L Pw.Λ.L ℂ)) * c ∧
    (∀ uP uQ, IsLiftedVectorGen (K := K) Pw (fun _ => 1) uP → IsLiftedVectorGen (K := K) Qw (fun _ => 1) uQ →
      c * ((1 : Matrix Pw.Λ.L Pw.Λ.L ℂ) ⊗ₖ uQ) *
          (Matrix.of fun (p : Pw.Λ.L × G) (x : Pw.Λ.L) => if p.1 = x then (1 : ℂ) else 0) =
        (uQ ⊗ₖ (1 : Matrix Pw.Λ.L Pw.Λ.L ℂ)) * balanceWith sort (listRight (shoreFamily M) sort) Pw.Λ.bim.l *
          (Matrix.of fun (p : G × Pw.Λ.L) (x : Pw.Λ.L) => if p.2 = x then (1 : ℂ) else 0) ∧
      c * (uP ⊗ₖ (1 : Matrix Qw.Λ.L Qw.Λ.L ℂ)) *
          (Matrix.of fun (p : G × Qw.Λ.L) (x : Qw.Λ.L) => if p.2 = x then (1 : ℂ) else 0) =
        ((1 : Matrix Qw.Λ.L Qw.Λ.L ℂ) ⊗ₖ uP) * balanceWith sort Qw.Λ.bim.r (listLeft (shoreFamily M) sort) *
          (Matrix.of fun (p : Qw.Λ.L × G) (x : Qw.Λ.L) => if p.1 = x then (1 : ℂ) else 0)) := by
  intro c
  obtain ⟨u, hu, κ, hκ, hρu⟩ := hU
  have hreal := hρ.1
  have hν0 : ν ≠ 0 := ne_of_gt hreal.1
  have hJU := realisation_fixes_unit ρ ν hν0 hreal.2.1 _ u κ hκ hρu
  have hv : (fun _ => (1 : ℂ) : stringWire d [(b', false)] → ℂ) ≠ 0 := by
    obtain ⟨x⟩ := FineCodeData.nonempty d b'
    intro h
    exact one_ne_zero (congrFun h (x, ()))
  have hu0 := placeLift_vector_ne_zeroGen (K := K) (L := L') hpc' Qw hv hu
  have hU0 := realUnit_ne_of_realisation ρ ν hν0 hreal.2.1 _ u hu0 κ hρu
  have hcen := (isPlace_letterFactsGen (K := K) _ _ _ hpc').2.1
  have hR0 := liftPassage_empty_of_placeGen (K := K) (L := L) hpc Pw
  have hpass1 := realUnitPow_passedGen (K := K) (L := L) Pw hL1 hR0 pc' hcen hunit 1
  have hrel := relRule_of_rangeRuleGen (K := K) (L := L) hrange hreal pc' hcen hJU hU0 hpass1
  obtain ⟨hRR, hRR', hRl, hRr, -⟩ := Pw.isPass (realPow 1)
  have laws := cross_laws Pw.Λ.bim.l Pw.Λ.bim.r Qw.Λ.bim.l Qw.Λ.bim.r (adjLeft (shoreFamily M) sort)
    (adjRight (shoreFamily M) sort (K.strCarrier (realPow 1))) Pw.Λ.bim.isRightActionOf
    isLeftActionOf_adjLeft (Pw.R (realPow 1)) ρ ν hν0 hRR hRR' hRl hRr hrel
    hreal.2.1 (fun η => (hreal.2.2.1 η).1) (fun η => (hreal.2.2.1 η).2) (fun η => (realisation_commGen (K := K) hreal η).2.1)
    (fun η => (realisation_commGen (K := K) hreal η).2.2.2)
  exact ⟨hrel, laws.1, laws.2.1, laws.2.2.1, laws.2.2.2, fun uP uQ huP huQ =>
    ⟨liftCross_carries_right_unit_of_relGen (K := K) Pw Qw 1 ρ ν _ hρ hrel hpass1 uQ huQ,
      liftCross_carries_left_unitGen (K := K) Pw Qw 1 ρ ν hreal uP (hvec uP huP)⟩⟩

end Shore

section Strings

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {charts : DoubleHadamardCharts D.presentation pair.rightSupport pair.leftSupport}
  {M : pair.ShoreMatrices C finite charts} {K : KindCharts (FramedCyclicPresentation.localPalette D period) (shoreFamily M) q} {d : FineCodeData M.X charts.right charts.left} {N : ℕ}
  {sort : Fin (N + 1) → Bool} {pc pc' : CodeFamily.Tup (shoreFamily M) sort → ℂ}
  {FPc : ∀ T : List Bool, FinePasses K sort (shoreFineWires M d) pc T}
  {Yo : Type} [Fintype Yo] [DecidableEq Yo]
  {cY : ∀ T : List Bool, Matrix ((CodeFamily.Tup (shoreFamily M) sort × strType q (padded T)) × Yo)
    (Yo × (CodeFamily.Tup (shoreFamily M) sort × strType q (padded T))) ℂ}

local notation "G" => CodeFamily.Tup (shoreFamily M) sort

/-- **Lemma 15.54 (PR2)**: the passage through a lift is natural for the lifted maps of `𝔉₁` of the strings that
pass, `c_{X',Q} (f^♮ ⊗ 1) = (1 ⊗ f^♮) c_{X,Q}`: the lifted maps commute with the passages through every string
(15.passingnat). -/
theorem wireCross_pass_naturalGen (hpc : IsPlace M sort pc) (L : LegPlaceLaws K sort pc) (h39 : FinePasses39Gen (K := K) M d sort pc FPc)
    (Qw : PlaceLiftGen (K := K) (M := M) (sort := sort) (pc := pc') Yo cY) (ρ : Matrix (G × strType q (realPow 1)) Qw.Λ.L ℂ)
    (ν : ℝ) (Lw L' : List FineLetter) (Y : LiftedStringGen (K := K) (FP := fun T => FPc (padded T)) Lw)
    (Y' : LiftedStringGen (K := K) (FP := fun T => FPc (padded T)) L') (f : Matrix (stringWire d L') (stringWire d Lw) ℂ)
    (fl : Matrix Y'.Λ.L Y.Λ.L ℂ) (hf : FineMapGen (K := K) M d sort pc (fun T => FPc (padded T)) Lw L' f)
    (hfl : IsLiftOfGen (K := K) Y Y' f fl) :
    liftCrossGen (K := K) Y' Qw 1 ρ ν * (fl ⊗ₖ (1 : Matrix Qw.Λ.L Qw.Λ.L ℂ)) =
      ((1 : Matrix Qw.Λ.L Qw.Λ.L ℂ) ⊗ₖ fl) * liftCrossGen (K := K) Y Qw 1 ρ ν :=
  liftCross_natural_leftGen (K := K) Y Y' Qw fl (fun T => isLiftOf_passageGen (K := K) (L := L) hpc hfl T (FineMapGen.stringNatural (K := K) h39 hf T)) 1 ρ ν

/-- **Lemma 15.54 (PR3)**: for an object `X` of grade zero, the range of a projection on the string `X.word`, the
passage of its lift through `Q` is the restriction of the passage of the lift of the string by the lift of the
inclusion: `c_{X,Q} = (1 ⊗ ι^{♮*}) c_{X.word,Q} (ι^♮ ⊗ 1)`. -/
theorem wireCross_rangeGen {hl : (FramedCyclicPresentation.localPalette D period).leftOrder ∣ M.X.palette.leftOrder}
    {hr : (FramedCyclicPresentation.localPalette D period).rightOrder ∣ M.X.palette.rightOrder}
    (xfer : SymPlGH.Evaluation.Odd.Record.FineToLocal D period M.X hl hr)
    (conj : D.presentation.field.K →+* D.presentation.field.K)
    (keep : ∀ a, D.presentation.field.complexEmbedding (conj a) = star (D.presentation.field.complexEmbedding a))
    (hpc : IsPlace M sort pc) (L : LegPlaceLaws K sort pc)
    (Qw : PlaceLiftGen (K := K) (M := M) (sort := sort) (pc := pc') Yo cY) (ρ : Matrix (G × strType q (realPow 1)) Qw.Λ.L ℂ)
    (ν : ℝ) (X : GradeZeroRangeGen (K := K) M d sort pc (fun T => FPc (padded T))) (Y : LiftedGen (K := K) X)
    (Yx : LiftedStringGen (K := K) (FP := fun T => FPc (padded T)) X.word) (il : Matrix Yx.Λ.L Y.Λ.L ℂ)
    (hil : IsLiftOfGen (K := K) Y Yx X.incl il) :
    liftCrossGen (K := K) Y Qw 1 ρ ν = ((1 : Matrix Qw.Λ.L Qw.Λ.L ℂ) ⊗ₖ ilᴴ) * liftCrossGen (K := K) Yx Qw 1 ρ ν *
      (il ⊗ₖ (1 : Matrix Qw.Λ.L Qw.Λ.L ℂ)) := by
  have hk := GradeZeroRangeGen.keepsAll (K := K) xfer conj keep X
  have hT : ∀ T : List Bool,
      cutStringThroughGen (K := K) (M := M) (d := d) (sort := sort) (pc := pc) (FP := fun T => FPc (padded T)) T X.word *
          (X.incl ⊗ₖ (1 : Matrix (G × strType q (padded T)) (G × strType q (padded T)) ℂ)) =
        ((1 : Matrix (G × strType q (padded T)) (G × strType q (padded T)) ℂ) ⊗ₖ X.incl) * X.pass T := by
    intro T
    have hkT := hk T
    rw [GradeZeroRangeGen.pass_eq_cut (K := K)]
    calc cutStringThroughGen (K := K) (M := M) (d := d) (sort := sort) (pc := pc) (FP := fun T => FPc (padded T)) T X.word *
          (X.incl ⊗ₖ (1 : Matrix (G × strType q (padded T)) (G × strType q (padded T)) ℂ))
        = cutStringThroughGen (K := K) (M := M) (d := d) (sort := sort) (pc := pc) (FP := fun T => FPc (padded T)) T X.word *
          ((X.incl * X.inclᴴ) ⊗ₖ (1 : Matrix (G × strType q (padded T)) (G × strType q (padded T)) ℂ)) *
          (X.incl ⊗ₖ (1 : Matrix (G × strType q (padded T)) (G × strType q (padded T)) ℂ)) := by
          rw [Matrix.mul_assoc _ ((X.incl * X.inclᴴ) ⊗ₖ _), ← Matrix.mul_kronecker_mul, Matrix.mul_one,
            Matrix.mul_assoc X.incl, X.iso, Matrix.mul_one]
      _ = ((1 : Matrix (G × strType q (padded T)) (G × strType q (padded T)) ℂ) ⊗ₖ (X.incl * X.inclᴴ)) *
          cutStringThroughGen (K := K) (M := M) (d := d) (sort := sort) (pc := pc) (FP := fun T => FPc (padded T)) T X.word *
          (X.incl ⊗ₖ (1 : Matrix (G × strType q (padded T)) (G × strType q (padded T)) ℂ)) := by
          rw [← hkT]
      _ = _ := by
          rw [show (1 : Matrix (G × strType q (padded T)) (G × strType q (padded T)) ℂ) ⊗ₖ (X.incl * X.inclᴴ) =
            ((1 : Matrix (G × strType q (padded T)) (G × strType q (padded T)) ℂ) ⊗ₖ X.incl) *
              ((1 : Matrix (G × strType q (padded T)) (G × strType q (padded T)) ℂ) ⊗ₖ X.inclᴴ) by
            rw [← Matrix.mul_kronecker_mul, Matrix.one_mul]]
          simp only [Matrix.mul_assoc]
  exact liftCross_realisation_leftGen (K := K) Qw Yx Y il (isLiftOf_isometryGen (K := K) (L := L) hpc X.iso hil)
    (fun T => isLiftOf_passageGen (K := K) (L := L) hpc hil T (hT T)) 1 ρ ν

end Strings

end SymPlGH.Paper.Section15Steps
