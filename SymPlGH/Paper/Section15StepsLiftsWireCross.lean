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

/-!
# Section 15.11, Lemma 15.54 ((10j)): one single-wire lift passes another

The passage `c_{P,Q} = ν_Q⁻¹ (ρ_Q^* ⊗ 1) R^c_{D,T_Q} (1 ⊗ ρ_Q)` (15.wirecross) of the lift `P` of a single wire
through the lift `Q` of a single wire, read through a realisation `ρ_Q` that carries the lifted unit of `Q` to a
positive multiple of `𝗎_{c'}`. The range rule (10i) makes `R^c_{D,T_Q}` commute with `J_Q = ν_Q⁻¹ ρ_Q ρ_Q^*`, which
fixes `𝗎_{c'}`; this gives the laws of the passage and (PR1); (PR2) and (PR3) are the naturality in the first
argument; (PR4) is the passage of the dual leg by the mate of the passage through the leg.

* `placeLift_vector_ne_zero`: the lift of a nonzero vector is not zero.
* `realisation_fixes_unit`, `realUnit_ne_of_realisation`, `realisation_proj_herm`: `J_Q 𝗎_{c'} = 𝗎_{c'} ≠ 0`.
* `relRule_of_rangeRule`: `R^c_{D,T_Q}` commutes with `J_Q`.
* `liftCross_carries_right_unit_of_rel`: (PR1) for the unit of `Q`.
* `isLiftOf_comp_lift`, `isLiftOf_isometry`, `liftPassage_empty_of_place`.
* `wireCross_laws`, `wireCross_pass_natural`, `wireCross_range`.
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
  {M : pair.ShoreMatrices C finite charts} {N : ℕ}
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
theorem placeLift_vector_ne_zero (hpc : IsPlace M sort pc) (Y : PlaceLift (pc := pc) Xo cX) {v : Xo → ℂ}
    (hv : v ≠ 0) {u : Matrix Y.Λ.L G ℂ} (hu : IsLiftedVector Y v u) [Nonempty (G × strType q [false])] : u ≠ 0 := by
  have : Nonempty G := ⟨(‹Nonempty (G × strType q [false])›.some).1⟩
  obtain ⟨-, -, -, -, hcap⟩ := isPlace_legs hpc
  exact isLiftedVector_ne_zero Y hu (legHs_ne_zero_of_cap (shore_size_ne_zero M) hcap) hv

/-- **Lifts compose**: the composite of lifts is a lift of the composite. -/
theorem isLiftOf_comp_lift {Y : PlaceLift (pc := pc) Xo cX} {Y' : PlaceLift (pc := pc) Xo' cX'}
    {Y'' : PlaceLift (pc := pc) Xo'' cX''} {f : Matrix Xo' Xo ℂ} {g : Matrix Xo'' Xo' ℂ}
    {fl : Matrix Y'.Λ.L Y.Λ.L ℂ} {gl : Matrix Y''.Λ.L Y'.Λ.L ℂ} (hf : IsLiftOf Y Y' f fl) (hg : IsLiftOf Y' Y'' g gl) :
    IsLiftOf Y Y'' (g * f) (gl * fl) := by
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
theorem isLiftOf_isometry (hpc : IsPlace M sort pc) {Y : PlaceLift (pc := pc) Xo cX}
    {Y' : PlaceLift (pc := pc) Xo' cX'} {f : Matrix Xo' Xo ℂ} (hiso : fᴴ * f = 1) {fl : Matrix Y'.Λ.L Y.Λ.L ℂ}
    (hfl : IsLiftOf Y Y' f fl) : flᴴ * fl = 1 := by
  have h1 : IsLiftOf Y Y (fᴴ * f) (flᴴ * fl) := isLiftOf_comp_lift hfl (isLiftOf_adjoint hpc hfl)
  rw [hiso] at h1
  refine isLiftOf_unique hpc h1 ⟨fun η => ⟨by rw [Matrix.one_mul, Matrix.mul_one], by rw [Matrix.one_mul, Matrix.mul_one]⟩,
    ?_, ?_⟩ <;>
  rw [Matrix.one_kronecker_one, Matrix.one_kronecker_one, Matrix.mul_one, Matrix.one_mul]

/-- **At a place the passage through the empty string is the identification.** -/
theorem liftPassage_empty_of_place (hpc : IsPlace M sort pc) (Y : PlaceLift (pc := pc) Xo cX) :
    liftPassage_empty_statement Y := by
  obtain ⟨lnum, rnum, hsl, hsr, a, b, ha, hb, rfl⟩ := hpc
  exact liftPassage_empty_shore M hsl hsr ha hb Y

/-- **The realisation fixes the realised unit**: if `ρ u = a 𝗎` with `a > 0`, then `ν⁻¹ ρ ρ^* 𝗎 = 𝗎`. -/
theorem realisation_fixes_unit {n : ℕ} {L : Type} [Fintype L] [DecidableEq L]
    (ρ : Matrix (G × strType q (realPow n)) L ℂ) (ν : ℝ) (hν : ν ≠ 0) (hiso : ρᴴ * ρ = (ν : ℂ) • 1)
    (U : Matrix (G × strType q (realPow n)) G ℂ) (u : Matrix L G ℂ) (c : ℝ) (hc : 0 < c)
    (hρu : ρ * u = (c : ℂ) • U) : ((ν : ℂ)⁻¹ • (ρ * ρᴴ)) * U = U := by
  have hν' : (ν : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hν
  have hc' : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hc)
  have hU : U = (c : ℂ)⁻¹ • (ρ * u) := by rw [hρu, smul_smul, inv_mul_cancel₀ hc', one_smul]
  rw [hU, Matrix.mul_smul, Matrix.smul_mul, show ρ * ρᴴ * (ρ * u) = ρ * (ρᴴ * ρ) * u by
    simp only [Matrix.mul_assoc], hiso, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, smul_smul, smul_smul,
    mul_assoc, inv_mul_cancel₀ hν', mul_one]

/-- **The realised unit is not zero** when a realisation carries a nonzero lifted vector to a positive multiple
of it. -/
theorem realUnit_ne_of_realisation {n : ℕ} {L : Type} [Fintype L] [DecidableEq L]
    (ρ : Matrix (G × strType q (realPow n)) L ℂ) (ν : ℝ) (hν : ν ≠ 0) (hiso : ρᴴ * ρ = (ν : ℂ) • 1)
    (U : Matrix (G × strType q (realPow n)) G ℂ) (u : Matrix L G ℂ) (hu : u ≠ 0) (c : ℝ)
    (hρu : ρ * u = (c : ℂ) • U) : U ≠ 0 := by
  have hν' : (ν : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hν
  intro h0
  apply hu
  have e : ρᴴ * (ρ * u) = 0 := by rw [hρu, h0, smul_zero, Matrix.mul_zero]
  rw [← Matrix.mul_assoc, hiso, Matrix.smul_mul, Matrix.one_mul] at e
  exact (smul_eq_zero.mp e).resolve_left hν'

/-- The range projection of a realisation is self-adjoint. -/
theorem realisation_proj_herm {S L : Type} [Fintype L] [DecidableEq L] (ρ : Matrix S L ℂ) (ν : ℝ) :
    ((ν : ℂ)⁻¹ • (ρ * ρᴴ))ᴴ = (ν : ℂ)⁻¹ • (ρ * ρᴴ) := by
  rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, ofReal_inv_star]

/-- **`c_{X,Y}` carries the lifted unit of `Y` across**, for a lift whose passage through `T_Y` commutes with the
range projection of the realisation and passes the realised units: `c_{X,Y} (1 ⊗ u) = u ⊗ 1`. -/
theorem liftCross_carries_right_unit_of_rel (Y₁ : PlaceLift (M := M) (sort := sort) (pc := pc) Xo cX)
    (Y₂ : PlaceLift (M := M) (sort := sort) (pc := pc') Yo cY) (n : ℕ)
    (ρ : Matrix (G × strType q (realPow n)) Y₂.Λ.L ℂ) (ν : ℝ) (v : Yo → ℂ) (hρ : IsUnitRealisation Y₂ v n ρ ν)
    (hrel : relRule Y₁ (realPow n) ((ν : ℂ)⁻¹ • (ρ * ρᴴ)))
    (hpass : LiftPassesUnchanged Y₁ (realPow n) (realUnitPow M sort pc' n)) (u₂ : Matrix Y₂.Λ.L G ℂ)
    (hu₂ : IsLiftedVector Y₂ v u₂) :
    liftCross Y₁ Y₂ n ρ ν * ((1 : Matrix Y₁.Λ.L Y₁.Λ.L ℂ) ⊗ₖ u₂) *
        (Matrix.of fun (p : Y₁.Λ.L × G) (x : Y₁.Λ.L) => if p.1 = x then (1 : ℂ) else 0) =
      (u₂ ⊗ₖ (1 : Matrix Y₁.Λ.L Y₁.Λ.L ℂ)) * balanceWith sort (listRight (shoreFamily M) sort) Y₁.Λ.bim.l *
        (Matrix.of fun (p : G × Y₁.Λ.L) (x : Y₁.Λ.L) => if p.2 = x then (1 : ℂ) else 0) := by
  obtain ⟨hreal, hu⟩ := hρ
  obtain ⟨c, hc, hρu⟩ := hu u₂ hu₂
  have hν' : (ν : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hreal.1)
  have hc' : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hc)
  set E := (ν : ℂ)⁻¹ • (ρ * ρᴴ) with hE
  set U₀ := realUnitPow M sort pc' n with hU₀
  have hEU : ρᴴ * (E * U₀) = ((ν : ℂ) / c) • u₂ := by
    have k : ρᴴ * (ρ * u₂) = (c : ℂ) • (ρᴴ * (E * U₀)) := by rw [hρu, Matrix.mul_smul]
    rw [← Matrix.mul_assoc, hreal.2.1, Matrix.smul_mul, Matrix.one_mul] at k
    rw [show ρᴴ * (E * U₀) = (c : ℂ)⁻¹ • ((c : ℂ) • (ρᴴ * (E * U₀))) by
      rw [smul_smul, inv_mul_cancel₀ hc', one_smul], ← k, smul_smul, div_eq_mul_inv, mul_comm]
  have hpass' := hpass
  unfold LiftPassesUnchanged at hpass'
  unfold liftCross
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
  {M : pair.ShoreMatrices C finite charts} {d : FineCodeData M.X charts.right charts.left} {N : ℕ}
  {sort : Fin (N + 1) → Bool} {pc pc' : CodeFamily.Tup (shoreFamily M) sort → ℂ}
  {FP : ∀ T : List Bool, FinePasses (shoreKindCharts M) sort (shoreFineWires M d) pc (padded T)}
  {Yo : Type} [Fintype Yo] [DecidableEq Yo]
  {cY : ∀ T : List Bool, Matrix ((CodeFamily.Tup (shoreFamily M) sort × strType q (padded T)) × Yo)
    (Yo × (CodeFamily.Tup (shoreFamily M) sort × strType q (padded T))) ℂ}

local notation "G" => CodeFamily.Tup (shoreFamily M) sort

/-- **The range rule for the realisation of a lift** (Lemma 15.54, from (10i)): the projection
`J_Q = ν_Q⁻¹ ρ_Q ρ_Q^*` is realisable, commutes with the two actions and fixes the realised unit `𝗎_{c'}`, which the
lift `P` passes unchanged; so `R^c_{D,T_Q}` commutes with `J_Q`. -/
theorem relRule_of_rangeRule {b : Bool} {Pw : LiftedString (FP := FP) [(b, false)]} (hrange : rangeRule_statement b Pw)
    {Qw : PlaceLift (M := M) (sort := sort) (pc := pc') Yo cY} {ρ : Matrix (G × strType q (realPow 1)) Qw.Λ.L ℂ}
    {ν : ℝ} (h : IsRealisation Qw 1 ρ ν) (y : G → ℂ)
    (hy : ∀ η, (shoreFamily M).frameProd sort y η = (shoreFamily M).frameProd sort η y)
    (hJU : ((ν : ℂ)⁻¹ • (ρ * ρᴴ)) * realUnitPow M sort y 1 = realUnitPow M sort y 1)
    (hU0 : realUnitPow M sort y 1 ≠ 0) (hpass : LiftPassesUnchanged Pw (realPow 1) (realUnitPow M sort y 1)) :
    relRule Pw (realPow 1) ((ν : ℂ)⁻¹ • (ρ * ρᴴ)) :=
  hrange (realPow 1) _ _ h.2.2.2 (realisation_proj_herm ρ ν) (realisation_idem ρ ν (ne_of_gt h.1) h.2.1)
    (fun η => ⟨(realisation_comm h η).1, (realisation_comm h η).2.2.1⟩) hU0
    (fun η => realUnitPow_listLeft y 1 η)
    (fun η => by rw [realUnitPow_one]; exact realUnit_listRight y hy η) hJU hpass

/-- **Lemma 15.54, the laws of `c_{P,Q}` and (PR1).** For the lift `P` of a single wire at the place `c`, with the
range rule (10i) and (L1), passing the realised unit `𝗎_{c'}` of the place `c'` and passing `T_Q` by its lifted unit,
and a realisation `ρ_Q` of the lift `Q` of a single wire at `c'` that carries its lifted unit to a positive multiple
of `𝗎_{c'}`: `c_{P,Q}` is a unitary from `P ⊗_𝒩 Q` onto `Q ⊗_𝒩 P` commuting with the two actions, with
`R^c_{D,T_Q} (1 ⊗ ρ_Q) = (ρ_Q ⊗ 1) c_{P,Q}`, and it carries both lifted units across. -/
theorem wireCross_laws {b b' : Bool} {pc' : G → ℂ}
    {FP' : ∀ T : List Bool, FinePasses (shoreKindCharts M) sort (shoreFineWires M d) pc' (padded T)}
    (hpc : IsPlace M sort pc) (hpc' : IsPlace M sort pc')
    (Pw : LiftedString (FP := FP) [(b, false)]) (Qw : LiftedString (FP := FP') [(b', false)])
    (hrange : rangeRule_statement b Pw) (hL1 : rule_L1 Pw)
    (hunit : LiftPassesUnchanged Pw realString (realUnit (shoreKindCharts M) sort pc'))
    (hvec : ∀ uP, IsLiftedVector Pw (fun _ => 1) uP → LiftedVectorPasses Pw uP (realPow 1))
    [Nonempty (G × strType q [false])]
    (ρ : Matrix (G × strType q (realPow 1)) Qw.Λ.L ℂ) (ν : ℝ)
    (hρ : IsUnitRealisation Qw (fun _ => 1) 1 ρ ν)
    (hU : ∃ u, IsLiftedVector Qw (fun _ => 1) u ∧ ∃ c : ℝ, 0 < c ∧ ρ * u = (c : ℂ) • realUnitPow M sort pc' 1) :
    let c := liftCross Pw Qw 1 ρ ν
    relRule Pw (realPow 1) ((ν : ℂ)⁻¹ • (ρ * ρᴴ)) ∧
    cᴴ * c = balanceWith sort Pw.Λ.bim.r Qw.Λ.bim.l ∧ c * cᴴ = balanceWith sort Qw.Λ.bim.r Pw.Λ.bim.l ∧
    (∀ η, c * (Pw.Λ.bim.l η ⊗ₖ (1 : Matrix Qw.Λ.L Qw.Λ.L ℂ)) = (Qw.Λ.bim.l η ⊗ₖ (1 : Matrix Pw.Λ.L Pw.Λ.L ℂ)) * c ∧
      c * ((1 : Matrix Pw.Λ.L Pw.Λ.L ℂ) ⊗ₖ Qw.Λ.bim.r η) = ((1 : Matrix Qw.Λ.L Qw.Λ.L ℂ) ⊗ₖ Pw.Λ.bim.r η) * c) ∧
    Pw.R (realPow 1) * ((1 : Matrix Pw.Λ.L Pw.Λ.L ℂ) ⊗ₖ ρ) * balanceWith sort Pw.Λ.bim.r Qw.Λ.bim.l =
      (ρ ⊗ₖ (1 : Matrix Pw.Λ.L Pw.Λ.L ℂ)) * c ∧
    (∀ uP uQ, IsLiftedVector Pw (fun _ => 1) uP → IsLiftedVector Qw (fun _ => 1) uQ →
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
  have hu0 := placeLift_vector_ne_zero hpc' Qw hv hu
  have hU0 := realUnit_ne_of_realisation ρ ν hν0 hreal.2.1 _ u hu0 κ hρu
  have hcen := (isPlace_letterFacts _ _ _ hpc').2.1
  have hR0 := liftPassage_empty_of_place hpc Pw
  have hpass1 := realUnitPow_passed Pw hL1 hR0 pc' hcen hunit 1
  have hrel := relRule_of_rangeRule hrange hreal pc' hcen hJU hU0 hpass1
  obtain ⟨hRR, hRR', hRl, hRr, -⟩ := Pw.isPass (realPow 1)
  have laws := cross_laws Pw.Λ.bim.l Pw.Λ.bim.r Qw.Λ.bim.l Qw.Λ.bim.r (adjLeft (shoreFamily M) sort)
    (adjRight (shoreFamily M) sort ((shoreKindCharts M).strCarrier (realPow 1))) Pw.Λ.bim.isRightActionOf
    isLeftActionOf_adjLeft (Pw.R (realPow 1)) ρ ν hν0 hRR hRR' hRl hRr hrel
    hreal.2.1 (fun η => (hreal.2.2.1 η).1) (fun η => (hreal.2.2.1 η).2) (fun η => (realisation_comm hreal η).2.1)
    (fun η => (realisation_comm hreal η).2.2.2)
  exact ⟨hrel, laws.1, laws.2.1, laws.2.2.1, laws.2.2.2, fun uP uQ huP huQ =>
    ⟨liftCross_carries_right_unit_of_rel Pw Qw 1 ρ ν _ hρ hrel hpass1 uQ huQ,
      liftCross_carries_left_unit Pw Qw 1 ρ ν hreal uP (hvec uP huP)⟩⟩

end Shore

section Strings

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {charts : DoubleHadamardCharts D.presentation pair.rightSupport pair.leftSupport}
  {M : pair.ShoreMatrices C finite charts} {d : FineCodeData M.X charts.right charts.left} {N : ℕ}
  {sort : Fin (N + 1) → Bool} {pc pc' : CodeFamily.Tup (shoreFamily M) sort → ℂ}
  {FPc : ∀ T : List Bool, FinePasses (shoreKindCharts M) sort (shoreFineWires M d) pc T}
  {Yo : Type} [Fintype Yo] [DecidableEq Yo]
  {cY : ∀ T : List Bool, Matrix ((CodeFamily.Tup (shoreFamily M) sort × strType q (padded T)) × Yo)
    (Yo × (CodeFamily.Tup (shoreFamily M) sort × strType q (padded T))) ℂ}

local notation "G" => CodeFamily.Tup (shoreFamily M) sort

/-- **Lemma 15.54 (PR2)**: the passage through a lift is natural for the lifted maps of `𝔉₁` of the strings that
pass, `c_{X',Q} (f^♮ ⊗ 1) = (1 ⊗ f^♮) c_{X,Q}`: the lifted maps commute with the passages through every string
(15.passingnat). -/
theorem wireCross_pass_natural (hpc : IsPlace M sort pc) (h39 : FinePasses39 M d sort pc FPc)
    (Qw : PlaceLift (M := M) (sort := sort) (pc := pc') Yo cY) (ρ : Matrix (G × strType q (realPow 1)) Qw.Λ.L ℂ)
    (ν : ℝ) (L L' : List FineLetter) (Y : LiftedString (FP := fun T => FPc (padded T)) L)
    (Y' : LiftedString (FP := fun T => FPc (padded T)) L') (f : Matrix (stringWire d L') (stringWire d L) ℂ)
    (fl : Matrix Y'.Λ.L Y.Λ.L ℂ) (hf : FineMap M d sort pc (fun T => FPc (padded T)) L L' f)
    (hfl : IsLiftOf Y Y' f fl) :
    liftCross Y' Qw 1 ρ ν * (fl ⊗ₖ (1 : Matrix Qw.Λ.L Qw.Λ.L ℂ)) =
      ((1 : Matrix Qw.Λ.L Qw.Λ.L ℂ) ⊗ₖ fl) * liftCross Y Qw 1 ρ ν :=
  liftCross_natural_left Y Y' Qw fl (fun T => isLiftOf_passage hpc hfl T (FineMap.stringNatural h39 hf T)) 1 ρ ν

/-- **Lemma 15.54 (PR3)**: for an object `X` of grade zero, the range of a projection on the string `X.word`, the
passage of its lift through `Q` is the restriction of the passage of the lift of the string by the lift of the
inclusion: `c_{X,Q} = (1 ⊗ ι^{♮*}) c_{X.word,Q} (ι^♮ ⊗ 1)`. -/
theorem wireCross_range {hl : (FramedCyclicPresentation.localPalette D period).leftOrder ∣ M.X.palette.leftOrder}
    {hr : (FramedCyclicPresentation.localPalette D period).rightOrder ∣ M.X.palette.rightOrder}
    (xfer : SymPlGH.Evaluation.Odd.Record.FineToLocal D period M.X hl hr)
    (conj : D.presentation.field.K →+* D.presentation.field.K)
    (keep : ∀ a, D.presentation.field.complexEmbedding (conj a) = star (D.presentation.field.complexEmbedding a))
    (hpc : IsPlace M sort pc)
    (Qw : PlaceLift (M := M) (sort := sort) (pc := pc') Yo cY) (ρ : Matrix (G × strType q (realPow 1)) Qw.Λ.L ℂ)
    (ν : ℝ) (X : GradeZeroRange M d sort pc (fun T => FPc (padded T))) (Y : Lifted X)
    (Yx : LiftedString (FP := fun T => FPc (padded T)) X.word) (il : Matrix Yx.Λ.L Y.Λ.L ℂ)
    (hil : IsLiftOf Y Yx X.incl il) :
    liftCross Y Qw 1 ρ ν = ((1 : Matrix Qw.Λ.L Qw.Λ.L ℂ) ⊗ₖ ilᴴ) * liftCross Yx Qw 1 ρ ν *
      (il ⊗ₖ (1 : Matrix Qw.Λ.L Qw.Λ.L ℂ)) := by
  have hk := GradeZeroRange.keepsAll xfer conj keep X
  have hT : ∀ T : List Bool,
      cutStringThrough (M := M) (d := d) (sort := sort) (pc := pc) (FP := fun T => FPc (padded T)) T X.word *
          (X.incl ⊗ₖ (1 : Matrix (G × strType q (padded T)) (G × strType q (padded T)) ℂ)) =
        ((1 : Matrix (G × strType q (padded T)) (G × strType q (padded T)) ℂ) ⊗ₖ X.incl) * X.pass T := by
    intro T
    have hkT := hk T
    rw [GradeZeroRange.pass_eq_cut]
    calc cutStringThrough (M := M) (d := d) (sort := sort) (pc := pc) (FP := fun T => FPc (padded T)) T X.word *
          (X.incl ⊗ₖ (1 : Matrix (G × strType q (padded T)) (G × strType q (padded T)) ℂ))
        = cutStringThrough (M := M) (d := d) (sort := sort) (pc := pc) (FP := fun T => FPc (padded T)) T X.word *
          ((X.incl * X.inclᴴ) ⊗ₖ (1 : Matrix (G × strType q (padded T)) (G × strType q (padded T)) ℂ)) *
          (X.incl ⊗ₖ (1 : Matrix (G × strType q (padded T)) (G × strType q (padded T)) ℂ)) := by
          rw [Matrix.mul_assoc _ ((X.incl * X.inclᴴ) ⊗ₖ _), ← Matrix.mul_kronecker_mul, Matrix.mul_one,
            Matrix.mul_assoc X.incl, X.iso, Matrix.mul_one]
      _ = ((1 : Matrix (G × strType q (padded T)) (G × strType q (padded T)) ℂ) ⊗ₖ (X.incl * X.inclᴴ)) *
          cutStringThrough (M := M) (d := d) (sort := sort) (pc := pc) (FP := fun T => FPc (padded T)) T X.word *
          (X.incl ⊗ₖ (1 : Matrix (G × strType q (padded T)) (G × strType q (padded T)) ℂ)) := by
          rw [← hkT]
      _ = _ := by
          rw [show (1 : Matrix (G × strType q (padded T)) (G × strType q (padded T)) ℂ) ⊗ₖ (X.incl * X.inclᴴ) =
            ((1 : Matrix (G × strType q (padded T)) (G × strType q (padded T)) ℂ) ⊗ₖ X.incl) *
              ((1 : Matrix (G × strType q (padded T)) (G × strType q (padded T)) ℂ) ⊗ₖ X.inclᴴ) by
            rw [← Matrix.mul_kronecker_mul, Matrix.one_mul]]
          simp only [Matrix.mul_assoc]
  exact liftCross_realisation_left Qw Yx Y il (isLiftOf_isometry hpc X.iso hil)
    (fun T => isLiftOf_passage hpc hil T (hT T)) 1 ρ ν

end Strings

end SymPlGH.Paper.Section15Steps
