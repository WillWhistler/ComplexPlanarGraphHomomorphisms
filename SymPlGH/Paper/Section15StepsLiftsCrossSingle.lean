module

public import SymPlGH.Paper.Section15StepsLiftsCrossJuxt

/-!
# Section 15.11, Lemma 15.47 ((10c)): the passage of a lift of grade zero through a lifted single wire

For the lift `P` of a single wire with a realisation `ρ_P`, `ν_P`, and the identification `U` of the lift of the
string of two letters with `P ⊗_𝒩 P`, the realisation of the string of two letters is `ρ_{PP} = ε (ρ_P ⊗ ρ_P) U`,
with `ρ_{PP}^* ρ_{PP} = ν_P²`. The passage `u_{Y,P} = ν_P⁻¹ (ρ_P^* ⊗ 1) R_{Y,T_P} (1 ⊗ ρ_P)` respects the lifted
product `μ^♮ = μl U^*` (15.umult) as soon as the lift of `Y` passes the lifted product read through the
realisations, `f = ρ_P μl ρ_{PP}^*`, by the anchor rule (15.anchor), its passages being made letter by letter (L1).

* `realProd`, `realProd_gram`: the realisation of the product and its Gram matrix.
* `umult_of_anchor`: `u (1 ⊗ μl) = (μ ⊗ 1)(1 ⊗ u)(u ⊗ 1)(1 ⊗ U)`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd SymPlGH.TwoSorted
  SymPlGH.Evaluation.Odd.Fine
open scoped Matrix Kronecker ComplexOrder

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

section Generic

variable {F : CodeFamily Bool} {N : ℕ} {sort : Fin N → Bool} {A B : Type} [Fintype A] [DecidableEq A]
  [Fintype B] [DecidableEq B]

theorem submatrix_id_mul_left {I J K I' : Type} [Fintype J] (X : Matrix I J ℂ) (Z : Matrix J K ℂ) (e : I' → I) :
    X.submatrix e id * Z = (X * Z).submatrix e id := by
  ext i k
  simp [Matrix.mul_apply]

theorem mul_submatrix_equiv_left {I J J' K : Type} [Fintype J] [Fintype J'] (X : Matrix I J ℂ) (Z : Matrix J' K ℂ)
    (e : J ≃ J') : X * Z.submatrix e id = X.submatrix id e.symm * Z := by
  ext i k
  simp only [Matrix.mul_apply, Matrix.submatrix_apply, id]
  exact Fintype.sum_equiv e _ _ (fun x => by simp)

/-- The insertion `S → 𝒩 ⊗ S` of the unit of the list algebra, carried by a map of the second factor. -/
theorem one_kron_mul_insSnd {Gt S L : Type} [Fintype Gt] [DecidableEq Gt] [Fintype S] [DecidableEq S] [Fintype L]
    [DecidableEq L] (ρ : Matrix S L ℂ) :
    ((1 : Matrix Gt Gt ℂ) ⊗ₖ ρ) * (Matrix.of fun (p : Gt × L) (x : L) => if p.2 = x then (1 : ℂ) else 0) =
      (Matrix.of fun (p : Gt × S) (x : S) => if p.2 = x then (1 : ℂ) else 0) * ρ := by
  ext ⟨g, s⟩ x
  simp [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.one_apply]

/-- The insertion `S → S ⊗ 𝒩` of the unit of the list algebra, carried by a map of the first factor. -/
theorem kron_one_mul_insFst {Gt S L : Type} [Fintype Gt] [DecidableEq Gt] [Fintype S] [DecidableEq S] [Fintype L]
    [DecidableEq L] (ρ : Matrix L S ℂ) :
    (ρ ⊗ₖ (1 : Matrix Gt Gt ℂ)) * (Matrix.of fun (p : S × Gt) (x : S) => if p.1 = x then (1 : ℂ) else 0) =
      (Matrix.of fun (p : L × Gt) (x : L) => if p.1 = x then (1 : ℂ) else 0) * ρ := by
  ext ⟨l, g⟩ x
  simp [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.one_apply]

theorem kron_one_submatrix_mul_one_kron (u : Matrix (B × A) (A × B) ℂ) (Xr Xl : Matrix B B ℂ) (Yr : Matrix A A ℂ)
    (h : u * ((1 : Matrix A A ℂ) ⊗ₖ Xr) = ((1 : Matrix B B ℂ) ⊗ₖ Yr) * u) :
    (u ⊗ₖ (1 : Matrix B B ℂ)).submatrix (Equiv.prodAssoc B A B).symm (Equiv.prodAssoc A B B).symm *
        ((1 : Matrix A A ℂ) ⊗ₖ (Xr ⊗ₖ Xl)) =
      ((1 : Matrix B B ℂ) ⊗ₖ (Yr ⊗ₖ Xl)) *
        (u ⊗ₖ (1 : Matrix B B ℂ)).submatrix (Equiv.prodAssoc B A B).symm (Equiv.prodAssoc A B B).symm := by
  rw [← kronecker_assoc' (1 : Matrix A A ℂ) Xr Xl, Matrix.submatrix_mul_equiv, ← Matrix.mul_kronecker_mul,
    Matrix.one_mul, h, ← kronecker_assoc' (1 : Matrix B B ℂ) Yr Xl,
    show (((1 : Matrix B B ℂ) ⊗ₖ Yr) * u) ⊗ₖ Xl = (((1 : Matrix B B ℂ) ⊗ₖ Yr) ⊗ₖ Xl) * (u ⊗ₖ (1 : Matrix B B ℂ)) by
      rw [← Matrix.mul_kronecker_mul, Matrix.mul_one],
    ← Matrix.submatrix_mul_equiv _ _ _ (Equiv.prodAssoc B A B).symm _]

/-- **Two passages one after the other absorb the product over `𝒩` of the two wires that pass.** -/
theorem facPass_mul_balance (BY : BimoduleWire (F.frameMul sort) (F.frameUnit sort) A)
    (BP : BimoduleWire (F.frameMul sort) (F.frameUnit sort) B) (u : Matrix (B × A) (A × B) ℂ)
    (hu1 : uᴴ * u = balanceWith sort BY.r BP.l)
    (hur : ∀ η, u * ((1 : Matrix A A ℂ) ⊗ₖ BP.r η) = ((1 : Matrix B B ℂ) ⊗ₖ BY.r η) * u) :
    facPass u u * ((1 : Matrix A A ℂ) ⊗ₖ balanceWith sort BP.r BP.l) = facPass u u := by
  have hP1 : u * balanceWith sort BY.r BP.l = u :=
    mul_balance_of_gram u _ hu1 (balanceWith_idem BY.isRightActionOf BP.isLeftActionOf)
  have hE2 : (u ⊗ₖ (1 : Matrix B B ℂ)).submatrix (Equiv.prodAssoc B A B).symm (Equiv.prodAssoc A B B).symm *
      ((1 : Matrix A A ℂ) ⊗ₖ balanceWith sort BP.r BP.l) =
      ((1 : Matrix B B ℂ) ⊗ₖ balanceWith sort BY.r BP.l) *
        (u ⊗ₖ (1 : Matrix B B ℂ)).submatrix (Equiv.prodAssoc B A B).symm (Equiv.prodAssoc A B B).symm := by
    unfold balanceWith
    rw [sum_smul_kronecker_right, sum_smul_kronecker_right, Matrix.mul_sum, Matrix.sum_mul]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Matrix.mul_smul, Matrix.smul_mul, kron_one_submatrix_mul_one_kron u _ _ _ (hur _)]
  have hE3 : ((1 : Matrix B B ℂ) ⊗ₖ u) * ((1 : Matrix B B ℂ) ⊗ₖ balanceWith sort BY.r BP.l) =
      (1 : Matrix B B ℂ) ⊗ₖ u := by
    rw [← Matrix.mul_kronecker_mul, Matrix.one_mul, hP1]
  unfold facPass
  rw [Matrix.mul_assoc, hE2, ← Matrix.mul_assoc, submatrix_id_mul_left, hE3]

/-- **(15.umult), the product, read on the product of the lifts**: from
`u (1 ⊗ μl) = (μ ⊗ 1)(1 ⊗ u)(u ⊗ 1)(1 ⊗ U)` with `U U^* = B`, the clause `u (1 ⊗ μ) = (μ ⊗ 1)(1 ⊗ u)(u ⊗ 1)` for
`μ = μl U^*`. -/
theorem umult_reshape {L : Type} [Fintype L] [DecidableEq L] (BY : BimoduleWire (F.frameMul sort) (F.frameUnit sort) A)
    (BP : BimoduleWire (F.frameMul sort) (F.frameUnit sort) B) (u : Matrix (B × A) (A × B) ℂ)
    (hu1 : uᴴ * u = balanceWith sort BY.r BP.l)
    (hur : ∀ η, u * ((1 : Matrix A A ℂ) ⊗ₖ BP.r η) = ((1 : Matrix B B ℂ) ⊗ₖ BY.r η) * u)
    (μl : Matrix B L ℂ) (U : Matrix (B × B) L ℂ) (hUU : U * Uᴴ = balanceWith sort BP.r BP.l)
    (h : u * ((1 : Matrix A A ℂ) ⊗ₖ μl) =
      ((μl * Uᴴ) ⊗ₖ (1 : Matrix A A ℂ)) * facPass u u * ((1 : Matrix A A ℂ) ⊗ₖ U)) :
    u * ((1 : Matrix A A ℂ) ⊗ₖ (μl * Uᴴ)) =
      ((μl * Uᴴ) ⊗ₖ (1 : Matrix A A ℂ)).submatrix id (Equiv.prodAssoc B B A).symm * ((1 : Matrix B B ℂ) ⊗ₖ u) *
        (u ⊗ₖ (1 : Matrix B B ℂ)).submatrix (Equiv.prodAssoc B A B).symm (Equiv.prodAssoc A B B).symm := by
  rw [show (1 : Matrix A A ℂ) ⊗ₖ (μl * Uᴴ) = ((1 : Matrix A A ℂ) ⊗ₖ μl) * ((1 : Matrix A A ℂ) ⊗ₖ Uᴴ) by
      rw [← Matrix.mul_kronecker_mul, Matrix.one_mul], ← Matrix.mul_assoc, h, Matrix.mul_assoc _ ((1 : Matrix A A ℂ) ⊗ₖ U),
    ← Matrix.mul_kronecker_mul, Matrix.one_mul, hUU, Matrix.mul_assoc, facPass_mul_balance BY BP u hu1 hur]
  unfold facPass
  rw [← Matrix.mul_assoc, mul_submatrix_equiv_left]

end Generic

section Lifts

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {charts : DoubleHadamardCharts D.presentation pair.rightSupport pair.leftSupport}
  {M : pair.ShoreMatrices C finite charts} {N : ℕ}
  {sort : Fin N → Bool} {pc pc' : CodeFamily.Tup (shoreFamily M) sort → ℂ}
  {Xo Yo Xo₁₂ : Type} [Fintype Xo] [DecidableEq Xo] [Fintype Yo] [DecidableEq Yo] [Fintype Xo₁₂]
  [DecidableEq Xo₁₂]
  {cX : ∀ T : List Bool, Matrix ((CodeFamily.Tup (shoreFamily M) sort × strType q (padded T)) × Xo)
    (Xo × (CodeFamily.Tup (shoreFamily M) sort × strType q (padded T))) ℂ}
  {cY : ∀ T : List Bool, Matrix ((CodeFamily.Tup (shoreFamily M) sort × strType q (padded T)) × Yo)
    (Yo × (CodeFamily.Tup (shoreFamily M) sort × strType q (padded T))) ℂ}
  {cX₁₂ : ∀ T : List Bool, Matrix ((CodeFamily.Tup (shoreFamily M) sort × strType q (padded T)) × Xo₁₂)
    (Xo₁₂ × (CodeFamily.Tup (shoreFamily M) sort × strType q (padded T))) ℂ}

local notation "G" => CodeFamily.Tup (shoreFamily M) sort

/-- **The realisation of the string of two letters**, `ρ_{PP} = ε (ρ_P ⊗ ρ_P) U`. -/
def realProd {Pw : PlaceLift (M := M) (sort := sort) (pc := pc) Xo cX}
    {P2 : PlaceLift (M := M) (sort := sort) (pc := pc) Xo₁₂ cX₁₂} {T : List Bool}
    (ρ : Matrix (G × strType q T) Pw.Λ.L ℂ) (U : Matrix (Pw.Λ.L × Pw.Λ.L) P2.Λ.L ℂ) :
    Matrix (G × strType q (T ++ T)) P2.Λ.L ℂ :=
  strConcat (shoreKindCharts M) sort T T * ((ρ ⊗ₖ ρ) * U)

/-- **A lifted vector passes a string**: `R_{X,T} (u ⊗ 1) = (1 ⊗ u)` on `𝒩 ⊗_𝒩 (𝒩 ⊗ T) = 𝒩 ⊗ T`, the lift of a
vector being a map `𝒩 → X^♮` of `𝔉₀` from the lift of the empty string, whose passages are the identifications
(Lemma 15.43, (L2)). -/
def LiftedVectorPasses (Y : PlaceLift (M := M) (sort := sort) (pc := pc) Xo cX) (u : Matrix Y.Λ.L G ℂ)
    (T : List Bool) : Prop :=
  Y.R T * (u ⊗ₖ (1 : Matrix (G × strType q T) (G × strType q T) ℂ)) *
      (Matrix.of fun (p : G × (G × strType q T)) (x : G × strType q T) => if p.2 = x then (1 : ℂ) else 0) =
    ((1 : Matrix (G × strType q T) (G × strType q T) ℂ) ⊗ₖ u) *
      balanceWith sort (adjRight (shoreFamily M) sort ((shoreKindCharts M).strCarrier T)) (listLeft (shoreFamily M) sort) *
      (Matrix.of fun (p : (G × strType q T) × G) (x : G × strType q T) => if p.1 = x then (1 : ℂ) else 0)

/-- **`c_{X,Y}` carries the lifted unit of `Y` across** (Lemma 15.47, by (10b)): if the lift of `X` passes the
realised units `𝗎_{c'}` and has the projection rule (L4), then for a realisation `ρ` of the lift of `Y` that
carries its lifted vector `u` to a positive multiple of `E U`, `c_{X,Y} (1 ⊗ u) = u ⊗ 1`. -/
theorem liftCross_carries_right_unit (Y₁ : PlaceLift (M := M) (sort := sort) (pc := pc) Xo cX)
    (Y₂ : PlaceLift (M := M) (sort := sort) (pc := pc') Yo cY) (hL4 : rule_L4 Y₁) (n : ℕ)
    (ρ : Matrix (G × strType q (realPow n)) Y₂.Λ.L ℂ) (ν : ℝ) (v : Yo → ℂ) (hρ : IsUnitRealisation Y₂ v n ρ ν)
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
  have hrel : relRule Y₁ (realPow n) E := relRule_realisation hL4 hreal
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

/-- **`c_{X,Y}` carries the lifted unit of `X` across** (Lemma 15.47, by (L2)): if the lifted vector `u` of the
lift of `X` passes the string `T_Y`, then `c_{X,Y} (u ⊗ 1) = 1 ⊗ u`, for every realisation of the lift of `Y`. -/
theorem liftCross_carries_left_unit (Y₁ : PlaceLift (M := M) (sort := sort) (pc := pc) Xo cX)
    (Y₂ : PlaceLift (M := M) (sort := sort) (pc := pc') Yo cY) (n : ℕ)
    (ρ : Matrix (G × strType q (realPow n)) Y₂.Λ.L ℂ) (ν : ℝ) (hreal : IsRealisation Y₂ n ρ ν)
    (u₁ : Matrix Y₁.Λ.L G ℂ) (hpass : LiftedVectorPasses Y₁ u₁ (realPow n)) :
    liftCross Y₁ Y₂ n ρ ν * (u₁ ⊗ₖ (1 : Matrix Y₂.Λ.L Y₂.Λ.L ℂ)) *
        (Matrix.of fun (p : G × Y₂.Λ.L) (x : Y₂.Λ.L) => if p.2 = x then (1 : ℂ) else 0) =
      ((1 : Matrix Y₂.Λ.L Y₂.Λ.L ℂ) ⊗ₖ u₁) * balanceWith sort Y₂.Λ.bim.r (listLeft (shoreFamily M) sort) *
        (Matrix.of fun (p : Y₂.Λ.L × G) (x : Y₂.Λ.L) => if p.1 = x then (1 : ℂ) else 0) := by
  have hν' : (ν : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hreal.1)
  have hpass' := hpass
  unfold LiftedVectorPasses at hpass'
  have hsw : ((1 : Matrix Y₁.Λ.L Y₁.Λ.L ℂ) ⊗ₖ ρ) * (u₁ ⊗ₖ (1 : Matrix Y₂.Λ.L Y₂.Λ.L ℂ)) =
      (u₁ ⊗ₖ (1 : Matrix (G × strType q (realPow n)) (G × strType q (realPow n)) ℂ)) * ((1 : Matrix G G ℂ) ⊗ₖ ρ) := by
    rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one, Matrix.one_mul,
      Matrix.mul_one]
  have hsw' : (ρᴴ ⊗ₖ (1 : Matrix Y₁.Λ.L Y₁.Λ.L ℂ)) * ((1 : Matrix (G × strType q (realPow n)) (G × strType q (realPow n)) ℂ) ⊗ₖ u₁) =
      ((1 : Matrix Y₂.Λ.L Y₂.Λ.L ℂ) ⊗ₖ u₁) * (ρᴴ ⊗ₖ (1 : Matrix G G ℂ)) := by
    rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one, Matrix.one_mul,
      Matrix.mul_one]
  have hbal : (ρᴴ ⊗ₖ (1 : Matrix G G ℂ)) *
      balanceWith sort (adjRight (shoreFamily M) sort ((shoreKindCharts M).strCarrier (realPow n)))
        (listLeft (shoreFamily M) sort) =
      balanceWith sort Y₂.Λ.bim.r (listLeft (shoreFamily M) sort) * (ρᴴ ⊗ₖ (1 : Matrix G G ℂ)) :=
    balanceWith_intertwine_left _ _ _ ρᴴ fun g => (realisation_comm hreal _).2.2.2
  set ιB := Matrix.of fun (p : G × Y₂.Λ.L) (x : Y₂.Λ.L) => if p.2 = x then (1 : ℂ) else 0 with hιB
  set ιS := Matrix.of fun (p : G × (G × strType q (realPow n))) (x : G × strType q (realPow n)) =>
    if p.2 = x then (1 : ℂ) else 0 with hιS
  set ιB' := Matrix.of fun (p : Y₂.Λ.L × G) (x : Y₂.Λ.L) => if p.1 = x then (1 : ℂ) else 0 with hιB'
  set ιS' := Matrix.of fun (p : (G × strType q (realPow n)) × G) (x : G × strType q (realPow n)) =>
    if p.1 = x then (1 : ℂ) else 0 with hιS'
  set bS := balanceWith sort (adjRight (shoreFamily M) sort ((shoreKindCharts M).strCarrier (realPow n)))
    (listLeft (shoreFamily M) sort) with hbS
  set bB := balanceWith sort Y₂.Λ.bim.r (listLeft (shoreFamily M) sort) with hbB
  have h1 : ((1 : Matrix G G ℂ) ⊗ₖ ρ) * ιB = ιS * ρ := one_kron_mul_insSnd ρ
  have h2 : (ρᴴ ⊗ₖ (1 : Matrix G G ℂ)) * ιS' = ιB' * ρᴴ := kron_one_mul_insFst ρᴴ
  unfold liftCross
  rw [Matrix.smul_mul, Matrix.smul_mul]
  calc (ν : ℂ)⁻¹ • ((ρᴴ ⊗ₖ (1 : Matrix Y₁.Λ.L Y₁.Λ.L ℂ)) * Y₁.R (realPow n) * ((1 : Matrix Y₁.Λ.L Y₁.Λ.L ℂ) ⊗ₖ ρ) *
        (u₁ ⊗ₖ (1 : Matrix Y₂.Λ.L Y₂.Λ.L ℂ)) * ιB)
      = (ν : ℂ)⁻¹ • ((ρᴴ ⊗ₖ (1 : Matrix Y₁.Λ.L Y₁.Λ.L ℂ)) * (Y₁.R (realPow n) *
          (u₁ ⊗ₖ (1 : Matrix (G × strType q (realPow n)) (G × strType q (realPow n)) ℂ)) * ιS) * ρ) := by
        congr 1
        calc (ρᴴ ⊗ₖ (1 : Matrix Y₁.Λ.L Y₁.Λ.L ℂ)) * Y₁.R (realPow n) * ((1 : Matrix Y₁.Λ.L Y₁.Λ.L ℂ) ⊗ₖ ρ) *
              (u₁ ⊗ₖ (1 : Matrix Y₂.Λ.L Y₂.Λ.L ℂ)) * ιB
            = (ρᴴ ⊗ₖ (1 : Matrix Y₁.Λ.L Y₁.Λ.L ℂ)) * Y₁.R (realPow n) * (((1 : Matrix Y₁.Λ.L Y₁.Λ.L ℂ) ⊗ₖ ρ) *
              (u₁ ⊗ₖ (1 : Matrix Y₂.Λ.L Y₂.Λ.L ℂ))) * ιB := by simp only [Matrix.mul_assoc]
          _ = (ρᴴ ⊗ₖ (1 : Matrix Y₁.Λ.L Y₁.Λ.L ℂ)) * Y₁.R (realPow n) *
              (u₁ ⊗ₖ (1 : Matrix (G × strType q (realPow n)) (G × strType q (realPow n)) ℂ)) *
              (((1 : Matrix G G ℂ) ⊗ₖ ρ) * ιB) := by rw [hsw]; simp only [Matrix.mul_assoc]
          _ = _ := by rw [h1]; simp only [Matrix.mul_assoc]
    _ = (ν : ℂ)⁻¹ • ((ρᴴ ⊗ₖ (1 : Matrix Y₁.Λ.L Y₁.Λ.L ℂ)) *
          (((1 : Matrix (G × strType q (realPow n)) (G × strType q (realPow n)) ℂ) ⊗ₖ u₁) * bS * ιS') * ρ) := by
        rw [hpass']
    _ = (ν : ℂ)⁻¹ • (((1 : Matrix Y₂.Λ.L Y₂.Λ.L ℂ) ⊗ₖ u₁) * bB * ιB' * (ρᴴ * ρ)) := by
        congr 1
        calc (ρᴴ ⊗ₖ (1 : Matrix Y₁.Λ.L Y₁.Λ.L ℂ)) *
              (((1 : Matrix (G × strType q (realPow n)) (G × strType q (realPow n)) ℂ) ⊗ₖ u₁) * bS * ιS') * ρ
            = ((ρᴴ ⊗ₖ (1 : Matrix Y₁.Λ.L Y₁.Λ.L ℂ)) *
              ((1 : Matrix (G × strType q (realPow n)) (G × strType q (realPow n)) ℂ) ⊗ₖ u₁)) * bS * ιS' * ρ := by
              simp only [Matrix.mul_assoc]
          _ = ((1 : Matrix Y₂.Λ.L Y₂.Λ.L ℂ) ⊗ₖ u₁) * ((ρᴴ ⊗ₖ (1 : Matrix G G ℂ)) * bS) * ιS' * ρ := by
              rw [hsw']; simp only [Matrix.mul_assoc]
          _ = ((1 : Matrix Y₂.Λ.L Y₂.Λ.L ℂ) ⊗ₖ u₁) * bB * ((ρᴴ ⊗ₖ (1 : Matrix G G ℂ)) * ιS') * ρ := by
              rw [hbal]; simp only [Matrix.mul_assoc]
          _ = _ := by rw [h2]; simp only [Matrix.mul_assoc]
    _ = _ := by rw [hreal.2.1, Matrix.mul_smul, Matrix.mul_one, smul_smul, inv_mul_cancel₀ hν', one_smul]

end Lifts

section Shores

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {charts : DoubleHadamardCharts D.presentation pair.rightSupport pair.leftSupport}
  {M : pair.ShoreMatrices C finite charts} {N : ℕ}
  {sort : Fin (N + 1) → Bool} {pc pc' : CodeFamily.Tup (shoreFamily M) sort → ℂ}
  {Yo Xo₁ Xo₁₂ : Type} [Fintype Yo] [DecidableEq Yo] [Fintype Xo₁] [DecidableEq Xo₁] [Fintype Xo₁₂]
  [DecidableEq Xo₁₂]
  {cY : ∀ T : List Bool, Matrix ((CodeFamily.Tup (shoreFamily M) sort × strType q (padded T)) × Yo)
    (Yo × (CodeFamily.Tup (shoreFamily M) sort × strType q (padded T))) ℂ}
  {cX₁ : ∀ T : List Bool, Matrix ((CodeFamily.Tup (shoreFamily M) sort × strType q (padded T)) × Xo₁)
    (Xo₁ × (CodeFamily.Tup (shoreFamily M) sort × strType q (padded T))) ℂ}
  {cX₁₂ : ∀ T : List Bool, Matrix ((CodeFamily.Tup (shoreFamily M) sort × strType q (padded T)) × Xo₁₂)
    (Xo₁₂ × (CodeFamily.Tup (shoreFamily M) sort × strType q (padded T))) ℂ}

local notation "G" => CodeFamily.Tup (shoreFamily M) sort

/-- **The Gram matrix of the realisation of the product**: `ρ_{PP}^* ρ_{PP} = ν²`. -/
theorem realProd_gram (Pw : PlaceLift (M := M) (sort := sort) (pc := pc) Xo₁ cX₁)
    (P2 : PlaceLift (M := M) (sort := sort) (pc := pc) Xo₁₂ cX₁₂) (j : Matrix (Xo₁ × Xo₁) Xo₁₂ ℂ)
    (U : Matrix (Pw.Λ.L × Pw.Λ.L) P2.Λ.L ℂ) (hU : IsProductLift Pw Pw P2 j U) {T : List Bool}
    (ρ : Matrix (G × strType q T) Pw.Λ.L ℂ) (ν : ℝ) (hiso : ρᴴ * ρ = (ν : ℂ) • 1)
    (hρ : ∀ η, ρ * Pw.Λ.bim.l η = adjLeft (shoreFamily M) sort η * ρ ∧
      ρ * Pw.Λ.bim.r η = adjRight (shoreFamily M) sort ((shoreKindCharts M).strCarrier T) η * ρ) :
    (realProd ρ U)ᴴ * realProd ρ U = ((ν : ℂ) ^ 2) • (1 : Matrix P2.Λ.L P2.Λ.L ℂ) := by
  have hgram := strConcat_adjoint_mul_succ (shoreKindCharts M) sort T T
  have k : balanceWith sort (adjRight (shoreFamily M) sort ((shoreKindCharts M).strCarrier T))
      (adjLeft (Y := strType q T) (shoreFamily M) sort) * (ρ ⊗ₖ ρ) =
      (ρ ⊗ₖ ρ) * balanceWith sort Pw.Λ.bim.r Pw.Λ.bim.l := by
    simp only [balanceWith, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul,
      ← Matrix.mul_kronecker_mul, (hρ _).2, (hρ _).1]
  have hbU : balanceWith sort Pw.Λ.bim.r Pw.Λ.bim.l * U = U := by
    rw [← hU.2.1, Matrix.mul_assoc, hU.1, Matrix.mul_one]
  have hρρ : (ρ ⊗ₖ ρ)ᴴ * (ρ ⊗ₖ ρ) = ((ν : ℂ) ^ 2) • (1 : Matrix (Pw.Λ.L × Pw.Λ.L) (Pw.Λ.L × Pw.Λ.L) ℂ) := by
    rw [conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, hiso, Matrix.smul_kronecker, Matrix.kronecker_smul,
      Matrix.one_kronecker_one, smul_smul, sq]
  unfold realProd
  rw [conjTranspose_mul, conjTranspose_mul]
  calc Uᴴ * (ρ ⊗ₖ ρ)ᴴ * (strConcat (shoreKindCharts M) sort T T)ᴴ *
        (strConcat (shoreKindCharts M) sort T T * ((ρ ⊗ₖ ρ) * U))
      = Uᴴ * ((ρ ⊗ₖ ρ)ᴴ * (((strConcat (shoreKindCharts M) sort T T)ᴴ * strConcat (shoreKindCharts M) sort T T) *
          (ρ ⊗ₖ ρ)) * U) := by simp only [Matrix.mul_assoc]
    _ = _ := by
        rw [hgram, k, ← Matrix.mul_assoc (ρ ⊗ₖ ρ)ᴴ, hρρ, Matrix.smul_mul, Matrix.one_mul, Matrix.smul_mul,
          hbU, Matrix.mul_smul, hU.1]

set_option maxHeartbeats 800000 in
/-- **(15.umult), the product, from the anchor rule**: if the lift of `Y`, whose passages are made letter by
letter (L1), passes the lifted product read through the realisations, `f = ρ μl ρ_{PP}^*`, then the
passage `u = ν⁻¹ (ρ^* ⊗ 1) R_{Y,T} (1 ⊗ ρ)` satisfies `u (1 ⊗ μl) = (μl U^* ⊗ 1)(1 ⊗ u)(u ⊗ 1)(1 ⊗ U)`. -/
theorem umult_of_anchor (Y : PlaceLift (M := M) (sort := sort) (pc := pc') Yo cY) (hL1 : rule_L1 Y)
    (Pw : PlaceLift (M := M) (sort := sort) (pc := pc) Xo₁ cX₁)
    (P2 : PlaceLift (M := M) (sort := sort) (pc := pc) Xo₁₂ cX₁₂) (j : Matrix (Xo₁ × Xo₁) Xo₁₂ ℂ)
    (U : Matrix (Pw.Λ.L × Pw.Λ.L) P2.Λ.L ℂ) (hU : IsProductLift Pw Pw P2 j U) {T : List Bool}
    (ρ : Matrix (G × strType q T) Pw.Λ.L ℂ) (ν : ℝ) (hν : ν ≠ 0) (hiso : ρᴴ * ρ = (ν : ℂ) • 1)
    (hρ : ∀ η, ρ * Pw.Λ.bim.l η = adjLeft (shoreFamily M) sort η * ρ ∧
      ρ * Pw.Λ.bim.r η = adjRight (shoreFamily M) sort ((shoreKindCharts M).strCarrier T) η * ρ)
    (μl : Matrix Pw.Λ.L P2.Λ.L ℂ) (hanc : anchorRule Y (T ++ T) T (ρ * μl * (realProd ρ U)ᴴ)) :
    ((ν : ℂ)⁻¹ • ((ρᴴ ⊗ₖ (1 : Matrix Y.Λ.L Y.Λ.L ℂ)) * Y.R T * ((1 : Matrix Y.Λ.L Y.Λ.L ℂ) ⊗ₖ ρ))) *
        ((1 : Matrix Y.Λ.L Y.Λ.L ℂ) ⊗ₖ μl) =
      ((μl * Uᴴ) ⊗ₖ (1 : Matrix Y.Λ.L Y.Λ.L ℂ)) *
        facPass ((ν : ℂ)⁻¹ • ((ρᴴ ⊗ₖ (1 : Matrix Y.Λ.L Y.Λ.L ℂ)) * Y.R T * ((1 : Matrix Y.Λ.L Y.Λ.L ℂ) ⊗ₖ ρ)))
          ((ν : ℂ)⁻¹ • ((ρᴴ ⊗ₖ (1 : Matrix Y.Λ.L Y.Λ.L ℂ)) * Y.R T * ((1 : Matrix Y.Λ.L Y.Λ.L ℂ) ⊗ₖ ρ))) *
        ((1 : Matrix Y.Λ.L Y.Λ.L ℂ) ⊗ₖ U) := by
  have hν' : (ν : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hν
  set ρ₁₂ := realProd (Pw := Pw) (P2 := P2) ρ U with hρ₁₂
  set w := (ρᴴ ⊗ₖ (1 : Matrix Y.Λ.L Y.Λ.L ℂ)) * Y.R T * ((1 : Matrix Y.Λ.L Y.Λ.L ℂ) ⊗ₖ ρ) with hw
  set f := ρ * μl * ρ₁₂ᴴ with hf
  have hcore : (ρ₁₂ᴴ ⊗ₖ (1 : Matrix Y.Λ.L Y.Λ.L ℂ)) * Y.R (T ++ T) * ((1 : Matrix Y.Λ.L Y.Λ.L ℂ) ⊗ₖ ρ₁₂) =
      (Uᴴ ⊗ₖ (1 : Matrix Y.Λ.L Y.Λ.L ℂ)) * facPass w w * ((1 : Matrix Y.Λ.L Y.Λ.L ℂ) ⊗ₖ U) :=
    compress_append_core Y hL1 Pw Pw P2 j U hU ρ ρ hρ hρ
  have hg : ρ₁₂ᴴ * ρ₁₂ = ((ν : ℂ) ^ 2) • (1 : Matrix P2.Λ.L P2.Λ.L ℂ) :=
    realProd_gram Pw P2 j U hU ρ ν hiso hρ
  have hfρ : f * ρ₁₂ = ((ν : ℂ) ^ 2) • (ρ * μl) := by
    rw [hf, Matrix.mul_assoc, hg, Matrix.mul_smul, Matrix.mul_one]
  have hρf : ρᴴ * f = (ν : ℂ) • (μl * ρ₁₂ᴴ) := by
    rw [hf, Matrix.mul_assoc, ← Matrix.mul_assoc ρᴴ, hiso, Matrix.smul_mul, Matrix.one_mul]
  have hL : (ρᴴ ⊗ₖ (1 : Matrix Y.Λ.L Y.Λ.L ℂ)) * (Y.R T * ((1 : Matrix Y.Λ.L Y.Λ.L ℂ) ⊗ₖ f)) *
      ((1 : Matrix Y.Λ.L Y.Λ.L ℂ) ⊗ₖ ρ₁₂) = ((ν : ℂ) ^ 2) • (w * ((1 : Matrix Y.Λ.L Y.Λ.L ℂ) ⊗ₖ μl)) := by
    calc (ρᴴ ⊗ₖ (1 : Matrix Y.Λ.L Y.Λ.L ℂ)) * (Y.R T * ((1 : Matrix Y.Λ.L Y.Λ.L ℂ) ⊗ₖ f)) *
          ((1 : Matrix Y.Λ.L Y.Λ.L ℂ) ⊗ₖ ρ₁₂)
        = (ρᴴ ⊗ₖ (1 : Matrix Y.Λ.L Y.Λ.L ℂ)) * Y.R T *
          (((1 : Matrix Y.Λ.L Y.Λ.L ℂ) ⊗ₖ f) * ((1 : Matrix Y.Λ.L Y.Λ.L ℂ) ⊗ₖ ρ₁₂)) := by
          simp only [Matrix.mul_assoc]
      _ = _ := by
          rw [← Matrix.mul_kronecker_mul, Matrix.one_mul, hfρ, Matrix.kronecker_smul, Matrix.mul_smul,
            show (1 : Matrix Y.Λ.L Y.Λ.L ℂ) ⊗ₖ (ρ * μl) =
              ((1 : Matrix Y.Λ.L Y.Λ.L ℂ) ⊗ₖ ρ) * ((1 : Matrix Y.Λ.L Y.Λ.L ℂ) ⊗ₖ μl) by
              rw [← Matrix.mul_kronecker_mul, Matrix.one_mul], hw]
          simp only [Matrix.mul_assoc]
  have hR : (ρᴴ ⊗ₖ (1 : Matrix Y.Λ.L Y.Λ.L ℂ)) * ((f ⊗ₖ (1 : Matrix Y.Λ.L Y.Λ.L ℂ)) * Y.R (T ++ T)) *
      ((1 : Matrix Y.Λ.L Y.Λ.L ℂ) ⊗ₖ ρ₁₂) =
      (ν : ℂ) • (((μl * Uᴴ) ⊗ₖ (1 : Matrix Y.Λ.L Y.Λ.L ℂ)) * facPass w w * ((1 : Matrix Y.Λ.L Y.Λ.L ℂ) ⊗ₖ U)) := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, Matrix.one_mul, hρf, Matrix.smul_kronecker,
      Matrix.smul_mul, Matrix.smul_mul,
      show (μl * ρ₁₂ᴴ) ⊗ₖ (1 : Matrix Y.Λ.L Y.Λ.L ℂ) =
        (μl ⊗ₖ (1 : Matrix Y.Λ.L Y.Λ.L ℂ)) * (ρ₁₂ᴴ ⊗ₖ (1 : Matrix Y.Λ.L Y.Λ.L ℂ)) by
        rw [← Matrix.mul_kronecker_mul, Matrix.one_mul],
      Matrix.mul_assoc (μl ⊗ₖ _) (ρ₁₂ᴴ ⊗ₖ _), Matrix.mul_assoc (μl ⊗ₖ _), hcore,
      show (μl * Uᴴ) ⊗ₖ (1 : Matrix Y.Λ.L Y.Λ.L ℂ) =
        (μl ⊗ₖ (1 : Matrix Y.Λ.L Y.Λ.L ℂ)) * (Uᴴ ⊗ₖ (1 : Matrix Y.Λ.L Y.Λ.L ℂ)) by
        rw [← Matrix.mul_kronecker_mul, Matrix.one_mul]]
    simp only [Matrix.mul_assoc]
  have key : ((ν : ℂ) ^ 2) • (w * ((1 : Matrix Y.Λ.L Y.Λ.L ℂ) ⊗ₖ μl)) =
      (ν : ℂ) • (((μl * Uᴴ) ⊗ₖ (1 : Matrix Y.Λ.L Y.Λ.L ℂ)) * facPass w w * ((1 : Matrix Y.Λ.L Y.Λ.L ℂ) ⊗ₖ U)) := by
    rw [← hL, ← hR, hanc]
  have key' : w * ((1 : Matrix Y.Λ.L Y.Λ.L ℂ) ⊗ₖ μl) =
      (ν : ℂ)⁻¹ • (((μl * Uᴴ) ⊗ₖ (1 : Matrix Y.Λ.L Y.Λ.L ℂ)) * facPass w w * ((1 : Matrix Y.Λ.L Y.Λ.L ℂ) ⊗ₖ U)) := by
    have e := congrArg (fun Z => (((ν : ℂ) ^ 2)⁻¹) • Z) key
    simp only [smul_smul] at e
    rw [inv_mul_cancel₀ (pow_ne_zero 2 hν'), one_smul] at e
    rw [e]
    congr 1
    field_simp
  rw [facPass_smul, Matrix.smul_mul, key', Matrix.mul_smul, Matrix.smul_mul, smul_smul]

end Shores

section Statements

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {charts : DoubleHadamardCharts D.presentation pair.rightSupport pair.leftSupport}
  {M : pair.ShoreMatrices C finite charts} {d : FineCodeData M.X charts.right charts.left} {N : ℕ}
  {sort : Fin N → Bool} {pc pc' : CodeFamily.Tup (shoreFamily M) sort → ℂ}
  {FP : ∀ T : List Bool, FinePasses (shoreKindCharts M) sort (shoreFineWires M d) pc (padded T)}
  {FP' : ∀ T : List Bool, FinePasses (shoreKindCharts M) sort (shoreFineWires M d) pc' (padded T)}

local notation "G" => CodeFamily.Tup (shoreFamily M) sort

/-- **Lemma 15.47, second part, from the rules of the lift of `Y`**: the passage `u_{Y,P}` of a lift of grade zero
through a lifted single wire is a partial isometry onto `P ⊗_𝒩 Y^♮` that commutes with the actions (by (L4)),
respects the lifted product (by (L1) and the anchor rule (15.anchor) for the lifted product read through the
realisations), and carries the lifted unit of `P` across (the lift of `Y` passing the realised unit `𝗎_c`) and
the lifted unit of `Y` (which passes the string `T_P`, by (L2)). -/
theorem liftCross_single_of_rules {X' : GradeZeroRange M d sort pc' FP'} (Y : Lifted X') (b : Bool)
    (Pw : LiftedString (M := M) (d := d) (sort := sort) (pc := pc) (FP := FP) [(b, false)])
    (P2 : LiftedString (M := M) (d := d) (sort := sort) (pc := pc) (FP := FP) [(b, false), (b, false)])
    (U : Matrix (Pw.Λ.L × Pw.Λ.L) P2.Λ.L ℂ) (μl : Matrix Pw.Λ.L P2.Λ.L ℂ) (ul : Matrix Pw.Λ.L G ℂ)
    (ρ : Matrix (G × strType q (realPow 1)) Pw.Λ.L ℂ) (ν : ℝ) (hpc : IsPlace M sort pc)
    (hL1 : rule_L1 Y) (hL4 : rule_L4 Y)
    (hunit : LiftPassesUnchanged Y (realPow 1) (realUnitPow M sort pc 1))
    (hvec : ∀ uY, IsLiftedVector Y (X'.inclᴴ *ᵥ fun _ => 1) uY → LiftedVectorPasses Y uY (realPow 1))
    (hanc : anchorRule Y (realPow 1 ++ realPow 1) (realPow 1) (ρ * μl * (realProd (Pw := Pw) (P2 := P2) ρ U)ᴴ)) :
    liftCross_single_statement Y b Pw P2 U μl ul ρ ν := by
  intro hreal hprod hμ hul
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := by
    obtain ⟨lnum, -⟩ := hpc
    exact ⟨N - 1, by have := lnum.isLt; omega⟩
  obtain ⟨h1, h2, h3, -⟩ := liftCross_laws Y Pw hL4 1 ρ ν hreal.1
  refine ⟨h1, h2, h3, ?_, ?_, ?_⟩
  · have hm : liftCross Y Pw 1 ρ ν * ((1 : Matrix Y.Λ.L Y.Λ.L ℂ) ⊗ₖ μl) =
        ((μl * Uᴴ) ⊗ₖ (1 : Matrix Y.Λ.L Y.Λ.L ℂ)) * facPass (liftCross Y Pw 1 ρ ν) (liftCross Y Pw 1 ρ ν) *
          ((1 : Matrix Y.Λ.L Y.Λ.L ℂ) ⊗ₖ U) :=
      umult_of_anchor Y hL1 Pw P2 _ U hprod ρ ν (ne_of_gt hreal.1.1) hreal.1.2.1 hreal.1.2.2.1 μl hanc
    rw [umult_reshape Y.Λ.bim Pw.Λ.bim (liftCross Y Pw 1 ρ ν) h1 (fun η => (h3 η).2) μl U hprod.2.1 hm]
  · exact liftCross_carries_right_unit Y Pw hL4 1 ρ ν (fun _ => 1) hreal hunit ul hul
  · exact fun uY huY => liftCross_carries_left_unit Y Pw 1 ρ ν hreal.1 uY (hvec uY huY)

end Statements

end SymPlGH.Paper.Section15Steps
