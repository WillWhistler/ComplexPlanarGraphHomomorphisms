module

public import SymPlGH.Paper.Section15StepsBundlesPairPassages
public import SymPlGH.Paper.Section15StepsBundlesFreeLists
public import SymPlGH.Paper.Section15StepsBundlesRenumberLift
public import SymPlGH.Paper.Section15StepsBundlesStringPass

/-!
# Section 15.11, Lemma 15.57: the product of two lifts with a string between them, read on the bundles

For two bundles `X̲`, `Y̲` (`BundleData` `B`, `B'`), with the lift `Y^♮₂` of `Y` at the second numbers and the lift
`X^♮₁` of `X` at the first numbers of `𝒜 = 𝒪 ⊗ 𝒪'`, and a string `T` of legs, the product
`Y^♮₂ ⊗_𝒜 (𝒜 ⊗ T) ⊗_𝒜 X^♮₁` is `Y̲ ⊗ T ⊗ X̲`, the missing units inserted:
`y ⊗ t ⊗ x ↦ B₃ ((y ⊗ 𝟙) ⊗ (𝟙 ⊗ t) ⊗ (x ⊗ 𝟙))`, `B₃` the projection onto the product over `𝒜` of the three factors.
After the two lifts have passed the string, the product `(𝒜 ⊗ T) ⊗_𝒜 Y^♮₂ ⊗_𝒜 X^♮₁` is `T ⊗ Y̲ ⊗ X̲`, through the free
module `(𝒜 ⊗ T) ⊗_𝒜 Y^♮₂ = T ⊗ Y^♮₂` (`freeLA`) and `J_{Y,X}` (proof of Lemma 15.57).

* `tripleBal`, `tripleIso`, `strIsoLeft`: the identifications for any list algebra;
* `pairTripleIso B B' T`: `Y̲ ⊗ (T ⊗ X̲) → Y^♮₂ ⊗ ((𝒜 ⊗ T) ⊗ X^♮₁)`;
* `pairStrIsoLeft B B' T`: `T ⊗ (Y̲ ⊗ X̲) → (𝒜 ⊗ T) ⊗ (Y^♮₂ ⊗ X^♮₁)`, `(freeLA ⊗ 1) (1 ⊗ J_{Y,X})`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 1024

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Odd SymPlGH.TwoSorted SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Typed
  SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
open scoped Matrix Kronecker ComplexOrder

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

section Units

variable {F : CodeFamily Bool} {N : ℕ} {sort : Fin N → Bool}
  {X Y Lx Ly : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [Fintype Lx] [DecidableEq Lx]
  [Fintype Ly] [DecidableEq Ly]

variable (sort) in
/-- `x ⊗ y ↦ x ⊗ m^*(𝟙) ⊗ y`. -/
def pairW0 : Matrix ((Lx × F.Tup sort) × (F.Tup sort × Ly)) (Lx × Ly) ℂ :=
  Matrix.of fun p q => (if p.1.1 = q.1 ∧ p.2.2 = q.2 then 1 else 0) *
    coUnit (F.frameMul sort) (F.frameUnit sort) (p.1.2, p.2.1)

theorem pairK_mul_pairW0 (r : (F.Tup sort → ℂ) → Matrix X X ℂ) (l : (F.Tup sort → ℂ) → Matrix Y Y ℂ)
    (ιX : Matrix X Lx ℂ) (ιY : Matrix Y Ly ℂ) :
    pairK sort r l ιX ιY * pairW0 (Lx := Lx) (Ly := Ly) sort = balanceWith sort r l * (ιX ⊗ₖ ιY) := by
  ext ⟨u, v⟩ ⟨x', y'⟩
  simp only [pairK, pairW0, balanceWith, pairUR, pairUL, Matrix.mul_apply, Fintype.sum_prod_type,
    Matrix.kroneckerMap_apply, Matrix.of_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Prod.mk.injEq,
    ite_and, mul_ite, mul_one, mul_zero, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.sum_ite_eq,
    Finset.mem_univ, if_true, Finset.sum_mul, Finset.mul_sum]
  simp only [Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq', Finset.sum_ite_eq, Finset.mem_univ,
    ite_true]
  conv_rhs => enter [2, x]; rw [Finset.sum_comm]; enter [2, a]; rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]; enter [2, a]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem pairPi_mul_pairW0 {Pc PX : F.Tup sort → Matrix Lx Lx ℂ} {Qc QY : F.Tup sort → Matrix Ly Ly ℂ}
    (hsupp : ∀ c a b, F.frameMul sort c (a, b) ≠ 0 → Pc c = PX a ∧ Qc c = QY b) :
    (pairPiX sort PX ⊗ₖ pairPiY sort QY) * pairW0 (Lx := Lx) (Ly := Ly) sort = pairV sort Pc Qc := by
  ext ⟨⟨x, a⟩, ⟨b, y⟩⟩ ⟨x', y'⟩
  rw [pairPi_mul_apply]
  simp only [pairW0, pairV, Matrix.of_apply, Prod.mk.injEq, ite_and, mul_ite, mul_one, mul_zero, ite_mul,
    one_mul, zero_mul, Finset.sum_ite_eq', Finset.sum_ite_eq, Finset.mem_univ, if_true, coUnit,
    CodeFamily.frameUnit, Finset.mul_sum]
  simp only [Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq', Finset.sum_ite_eq, Finset.mem_univ,
    ite_true]
  refine Finset.sum_congr rfl fun c _ => ?_
  by_cases hm : F.frameMul sort c (a, b) = 0
  · simp [hm]
  · obtain ⟨h1, h2⟩ := hsupp c a b hm
    rw [h1, h2]; ring

/-- **The identification `J` inserts the units and balances**: `J (x ⊗ y) = B (ι_X x ⊗ ι_Y y)`. -/
theorem pairJ_eq_balance {r : (F.Tup sort → ℂ) → Matrix X X ℂ} {l : (F.Tup sort → ℂ) → Matrix Y Y ℂ}
    {ιX : Matrix X Lx ℂ} {ιY : Matrix Y Ly ℂ} {Pc PX : F.Tup sort → Matrix Lx Lx ℂ}
    {Qc QY : F.Tup sort → Matrix Ly Ly ℂ}
    (hX : pairUR sort r ιX * (pairUR sort r ιX)ᴴ = 1) (hY : pairUL sort l ιY * (pairUL sort l ιY)ᴴ = 1)
    (hXX : (pairUR sort r ιX)ᴴ * pairUR sort r ιX = pairPiX sort PX)
    (hYY : (pairUL sort l ιY)ᴴ * pairUL sort l ιY = pairPiY sort QY)
    (hsupp : ∀ c a b, F.frameMul sort c (a, b) ≠ 0 → Pc c = PX a ∧ Qc c = QY b) :
    pairJ sort r l ιX ιY Pc Qc = balanceWith sort r l * (ιX ⊗ₖ ιY) := by
  have hK : pairK sort r l ιX ιY * (pairPiX sort PX ⊗ₖ pairPiY sort QY) = pairK sort r l ιX ιY := by
    rw [← pairK_gram hXX hYY, ← Matrix.mul_assoc, pairK_coiso hX hY, Matrix.one_mul]
  rw [pairJ, ← pairPi_mul_pairW0 hsupp, ← Matrix.mul_assoc, hK, pairK_mul_pairW0]

end Units

section Assoc

variable {a b c a' b' c' a'' b'' c'' : Type} [Fintype a'] [Fintype b'] [Fintype c'] [DecidableEq a'] [DecidableEq b']
  [DecidableEq c']

/-- `A ⊗ C`, read on `a × (b × c)`. -/
abbrev tasc (A : Matrix (a × b) (a' × b') ℂ) (C : Matrix c c' ℂ) : Matrix (a × (b × c)) (a' × (b' × c')) ℂ :=
  (A ⊗ₖ C).submatrix (Equiv.prodAssoc a b c).symm (Equiv.prodAssoc a' b' c').symm

theorem tasc_mul (A : Matrix (a × b) (a' × b') ℂ) (A' : Matrix (a' × b') (a'' × b'') ℂ) (C : Matrix c c' ℂ)
    (C' : Matrix c' c'' ℂ) : tasc A C * tasc A' C' = tasc (A * A') (C * C') := by
  rw [tasc, tasc, Matrix.submatrix_mul_equiv, ← mul_kronecker_mul]

theorem tasc_kron (A : Matrix a a' ℂ) (B : Matrix b b' ℂ) (C : Matrix c c' ℂ) :
    tasc (A ⊗ₖ B) C = A ⊗ₖ (B ⊗ₖ C) :=
  kronecker_assoc' A B C

end Assoc

theorem tasc_balance {F : CodeFamily Bool} {N : ℕ} {s : Fin N → Bool} {X X' c c' : Type} [Fintype X] [DecidableEq X]
    [Fintype X'] [DecidableEq X'] [Fintype c'] [DecidableEq c'] (rX : (F.Tup s → ℂ) → Matrix X X ℂ)
    (lX : (F.Tup s → ℂ) → Matrix X' X' ℂ) (C : Matrix c c' ℂ) :
    tasc (balanceWith s rX lX) C = ∑ p : F.Tup s × F.Tup s, coUnit (F.frameMul s) (F.frameUnit s) p •
      (rX (Pi.single p.1 1) ⊗ₖ (lX (Pi.single p.2 1) ⊗ₖ C)) := by
  ext ⟨i, j, k⟩ ⟨i', j', k'⟩
  simp only [tasc, balanceWith, Matrix.submatrix_apply, Matrix.kroneckerMap_apply, Matrix.sum_apply,
    Matrix.smul_apply, smul_eq_mul, Equiv.prodAssoc_symm_apply, Finset.sum_mul, mul_assoc]

/-- A partial isometry is unchanged by its source projection: `R (R^* R) = R` when `R^* R` is idempotent. -/
theorem mul_source_of_idem {m n : Type} [Fintype m] [Fintype n] [DecidableEq n] (R : Matrix m n ℂ)
    (h : (Rᴴ * R) * (Rᴴ * R) = Rᴴ * R) : R * (Rᴴ * R) = R := by
  have e : (R - R * (Rᴴ * R))ᴴ * (R - R * (Rᴴ * R)) =
      Rᴴ * R - (Rᴴ * R) * (Rᴴ * R) - (Rᴴ * R) * (Rᴴ * R) + (Rᴴ * R) * (Rᴴ * R) * (Rᴴ * R) := by
    simp only [conjTranspose_sub, conjTranspose_mul, conjTranspose_conjTranspose, Matrix.sub_mul, Matrix.mul_sub,
      Matrix.mul_assoc]
    abel
  simp only [h] at e
  have h0 : (R - R * (Rᴴ * R))ᴴ * (R - R * (Rᴴ * R)) = 0 := by rw [e]; abel
  exact (sub_eq_zero.mp (Matrix.conjTranspose_mul_self_eq_zero.mp h0)).symm

section BundleUnits

variable {F : CodeFamily Bool} (hM : MixedLiteral F)
  {Lx Ly : Type} [Fintype Lx] [DecidableEq Lx] [Fintype Ly] [DecidableEq Ly]
  {r : (F.Tup (CodeFamily.appendSort bundleSort bundleSort) → ℂ) →
    Matrix (Lx × F.Tup bundleSort) (Lx × F.Tup bundleSort) ℂ}
  {l : (F.Tup (CodeFamily.appendSort bundleSort bundleSort) → ℂ) →
    Matrix (Ly × F.Tup bundleSort) (Ly × F.Tup bundleSort) ℂ}
  {ιX : Matrix (Lx × F.Tup bundleSort) Lx ℂ} {ιY : Matrix (Ly × F.Tup bundleSort) Ly ℂ}
  {rX : (F.Tup bundleSort → ℂ) → Matrix Lx Lx ℂ} {lY : (F.Tup bundleSort → ℂ) → Matrix Ly Ly ℂ}
  {τ : Matrix (Ly × F.Tup bundleSort) (F.Tup bundleSort × Ly) ℂ}

include hM in
/-- **`J : X̲ ⊗ Y̲ → X ⊗_{𝒪 ⊗ 𝒪'} Y` inserts the units and balances**, at the coordinates of `bundlePairJ`. -/
theorem bundlePairJ_eq_balance (hrX : IsRightActionOf bundleSort rX) (hlY : IsLeftActionOf bundleSort lY)
    (hrh : ∀ a, (rX (bpt a))ᴴ = rX (bpt a)) (hlh : ∀ b, (lY (bpt b))ᴴ = lY (bpt b))
    (hτ : τᴴ * τ = 1 ∧ τ * τᴴ = 1)
    (hUR : ∀ x o x' q, pairUR (CodeFamily.appendSort bundleSort bundleSort) r ιX (x, o) (x', q) =
      if o = (F.tupSplit bundleSort bundleSort q).2 then rX (bpt (F.tupSplit bundleSort bundleSort q).1) x x' else 0)
    (hUL : ∀ p q y', pairUL (CodeFamily.appendSort bundleSort bundleSort) l ιY p (q, y') =
      (tauCol bundleSort τ (F.tupSplit bundleSort bundleSort q).1 * lY (bpt (F.tupSplit bundleSort bundleSort q).2)) p y') :
    pairJ _ r l ιX ιY (bundleFamP rX) (bundleFamQ lY) =
      balanceWith (CodeFamily.appendSort bundleSort bundleSort) r l * (ιX ⊗ₖ ιY) := by
  obtain ⟨hX, hXX⟩ := pairUR_grams bundleSort bundleSort hUR (rightAct_single_mul hM hrX) hrh (rightAct_sum hrX)
  obtain ⟨hY, hYY⟩ := pairUL_grams bundleSort hτ hUL (leftAct_single_mul hM hlY) hlh (leftAct_sum hlY)
  have hsupp : ∀ c a b, F.frameMul (CodeFamily.appendSort bundleSort bundleSort) c (a, b) ≠ 0 →
      bundleFamP rX c = bundleFamP rX a ∧ bundleFamQ lY c = bundleFamQ lY b := by
    intro c a b h
    obtain ⟨h1, h2⟩ := frameMul_bundle4_support hM c a b h
    simp only [bundleFamP, bundleFamQ, h1, h2, and_self]
  exact pairJ_eq_balance hX hY hXX hYY hsupp

end BundleUnits

section Generic

variable {F : CodeFamily Bool} {N : ℕ} (s : Fin N → Bool) {Y : Type} [Fintype Y] [DecidableEq Y]
  {Bc Ac Ly Lx : Type} [Fintype Bc] [DecidableEq Bc] [Fintype Ac] [DecidableEq Ac] [Fintype Ly] [DecidableEq Ly]
  [Fintype Lx] [DecidableEq Lx]

/-- **The product over `𝒜` of a right module, the free module `𝒜 ⊗ T` and a left module**:
`B₃ = (B_{B,𝒜⊗T} ⊗ 1)(1 ⊗ B_{𝒜⊗T,A})` on `B ⊗ ((𝒜 ⊗ T) ⊗ A)`. -/
def tripleBal (rB : (F.Tup s → ℂ) → Matrix Bc Bc ℂ) (P : F.Carrier Y) (lA : (F.Tup s → ℂ) → Matrix Ac Ac ℂ) :
    Matrix (Bc × ((F.Tup s × Y) × Ac)) (Bc × ((F.Tup s × Y) × Ac)) ℂ :=
  (balanceWith s rB (adjLeft (Y := Y) F s) ⊗ₖ (1 : Matrix Ac Ac ℂ)).submatrix (Equiv.prodAssoc _ _ _).symm
      (Equiv.prodAssoc _ _ _).symm *
    ((1 : Matrix Bc Bc ℂ) ⊗ₖ balanceWith s (adjRight F s P) lA)

/-- **`Y̲ ⊗ (T ⊗ X̲) → B ⊗ ((𝒜 ⊗ T) ⊗ A)`, the missing units inserted**:
`y ⊗ t ⊗ x ↦ B₃ (ι_B y ⊗ (𝟙 ⊗ t) ⊗ ι_A x)`. -/
def tripleIso (rB : (F.Tup s → ℂ) → Matrix Bc Bc ℂ) (P : F.Carrier Y) (lA : (F.Tup s → ℂ) → Matrix Ac Ac ℂ)
    (ιB : Matrix Bc Ly ℂ) (ιA : Matrix Ac Lx ℂ) : Matrix (Bc × ((F.Tup s × Y) × Ac)) (Ly × (Y × Lx)) ℂ :=
  tripleBal s rB P lA * (ιB ⊗ₖ (unitIns (F := F) s Y ⊗ₖ ιA))

/-- **`T ⊗ (Y̲ ⊗ X̲) → (𝒜 ⊗ T) ⊗ (B ⊗ A)`**: `(freeLA ⊗ 1)(1 ⊗ J)`, the string free on the left. -/
def strIsoLeft (P : F.Carrier Y) (lB : (F.Tup s → ℂ) → Matrix Bc Bc ℂ) (J : Matrix (Bc × Ac) (Ly × Lx) ℂ) :
    Matrix ((F.Tup s × Y) × (Bc × Ac)) (Y × (Ly × Lx)) ℂ :=
  (freeLA s Y P lB ⊗ₖ (1 : Matrix Ac Ac ℂ)).submatrix (Equiv.prodAssoc _ _ _).symm (Equiv.prodAssoc _ _ _).symm *
    ((1 : Matrix Y Y ℂ) ⊗ₖ J)

end Generic

section Pass

variable {F : CodeFamily Bool} {N : ℕ} {s : Fin N → Bool} {Y : Type} [Fintype Y] [DecidableEq Y]
  {Bc Ac Ly Lx : Type} [Fintype Bc] [DecidableEq Bc] [Fintype Ac] [DecidableEq Ac] [Fintype Ly] [DecidableEq Ly]
  [Fintype Lx] [DecidableEq Lx]
  {rB lB : (F.Tup s → ℂ) → Matrix Bc Bc ℂ} {lA : (F.Tup s → ℂ) → Matrix Ac Ac ℂ} {P : F.Carrier Y}

/-- **The free module on the left commutes with the right action of `B`**. -/
theorem freeLA_one_kron (hc : ∀ η η', rB η * lB η' = lB η' * rB η) (η : F.Tup s → ℂ) :
    freeLA s Y P lB * ((1 : Matrix Y Y ℂ) ⊗ₖ rB η) =
      ((1 : Matrix (F.Tup s × Y) (F.Tup s × Y) ℂ) ⊗ₖ rB η) * freeLA s Y P lB := by
  rw [freeLA, Matrix.mul_assoc, ← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one,
    show unitIns (F := F) s Y ⊗ₖ rB η = ((1 : Matrix (F.Tup s × Y) (F.Tup s × Y) ℂ) ⊗ₖ rB η) *
      (unitIns (F := F) s Y ⊗ₖ (1 : Matrix Bc Bc ℂ)) by rw [← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one],
    ← Matrix.mul_assoc, ← balanceWith_commute_right (fun η' => hc η η'), Matrix.mul_assoc]

/-- **The passage of `B` through the string, beside `A`, carries the product over `𝒜` of the string and `A` to that
of `B` and `A`.** -/
theorem tasc_pass_balance (R : Matrix ((F.Tup s × Y) × Bc) (Bc × (F.Tup s × Y)) ℂ)
    (hRr : ∀ η, R * ((1 : Matrix Bc Bc ℂ) ⊗ₖ adjRight F s P η) = ((1 : Matrix (F.Tup s × Y) _ ℂ) ⊗ₖ rB η) * R) :
    tasc R (1 : Matrix Ac Ac ℂ) * ((1 : Matrix Bc Bc ℂ) ⊗ₖ balanceWith s (adjRight F s P) lA) =
      ((1 : Matrix (F.Tup s × Y) _ ℂ) ⊗ₖ balanceWith s rB lA) * tasc R (1 : Matrix Ac Ac ℂ) := by
  simp only [balanceWith, ← const_kron_sum, Matrix.kronecker_smul, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul,
    Matrix.smul_mul]
  refine Finset.sum_congr rfl fun p _ => ?_
  congr 1
  rw [← tasc_kron, ← tasc_kron, tasc_mul, tasc_mul, hRr, Matrix.one_mul, Matrix.mul_one]

/-- **F3 for any list algebra**: if the passage `R` of `B` through the string reads, on `ι_B y ⊗ 𝟙 ⊗ t`, as the free
module on the left beside `ι_B` after `R̲`, then `(R ⊗ 1) K₃ = K₄ (R̲ ⊗ 1)`, with `J = B_{B,A} (ι_B ⊗ ι_A)`. -/
theorem tripleIso_pass (hrB : IsRightActionOf s rB) (hc : ∀ η η', rB η * lB η' = lB η' * rB η)
    (R : Matrix ((F.Tup s × Y) × Bc) (Bc × (F.Tup s × Y)) ℂ)
    (hRs : Rᴴ * R = balanceWith s rB (adjLeft (Y := Y) F s))
    (hRr : ∀ η, R * ((1 : Matrix Bc Bc ℂ) ⊗ₖ adjRight F s P η) = ((1 : Matrix (F.Tup s × Y) _ ℂ) ⊗ₖ rB η) * R)
    (ιB : Matrix Bc Ly ℂ) (ιA : Matrix Ac Lx ℂ) (Rb : Matrix (Y × Ly) (Ly × Y) ℂ)
    (hkey : R * (ιB ⊗ₖ unitIns (F := F) s Y) = freeLA s Y P lB * ((1 : Matrix Y Y ℂ) ⊗ₖ ιB) * Rb) :
    tasc R (1 : Matrix Ac Ac ℂ) * tripleIso s rB P lA ιB ιA =
      strIsoLeft s P lB (balanceWith s rB lA * (ιB ⊗ₖ ιA)) * tasc Rb (1 : Matrix Lx Lx ℂ) := by
  have hRB : R * balanceWith s rB (adjLeft (Y := Y) F s) = R := by
    rw [← hRs]
    exact mul_source_of_idem R (by rw [hRs]; exact balanceWith_idem hrB isLeftActionOf_adjLeft)
  have hFL : tasc (freeLA s Y P lB) (1 : Matrix Ac Ac ℂ) * ((1 : Matrix Y Y ℂ) ⊗ₖ balanceWith s rB lA) =
      ((1 : Matrix (F.Tup s × Y) _ ℂ) ⊗ₖ balanceWith s rB lA) * tasc (freeLA s Y P lB) (1 : Matrix Ac Ac ℂ) := by
    simp only [balanceWith, ← const_kron_sum, Matrix.kronecker_smul, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul,
      Matrix.smul_mul]
    refine Finset.sum_congr rfl fun p _ => ?_
    congr 1
    rw [← tasc_kron, ← tasc_kron, tasc_mul, tasc_mul, freeLA_one_kron hc, Matrix.one_mul, Matrix.mul_one]
  unfold tripleIso tripleBal strIsoLeft
  rw [← tasc_kron ιB, ← Matrix.mul_assoc, ← Matrix.mul_assoc, tasc_mul, hRB, Matrix.one_mul,
    tasc_pass_balance R hRr, Matrix.mul_assoc, tasc_mul, hkey, Matrix.one_mul,
    show (1 : Matrix Y Y ℂ) ⊗ₖ (balanceWith s rB lA * (ιB ⊗ₖ ιA)) =
      ((1 : Matrix Y Y ℂ) ⊗ₖ balanceWith s rB lA) * tasc ((1 : Matrix Y Y ℂ) ⊗ₖ ιB) ιA by
      rw [tasc_kron, ← mul_kronecker_mul, Matrix.one_mul],
    ← Matrix.mul_assoc, hFL]
  simp only [Matrix.mul_assoc, tasc_mul, Matrix.one_mul, Matrix.mul_one]


/-- The product over `𝒜` of `B` and `A` passes the free module on the left. -/
theorem tasc_freeLA_balance (hc : ∀ η η', rB η * lB η' = lB η' * rB η) :
    tasc (freeLA s Y P lB) (1 : Matrix Ac Ac ℂ) * ((1 : Matrix Y Y ℂ) ⊗ₖ balanceWith s rB lA) =
      ((1 : Matrix (F.Tup s × Y) _ ℂ) ⊗ₖ balanceWith s rB lA) * tasc (freeLA s Y P lB) (1 : Matrix Ac Ac ℂ) := by
  simp only [balanceWith, ← const_kron_sum, Matrix.kronecker_smul, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul,
    Matrix.smul_mul]
  refine Finset.sum_congr rfl fun p _ => ?_
  congr 1
  rw [← tasc_kron, ← tasc_kron, tasc_mul, tasc_mul, freeLA_one_kron hc, Matrix.one_mul, Matrix.mul_one]

/-- **`K₄` is an isometry**: `(freeLA ⊗ 1)(1 ⊗ J)` with `J` an isometry. -/
theorem strIsoLeft_iso (hl : IsLeftActionOf s lB)
    (hBh : (balanceWith s (adjRight F s P) lB)ᴴ = balanceWith s (adjRight F s P) lB)
    (J : Matrix (Bc × Ac) (Ly × Lx) ℂ) (hJ : Jᴴ * J = 1) :
    (strIsoLeft s P lB J)ᴴ * strIsoLeft s P lB J = 1 := by
  have hF := freeLA_iso s Y P hl hBh
  unfold strIsoLeft
  rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (tasc (freeLA s Y P lB) (1 : Matrix Ac Ac ℂ))ᴴ]
  rw [show (tasc (freeLA s Y P lB) (1 : Matrix Ac Ac ℂ))ᴴ = tasc (freeLA s Y P lB)ᴴ (1 : Matrix Ac Ac ℂ) by
    rw [tasc, conjTranspose_submatrix, conjTranspose_kronecker, conjTranspose_one], tasc_mul, hF, Matrix.one_mul,
    show tasc (1 : Matrix (Y × Bc) (Y × Bc) ℂ) (1 : Matrix Ac Ac ℂ) = 1 by
      rw [← one_kronecker_one (α := ℂ) (m := Y) (n := Bc), tasc_kron, one_kronecker_one, one_kronecker_one],
    Matrix.one_mul, conjTranspose_kronecker, conjTranspose_one, ← mul_kronecker_mul, Matrix.one_mul, hJ,
    one_kronecker_one]

/-- **The range of `K₄`**: `K₄ K₄^* = (1 ⊗ B_{B,A})(B_{𝒜⊗T,B} ⊗ 1)`. -/
theorem strIsoLeft_range (hl : IsLeftActionOf s lB) (hc : ∀ η η', rB η * lB η' = lB η' * rB η)
    (hBh : (balanceWith s (adjRight F s P) lB)ᴴ = balanceWith s (adjRight F s P) lB)
    (J : Matrix (Bc × Ac) (Ly × Lx) ℂ) (hJ : J * Jᴴ = balanceWith s rB lA) :
    strIsoLeft s P lB J * (strIsoLeft s P lB J)ᴴ =
      ((1 : Matrix (F.Tup s × Y) _ ℂ) ⊗ₖ balanceWith s rB lA) *
        tasc (balanceWith s (adjRight F s P) lB) (1 : Matrix Ac Ac ℂ) := by
  have hF := freeLA_range s Y P hl hBh
  unfold strIsoLeft
  rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc ((1 : Matrix Y Y ℂ) ⊗ₖ J), conjTranspose_kronecker,
    conjTranspose_one, ← mul_kronecker_mul, Matrix.one_mul, hJ, ← Matrix.mul_assoc, tasc_freeLA_balance hc,
    Matrix.mul_assoc,
    show (tasc (freeLA s Y P lB) (1 : Matrix Ac Ac ℂ))ᴴ = tasc (freeLA s Y P lB)ᴴ (1 : Matrix Ac Ac ℂ) by
      rw [tasc, conjTranspose_submatrix, conjTranspose_kronecker, conjTranspose_one], tasc_mul, hF, Matrix.one_mul]

/-- **`K₃` is an isometry onto the product over `𝒜` of the three factors**, read off from F3: `K₃ = (R ⊗ 1)^* K₄
(R̲ ⊗ 1)` with `R̲` unitary. -/
theorem tripleIso_spec (hrB : IsRightActionOf s rB) (hlB : IsLeftActionOf s lB) (hlA : IsLeftActionOf s lA)
    (hc : ∀ η η', rB η * lB η' = lB η' * rB η)
    (R : Matrix ((F.Tup s × Y) × Bc) (Bc × (F.Tup s × Y)) ℂ)
    (hRs : Rᴴ * R = balanceWith s rB (adjLeft (Y := Y) F s))
    (hRt : R * Rᴴ = balanceWith s (adjRight F s P) lB)
    (hRr : ∀ η, R * ((1 : Matrix Bc Bc ℂ) ⊗ₖ adjRight F s P η) = ((1 : Matrix (F.Tup s × Y) _ ℂ) ⊗ₖ rB η) * R)
    (ιB : Matrix Bc Ly ℂ) (ιA : Matrix Ac Lx ℂ) (Rb : Matrix (Y × Ly) (Ly × Y) ℂ) (hRb : Rbᴴ * Rb = 1)
    (hRb' : Rb * Rbᴴ = 1)
    (hJ : (balanceWith s rB lA * (ιB ⊗ₖ ιA))ᴴ * (balanceWith s rB lA * (ιB ⊗ₖ ιA)) = 1)
    (hJ' : (balanceWith s rB lA * (ιB ⊗ₖ ιA)) * (balanceWith s rB lA * (ιB ⊗ₖ ιA))ᴴ = balanceWith s rB lA)
    (hkey : R * (ιB ⊗ₖ unitIns (F := F) s Y) = freeLA s Y P lB * ((1 : Matrix Y Y ℂ) ⊗ₖ ιB) * Rb) :
    (tripleIso s rB P lA ιB ιA)ᴴ * tripleIso s rB P lA ιB ιA = 1 ∧
      tripleIso s rB P lA ιB ιA * (tripleIso s rB P lA ιB ιA)ᴴ = tripleBal s rB P lA := by
  set K3 := tripleIso s rB P lA ιB ιA with hK3
  set K4 := strIsoLeft s P lB (balanceWith s rB lA * (ιB ⊗ₖ ιA)) with hK4
  have hBh : (balanceWith s (adjRight F s P) lB)ᴴ = balanceWith s (adjRight F s P) lB := by
    rw [← hRt, conjTranspose_mul, conjTranspose_conjTranspose]
  have hpass : tasc R (1 : Matrix Ac Ac ℂ) * K3 = K4 * tasc Rb (1 : Matrix Lx Lx ℂ) :=
    tripleIso_pass hrB hc R hRs hRr ιB ιA Rb hkey
  have hadj : ∀ {a b c a' b' c' : Type} [Fintype a] [Fintype b] [Fintype c] [DecidableEq a] [DecidableEq b]
      [DecidableEq c] [Fintype a'] [Fintype b'] [Fintype c'] [DecidableEq a'] [DecidableEq b'] [DecidableEq c']
      (A : Matrix (a × b) (a' × b') ℂ) (C : Matrix c c' ℂ), (tasc A C)ᴴ = tasc Aᴴ Cᴴ := by
    intros
    rw [tasc, conjTranspose_submatrix, conjTranspose_kronecker]
  have hB1 : tasc (balanceWith s rB (adjLeft (Y := Y) F s)) (1 : Matrix Ac Ac ℂ) * K3 = K3 := by
    rw [hK3, tripleIso, tripleBal, ← Matrix.mul_assoc, ← Matrix.mul_assoc, tasc_mul,
      balanceWith_idem hrB isLeftActionOf_adjLeft, Matrix.one_mul]
  have hK3R : K3 = (tasc R (1 : Matrix Ac Ac ℂ))ᴴ * K4 * tasc Rb (1 : Matrix Lx Lx ℂ) := by
    rw [Matrix.mul_assoc, ← hpass, ← Matrix.mul_assoc, hadj, tasc_mul, conjTranspose_one, Matrix.one_mul, hRs, hB1]
  have hRbu : tasc Rb (1 : Matrix Lx Lx ℂ) * (tasc Rb (1 : Matrix Lx Lx ℂ))ᴴ = 1 := by
    rw [hadj, tasc_mul, hRb', conjTranspose_one, Matrix.one_mul, ← one_kronecker_one, tasc_kron, one_kronecker_one,
      one_kronecker_one]
  have hRRR : R * Rᴴ * R = R := by
    rw [Matrix.mul_assoc]
    exact mul_source_of_idem R (by rw [hRs]; exact balanceWith_idem hrB isLeftActionOf_adjLeft)
  have e' : tasc (Rᴴ * R) (1 : Matrix Ac Ac ℂ) = (tasc R (1 : Matrix Ac Ac ℂ))ᴴ * tasc R (1 : Matrix Ac Ac ℂ) := by
    rw [hadj, tasc_mul, conjTranspose_one, Matrix.one_mul]
  have e : (tasc R (1 : Matrix Ac Ac ℂ))ᴴ * tasc R (1 : Matrix Ac Ac ℂ) * K3 = K3 := by rw [← e', hRs]; exact hB1
  constructor
  · calc K3ᴴ * K3 = K3ᴴ * ((tasc R (1 : Matrix Ac Ac ℂ))ᴴ * tasc R (1 : Matrix Ac Ac ℂ) * K3) := by rw [e]
      _ = (tasc R (1 : Matrix Ac Ac ℂ) * K3)ᴴ * (tasc R (1 : Matrix Ac Ac ℂ) * K3) := by
          simp only [conjTranspose_mul, Matrix.mul_assoc]
      _ = (tasc Rb (1 : Matrix Lx Lx ℂ))ᴴ * (K4ᴴ * K4) * tasc Rb (1 : Matrix Lx Lx ℂ) := by
          rw [hpass]; simp only [conjTranspose_mul, Matrix.mul_assoc]
      _ = 1 := by
          rw [strIsoLeft_iso hlB hBh _ hJ, Matrix.mul_one, hadj, tasc_mul, hRb, conjTranspose_one, Matrix.one_mul,
            ← one_kronecker_one, tasc_kron, one_kronecker_one, one_kronecker_one]
  · have eRt : tasc (balanceWith s (adjRight F s P) lB) (1 : Matrix Ac Ac ℂ) =
        tasc R (1 : Matrix Ac Ac ℂ) * (tasc R (1 : Matrix Ac Ac ℂ))ᴴ := by
      rw [← hRt, hadj, tasc_mul, conjTranspose_one, Matrix.one_mul]
    have eR3 : tasc R (1 : Matrix Ac Ac ℂ) * (tasc R (1 : Matrix Ac Ac ℂ))ᴴ * tasc R (1 : Matrix Ac Ac ℂ) =
        tasc R (1 : Matrix Ac Ac ℂ) := by
      rw [hadj, tasc_mul, tasc_mul, conjTranspose_one, Matrix.one_mul, Matrix.one_mul, hRRR]
    calc K3 * K3ᴴ = (tasc R (1 : Matrix Ac Ac ℂ))ᴴ * (K4 * (tasc Rb (1 : Matrix Lx Lx ℂ) *
          (tasc Rb (1 : Matrix Lx Lx ℂ))ᴴ) * K4ᴴ) * tasc R (1 : Matrix Ac Ac ℂ) := by
          rw [hK3R]; simp only [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
      _ = (tasc R (1 : Matrix Ac Ac ℂ))ᴴ * (((1 : Matrix (F.Tup s × Y) _ ℂ) ⊗ₖ balanceWith s rB lA) *
          (tasc R (1 : Matrix Ac Ac ℂ) * (tasc R (1 : Matrix Ac Ac ℂ))ᴴ * tasc R (1 : Matrix Ac Ac ℂ))) := by
          rw [hRbu, Matrix.mul_one, strIsoLeft_range hlB hc hBh _ hJ', eRt]; simp only [Matrix.mul_assoc]
      _ = tripleBal s rB P lA := by
          rw [eR3, ← tasc_pass_balance R hRr, ← Matrix.mul_assoc, ← e', hRs]
          rfl

end Pass

section PassRight

variable {F : CodeFamily Bool} {N : ℕ} {s : Fin N → Bool} {Y : Type} [Fintype Y] [DecidableEq Y]
  {Bc Ac Ly Lx : Type} [Fintype Bc] [DecidableEq Bc] [Fintype Ac] [DecidableEq Ac] [Fintype Ly] [DecidableEq Ly]
  [Fintype Lx] [DecidableEq Lx]
  {rB lB : (F.Tup s → ℂ) → Matrix Bc Bc ℂ} {rA : (F.Tup s → ℂ) → Matrix Ac Ac ℂ} {P : F.Carrier Y}

/-- **The free module on the right commutes with the left action of `B`**. -/
theorem freeRA_kron_one (hc : ∀ η η', rB η * lB η' = lB η' * rB η) (η : F.Tup s → ℂ) :
    freeRA s Y rB * (lB η ⊗ₖ (1 : Matrix Y Y ℂ)) =
      (lB η ⊗ₖ (1 : Matrix (F.Tup s × Y) (F.Tup s × Y) ℂ)) * freeRA s Y rB := by
  rw [freeRA, Matrix.mul_assoc, ← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one,
    show lB η ⊗ₖ unitIns (F := F) s Y = (lB η ⊗ₖ (1 : Matrix (F.Tup s × Y) (F.Tup s × Y) ℂ)) *
      ((1 : Matrix Bc Bc ℂ) ⊗ₖ unitIns (F := F) s Y) by rw [← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one],
    ← Matrix.mul_assoc, ← balanceWith_commute_left (fun η' => (hc η' η).symm), Matrix.mul_assoc]

/-- **The first identification lies in the product over `𝒜` of the three factors**: `dom K₁ = K₁` for
`K₁ = (1 ⊗ freeRA)(J ⊗ 1)`, `J = B_{A,B} (ι_A ⊗ ι_B)`. -/
theorem freeRA_dom (hrA : IsRightActionOf s rA) (hrB : IsRightActionOf s rB) (hlB : IsLeftActionOf s lB)
    (hc : ∀ η η', rB η * lB η' = lB η' * rB η) (ιA : Matrix Ac Lx ℂ) (ιB : Matrix Bc Ly ℂ) :
    tasc (balanceWith s rA lB) (1 : Matrix (F.Tup s × Y) (F.Tup s × Y) ℂ) *
        ((1 : Matrix Ac Ac ℂ) ⊗ₖ balanceWith s rB (adjLeft (Y := Y) F s)) *
        (((1 : Matrix Ac Ac ℂ) ⊗ₖ freeRA s Y rB) * tasc (balanceWith s rA lB * (ιA ⊗ₖ ιB)) (1 : Matrix Y Y ℂ)) =
      ((1 : Matrix Ac Ac ℂ) ⊗ₖ freeRA s Y rB) * tasc (balanceWith s rA lB * (ιA ⊗ₖ ιB)) (1 : Matrix Y Y ℂ) := by
  have h1 : ((1 : Matrix Ac Ac ℂ) ⊗ₖ balanceWith s rB (adjLeft (Y := Y) F s)) *
      ((1 : Matrix Ac Ac ℂ) ⊗ₖ freeRA s Y rB) = (1 : Matrix Ac Ac ℂ) ⊗ₖ freeRA s Y rB := by
    rw [← mul_kronecker_mul, Matrix.one_mul, freeRA, ← Matrix.mul_assoc, balanceWith_idem hrB isLeftActionOf_adjLeft]
  have h2 : tasc (balanceWith s rA lB) (1 : Matrix (F.Tup s × Y) (F.Tup s × Y) ℂ) *
      ((1 : Matrix Ac Ac ℂ) ⊗ₖ freeRA s Y rB) =
      ((1 : Matrix Ac Ac ℂ) ⊗ₖ freeRA s Y rB) * tasc (balanceWith s rA lB) (1 : Matrix Y Y ℂ) := by
    rw [tasc_balance, tasc_balance]
    simp only [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul]
    refine Finset.sum_congr rfl fun p _ => ?_
    congr 1
    rw [← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul,
      freeRA_kron_one hc]
  rw [Matrix.mul_assoc, ← Matrix.mul_assoc _ ((1 : Matrix Ac Ac ℂ) ⊗ₖ freeRA s Y rB), h1, ← Matrix.mul_assoc, h2,
    Matrix.mul_assoc, tasc_mul, ← Matrix.mul_assoc, balanceWith_idem hrA hlB, Matrix.mul_one]

/-- **The mirror of F3, the passage of the second factor through the string**: if the passage `R` of `B` through the
string reads, on `ι_B y ⊗ 𝟙 ⊗ t`, as the free module on the left beside `ι_B` after `R̲`, then
`(1 ⊗ R)(1 ⊗ freeRA)(J ⊗ 1) = K₅ (1 ⊗ R̲)`, `K₅ = B₃ (ι_A ⊗ 𝟙 ⊗ ι_B)`, `J = B_{A,B} (ι_A ⊗ ι_B)`. -/
theorem tripleIso_pass_right (hrB : IsRightActionOf s rB) (hc : ∀ η η', rB η * lB η' = lB η' * rB η)
    (R : Matrix ((F.Tup s × Y) × Bc) (Bc × (F.Tup s × Y)) ℂ)
    (hRs : Rᴴ * R = balanceWith s rB (adjLeft (Y := Y) F s))
    (hRl : ∀ η, R * (lB η ⊗ₖ (1 : Matrix (F.Tup s × Y) _ ℂ)) = (adjLeft (Y := Y) F s η ⊗ₖ (1 : Matrix Bc Bc ℂ)) * R)
    (ιA : Matrix Ac Lx ℂ) (ιB : Matrix Bc Ly ℂ) (Rb : Matrix (Y × Ly) (Ly × Y) ℂ)
    (hkey : R * (ιB ⊗ₖ unitIns (F := F) s Y) = freeLA s Y P lB * ((1 : Matrix Y Y ℂ) ⊗ₖ ιB) * Rb) :
    ((1 : Matrix Ac Ac ℂ) ⊗ₖ R) *
        (((1 : Matrix Ac Ac ℂ) ⊗ₖ freeRA s Y rB) * tasc (balanceWith s rA lB * (ιA ⊗ₖ ιB)) (1 : Matrix Y Y ℂ)) =
      tripleIso s rA P lB ιA ιB * ((1 : Matrix Lx Lx ℂ) ⊗ₖ Rb) := by
  have hRB : R * balanceWith s rB (adjLeft (Y := Y) F s) = R := by
    rw [← hRs]
    exact mul_source_of_idem R (by rw [hRs]; exact balanceWith_idem hrB isLeftActionOf_adjLeft)
  have hX : ∀ η, R * freeRA s Y rB * (lB η ⊗ₖ (1 : Matrix Y Y ℂ)) =
      (adjLeft (Y := Y) F s η ⊗ₖ (1 : Matrix Bc Bc ℂ)) * (R * freeRA s Y rB) := by
    intro η
    rw [Matrix.mul_assoc, freeRA_kron_one hc, ← Matrix.mul_assoc, hRl, Matrix.mul_assoc]
  have hXι : R * freeRA s Y rB * (ιB ⊗ₖ (1 : Matrix Y Y ℂ)) = R * (ιB ⊗ₖ unitIns (F := F) s Y) := by
    rw [freeRA, Matrix.mul_assoc, Matrix.mul_assoc, ← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one,
      ← Matrix.mul_assoc, hRB]
  have hB : ((1 : Matrix Ac Ac ℂ) ⊗ₖ (R * freeRA s Y rB)) * tasc (balanceWith s rA lB) (1 : Matrix Y Y ℂ) =
      tasc (balanceWith s rA (adjLeft (Y := Y) F s)) (1 : Matrix Bc Bc ℂ) *
        ((1 : Matrix Ac Ac ℂ) ⊗ₖ (R * freeRA s Y rB)) := by
    rw [tasc_balance, tasc_balance]
    simp only [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul]
    refine Finset.sum_congr rfl fun p _ => ?_
    congr 1
    rw [← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul, hX]
  unfold tripleIso tripleBal
  rw [← Matrix.mul_assoc, ← mul_kronecker_mul, Matrix.one_mul,
    show tasc (balanceWith s rA lB * (ιA ⊗ₖ ιB)) (1 : Matrix Y Y ℂ) =
      tasc (balanceWith s rA lB) (1 : Matrix Y Y ℂ) * (ιA ⊗ₖ (ιB ⊗ₖ (1 : Matrix Y Y ℂ))) by
      rw [← tasc_kron, tasc_mul, Matrix.mul_one],
    ← Matrix.mul_assoc, hB, Matrix.mul_assoc, ← mul_kronecker_mul, Matrix.one_mul, hXι, hkey, freeLA,
    Matrix.mul_assoc (balanceWith s (adjRight F s P) lB),
    show unitIns (F := F) s Y ⊗ₖ (1 : Matrix Bc Bc ℂ) * ((1 : Matrix Y Y ℂ) ⊗ₖ ιB) = unitIns (F := F) s Y ⊗ₖ ιB by
      rw [← mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]]
  simp only [Matrix.mul_assoc]
  rw [← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]

end PassRight

section Free

variable {F : CodeFamily Bool} {N : ℕ} {s : Fin N → Bool} {Y : Type} [Fintype Y] [DecidableEq Y]
  {Bc Ly : Type} [Fintype Bc] [DecidableEq Bc] [Fintype Ly] [DecidableEq Ly]
  {r l : (F.Tup s → ℂ) → Matrix Bc Bc ℂ} {P : F.Carrier Y}

/-- **A passage on `ι y ⊗ 𝟙 ⊗ t` through the free modules**: for a partial isometry `R` from `B ⊗_𝒜 (𝒜 ⊗ T)` onto
`(𝒜 ⊗ T) ⊗_𝒜 B`, `R (ι ⊗ 𝟙) = freeLA (freeLA^* R freeRA (ι ⊗ 1))`. -/
theorem pass_unitIns_free (hr : IsRightActionOf s r) (hl : IsLeftActionOf s l)
    (R : Matrix ((F.Tup s × Y) × Bc) (Bc × (F.Tup s × Y)) ℂ)
    (hRs : Rᴴ * R = balanceWith s r (adjLeft (Y := Y) F s))
    (hRt : R * Rᴴ = balanceWith s (adjRight F s P) l) (ι : Matrix Bc Ly ℂ) :
    R * (ι ⊗ₖ unitIns (F := F) s Y) =
      freeLA s Y P l * ((freeLA s Y P l)ᴴ * R * freeRA s Y r * (ι ⊗ₖ (1 : Matrix Y Y ℂ))) := by
  have hRB : R * (Rᴴ * R) = R :=
    mul_source_of_idem R (by rw [hRs]; exact balanceWith_idem hr isLeftActionOf_adjLeft)
  have hBh : (balanceWith s (adjRight F s P) l)ᴴ = balanceWith s (adjRight F s P) l := by
    rw [← hRt, conjTranspose_mul, conjTranspose_conjTranspose]
  have hFL := freeLA_range s Y P hl hBh
  have e1 : freeRA s Y r * (ι ⊗ₖ (1 : Matrix Y Y ℂ)) = balanceWith s r (adjLeft (Y := Y) F s) *
      (ι ⊗ₖ unitIns (F := F) s Y) := by
    rw [freeRA, Matrix.mul_assoc, ← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]
  simp only [← Matrix.mul_assoc]
  rw [hFL, ← hRt, show R * Rᴴ * R * freeRA s Y r * (ι ⊗ₖ (1 : Matrix Y Y ℂ)) =
    R * (Rᴴ * R) * (freeRA s Y r * (ι ⊗ₖ (1 : Matrix Y Y ℂ))) by simp only [Matrix.mul_assoc], hRB, e1, ← hRs,
    ← Matrix.mul_assoc, hRB]

end Free

section RenumUnit

variable {F : CodeFamily Bool} {N : ℕ} {sA sB : Fin N → Bool} {β : Matrix (F.Tup sB) (F.Tup sA) ℂ}
  (hβ : ListIso β) {Y : Type} [Fintype Y] [DecidableEq Y]

include hβ in
theorem renumW_unitIns : renumW β Y * unitIns (F := F) sA Y = unitIns (F := F) sB Y := by
  ext ⟨b, y⟩ y'
  have e := congrFun hβ.unit b
  simp only [Matrix.mulVec, dotProduct, CodeFamily.frameUnit, mul_one] at e
  simp only [renumW, unitIns, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.one_apply,
    Matrix.of_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  split_ifs <;> simp [e]

include hβ in
theorem renumW_adj_unitIns : (renumW β Y)ᴴ * unitIns (F := F) sB Y = unitIns (F := F) sA Y := by
  rw [← renumW_unitIns hβ, ← Matrix.mul_assoc, renumW_iso hβ, Matrix.one_mul]

end RenumUnit

section PlaceRenumUnit

open SymPlGH.Evaluation.Odd

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {charts : DoubleHadamardCharts D.presentation pair.rightSupport pair.leftSupport}
  {M : pair.ShoreMatrices C finite charts} {N : ℕ} {sA sB : Fin N → Bool}
  {β : Matrix ((shoreFamily M).Tup sB) ((shoreFamily M).Tup sA) ℂ} (hβ : ListIso β)
  (hP : ∀ T, RenumPasses β ((shoreKindCharts M).strCarrier T)) {pA : (shoreFamily M).Tup sA → ℂ}
  {Xo : Type} [Fintype Xo] [DecidableEq Xo]
  {cXA : ∀ T : List Bool, Matrix (((shoreFamily M).Tup sA × strType q (padded T)) × Xo)
    (Xo × ((shoreFamily M).Tup sA × strType q (padded T))) ℂ}
  {cXB : ∀ T : List Bool, Matrix (((shoreFamily M).Tup sB × strType q (padded T)) × Xo)
    (Xo × ((shoreFamily M).Tup sB × strType q (padded T))) ℂ}
  (hcX : ∀ T, (renumW β (strType q (padded T)) ⊗ₖ (1 : Matrix Xo Xo ℂ)) * cXA T =
    cXB T * ((1 : Matrix Xo Xo ℂ) ⊗ₖ renumW β (strType q (padded T))))
  {Ly : Type} [Fintype Ly] [DecidableEq Ly]

include hβ in
/-- **The renumbered passage on `ι y ⊗ 𝟙 ⊗ t`** is the passage before renumbering, then `β ⊗ 1`. -/
theorem renumber_R_unitIns (Yl : PlaceLift (M := M) (sort := sA) (pc := pA) Xo cXA) (T : List Bool)
    (ι : Matrix Yl.Λ.L Ly ℂ) :
    (Yl.renumber hβ hP hcX).R T * (ι ⊗ₖ unitIns (F := shoreFamily M) sB (strType q T) :
      Matrix ((Yl.renumber hβ hP hcX).Λ.L × ((shoreFamily M).Tup sB × strType q T)) (Ly × strType q T) ℂ) =
      (renumW β (strType q T) ⊗ₖ (1 : Matrix Yl.Λ.L Yl.Λ.L ℂ)) *
        (Yl.R T * (ι ⊗ₖ unitIns (F := shoreFamily M) sA (strType q T))) := by
  show conjLR (renumW β (strType q T)) (renumW β (strType q T)) (Yl.R T) *
      (ι ⊗ₖ unitIns (F := shoreFamily M) sB (strType q T)) = _
  rw [conjLR, Matrix.mul_assoc, Matrix.mul_assoc, ← mul_kronecker_mul, Matrix.one_mul,
    renumW_adj_unitIns hβ]

include hβ in
/-- **The free module on the left, renumbered**: `freeLA_B = (β ⊗ 1) freeLA_A`. -/
theorem freeLA_renumber (Yl : PlaceLift (M := M) (sort := sA) (pc := pA) Xo cXA) (T : List Bool) :
    freeLA sB (strType q T) ((shoreKindCharts M).strCarrier T) (Yl.renumber hβ hP hcX).Λ.bim.l =
      (renumW β (strType q T) ⊗ₖ (1 : Matrix Yl.Λ.L Yl.Λ.L ℂ)) *
        freeLA sA (strType q T) ((shoreKindCharts M).strCarrier T) Yl.Λ.bim.l := by
  rw [freeLA, freeLA, ← Matrix.mul_assoc, ← balance_renum_right hβ hP Yl.Λ.bim T, Matrix.mul_assoc,
    ← mul_kronecker_mul, Matrix.mul_one, renumW_unitIns hβ]
  rfl

end PlaceRenumUnit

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
  (B B' : BundleData (M := M) (xfer := xfer) (roots := roots) (conj := conj) (keep := keep) (positive := positive)
    (d := d) hpc)

/-- **`K₃ : Y̲ ⊗ (T ⊗ X̲) → Y^♮₂ ⊗ ((𝒜 ⊗ T) ⊗ X^♮₁)`**, the missing units inserted:
`y ⊗ t ⊗ x ↦ B₃ ((y ⊗ 𝟙) ⊗ (𝟙 ⊗ t) ⊗ (x ⊗ 𝟙))`. -/
noncomputable def pairTripleIso (T : List Bool) :
    Matrix (B'.second.Λ.L × (((shoreFamily M).Tup bundleSort4 × strType q T) × B.first.Λ.L))
      (B'.L × (strType q T × B.L)) ℂ :=
  tripleIso bundleSort4 B'.second.Λ.bim.r ((shoreKindCharts M).strCarrier T) B.first.Λ.bim.l
    (pairOnesIns bundleSort B'.L) (pairOnesIns bundleSort B.L)

/-- **`K₄ : T ⊗ (Y̲ ⊗ X̲) → (𝒜 ⊗ T) ⊗ (Y^♮₂ ⊗ X^♮₁)`**: `(freeLA ⊗ 1)(1 ⊗ J_{Y,X})`. -/
noncomputable def pairStrIsoLeft (T : List Bool) :
    Matrix (((shoreFamily M).Tup bundleSort4 × strType q T) × (B'.second.Λ.L × B.first.Λ.L))
      (strType q T × (B'.L × B.L)) ℂ :=
  strIsoLeft bundleSort4 ((shoreKindCharts M).strCarrier T) B'.second.Λ.bim.l
    (bundlePairIso M xfer roots conj keep positive d B' B)

section Pass

variable {M xfer roots conj keep positive d} {B B'}

/-- **`J_{X,Y}` inserts the units and balances**: `J_{X,Y} (x ⊗ y) = B ((x ⊗ 𝟙) ⊗ (y ⊗ 𝟙))` in
`X^♮₁ ⊗_{𝒪 ⊗ 𝒪'} Y^♮₂`. -/
theorem bundlePairIso_eq_balance :
    (bundlePairIso M xfer roots conj keep positive d B B' : Matrix (B.first.Λ.L × B'.second.Λ.L) (B.L × B'.L) ℂ) =
      balanceWith bundleSort4 B.first.Λ.bim.r B'.second.Λ.bim.l *
        (pairOnesIns bundleSort B.L ⊗ₖ pairOnesIns bundleSort B'.L :
          Matrix (B.first.Λ.L × B'.second.Λ.L) (B.L × B'.L) ℂ) := by
  have hM := shoreFamily_mixedLiteral (M := M)
  obtain ⟨hrt, -, -, hra⟩ := longer_actions M xfer roots conj keep positive d bundleSort bundleSort hpc B.X B.hk
    B.i B.hi B.hii
  obtain ⟨-, hlt', hla', -⟩ := longer_actions M xfer roots conj keep positive d bundleSort bundleSort hpc B'.X B'.hk
    B'.i B'.hi B'.hii
  have hτ := longer_tau_unitary M xfer roots conj keep positive d bundleSort bundleSort
    ((pair.rightSupport.card : ℝ) * pair.leftSupport.card * (q : ℝ)⁻¹) hpc B'.X B'.hk B'.i B'.hi B'.hii
  have hla2 : ∀ a, B'.second.Λ.bim.l ((shoreFamily M).appendedConst bundleSort bundleSort (Pi.single a 1)) =
      passLeftAct ((shoreFamily M).frameMul bundleSort)
        (longTau M bundleSort bundleSort (longerPassN M xfer roots conj keep positive d bundleSort bundleSort hpc B'.X)
          B'.i) (Pi.single a 1) := by
    intro a
    show B'.first.Λ.bim.l ((pairBraid M)ᴴ *ᵥ (shoreFamily M).appendedConst bundleSort bundleSort (Pi.single a 1)) = _
    rw [pairBraid_tail]
    exact hlt' _
  have hlt2 : ∀ b, B'.second.Λ.bim.l (tailVec (shoreFamily M) bundleSort bundleSort (Pi.single b 1)) =
      B'.base.Λ.bim.l (Pi.single b 1) ⊗ₖ (1 : Matrix ((shoreFamily M).Tup bundleSort) ((shoreFamily M).Tup bundleSort) ℂ) := by
    intro b
    show B'.first.Λ.bim.l ((pairBraid M)ᴴ *ᵥ tailVec (shoreFamily M) bundleSort bundleSort (Pi.single b 1)) = _
    rw [pairBraid_ac]
    exact hla' _
  exact bundlePairJ_eq_balance hM B.base.Λ.bim.isRightActionOf B'.base.Λ.bim.isLeftActionOf
    (bimod_r_point_herm hM B.base.Λ.bim) (bimod_l_point_herm hM B'.base.Λ.bim) ⟨hτ.2, hτ.1⟩
    (fun x o x' q => pairUR_long_apply bundleSort bundleSort B.first.Λ.bim.isRightActionOf B.base.Λ.bim.r
      (fun b => hrt _) (fun a => hra _) x o x' q)
    (fun p q y' => pairUL_long_apply bundleSort B'.second.Λ.bim.isLeftActionOf _ B'.base.Λ.bim.l hla2 hlt2 p q y')

/-- **`J_{Y,X}` inserts the units and balances, into `Y^♮₂ ⊗_{𝒪 ⊗ 𝒪'} X^♮₁`**: the product of the lift of `Y` at the
second numbers and that of `X` at the first. -/
theorem bundlePairIso_swap_eq_balance :
    (bundlePairIso M xfer roots conj keep positive d B' B : Matrix (B'.second.Λ.L × B.first.Λ.L) (B'.L × B.L) ℂ) =
      balanceWith bundleSort4 B'.second.Λ.bim.r B.first.Λ.bim.l *
        (pairOnesIns bundleSort B'.L ⊗ₖ pairOnesIns bundleSort B.L :
          Matrix (B'.second.Λ.L × B.first.Λ.L) (B'.L × B.L) ℂ) := by
  rw [bundle_balance_swap M xfer roots conj keep positive d B B']
  exact bundlePairIso_eq_balance (B := B') (B' := B)

/-- **The passage of the lift at the first numbers on `y ⊗ 𝟙 ⊗ t`**, from its reading on the free modules:
`R_{X₁,T} (ι ⊗ 𝟙) = freeLA_{X₁} (1 ⊗ ι) R̲_{X,T}`. -/
theorem bundleFirst_key_of (T : List Bool)
    (hS : (freeLA bundleSort4 (strType q T) ((shoreKindCharts M).strCarrier T) B.first.Λ.bim.l)ᴴ * B.first.R T *
        freeRA bundleSort4 (strType q T) B.first.Λ.bim.r *
        (pairOnesIns bundleSort B.L ⊗ₖ (1 : Matrix (strType q T) (strType q T) ℂ) :
          Matrix (B.first.Λ.L × strType q T) (B.L × strType q T) ℂ) =
      ((1 : Matrix (strType q T) (strType q T) ℂ) ⊗ₖ pairOnesIns bundleSort B.L :
          Matrix (strType q T × B.first.Λ.L) (strType q T × B.base.Λ.L) ℂ) * bundlePass B.base T) :
    B.first.R T * (pairOnesIns bundleSort B.L ⊗ₖ unitIns (F := shoreFamily M) bundleSort4 (strType q T) :
        Matrix (B.first.Λ.L × ((shoreFamily M).Tup bundleSort4 × strType q T)) (B.L × strType q T) ℂ) =
      freeLA bundleSort4 (strType q T) ((shoreKindCharts M).strCarrier T) B.first.Λ.bim.l *
        ((1 : Matrix (strType q T) (strType q T) ℂ) ⊗ₖ pairOnesIns bundleSort B.L :
          Matrix (strType q T × B.first.Λ.L) (strType q T × B.base.Λ.L) ℂ) * bundlePass B.base T := by
  have hkey1 := pass_unitIns_free B.first.Λ.bim.isRightActionOf B.first.Λ.bim.isLeftActionOf (B.first.R T)
    (B.first.isPass T).1 (B.first.isPass T).2.1
    (pairOnesIns bundleSort B.L : Matrix B.first.Λ.L B.L ℂ)
  rw [hS] at hkey1
  rw [hkey1, Matrix.mul_assoc]
  rfl

set_option maxHeartbeats 1000000 in
/-- **The passage of the lift at the second numbers on `y ⊗ 𝟙 ⊗ t`**: the renumbering of the lift at the first numbers
carries `R_{Y₁,T} (ι ⊗ 𝟙) = freeLA_{Y₁} (1 ⊗ ι) R̲_{Y,T}` to `R_{Y₂,T} (ι ⊗ 𝟙) = freeLA_{Y₂} (1 ⊗ ι) R̲_{Y,T}`. -/
theorem bundleSecond_key_of (T : List Bool)
    (hS : (freeLA bundleSort4 (strType q T) ((shoreKindCharts M).strCarrier T) B'.first.Λ.bim.l)ᴴ * B'.first.R T *
        freeRA bundleSort4 (strType q T) B'.first.Λ.bim.r *
        (pairOnesIns bundleSort B'.L ⊗ₖ (1 : Matrix (strType q T) (strType q T) ℂ) :
          Matrix (B'.first.Λ.L × strType q T) (B'.L × strType q T) ℂ) =
      ((1 : Matrix (strType q T) (strType q T) ℂ) ⊗ₖ pairOnesIns bundleSort B'.L :
          Matrix (strType q T × B'.first.Λ.L) (strType q T × B'.base.Λ.L) ℂ) * bundlePass B'.base T) :
    B'.second.R T * (pairOnesIns bundleSort B'.L ⊗ₖ unitIns (F := shoreFamily M) bundleSort4 (strType q T) :
        Matrix (B'.second.Λ.L × ((shoreFamily M).Tup bundleSort4 × strType q T)) (B'.L × strType q T) ℂ) =
      freeLA bundleSort4 (strType q T) ((shoreKindCharts M).strCarrier T) B'.second.Λ.bim.l *
        ((1 : Matrix (strType q T) (strType q T) ℂ) ⊗ₖ pairOnesIns bundleSort B'.L :
          Matrix (strType q T × B'.second.Λ.L) (strType q T × B'.base.Λ.L) ℂ) * bundlePass B'.base T := by
  have hkey1 := bundleFirst_key_of (B := B') T hS
  rw [Matrix.mul_assoc] at hkey1
  have e1 := renumber_R_unitIns (blockBraid_listIso _ bundleSort bundleSort)
    (fun T => ListPassNatural.strPassage (blockBraid_listPassNatural _ bundleSort bundleSort) (shoreKindCharts M) T)
    (fun T => Corner.GradeZeroRange.pass_renumber M xfer roots conj keep positive d
      (blockBraid_listIso _ bundleSort bundleSort) (blockBraid_listPassNatural _ bundleSort bundleSort)
      (pairPlace₁ M hpc) (pairPlace₂ M hpc) rfl (bundleBraid_realisable M xfer conj keep)
      (bundleBraid_adjoint_realisable M xfer conj keep) (pairLonger M xfer roots conj keep positive d hpc B'.X) T)
    B'.first T (pairOnesIns bundleSort B'.L)
  have e2 := freeLA_renumber (blockBraid_listIso _ bundleSort bundleSort)
    (fun T => ListPassNatural.strPassage (blockBraid_listPassNatural _ bundleSort bundleSort) (shoreKindCharts M) T)
    (fun T => Corner.GradeZeroRange.pass_renumber M xfer roots conj keep positive d
      (blockBraid_listIso _ bundleSort bundleSort) (blockBraid_listPassNatural _ bundleSort bundleSort)
      (pairPlace₁ M hpc) (pairPlace₂ M hpc) rfl (bundleBraid_realisable M xfer conj keep)
      (bundleBraid_adjoint_realisable M xfer conj keep) (pairLonger M xfer roots conj keep positive d hpc B'.X) T)
    B'.first T
  rw [hkey1] at e1
  refine e1.trans ?_
  have e3 := congrArg (fun (Z : Matrix (((shoreFamily M).Tup bundleSort4 × strType q T) × B'.second.Λ.L)
    (strType q T × B'.second.Λ.L) ℂ) => Z * (((1 : Matrix (strType q T) (strType q T) ℂ) ⊗ₖ pairOnesIns bundleSort B'.L :
    Matrix (strType q T × B'.second.Λ.L) (strType q T × B'.base.Λ.L) ℂ) * bundlePass B'.base T)) e2
  rw [Matrix.mul_assoc _ _ (bundlePass B'.base T)]
  exact (e3.trans (Matrix.mul_assoc _ _ _)).symm

theorem submatrix_id_mul_submatrix_equiv {m m' n n' p : Type} [Fintype n] [Fintype n'] (A : Matrix m n ℂ)
    (Bm : Matrix n' p ℂ) (f : m' → m) (e : n ≃ n') :
    A.submatrix f id * Bm.submatrix e id = A.submatrix f e.symm * Bm := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.submatrix_apply, id]
  rw [← Equiv.sum_comp e]
  simp only [Equiv.symm_apply_apply]

/-- **F3, the passage of `Y^♮₂` through the string, read on the bundles**, given the passage of the lift of `Y` at the
first numbers on `y ⊗ 𝟙 ⊗ t` (`freeLA^* R_{Y₁,T} freeRA (ι ⊗ 1) = (1 ⊗ ι) R̲_{Y,T}`):
`(R_{Y₂,T} ⊗ 1) K₃ = K₄ (R̲_{Y,T} ⊗ 1)`. -/
theorem pairTripleIso_pass_of (T : List Bool)
    (hS : (freeLA bundleSort4 (strType q T) ((shoreKindCharts M).strCarrier T) B'.first.Λ.bim.l)ᴴ * B'.first.R T *
        freeRA bundleSort4 (strType q T) B'.first.Λ.bim.r *
        (pairOnesIns bundleSort B'.L ⊗ₖ (1 : Matrix (strType q T) (strType q T) ℂ) :
          Matrix (B'.first.Λ.L × strType q T) (B'.L × strType q T) ℂ) =
      ((1 : Matrix (strType q T) (strType q T) ℂ) ⊗ₖ pairOnesIns bundleSort B'.L :
          Matrix (strType q T × B'.first.Λ.L) (strType q T × B'.base.Λ.L) ℂ) * bundlePass B'.base T) :
    (B'.second.R T ⊗ₖ (1 : Matrix B.first.Λ.L B.first.Λ.L ℂ)).submatrix
        (Equiv.prodAssoc ((shoreFamily M).Tup bundleSort4 × strType q T) B'.second.Λ.L B.first.Λ.L).symm id *
      (pairTripleIso M xfer roots conj keep positive d B B' T).submatrix
        (Equiv.prodAssoc B'.second.Λ.L ((shoreFamily M).Tup bundleSort4 × strType q T) B.first.Λ.L) id =
    pairStrIsoLeft M xfer roots conj keep positive d B B' T *
      ((bundlePass B'.base T : Matrix (strType q T × B'.L) (B'.L × strType q T) ℂ) ⊗ₖ
        (1 : Matrix B.L B.L ℂ)).submatrix (Equiv.prodAssoc (strType q T) B'.L B.L).symm
          (Equiv.prodAssoc B'.L (strType q T) B.L).symm := by
  rw [submatrix_id_mul_submatrix_equiv]
  have h := tripleIso_pass (lA := B.first.Λ.bim.l) B'.second.Λ.bim.isRightActionOf
    (fun η η' => (B'.second.Λ.bim.comm η' η).symm) (B'.second.R T) (B'.second.isPass T).1
    (B'.second.isPass T).2.2.2.1 _ (pairOnesIns bundleSort B.L : Matrix B.first.Λ.L B.L ℂ) _
    (bundleSecond_key_of T hS)
  unfold pairStrIsoLeft
  rw [bundlePairIso_swap_eq_balance]
  exact h

/-- **`K₄` is an isometry onto `(1 ⊗ B_{Y₂,X₁})(B_{𝒜⊗T,Y₂} ⊗ 1)`.** -/
theorem pairStrIsoLeft_spec (T : List Bool) :
    (pairStrIsoLeft M xfer roots conj keep positive d B B' T)ᴴ * pairStrIsoLeft M xfer roots conj keep positive d B B' T = 1 ∧
      pairStrIsoLeft M xfer roots conj keep positive d B B' T * (pairStrIsoLeft M xfer roots conj keep positive d B B' T)ᴴ =
        ((1 : Matrix ((shoreFamily M).Tup bundleSort4 × strType q T) _ ℂ) ⊗ₖ
            balanceWith bundleSort4 B'.second.Λ.bim.r B.first.Λ.bim.l) *
          tasc (balanceWith bundleSort4 (adjRight (shoreFamily M) bundleSort4 ((shoreKindCharts M).strCarrier T))
            B'.second.Λ.bim.l) (1 : Matrix B.first.Λ.L B.first.Λ.L ℂ) := by
  have hBh : (balanceWith bundleSort4 (adjRight (shoreFamily M) bundleSort4 ((shoreKindCharts M).strCarrier T))
      B'.second.Λ.bim.l)ᴴ = balanceWith bundleSort4 (adjRight (shoreFamily M) bundleSort4
        ((shoreKindCharts M).strCarrier T)) B'.second.Λ.bim.l := by
    rw [← (B'.second.isPass T).2.1, conjTranspose_mul, conjTranspose_conjTranspose]
  obtain ⟨hJ, hJJ⟩ := bundlePairIso_spec M xfer roots conj keep positive d B' B
  rw [← bundle_balance_swap M xfer roots conj keep positive d B B'] at hJJ
  exact ⟨strIsoLeft_iso B'.second.Λ.bim.isLeftActionOf hBh _ hJ,
    strIsoLeft_range B'.second.Λ.bim.isLeftActionOf (fun η η' => (B'.second.Λ.bim.comm η' η).symm) hBh _ hJJ⟩

/-- **`K₃` is an isometry onto the product over `𝒜` of `Y^♮₂`, `𝒜 ⊗ T` and `X^♮₁`**, given the passage of the lift
of `Y` at the first numbers on `y ⊗ 𝟙 ⊗ t`. -/
theorem pairTripleIso_spec_of (T : List Bool)
    (hS : (freeLA bundleSort4 (strType q T) ((shoreKindCharts M).strCarrier T) B'.first.Λ.bim.l)ᴴ * B'.first.R T *
        freeRA bundleSort4 (strType q T) B'.first.Λ.bim.r *
        (pairOnesIns bundleSort B'.L ⊗ₖ (1 : Matrix (strType q T) (strType q T) ℂ) :
          Matrix (B'.first.Λ.L × strType q T) (B'.L × strType q T) ℂ) =
      ((1 : Matrix (strType q T) (strType q T) ℂ) ⊗ₖ pairOnesIns bundleSort B'.L :
          Matrix (strType q T × B'.first.Λ.L) (strType q T × B'.base.Λ.L) ℂ) * bundlePass B'.base T) :
    (pairTripleIso M xfer roots conj keep positive d B B' T)ᴴ * pairTripleIso M xfer roots conj keep positive d B B' T = 1 ∧
      pairTripleIso M xfer roots conj keep positive d B B' T * (pairTripleIso M xfer roots conj keep positive d B B' T)ᴴ =
        tripleBal bundleSort4 B'.second.Λ.bim.r ((shoreKindCharts M).strCarrier T) B.first.Λ.bim.l := by
  have hM := shoreFamily_mixedLiteral (M := M)
  obtain ⟨hJ, hJJ⟩ := bundlePairIso_spec M xfer roots conj keep positive d B' B
  rw [← bundle_balance_swap M xfer roots conj keep positive d B B'] at hJJ
  rw [bundlePairIso_swap_eq_balance] at hJ hJJ
  exact tripleIso_spec B'.second.Λ.bim.isRightActionOf B'.second.Λ.bim.isLeftActionOf B.first.Λ.bim.isLeftActionOf
    (fun η η' => (B'.second.Λ.bim.comm η' η).symm) (B'.second.R T) (B'.second.isPass T).1 (B'.second.isPass T).2.1
    (B'.second.isPass T).2.2.2.1 _ _ (bundlePass B'.base T) (bundlePass_unitary hM B'.base T).1
    (bundlePass_unitary hM B'.base T).2 hJ hJJ (bundleSecond_key_of T hS)

end Pass

section Right

variable {M xfer roots conj keep positive d}

/-- **`K₅ : X̲ ⊗ (T ⊗ Y̲) → X^♮₁ ⊗ ((𝒜 ⊗ T) ⊗ Y^♮₂)`**, the missing units inserted:
`x ⊗ t ⊗ y ↦ B₃ ((x ⊗ 𝟙) ⊗ (𝟙 ⊗ t) ⊗ (y ⊗ 𝟙))`. -/
noncomputable def pairTripleIsoRight (T : List Bool) :
    Matrix (B.first.Λ.L × (((shoreFamily M).Tup bundleSort4 × strType q T) × B'.second.Λ.L))
      (B.L × (strType q T × B'.L)) ℂ :=
  tripleIso bundleSort4 B.first.Λ.bim.r ((shoreKindCharts M).strCarrier T) B'.second.Λ.bim.l
    (pairOnesIns bundleSort B.L) (pairOnesIns bundleSort B'.L)

variable {B B'}

/-- **`K₁` lies in the product over `𝒜` of the three factors**: `dom K₁ = K₁`. -/
theorem pairStrIso_dom (T : List Bool) :
    ((balanceWith bundleSort4 B.first.Λ.bim.r B'.second.Λ.bim.l ⊗ₖ
        (1 : Matrix ((shoreFamily M).Tup bundleSort4 × strType q T) ((shoreFamily M).Tup bundleSort4 × strType q T) ℂ)).submatrix
          (Equiv.prodAssoc B.first.Λ.L B'.second.Λ.L ((shoreFamily M).Tup bundleSort4 × strType q T)).symm
          (Equiv.prodAssoc B.first.Λ.L B'.second.Λ.L ((shoreFamily M).Tup bundleSort4 × strType q T)).symm *
        ((1 : Matrix B.first.Λ.L B.first.Λ.L ℂ) ⊗ₖ balanceWith bundleSort4 B'.second.Λ.bim.r
          (adjLeft (Y := strType q T) (shoreFamily M) bundleSort4))) *
      pairStrIso M xfer roots conj keep positive d B B' T = pairStrIso M xfer roots conj keep positive d B B' T := by
  unfold pairStrIso pairIsoL
  rw [bundlePairIso_eq_balance]
  exact freeRA_dom B.first.Λ.bim.isRightActionOf B'.second.Λ.bim.isRightActionOf B'.second.Λ.bim.isLeftActionOf
    (fun η η' => (B'.second.Λ.bim.comm η' η).symm) _ _

/-- **G1, the passage of `Y^♮₂` through the string beside `X^♮₁`, read on the bundles**, given the passage of the lift
of `Y` at the first numbers on `y ⊗ 𝟙 ⊗ t`: `(1 ⊗ R_{Y₂,T}) K₁ = K₅ (1 ⊗ R̲_{Y,T})`. -/
theorem pairStrIso_pass_of (T : List Bool)
    (hS : (freeLA bundleSort4 (strType q T) ((shoreKindCharts M).strCarrier T) B'.first.Λ.bim.l)ᴴ * B'.first.R T *
        freeRA bundleSort4 (strType q T) B'.first.Λ.bim.r *
        (pairOnesIns bundleSort B'.L ⊗ₖ (1 : Matrix (strType q T) (strType q T) ℂ) :
          Matrix (B'.first.Λ.L × strType q T) (B'.L × strType q T) ℂ) =
      ((1 : Matrix (strType q T) (strType q T) ℂ) ⊗ₖ pairOnesIns bundleSort B'.L :
          Matrix (strType q T × B'.first.Λ.L) (strType q T × B'.base.Λ.L) ℂ) * bundlePass B'.base T) :
    ((1 : Matrix B.first.Λ.L B.first.Λ.L ℂ) ⊗ₖ B'.second.R T) * pairStrIso M xfer roots conj keep positive d B B' T =
      pairTripleIsoRight B B' T *
        ((1 : Matrix B.L B.L ℂ) ⊗ₖ bundlePass B'.base T :
          Matrix (B.L × (strType q T × B'.L)) (B.L × (B'.L × strType q T)) ℂ) := by
  unfold pairStrIso pairIsoL pairTripleIsoRight
  rw [bundlePairIso_eq_balance]
  exact tripleIso_pass_right B'.second.Λ.bim.isRightActionOf (fun η η' => (B'.second.Λ.bim.comm η' η).symm)
    (B'.second.R T) (B'.second.isPass T).1 (B'.second.isPass T).2.2.1 _ _ _ (bundleSecond_key_of T hS)

/-- **G2, the passage of `X^♮₁` through the string beside `Y^♮₂`, read on the bundles**, given the passage of the lift
of `X` at the first numbers on `x ⊗ 𝟙 ⊗ t`: `(R_{X₁,T} ⊗ 1) K₅ = K₆ (R̲_{X,T} ⊗ 1)`,
`K₆ = (freeLA_{X₁} ⊗ 1)(1 ⊗ J_{X,Y})`. -/
theorem pairTripleIsoRight_pass_of (T : List Bool)
    (hS : (freeLA bundleSort4 (strType q T) ((shoreKindCharts M).strCarrier T) B.first.Λ.bim.l)ᴴ * B.first.R T *
        freeRA bundleSort4 (strType q T) B.first.Λ.bim.r *
        (pairOnesIns bundleSort B.L ⊗ₖ (1 : Matrix (strType q T) (strType q T) ℂ) :
          Matrix (B.first.Λ.L × strType q T) (B.L × strType q T) ℂ) =
      ((1 : Matrix (strType q T) (strType q T) ℂ) ⊗ₖ pairOnesIns bundleSort B.L :
          Matrix (strType q T × B.first.Λ.L) (strType q T × B.base.Λ.L) ℂ) * bundlePass B.base T) :
    (B.first.R T ⊗ₖ (1 : Matrix B'.second.Λ.L B'.second.Λ.L ℂ)).submatrix
        (Equiv.prodAssoc ((shoreFamily M).Tup bundleSort4 × strType q T) B.first.Λ.L B'.second.Λ.L).symm
        (Equiv.prodAssoc B.first.Λ.L ((shoreFamily M).Tup bundleSort4 × strType q T) B'.second.Λ.L).symm *
      pairTripleIsoRight B B' T =
    strIsoLeft bundleSort4 ((shoreKindCharts M).strCarrier T) B.first.Λ.bim.l
        (pairIsoL M xfer roots conj keep positive d B B') *
      ((bundlePass B.base T : Matrix (strType q T × B.L) (B.L × strType q T) ℂ) ⊗ₖ
        (1 : Matrix B'.L B'.L ℂ)).submatrix (Equiv.prodAssoc (strType q T) B.L B'.L).symm
          (Equiv.prodAssoc B.L (strType q T) B'.L).symm := by
  unfold pairIsoL pairTripleIsoRight
  rw [bundlePairIso_eq_balance]
  exact tripleIso_pass B.first.Λ.bim.isRightActionOf (fun η η' => (B.first.Λ.bim.comm η' η).symm) (B.first.R T)
    (B.first.isPass T).1 (B.first.isPass T).2.2.2.1 _ _ _ (bundleFirst_key_of T hS)

end Right

end SymPlGH.Paper.Section15Steps
