module

public import SymPlGH.Paper.Section15StepsLiftsSecondWay
public import SymPlGH.Paper.Section15StepsLiftsPadProduct
public import SymPlGH.Paper.Section15StepsLiftsCap

/-!
# Section 15.11, Lemma 15.48 ((10d)): the wire `Z` as a range in the padded string

* `padConc_adjLeft`, `padConc_adjRight`: the concatenation `C : M ⊗ (𝒩 ⊗ T) ⊗ H → T⁺` carries the left action on
  `M` and the right action on `H` to the two actions on `T⁺`; `padConc_coisometry_gen`: `C C^* = 1`;
  `padConc_gram_comm`: `C^* C` commutes with `1 ⊗ E ⊗ 1` for `E` commuting with the two actions.
* `isPlace_facts`: a place acts by self-adjoint idempotents from both sides and is central.
* `realPad_returning`: `l(p_c) r(p_c) ρ⁺ = ρ⁺ (M ⊗ 1 ⊗ H)`; `realPad_triple`: `ρ⁺ ρ⁺* ρ⁺ = ν ρ⁺`.
* `zRange_herm`, `zRange_idem`, `zRange_below`, `zRange_comm`: `Q_Z` is an orthogonal projection below the padded
  string returning to the place, commuting with the two actions.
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

section Generic

variable {l r : ℕ} {Pr : Presentation l r} {R : ResiduePalette Pr} {F : CodeFamily Bool} {q : ℕ}
  (K : KindCharts R F q) {N : ℕ} (sort : Fin N → Bool)

/-- **The concatenation of the padding carries the left action on `M`**: `l(η) C = C (l(η) ⊗ 1 ⊗ 1)`. -/
theorem padConc_adjLeft (T : List Bool) (η : F.Tup sort → ℂ) :
    adjLeft (Y := strType q (padded T)) F sort η * padConc K sort T =
      padConc K sort T * ((adjLeft (Y := strType q [true]) F sort η ⊗ₖ
        (1 : Matrix (F.Tup sort × strType q T) (F.Tup sort × strType q T) ℂ)) ⊗ₖ
        (1 : Matrix (F.Tup sort × strType q [false]) (F.Tup sort × strType q [false]) ℂ)) := by
  set εA := strConcatTo K sort (true :: T) [false] (padded T) rfl with hεA
  set εB := strConcatTo K sort [true] T (true :: T) rfl with hεB
  have hlA : εA * (adjLeft (Y := strType q (true :: T)) F sort η ⊗ₖ
      (1 : Matrix (F.Tup sort × strType q [false]) (F.Tup sort × strType q [false]) ℂ)) =
      adjLeft (Y := strType q (padded T)) F sort η * εA :=
    strConcat_adjLeft (K := K) (sort := sort) (true :: T) [false] η
  have hlB : εB * (adjLeft (Y := strType q [true]) F sort η ⊗ₖ
      (1 : Matrix (F.Tup sort × strType q T) (F.Tup sort × strType q T) ℂ)) =
      adjLeft (Y := strType q (true :: T)) F sort η * εB :=
    strConcat_adjLeft (K := K) (sort := sort) [true] T η
  have e1 : padConc K sort T = εA * (εB ⊗ₖ
      (1 : Matrix (F.Tup sort × strType q [false]) (F.Tup sort × strType q [false]) ℂ)) := rfl
  rw [e1, ← Matrix.mul_assoc, ← hlA, Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_kronecker_mul,
    Matrix.one_mul, ← hlB]
  congr 1
  rw [← Matrix.mul_kronecker_mul, Matrix.one_mul]

/-- **The concatenation of the padding carries the right action on `H`**: `r(η) C = C (1 ⊗ 1 ⊗ r(η))`. -/
theorem padConc_adjRight (T : List Bool) (η : F.Tup sort → ℂ) :
    adjRight F sort (K.strCarrier (padded T)) η * padConc K sort T =
      padConc K sort T * ((1 : Matrix ((F.Tup sort × strType q [true]) × (F.Tup sort × strType q T))
        ((F.Tup sort × strType q [true]) × (F.Tup sort × strType q T)) ℂ) ⊗ₖ
        adjRight F sort (K.strCarrier [false]) η) := by
  set εA := strConcatTo K sort (true :: T) [false] (padded T) rfl with hεA
  set εB := strConcatTo K sort [true] T (true :: T) rfl with hεB
  have hrA : εA * ((1 : Matrix (F.Tup sort × strType q (true :: T)) (F.Tup sort × strType q (true :: T)) ℂ) ⊗ₖ
      adjRight F sort (K.strCarrier [false]) η) = adjRight F sort (K.strCarrier (padded T)) η * εA :=
    strConcat_adjRight K sort (true :: T) [false] η
  have e1 : padConc K sort T = εA * (εB ⊗ₖ
      (1 : Matrix (F.Tup sort × strType q [false]) (F.Tup sort × strType q [false]) ℂ)) := rfl
  rw [e1, ← Matrix.mul_assoc, ← hrA, Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_kronecker_mul,
    ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one, Matrix.one_mul, Matrix.mul_one]

/-- **The concatenation of the padding is a coisometry**, `C C^* = 1`. -/
theorem padConc_coisometry_gen (T : List Bool) : padConc K sort T * (padConc K sort T)ᴴ = 1 := by
  unfold padConc
  rw [conjTranspose_mul, conjTranspose_kronecker, conjTranspose_one, Matrix.mul_assoc,
    ← Matrix.mul_assoc (strConcatTo K sort [true] T (true :: T) rfl ⊗ₖ _), ← mul_kronecker_mul,
    strConcatTo_coisometry, Matrix.one_mul, Matrix.one_kronecker_one, Matrix.one_mul, strConcatTo_coisometry]

end Generic

section GenericTwo

variable {l r : ℕ} {Pr : Presentation l r} {R : ResiduePalette Pr} {F : CodeFamily Bool} {q : ℕ}
  (K : KindCharts R F q) {n : ℕ} (sort : Fin (n + 2) → Bool)

/-- **A map of `𝒩 ⊗ T` commuting with the two actions commutes with the Gram matrix of the padding**:
`C^* C (1 ⊗ E ⊗ 1) = (1 ⊗ E ⊗ 1) C^* C`. -/
theorem padConc_gram_comm (T : List Bool) (E : Matrix (F.Tup sort × strType q T) (F.Tup sort × strType q T) ℂ)
    (hEl : ∀ η, E * adjLeft F sort η = adjLeft F sort η * E)
    (hEr : ∀ η, E * adjRight F sort (K.strCarrier T) η = adjRight F sort (K.strCarrier T) η * E) :
    (padConc K sort T)ᴴ * padConc K sort T *
        (((1 : Matrix (F.Tup sort × strType q [true]) (F.Tup sort × strType q [true]) ℂ) ⊗ₖ E) ⊗ₖ
          (1 : Matrix (F.Tup sort × strType q [false]) (F.Tup sort × strType q [false]) ℂ)) =
      (((1 : Matrix (F.Tup sort × strType q [true]) (F.Tup sort × strType q [true]) ℂ) ⊗ₖ E) ⊗ₖ
          (1 : Matrix (F.Tup sort × strType q [false]) (F.Tup sort × strType q [false]) ℂ)) *
        ((padConc K sort T)ᴴ * padConc K sort T) := by
  rw [padConc_gram]
  have h1 : (balanceWith sort (adjRight F sort (K.strCarrier [true])) (adjLeft (Y := strType q T) F sort) ⊗ₖ
        (1 : Matrix (F.Tup sort × strType q [false]) (F.Tup sort × strType q [false]) ℂ)) *
      (((1 : Matrix (F.Tup sort × strType q [true]) (F.Tup sort × strType q [true]) ℂ) ⊗ₖ E) ⊗ₖ
        (1 : Matrix (F.Tup sort × strType q [false]) (F.Tup sort × strType q [false]) ℂ)) =
      (((1 : Matrix (F.Tup sort × strType q [true]) (F.Tup sort × strType q [true]) ℂ) ⊗ₖ E) ⊗ₖ
        (1 : Matrix (F.Tup sort × strType q [false]) (F.Tup sort × strType q [false]) ℂ)) *
      (balanceWith sort (adjRight F sort (K.strCarrier [true])) (adjLeft (Y := strType q T) F sort) ⊗ₖ
        (1 : Matrix (F.Tup sort × strType q [false]) (F.Tup sort × strType q [false]) ℂ)) := by
    rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul,
      (balanceWith_commute_right (sort := sort) (rX := adjRight F sort (K.strCarrier [true])) hEl).symm]
  have h2 : ((1 : Matrix (F.Tup sort × strType q [true]) (F.Tup sort × strType q [true]) ℂ) ⊗ₖ
        balanceWith sort (adjRight F sort (K.strCarrier T)) (adjLeft (Y := strType q [false]) F sort)).submatrix
        (Equiv.prodAssoc _ _ _) (Equiv.prodAssoc _ _ _) *
      (((1 : Matrix (F.Tup sort × strType q [true]) (F.Tup sort × strType q [true]) ℂ) ⊗ₖ E) ⊗ₖ
        (1 : Matrix (F.Tup sort × strType q [false]) (F.Tup sort × strType q [false]) ℂ)) =
      (((1 : Matrix (F.Tup sort × strType q [true]) (F.Tup sort × strType q [true]) ℂ) ⊗ₖ E) ⊗ₖ
        (1 : Matrix (F.Tup sort × strType q [false]) (F.Tup sort × strType q [false]) ℂ)) *
      ((1 : Matrix (F.Tup sort × strType q [true]) (F.Tup sort × strType q [true]) ℂ) ⊗ₖ
        balanceWith sort (adjRight F sort (K.strCarrier T)) (adjLeft (Y := strType q [false]) F sort)).submatrix
        (Equiv.prodAssoc _ _ _) (Equiv.prodAssoc _ _ _) := by
    rw [← one_kron_kron_assoc, Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv, ← Matrix.mul_kronecker_mul,
      ← Matrix.mul_kronecker_mul, Matrix.one_mul,
      (balanceWith_commute_left (sort := sort) (lX' := adjLeft (Y := strType q [false]) F sort) hEr).symm]
  rw [Matrix.mul_assoc, h2, ← Matrix.mul_assoc, h1, Matrix.mul_assoc]

end GenericTwo

section Shore

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {charts : DoubleHadamardCharts D.presentation pair.rightSupport pair.leftSupport}
  {M : pair.ShoreMatrices C finite charts} {N : ℕ} {sort : Fin N → Bool}
  {pc pc' : CodeFamily.Tup (shoreFamily M) sort → ℂ} {Yo : Type} [Fintype Yo] [DecidableEq Yo]
  {cY : ∀ T : List Bool, Matrix ((CodeFamily.Tup (shoreFamily M) sort × strType q (padded T)) × Yo)
    (Yo × (CodeFamily.Tup (shoreFamily M) sort × strType q (padded T))) ℂ}

local notation "G" => CodeFamily.Tup (shoreFamily M) sort
local notation "Gm" => CodeFamily.Tup (shoreFamily M) sort × strType q [true]
local notation "Gh" => CodeFamily.Tup (shoreFamily M) sort × strType q [false]

/-- **A place is a central projection** of the list algebra, acting by self-adjoint idempotents from both sides. -/
theorem isPlace_facts (hpc : IsPlace M sort pc) :
    (∀ (Y : Type) [Fintype Y] [DecidableEq Y],
      adjLeft (Y := Y) (shoreFamily M) sort pc * adjLeft (shoreFamily M) sort pc = adjLeft (shoreFamily M) sort pc ∧
        (adjLeft (Y := Y) (shoreFamily M) sort pc)ᴴ = adjLeft (shoreFamily M) sort pc) ∧
    (∀ (Y : Type) [Fintype Y] [DecidableEq Y] (W : (shoreFamily M).Carrier Y),
      adjRight (shoreFamily M) sort W pc * adjRight (shoreFamily M) sort W pc = adjRight (shoreFamily M) sort W pc ∧
        (adjRight (shoreFamily M) sort W pc)ᴴ = adjRight (shoreFamily M) sort W pc) ∧
    (∀ η, (shoreFamily M).frameProd sort pc η = (shoreFamily M).frameProd sort η pc) := by
  obtain ⟨lnum, rnum, hl, hr, a, b, ha, hb, rfl⟩ := hpc
  have kL : ∀ (s : Bool) (x : (shoreFamily M).X s), s = false → HEq x charts.left.referenceClass →
      (shoreFamily M).PointFlips s x := by
    rintro s x rfl h
    rw [eq_of_heq h]
    exact M.flipsL
  have kR : ∀ (s : Bool) (x : (shoreFamily M).X s), s = true → HEq x charts.right.referenceClass →
      (shoreFamily M).PointFlips s x := by
    rintro s x rfl h
    rw [eq_of_heq h]
    exact M.flipsR
  have fa := kL _ a hl ha
  have fb := kR _ b hr hb
  refine ⟨fun Y _ _ => ⟨adjLeft_place_idem sort fa fb, adjLeft_place_herm sort fa fb⟩,
    fun Y _ _ W => ⟨adjRight_place_idem sort W fa fb, adjRight_place_herm sort W fa fb⟩,
    fun η => place_central sort fa fb η⟩

theorem zLegs_herm (hpc : IsPlace M sort pc) (L : Type) [Fintype L] [DecidableEq L] :
    (zLegs M sort pc L)ᴴ = zLegs M sort pc L := by
  obtain ⟨hl, hr, -⟩ := isPlace_facts hpc
  unfold zLegs legMs legHs
  rw [conjTranspose_kronecker, conjTranspose_kronecker, conjTranspose_one, (hl _).2, (hr _ _).2]

theorem zLegs_idem (hpc : IsPlace M sort pc) (L : Type) [Fintype L] [DecidableEq L] :
    zLegs M sort pc L * zLegs M sort pc L = zLegs M sort pc L := by
  obtain ⟨hl, hr, -⟩ := isPlace_facts hpc
  unfold zLegs legMs legHs
  rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, (hl _).1, (hr _ _).1, Matrix.one_mul]

/-- **The realised padding lands in the padded string returning to the place**: `l(p_c) r(p_c) ρ⁺ = ρ⁺ (M ⊗ 1 ⊗ H)`. -/
theorem realPad_returning {L : Type} [Fintype L] [DecidableEq L] (T : List Bool) (ρ : Matrix (G × strType q T) L ℂ) :
    returning (shoreKindCharts M) sort pc (padded T) * realPad M sort T ρ =
      realPad M sort T ρ * zLegs M sort pc L := by
  unfold realPad zLegs
  rw [← Matrix.mul_assoc, returning_padConc, Matrix.mul_assoc, Matrix.mul_assoc]
  congr 1
  simp only [← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]

/-- **The realised padding is a multiple of a partial isometry**: `ρ⁺ ρ⁺* ρ⁺ = ν ρ⁺`, for a realisation `ρ` with
`ρ^* ρ = ν`, at a place. -/
theorem realPad_triple (hpc : IsPlace M sort pc) (Y : PlaceLift (pc := pc') Yo cY) (n : ℕ)
    (ρ : Matrix (G × strType q (realPow n)) Y.Λ.L ℂ) (ν : ℝ) (hρ : IsRealisation Y n ρ ν) :
    realPad M sort (realPow n) ρ * (realPad M sort (realPow n) ρ)ᴴ * realPad M sort (realPow n) ρ =
      (ν : ℂ) • realPad M sort (realPow n) ρ := by
  obtain ⟨lnum, rnum, hl, hr, -, -, -, -, -⟩ := hpc
  have hne : lnum ≠ rnum := fun e => by rw [e, hr] at hl; exact Bool.noConfusion hl
  obtain ⟨k, rfl⟩ : ∃ k, N = k + 2 := by
    refine ⟨N - 2, ?_⟩
    have h1 : lnum.val ≠ rnum.val := fun e => hne (Fin.ext e)
    have := lnum.isLt
    have := rnum.isLt
    omega
  have hν : (ν : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hρ.1)
  set E := (ν : ℂ)⁻¹ • (ρ * ρᴴ) with hE
  have hEl : ∀ η, E * adjLeft (shoreFamily M) sort η = adjLeft (shoreFamily M) sort η * E :=
    fun η => (realisation_comm hρ η).1
  have hEr : ∀ η, E * adjRight (shoreFamily M) sort ((shoreKindCharts M).strCarrier (realPow n)) η =
      adjRight (shoreFamily M) sort ((shoreKindCharts M).strCarrier (realPow n)) η * E :=
    fun η => (realisation_comm hρ η).2.2.1
  have hEρ : E * ρ = ρ := by
    rw [hE, Matrix.smul_mul, Matrix.mul_assoc, hρ.2.1, Matrix.mul_smul, Matrix.mul_one, smul_smul,
      inv_mul_cancel₀ hν, one_smul]
  have hρρ : ρ * ρᴴ = (ν : ℂ) • E := by rw [hE, smul_smul, mul_inv_cancel₀ hν, one_smul]
  have hgc := padConc_gram_comm (shoreKindCharts M) sort (realPow n) E hEl hEr
  have hco := padConc_coisometry_gen (shoreKindCharts M) sort (realPow n)
  unfold realPad
  set Cc := padConc (shoreKindCharts M) sort (realPow n)
  set W : Matrix (((CodeFamily.Tup (shoreFamily M) sort × strType q [true]) × (CodeFamily.Tup (shoreFamily M) sort × strType q (realPow n))) × (CodeFamily.Tup (shoreFamily M) sort × strType q [false])) (((CodeFamily.Tup (shoreFamily M) sort × strType q [true]) × Y.Λ.L) × (CodeFamily.Tup (shoreFamily M) sort × strType q [false])) ℂ :=
    ((1 : Matrix (CodeFamily.Tup (shoreFamily M) sort × strType q [true]) (CodeFamily.Tup (shoreFamily M) sort × strType q [true]) ℂ) ⊗ₖ ρ) ⊗ₖ (1 : Matrix (CodeFamily.Tup (shoreFamily M) sort × strType q [false]) (CodeFamily.Tup (shoreFamily M) sort × strType q [false]) ℂ) with hW
  set WE : Matrix (((CodeFamily.Tup (shoreFamily M) sort × strType q [true]) × (CodeFamily.Tup (shoreFamily M) sort × strType q (realPow n))) × (CodeFamily.Tup (shoreFamily M) sort × strType q [false])) (((CodeFamily.Tup (shoreFamily M) sort × strType q [true]) × (CodeFamily.Tup (shoreFamily M) sort × strType q (realPow n))) × (CodeFamily.Tup (shoreFamily M) sort × strType q [false])) ℂ :=
    ((1 : Matrix (CodeFamily.Tup (shoreFamily M) sort × strType q [true]) (CodeFamily.Tup (shoreFamily M) sort × strType q [true]) ℂ) ⊗ₖ E) ⊗ₖ (1 : Matrix (CodeFamily.Tup (shoreFamily M) sort × strType q [false]) (CodeFamily.Tup (shoreFamily M) sort × strType q [false]) ℂ) with hWE
  have hWW : W * Wᴴ = (ν : ℂ) • WE := by
    rw [hW, hWE, conjTranspose_kronecker, conjTranspose_kronecker, conjTranspose_one, conjTranspose_one,
      ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.one_mul, hρρ,
      Matrix.kronecker_smul, Matrix.smul_kronecker]
  have hWEW : WE * W = W := by
    rw [hWE, hW, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.one_mul, hEρ]
  calc Cc * W * (Cc * W)ᴴ * (Cc * W) = Cc * (W * Wᴴ) * (Ccᴴ * Cc * W) := by
        rw [conjTranspose_mul]; simp only [Matrix.mul_assoc]
    _ = (ν : ℂ) • (Cc * (WE * (Ccᴴ * Cc)) * W) := by
        rw [hWW, Matrix.mul_smul, Matrix.smul_mul]; simp only [Matrix.mul_assoc]
    _ = (ν : ℂ) • (Cc * W) := by
        rw [← hgc]
        congr 1
        rw [show Cc * (Ccᴴ * Cc * WE) * W = (Cc * Ccᴴ) * Cc * (WE * W) by simp only [Matrix.mul_assoc], hco,
          Matrix.one_mul, hWEW]

/-- **`Q_Z` is self-adjoint.** -/
theorem zRange_herm (hpc : IsPlace M sort pc) {L : Type} [Fintype L] [DecidableEq L]
    (B : BimoduleWire ((shoreFamily M).frameMul sort) ((shoreFamily M).frameUnit sort) L) (T : List Bool)
    (ρ : Matrix (G × strType q T) L ℂ) (ν : ℝ) :
    (zRange M sort pc B T ρ ν)ᴴ = zRange M sort pc B T ρ ν := by
  unfold zRange
  rw [conjTranspose_smul, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, zLegs_herm hpc,
    ofReal_inv_star, Matrix.mul_assoc]

/-- **`Q_Z` lies below the padded string returning to the place.** -/
theorem zRange_below (hpc : IsPlace M sort pc) {L : Type} [Fintype L] [DecidableEq L]
    (B : BimoduleWire ((shoreFamily M).frameMul sort) ((shoreFamily M).frameUnit sort) L) (T : List Bool)
    (ρ : Matrix (G × strType q T) L ℂ) (ν : ℝ) :
    returning (shoreKindCharts M) sort pc (padded T) * zRange M sort pc B T ρ ν = zRange M sort pc B T ρ ν := by
  unfold zRange
  rw [Matrix.mul_smul]
  congr 1
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, realPad_returning,
    Matrix.mul_assoc (realPad M sort T ρ) (zLegs M sort pc L) (zLegs M sort pc L), zLegs_idem hpc]

/-- **`Q_Z` is idempotent.** -/
theorem zRange_idem (hpc : IsPlace M sort pc) (Y : PlaceLift (pc := pc') Yo cY) (n : ℕ)
    (ρ : Matrix (G × strType q (realPow n)) Y.Λ.L ℂ) (ν : ℝ) (hρ : IsRealisation Y n ρ ν) :
    zRange M sort pc Y.Λ.bim (realPow n) ρ ν * zRange M sort pc Y.Λ.bim (realPow n) ρ ν =
      zRange M sort pc Y.Λ.bim (realPow n) ρ ν := by
  have hν : (ν : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hρ.1)
  have key : realPad M sort (realPow n) ρ * zLegs M sort pc Y.Λ.L * (realPad M sort (realPow n) ρ)ᴴ *
      realPad M sort (realPow n) ρ = (ν : ℂ) • (realPad M sort (realPow n) ρ * zLegs M sort pc Y.Λ.L) := by
    rw [← realPad_returning, Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc (realPad _ _ _ _),
      realPad_triple hpc Y n ρ ν hρ, Matrix.mul_smul]
  unfold zRange
  rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    show realPad M sort (realPow n) ρ * zLegs M sort pc Y.Λ.L * (realPad M sort (realPow n) ρ)ᴴ *
      (realPad M sort (realPow n) ρ * zLegs M sort pc Y.Λ.L * (realPad M sort (realPow n) ρ)ᴴ) =
      (realPad M sort (realPow n) ρ * zLegs M sort pc Y.Λ.L * (realPad M sort (realPow n) ρ)ᴴ *
        realPad M sort (realPow n) ρ) * zLegs M sort pc Y.Λ.L * (realPad M sort (realPow n) ρ)ᴴ by
      simp only [Matrix.mul_assoc],
    key, Matrix.smul_mul, Matrix.smul_mul,
    Matrix.mul_assoc (realPad M sort (realPow n) ρ) (zLegs M sort pc Y.Λ.L) (zLegs M sort pc Y.Λ.L), zLegs_idem hpc,
    smul_smul]
  congr 1
  field_simp

/-- The realised padding carries a map `A` of the leg `M` beside the lift: `(A ⊗ 1 ⊗ 1) (1 ⊗ ρ ⊗ 1) = (1 ⊗ ρ ⊗ 1)(A ⊗ 1 ⊗ 1)`. -/
theorem kron_leg_left_comm {L : Type} [Fintype L] [DecidableEq L] {T : List Bool}
    (ρ : Matrix (G × strType q T) L ℂ) (A : Matrix Gm Gm ℂ) :
    ((A ⊗ₖ (1 : Matrix (G × strType q T) (G × strType q T) ℂ)) ⊗ₖ (1 : Matrix Gh Gh ℂ)) *
        (((1 : Matrix Gm Gm ℂ) ⊗ₖ ρ) ⊗ₖ (1 : Matrix Gh Gh ℂ)) =
      (((1 : Matrix Gm Gm ℂ) ⊗ₖ ρ) ⊗ₖ (1 : Matrix Gh Gh ℂ)) *
        ((A ⊗ₖ (1 : Matrix L L ℂ)) ⊗ₖ (1 : Matrix Gh Gh ℂ)) := by
  simp only [← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]

theorem kron_leg_right_comm {L : Type} [Fintype L] [DecidableEq L] {T : List Bool}
    (ρ : Matrix (G × strType q T) L ℂ) (A : Matrix Gh Gh ℂ) :
    ((1 : Matrix (Gm × (G × strType q T)) (Gm × (G × strType q T)) ℂ) ⊗ₖ A) *
        (((1 : Matrix Gm Gm ℂ) ⊗ₖ ρ) ⊗ₖ (1 : Matrix Gh Gh ℂ)) =
      (((1 : Matrix Gm Gm ℂ) ⊗ₖ ρ) ⊗ₖ (1 : Matrix Gh Gh ℂ)) *
        ((1 : Matrix (Gm × L) (Gm × L) ℂ) ⊗ₖ A) := by
  simp only [← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]

/-- **`Q_Z` commutes with the two actions of the list algebra** on the padded string. -/
theorem zRange_comm (hpc : IsPlace M sort pc) {L : Type} [Fintype L] [DecidableEq L]
    (B : BimoduleWire ((shoreFamily M).frameMul sort) ((shoreFamily M).frameUnit sort) L) (T : List Bool)
    (ρ : Matrix (G × strType q T) L ℂ) (ν : ℝ) (η : G → ℂ) :
    zRange M sort pc B T ρ ν * adjLeft (shoreFamily M) sort η = adjLeft (shoreFamily M) sort η * zRange M sort pc B T ρ ν ∧
      zRange M sort pc B T ρ ν * adjRight (shoreFamily M) sort ((shoreKindCharts M).strCarrier (padded T)) η =
        adjRight (shoreFamily M) sort ((shoreKindCharts M).strCarrier (padded T)) η * zRange M sort pc B T ρ ν := by
  obtain ⟨hl, hr, hcen⟩ := isPlace_facts hpc
  -- the realised padding carries the two actions
  have pL : ∀ θ, adjLeft (Y := strType q (padded T)) (shoreFamily M) sort θ * realPad M sort T ρ =
      realPad M sort T ρ * ((adjLeft (Y := strType q [true]) (shoreFamily M) sort θ ⊗ₖ (1 : Matrix L L ℂ)) ⊗ₖ
        (1 : Matrix Gh Gh ℂ)) := by
    intro θ
    unfold realPad
    rw [← Matrix.mul_assoc, padConc_adjLeft, Matrix.mul_assoc, kron_leg_left_comm, Matrix.mul_assoc]
  have pR : ∀ θ, adjRight (shoreFamily M) sort ((shoreKindCharts M).strCarrier (padded T)) θ * realPad M sort T ρ =
      realPad M sort T ρ * ((1 : Matrix (Gm × L) (Gm × L) ℂ) ⊗ₖ
        adjRight (shoreFamily M) sort ((shoreKindCharts M).strCarrier [false]) θ) := by
    intro θ
    unfold realPad
    rw [← Matrix.mul_assoc, padConc_adjRight, Matrix.mul_assoc, kron_leg_right_comm, Matrix.mul_assoc]
  -- the legs commute with the actions
  have lL : ∀ θ, ((adjLeft (Y := strType q [true]) (shoreFamily M) sort θ ⊗ₖ (1 : Matrix L L ℂ)) ⊗ₖ
      (1 : Matrix Gh Gh ℂ)) * zLegs M sort pc L = zLegs M sort pc L *
      ((adjLeft (Y := strType q [true]) (shoreFamily M) sort θ ⊗ₖ (1 : Matrix L L ℂ)) ⊗ₖ (1 : Matrix Gh Gh ℂ)) := by
    intro θ
    unfold zLegs legMs
    simp only [← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one, ← listLeft_mul, hcen θ]
  have lR : ∀ θ, ((1 : Matrix (Gm × L) (Gm × L) ℂ) ⊗ₖ
      adjRight (shoreFamily M) sort ((shoreKindCharts M).strCarrier [false]) θ) * zLegs M sort pc L =
      zLegs M sort pc L * ((1 : Matrix (Gm × L) (Gm × L) ℂ) ⊗ₖ
        adjRight (shoreFamily M) sort ((shoreKindCharts M).strCarrier [false]) θ) := by
    intro θ
    unfold zLegs legHs
    rw [show ((legMs (q := q) sort pc ⊗ₖ (1 : Matrix L L ℂ)) ⊗ₖ
        adjRight (shoreFamily M) sort ((shoreKindCharts M).strCarrier [false]) pc) =
        (legMs (q := q) sort pc ⊗ₖ (1 : Matrix L L ℂ)) ⊗ₖ adjRight (shoreFamily M) sort ((shoreKindCharts M).strCarrier [false]) pc from rfl]
    simp only [← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one, ← adjRight_mul, hcen θ]
  obtain ⟨θ, hθ⟩ := listLeft_star (shoreFamily M) sort η
  obtain ⟨θ', hθ'⟩ := listRight_star (shoreFamily M) sort η
  have sL : ∀ (Y : Type) [Fintype Y] [DecidableEq Y],
      (adjLeft (Y := Y) (shoreFamily M) sort θ)ᴴ = adjLeft (shoreFamily M) sort η := by
    intro Y _ _
    rw [adjLeft, adjLeft, conjTranspose_kronecker, conjTranspose_one, ← hθ, conjTranspose_conjTranspose]
  have sR : ∀ (Y : Type) [Fintype Y] [DecidableEq Y] (Pc : (shoreFamily M).Carrier Y),
      (adjRight (shoreFamily M) sort Pc θ')ᴴ = adjRight (shoreFamily M) sort Pc η := by
    intro Y _ _ Pc
    rw [adjRight_eq_conj, adjRight_eq_conj, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose,
      conjTranspose_kronecker, conjTranspose_one, ← hθ', conjTranspose_conjTranspose, Matrix.mul_assoc]
  constructor
  · have hadj : (realPad M sort T ρ)ᴴ * adjLeft (shoreFamily M) sort η =
        ((adjLeft (Y := strType q [true]) (shoreFamily M) sort η ⊗ₖ (1 : Matrix L L ℂ)) ⊗ₖ (1 : Matrix Gh Gh ℂ)) *
          (realPad M sort T ρ)ᴴ := by
      have k := congrArg conjTranspose (pL θ)
      rw [conjTranspose_mul, conjTranspose_mul, sL, conjTranspose_kronecker, conjTranspose_kronecker,
        conjTranspose_one, conjTranspose_one, sL] at k
      exact k
    unfold zRange
    rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc, hadj, ← Matrix.mul_assoc, Matrix.mul_assoc _ (zLegs _ _ _ _),
      ← lL, ← Matrix.mul_assoc, ← pL]
    simp only [Matrix.mul_assoc]
  · have hadj : (realPad M sort T ρ)ᴴ * adjRight (shoreFamily M) sort ((shoreKindCharts M).strCarrier (padded T)) η =
        ((1 : Matrix (Gm × L) (Gm × L) ℂ) ⊗ₖ adjRight (shoreFamily M) sort ((shoreKindCharts M).strCarrier [false]) η) *
          (realPad M sort T ρ)ᴴ := by
      have k := congrArg conjTranspose (pR θ')
      rw [conjTranspose_mul, conjTranspose_mul, sR, conjTranspose_kronecker, conjTranspose_one, sR] at k
      exact k
    unfold zRange
    rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc, hadj, ← Matrix.mul_assoc, Matrix.mul_assoc _ (zLegs _ _ _ _),
      ← lR, ← Matrix.mul_assoc, ← pR]
    simp only [Matrix.mul_assoc]

end Shore

end SymPlGH.Paper.Section15Steps
