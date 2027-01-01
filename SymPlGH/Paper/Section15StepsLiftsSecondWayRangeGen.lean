module

public import SymPlGH.Paper.Section15StepsLiftsSecondWayRange
public import SymPlGH.Paper.Section15StepsLiftsCrossLawsGen
public import SymPlGH.Paper.Section15StepsLiftsLawsGen
public import SymPlGH.Paper.Section15StepsLiftsPassingGen
public import SymPlGH.Paper.Section15StepsLiftsSecondWayGen

/-!
# Section 15.11, Lemma 15.48 ((10d)): the wire `Z` as a range in the padded string, over charts `K`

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

section Shore

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {charts : DoubleHadamardCharts D.presentation pair.rightSupport pair.leftSupport}
  {M : pair.ShoreMatrices C finite charts} {K : KindCharts (FramedCyclicPresentation.localPalette D period) (shoreFamily M) q} {N : ℕ} {sort : Fin N → Bool}
  {pc pc' : CodeFamily.Tup (shoreFamily M) sort → ℂ} {Yo : Type} [Fintype Yo] [DecidableEq Yo]
  {cY : ∀ T : List Bool, Matrix ((CodeFamily.Tup (shoreFamily M) sort × strType q (padded T)) × Yo)
    (Yo × (CodeFamily.Tup (shoreFamily M) sort × strType q (padded T))) ℂ}

local notation "G" => CodeFamily.Tup (shoreFamily M) sort
local notation "Gm" => CodeFamily.Tup (shoreFamily M) sort × strType q [true]
local notation "Gh" => CodeFamily.Tup (shoreFamily M) sort × strType q [false]

theorem zLegs_hermGen (hpc : IsPlace M sort pc) (L : Type) [Fintype L] [DecidableEq L] :
    (zLegsGen M K sort pc L)ᴴ = zLegsGen M K sort pc L := by
  obtain ⟨hl, hr, -⟩ := isPlace_facts hpc
  unfold zLegsGen legMs legHs
  rw [conjTranspose_kronecker, conjTranspose_kronecker, conjTranspose_one, (hl _).2, (hr _ _).2]

theorem zLegs_idemGen (hpc : IsPlace M sort pc) (L : Type) [Fintype L] [DecidableEq L] :
    zLegsGen M K sort pc L * zLegsGen M K sort pc L = zLegsGen M K sort pc L := by
  obtain ⟨hl, hr, -⟩ := isPlace_facts hpc
  unfold zLegsGen legMs legHs
  rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, (hl _).1, (hr _ _).1, Matrix.one_mul]

/-- **The realised padding lands in the padded string returning to the place**: `l(p_c) r(p_c) ρ⁺ = ρ⁺ (M ⊗ 1 ⊗ H)`. -/
theorem realPad_returningGen {L : Type} [Fintype L] [DecidableEq L] (T : List Bool) (ρ : Matrix (G × strType q T) L ℂ) :
    returning K sort pc (padded T) * realPadGen M K sort T ρ =
      realPadGen M K sort T ρ * zLegsGen M K sort pc L := by
  unfold realPadGen zLegsGen
  rw [← Matrix.mul_assoc, returning_padConc, Matrix.mul_assoc, Matrix.mul_assoc]
  congr 1
  simp only [← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]

/-- **The realised padding is a multiple of a partial isometry**: `ρ⁺ ρ⁺* ρ⁺ = ν ρ⁺`, for a realisation `ρ` with
`ρ^* ρ = ν`, at a place. -/
theorem realPad_tripleGen (hpc : IsPlace M sort pc) (Y : PlaceLiftGen (K := K) (pc := pc') Yo cY) (n : ℕ)
    (ρ : Matrix (G × strType q (realPow n)) Y.Λ.L ℂ) (ν : ℝ) (hρ : IsRealisationGen (K := K) Y n ρ ν) :
    realPadGen M K sort (realPow n) ρ * (realPadGen M K sort (realPow n) ρ)ᴴ * realPadGen M K sort (realPow n) ρ =
      (ν : ℂ) • realPadGen M K sort (realPow n) ρ := by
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
    fun η => (realisation_commGen hρ η).1
  have hEr : ∀ η, E * adjRight (shoreFamily M) sort (K.strCarrier (realPow n)) η =
      adjRight (shoreFamily M) sort (K.strCarrier (realPow n)) η * E :=
    fun η => (realisation_commGen hρ η).2.2.1
  have hEρ : E * ρ = ρ := by
    rw [hE, Matrix.smul_mul, Matrix.mul_assoc, hρ.2.1, Matrix.mul_smul, Matrix.mul_one, smul_smul,
      inv_mul_cancel₀ hν, one_smul]
  have hρρ : ρ * ρᴴ = (ν : ℂ) • E := by rw [hE, smul_smul, mul_inv_cancel₀ hν, one_smul]
  have hgc := padConc_gram_comm K sort (realPow n) E hEl hEr
  have hco := padConc_coisometry_gen K sort (realPow n)
  unfold realPadGen
  set Cc := padConc K sort (realPow n)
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
theorem zRange_hermGen (hpc : IsPlace M sort pc) {L : Type} [Fintype L] [DecidableEq L]
    (B : BimoduleWire ((shoreFamily M).frameMul sort) ((shoreFamily M).frameUnit sort) L) (T : List Bool)
    (ρ : Matrix (G × strType q T) L ℂ) (ν : ℝ) :
    (zRangeGen M K sort pc B T ρ ν)ᴴ = zRangeGen M K sort pc B T ρ ν := by
  unfold zRangeGen
  rw [conjTranspose_smul, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, zLegs_hermGen hpc,
    ofReal_inv_star, Matrix.mul_assoc]

/-- **`Q_Z` lies below the padded string returning to the place.** -/
theorem zRange_belowGen (hpc : IsPlace M sort pc) {L : Type} [Fintype L] [DecidableEq L]
    (B : BimoduleWire ((shoreFamily M).frameMul sort) ((shoreFamily M).frameUnit sort) L) (T : List Bool)
    (ρ : Matrix (G × strType q T) L ℂ) (ν : ℝ) :
    returning K sort pc (padded T) * zRangeGen M K sort pc B T ρ ν = zRangeGen M K sort pc B T ρ ν := by
  unfold zRangeGen
  rw [Matrix.mul_smul]
  congr 1
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, realPad_returningGen,
    Matrix.mul_assoc (realPadGen M K sort T ρ) (zLegsGen M K sort pc L) (zLegsGen M K sort pc L), zLegs_idemGen hpc]

/-- **`Q_Z` is idempotent.** -/
theorem zRange_idemGen (hpc : IsPlace M sort pc) (Y : PlaceLiftGen (K := K) (pc := pc') Yo cY) (n : ℕ)
    (ρ : Matrix (G × strType q (realPow n)) Y.Λ.L ℂ) (ν : ℝ) (hρ : IsRealisationGen (K := K) Y n ρ ν) :
    zRangeGen M K sort pc Y.Λ.bim (realPow n) ρ ν * zRangeGen M K sort pc Y.Λ.bim (realPow n) ρ ν =
      zRangeGen M K sort pc Y.Λ.bim (realPow n) ρ ν := by
  have hν : (ν : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hρ.1)
  have key : realPadGen M K sort (realPow n) ρ * zLegsGen M K sort pc Y.Λ.L * (realPadGen M K sort (realPow n) ρ)ᴴ *
      realPadGen M K sort (realPow n) ρ = (ν : ℂ) • (realPadGen M K sort (realPow n) ρ * zLegsGen M K sort pc Y.Λ.L) := by
    rw [← realPad_returningGen, Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc (realPadGen _ _ _ _ _),
      realPad_tripleGen hpc Y n ρ ν hρ, Matrix.mul_smul]
  unfold zRangeGen
  rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    show realPadGen M K sort (realPow n) ρ * zLegsGen M K sort pc Y.Λ.L * (realPadGen M K sort (realPow n) ρ)ᴴ *
      (realPadGen M K sort (realPow n) ρ * zLegsGen M K sort pc Y.Λ.L * (realPadGen M K sort (realPow n) ρ)ᴴ) =
      (realPadGen M K sort (realPow n) ρ * zLegsGen M K sort pc Y.Λ.L * (realPadGen M K sort (realPow n) ρ)ᴴ *
        realPadGen M K sort (realPow n) ρ) * zLegsGen M K sort pc Y.Λ.L * (realPadGen M K sort (realPow n) ρ)ᴴ by
      simp only [Matrix.mul_assoc],
    key, Matrix.smul_mul, Matrix.smul_mul,
    Matrix.mul_assoc (realPadGen M K sort (realPow n) ρ) (zLegsGen M K sort pc Y.Λ.L) (zLegsGen M K sort pc Y.Λ.L), zLegs_idemGen hpc,
    smul_smul]
  congr 1
  field_simp

/-- **`Q_Z` commutes with the two actions of the list algebra** on the padded string. -/
theorem zRange_commGen (hpc : IsPlace M sort pc) {L : Type} [Fintype L] [DecidableEq L]
    (B : BimoduleWire ((shoreFamily M).frameMul sort) ((shoreFamily M).frameUnit sort) L) (T : List Bool)
    (ρ : Matrix (G × strType q T) L ℂ) (ν : ℝ) (η : G → ℂ) :
    zRangeGen M K sort pc B T ρ ν * adjLeft (shoreFamily M) sort η = adjLeft (shoreFamily M) sort η * zRangeGen M K sort pc B T ρ ν ∧
      zRangeGen M K sort pc B T ρ ν * adjRight (shoreFamily M) sort (K.strCarrier (padded T)) η =
        adjRight (shoreFamily M) sort (K.strCarrier (padded T)) η * zRangeGen M K sort pc B T ρ ν := by
  obtain ⟨hl, hr, hcen⟩ := isPlace_facts hpc
  -- the realised padding carries the two actions
  have pL : ∀ θ, adjLeft (Y := strType q (padded T)) (shoreFamily M) sort θ * realPadGen M K sort T ρ =
      realPadGen M K sort T ρ * ((adjLeft (Y := strType q [true]) (shoreFamily M) sort θ ⊗ₖ (1 : Matrix L L ℂ)) ⊗ₖ
        (1 : Matrix Gh Gh ℂ)) := by
    intro θ
    unfold realPadGen
    rw [← Matrix.mul_assoc, padConc_adjLeft, Matrix.mul_assoc, kron_leg_left_comm, Matrix.mul_assoc]
  have pR : ∀ θ, adjRight (shoreFamily M) sort (K.strCarrier (padded T)) θ * realPadGen M K sort T ρ =
      realPadGen M K sort T ρ * ((1 : Matrix (Gm × L) (Gm × L) ℂ) ⊗ₖ
        adjRight (shoreFamily M) sort (K.strCarrier [false]) θ) := by
    intro θ
    unfold realPadGen
    rw [← Matrix.mul_assoc, padConc_adjRight, Matrix.mul_assoc, kron_leg_right_comm, Matrix.mul_assoc]
  -- the legs commute with the actions
  have lL : ∀ θ, ((adjLeft (Y := strType q [true]) (shoreFamily M) sort θ ⊗ₖ (1 : Matrix L L ℂ)) ⊗ₖ
      (1 : Matrix Gh Gh ℂ)) * zLegsGen M K sort pc L = zLegsGen M K sort pc L *
      ((adjLeft (Y := strType q [true]) (shoreFamily M) sort θ ⊗ₖ (1 : Matrix L L ℂ)) ⊗ₖ (1 : Matrix Gh Gh ℂ)) := by
    intro θ
    unfold zLegsGen legMs
    simp only [← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one, ← listLeft_mul, hcen θ]
  have lR : ∀ θ, ((1 : Matrix (Gm × L) (Gm × L) ℂ) ⊗ₖ
      adjRight (shoreFamily M) sort (K.strCarrier [false]) θ) * zLegsGen M K sort pc L =
      zLegsGen M K sort pc L * ((1 : Matrix (Gm × L) (Gm × L) ℂ) ⊗ₖ
        adjRight (shoreFamily M) sort (K.strCarrier [false]) θ) := by
    intro θ
    unfold zLegsGen legHs
    rw [show ((legMs (q := q) sort pc ⊗ₖ (1 : Matrix L L ℂ)) ⊗ₖ
        adjRight (shoreFamily M) sort (K.strCarrier [false]) pc) =
        (legMs (q := q) sort pc ⊗ₖ (1 : Matrix L L ℂ)) ⊗ₖ adjRight (shoreFamily M) sort (K.strCarrier [false]) pc from rfl]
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
  · have hadj : (realPadGen M K sort T ρ)ᴴ * adjLeft (shoreFamily M) sort η =
        ((adjLeft (Y := strType q [true]) (shoreFamily M) sort η ⊗ₖ (1 : Matrix L L ℂ)) ⊗ₖ (1 : Matrix Gh Gh ℂ)) *
          (realPadGen M K sort T ρ)ᴴ := by
      have k := congrArg conjTranspose (pL θ)
      rw [conjTranspose_mul, conjTranspose_mul, sL, conjTranspose_kronecker, conjTranspose_kronecker,
        conjTranspose_one, conjTranspose_one, sL] at k
      exact k
    unfold zRangeGen
    rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc, hadj, ← Matrix.mul_assoc, Matrix.mul_assoc _ (zLegsGen _ _ _ _ _),
      ← lL, ← Matrix.mul_assoc, ← pL]
    simp only [Matrix.mul_assoc]
  · have hadj : (realPadGen M K sort T ρ)ᴴ * adjRight (shoreFamily M) sort (K.strCarrier (padded T)) η =
        ((1 : Matrix (Gm × L) (Gm × L) ℂ) ⊗ₖ adjRight (shoreFamily M) sort (K.strCarrier [false]) η) *
          (realPadGen M K sort T ρ)ᴴ := by
      have k := congrArg conjTranspose (pR θ')
      rw [conjTranspose_mul, conjTranspose_mul, sR, conjTranspose_kronecker, conjTranspose_one, sR] at k
      exact k
    unfold zRangeGen
    rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc, hadj, ← Matrix.mul_assoc, Matrix.mul_assoc _ (zLegsGen _ _ _ _ _),
      ← lR, ← Matrix.mul_assoc, ← pR]
    simp only [Matrix.mul_assoc]

end Shore

end SymPlGH.Paper.Section15Steps
