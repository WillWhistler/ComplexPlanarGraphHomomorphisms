module

public import SymPlGH.Paper.Section15StepsLiftsEncodingUnit
public import SymPlGH.Paper.Section15StepsLiftsLetterActions
public import SymPlGH.Paper.Section15StepsLiftsLetterString
public import SymPlGH.Paper.Section15StepsLiftsOfMaps

/-!
# Section 15.11, Lemma 15.50 (10f): the lifted product carries the lifted units to the lifted unit

The encoding `A = (1_H ⊗ φ^*)(Ω ⊗ 1)` of a lift reads a map `u : 𝒩 → X^♮` of left modules off its padding
`φ (v ⊗ 1) = (1 ⊗ u)` on `M` alone (`liftEncoding_of_padding`), and `A^* A` is a nonzero multiple of the identity; so such a
map is the lift of `v` (`eq_of_padding`). The lifted product `μ^♮ = μl U^*` of a single wire, applied to two lifted
units, has the padding of the lifted unit, `μ(𝟙 ⊗ 𝟙) = 𝟙`: so `μ^♮ (u_P ⊗_𝒩 u_P) = u_P` (`liftedProduct_unit`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd SymPlGH.TwoSorted
  SymPlGH.Evaluation.Odd.Fine
open scoped Matrix Kronecker ComplexOrder

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {charts : DoubleHadamardCharts D.presentation pair.rightSupport pair.leftSupport}
  {M : pair.ShoreMatrices C finite charts} {N : ℕ} {sort : Fin N → Bool}
  {pc : CodeFamily.Tup (shoreFamily M) sort → ℂ}

local notation "G" => CodeFamily.Tup (shoreFamily M) sort

/-- **The adjoint of `φ` on a map out of `𝒩` with the padding of a lifted vector**: `φ^* (1 ⊗ u) ι = (1 ⊗ P) V P`, with `ι` the insertion of `𝟙` beside
`M` and `V` the insertion of `v`. -/
theorem phi_adjoint_of_padding {Xo : Type} [Fintype Xo] [DecidableEq Xo]
    {cX : ∀ T : List Bool, Matrix ((G × strType q (padded T)) × Xo) (Xo × (G × strType q (padded T))) ℂ}
    (Y : PlaceLift (M := M) (sort := sort) (pc := pc) Xo cX)
    (hP : legMs (q := q) sort pc * legMs (q := q) sort pc = legMs (q := q) sort pc)
    (v : Xo → ℂ) (u : Matrix Y.Λ.L G ℂ)
    (hl : ∀ η, u * listLeft (shoreFamily M) sort η = Y.Λ.bim.l η * u)
    (hφp : Y.Λ.φ * (Matrix.of fun (p : Xo × (G × strType q [true])) (m : G × strType q [true]) =>
        v p.1 * if p.2 = m then (1 : ℂ) else 0) =
      ((1 : Matrix (G × strType q [true]) (G × strType q [true]) ℂ) ⊗ₖ u) *
        balanceWith sort (adjRight (shoreFamily M) sort ((shoreKindCharts M).strCarrier [true]))
          (listLeft (shoreFamily M) sort) *
        (Matrix.of fun (p : (G × strType q [true]) × G) (m : G × strType q [true]) =>
          if p.1 = m then (1 : ℂ) else 0) * legMs (q := q) sort pc) :
    (Y.Λ.φ)ᴴ * (((1 : Matrix (G × strType q [true]) (G × strType q [true]) ℂ) ⊗ₖ u) *
        Matrix.of fun (p : (G × strType q [true]) × G) (m : G × strType q [true]) => if p.1 = m then (1 : ℂ) else 0) =
      ((1 : Matrix Xo Xo ℂ) ⊗ₖ legMs (q := q) sort pc) *
        (Matrix.of fun (p : Xo × (G × strType q [true])) (m : G × strType q [true]) =>
          v p.1 * if p.2 = m then (1 : ℂ) else 0) * legMs (q := q) sort pc := by
  set φ := Y.Λ.φ with hφ
  set Pm := legMs (q := q) sort pc with hPm
  set ins : Matrix ((G × strType q [true]) × G) (G × strType q [true]) ℂ :=
    Matrix.of fun p m => if p.1 = m then (1 : ℂ) else 0 with hins
  set Vv : Matrix (Xo × (G × strType q [true])) (G × strType q [true]) ℂ :=
    Matrix.of fun p m => v p.1 * if p.2 = m then (1 : ℂ) else 0 with hVv
  set Bmg := balanceWith sort (adjRight (shoreFamily M) sort ((shoreKindCharts M).strCarrier [true]))
    (listLeft (shoreFamily M) sort) with hBmg
  set Bml := balanceWith sort (adjRight (shoreFamily M) sort ((shoreKindCharts M).strCarrier [true])) Y.Λ.bim.l
    with hBml
  have hpad : φ * Vv = ((1 : Matrix (G × strType q [true]) (G × strType q [true]) ℂ) ⊗ₖ u) * Bmg * ins * Pm := hφp
  have hsrc : φᴴ * φ = (1 : Matrix Xo Xo ℂ) ⊗ₖ Pm := Y.Λ.φ_source
  have hrng : φ * φᴴ = (Pm ⊗ₖ (1 : Matrix Y.Λ.L Y.Λ.L ℂ)) * Bml := Y.Λ.φ_range
  have hsi : ((1 : Matrix Xo Xo ℂ) ⊗ₖ Pm) * ((1 : Matrix Xo Xo ℂ) ⊗ₖ Pm) = (1 : Matrix Xo Xo ℂ) ⊗ₖ Pm := by
    rw [← Matrix.mul_kronecker_mul, Matrix.one_mul, hP]
  have hpi : φᴴ * (φ * φᴴ) = φᴴ := by
    have h1 : φ * (φᴴ * φ) = φ := by rw [hsrc]; exact mul_balance_of_gram _ _ hsrc hsi
    have h2 := congrArg Matrix.conjTranspose h1
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose] at h2
    rw [← Matrix.mul_assoc]; exact h2
  have hint : ((1 : Matrix (G × strType q [true]) (G × strType q [true]) ℂ) ⊗ₖ u) * Bmg =
      Bml * ((1 : Matrix (G × strType q [true]) (G × strType q [true]) ℂ) ⊗ₖ u) :=
    balanceWith_intertwine_right _ _ _ u (fun g => hl _)
  have hPu : (Pm ⊗ₖ (1 : Matrix Y.Λ.L Y.Λ.L ℂ)) * ((1 : Matrix (G × strType q [true]) (G × strType q [true]) ℂ) ⊗ₖ u) =
      ((1 : Matrix (G × strType q [true]) (G × strType q [true]) ℂ) ⊗ₖ u) * (Pm ⊗ₖ (1 : Matrix G G ℂ)) := by
    rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul, Matrix.mul_one,
      Matrix.one_mul]
  have hPB : (Pm ⊗ₖ (1 : Matrix G G ℂ)) * Bmg = Bmg * (Pm ⊗ₖ (1 : Matrix G G ℂ)) := by
    rw [hBmg, balanceWith, Matrix.sum_mul, Matrix.mul_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Matrix.smul_mul, Matrix.mul_smul, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.mul_one,
      Matrix.one_mul, hPm, legMs, adjLeft_adjRight_comm]
  have hPi : (Pm ⊗ₖ (1 : Matrix G G ℂ)) * ins = ins * Pm := by
    ext ⟨m, g⟩ m₀
    rw [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.mul_apply]
    simp only [hins, Matrix.kroneckerMap_apply, Matrix.one_apply, Matrix.of_apply, mul_ite, mul_one, mul_zero,
      ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
      Finset.sum_ite_irrel, Finset.sum_const_zero]
  calc φᴴ * (((1 : Matrix (G × strType q [true]) (G × strType q [true]) ℂ) ⊗ₖ u) * ins)
      = φᴴ * (Pm ⊗ₖ (1 : Matrix Y.Λ.L Y.Λ.L ℂ)) * (Bml * ((1 : Matrix (G × strType q [true]) (G × strType q [true]) ℂ) ⊗ₖ u)) * ins := by
        conv_lhs => rw [← hpi, hrng]
        simp only [Matrix.mul_assoc]
    _ = φᴴ * (((1 : Matrix (G × strType q [true]) (G × strType q [true]) ℂ) ⊗ₖ u) * Bmg * ins) * Pm := by
        rw [← hint]
        simp only [Matrix.mul_assoc]
        rw [← Matrix.mul_assoc (Pm ⊗ₖ (1 : Matrix Y.Λ.L Y.Λ.L ℂ)), hPu, Matrix.mul_assoc, ← Matrix.mul_assoc _ Bmg,
          hPB, Matrix.mul_assoc, hPi]
    _ = φᴴ * (φ * Vv) := by rw [hpad]; simp only [Matrix.mul_assoc]
    _ = Vv * Pm := by rw [← Matrix.mul_assoc, hsrc, hVv, one_kron_mul_vecIns]
    _ = _ := by rw [hVv, one_kron_mul_vecIns, Matrix.mul_assoc, hP]

/-- **The encoding of a map out of `𝒩` with the padding of a lifted vector**: `A (u 𝟙) = v ⊗ Ω`, `v` inserted between the legs of `Ω`. -/
theorem liftEncoding_of_padding {Xo : Type} [Fintype Xo] [DecidableEq Xo]
    {cX : ∀ T : List Bool, Matrix ((G × strType q (padded T)) × Xo) (Xo × (G × strType q (padded T))) ℂ}
    (Y : PlaceLift (M := M) (sort := sort) (pc := pc) Xo cX)
    (hP : legMs (q := q) sort pc * legMs (q := q) sort pc = legMs (q := q) sort pc)
    (hPh : (legMs (q := q) sort pc)ᴴ = legMs (q := q) sort pc)
    (v : Xo → ℂ) (u : Matrix Y.Λ.L G ℂ)
    (hl : ∀ η, u * listLeft (shoreFamily M) sort η = Y.Λ.bim.l η * u)
    (hφp : Y.Λ.φ * (Matrix.of fun (p : Xo × (G × strType q [true])) (m : G × strType q [true]) =>
        v p.1 * if p.2 = m then (1 : ℂ) else 0) =
      ((1 : Matrix (G × strType q [true]) (G × strType q [true]) ℂ) ⊗ₖ u) *
        balanceWith sort (adjRight (shoreFamily M) sort ((shoreKindCharts M).strCarrier [true]))
          (listLeft (shoreFamily M) sort) *
        (Matrix.of fun (p : (G × strType q [true]) × G) (m : G × strType q [true]) =>
          if p.1 = m then (1 : ℂ) else 0) * legMs (q := q) sort pc) :
    liftEncoding Y *ᵥ (u *ᵥ (shoreFamily M).frameUnit sort) =
      fun a => v a.2.1 * capVec M sort pc (a.1, a.2.2) := by
  have hφ := phi_adjoint_of_padding Y hP v u hl hφp
  set Pm := legMs (q := q) sort pc with hPm
  set w := u *ᵥ (shoreFamily M).frameUnit sort with hw
  have hL : ((1 : Matrix (G × strType q [true]) (G × strType q [true]) ℂ) ⊗ₖ u) *
      (Matrix.of fun (p : (G × strType q [true]) × G) (m : G × strType q [true]) => if p.1 = m then (1 : ℂ) else 0) =
      Matrix.of fun (p : (G × strType q [true]) × Y.Λ.L) (m : G × strType q [true]) => if p.1 = m then w p.2 else 0 := by
    ext ⟨m₁, x⟩ m'
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    simp only [hw, Matrix.kroneckerMap_apply, Matrix.one_apply, Matrix.of_apply, Matrix.mulVec, dotProduct,
      CodeFamily.frameUnit, mul_one, ite_mul, one_mul, zero_mul, mul_ite, mul_zero, Finset.sum_ite_eq,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.sum_ite_irrel, Finset.sum_const_zero]
  have hR : ((1 : Matrix Xo Xo ℂ) ⊗ₖ Pm) *
      (Matrix.of fun (p : Xo × (G × strType q [true])) (m : G × strType q [true]) =>
        v p.1 * if p.2 = m then (1 : ℂ) else 0) * Pm =
      Matrix.of fun (p : Xo × (G × strType q [true])) (m : G × strType q [true]) => v p.1 * Pm p.2 m := by
    ext ⟨ξ, m⟩ m'
    rw [Matrix.mul_apply]
    have e1 : ∀ m₁, (((1 : Matrix Xo Xo ℂ) ⊗ₖ Pm) *
        (Matrix.of fun (p : Xo × (G × strType q [true])) (m : G × strType q [true]) =>
          v p.1 * if p.2 = m then (1 : ℂ) else 0)) (ξ, m) m₁ = v ξ * Pm m m₁ := by
      intro m₁
      rw [Matrix.mul_apply, Fintype.sum_prod_type]
      simp only [Matrix.kroneckerMap_apply, Matrix.one_apply, Matrix.of_apply, ite_mul, one_mul, zero_mul, mul_ite,
        mul_one, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      ring
    simp only [e1, Matrix.of_apply, mul_assoc, ← Finset.mul_sum]
    rw [← Matrix.mul_apply, hP]
  rw [hL, hR] at hφ
  have hent : ∀ (ξ : Xo) (m m' : G × strType q [true]),
      ∑ x : Y.Λ.L, (Y.Λ.φ)ᴴ (ξ, m) (m', x) * w x = v ξ * Pm m m' := by
    intro ξ m m'
    have e := congrFun (congrFun hφ (ξ, m)) m'
    rw [Matrix.mul_apply, Fintype.sum_prod_type] at e
    simp only [Matrix.of_apply, mul_ite, mul_zero, Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true] at e
    convert e using 1
  have hc := capVec_cut_M (M := M) (pc := pc) hP hPh
  funext ⟨h, ξ, m⟩
  simp only [liftEncoding, Matrix.mulVec, dotProduct, Matrix.of_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  simp only [mul_assoc, ← Finset.mul_sum, hent]
  rw [← hc h m, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m' _ => by ring

/-- A map out of `𝒩` that carries the left multiplication to a left action is determined by its value on `𝟙`. -/
theorem eq_of_listLeft_ones {L : Type} [Fintype L] [DecidableEq L] (l : (G → ℂ) → Matrix L L ℂ)
    (u₁ u₂ : Matrix L G ℂ) (h₁ : ∀ η, u₁ * listLeft (shoreFamily M) sort η = l η * u₁)
    (h₂ : ∀ η, u₂ * listLeft (shoreFamily M) sort η = l η * u₂)
    (h : u₁ *ᵥ (shoreFamily M).frameUnit sort = u₂ *ᵥ (shoreFamily M).frameUnit sort) : u₁ = u₂ := by
  have hl : ∀ η : G → ℂ, listLeft (shoreFamily M) sort η *ᵥ (shoreFamily M).frameUnit sort = η := by
    intro η; funext z
    simp only [Matrix.mulVec, dotProduct, CodeFamily.frameUnit, mul_one]
    exact listLeft_rowSum sort η z
  have hv : ∀ η, u₁ *ᵥ η = u₂ *ᵥ η := by
    intro η
    rw [← hl η, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, h₁, h₂, ← Matrix.mulVec_mulVec,
      ← Matrix.mulVec_mulVec, h]
  ext x g
  have e := congrFun (hv (Pi.single g 1)) x
  simpa [Matrix.mulVec, dotProduct, Pi.single_apply] using e

/-- **A map out of `𝒩` with the padding of the lift of `v` is the lift of `v`**: two maps of left modules
`𝒩 → X^♮` with `φ (v ⊗ 1) = (1 ⊗ u)` on `M` agree, at a place. -/
theorem eq_of_padding (hpc : IsPlace M sort pc) {Xo : Type} [Fintype Xo] [DecidableEq Xo]
    {cX : ∀ T : List Bool, Matrix ((G × strType q (padded T)) × Xo) (Xo × (G × strType q (padded T))) ℂ}
    (Y : PlaceLift (M := M) (sort := sort) (pc := pc) Xo cX) (v : Xo → ℂ) (u₁ u₂ : Matrix Y.Λ.L G ℂ)
    (hl₁ : ∀ η, u₁ * listLeft (shoreFamily M) sort η = Y.Λ.bim.l η * u₁)
    (hl₂ : ∀ η, u₂ * listLeft (shoreFamily M) sort η = Y.Λ.bim.l η * u₂)
    (hφ₁ : Y.Λ.φ * (Matrix.of fun (p : Xo × (G × strType q [true])) (m : G × strType q [true]) =>
        v p.1 * if p.2 = m then (1 : ℂ) else 0) =
      ((1 : Matrix (G × strType q [true]) (G × strType q [true]) ℂ) ⊗ₖ u₁) *
        balanceWith sort (adjRight (shoreFamily M) sort ((shoreKindCharts M).strCarrier [true]))
          (listLeft (shoreFamily M) sort) *
        (Matrix.of fun (p : (G × strType q [true]) × G) (m : G × strType q [true]) =>
          if p.1 = m then (1 : ℂ) else 0) * legMs (q := q) sort pc)
    (hφ₂ : Y.Λ.φ * (Matrix.of fun (p : Xo × (G × strType q [true])) (m : G × strType q [true]) =>
        v p.1 * if p.2 = m then (1 : ℂ) else 0) =
      ((1 : Matrix (G × strType q [true]) (G × strType q [true]) ℂ) ⊗ₖ u₂) *
        balanceWith sort (adjRight (shoreFamily M) sort ((shoreKindCharts M).strCarrier [true]))
          (listLeft (shoreFamily M) sort) *
        (Matrix.of fun (p : (G × strType q [true]) × G) (m : G × strType q [true]) =>
          if p.1 = m then (1 : ℂ) else 0) * legMs (q := q) sort pc) : u₁ = u₂ := by
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := by
    obtain ⟨lnum, -⟩ := hpc
    exact ⟨N - 1, by have := lnum.isLt; omega⟩
  obtain ⟨hP, -, -, -, hgram⟩ := isPlace_legs hpc
  obtain ⟨-, -, -, -, hPh, -⟩ := isPlace_letterFacts M sort pc hpc
  have hA := liftEncoding_gram Y (legSize M) hgram hP
  have e₁ := liftEncoding_of_padding Y hP hPh v u₁ hl₁ hφ₁
  have e₂ := liftEncoding_of_padding Y hP hPh v u₂ hl₂ hφ₂
  refine eq_of_listLeft_ones Y.Λ.bim.l u₁ u₂ hl₁ hl₂ ?_
  have k : (liftEncoding Y)ᴴ *ᵥ (liftEncoding Y *ᵥ (u₁ *ᵥ (shoreFamily M).frameUnit sort)) =
      (liftEncoding Y)ᴴ *ᵥ (liftEncoding Y *ᵥ (u₂ *ᵥ (shoreFamily M).frameUnit sort)) := by rw [e₁, e₂]
  simp only [Matrix.mulVec_mulVec, ← Matrix.mul_assoc, hA, Matrix.smul_mul, Matrix.one_mul, Matrix.smul_mulVec] at k
  exact smul_right_injective _ (shore_size_ne_zero M) k

section Product

variable {Xo Xo2 : Type} [Fintype Xo] [DecidableEq Xo] [Fintype Xo2] [DecidableEq Xo2]
  {cX : ∀ T : List Bool, Matrix ((CodeFamily.Tup (shoreFamily M) sort × strType q (padded T)) × Xo)
    (Xo × (CodeFamily.Tup (shoreFamily M) sort × strType q (padded T))) ℂ}
  {cX2 : ∀ T : List Bool, Matrix ((CodeFamily.Tup (shoreFamily M) sort × strType q (padded T)) × Xo2)
    (Xo2 × (CodeFamily.Tup (shoreFamily M) sort × strType q (padded T))) ℂ}

/-- A product over `𝒩` applied to a product vector. -/
theorem balanceWith_mulVec_prod {Lx Ly : Type} [Fintype Lx] [DecidableEq Lx] [Fintype Ly] [DecidableEq Ly]
    (r : (G → ℂ) → Matrix Lx Lx ℂ) (l : (G → ℂ) → Matrix Ly Ly ℂ) (a : Lx → ℂ) (b : Ly → ℂ) :
    balanceWith sort r l *ᵥ (fun p => a p.1 * b p.2) =
      ∑ p : G × G, coUnit ((shoreFamily M).frameMul sort) ((shoreFamily M).frameUnit sort) p •
        fun q => (r (Pi.single p.1 1) *ᵥ a) q.1 * (l (Pi.single p.2 1) *ᵥ b) q.2 := by
  unfold balanceWith
  rw [Matrix.sum_mulVec]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Matrix.smul_mulVec, kron_mulVec_prodVec]

/-- `φ` is supported on `X ⊗ M`: `φ (v ⊗ ·) = φ (v ⊗ ·) P` with `P` the projection onto the leg `M`. -/
theorem phi_vecIns_legMs (Pw : PlaceLift (M := M) (sort := sort) (pc := pc) Xo cX)
    (hP : legMs (q := q) sort pc * legMs (q := q) sort pc = legMs (q := q) sort pc) (v : Xo → ℂ) :
    Pw.Λ.φ * (Matrix.of fun (p : Xo × (G × strType q [true])) (m : G × strType q [true]) =>
        v p.1 * if p.2 = m then (1 : ℂ) else 0) =
      Pw.Λ.φ * (Matrix.of fun (p : Xo × (G × strType q [true])) (m : G × strType q [true]) =>
        v p.1 * if p.2 = m then (1 : ℂ) else 0) * legMs (q := q) sort pc := by
  have hsi : ((1 : Matrix Xo Xo ℂ) ⊗ₖ legMs (q := q) sort pc) * ((1 : Matrix Xo Xo ℂ) ⊗ₖ legMs (q := q) sort pc) =
      (1 : Matrix Xo Xo ℂ) ⊗ₖ legMs (q := q) sort pc := by
    rw [← Matrix.mul_kronecker_mul, Matrix.one_mul, hP]
  have h1 : Pw.Λ.φ * ((1 : Matrix Xo Xo ℂ) ⊗ₖ legMs (q := q) sort pc) = Pw.Λ.φ :=
    mul_balance_of_gram _ _ Pw.Λ.φ_source hsi
  rw [Matrix.mul_assoc, ← one_kron_mul_vecIns, ← Matrix.mul_assoc, h1]

/-- **The padding of a lifted vector, on vectors of `M`**: `φ (v ⊗ y) = B (y ⊗ u 𝟙)` for `y ∈ M`. -/
theorem phi_lifted_mulVec (Pw : PlaceLift (M := M) (sort := sort) (pc := pc) Xo cX) (v : Xo → ℂ)
    (u : Matrix Pw.Λ.L G ℂ) (hu : IsLiftedVector Pw v u) (y : G × strType q [true] → ℂ)
    (hy : legMs (q := q) sort pc *ᵥ y = y) :
    Pw.Λ.φ *ᵥ (fun p : Xo × (G × strType q [true]) => v p.1 * y p.2) =
      balanceWith sort (adjRight (shoreFamily M) sort ((shoreKindCharts M).strCarrier [true])) Pw.Λ.bim.l *ᵥ
        (fun p => y p.1 * (u *ᵥ (shoreFamily M).frameUnit sort) p.2) := by
  have h := congrArg (fun A => A *ᵥ y) hu.2.1
  have hint : ((1 : Matrix (G × strType q [true]) (G × strType q [true]) ℂ) ⊗ₖ u) *
      balanceWith sort (adjRight (shoreFamily M) sort ((shoreKindCharts M).strCarrier [true]))
        (listLeft (shoreFamily M) sort) =
      balanceWith sort (adjRight (shoreFamily M) sort ((shoreKindCharts M).strCarrier [true])) Pw.Λ.bim.l *
        ((1 : Matrix (G × strType q [true]) (G × strType q [true]) ℂ) ⊗ₖ u) :=
    balanceWith_intertwine_right _ _ _ u (fun g => (hu.1 _).1)
  rw [hint, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hy] at h
  have h1 : (Matrix.of fun (p : Xo × (G × strType q [true])) (m : G × strType q [true]) =>
      v p.1 * if p.2 = m then (1 : ℂ) else 0) *ᵥ y = fun p => v p.1 * y p.2 := by
    funext p
    simp [Matrix.mulVec, dotProduct, mul_comm, mul_left_comm]
  have h2 : (Matrix.of fun (p : (G × strType q [true]) × G) (m : G × strType q [true]) =>
      if p.1 = m then (1 : ℂ) else 0) *ᵥ y = fun p => y p.1 * (fun _ => (1 : ℂ)) p.2 := by
    funext p
    simp [Matrix.mulVec, dotProduct]
  rw [h1, h2, kron_mulVec_prodVec (1 : Matrix (G × strType q [true]) (G × strType q [true]) ℂ) u y (fun _ => 1),
    Matrix.one_mulVec] at h
  exact h

theorem submatrix_id_mulVec' {Rr Cc Rr' : Type} [Fintype Cc] (A : Matrix Rr Cc ℂ) (f : Rr' → Rr) (v : Cc → ℂ) :
    A.submatrix f id *ᵥ v = (A *ᵥ v) ∘ f := by
  funext r
  simp [Matrix.mulVec, dotProduct]

theorem one_kron_kron_mulVec {Am Bt Ct : Type} [Fintype Am] [DecidableEq Am] [Fintype Bt] [Fintype Ct]
    (A : Matrix Bt Bt ℂ) (B : Matrix Ct Ct ℂ) (z : Am × Bt → ℂ) (w : Ct → ℂ) :
    ((1 : Matrix Am Am ℂ) ⊗ₖ (A ⊗ₖ B)) *ᵥ (fun p : Am × (Bt × Ct) => z (p.1, p.2.1) * w p.2.2) =
      fun p => (((1 : Matrix Am Am ℂ) ⊗ₖ A) *ᵥ z) (p.1, p.2.1) * (B *ᵥ w) p.2.2 := by
  funext ⟨m, l₁, l₂⟩
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.one_apply,
    ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  rw [Finset.sum_mul_sum]
  rw [Finset.sum_eq_single m (fun b _ hb => Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ =>
      if_neg (Ne.symm hb)) (by simp),
    Finset.sum_eq_single m (fun b _ hb => Finset.sum_eq_zero fun _ _ => by simp [Ne.symm hb]) (by simp)]
  simp only [if_true, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem adjoint_carries_left_pair {L₂ B : Type} [Fintype L₂] [DecidableEq L₂] [Fintype B] [DecidableEq B]
    (BP : BimoduleWire ((shoreFamily M).frameMul sort) ((shoreFamily M).frameUnit sort) B)
    (B2 : BimoduleWire ((shoreFamily M).frameMul sort) ((shoreFamily M).frameUnit sort) L₂)
    (U : Matrix (B × B) L₂ ℂ) (hU : ∀ η, U * B2.l η = (BP.l η ⊗ₖ (1 : Matrix B B ℂ)) * U) (θ : G → ℂ) :
    Uᴴ * (BP.l θ ⊗ₖ (1 : Matrix B B ℂ)) = B2.l θ * Uᴴ := by
  obtain ⟨η, hη⟩ := listLeft_star (shoreFamily M) sort θ
  have h' : (listLeft (shoreFamily M) sort η)ᴴ = listLeft (shoreFamily M) sort θ := by
    have := congrArg conjTranspose hη
    rw [conjTranspose_conjTranspose] at this
    exact this.symm
  have eP : (BP.l η)ᴴ = BP.l θ := BP.l_adj η θ h'
  have e2 : (B2.l η)ᴴ = B2.l θ := B2.l_adj η θ h'
  have k := congrArg conjTranspose (hU η)
  simp only [conjTranspose_mul, conjTranspose_kronecker, conjTranspose_one, eP, e2] at k
  exact k.symm

set_option maxHeartbeats 1600000 in
/-- **The lifted product of two lifted units has the padding of the lifted unit** (`μ(𝟙 ⊗ 𝟙) = 𝟙`):
`φ (𝟙 ⊗ y) = B (y ⊗ μ^♮(u 𝟙 ⊗ u 𝟙))`. -/
theorem liftedProduct_phi (Pw : PlaceLift (M := M) (sort := sort) (pc := pc) Xo cX)
    (P2 : PlaceLift (M := M) (sort := sort) (pc := pc) Xo2 cX2) (j : Matrix (Xo × Xo) Xo2 ℂ)
    (U : Matrix (Pw.Λ.L × Pw.Λ.L) P2.Λ.L ℂ) (f : Matrix Xo Xo2 ℂ) (μl : Matrix Pw.Λ.L P2.Λ.L ℂ)
    (hprod : IsProductLift Pw Pw P2 j U) (hμ : IsLiftOf P2 Pw f μl)
    (hf1 : f *ᵥ (fun _ => (1 : ℂ)) = fun _ => 1) (hj1 : jᴴ *ᵥ (fun _ => (1 : ℂ)) = fun _ => 1)
    (ul : Matrix Pw.Λ.L G ℂ) (hul : IsLiftedVector Pw (fun _ => 1) ul) (y : G × strType q [true] → ℂ)
    (hy : legMs (q := q) sort pc *ᵥ y = y) :
    Pw.Λ.φ *ᵥ (fun p : Xo × (G × strType q [true]) => (1 : ℂ) * y p.2) =
      balanceWith sort (adjRight (shoreFamily M) sort ((shoreKindCharts M).strCarrier [true])) Pw.Λ.bim.l *ᵥ
        (fun p => y p.1 * ((μl * Uᴴ) *ᵥ (fun q : Pw.Λ.L × Pw.Λ.L =>
          (ul *ᵥ (shoreFamily M).frameUnit sort) q.1 * (ul *ᵥ (shoreFamily M).frameUnit sort) q.2)) p.2) := by
  set w := ul *ᵥ (shoreFamily M).frameUnit sort with hw
  set Bml := balanceWith sort (adjRight (shoreFamily M) sort ((shoreKindCharts M).strCarrier [true])) Pw.Λ.bim.l
    with hBml
  set z := Bml *ᵥ (fun p : (G × strType q [true]) × Pw.Λ.L => y p.1 * w p.2) with hz
  have hV2 : ∀ y' : G × strType q [true] → ℂ, legMs (q := q) sort pc *ᵥ y' = y' →
      Pw.Λ.φ *ᵥ (fun p : Xo × (G × strType q [true]) => (1 : ℂ) * y' p.2) =
      Bml *ᵥ (fun p => y' p.1 * w p.2) := fun y' hy' => phi_lifted_mulVec Pw (fun _ => 1) ul hul y' hy'
  -- (a)–(d): through the lifted product and the juxtaposition
  have ha : (fun p : Xo × (G × strType q [true]) => (1 : ℂ) * y p.2) =
      (f ⊗ₖ (1 : Matrix (G × strType q [true]) (G × strType q [true]) ℂ)) *ᵥ
        (fun p : Xo2 × (G × strType q [true]) => (fun _ => (1 : ℂ)) p.1 * y p.2) := by
    rw [kron_mulVec_prodVec f _ (fun _ => (1 : ℂ)) y, hf1, Matrix.one_mulVec]
  have hc : (fun p : Xo2 × (G × strType q [true]) => (fun _ => (1 : ℂ)) p.1 * y p.2) =
      (jᴴ ⊗ₖ (1 : Matrix (G × strType q [true]) (G × strType q [true]) ℂ)) *ᵥ
        (fun p : (Xo × Xo) × (G × strType q [true]) => (fun _ => (1 : ℂ)) p.1 * y p.2) := by
    rw [kron_mulVec_prodVec jᴴ _ (fun _ => (1 : ℂ)) y, hj1, Matrix.one_mulVec]
  have hd : P2.Λ.φ * (jᴴ ⊗ₖ (1 : Matrix (G × strType q [true]) (G × strType q [true]) ℂ)) =
      ((1 : Matrix (G × strType q [true]) (G × strType q [true]) ℂ) ⊗ₖ Uᴴ) *
        ((Pw.Λ.φ ⊗ₖ (1 : Matrix Pw.Λ.L Pw.Λ.L ℂ)).submatrix (Equiv.prodAssoc _ _ _).symm id *
          ((1 : Matrix Xo Xo ℂ) ⊗ₖ Pw.Λ.φ).submatrix (Equiv.prodAssoc _ _ _) (Equiv.prodAssoc _ _ _)) := by
    rw [← hprod.2.2.2.2.2.1, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, Matrix.one_mul,
      hprod.1, Matrix.one_kronecker_one, Matrix.one_mul]
  have hzexp : z = ∑ p : G × G, coUnit ((shoreFamily M).frameMul sort) ((shoreFamily M).frameUnit sort) p •
      fun q : (G × strType q [true]) × Pw.Λ.L =>
        (adjRight (shoreFamily M) sort ((shoreKindCharts M).strCarrier [true]) (Pi.single p.1 1) *ᵥ y) q.1 *
          (Pw.Λ.bim.l (Pi.single p.2 1) *ᵥ w) q.2 := by
    rw [hz, hBml, balanceWith_mulVec_prod]
  -- the second padding
  have hA2 : ((1 : Matrix Xo Xo ℂ) ⊗ₖ Pw.Λ.φ).submatrix (Equiv.prodAssoc Xo (G × strType q [true]) Pw.Λ.L)
      (Equiv.prodAssoc Xo Xo (G × strType q [true])) *ᵥ
      (fun p : (Xo × Xo) × (G × strType q [true]) => (fun _ => (1 : ℂ)) p.1 * y p.2) =
      fun p : (Xo × (G × strType q [true])) × Pw.Λ.L => z (p.1.2, p.2) := by
    rw [Matrix.submatrix_mulVec_equiv]
    have e : (fun p : (Xo × Xo) × (G × strType q [true]) => (fun _ => (1 : ℂ)) p.1 * y p.2) ∘
        (Equiv.prodAssoc Xo Xo (G × strType q [true])).symm =
        fun r : Xo × (Xo × (G × strType q [true])) =>
          (fun _ => (1 : ℂ)) r.1 * (fun t : Xo × (G × strType q [true]) => (1 : ℂ) * y t.2) r.2 := by
      funext ⟨x, x', m⟩; simp
    rw [e, kron_mulVec_prodVec (1 : Matrix Xo Xo ℂ) Pw.Λ.φ (fun _ => (1 : ℂ))
      (fun t : Xo × (G × strType q [true]) => (1 : ℂ) * y t.2), Matrix.one_mulVec, hV2 y hy]
    funext ⟨⟨x, m⟩, l⟩
    simp [hz]
  -- the first padding, through the right action
  have hφr : ∀ η, Pw.Λ.φ *ᵥ (fun t : Xo × (G × strType q [true]) =>
      (1 : ℂ) * (adjRight (shoreFamily M) sort ((shoreKindCharts M).strCarrier [true]) η *ᵥ y) t.2) =
      ((1 : Matrix (G × strType q [true]) (G × strType q [true]) ℂ) ⊗ₖ Pw.Λ.bim.r η) *ᵥ z := by
    intro η
    have e : (fun t : Xo × (G × strType q [true]) =>
        (1 : ℂ) * (adjRight (shoreFamily M) sort ((shoreKindCharts M).strCarrier [true]) η *ᵥ y) t.2) =
        ((1 : Matrix Xo Xo ℂ) ⊗ₖ adjRight (shoreFamily M) sort ((shoreKindCharts M).strCarrier [true]) η) *ᵥ
          (fun t : Xo × (G × strType q [true]) => (fun _ => (1 : ℂ)) t.1 * y t.2) := by
      rw [kron_mulVec_prodVec (1 : Matrix Xo Xo ℂ)
        (adjRight (shoreFamily M) sort ((shoreKindCharts M).strCarrier [true]) η) (fun _ => (1 : ℂ)) y,
        Matrix.one_mulVec]
    have hφr0 : Pw.Λ.φ * ((1 : Matrix Xo Xo ℂ) ⊗ₖ
        adjRight (shoreFamily M) sort ((shoreKindCharts M).strCarrier [true]) η) =
        ((1 : Matrix (G × strType q [true]) (G × strType q [true]) ℂ) ⊗ₖ Pw.Λ.bim.r η) * Pw.Λ.φ := Pw.Λ.φ_right η
    rw [e, Matrix.mulVec_mulVec, hφr0, ← Matrix.mulVec_mulVec, hz, ← hV2 y hy]
  have hA1 : (Pw.Λ.φ ⊗ₖ (1 : Matrix Pw.Λ.L Pw.Λ.L ℂ)).submatrix
      (Equiv.prodAssoc (G × strType q [true]) Pw.Λ.L Pw.Λ.L).symm id *ᵥ
      (fun p : (Xo × (G × strType q [true])) × Pw.Λ.L => z (p.1.2, p.2)) =
      ((1 : Matrix (G × strType q [true]) (G × strType q [true]) ℂ) ⊗ₖ
        balanceWith sort Pw.Λ.bim.r Pw.Λ.bim.l) *ᵥ
        (fun r : (G × strType q [true]) × (Pw.Λ.L × Pw.Λ.L) => z (r.1, r.2.1) * w r.2.2) := by
    rw [submatrix_id_mulVec']
    have e : (fun p : (Xo × (G × strType q [true])) × Pw.Λ.L => z (p.1.2, p.2)) =
        ∑ p : G × G, coUnit ((shoreFamily M).frameMul sort) ((shoreFamily M).frameUnit sort) p •
          fun r : (Xo × (G × strType q [true])) × Pw.Λ.L =>
            (fun t : Xo × (G × strType q [true]) => (1 : ℂ) *
              (adjRight (shoreFamily M) sort ((shoreKindCharts M).strCarrier [true]) (Pi.single p.1 1) *ᵥ y) t.2) r.1 *
            (Pw.Λ.bim.l (Pi.single p.2 1) *ᵥ w) r.2 := by
      funext r
      rw [hzexp]
      simp [Finset.sum_apply]
    rw [e, Matrix.mulVec_sum]
    rw [Finset.sum_congr rfl fun p _ => by
      rw [Matrix.mulVec_smul, kron_mulVec_prodVec Pw.Λ.φ (1 : Matrix Pw.Λ.L Pw.Λ.L ℂ)
        (fun t : Xo × (G × strType q [true]) => (1 : ℂ) *
          (adjRight (shoreFamily M) sort ((shoreKindCharts M).strCarrier [true]) (Pi.single p.1 1) *ᵥ y) t.2)
        (Pw.Λ.bim.l (Pi.single p.2 1) *ᵥ w), Matrix.one_mulVec, hφr]]
    unfold balanceWith
    rw [sum_smul_kronecker_right, Matrix.sum_mulVec]
    simp only [Matrix.smul_mulVec, one_kron_kron_mulVec]
    funext r
    simp [Finset.sum_apply]
  have hUb : Uᴴ * balanceWith sort Pw.Λ.bim.r Pw.Λ.bim.l = Uᴴ := by
    rw [← hprod.2.1, ← Matrix.mul_assoc, hprod.1, Matrix.one_mul]
  have hμl : ∀ η, μl * Uᴴ * (Pw.Λ.bim.l η ⊗ₖ (1 : Matrix Pw.Λ.L Pw.Λ.L ℂ)) = Pw.Λ.bim.l η * (μl * Uᴴ) := by
    intro η
    rw [Matrix.mul_assoc, adjoint_carries_left_pair (M := M) Pw.Λ.bim P2.Λ.bim U hprod.2.2.1 η, ← Matrix.mul_assoc,
      (hμ.1 η).1, Matrix.mul_assoc]
  have hG : ((1 : Matrix (G × strType q [true]) (G × strType q [true]) ℂ) ⊗ₖ (μl * Uᴴ)) *ᵥ
      (fun r : (G × strType q [true]) × (Pw.Λ.L × Pw.Λ.L) => z (r.1, r.2.1) * w r.2.2) =
      Bml *ᵥ (fun p => y p.1 * ((μl * Uᴴ) *ᵥ (fun q : Pw.Λ.L × Pw.Λ.L => w q.1 * w q.2)) p.2) := by
    have e : (fun r : (G × strType q [true]) × (Pw.Λ.L × Pw.Λ.L) => z (r.1, r.2.1) * w r.2.2) =
        ∑ p : G × G, coUnit ((shoreFamily M).frameMul sort) ((shoreFamily M).frameUnit sort) p •
          fun r : (G × strType q [true]) × (Pw.Λ.L × Pw.Λ.L) =>
            (adjRight (shoreFamily M) sort ((shoreKindCharts M).strCarrier [true]) (Pi.single p.1 1) *ᵥ y) r.1 *
            (fun t : Pw.Λ.L × Pw.Λ.L => (Pw.Λ.bim.l (Pi.single p.2 1) *ᵥ w) t.1 * w t.2) r.2 := by
      funext r
      rw [hzexp]
      simp [Finset.sum_apply, Finset.sum_mul, mul_assoc]
    rw [e, Matrix.mulVec_sum, hBml, balanceWith_mulVec_prod]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Matrix.mulVec_smul, kron_mulVec_prodVec (1 : Matrix (G × strType q [true]) (G × strType q [true]) ℂ)
      (μl * Uᴴ) _ (fun t : Pw.Λ.L × Pw.Λ.L => (Pw.Λ.bim.l (Pi.single p.2 1) *ᵥ w) t.1 * w t.2), Matrix.one_mulVec,
      show (fun t : Pw.Λ.L × Pw.Λ.L => (Pw.Λ.bim.l (Pi.single p.2 1) *ᵥ w) t.1 * w t.2) =
        (Pw.Λ.bim.l (Pi.single p.2 1) ⊗ₖ (1 : Matrix Pw.Λ.L Pw.Λ.L ℂ)) *ᵥ (fun t : Pw.Λ.L × Pw.Λ.L => w t.1 * w t.2) by
        rw [kron_mulVec_prodVec, Matrix.one_mulVec],
      Matrix.mulVec_mulVec, hμl, ← Matrix.mulVec_mulVec]
  rw [ha, Matrix.mulVec_mulVec, hμ.2.1, ← Matrix.mulVec_mulVec, hc, Matrix.mulVec_mulVec (M := P2.Λ.φ), hd,
    ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hA2, hA1, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
    ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.one_mul, Matrix.mul_assoc μl, hUb,
    hG]

/-- The product `u ⊗_𝒩 u : 𝒩 → X^♮ ⊗_𝒩 X^♮`, `η ↦ u(η) ⊗ u(𝟙)`. -/
def unitPair {L : Type} [Fintype L] [DecidableEq L] (ul : Matrix L G ℂ) : Matrix (L × L) G ℂ :=
  (ul ⊗ₖ (Matrix.of fun x (_ : Unit) => (ul *ᵥ (shoreFamily M).frameUnit sort) x)) *
    Matrix.of fun (p : G × Unit) (η : G) => if p.1 = η then (1 : ℂ) else 0

theorem unitPair_mulVec_one {L : Type} [Fintype L] [DecidableEq L] (ul : Matrix L G ℂ) :
    unitPair ul *ᵥ (shoreFamily M).frameUnit sort =
      fun q : L × L => (ul *ᵥ (shoreFamily M).frameUnit sort) q.1 * (ul *ᵥ (shoreFamily M).frameUnit sort) q.2 := by
  unfold unitPair
  rw [← Matrix.mulVec_mulVec]
  have e : (Matrix.of fun (p : G × Unit) (η : G) => if p.1 = η then (1 : ℂ) else 0) *ᵥ
      (shoreFamily M).frameUnit sort = fun p : G × Unit => (shoreFamily M).frameUnit sort p.1 * (fun _ => (1 : ℂ)) p.2 := by
    funext p
    simp [Matrix.mulVec, dotProduct, CodeFamily.frameUnit]
  rw [e, kron_mulVec_prodVec ul (Matrix.of fun x (_ : Unit) => (ul *ᵥ (shoreFamily M).frameUnit sort) x)
    ((shoreFamily M).frameUnit sort) (fun _ => (1 : ℂ))]
  funext q
  simp [Matrix.mulVec, dotProduct]

theorem unitPair_listLeft {L : Type} [Fintype L] [DecidableEq L] (l : (G → ℂ) → Matrix L L ℂ) (ul : Matrix L G ℂ)
    (hl : ∀ η, ul * listLeft (shoreFamily M) sort η = l η * ul) (η : G → ℂ) :
    unitPair ul * listLeft (shoreFamily M) sort η = (l η ⊗ₖ (1 : Matrix L L ℂ)) * unitPair ul := by
  have hι : (Matrix.of fun (p : G × Unit) (η : G) => if p.1 = η then (1 : ℂ) else 0) * listLeft (shoreFamily M) sort η =
      (listLeft (shoreFamily M) sort η ⊗ₖ (1 : Matrix Unit Unit ℂ)) *
        Matrix.of fun (p : G × Unit) (η : G) => if p.1 = η then (1 : ℂ) else 0 := by
    ext ⟨g, u⟩ g'
    simp [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.one_apply]
  unfold unitPair
  rw [Matrix.mul_assoc, hι, ← Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, Matrix.mul_one, hl,
    show (l η * ul) ⊗ₖ (Matrix.of fun x (_ : Unit) => (ul *ᵥ (shoreFamily M).frameUnit sort) x) =
      (l η ⊗ₖ (1 : Matrix L L ℂ)) * (ul ⊗ₖ (Matrix.of fun x (_ : Unit) => (ul *ᵥ (shoreFamily M).frameUnit sort) x)) by
      rw [← Matrix.mul_kronecker_mul, Matrix.one_mul], Matrix.mul_assoc]

/-- **The lifted product carries the lifted units to the lifted unit** (Lemma 15.50, `μ(𝟙 ⊗ 𝟙) = 𝟙`):
`μ^♮ (u_P ⊗_𝒩 u_P) = u_P`, at a place. -/
theorem liftedProduct_unit (hpc : IsPlace M sort pc) (Pw : PlaceLift (M := M) (sort := sort) (pc := pc) Xo cX)
    (P2 : PlaceLift (M := M) (sort := sort) (pc := pc) Xo2 cX2) (j : Matrix (Xo × Xo) Xo2 ℂ)
    (U : Matrix (Pw.Λ.L × Pw.Λ.L) P2.Λ.L ℂ) (f : Matrix Xo Xo2 ℂ) (μl : Matrix Pw.Λ.L P2.Λ.L ℂ)
    (hprod : IsProductLift Pw Pw P2 j U) (hμ : IsLiftOf P2 Pw f μl)
    (hf1 : f *ᵥ (fun _ => (1 : ℂ)) = fun _ => 1) (hj1 : jᴴ *ᵥ (fun _ => (1 : ℂ)) = fun _ => 1)
    (ul : Matrix Pw.Λ.L G ℂ) (hul : IsLiftedVector Pw (fun _ => 1) ul) :
    μl * Uᴴ * unitPair ul = ul := by
  have hμl : ∀ η, μl * Uᴴ * (Pw.Λ.bim.l η ⊗ₖ (1 : Matrix Pw.Λ.L Pw.Λ.L ℂ)) = Pw.Λ.bim.l η * (μl * Uᴴ) := by
    intro η
    rw [Matrix.mul_assoc, adjoint_carries_left_pair (M := M) Pw.Λ.bim P2.Λ.bim U hprod.2.2.1 η, ← Matrix.mul_assoc,
      (hμ.1 η).1, Matrix.mul_assoc]
  have hl₁ : ∀ η, μl * Uᴴ * unitPair ul * listLeft (shoreFamily M) sort η = Pw.Λ.bim.l η * (μl * Uᴴ * unitPair ul) := by
    intro η
    rw [Matrix.mul_assoc, unitPair_listLeft Pw.Λ.bim.l ul (fun η => (hul.1 η).1), ← Matrix.mul_assoc, hμl,
      Matrix.mul_assoc]
  refine eq_of_padding hpc Pw (fun _ => 1) _ ul hl₁ (fun η => (hul.1 η).1) ?_ hul.2.1
  -- the padding, on columns
  have hint : ((1 : Matrix (G × strType q [true]) (G × strType q [true]) ℂ) ⊗ₖ (μl * Uᴴ * unitPair ul)) *
      balanceWith sort (adjRight (shoreFamily M) sort ((shoreKindCharts M).strCarrier [true]))
        (listLeft (shoreFamily M) sort) =
      balanceWith sort (adjRight (shoreFamily M) sort ((shoreKindCharts M).strCarrier [true])) Pw.Λ.bim.l *
        ((1 : Matrix (G × strType q [true]) (G × strType q [true]) ℂ) ⊗ₖ (μl * Uᴴ * unitPair ul)) :=
    balanceWith_intertwine_right _ _ _ _ (fun g => hl₁ _)
  rw [hint]
  have hPm : legMs (q := q) sort pc * legMs (q := q) sort pc = legMs (q := q) sort pc := by
    obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := by
      obtain ⟨lnum, -⟩ := hpc
      exact ⟨N - 1, by have := lnum.isLt; omega⟩
    exact (isPlace_legs hpc).1
  rw [phi_vecIns_legMs Pw hPm (fun _ => 1)]
  ext i m₀
  set y : G × strType q [true] → ℂ := legMs (q := q) sort pc *ᵥ Pi.single m₀ 1 with hy
  have hyy : legMs (q := q) sort pc *ᵥ y = y := by rw [hy, Matrix.mulVec_mulVec, hPm]
  have hv := liftedProduct_phi Pw P2 j U f μl hprod hμ hf1 hj1 ul hul y hyy
  have hcol : ∀ {R : Type} [Fintype R] (A : Matrix R (G × strType q [true]) ℂ) (r : R),
      (A * legMs (q := q) sort pc) r m₀ = (A *ᵥ y) r := by
    intro R _ A r
    rw [hy, Matrix.mulVec_mulVec]
    simp [Matrix.mulVec, dotProduct, Pi.single_apply]
  rw [hcol, hcol, ← Matrix.mulVec_mulVec y Pw.Λ.φ]
  have hVy : (Matrix.of fun (p : Xo × (G × strType q [true])) (m : G × strType q [true]) =>
      (fun _ => (1 : ℂ)) p.1 * if p.2 = m then (1 : ℂ) else 0) *ᵥ y =
      fun p : Xo × (G × strType q [true]) => (1 : ℂ) * y p.2 := by
    funext p
    simp [Matrix.mulVec, dotProduct]
  have hins : (Matrix.of fun (p : (G × strType q [true]) × G) (m : G × strType q [true]) =>
      if p.1 = m then (1 : ℂ) else 0) *ᵥ y = fun p => y p.1 * (shoreFamily M).frameUnit sort p.2 := by
    funext p
    simp [Matrix.mulVec, dotProduct, CodeFamily.frameUnit]
  rw [hVy, hv]
  conv_rhs => rw [← Matrix.mulVec_mulVec, hins, ← Matrix.mulVec_mulVec,
    kron_mulVec_prodVec (1 : Matrix (G × strType q [true]) (G × strType q [true]) ℂ) (μl * Uᴴ * unitPair ul)
      y ((shoreFamily M).frameUnit sort), Matrix.one_mulVec, ← Matrix.mulVec_mulVec _ (μl * Uᴴ),
      unitPair_mulVec_one]

end Product

end SymPlGH.Paper.Section15Steps
