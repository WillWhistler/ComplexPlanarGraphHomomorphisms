module

public import SymPlGH.Paper.Section15StepsLiftsStringReadoutLifts

/-!
# Section 15.11, Lemma 15.46: the identifications of the lifts of juxtapositions are associative

A map out of a lift that carries the left action is determined by its padding `(1_M ⊗ X) φ`: the cap of the leg
after `Ω` and the range `φ φ^*` of the padding gives back `λ` times the identity (`lift_map_determined`). So the two
identifications of the lift of `l A B` with `l^♮ ⊗_𝒩 A^♮ ⊗_𝒩 B^♮`, through `(l A) B` and through `l (A B)`, agree
(`productLift_assoc`): both have the padding `(φ_l ⊗ 1 ⊗ 1)(1 ⊗ φ_A ⊗ 1)(1 ⊗ 1 ⊗ φ_B)`.

* `productLift_phi_entry`: the padding of a product lift, entry by entry.
* `lift_map_determined`, `productLift_assoc`.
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

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {charts : DoubleHadamardCharts D.presentation pair.rightSupport pair.leftSupport}
  {M : pair.ShoreMatrices C finite charts} {d : FineCodeData M.X charts.right charts.left} {N : ℕ}
  {sort : Fin (N + 1) → Bool} {pc : CodeFamily.Tup (shoreFamily M) sort → ℂ}
  {FP : ∀ T : List Bool, FinePasses (shoreKindCharts M) sort (shoreFineWires M d) pc (padded T)}

local notation "G" => CodeFamily.Tup (shoreFamily M) sort
local notation "Gm" => CodeFamily.Tup (shoreFamily M) sort × strType q [true]
local notation "Gh" => CodeFamily.Tup (shoreFamily M) sort × strType q [false]

/-- **The padding of a product lift, entry by entry**: `∑_x U(p, x) φ''(m₁, x; w, m) =
∑_{m₂} φ(m₁, p₁; w₁, m₂) φ'(m₂, p₂; w₂, m)`, `w = (w₁, w₂)` through the coordinates of the juxtaposition. -/
theorem productLift_phi_entry {L₁ L₂ : List FineLetter}
    {Y₁ : LiftedString (M := M) (d := d) (sort := sort) (pc := pc) (FP := FP) L₁}
    {Y₂ : LiftedString (M := M) (d := d) (sort := sort) (pc := pc) (FP := FP) L₂}
    {Y₁₂ : LiftedString (M := M) (d := d) (sort := sort) (pc := pc) (FP := FP) (L₁ ++ L₂)}
    {U : Matrix (Y₁.Λ.L × Y₂.Λ.L) Y₁₂.Λ.L ℂ} (hU : IsProductLift Y₁ Y₂ Y₁₂ (stringJuxt d L₁ L₂) U)
    (m₁ : Gm) (p : Y₁.Λ.L × Y₂.Λ.L) (w : stringWire d (L₁ ++ L₂)) (m : Gm) :
    ∑ x, U p x * Y₁₂.Λ.φ (m₁, x) (w, m) =
      ∑ m₂, Y₁.Λ.φ (m₁, p.1) ((stringAppendEquiv d L₁ L₂ w).1, m₂) *
        Y₂.Λ.φ (m₂, p.2) ((stringAppendEquiv d L₁ L₂ w).2, m) := by
  obtain ⟨-, -, -, -, -, hφ, -⟩ := hU
  have k := congrFun (congrFun hφ (m₁, p)) (stringAppendEquiv d L₁ L₂ w, m)
  rw [prodPad_entry (stringAppendEquiv d L₁ L₂) (stringJuxt d L₁ L₂) (fun r x => rfl) U Y₁₂.Λ.φ m₁ p w m,
    prodPad_rhs_entry] at k
  exact k

/-- **A map out of a lift that carries the left action is determined by its padding**: if `X l(η) = l_Z(η) X`,
`X' l(η) = l_Z(η) X'` and `(1 ⊗ X) φ = (1 ⊗ X') φ`, then `X = X'`. -/
theorem lift_map_determined (hpc : IsPlace M sort pc) {lam : ℂ}
    (hgram : legCap (shoreKindCharts M) sort pc * (legCap (shoreKindCharts M) sort pc)ᴴ = lam • 1) (hlam : lam ≠ 0)
    {Xo : Type} [Fintype Xo] [DecidableEq Xo]
    {cX : ∀ T : List Bool, Matrix ((G × strType q (padded T)) × Xo) (Xo × (G × strType q (padded T))) ℂ}
    (Y : PlaceLift (M := M) (sort := sort) (pc := pc) Xo cX) {Z : Type} [Fintype Z] [DecidableEq Z]
    (lZ : (G → ℂ) → Matrix Z Z ℂ) (X X' : Matrix Z Y.Λ.L ℂ)
    (hX : ∀ η, X * Y.Λ.bim.l η = lZ η * X) (hX' : ∀ η, X' * Y.Λ.bim.l η = lZ η * X')
    (hφ : ∀ (m₁ : Gm) (z : Z) (w : Xo) (m : Gm),
      ∑ x, X z x * Y.Λ.φ (m₁, x) (w, m) = ∑ x, X' z x * Y.Λ.φ (m₁, x) (w, m)) :
    X = X' := by
  set c := coUnit ((shoreFamily M).frameMul sort) ((shoreFamily M).frameUnit sort) with hc
  let K : G → Matrix Y.Λ.L Y.Λ.L ℂ := fun g => Matrix.of fun x' x =>
    ∑ h : Gh, ∑ m₀ : Gm, legCap (shoreKindCharts M) sort pc g (h, m₀) *
      ∑ m'' : Gm, capVec M sort pc (h, m'') * (Y.Λ.φ * Y.Λ.φᴴ) (m₀, x') (m'', x)
  -- the cap after `Ω` and `φ φ^*` closes on the left action
  have hK : ∑ g : G, Y.Λ.bim.l (Pi.single g 1) * K g = lam • 1 := by
    have hsum := coUnit_left_sum (M := M) (sort := sort) Y.Λ.bim.l (BimoduleWire.isLeftActionOf Y.Λ.bim)
    ext y x
    have e : ∀ g, (Y.Λ.bim.l (Pi.single g 1) * K g) y x = lam * ∑ p : G × G, c p *
        ((if g = p.1 then 1 else 0) * (Y.Λ.bim.l (Pi.single g 1) * Y.Λ.bim.l (Pi.single p.2 1)) y x) := by
      intro g
      rw [Matrix.mul_apply]
      simp only [K, Matrix.of_apply, cap_phiRange_apply hpc hgram Y]
      simp only [Matrix.mul_apply, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun p _ => ?_)
      refine Finset.sum_congr rfl (fun x' _ => ?_)
      ring
    rw [Matrix.sum_apply]
    simp only [e]
    have e2 := congrFun (congrFun hsum y) x
    rw [Matrix.sum_apply] at e2
    simp only [Matrix.smul_apply, smul_eq_mul] at e2
    rw [← Finset.mul_sum, Finset.sum_comm]
    simp only [ite_mul, zero_mul, one_mul, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ,
      ite_true, Matrix.smul_apply, smul_eq_mul]
    rw [e2]
  -- `X K_g` depends on `X` only through the padding
  have hXK : ∀ g, X * K g = X' * K g := by
    intro g
    ext z x
    have e : ∀ X₀ : Matrix Z Y.Λ.L ℂ, (X₀ * K g) z x = ∑ h : Gh, ∑ m₀ : Gm,
        legCap (shoreKindCharts M) sort pc g (h, m₀) * ∑ m'' : Gm, capVec M sort pc (h, m'') *
          ∑ pw : Xo × Gm, (∑ x', X₀ z x' * Y.Λ.φ (m₀, x') pw) * star (Y.Λ.φ (m'', x) pw) := by
      intro X₀
      simp only [K, Matrix.mul_apply, Matrix.of_apply, Matrix.conjTranspose_apply, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun h _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun m₀ _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun m'' _ => ?_
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun pw _ => Finset.sum_congr rfl fun x' _ => by ring
    rw [e X, e X']
    refine Finset.sum_congr rfl fun h _ => Finset.sum_congr rfl fun m₀ _ => ?_
    congr 1
    refine Finset.sum_congr rfl fun m'' _ => ?_
    congr 1
    refine Finset.sum_congr rfl fun pw _ => ?_
    rw [hφ m₀ z pw.1 pw.2]
  have h1 : ∀ X₀ : Matrix Z Y.Λ.L ℂ, (∀ η, X₀ * Y.Λ.bim.l η = lZ η * X₀) →
      lam • X₀ = ∑ g : G, lZ (Pi.single g 1) * (X₀ * K g) := by
    intro X₀ hX₀
    rw [← Matrix.mul_one X₀, ← Matrix.mul_smul, ← hK, Matrix.mul_sum, Matrix.mul_one]
    refine Finset.sum_congr rfl fun g _ => ?_
    rw [← Matrix.mul_assoc, hX₀, Matrix.mul_assoc]
  have h2 : lam • X = lam • X' := by
    rw [h1 X hX, h1 X' hX']
    simp only [hXK]
  ext z x
  have := congrFun (congrFun h2 z) x
  simp only [Matrix.smul_apply, smul_eq_mul] at this
  exact mul_left_cancel₀ hlam this

/-- Rows relabelled, then a product. -/
theorem submatrix_id_mul {A A' B C' : Type} [Fintype B] (Mx : Matrix A B ℂ) (Nx : Matrix B C' ℂ) (r : A' → A) :
    Mx.submatrix r id * Nx = (Mx * Nx).submatrix r id := by
  ext i k
  simp [Matrix.mul_apply]

/-- `((l ⊗ 1) ⊗ 1) M`, rows reassociated, is `(l ⊗ (1 ⊗ 1))` on the reassociated `M`. -/
theorem kron_one_assoc_rows {P₁ Q₁ R₁ L : Type} [Fintype P₁] [DecidableEq P₁] [Fintype Q₁] [DecidableEq Q₁]
    [Fintype R₁] [DecidableEq R₁] (lProgram : Matrix P₁ P₁ ℂ) (Mx : Matrix ((P₁ × Q₁) × R₁) L ℂ) :
    (((lProgram ⊗ₖ (1 : Matrix Q₁ Q₁ ℂ)) ⊗ₖ (1 : Matrix R₁ R₁ ℂ)) * Mx).submatrix (Equiv.prodAssoc P₁ Q₁ R₁).symm id =
      (lProgram ⊗ₖ (1 : Matrix (Q₁ × R₁) (Q₁ × R₁) ℂ)) * Mx.submatrix (Equiv.prodAssoc P₁ Q₁ R₁).symm id := by
  ext ⟨p₁, q₁, r₁⟩ x
  simp only [Matrix.submatrix_apply, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply,
    Matrix.one_apply, Equiv.prodAssoc_symm_apply, id, Prod.mk.injEq, mul_ite, mul_one, mul_zero, ite_mul, one_mul,
    zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.sum_ite_irrel,
    Finset.sum_const_zero, ite_and]

/-- **The two identifications of the lift of `l A B` with the product of three lifts agree**:
`(1 ⊗ U_{A,B}) U_{l,AB} = (U_{l,A} ⊗ 1) U_{lA,B}`, reassociated. -/
theorem productLift_assoc (hpc : IsPlace M sort pc) {lam : ℂ}
    (hgram : legCap (shoreKindCharts M) sort pc * (legCap (shoreKindCharts M) sort pc)ᴴ = lam • 1) (hlam : lam ≠ 0)
    {l : FineLetter} {A B : List FineLetter}
    {Yl : LiftedString (M := M) (d := d) (sort := sort) (pc := pc) (FP := FP) [l]}
    {YA : LiftedString (M := M) (d := d) (sort := sort) (pc := pc) (FP := FP) A}
    {YB : LiftedString (M := M) (d := d) (sort := sort) (pc := pc) (FP := FP) B}
    {YlA : LiftedString (M := M) (d := d) (sort := sort) (pc := pc) (FP := FP) (l :: A)}
    {YAB : LiftedString (M := M) (d := d) (sort := sort) (pc := pc) (FP := FP) (A ++ B)}
    {Y : LiftedString (M := M) (d := d) (sort := sort) (pc := pc) (FP := FP) (l :: (A ++ B))}
    {UlA : Matrix (Yl.Λ.L × YA.Λ.L) YlA.Λ.L ℂ} {UAB : Matrix (YA.Λ.L × YB.Λ.L) YAB.Λ.L ℂ}
    {UlAB : Matrix (Yl.Λ.L × YAB.Λ.L) Y.Λ.L ℂ} {U₁ : Matrix (YlA.Λ.L × YB.Λ.L) Y.Λ.L ℂ}
    (hlA : IsProductLift Yl YA YlA (stringJuxt d [l] A) UlA) (hAB : IsProductLift YA YB YAB (stringJuxt d A B) UAB)
    (hlAB : IsProductLift Yl YAB Y (stringJuxt d [l] (A ++ B)) UlAB)
    (h₁ : IsProductLift YlA YB Y (stringJuxt d (l :: A) B) U₁) :
    ((1 : Matrix Yl.Λ.L Yl.Λ.L ℂ) ⊗ₖ UAB) * UlAB =
      ((UlA ⊗ₖ (1 : Matrix YB.Λ.L YB.Λ.L ℂ)) * U₁).submatrix (Equiv.prodAssoc _ _ _).symm id := by
  refine lift_map_determined hpc hgram hlam Y
    (fun η => Yl.Λ.bim.l η ⊗ₖ (1 : Matrix (YA.Λ.L × YB.Λ.L) (YA.Λ.L × YB.Λ.L) ℂ)) _ _ ?_ ?_ ?_
  · intro η
    rw [Matrix.mul_assoc, hlAB.2.2.1 η, ← Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, ← Matrix.mul_assoc,
      ← Matrix.mul_kronecker_mul]
    simp only [Matrix.one_mul, Matrix.mul_one]
  · intro η
    rw [submatrix_id_mul, Matrix.mul_assoc, h₁.2.2.1 η, ← Matrix.mul_assoc, ← Matrix.mul_kronecker_mul,
      Matrix.one_mul, hlA.2.2.1 η, show ((Yl.Λ.bim.l η ⊗ₖ (1 : Matrix YA.Λ.L YA.Λ.L ℂ)) * UlA) ⊗ₖ
        (1 : Matrix YB.Λ.L YB.Λ.L ℂ) = ((Yl.Λ.bim.l η ⊗ₖ (1 : Matrix YA.Λ.L YA.Λ.L ℂ)) ⊗ₖ
          (1 : Matrix YB.Λ.L YB.Λ.L ℂ)) * (UlA ⊗ₖ (1 : Matrix YB.Λ.L YB.Λ.L ℂ)) by
        rw [← Matrix.mul_kronecker_mul, Matrix.mul_one], Matrix.mul_assoc, kron_one_assoc_rows]
  · rintro m₁ ⟨xl, xA, xB⟩ w m
    obtain ⟨a, w'⟩ := w
    have hL : ∑ x, (((1 : Matrix Yl.Λ.L Yl.Λ.L ℂ) ⊗ₖ UAB) * UlAB) (xl, (xA, xB)) x * Y.Λ.φ (m₁, x) ((a, w'), m) =
        ∑ m₂, Yl.Λ.φ (m₁, xl) ((a, ()), m₂) * ∑ m₃, YA.Λ.φ (m₂, xA) ((stringAppendEquiv d A B w').1, m₃) *
          YB.Λ.φ (m₃, xB) ((stringAppendEquiv d A B w').2, m) := by
      have e1 : ∀ x, (((1 : Matrix Yl.Λ.L Yl.Λ.L ℂ) ⊗ₖ UAB) * UlAB) (xl, (xA, xB)) x =
          ∑ b, UAB (xA, xB) b * UlAB (xl, b) x := by
        intro x
        simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.one_apply, ite_mul,
          one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
        rw [Finset.sum_comm]
        simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true]
      simp only [e1, Finset.sum_mul]
      rw [Finset.sum_comm]
      have e2 : ∀ b, ∑ x, UAB (xA, xB) b * UlAB (xl, b) x * Y.Λ.φ (m₁, x) ((a, w'), m) =
          UAB (xA, xB) b * ∑ m₂, Yl.Λ.φ (m₁, xl) ((a, ()), m₂) * YAB.Λ.φ (m₂, b) (w', m) := by
        intro b
        have k : ∑ x, UlAB (xl, b) x * Y.Λ.φ (m₁, x) ((a, w'), m) =
            ∑ m₂, Yl.Λ.φ (m₁, xl) ((a, ()), m₂) * YAB.Λ.φ (m₂, b) (w', m) :=
          productLift_phi_entry hlAB m₁ (xl, b) (a, w') m
        rw [← k, Finset.mul_sum]
        exact Finset.sum_congr rfl fun x _ => by ring
      simp only [e2]
      have e3 : ∀ m₂, ∑ b, UAB (xA, xB) b * YAB.Λ.φ (m₂, b) (w', m) =
          ∑ m₃, YA.Λ.φ (m₂, xA) ((stringAppendEquiv d A B w').1, m₃) *
            YB.Λ.φ (m₃, xB) ((stringAppendEquiv d A B w').2, m) :=
        fun m₂ => productLift_phi_entry hAB m₂ (xA, xB) w' m
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun m₂ _ => ?_
      rw [← Finset.mul_sum, ← e3, Finset.mul_sum]
      exact Finset.sum_congr rfl fun b _ => by ring
    have hR : ∑ x, (((UlA ⊗ₖ (1 : Matrix YB.Λ.L YB.Λ.L ℂ)) * U₁).submatrix (Equiv.prodAssoc _ _ _).symm id)
          (xl, (xA, xB)) x * Y.Λ.φ (m₁, x) ((a, w'), m) =
        ∑ m₂, Yl.Λ.φ (m₁, xl) ((a, ()), m₂) * ∑ m₃, YA.Λ.φ (m₂, xA) ((stringAppendEquiv d A B w').1, m₃) *
          YB.Λ.φ (m₃, xB) ((stringAppendEquiv d A B w').2, m) := by
      have e1 : ∀ x, (((UlA ⊗ₖ (1 : Matrix YB.Λ.L YB.Λ.L ℂ)) * U₁).submatrix (Equiv.prodAssoc _ _ _).symm id)
          (xl, (xA, xB)) x = ∑ c, UlA (xl, xA) c * U₁ (c, xB) x := by
        intro x
        simp only [Matrix.submatrix_apply, Equiv.prodAssoc_symm_apply, id, Matrix.mul_apply, Fintype.sum_prod_type,
          Matrix.kroneckerMap_apply, Matrix.one_apply, mul_ite, mul_one, mul_zero, ite_mul, zero_mul,
          Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      simp only [e1, Finset.sum_mul]
      rw [Finset.sum_comm]
      have e2 : ∀ c, ∑ x, UlA (xl, xA) c * U₁ (c, xB) x * Y.Λ.φ (m₁, x) ((a, w'), m) =
          UlA (xl, xA) c * ∑ m₃, YlA.Λ.φ (m₁, c) ((a, (stringAppendEquiv d A B w').1), m₃) *
            YB.Λ.φ (m₃, xB) ((stringAppendEquiv d A B w').2, m) := by
        intro c
        have k : ∑ x, U₁ (c, xB) x * Y.Λ.φ (m₁, x) ((a, w'), m) =
            ∑ m₃, YlA.Λ.φ (m₁, c) ((a, (stringAppendEquiv d A B w').1), m₃) *
              YB.Λ.φ (m₃, xB) ((stringAppendEquiv d A B w').2, m) :=
          productLift_phi_entry h₁ m₁ (c, xB) (a, w') m
        rw [← k, Finset.mul_sum]
        exact Finset.sum_congr rfl fun x _ => by ring
      simp only [e2]
      have e3 : ∀ m₃, ∑ c, UlA (xl, xA) c * YlA.Λ.φ (m₁, c) ((a, (stringAppendEquiv d A B w').1), m₃) =
          ∑ m₂, Yl.Λ.φ (m₁, xl) ((a, ()), m₂) * YA.Λ.φ (m₂, xA) ((stringAppendEquiv d A B w').1, m₃) :=
        fun m₃ => productLift_phi_entry hlA m₁ (xl, xA) (a, (stringAppendEquiv d A B w').1) m₃
      calc ∑ c, UlA (xl, xA) c * ∑ m₃, YlA.Λ.φ (m₁, c) ((a, (stringAppendEquiv d A B w').1), m₃) *
            YB.Λ.φ (m₃, xB) ((stringAppendEquiv d A B w').2, m)
          = ∑ m₃, (∑ c, UlA (xl, xA) c * YlA.Λ.φ (m₁, c) ((a, (stringAppendEquiv d A B w').1), m₃)) *
            YB.Λ.φ (m₃, xB) ((stringAppendEquiv d A B w').2, m) := by
            simp only [Finset.mul_sum, Finset.sum_mul]
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun m₃ _ => Finset.sum_congr rfl fun c _ => by ring
        _ = _ := by
            simp only [e3, Finset.sum_mul, Finset.mul_sum]
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun m₂ _ => Finset.sum_congr rfl fun m₃ _ => by ring
    rw [hL, hR]

/-- **Products of three realisations, associated in the two ways**: from the associativity of the
concatenations and of the identifications of the lifts. -/
theorem triple_product {Z R₁ R₂ R₃ R₁₂ R₂₃ L₁ L₂ L₃ L₁₂ L₂₃ L : Type} [Fintype R₁] [DecidableEq R₁] [Fintype R₂]
    [DecidableEq R₂] [Fintype R₃] [DecidableEq R₃] [Fintype R₁₂] [Fintype R₂₃] [Fintype L₁] [DecidableEq L₁]
    [Fintype L₂] [DecidableEq L₂] [Fintype L₃] [DecidableEq L₃] [Fintype L₁₂] [Fintype L₂₃]
    (ε₁ : Matrix Z (R₁ × R₂₃) ℂ) (ε₂₃ : Matrix R₂₃ (R₂ × R₃) ℂ) (ε' : Matrix Z (R₁₂ × R₃) ℂ)
    (ε₁₂ : Matrix R₁₂ (R₁ × R₂) ℂ) (ρ₁ : Matrix R₁ L₁ ℂ) (ρ₂ : Matrix R₂ L₂ ℂ) (ρ₃ : Matrix R₃ L₃ ℂ)
    (U₂₃ : Matrix (L₂ × L₃) L₂₃ ℂ) (U₁ : Matrix (L₁ × L₂₃) L ℂ) (U₁₂ : Matrix (L₁ × L₂) L₁₂ ℂ)
    (U' : Matrix (L₁₂ × L₃) L ℂ)
    (hε : ε₁ * ((1 : Matrix R₁ R₁ ℂ) ⊗ₖ ε₂₃) =
      (ε' * (ε₁₂ ⊗ₖ (1 : Matrix R₃ R₃ ℂ))).submatrix id (Equiv.prodAssoc R₁ R₂ R₃).symm)
    (hU : ((1 : Matrix L₁ L₁ ℂ) ⊗ₖ U₂₃) * U₁ =
      ((U₁₂ ⊗ₖ (1 : Matrix L₃ L₃ ℂ)) * U').submatrix (Equiv.prodAssoc L₁ L₂ L₃).symm id) :
    ε₁ * ((ρ₁ ⊗ₖ (ε₂₃ * ((ρ₂ ⊗ₖ ρ₃) * U₂₃))) * U₁) = ε' * (((ε₁₂ * ((ρ₁ ⊗ₖ ρ₂) * U₁₂)) ⊗ₖ ρ₃) * U') := by
  have s1 : ρ₁ ⊗ₖ (ε₂₃ * ((ρ₂ ⊗ₖ ρ₃) * U₂₃)) =
      ((1 : Matrix R₁ R₁ ℂ) ⊗ₖ ε₂₃) * (ρ₁ ⊗ₖ (ρ₂ ⊗ₖ ρ₃)) * ((1 : Matrix L₁ L₁ ℂ) ⊗ₖ U₂₃) := by
    rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one, Matrix.mul_assoc]
  have s2 : (ε₁₂ * ((ρ₁ ⊗ₖ ρ₂) * U₁₂)) ⊗ₖ ρ₃ =
      (ε₁₂ ⊗ₖ (1 : Matrix R₃ R₃ ℂ)) * ((ρ₁ ⊗ₖ ρ₂) ⊗ₖ ρ₃) * (U₁₂ ⊗ₖ (1 : Matrix L₃ L₃ ℂ)) := by
    rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one, Matrix.mul_assoc]
  rw [s1, s2]
  calc ε₁ * (((1 : Matrix R₁ R₁ ℂ) ⊗ₖ ε₂₃) * (ρ₁ ⊗ₖ (ρ₂ ⊗ₖ ρ₃)) * ((1 : Matrix L₁ L₁ ℂ) ⊗ₖ U₂₃) * U₁)
      = (ε₁ * ((1 : Matrix R₁ R₁ ℂ) ⊗ₖ ε₂₃)) * (ρ₁ ⊗ₖ (ρ₂ ⊗ₖ ρ₃)) * (((1 : Matrix L₁ L₁ ℂ) ⊗ₖ U₂₃) * U₁) := by
        simp only [Matrix.mul_assoc]
    _ = (ε' * (ε₁₂ ⊗ₖ (1 : Matrix R₃ R₃ ℂ))) * ((ρ₁ ⊗ₖ ρ₂) ⊗ₖ ρ₃) * ((U₁₂ ⊗ₖ (1 : Matrix L₃ L₃ ℂ)) * U') := by
        rw [hε, hU, kron_kron_assoc' ρ₁ ρ₂ ρ₃, Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv,
          Matrix.submatrix_id_id]
    _ = _ := by simp only [Matrix.mul_assoc]

/-- **The concatenation is associative**, for concatenations onto any strings. -/
theorem strConcatTo_assoc' (S S' S'' U' W V : List Bool) (h₁ : S' ++ S'' = U') (h₂ : S ++ U' = V)
    (h₃ : S ++ S' = W) (h₄ : W ++ S'' = V) :
    strConcatTo (shoreKindCharts M) sort S U' V h₂ *
        ((1 : Matrix (G × strType q S) (G × strType q S) ℂ) ⊗ₖ strConcatTo (shoreKindCharts M) sort S' S'' U' h₁) =
      (strConcatTo (shoreKindCharts M) sort W S'' V h₄ *
          (strConcatTo (shoreKindCharts M) sort S S' W h₃ ⊗ₖ (1 : Matrix (G × strType q S'') (G × strType q S'') ℂ))).submatrix
        id (Equiv.prodAssoc (G × strType q S) (G × strType q S') (G × strType q S'')).symm := by
  subst h₁ h₃
  exact strConcat_assoc (shoreKindCharts M) sort S S' S'' V h₂ h₄

end SymPlGH.Paper.Section15Steps
