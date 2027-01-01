module

public import SymPlGH.Evaluation.Symmetric.OpenedCodeComponents
public import SymPlGH.Evaluation.Symmetric.CentralPointsTensor
public import SymPlGH.Evaluation.Frames.Projections
public import SymPlGH.Evaluation.Odd.Overlap.Coordinates.Algebraic

@[expose] public section

attribute [local simp] Function.swap

/-!
# A common scale of the components of a reader from the powers of its code block

See Section 13 (a positive map whose positive powers lie on finitely many rays is zero or a positive multiple of a
projection) and Lemma 17.27 (the readers and their components at the opened points).

Let `Δ : K → K ⊗ K` copy the opened points of the code, `p_i ↦ p_i ⊗ p_i`, and let `R : X → K ⊗ X` be a reader. Its
**code block** is `H = (Δ* ⊗ 1)(1 ⊗ R) : K ⊗ X → K ⊗ X` (`codeBlock`). The point `p_i` inserted beside `X` is carried by
`H` to itself after the component `R_i` of the reader at `p_i` (`pointIns_codeBlock`): the adjoint copy pairs two opened
points to `δ_(ij) p_i` (`tensorPt_adjoint_copy`). So `H` is block diagonal with the components as blocks, every power of
`H` has the powers of the components as blocks, and a relation `H^a = c H^b` between two powers holds for every
component (`pin_pow_of_codeBlock`).

In a palette with finitely many rays, the code block of a ray-realized reader is ray-realized, its powers lie on
finitely many rays (`finitePowerRays_of_rReal`), and two of its powers are proportional, `H^a = c H^b` with `b < a`
(`exists_pow_eq_smul_pow`), with `c` algebraic when the block has algebraic entries. Read at the opened points, each
component then satisfies `R_i^a = c R_i^b`. A positive matrix with such a relation is zero or a positive multiple
`μ P` of a projection with `μ^(a - b) = c` (`eq_smul_of_pow_eq`), so positive components share one scale `s ≠ 0`,
`R_i R_i = s R_i` at every opened point and pair of labels, algebraic when `c` is (`exists_common_scale`,
`GeneratedReading.exists_codeComp_scale`).
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Symmetric

open CategoryTheory MonoidalCategory
open SymPlGH.Decision.Spaces SymPlGH.Decision.Spaces.Word OrderedCoordinateMatrix
open SymPlGH.Evaluation.Ordinary.TypedRecord.CodeLegs
open SymPlGH.Evaluation.Frames (FinitePowerRays powers_rule)
open SymPlGH.Evaluation.Odd.Overlap.ShiftClock (algNum mem_algNum)
open scoped Matrix Kronecker ComplexOrder

universe u v

/-! ## Powers of matrices -/

section Matrices

variable {n : Type} [Fintype n] [DecidableEq n]

/-- When the `a`-th power of a matrix is a multiple of its `b`-th power, `0 < b < a`, every positive power is a multiple
of one of the powers below `a`. -/
theorem pow_eq_smul_pow_lt {A : Matrix n n ℂ} {a b : ℕ} (hba : b < a) (hb : 0 < b) {c : ℂ}
    (h : A ^ a = c • A ^ b) : ∀ k, 0 < k → ∃ r : ℕ, ∃ s : ℂ, 0 < r ∧ r < a ∧ A ^ k = s • A ^ r := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro hk
    by_cases hka : k < a
    · exact ⟨k, 1, hk, hka, (one_smul ℂ _).symm⟩
    · obtain ⟨r, s, hr, hra, hs⟩ := ih (k - a + b) (by omega) (by omega)
      refine ⟨r, c * s, hr, hra, ?_⟩
      have e : A ^ k = A ^ (k - a) * A ^ a := by rw [← pow_add]; congr 1; omega
      rw [e, h, Matrix.mul_smul, ← pow_add, hs, smul_smul]

/-- **A relation between two powers gives finitely many rays of powers.** -/
theorem finitePowerRays_of_pow_eq {A : Matrix n n ℂ} {a b : ℕ} (hba : b < a) (hb : 0 < b) {c : ℂ}
    (h : A ^ a = c • A ^ b) : FinitePowerRays A := by
  unfold FinitePowerRays
  refine (((Finset.range a).finite_toSet.image fun r => projectiveRay ℂ (A ^ r)).union
    (Set.finite_singleton (projectiveRay ℂ (0 : Matrix n n ℂ)))).subset ?_
  rintro _ ⟨j, rfl⟩
  obtain ⟨r, s, -, hra, hs⟩ := pow_eq_smul_pow_lt hba hb h (j + 1) (Nat.succ_pos j)
  dsimp only
  rw [hs]
  by_cases hs0 : s = 0
  · right
    rw [hs0, zero_smul]
    rfl
  · left
    exact ⟨r, Finset.mem_coe.mpr (Finset.mem_range.mpr hra), (projectiveRay_smul_nonzero ℂ s hs0 _).symm⟩

/-- **A positive matrix with a relation between two powers** is zero or a positive multiple `μ P` of a projection, with
`μ^(a - b) = c`; then `A A = μ A`. -/
theorem eq_smul_of_pow_eq {A : Matrix n n ℂ} (hA : A.PosSemidef) {a b : ℕ} (hba : b < a) (hb : 0 < b) {c : ℂ}
    (h : A ^ a = c • A ^ b) :
    A = 0 ∨ ∃ μ : ℝ, 0 < μ ∧ (μ : ℂ) ^ (a - b) = c ∧ A * A = (μ : ℂ) • A := by
  rcases powers_rule hA (finitePowerRays_of_pow_eq hba hb h) with h0 | ⟨μ, hμ, P, hP, hAP⟩
  · exact Or.inl h0
  by_cases hP0 : P = 0
  · left
    rw [hAP, hP0, smul_zero]
  right
  have hμ0 : (μ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hμ.ne'
  have hpow : ∀ k, 0 < k → A ^ k = ((μ : ℂ) ^ k) • P := by
    intro k hk
    induction k with
    | zero => omega
    | succ k ih =>
      rcases Nat.eq_zero_or_pos k with rfl | hk'
      · rw [pow_one, pow_one, hAP]
      · rw [pow_succ, ih hk', hAP, smul_mul_smul_comm, hP.idempotent, ← pow_succ]
  refine ⟨μ, hμ, ?_, ?_⟩
  · have e := h
    rw [hpow a (by omega), hpow b hb, smul_smul] at e
    have e' : (μ : ℂ) ^ a = c * (μ : ℂ) ^ b := smul_left_injective ℂ hP0 e
    rw [pow_sub₀ _ hμ0 hba.le, e', mul_inv_cancel_right₀ (pow_ne_zero _ hμ0)]
  · rw [hAP, smul_mul_smul_comm, hP.idempotent, smul_smul]

/-- **Positive matrices with one relation between two powers share one scale**: `A_i A_i = s A_i` for every `i`, with
`s ≠ 0`, algebraic when the factor of the relation is. -/
theorem exists_common_scale {ι : Type} {κ : ι → Type} [∀ i, Fintype (κ i)] [∀ i, DecidableEq (κ i)]
    (A : ∀ i, Matrix (κ i) (κ i) ℂ) (hA : ∀ i, (A i).PosSemidef) {a b : ℕ} (hba : b < a) (hb : 0 < b) {c : ℂ}
    (h : ∀ i, A i ^ a = c • A i ^ b) :
    ∃ s : ℂ, s ≠ 0 ∧ (∀ i, A i * A i = s • A i) ∧ (IsAlgebraic ℚ c → IsAlgebraic ℚ s) := by
  by_cases hall : ∀ i, A i = 0
  · exact ⟨1, one_ne_zero, fun i => by rw [hall i, Matrix.mul_zero, smul_zero], fun _ => isAlgebraic_one⟩
  · obtain ⟨i₀, hi₀⟩ := not_forall.mp hall
    rcases eq_smul_of_pow_eq (hA i₀) hba hb (h i₀) with h0 | ⟨μ, hμ, hμc, -⟩
    · exact absurd h0 hi₀
    refine ⟨μ, Complex.ofReal_ne_zero.mpr hμ.ne', fun i => ?_, fun hc => ?_⟩
    · rcases eq_smul_of_pow_eq (hA i) hba hb (h i) with h0 | ⟨ν, hν, hνc, hAA⟩
      · rw [h0, Matrix.mul_zero, smul_zero]
      · have e : ν ^ (a - b) = μ ^ (a - b) := by
          have e' : ((ν ^ (a - b) : ℝ) : ℂ) = ((μ ^ (a - b) : ℝ) : ℂ) := by
            push_cast
            rw [hνc, hμc]
          exact_mod_cast e'
        rw [hAA, (pow_left_inj₀ hν.le hμ.le (by omega)).mp e]
    · exact IsAlgebraic.of_pow (Nat.sub_pos_of_lt hba) (hμc ▸ hc)

/-- **Finitely many rays of powers give two proportional powers**, with the factor zero when the lower power
vanishes. -/
theorem exists_pow_eq_smul_pow {A : Matrix n n ℂ} (hA : FinitePowerRays A) :
    ∃ a b : ℕ, b < a ∧ 0 < b ∧ ∃ c : ℂ, A ^ a = c • A ^ b ∧ (A ^ b = 0 → c = 0) := by
  have := hA.to_subtype
  obtain ⟨x, y, hxy, hxy'⟩ := Finite.exists_ne_map_eq_of_infinite
    (fun j : ℕ => (⟨projectiveRay ℂ (A ^ (j + 1)), j, rfl⟩ :
      Set.range fun j : ℕ => projectiveRay ℂ (A ^ (j + 1))))
  have key : ∀ j₁ j₂ : ℕ, j₁ < j₂ → projectiveRay ℂ (A ^ (j₁ + 1)) = projectiveRay ℂ (A ^ (j₂ + 1)) →
      ∃ a b : ℕ, b < a ∧ 0 < b ∧ ∃ c : ℂ, A ^ a = c • A ^ b ∧ (A ^ b = 0 → c = 0) := by
    intro j₁ j₂ hj e
    by_cases h0 : A ^ (j₁ + 1) = 0
    · refine ⟨j₂ + 1, j₁ + 1, by omega, by omega, 0, ?_, fun _ => rfl⟩
      have hm : A ^ (j₂ + 1) ∈ projectiveRay ℂ (A ^ (j₁ + 1)) := by
        rw [e]
        exact Submodule.mem_span_singleton_self _
      rw [h0] at hm ⊢
      rw [zero_smul]
      exact (Submodule.mem_span_singleton.mp hm).elim fun r hr => by rw [← hr, smul_zero]
    · have hm : A ^ (j₂ + 1) ∈ projectiveRay ℂ (A ^ (j₁ + 1)) := by
        rw [e]
        exact Submodule.mem_span_singleton_self _
      obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.mp hm
      exact ⟨j₂ + 1, j₁ + 1, by omega, by omega, r, hr.symm, fun h => absurd h h0⟩
  rcases Nat.lt_or_gt_of_ne hxy with hlt | hlt
  · exact key x y hlt (congrArg Subtype.val hxy')
  · exact key y x hlt (congrArg Subtype.val hxy').symm

omit [DecidableEq n] in
/-- Powers of a matrix with algebraic entries have algebraic entries. -/
theorem pow_apply_mem_algNum [DecidableEq n] {A : Matrix n n ℂ} (hA : ∀ i j, A i j ∈ algNum) :
    ∀ k i j, (A ^ k) i j ∈ algNum
  | 0, i, j => by
    rw [pow_zero, Matrix.one_apply]
    split_ifs
    exacts [one_mem _, zero_mem _]
  | k + 1, i, j => by
    rw [pow_succ, Matrix.mul_apply]
    exact sum_mem fun l _ => mul_mem (pow_apply_mem_algNum hA k i l) (hA l j)

/-- **The factor of two proportional powers of an algebraic matrix is algebraic** when it vanishes with the lower
power. -/
theorem factor_algebraic {A : Matrix n n ℂ} (hA : ∀ i j, A i j ∈ algNum) {a b : ℕ} {c : ℂ}
    (h : A ^ a = c • A ^ b) (h0 : A ^ b = 0 → c = 0) : IsAlgebraic ℚ c := by
  by_cases hb : A ^ b = 0
  · rw [h0 hb]
    exact isAlgebraic_zero
  · obtain ⟨i, j, hij⟩ : ∃ i j, (A ^ b) i j ≠ 0 := by
      by_contra hne
      exact hb (Matrix.ext fun i j => by
        by_contra h'
        exact hne ⟨i, j, h'⟩)
    have e : c = (A ^ a) i j / (A ^ b) i j := by
      rw [h, Matrix.smul_apply, smul_eq_mul, mul_div_cancel_right₀ _ hij]
    rw [e, ← mem_algNum]
    exact div_mem (pow_apply_mem_algNum hA a i j) (pow_apply_mem_algNum hA b i j)

end Matrices

/-! ## Ray-realized powers -/

section Rays

variable {ι : Type} {F : Alphabet (Option ι)}

/-- The iterated composite of a diagram with itself. -/
def diagPow {W : Word (Option ι)} (D : Diagram F.Gen W W) : ℕ → Diagram F.Gen W W
  | 0 => D
  | k + 1 => .comp D (diagPow D k)

/-- The reading of the diagram power `diagPow D k` is the `(k + 1)`-th power of the reading of `D`. -/
theorem read'_diagPow {W : Word (Option ι)} (D : Diagram F.Gen W W) :
    ∀ k, F.read' (diagPow D k) = F.read' D ^ (k + 1)
  | 0 => (pow_one _).symm
  | k + 1 => by
    change F.read' (diagPow D k) * F.read' D = _
    rw [read'_diagPow D k, ← pow_succ]

/-- **A ray-realized endomorphism of a palette with finitely many rays has finitely many rays of powers.** -/
theorem finitePowerRays_of_rReal {W : Word (Option ι)} {N : Mat F.dim W W} (hN : RReal (F := F) N)
    (raw : (projectiveRay ℂ '' Set.range (F.read' : Diagram F.Gen W W → _)).Finite) : FinitePowerRays N := by
  obtain ⟨c, D, rfl⟩ := hN
  unfold FinitePowerRays
  refine (raw.union (Set.finite_singleton (projectiveRay ℂ (0 : Mat F.dim W W)))).subset ?_
  rintro _ ⟨k, rfl⟩
  dsimp only
  rw [smul_pow, ← read'_diagPow]
  by_cases hc : c = 0
  · right
    rw [hc, zero_pow (Nat.succ_ne_zero k), zero_smul]
    rfl
  · left
    exact ⟨F.read' (diagPow D k), ⟨diagPow D k, rfl⟩,
      (projectiveRay_smul_nonzero ℂ _ (pow_ne_zero _ hc) _).symm⟩

end Rays

/-! ## The code block of a reader -/

section Blocks

variable {Q : Type u} [Category.{v} Q] [Preadditive Q] [Linear ℂ Q] [MonoidalCategory Q]
  [MonoidalPreadditive Q] [MonoidalLinear ℂ Q]

/-- The iterated composite of an endomorphism with itself. -/
def compPow {Y : Q} (f : Y ⟶ Y) : ℕ → (Y ⟶ Y)
  | 0 => 𝟙 Y
  | k + 1 => f ≫ compPow f k

/-- The power of a conjugate endomorphism is the conjugate of the power. -/
theorem compPow_conj {Y Y' : Q} (i : Y ≅ Y') (f : Y' ⟶ Y') :
    ∀ k, compPow (i.hom ≫ f ≫ i.inv) k = i.hom ≫ compPow f k ≫ i.inv
  | 0 => by simp [compPow]
  | k + 1 => by
    simp only [compPow, compPow_conj i f k, Category.assoc, Iso.inv_hom_id_assoc]

variable (d : MonoidalDagger Q) {K : Q} {D : ℕ} (O : OpenedPoints d K D)

/-- **The code block of a reader** `R : X → K ⊗ X`: the reader beside the code, followed by the adjoint of the copy
`Δ` of the code. -/
def codeBlock (Δ : K ⟶ K ⊗ K) {X : Q} (R : X ⟶ K ⊗ X) : K ⊗ X ⟶ K ⊗ X :=
  (K ◁ R) ≫ (α_ K K X).inv ≫ (d.adjoint Δ ▷ X)

variable {d}

/-- The opened point `i` inserted beside an object. -/
def OpenedPoints.pointIns {X : Q} (i : Fin D) : X ⟶ K ⊗ X := (λ_ X).inv ≫ (O.pt i ▷ X)

/-- The point insertion at `X`, followed by the adjoint point beside `X` and the left unitor, is
    the identity. -/
theorem OpenedPoints.pointIns_pin {X : Q} (i : Fin D) :
    O.pointIns (X := X) i ≫ (d.adjoint (O.pt i) ▷ X) ≫ (λ_ X).hom = 𝟙 X := by
  rw [OpenedPoints.pointIns, Category.assoc, ← comp_whiskerRight_assoc, O.orth i i, ite_eq_left rfl,
    id_whiskerRight, Category.id_comp, Iso.inv_hom_id]

/-- A reader is the sum over the opened points of its components followed by the points. -/
theorem OpenedPoints.sum_pin_pointIns {X : Q} (R : X ⟶ K ⊗ X) : ∑ u, pin d R (O.pt u) ≫ O.pointIns u = R := by
  simp only [pin, OpenedPoints.pointIns, Category.assoc]
  rw [← Preadditive.comp_sum]
  simp only [Iso.hom_inv_id_assoc, ← comp_whiskerRight]
  rw [← CategoryTheory.sum_whiskerRight, O.complete, id_whiskerRight, Category.comp_id]

variable (Δ : K ⟶ K ⊗ K) (hΔ : ∀ i, O.pt i ≫ Δ = OpenedPoints.tensorPt (O.pt i) (O.pt i))
include hΔ

/-- **The adjoint copy pairs two opened points**: `Δ* (p_i ⊗ p_j) = δ_(ij) p_i`. -/
theorem tensorPt_adjoint_copy (i j : Fin D) :
    OpenedPoints.tensorPt (O.pt i) (O.pt j) ≫ d.adjoint Δ = if i = j then O.pt i else 0 := by
  have hw : ∀ w, OpenedPoints.tensorPt (O.pt i) (O.pt j) ≫ d.adjoint Δ ≫ d.adjoint (O.pt w) =
      if w = i ∧ w = j then 𝟙 _ else 0 := by
    intro w
    rw [← d.adjoint_comp, hΔ w, OpenedPoints.tensorPt_comp_adjoint, O.orth w i, O.orth w j]
    by_cases hi : w = i
    · by_cases hj : w = j
      · rw [ite_eq_left hi, ite_eq_left hj, ite_eq_left ⟨hi, hj⟩, tensorHom_id, id_whiskerRight, Category.id_comp,
          Iso.inv_hom_id]
      · rw [ite_eq_right hj, ite_eq_right (fun h : w = i ∧ w = j => hj h.2), MonoidalPreadditive.tensor_zero,
          Limits.zero_comp, Limits.comp_zero]
    · rw [ite_eq_right hi, ite_eq_right (fun h : w = i ∧ w = j => hi h.1), MonoidalPreadditive.zero_tensor,
        Limits.zero_comp, Limits.comp_zero]
  calc OpenedPoints.tensorPt (O.pt i) (O.pt j) ≫ d.adjoint Δ
      = ∑ w, (OpenedPoints.tensorPt (O.pt i) (O.pt j) ≫ d.adjoint Δ ≫ d.adjoint (O.pt w)) ≫ O.pt w := by
        rw [← Category.comp_id (OpenedPoints.tensorPt (O.pt i) (O.pt j) ≫ d.adjoint Δ), ← O.complete,
          Preadditive.comp_sum]
        simp only [Category.assoc]
    _ = if i = j then O.pt i else 0 := by
        simp only [hw]
        by_cases hij : i = j
        · subst hij
          rw [ite_eq_left rfl, Finset.sum_eq_single i
            (fun w _ hw' => by rw [ite_eq_right (fun h : w = i ∧ w = i => hw' h.1), Limits.zero_comp])
            (fun h => absurd (Finset.mem_univ i) h), ite_eq_left ⟨rfl, rfl⟩, Category.id_comp]
        · rw [ite_eq_right hij]
          exact Finset.sum_eq_zero fun w _ => by
            rw [ite_eq_right (fun h : w = i ∧ w = j => hij (h.1.symm.trans h.2)), Limits.zero_comp]

/-- **An inserted opened point passes the code block as the component of the reader at the point.** -/
theorem pointIns_codeBlock {X : Q} (R : X ⟶ K ⊗ X) (i : Fin D) :
    O.pointIns i ≫ codeBlock d Δ R = pin d R (O.pt i) ≫ O.pointIns i := by
  have h1 : O.pointIns i ≫ (K ◁ R) = R ≫ (λ_ (K ⊗ X)).inv ≫ (O.pt i ▷ (K ⊗ X)) := by
    rw [OpenedPoints.pointIns, Category.assoc, ← whisker_exchange, leftUnitor_inv_naturality_assoc]
  have hcoh : ∀ u, O.pointIns u ≫ (λ_ (K ⊗ X)).inv ≫ (O.pt i ▷ (K ⊗ X)) ≫ (α_ K K X).inv =
      (λ_ X).inv ≫ (OpenedPoints.tensorPt (O.pt i) (O.pt u) ▷ X) := by
    intro u
    rw [OpenedPoints.pointIns, OpenedPoints.tensorPt, tensorHom_def']
    monoidal
  have hterm : ∀ u, pin d R (O.pt u) ≫ O.pointIns u ≫ (λ_ (K ⊗ X)).inv ≫ (O.pt i ▷ (K ⊗ X)) ≫
      (α_ K K X).inv ≫ (d.adjoint Δ ▷ X) = if i = u then pin d R (O.pt i) ≫ O.pointIns i else 0 := by
    intro u
    calc pin d R (O.pt u) ≫ O.pointIns u ≫ (λ_ (K ⊗ X)).inv ≫ (O.pt i ▷ (K ⊗ X)) ≫ (α_ K K X).inv ≫
          (d.adjoint Δ ▷ X)
        = pin d R (O.pt u) ≫ (O.pointIns u ≫ (λ_ (K ⊗ X)).inv ≫ (O.pt i ▷ (K ⊗ X)) ≫ (α_ K K X).inv) ≫
          (d.adjoint Δ ▷ X) := by simp only [Category.assoc]
      _ = pin d R (O.pt u) ≫ (λ_ X).inv ≫
          ((OpenedPoints.tensorPt (O.pt i) (O.pt u) ≫ d.adjoint Δ) ▷ X) := by
          rw [hcoh u, comp_whiskerRight]
          simp only [Category.assoc]
      _ = if i = u then pin d R (O.pt i) ≫ O.pointIns i else 0 := by
          rw [tensorPt_adjoint_copy O Δ hΔ i u]
          by_cases hiu : i = u
          · subst hiu
            rw [ite_eq_left rfl, ite_eq_left rfl]
            rfl
          · rw [ite_eq_right hiu, ite_eq_right hiu, MonoidalPreadditive.zero_whiskerRight, Limits.comp_zero,
              Limits.comp_zero]
  rw [codeBlock, ← Category.assoc, h1]
  conv_lhs => rw [← O.sum_pin_pointIns R]
  simp only [Preadditive.sum_comp, Category.assoc, hterm]
  rw [Finset.sum_ite_eq, ite_eq_left (Finset.mem_univ i)]

/-- The point insertion followed by the `k`-th power of the code block is the `k`-th power of the
    pinned block followed by the point insertion. -/
theorem pointIns_codeBlock_pow {X : Q} (R : X ⟶ K ⊗ X) (i : Fin D) :
    ∀ k, O.pointIns i ≫ compPow (codeBlock d Δ R) k = compPow (pin d R (O.pt i)) k ≫ O.pointIns i
  | 0 => by simp [compPow]
  | k + 1 => by
    rw [compPow, compPow, ← Category.assoc, pointIns_codeBlock O Δ hΔ R i, Category.assoc,
      pointIns_codeBlock_pow R i k, Category.assoc]

/-- **A relation between two powers of the code block holds for every component of the reader.** -/
theorem pin_pow_of_codeBlock {X : Q} (R : X ⟶ K ⊗ X) {a b : ℕ} {c : ℂ}
    (h : compPow (codeBlock d Δ R) a = c • compPow (codeBlock d Δ R) b) (i : Fin D) :
    compPow (pin d R (O.pt i)) a = c • compPow (pin d R (O.pt i)) b := by
  have e : ∀ k, compPow (pin d R (O.pt i)) k =
      O.pointIns i ≫ compPow (codeBlock d Δ R) k ≫ (d.adjoint (O.pt i) ▷ X) ≫ (λ_ X).hom := by
    intro k
    rw [← Category.assoc, pointIns_codeBlock_pow O Δ hΔ R i k, Category.assoc, O.pointIns_pin i, Category.comp_id]
  rw [e a, e b, h, Linear.smul_comp, Linear.comp_smul]

end Blocks

/-! ## The components of a reader at the opened points -/

namespace GeneratedReading

variable {Q : Type u} [Category.{v} Q] [Preadditive Q] [Linear ℂ Q] [MonoidalCategory Q]
  [MonoidalPreadditive Q] [MonoidalLinear ℂ Q] [∀ X Y : Q, FiniteDimensional ℂ (X ⟶ Y)]

variable {d : MonoidalDagger Q} {Lab : Type} [Fintype Lab] [DecidableEq Lab] (P : PointedLabels d Lab)
  {ι : Type} {F : Alphabet (Option ι)} (R : GeneratedReading d F) {D : ℕ}
  (O : OpenedPoints d (R.w (.letter none)) D)

/-- The powers of a generated endomorphism. -/
def spanPow {W : Word (Option ι)} (h : F.homSpan W W) : ℕ → F.homSpan W W
  | 0 => ⟨1, F.one_mem W⟩
  | k + 1 => ⟨(spanPow h k).1 * h.1, F.comp_mem h.2 (spanPow h k).2⟩

/-- The value of a power in the Hom span is the matrix power. -/
theorem spanPow_val {W : Word (Option ι)} (h : F.homSpan W W) : ∀ k, (spanPow h k).1 = h.1 ^ k
  | 0 => (pow_zero _).symm
  | k + 1 => by
    change (spanPow h k).1 * h.1 = _
    rw [spanPow_val h k, pow_succ]

/-- The realisation of a power in the Hom span is the power of the realisation. -/
theorem G_spanPow {W : Word (Option ι)} (h : F.homSpan W W) : ∀ k, R.G (spanPow h k) = compPow (R.G h) k
  | 0 => R.G_one W
  | k + 1 => by
    change R.G ⟨(spanPow h k).1 * h.1, F.comp_mem h.2 (spanPow h k).2⟩ = _
    rw [R.G_comp h (spanPow h k), G_spanPow h k]
    rfl

/-- The fibre matrix of a power of an endomorphism is the power of its fibre matrix. -/
theorem fibreMor_compPow {W : Word (Option ι)} (f : R.w W ⟶ R.w W) (a c : Lab) :
    ∀ k, R.fibreMor P (compPow f k) a c = R.fibreMor P f a c ^ k
  | 0 => R.fibreMor_id P W a c
  | k + 1 => by
    rw [compPow, R.fibreMor_comp, fibreMor_compPow f a c k, pow_succ]

variable {y : ι} (copy : F.homSpan (.letter none) (.tensor (.letter none) (.letter none)))
  (rd : F.homSpan (.letter (some y)) (.tensor (.letter none) (.letter (some y))))

/-- The composite of two generated maps. -/
def spanComp {X Y Z : Word (Option ι)} (f : F.homSpan X Y) (g : F.homSpan Y Z) : F.homSpan X Z :=
  ⟨g.1 * f.1, F.comp_mem f.2 g.2⟩

/-- The tensor product of two generated maps. -/
def spanTensor {X X' Y Y' : Word (Option ι)} (f : F.homSpan X X') (g : F.homSpan Y Y') :
    F.homSpan (.tensor X Y) (.tensor X' Y') :=
  ⟨f.1 ⊗ₖ g.1, F.tensor_mem f.2 g.2⟩

/-- The adjoint of a generated map. -/
def spanAdj {X Y : Word (Option ι)} (f : F.homSpan X Y) : F.homSpan Y X := ⟨f.1ᴴ, F.adjoint_mem f.2⟩

/-- The identity as a generated map. -/
def spanOne (X : Word (Option ι)) : F.homSpan X X := ⟨1, F.one_mem X⟩

/-- The associator as a generated map. -/
def spanAssoc (X Y Z : Word (Option ι)) : F.homSpan (.tensor (.tensor X Y) Z) (.tensor X (.tensor Y Z)) :=
  ⟨ofEquiv (Equiv.prodAssoc (Index F.dim X) (Index F.dim Y) (Index F.dim Z)), F.read_mem (.assoc X Y Z)⟩

/-- The realisation of a composite in the Hom span is the composite of the realisations. -/
theorem G_spanComp {X Y Z : Word (Option ι)} (f : F.homSpan X Y) (g : F.homSpan Y Z) :
    R.G (spanComp f g) = R.G f ≫ R.G g := R.G_comp f g

/-- The realisation of a tensor in the Hom span is the tensor of the realisations up to the
    comparisons. -/
theorem G_spanTensor {X X' Y Y' : Word (Option ι)} (f : F.homSpan X X') (g : F.homSpan Y Y') :
    R.G (spanTensor f g) = (R.e X Y).hom ≫ (R.G f ⊗ₘ R.G g) ≫ (R.e X' Y').inv := R.G_tensor f g

/-- The realisation of an adjoint in the Hom span is the adjoint of the realisation. -/
theorem G_spanAdj {X Y : Word (Option ι)} (f : F.homSpan X Y) : R.G (spanAdj f) = d.adjoint (R.G f) :=
  R.G_adjoint f

/-- The realisation of the identity in the Hom span is the identity. -/
theorem G_spanOne (X : Word (Option ι)) : R.G (spanOne X) = 𝟙 _ := R.G_one X

/-- The realisation of the associator in the Hom span is the associator through the comparisons. -/
theorem G_spanAssoc (X Y Z : Word (Option ι)) :
    R.G (spanAssoc X Y Z) = (R.e (.tensor X Y) Z).hom ≫ ((R.e X Y).hom ▷ R.w Z) ≫ (α_ (R.w X) (R.w Y) (R.w Z)).hom ≫
      (R.w X ◁ (R.e Y Z).inv) ≫ (R.e X (.tensor Y Z)).inv := R.G_assoc X Y Z

/-- **The code block of a reader in the palette**: `(Δ* ⊗ 1) α⁻¹ (1 ⊗ R)`. -/
def codeBlockH : F.homSpan (.tensor (.letter none) (.letter (some y))) (.tensor (.letter none) (.letter (some y))) :=
  spanComp (spanComp (spanTensor (spanOne (.letter none)) rd) (spanAdj (spanAssoc _ _ _)))
    (spanTensor (spanAdj copy) (spanOne (.letter (some y))))

/-- The code blocks are real. -/
theorem codeBlockH_rReal (hcopy : RReal (F := F) copy.1) (hrd : RReal (F := F) rd.1) :
    RReal (F := F) (codeBlockH copy rd).1 :=
  RReal.comp (RReal.comp (RReal.kron (RReal.one _) hrd) (RReal.adj (RReal.of_diagram (.assoc _ _ _))))
    (RReal.kron (RReal.adj hcopy) (RReal.one _))

variable {R} in
/-- **The reading of the code block** is the code block of the read reader for the read copy. -/
theorem G_codeBlockH :
    R.G (codeBlockH copy rd) = (R.e (.letter none) (.letter (some y))).hom ≫
      codeBlock d (R.G copy ≫ (R.e (.letter none) (.letter none)).hom)
        (R.G rd ≫ (R.e (.letter none) (.letter (some y))).hom) ≫
      (R.e (.letter none) (.letter (some y))).inv := by
  rw [codeBlockH, G_spanComp, G_spanComp, G_spanTensor, G_spanTensor, G_spanAdj, G_spanAdj, G_spanAssoc,
    G_spanOne, G_spanOne]
  simp only [d.adjoint_comp, d.adjoint_whiskerLeft, d.adjoint_whiskerRight, d.adjoint_associator, R.e_unitary,
    R.adjoint_e_inv, codeBlock, Category.assoc, Iso.inv_hom_id_assoc, id_tensorHom, tensorHom_id,
    MonoidalCategory.whiskerLeft_comp, comp_whiskerRight]

variable (hcopyLit : ∀ i, O.pt i ≫ R.G copy =
  (λ_ (𝟙_ Q)).inv ≫ (O.pt i ⊗ₘ O.pt i) ≫ (R.e (.letter none) (.letter none)).inv)
include hcopyLit

/-- **A relation between two powers of the code block in the palette holds for the reader pinned at every opened
point**, when the copy is literal at the opened points. -/
theorem pinned_pow_of_codeBlockH {a b : ℕ} {c : ℂ}
    (h : (codeBlockH copy rd).1 ^ a = c • (codeBlockH copy rd).1 ^ b) (t : Fin D) :
    compPow (R.pinned O rd t) a = c • compPow (R.pinned O rd t) b := by
  have hs : spanPow (codeBlockH copy rd) a = c • spanPow (codeBlockH copy rd) b :=
    Subtype.ext (by rw [Submodule.coe_smul, spanPow_val, spanPow_val, h])
  have hG := congrArg R.G hs
  rw [R.G_smul, G_spanPow, G_spanPow, G_codeBlockH, compPow_conj, compPow_conj] at hG
  have hB := congrArg (fun f => (R.e (.letter none) (.letter (some y))).inv ≫ f ≫
    (R.e (.letter none) (.letter (some y))).hom) hG
  simp only [Category.assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id, Linear.comp_smul,
    Linear.smul_comp] at hB
  have hΔ : ∀ j, O.pt j ≫ (R.G copy ≫ (R.e (.letter none) (.letter none)).hom) =
      OpenedPoints.tensorPt (O.pt j) (O.pt j) := by
    intro j
    rw [← Category.assoc, hcopyLit j, Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id]
    rfl
  rw [pinned_eq_pin d R O rd t]
  exact pin_pow_of_codeBlock O _ hΔ _ hB t

attribute [local instance] Ordinary.LabelledSuperFibre.idxFintype Ordinary.LabelledSuperFibre.idxDecEq

variable {line neutral evenSort : Option ι → Prop} {reader : ∀ W : Word (Option ι), Set (Mat F.dim W W)}
  (PP : Ordinary.PlainPalette (R.regularFibre P) line neutral evenSort reader)

/-- **The positive components of a reader share one scale** (Section 13 and Lemma 17.27): when the copy is literal
at the opened points, the code block of the reader has finitely many rays of powers with algebraic entries, and the
components are positive, there is one algebraic `s ≠ 0` with `R_t R_t = s R_t` at every opened point and pair of
labels. -/
theorem exists_codeComp_scale (hfin : FinitePowerRays (codeBlockH copy rd).1)
    (halg : ∀ i j, (codeBlockH copy rd).1 i j ∈ algNum)
    (hpsd : ∀ t a c, (codeCompOf (R.openedCodeFibre P O PP) rd a c t).PosSemidef) :
    ∃ s : ℂ, s ≠ 0 ∧ IsAlgebraic ℚ s ∧ ∀ t a c,
      codeCompOf (R.openedCodeFibre P O PP) rd a c t * codeCompOf (R.openedCodeFibre P O PP) rd a c t =
        s • codeCompOf (R.openedCodeFibre P O PP) rd a c t := by
  obtain ⟨a, b, hba, hb, c, h, h0⟩ := exists_pow_eq_smul_pow hfin
  have key : ∀ t a' c', R.fibreMor P (R.pinned O rd t) a' c' ^ a = c • R.fibreMor P (R.pinned O rd t) a' c' ^ b :=
    fun t a' c' => by
      rw [← fibreMor_compPow, ← fibreMor_compPow, pinned_pow_of_codeBlockH R O copy rd hcopyLit h t,
        R.fibreMor_smul]
  obtain ⟨s, hs0, hs, hsalg⟩ := exists_common_scale
    (fun x : Fin D × Lab × Lab => codeCompOf (R.openedCodeFibre P O PP) rd x.2.1 x.2.2 x.1)
    (fun x => hpsd x.1 x.2.1 x.2.2) hba hb (fun x => by
      rw [codeCompOf_openedCodeFibre]
      exact key x.1 x.2.1 x.2.2)
  exact ⟨s, hs0, hsalg (factor_algebraic halg h h0), fun t a' c' => hs (t, a', c')⟩

end GeneratedReading

end SymPlGH.Evaluation.Symmetric
