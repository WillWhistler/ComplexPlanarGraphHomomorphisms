module

public import SymPlGH.Evaluation.Structural.CodeAlphabet
public import SymPlGH.Evaluation.Structural.Transport

/-!
# The code projection passes the strand

By Lemma 17.6 and Theorem 17.5, with
`c_(C,V) = (R ⊗ I)(I ⊗ R)` on `C ⊗ V`, `C = V V`, `c_(C,V) (P_K ⊗ 1) c_(C,V)* = 1 ⊗ P_K`, and
mirrored. This is the range lemma (Lemma 13.3) with `A = B = C` and `X = V`. The anchors are `ω` and
`η`, and `P_K ω = ω`. The anchors are proved here from the Hadamard rows of the core
(`crossing_cup`, `crossing_unit`, `cable_cup`, `cable_unit`); the finite type of the two closed compressions is the
hypothesis of the transport of ranges.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Structural

open SymPlGH.Decision.Spaces Word OrderedCoordinateMatrix SymPlGH.Evaluation.Ordinary
open SymPlGH.Evaluation.Parity SymPlGH.Evaluation.Frames Matrix
open scoped Matrix Kronecker

variable {n : ℕ} (D : TriangleData n) (PK : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ)

/-- The COPY cup `ω = vec I` on the pair. -/
def cupVec : Fin n × Fin n → ℂ := fun p => if p.1 = p.2 then 1 else 0

/-- The crossing `c_(C,V)` of the pair over the strand. -/
abbrev pairCross : Matrix (Fin n × (Fin n × Fin n)) ((Fin n × Fin n) × Fin n) ℂ :=
  crossing (codeAlphabet D PK) (codeCross D PK) pair strand

/-- The crossing `c_(V,C)` of the strand over the pair. -/
abbrev strandCross : Matrix ((Fin n × Fin n) × Fin n) (Fin n × (Fin n × Fin n)) ℂ :=
  cable (codeAlphabet D PK) n (fun ℓ' => codeCross D PK () ℓ') pair

/-- Entrywise formula for the pair crossing through the four-cycles. -/
theorem pairCross_apply (y a₁ a₂ b₁ b₂ y₀ : Fin n) :
    pairCross D PK (y, (a₁, a₂)) ((b₁, b₂), y₀) =
      ∑ y'', fourCycle D (y, a₁) (b₁, y'') * fourCycle D (y'', a₂) (b₂, y₀) := rfl

/-- Entrywise formula for the strand crossing through the four-cycles. -/
theorem strandCross_apply (a₁ a₂ e' e b₁ b₂ : Fin n) :
    strandCross D PK ((a₁, a₂), e') (e, (b₁, b₂)) =
      ∑ e₁, fourCycle D (a₁, e₁) (e, b₁) * fourCycle D (a₂, e') (e₁, b₂) := rfl

/-- Lemma 17.3, cabled: the pair crossing passes the cup, `c_(C,V)(ω ⊗ x) = x ⊗ ω`. -/
theorem crossing_cup (x : Fin n → ℂ) :
    pairCross D PK *ᵥ tensorVec cupVec x = tensorVec x cupVec := by
  funext ⟨y, a₁, a₂⟩
  simp only [mulVec, dotProduct, Fintype.sum_prod_type, pairCross_apply, tensorVec, cupVec]
  have step : ∀ b y₀ : Fin n, (∑ y'', fourCycle D (y, a₁) (b, y'') * fourCycle D (y'', a₂) (b, y₀)) =
      if a₁ = a₂ then fourCycle D (y, a₁) (b, y₀) else 0 := fun b y₀ =>
    fourCycle_copy_left D y a₁ a₂ b y₀
  calc ∑ b₁, ∑ b₂, ∑ y₀, (∑ y'', fourCycle D (y, a₁) (b₁, y'') * fourCycle D (y'', a₂) (b₂, y₀)) *
          ((if b₁ = b₂ then 1 else 0) * x y₀)
      = ∑ b, ∑ y₀, (∑ y'', fourCycle D (y, a₁) (b, y'') * fourCycle D (y'', a₂) (b, y₀)) * x y₀ := by
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [Finset.sum_eq_single b]
        · simp
        · intro c _ hc; simp [Ne.symm hc]
        · simp
    _ = ∑ y₀, (if a₁ = a₂ then ∑ b, fourCycle D (y, a₁) (b, y₀) else 0) * x y₀ := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun y₀ _ => ?_
        simp_rw [step]
        split_ifs <;> simp [Finset.sum_mul]
    _ = x y * (if a₁ = a₂ then 1 else 0) := by
        simp_rw [fourCycle_unit_left D]
        split_ifs with h
        · rw [Finset.sum_eq_single y]
          · simp
          · intro b _ hb; simp [Ne.symm hb]
          · simp
        · simp

/-- Lemma 17.3 twice: `c_(C,V)(z ⊗ η) = η ⊗ z`. -/
theorem crossing_unit (z : Fin n × Fin n → ℂ) :
    pairCross D PK *ᵥ tensorVec z (eta (Fin n)) = tensorVec (eta (Fin n)) z := by
  funext ⟨y, a₁, a₂⟩
  simp only [mulVec, dotProduct, Fintype.sum_prod_type, pairCross_apply, tensorVec, eta, mul_one,
    one_mul]
  have inner : ∀ b₁ b₂ : Fin n, (∑ y₀, ∑ y'', fourCycle D (y, a₁) (b₁, y'') *
      fourCycle D (y'', a₂) (b₂, y₀)) = if a₁ = b₁ ∧ a₂ = b₂ then 1 else 0 := by
    intro b₁ b₂
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum, fourCycle_unit_right D]
    by_cases h2 : a₂ = b₂
    · simp only [h2, ite_true, mul_one, and_true]
      exact fourCycle_unit_right D y a₁ b₁
    · simp [h2]
  calc ∑ b₁, ∑ b₂, ∑ y₀, (∑ y'', fourCycle D (y, a₁) (b₁, y'') * fourCycle D (y'', a₂) (b₂, y₀)) *
          z (b₁, b₂)
      = ∑ b₁, ∑ b₂, (if a₁ = b₁ ∧ a₂ = b₂ then 1 else 0) * z (b₁, b₂) := by
        refine Finset.sum_congr rfl fun b₁ _ => Finset.sum_congr rfl fun b₂ _ => ?_
        rw [← inner, Finset.sum_mul]
    _ = z (a₁, a₂) := by
        rw [Finset.sum_eq_single a₁]
        · rw [Finset.sum_eq_single a₂] <;> simp_all [eq_comm]
        · intro b _ hb; simp [Ne.symm hb]
        · simp

/-- Lemma 17.3, cabled, mirror: the strand crossing passes the cup, `c_(V,C)(x ⊗ ω) = ω ⊗ x`. -/
theorem cable_cup (x : Fin n → ℂ) :
    strandCross D PK *ᵥ tensorVec x cupVec = tensorVec cupVec x := by
  funext ⟨⟨a₁, a₂⟩, e'⟩
  simp only [mulVec, dotProduct, Fintype.sum_prod_type, strandCross_apply, tensorVec, cupVec]
  calc ∑ e, ∑ b₁, ∑ b₂, (∑ e₁, fourCycle D (a₁, e₁) (e, b₁) * fourCycle D (a₂, e') (e₁, b₂)) *
          (x e * if b₁ = b₂ then 1 else 0)
      = ∑ e, ∑ b, (∑ e₁, fourCycle D (a₁, e₁) (e, b) * fourCycle D (a₂, e') (e₁, b)) * x e := by
        refine Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun b _ => ?_
        rw [Finset.sum_eq_single b]
        · simp
        · intro c _ hc; simp [Ne.symm hc]
        · simp
    _ = ∑ e, (if a₁ = a₂ then ∑ b, fourCycle D (a₁, e') (e, b) else 0) * x e := by
        refine Finset.sum_congr rfl fun e _ => ?_
        simp_rw [fourCycle_copy_right D]
        split_ifs <;> simp [Finset.sum_mul]
    _ = (if a₁ = a₂ then 1 else 0) * x e' := by
        simp_rw [fourCycle_unit_right D]
        split_ifs with h
        · rw [Finset.sum_eq_single e']
          · simp
          · intro b _ hb; simp [Ne.symm hb]
          · simp
        · simp

/-- Lemma 17.3 twice, mirror: `c_(V,C)(η ⊗ z) = z ⊗ η`. -/
theorem cable_unit (z : Fin n × Fin n → ℂ) :
    strandCross D PK *ᵥ tensorVec (eta (Fin n)) z = tensorVec z (eta (Fin n)) := by
  funext ⟨⟨a₁, a₂⟩, e'⟩
  simp only [mulVec, dotProduct, Fintype.sum_prod_type, strandCross_apply, tensorVec, eta, mul_one,
    one_mul]
  have inner : ∀ b₁ b₂ : Fin n, (∑ e, ∑ e₁, fourCycle D (a₁, e₁) (e, b₁) *
      fourCycle D (a₂, e') (e₁, b₂)) = if a₁ = b₁ ∧ a₂ = b₂ then 1 else 0 := by
    intro b₁ b₂
    rw [Finset.sum_comm]
    simp_rw [← Finset.sum_mul, fourCycle_unit_left D]
    by_cases h1 : a₁ = b₁
    · simp only [h1, ite_true, one_mul, true_and]
      exact fourCycle_unit_left D a₂ e' b₂
    · simp [h1]
  calc ∑ e, ∑ b₁, ∑ b₂, (∑ e₁, fourCycle D (a₁, e₁) (e, b₁) * fourCycle D (a₂, e') (e₁, b₂)) *
          z (b₁, b₂)
      = ∑ b₁, ∑ b₂, (if a₁ = b₁ ∧ a₂ = b₂ then 1 else 0) * z (b₁, b₂) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun b₁ _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun b₂ _ => ?_
        rw [← inner, Finset.sum_mul]
    _ = z (a₁, a₂) := by
        rw [Finset.sum_eq_single a₁]
        · rw [Finset.sum_eq_single a₂] <;> simp_all [eq_comm]
        · intro b _ hb; simp [Ne.symm hb]
        · simp

/-- The cup vector is nonzero. -/
theorem cupVec_ne_zero [NeZero n] : (cupVec : Fin n × Fin n → ℂ) ≠ 0 := by
  intro h
  have := congrFun h (0, 0)
  simp [cupVec] at this

/-- The vector `eta` is nonzero. -/
theorem eta_ne_zero [NeZero n] : eta (Fin n) ≠ 0 := by
  intro h
  have := congrFun h 0
  simp [eta] at this

/-- **The code passes the pair crossing** (Lemma 17.6): `c_(C,V)(P_K ⊗ 1) = (1 ⊗ P_K) c_(C,V)`,
for an orthogonal projection `P_K` fixing the cup, when the closed compression has finite
type. -/
theorem code_naturalLeft [NeZero n] (hP : IsOrthProjection PK) (fixP : PK *ᵥ cupVec = cupVec)
    (rays : FinitePowerRays (closeOuter (pairCross D PK * (PK ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ)) *
      (pairCross D PK)ᴴ))) :
    NaturalLeft (codeAlphabet D PK) (codeCross D PK) (X := pair) (X' := pair) PK (.letter ()) := by
  refine (naturalLeft_iff (codeAlphabet D PK) (codeCross D PK) (X := pair) (X' := pair) PK
    (.letter ())).mpr ?_
  exact transport_of_ranges (pairCross D PK)
    (crossing_isometry (codeAlphabet D PK) (codeCross D PK)
      (fun ℓ ℓ' => structuralCross_unitary D ℓ ℓ') pair strand)
    cupVec_ne_zero (crossing_cup D PK) eta_ne_zero (crossing_unit D PK) hP fixP rays

/-- **The code passes the strand crossing** (Lemma 17.6, mirrored):
`(P_K ⊗ 1) c_(V,C) = c_(V,C) (1 ⊗ P_K)`. -/
theorem code_passageNatural [NeZero n] (hP : IsOrthProjection PK) (fixP : PK *ᵥ cupVec = cupVec)
    (rays : FinitePowerRays (closeOuter (mirrorReading (strandCross D PK) *
      (PK ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ)) * (mirrorReading (strandCross D PK))ᴴ))) :
    PassageNatural (codeAlphabet D PK) n (fun ℓ' => codeCross D PK () ℓ') (X := pair) (Y := pair)
      PK := by
  unfold PassageNatural
  exact (transport_of_ranges_mirror (strandCross D PK)
    (cable_unitary (fun ℓ' => structuralCross_unitary D () ℓ') pair)
    cupVec_ne_zero (cable_cup D PK) eta_ne_zero (cable_unit D PK) hP fixP rays).symm

end SymPlGH.Evaluation.Structural
