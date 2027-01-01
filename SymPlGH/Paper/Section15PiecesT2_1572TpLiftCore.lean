module

public import SymPlGH.Paper.Section15PiecesT2_1572ActPass
public import SymPlGH.Paper.Section15PiecesT3_1572
public import SymPlGH.Paper.Section15PrintedFamilyPartialTrace

/-!
# The transport through one piece as a closure: the matrix identities

For a passage `c : 𝒩 ⊗ S → S ⊗ 𝒩` and an operator `Ξ` from `(𝒩 ⊗ S) ⊗ X̲` to `(𝒩 ⊗ S) ⊗ X̲′`, the closure from the left
`closeLeftBeside c Ξ` is the partial trace over `S` of `(c ⊗ 1) Ξ (c^* ⊗ 1)` ((15.tpt)).

* `besideTrace`: the partial trace over the first factor `S` of an operator on `(S ⊗ 𝒩) ⊗ X̲`;
  `besideTrace_mul_oneKron`, `besideTrace_oneKron_mul`: operators beside `S` leave the trace;
  `closeLeftBeside_mul_after`, `closeLeftBeside_after_mul`: **operators placed after `S` pass the closure**.
* `cupBesideNum`: the cup of `S` beside `𝒩` and `X̲`, the pairing of the two copies of `S` by an involution;
  `tpCup`: the closure by the cup and the cap of an operator carried past the first copy of `S`, the closure
  `(ev ⊗ 1)(1 ⊗ Ψ)(cup ⊗ 1)` of the paper.
* `cupPass_conj_mate`: **the passage through the dual wire is the conjugate passage** (the cup passes `𝒩`);
  `tpCup_eq_closeLeftBeside`: **the two closures agree**.

Paper: Lemma 15.75 (T2a), the proof, *the transport through one piece*, (15.tpt); Lemma 15.76.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH.Evaluation.Odd.Record
open scoped Matrix Kronecker

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

section Trace

variable {N S X X' X₀ : Type} [Fintype N] [DecidableEq N] [Fintype S] [DecidableEq S] [Fintype X] [DecidableEq X]
  [Fintype X'] [DecidableEq X'] [Fintype X₀] [DecidableEq X₀] {N' N₀ : Type} [Fintype N'] [DecidableEq N']
  [Fintype N₀] [DecidableEq N₀]

theorem sum3_ite_first {α β γ M : Type} [Fintype α] [DecidableEq α] [Fintype β] [Fintype γ] [AddCommMonoid M]
    (s : α) (f : α → β → γ → M) : ∑ a, ∑ b, ∑ c, (if a = s then f a b c else 0) = ∑ b, ∑ c, f s b c := by
  rw [Finset.sum_eq_single s (fun a _ h => by simp [h]) (by simp)]
  simp

theorem sum3_ite_first' {α β γ M : Type} [Fintype α] [DecidableEq α] [Fintype β] [Fintype γ] [AddCommMonoid M]
    (s : α) (f : α → β → γ → M) : ∑ a, ∑ b, ∑ c, (if s = a then f a b c else 0) = ∑ b, ∑ c, f s b c := by
  rw [Finset.sum_eq_single s (fun a _ h => by simp [Ne.symm h]) (by simp)]
  simp

theorem sum2_ite_comp {α β M : Type} [Fintype α] [DecidableEq α] [Fintype β] [AddCommMonoid M]
    (σ : β → α) (f : α → β → M) : ∑ a, ∑ b, (if a = σ b then f a b else 0) = ∑ b, f (σ b) b := by
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun b _ => by simp

theorem tpSum5_reorder {α β γ M : Type} [Fintype α] [Fintype β] [Fintype γ] [AddCommMonoid M]
    (f : α → α → γ → β → β → M) :
    ∑ s, ∑ s', ∑ y, ∑ b, ∑ b', f s s' y b b' = ∑ y, ∑ b, ∑ s, ∑ b', ∑ s', f s s' y b b' := by
  rw [actPass_sum3_rot (fun s s' y => ∑ b, ∑ b', f s s' y b b')]
  refine Finset.sum_congr rfl fun y _ => ?_
  calc ∑ s, ∑ s', ∑ b, ∑ b', f s s' y b b' = ∑ s, ∑ b, ∑ s', ∑ b', f s s' y b b' :=
        Finset.sum_congr rfl fun s _ => Finset.sum_comm
    _ = ∑ b, ∑ s, ∑ s', ∑ b', f s s' y b b' := Finset.sum_comm
    _ = ∑ b, ∑ s, ∑ b', ∑ s', f s s' y b b' :=
        Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun s _ => Finset.sum_comm

theorem sum3_rot_left {α β γ M : Type} [Fintype α] [Fintype β] [Fintype γ] [AddCommMonoid M]
    (f : α → β → γ → M) : ∑ a, ∑ b, ∑ c, f a b c = ∑ b, ∑ c, ∑ a, f a b c := by
  have h : ∑ a : α, ∑ p : β × γ, f a p.1 p.2 = ∑ p : β × γ, ∑ a : α, f a p.1 p.2 := Finset.sum_comm
  simpa only [Fintype.sum_prod_type] using h

/-- **The partial trace over `S`** of an operator from `(S ⊗ 𝒩) ⊗ X̲` to `(S ⊗ 𝒩′) ⊗ X̲′`. -/
def besideTrace (Y : Matrix ((S × N') × X') ((S × N) × X) ℂ) : Matrix (N' × X') (N × X) ℂ :=
  Matrix.of fun p r => ∑ s, Y ((s, p.1), p.2) ((s, r.1), r.2)

theorem closeLeftBeside_eq_besideTrace (c : Matrix (S × N) (N × S) ℂ) (Ξ : Matrix ((N × S) × X') ((N × S) × X) ℂ) :
    closeLeftBeside c Ξ =
      besideTrace ((c ⊗ₖ (1 : Matrix X' X' ℂ)) * Ξ * (cᴴ ⊗ₖ (1 : Matrix X X ℂ))) := rfl

theorem besideTrace_mul_oneKron (Y : Matrix ((S × N') × X') ((S × N) × X) ℂ) (A : Matrix (N × X) (N₀ × X₀) ℂ) :
    besideTrace (Y * ((1 : Matrix S S ℂ) ⊗ₖ A).submatrix (Equiv.prodAssoc S N X) (Equiv.prodAssoc S N₀ X₀)) =
      besideTrace Y * A := by
  ext ⟨n, x'⟩ ⟨m, x₀⟩
  simp only [besideTrace, Matrix.of_apply, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.submatrix_apply,
    Equiv.prodAssoc_apply, Matrix.kroneckerMap_apply, Matrix.one_apply]
  simp only [ite_mul, one_mul, zero_mul, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ,
    ite_true, Finset.sum_mul, sum3_ite_first]
  exact sum3_rot_left _

theorem besideTrace_oneKron_mul (Y : Matrix ((S × N') × X') ((S × N) × X) ℂ) (A : Matrix (N₀ × X₀) (N' × X') ℂ) :
    besideTrace (((1 : Matrix S S ℂ) ⊗ₖ A).submatrix (Equiv.prodAssoc S N₀ X₀) (Equiv.prodAssoc S N' X') * Y) =
      A * besideTrace Y := by
  ext ⟨n, x₀⟩ ⟨m, x⟩
  simp only [besideTrace, Matrix.of_apply, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.submatrix_apply,
    Equiv.prodAssoc_apply, Matrix.kroneckerMap_apply, Matrix.one_apply]
  simp only [ite_mul, one_mul, zero_mul, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ,
    ite_true, Finset.mul_sum, sum3_ite_first']
  exact sum3_rot_left _

/-- **An operator placed after `S` passes the closure on the right**: the closure of `Ξ (c^* ⊗ 1)(1_S ⊗ A)(c ⊗ 1)` is
the closure of `Ξ` followed by `A`. -/
theorem closeLeftBeside_mul_after (c : Matrix (S × N) (N × S) ℂ) (hc : c * cᴴ = 1)
    (Ξ : Matrix ((N × S) × X') ((N × S) × X) ℂ) (A : Matrix (N × X) (N × X₀) ℂ) :
    closeLeftBeside c (Ξ * ((cᴴ ⊗ₖ (1 : Matrix X X ℂ)) *
        ((1 : Matrix S S ℂ) ⊗ₖ A).submatrix (Equiv.prodAssoc S N X) (Equiv.prodAssoc S N X₀) *
        (c ⊗ₖ (1 : Matrix X₀ X₀ ℂ)))) =
      closeLeftBeside c Ξ * A := by
  have h1 : (c ⊗ₖ (1 : Matrix X₀ X₀ ℂ)) * (cᴴ ⊗ₖ (1 : Matrix X₀ X₀ ℂ)) = 1 := by
    rw [← Matrix.mul_kronecker_mul, hc, Matrix.one_mul, Matrix.one_kronecker_one]
  rw [closeLeftBeside_eq_besideTrace, closeLeftBeside_eq_besideTrace, ← besideTrace_mul_oneKron (N₀ := N)]
  congr 1
  simp only [Matrix.mul_assoc]
  rw [h1, Matrix.mul_one]

/-- **An operator placed after `S` passes the closure on the left.** -/
theorem closeLeftBeside_after_mul (c : Matrix (S × N) (N × S) ℂ) (hc : c * cᴴ = 1)
    (Ξ : Matrix ((N × S) × X') ((N × S) × X) ℂ) (A : Matrix (N × X₀) (N × X') ℂ) :
    closeLeftBeside c ((cᴴ ⊗ₖ (1 : Matrix X₀ X₀ ℂ)) *
        ((1 : Matrix S S ℂ) ⊗ₖ A).submatrix (Equiv.prodAssoc S N X₀) (Equiv.prodAssoc S N X') *
        (c ⊗ₖ (1 : Matrix X' X' ℂ)) * Ξ) =
      A * closeLeftBeside c Ξ := by
  have h1 : (c ⊗ₖ (1 : Matrix X₀ X₀ ℂ)) * (cᴴ ⊗ₖ (1 : Matrix X₀ X₀ ℂ)) = 1 := by
    rw [← Matrix.mul_kronecker_mul, hc, Matrix.one_mul, Matrix.one_kronecker_one]
  rw [closeLeftBeside_eq_besideTrace, closeLeftBeside_eq_besideTrace, ← besideTrace_oneKron_mul (N₀ := N)]
  congr 1
  simp only [← Matrix.mul_assoc]
  rw [h1, Matrix.one_mul]

theorem closeLeftBeside_smul (c : Matrix (S × N) (N × S) ℂ) (a : ℂ) (Ξ : Matrix ((N × S) × X') ((N × S) × X) ℂ) :
    closeLeftBeside c (a • Ξ) = a • closeLeftBeside c Ξ := by
  ext p r
  simp only [closeLeftBeside, Matrix.mul_smul, Matrix.smul_mul, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul,
    Finset.mul_sum]

end Trace

section Cup

variable {k : ℕ} {S X X' : Type} [Fintype S] [DecidableEq S] [Fintype X] [DecidableEq X] [Fintype X']
  [DecidableEq X']

/-- **The cup of `S` beside `𝒩` and `X̲`**: `n ⊗ x ↦ Σ_s n ⊗ σ(s) ⊗ s ⊗ x`, the two copies of `S` paired by `σ`. -/
def cupBesideNum (σ : S → S) (X : Type) [DecidableEq X] : Matrix ((Fin k × S) × (S × X)) (Fin k × X) ℂ :=
  Matrix.of fun p r => if p.1.1 = r.1 ∧ p.2.2 = r.2 ∧ p.1.2 = σ p.2.1 then 1 else 0

/-- **The closure by the cup and the cap** of an operator `Ξ` of `(𝒩 ⊗ S) ⊗ X̲`, carried past the first copy of `S`
by the passage `c`: `cap (1_S ⊗_𝒩 Ξ) cup`. -/
def tpCup (c : Matrix (S × Fin k) (Fin k × S) ℂ) (σ : S → S) (Ξ : Matrix ((Fin k × S) × X') ((Fin k × S) × X) ℂ) :
    Matrix (Fin k × X') (Fin k × X) ℂ :=
  (cupBesideNum σ X')ᴴ *
    passOver c (Ξ.submatrix (Equiv.prodAssoc _ _ _).symm (Equiv.prodAssoc _ _ _).symm) * cupBesideNum σ X

/-- **The passage through the dual wire is the conjugate passage**: if the cup passes `𝒩`,
`Σ_{t, b} c_{(s, b), (i, σ t)} c_{(s', j), (b, t)} = [s = σ s'] [j = i]`, and `c` is unitary, then
`c_{(s, b), (i, σ t)} = \overline{c_{(σ s, i), (b, t)}}`. -/
theorem cupPass_conj_mate (c : Matrix (S × Fin k) (Fin k × S) ℂ) (hc : cᴴ * c = 1) (σ : S → S)
    (hσ : ∀ s, σ (σ s) = s)
    (hcup : ∀ s s' i j, ∑ t, ∑ b, c (s, b) (i, σ t) * c (s', j) (b, t) = if s = σ s' ∧ j = i then 1 else 0)
    (s : S) (b i : Fin k) (t : S) :
    c (s, b) (i, σ t) = star (c (σ s, i) (b, t)) := by
  have hu : ∀ b t b' t', ∑ s', ∑ j, star (c (s', j) (b', t')) * c (s', j) (b, t) =
      if b' = b ∧ t' = t then 1 else 0 := by
    intro b t b' t'
    have e := congrFun (congrFun hc (b', t')) (b, t)
    rw [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.one_apply] at e
    simp only [Matrix.conjTranspose_apply, Prod.mk.injEq] at e
    exact e
  calc c (s, b) (i, σ t)
      = ∑ t₁, ∑ b₁, c (s, b₁) (i, σ t₁) * (if b = b₁ ∧ t = t₁ then 1 else 0) := by
        simp only [mul_ite, mul_one, mul_zero, ite_and]
        rw [Finset.sum_eq_single t (fun t₁ _ h => by simp [Ne.symm h]) (by simp)]
        rw [Finset.sum_eq_single b (fun b₁ _ h => by simp [Ne.symm h]) (by simp)]
        simp
    _ = ∑ t₁, ∑ b₁, c (s, b₁) (i, σ t₁) * ∑ s', ∑ j, star (c (s', j) (b, t)) * c (s', j) (b₁, t₁) := by
        simp only [hu]
    _ = ∑ s', ∑ j, (∑ t₁, ∑ b₁, c (s, b₁) (i, σ t₁) * c (s', j) (b₁, t₁)) * star (c (s', j) (b, t)) := by
        simp only [Finset.mul_sum, Finset.sum_mul]
        rw [actPass_sum4_swap]
        refine Finset.sum_congr rfl fun (s' : S) _ => Finset.sum_congr rfl fun (j : Fin k) _ =>
          Finset.sum_congr rfl fun (t₁ : S) _ => Finset.sum_congr rfl fun (b₁ : Fin k) _ => by ring
    _ = star (c (σ s, i) (b, t)) := by
        simp only [hcup, ite_mul, one_mul, zero_mul, ite_and]
        rw [Finset.sum_eq_single (σ s)]
        · simp [hσ]
        · intro s' _ h
          have : ¬ s = σ s' := fun e => h (by rw [e, hσ])
          simp [this]
        · simp

theorem cupBeside_conjTranspose_apply (σ : S → S) (n : Fin k) (x : X) (m : Fin k) (s₁ s₂ : S) (x₁ : X) :
    (cupBesideNum (k := k) σ X)ᴴ (n, x) ((m, s₁), (s₂, x₁)) = if m = n ∧ x₁ = x ∧ s₁ = σ s₂ then 1 else 0 := by
  simp only [Matrix.conjTranspose_apply, cupBesideNum, Matrix.of_apply]
  split_ifs <;> simp

theorem tpCup_apply (c : Matrix (S × Fin k) (Fin k × S) ℂ) (σ : S → S)
    (Ξ : Matrix ((Fin k × S) × X') ((Fin k × S) × X) ℂ) (n m : Fin k) (x' : X') (x : X) :
    tpCup c σ Ξ (n, x') (m, x) =
      ∑ s₂, ∑ s₂', passOver c (Ξ.submatrix (Equiv.prodAssoc _ _ _).symm (Equiv.prodAssoc _ _ _).symm)
        ((n, σ s₂), (s₂, x')) ((m, σ s₂'), (s₂', x)) := by
  unfold tpCup
  simp only [Matrix.mul_apply, Fintype.sum_prod_type]
  simp only [cupBeside_conjTranspose_apply]
  simp only [cupBesideNum, Matrix.of_apply, ite_and]
  simp only [mul_ite, ite_mul, mul_one, one_mul, mul_zero, zero_mul]
  simp only [Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ,
    ite_true, Finset.sum_mul]
  simp only [sum2_ite_comp]
  exact Finset.sum_comm

theorem closeLeftBeside_apply' (c : Matrix (S × Fin k) (Fin k × S) ℂ)
    (Ξ : Matrix ((Fin k × S) × X') ((Fin k × S) × X) ℂ) (n m : Fin k) (x' : X') (x : X) :
    closeLeftBeside c Ξ (n, x') (m, x) =
      ∑ y, ∑ b, ∑ s₂, ∑ b', ∑ s₂', c (y, n) (b, s₂) * Ξ ((b, s₂), x') ((b', s₂'), x) * star (c (y, m) (b', s₂')) := by
  simp only [closeLeftBeside, Matrix.of_apply, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply,
    Matrix.one_apply, Matrix.conjTranspose_apply]
  simp only [mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ,
    ite_true, Finset.sum_mul]
  exact Finset.sum_congr rfl fun y _ => actPass_sum4_swap _

/-- **The closure by the cup and the cap is the closure from the left** (`tpCup = closeLeftBeside`), when the cup
passes `𝒩` and the passage is unitary. -/
theorem tpCup_eq_closeLeftBeside (c : Matrix (S × Fin k) (Fin k × S) ℂ) (hc : cᴴ * c = 1) (σ : S → S)
    (hσ : ∀ s, σ (σ s) = s)
    (hcup : ∀ s s' i j, ∑ t, ∑ b, c (s, b) (i, σ t) * c (s', j) (b, t) = if s = σ s' ∧ j = i then 1 else 0)
    (Ξ : Matrix ((Fin k × S) × X') ((Fin k × S) × X) ℂ) :
    tpCup c σ Ξ = closeLeftBeside c Ξ := by
  have hm := cupPass_conj_mate c hc σ hσ hcup
  ext ⟨n, x'⟩ ⟨m, x⟩
  rw [tpCup_apply, closeLeftBeside_apply']
  simp only [passOver_apply, Matrix.submatrix_apply, Equiv.prodAssoc_symm_apply, hm, star_star]
  rw [tpSum5_reorder]
  exact Equiv.sum_comp (Function.Involutive.toPerm σ hσ)
    (fun y => ∑ b, ∑ s₂, ∑ b', ∑ s₂', c (y, n) (b, s₂) * Ξ ((b, s₂), x') ((b', s₂'), x) * star (c (y, m) (b', s₂')))

end Cup

section LeftLinear

variable {k : ℕ} {S X X' : Type} [Fintype S] [DecidableEq S] [Fintype X] [DecidableEq X] [Fintype X']
  [DecidableEq X'] (A : RegAlgebra (Fin k) ℂ)

theorem cupBeside_mul_leftAct (σ : S → S) (L : Matrix (Fin k) (Fin k) ℂ) :
    cupBesideNum (k := k) σ X * (L ⊗ₖ (1 : Matrix X X ℂ)) =
      ((L ⊗ₖ (1 : Matrix S S ℂ)) ⊗ₖ (1 : Matrix (S × X) (S × X) ℂ)) * cupBesideNum σ X := by
  ext ⟨⟨n, s₁⟩, ⟨s₂, x₁⟩⟩ ⟨m, x⟩
  rw [Matrix.mul_apply, Matrix.mul_apply, Fintype.sum_eq_single (n, x₁), Fintype.sum_eq_single ((m, s₁), (s₂, x₁))]
  · simp only [cupBesideNum, Matrix.of_apply, Matrix.kroneckerMap_apply, Matrix.one_apply]
    split_ifs <;> simp_all
  · rintro ⟨⟨a, s₁'⟩, ⟨s₂', x₁'⟩⟩ hq
    simp only [cupBesideNum, Matrix.of_apply, Matrix.kroneckerMap_apply, Matrix.one_apply]
    split_ifs <;> simp_all
  · rintro ⟨a, x₂⟩ hq
    simp only [cupBesideNum, Matrix.of_apply, Matrix.kroneckerMap_apply, Matrix.one_apply]
    split_ifs <;> simp_all

theorem leftAct_mul_cupBeside_conjTranspose (σ : S → S) (L : Matrix (Fin k) (Fin k) ℂ) :
    (L ⊗ₖ (1 : Matrix X' X' ℂ)) * (cupBesideNum (k := k) σ X')ᴴ =
      (cupBesideNum σ X')ᴴ * ((L ⊗ₖ (1 : Matrix S S ℂ)) ⊗ₖ (1 : Matrix (S × X') (S × X') ℂ)) := by
  ext ⟨n, x'⟩ ⟨⟨m, s₁⟩, ⟨s₂, x₁⟩⟩
  rw [Matrix.mul_apply, Matrix.mul_apply, Fintype.sum_eq_single (m, x'), Fintype.sum_eq_single ((n, s₁), (s₂, x₁))]
  · simp only [cupBeside_conjTranspose_apply, Matrix.kroneckerMap_apply, Matrix.one_apply]
    split_ifs <;> simp_all
  · rintro ⟨⟨a, s₁'⟩, ⟨s₂', x₁'⟩⟩ hq
    simp only [cupBeside_conjTranspose_apply, Matrix.kroneckerMap_apply, Matrix.one_apply]
    split_ifs <;> simp_all
  · rintro ⟨a, x₂⟩ hq
    simp only [cupBeside_conjTranspose_apply, Matrix.kroneckerMap_apply, Matrix.one_apply]
    split_ifs <;> simp_all

theorem reassoc_leftAct {T : Type} [Fintype T] [DecidableEq T] (L : Matrix (Fin k) (Fin k) ℂ) :
    ((L ⊗ₖ (1 : Matrix S S ℂ)) ⊗ₖ (1 : Matrix T T ℂ)).submatrix (Equiv.prodAssoc _ _ _).symm
        (Equiv.prodAssoc _ _ _).symm = L ⊗ₖ (1 : Matrix (S × T) (S × T) ℂ) := by
  ext ⟨n, s, t⟩ ⟨m, s', t'⟩
  simp only [Matrix.submatrix_apply, Equiv.prodAssoc_symm_apply, Matrix.kroneckerMap_apply, Matrix.one_apply]
  split_ifs <;> simp_all

/-- **The closure of a left-linear operator is left-linear**: the cup and the cap commute with the left action, and
so does `1_S ⊗_𝒩 Ξ`, the left action passing `S` as an operator of left-multiplication type. -/
theorem tpCup_leftLinear (c : Matrix (S × Fin k) (Fin k × S) ℂ) (hc : cᴴ * c = 1) (σ : S → S)
    (hlam : ∀ z w, c * (leftMulR A z ⊗ₖ (1 : Matrix S S ℂ)) * cᴴ * ((1 : Matrix S S ℂ) ⊗ₖ rightMulR A w) =
      ((1 : Matrix S S ℂ) ⊗ₖ rightMulR A w) * (c * (leftMulR A z ⊗ₖ (1 : Matrix S S ℂ)) * cᴴ))
    (Ξ : Matrix ((Fin k × S) × X') ((Fin k × S) × X) ℂ)
    (hΞ : ∀ z, ((leftMulR A z ⊗ₖ (1 : Matrix S S ℂ)) ⊗ₖ (1 : Matrix X' X' ℂ)) * Ξ =
      Ξ * ((leftMulR A z ⊗ₖ (1 : Matrix S S ℂ)) ⊗ₖ (1 : Matrix X X ℂ))) (z : Fin k → ℂ) :
    tpCup c σ Ξ * (leftMulR A z ⊗ₖ (1 : Matrix X X ℂ)) = (leftMulR A z ⊗ₖ (1 : Matrix X' X' ℂ)) * tpCup c σ Ξ := by
  set L := leftMulR A z
  set Ξ'' := Ξ.submatrix (Equiv.prodAssoc _ _ _).symm (Equiv.prodAssoc _ _ _).symm with hΞ''
  set lam := c * (L ⊗ₖ (1 : Matrix S S ℂ)) * cᴴ
  have hS : ∀ x, (leftMulR A x ⊗ₖ (1 : Matrix (S × X') (S × X') ℂ)) * Ξ'' =
      Ξ'' * (leftMulR A x ⊗ₖ (1 : Matrix (S × X) (S × X) ℂ)) := by
    intro x
    rw [← reassoc_leftAct, ← reassoc_leftAct, hΞ'', Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv, hΞ]
  have hK := leftType_kron_comm A (F := lam) (hlam z) hS
  have h1 : (L ⊗ₖ (1 : Matrix S S ℂ)) * cᴴ = cᴴ * lam := by
    simp only [lam, ← Matrix.mul_assoc, hc, Matrix.one_mul]
  have h2 : lam * c = c * (L ⊗ₖ (1 : Matrix S S ℂ)) := by
    simp only [lam, Matrix.mul_assoc, hc, Matrix.mul_one]
  have kk : ∀ {P₁ P₂ P₃ : Type} [Fintype P₂] (F₁ : Matrix P₁ P₂ ℂ) (F₂ : Matrix P₂ P₃ ℂ) (T : Type) [Fintype T]
      [DecidableEq T], (F₁ ⊗ₖ (1 : Matrix T T ℂ)) * (F₂ ⊗ₖ (1 : Matrix T T ℂ)) = (F₁ * F₂) ⊗ₖ (1 : Matrix T T ℂ) := by
    intro P₁ P₂ P₃ _ F₁ F₂ T _ _
    rw [← Matrix.mul_kronecker_mul, Matrix.mul_one]
  set M₁ := ((1 : Matrix S S ℂ) ⊗ₖ Ξ'').submatrix (Equiv.prodAssoc _ _ _) (Equiv.prodAssoc _ _ _)
  have hP : ((L ⊗ₖ (1 : Matrix S S ℂ)) ⊗ₖ (1 : Matrix (S × X') (S × X') ℂ)) * passOver c Ξ'' =
      passOver c Ξ'' * ((L ⊗ₖ (1 : Matrix S S ℂ)) ⊗ₖ (1 : Matrix (S × X) (S × X) ℂ)) := by
    unfold passOver
    calc ((L ⊗ₖ (1 : Matrix S S ℂ)) ⊗ₖ (1 : Matrix (S × X') (S × X') ℂ)) *
          ((cᴴ ⊗ₖ (1 : Matrix (S × X') (S × X') ℂ)) * M₁ * (c ⊗ₖ (1 : Matrix (S × X) (S × X) ℂ)))
        = (cᴴ ⊗ₖ (1 : Matrix (S × X') (S × X') ℂ)) * ((lam ⊗ₖ (1 : Matrix (S × X') (S × X') ℂ)) * M₁) *
            (c ⊗ₖ (1 : Matrix (S × X) (S × X) ℂ)) := by
          rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, kk, h1, ← kk]
          simp only [Matrix.mul_assoc]
      _ = (cᴴ ⊗ₖ (1 : Matrix (S × X') (S × X') ℂ)) * M₁ *
            ((lam ⊗ₖ (1 : Matrix (S × X) (S × X) ℂ)) * (c ⊗ₖ (1 : Matrix (S × X) (S × X) ℂ))) := by
          rw [hK]; simp only [Matrix.mul_assoc]
      _ = _ := by
          rw [kk, h2, ← kk]
          simp only [Matrix.mul_assoc]
          rfl
  have e1 := cupBeside_mul_leftAct (k := k) (X := X) σ L
  have e2 := leftAct_mul_cupBeside_conjTranspose (k := k) (X' := X') σ L
  set C := cupBesideNum (k := k) σ X
  set C' := cupBesideNum (k := k) σ X'
  set P := passOver c Ξ''
  unfold tpCup
  change C'ᴴ * P * C * (L ⊗ₖ (1 : Matrix X X ℂ)) = (L ⊗ₖ (1 : Matrix X' X' ℂ)) * (C'ᴴ * P * C)
  rw [Matrix.mul_assoc (C'ᴴ * P) C, e1, ← Matrix.mul_assoc (C'ᴴ * P), Matrix.mul_assoc C'ᴴ P, ← hP,
    ← Matrix.mul_assoc C'ᴴ, ← e2]
  simp only [Matrix.mul_assoc]

end LeftLinear

end SymPlGH.Paper.Section15Steps
