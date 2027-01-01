module

public import SymPlGH.Paper.Section15CutsChosenLifts
public import SymPlGH.Paper.Section15StepsLiftsProductPassage
public import SymPlGH.Paper.Section15StepsLiftsPaddingFaithful

/-!
# Section 15.12, Lemma 15.72(iii): a single vector passing the lifts, from the generators to every object

Fix a place, the list algebra `𝒩` and a string of legs `T`, and write `D = 𝒩 ⊗ T`. For a vector `u` of `D` and a lift
`X^♮` with its passage `R_{X,T}`, the condition `GoodAt` reads

  `R_{X,T} (1 ⊗ |u⟩) = P_{D, X^♮} (|u⟩ ⊗ 1)`,

with `P_{D, X^♮}` the balancing projection onto `D ⊗_𝒩 X^♮`. It is carried back along the lift of a map of `𝔉₀`
that is an isometry up to a nonzero factor, and it passes to the lift of a juxtaposition. So it holds on the lift of
every object of grade zero at a place as soon as it holds on one chosen lift of the generating letter of each side
(Lemma 15.44(iii), step 15.p.9.cuts). With the comparison of Lemma 15.72(iii) between the agreement of the two
actions over the enlarged list algebra and `GoodAt` as the one input, the agreement passes from the generators to
every object.

* `insR`, `insL`: the insertions `1 ⊗ |u⟩` and `|u⟩ ⊗ 1`.
* `GoodAt`: the vector `u` passes the lift.
* `goodAt_of_isometric`, `goodAt_of_F0Map`: **carry**, along the lift of a map of `𝔉₀` with `f^* f = c 1`, `c ≠ 0`.
* `goodAt_of_productLift`: **product**, to the lift of a juxtaposition.
* `goodAt_of_generated`, `goodAt_all_of_twoLetterParts`: from the parts of grade zero of the two-letter strings to
  every object.
* `Corner.goodAt_twoLetterPart_of_chosen`, `Corner.goodAt_all_of_chosen`: at the places of Lemma 15.39, from one
  chosen lift of the generating letter of each side.
* `Corner.agree_all_of_chosen`, `Corner.agree_all_iff_chosen`: the same for any agreement that the comparison of
  Lemma 15.72(iii) identifies with `GoodAt` through every string; `Corner.agree_all_of_chosen_at`,
  `Corner.agree_all_iff_chosen_at`: the same through one string `T c` at each place.

Paper: Lemmas 15.43, 15.44(iii), 15.72(iii); step 15.p.9.cuts.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 1024
set_option backward.isDefEq.respectTransparency false

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily
  SymPlGH.Evaluation.Odd SymPlGH.TwoSorted SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Typed
  SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Fine
open scoped Matrix Kronecker

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

/-! ### Insertions of a vector -/

section Ins

variable {Dt V V' V'' : Type} [Fintype Dt] [DecidableEq Dt] [Fintype V] [DecidableEq V] [Fintype V']
  [DecidableEq V'] [Fintype V''] [DecidableEq V'']

/-- **The insertion `1 ⊗ |u⟩ : V → V ⊗ D`.** -/
def insR (u : Dt → ℂ) : Matrix (V × Dt) V ℂ := Matrix.of fun p x => if p.1 = x then u p.2 else 0

/-- **The insertion `|u⟩ ⊗ 1 : V → D ⊗ V`.** -/
def insL (u : Dt → ℂ) : Matrix (Dt × V) V ℂ := Matrix.of fun p x => if p.2 = x then u p.1 else 0

theorem kron_one_mul_insR (A : Matrix V' V ℂ) (u : Dt → ℂ) :
    (A ⊗ₖ (1 : Matrix Dt Dt ℂ)) * insR (V := V) u = insR (V := V') u * A := by
  ext ⟨v, t⟩ x
  simp only [insR, Matrix.mul_apply, Matrix.of_apply, Matrix.kroneckerMap_apply, Matrix.one_apply,
    Fintype.sum_prod_type, mul_ite, ite_mul, mul_one, mul_zero, zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true, Finset.sum_ite_irrel, Finset.sum_const_zero]
  ring

theorem one_kron_mul_insL (A : Matrix V' V ℂ) (u : Dt → ℂ) :
    ((1 : Matrix Dt Dt ℂ) ⊗ₖ A) * insL (V := V) u = insL (V := V') u * A := by
  ext ⟨t, v⟩ x
  simp only [insL, Matrix.mul_apply, Matrix.of_apply, Matrix.kroneckerMap_apply, Matrix.one_apply,
    Fintype.sum_prod_type, mul_ite, ite_mul, mul_one, mul_zero, zero_mul, one_mul, Finset.sum_ite_eq,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.sum_ite_irrel, Finset.sum_const_zero]
  ring

/-- `(R ⊗ 1)(1 ⊗ W)` for a map `W : V' → D ⊗ V'`, entrywise. -/
def stackR (R : Matrix (Dt × V) (V × Dt) ℂ) (W : Matrix (Dt × V') V' ℂ) : Matrix (Dt × (V × V')) (V × V') ℂ :=
  Matrix.of fun p x => ∑ t, R (p.1, p.2.1) (x.1, t) * W (t, p.2.2) x.2

/-- `W ⊗ 1` for a map `W : V → D ⊗ V`, beside `V'`. -/
def besideCol (W : Matrix (Dt × V) V ℂ) : Matrix (Dt × (V × V')) (V × V') ℂ :=
  Matrix.of fun p x => W (p.1, p.2.1) x.1 * if p.2.2 = x.2 then 1 else 0

theorem passProd_mul_insR (R : Matrix (Dt × V) (V × Dt) ℂ) (R' : Matrix (Dt × V') (V' × Dt) ℂ) (u : Dt → ℂ) :
    passProd R R' * insR (V := V × V') u = stackR R (R' * insR (V := V') u) := by
  ext ⟨t, l, l'⟩ ⟨k, k'⟩
  simp only [passProd, stackR, insR, Matrix.mul_apply, Matrix.of_apply, Fintype.sum_prod_type, Prod.mk.injEq,
    mul_ite, mul_zero, Finset.sum_mul, Finset.mul_sum, ite_and]
  simp only [Finset.sum_ite_eq', Finset.sum_ite_eq, Finset.mem_univ, ite_true, Finset.sum_ite_irrel,
    Finset.sum_const_zero]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring_nf

theorem stackR_add (R : Matrix (Dt × V) (V × Dt) ℂ) (W W' : Matrix (Dt × V') V' ℂ) :
    stackR R (W + W') = stackR R W + stackR R W' := by
  ext p x
  simp only [stackR, Matrix.of_apply, Matrix.add_apply, mul_add, Finset.sum_add_distrib]

theorem stackR_smul (R : Matrix (Dt × V) (V × Dt) ℂ) (c : ℂ) (W : Matrix (Dt × V') V' ℂ) :
    stackR R (c • W) = c • stackR R W := by
  ext p x
  simp only [stackR, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring_nf

theorem stackR_sum {ι : Type} [Fintype ι] (R : Matrix (Dt × V) (V × Dt) ℂ) (c : ι → ℂ)
    (W : ι → Matrix (Dt × V') V' ℂ) : stackR R (∑ i, c i • W i) = ∑ i, c i • stackR R (W i) := by
  ext p x
  simp only [stackR, Matrix.of_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Finset.sum_mul,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring_nf

theorem stackR_kron_mul (R : Matrix (Dt × V) (V × Dt) ℂ) (A : Matrix Dt Dt ℂ) (B : Matrix V' V' ℂ)
    (W : Matrix (Dt × V') V' ℂ) :
    stackR R ((A ⊗ₖ B) * W) =
      ((1 : Matrix Dt Dt ℂ) ⊗ₖ ((1 : Matrix V V ℂ) ⊗ₖ B)) * stackR (R * ((1 : Matrix V V ℂ) ⊗ₖ A)) W := by
  ext ⟨t, l, l'⟩ ⟨k, k'⟩
  simp only [stackR, Matrix.mul_apply, Matrix.of_apply, Matrix.kroneckerMap_apply, Matrix.one_apply,
    Fintype.sum_prod_type, ite_mul, one_mul, zero_mul, mul_ite, mul_zero, mul_one, Finset.sum_ite_eq,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.mul_sum,
    Finset.sum_mul]
  rw [sum_three_out (A := Dt) (B := Dt) (C := V') (R := ℂ)]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring_nf

theorem stackR_one_kron_mul (R : Matrix (Dt × V) (V × Dt) ℂ) (C' : Matrix V V ℂ) (W : Matrix (Dt × V') V' ℂ) :
    stackR (((1 : Matrix Dt Dt ℂ) ⊗ₖ C') * R) W =
      ((1 : Matrix Dt Dt ℂ) ⊗ₖ (C' ⊗ₖ (1 : Matrix V' V' ℂ))) * stackR R W := by
  ext ⟨t, l, l'⟩ ⟨k, k'⟩
  simp only [stackR, Matrix.mul_apply, Matrix.of_apply, Matrix.kroneckerMap_apply, Matrix.one_apply,
    Fintype.sum_prod_type, ite_mul, one_mul, zero_mul, mul_ite, mul_zero, mul_one, Finset.sum_ite_eq,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.mul_sum,
    Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => by ring_nf

theorem stackR_insL (R : Matrix (Dt × V) (V × Dt) ℂ) (u : Dt → ℂ) :
    stackR R (insL (V := V') u) = besideCol (V' := V') (R * insR (V := V) u) := by
  ext ⟨t, l, l'⟩ ⟨k, k'⟩
  simp only [stackR, besideCol, insL, insR, Matrix.mul_apply, Matrix.of_apply, Fintype.sum_prod_type, mul_ite,
    mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
    Finset.sum_ite_irrel, Finset.sum_const_zero, mul_one, Finset.sum_mul]

theorem besideCol_mul_insL (Pm : Matrix (Dt × V) (Dt × V) ℂ) (u : Dt → ℂ) :
    besideCol (V' := V') (Pm * insL (V := V) u) = besideOut (L₁' := V') Pm * insL (V := V × V') u := by
  ext ⟨t, l, l'⟩ ⟨k, k'⟩
  simp only [besideCol, besideOut, insL, Matrix.mul_apply, Matrix.of_apply, Fintype.sum_prod_type, Prod.mk.injEq,
    mul_ite, mul_zero, ite_mul, zero_mul, mul_one, one_mul, ite_and, Finset.sum_ite_eq, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true, Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_mul]

/-- `(R ⊗ 1)(1 ⊗ R')`, read through the associators, is `passProd R R'`. -/
theorem passProd_eq_assoc (R : Matrix (Dt × V) (V × Dt) ℂ) (R' : Matrix (Dt × V') (V' × Dt) ℂ) :
    (R ⊗ₖ (1 : Matrix V' V' ℂ)).submatrix (Equiv.prodAssoc _ _ _).symm id *
        ((1 : Matrix V V ℂ) ⊗ₖ R').submatrix (Equiv.prodAssoc _ _ _) (Equiv.prodAssoc _ _ _) =
      passProd R R' := by
  ext ⟨t, l, l'⟩ ⟨⟨k, k'⟩, t₀⟩
  simp only [passProd, Matrix.of_apply, Matrix.mul_apply, Matrix.submatrix_apply, Matrix.kroneckerMap_apply,
    Matrix.one_apply, Fintype.sum_prod_type, Equiv.prodAssoc_apply, Equiv.prodAssoc_symm_apply, id, mul_ite, mul_one,
    mul_zero, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
    Finset.sum_ite_irrel, Finset.sum_const_zero, Prod.mk.injEq, ite_and]

section Balance

variable {F : CodeFamily Bool} {N : ℕ} {sort : Fin N → Bool}

theorem balanceWith_beside_col (rA : (F.Tup sort → ℂ) → Matrix Dt Dt ℂ) (lB : (F.Tup sort → ℂ) → Matrix V V ℂ) :
    balanceWith sort rA (fun η => lB η ⊗ₖ (1 : Matrix V' V' ℂ)) = besideOut (L₁' := V') (balanceWith sort rA lB) := by
  ext ⟨a, l, l'⟩ ⟨a', k, k'⟩
  simp only [balanceWith, besideOut, Matrix.of_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
    Matrix.kroneckerMap_apply, Matrix.one_apply, Finset.sum_mul]
  refine Finset.sum_congr rfl fun _ _ => by ring_nf

theorem one_kron_balance_comm_beside (rD : (F.Tup sort → ℂ) → Matrix Dt Dt ℂ) (l r : (F.Tup sort → ℂ) → Matrix V V ℂ)
    (l' : (F.Tup sort → ℂ) → Matrix V' V' ℂ) (hcomm : ∀ η η', l η * r η' = r η' * l η) :
    ((1 : Matrix Dt Dt ℂ) ⊗ₖ balanceWith sort r l') * besideOut (L₁' := V') (balanceWith sort rD l) =
      besideOut (L₁' := V') (balanceWith sort rD l) * ((1 : Matrix Dt Dt ℂ) ⊗ₖ balanceWith sort r l') := by
  rw [← balanceWith_beside_col]
  unfold balanceWith
  rw [one_kron_sum_smul, Finset.sum_mul_sum, Finset.sum_mul_sum, Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun p' _ => ?_
  simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← Matrix.mul_kronecker_mul, Matrix.one_mul,
    Matrix.mul_one, hcomm]
  rw [mul_comm]

/-- **Carry**: along a map of bimodules `f^♮ : V → V'` that commutes with the passages and satisfies
`f^♮* f^♮ = c 1`, `c ≠ 0`, the insertion identity passes back from `V'` to `V`. -/
theorem good_carry_raw {rD : (F.Tup sort → ℂ) → Matrix Dt Dt ℂ} {l : (F.Tup sort → ℂ) → Matrix V V ℂ}
    {l' : (F.Tup sort → ℂ) → Matrix V' V' ℂ} {R : Matrix (Dt × V) (V × Dt) ℂ} {R' : Matrix (Dt × V') (V' × Dt) ℂ}
    {fl : Matrix V' V ℂ} (hl : ∀ η, fl * l η = l' η * fl)
    (hnat : R' * (fl ⊗ₖ (1 : Matrix Dt Dt ℂ)) = ((1 : Matrix Dt Dt ℂ) ⊗ₖ fl) * R) {c : ℂ} (hc : c ≠ 0)
    (hiso : flᴴ * fl = c • (1 : Matrix V V ℂ)) {u : Dt → ℂ}
    (h : R' * insR (V := V') u = balanceWith sort rD l' * insL (V := V') u) :
    R * insR (V := V) u = balanceWith sort rD l * insL (V := V) u := by
  have e : ((1 : Matrix Dt Dt ℂ) ⊗ₖ fl) * (R * insR (V := V) u) =
      ((1 : Matrix Dt Dt ℂ) ⊗ₖ fl) * (balanceWith sort rD l * insL (V := V) u) := by
    rw [← Matrix.mul_assoc, ← hnat, Matrix.mul_assoc, kron_one_mul_insR, ← Matrix.mul_assoc, h, Matrix.mul_assoc,
      ← one_kron_mul_insL, ← Matrix.mul_assoc, ← balanceWith_one_kron sort hl, Matrix.mul_assoc]
  have k : ((1 : Matrix Dt Dt ℂ) ⊗ₖ flᴴ) * ((1 : Matrix Dt Dt ℂ) ⊗ₖ fl) = c • (1 : Matrix (Dt × V) (Dt × V) ℂ) := by
    rw [← Matrix.mul_kronecker_mul, Matrix.one_mul, hiso, Matrix.kronecker_smul, Matrix.one_kronecker_one]
  have e2 : (c • (1 : Matrix (Dt × V) (Dt × V) ℂ)) * (R * insR (V := V) u) =
      (c • (1 : Matrix (Dt × V) (Dt × V) ℂ)) * (balanceWith sort rD l * insL (V := V) u) := by
    rw [← k, Matrix.mul_assoc, e, ← Matrix.mul_assoc]
  rw [Matrix.smul_mul, Matrix.smul_mul, Matrix.one_mul, Matrix.one_mul] at e2
  exact smul_right_injective _ hc e2

theorem stackR_balance {rD : (F.Tup sort → ℂ) → Matrix Dt Dt ℂ} {r : (F.Tup sort → ℂ) → Matrix V V ℂ}
    (l' : (F.Tup sort → ℂ) → Matrix V' V' ℂ) {R : Matrix (Dt × V) (V × Dt) ℂ}
    (hRr : ∀ η, R * ((1 : Matrix V V ℂ) ⊗ₖ rD η) = ((1 : Matrix Dt Dt ℂ) ⊗ₖ r η) * R) (W : Matrix (Dt × V') V' ℂ) :
    stackR R (balanceWith sort rD l' * W) = ((1 : Matrix Dt Dt ℂ) ⊗ₖ balanceWith sort r l') * stackR R W := by
  unfold balanceWith
  rw [Matrix.sum_mul]
  simp only [Matrix.smul_mul]
  rw [stackR_sum, one_kron_sum_smul, Matrix.sum_mul]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Matrix.smul_mul, stackR_kron_mul, hRr, stackR_one_kron_mul, ← Matrix.mul_assoc, ← Matrix.mul_kronecker_mul,
    ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.one_mul, Matrix.mul_one]

/-- **Product**: let `U : V'' → V ⊗ V'` be an isometry onto the product over `𝒩` carrying the left action of `V''`
to that of `V`, with the passage of `V''` that of `V` after that of `V'`. The insertion identity on `V` and on `V'`
gives it on `V''`. -/
theorem good_product_raw {rD : (F.Tup sort → ℂ) → Matrix Dt Dt ℂ} {l r : (F.Tup sort → ℂ) → Matrix V V ℂ}
    {l' : (F.Tup sort → ℂ) → Matrix V' V' ℂ} {l'' : (F.Tup sort → ℂ) → Matrix V'' V'' ℂ}
    {R : Matrix (Dt × V) (V × Dt) ℂ} {R' : Matrix (Dt × V') (V' × Dt) ℂ} {R'' : Matrix (Dt × V'') (V'' × Dt) ℂ}
    {U : Matrix (V × V') V'' ℂ}
    (hRr : ∀ η, R * ((1 : Matrix V V ℂ) ⊗ₖ rD η) = ((1 : Matrix Dt Dt ℂ) ⊗ₖ r η) * R)
    (hcomm : ∀ η η', l η * r η' = r η' * l η)
    (hUU : Uᴴ * U = 1) (hUUs : U * Uᴴ = balanceWith sort r l')
    (hUl : ∀ η, U * l'' η = (l η ⊗ₖ (1 : Matrix V' V' ℂ)) * U)
    (hpass : ((1 : Matrix Dt Dt ℂ) ⊗ₖ U) * R'' = passProd R R' * (U ⊗ₖ (1 : Matrix Dt Dt ℂ))) {u : Dt → ℂ}
    (h : R * insR (V := V) u = balanceWith sort rD l * insL (V := V) u)
    (h' : R' * insR (V := V') u = balanceWith sort rD l' * insL (V := V') u) :
    R'' * insR (V := V'') u = balanceWith sort rD l'' * insL (V := V'') u := by
  have hPU : balanceWith sort r l' * U = U := by rw [← hUUs, Matrix.mul_assoc, hUU, Matrix.mul_one]
  have lhs : ((1 : Matrix Dt Dt ℂ) ⊗ₖ U) * (R'' * insR (V := V'') u) =
      besideOut (L₁' := V') (balanceWith sort rD l) * (insL (V := V × V') u * U) := by
    rw [← Matrix.mul_assoc, hpass, Matrix.mul_assoc, kron_one_mul_insR, ← Matrix.mul_assoc, passProd_mul_insR, h',
      stackR_balance l' hRr, stackR_insL, h, besideCol_mul_insL, ← Matrix.mul_assoc,
      one_kron_balance_comm_beside rD l r l' hcomm]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc ((1 : Matrix Dt Dt ℂ) ⊗ₖ balanceWith sort r l'), one_kron_mul_insL, Matrix.mul_assoc, hPU]
  have rhs : ((1 : Matrix Dt Dt ℂ) ⊗ₖ U) * (balanceWith sort rD l'' * insL (V := V'') u) =
      besideOut (L₁' := V') (balanceWith sort rD l) * (insL (V := V × V') u * U) := by
    rw [← Matrix.mul_assoc, balanceWith_one_kron sort hUl, balanceWith_beside_col, Matrix.mul_assoc,
      one_kron_mul_insL]
  have k : ((1 : Matrix Dt Dt ℂ) ⊗ₖ Uᴴ) * ((1 : Matrix Dt Dt ℂ) ⊗ₖ U) = 1 := by
    rw [← Matrix.mul_kronecker_mul, Matrix.one_mul, hUU, Matrix.one_kronecker_one]
  rw [← Matrix.one_mul (R'' * _), ← Matrix.one_mul (balanceWith sort rD l'' * _), ← k, Matrix.mul_assoc,
    Matrix.mul_assoc, lhs, rhs]

end Balance

end Ins

/-! ### The vector `u` passes the lift -/

section Cuts

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {charts : DoubleHadamardCharts D.presentation pair.rightSupport pair.leftSupport}
  {M : pair.ShoreMatrices C finite charts} {d : FineCodeData M.X charts.right charts.left}
  {N : ℕ} {sort : Fin N → Bool}

local notation "G" => CodeFamily.Tup (shoreFamily M) sort

section OnePlace

variable {pc : CodeFamily.Tup (shoreFamily M) sort → ℂ}
  {FP : ∀ T : List Bool, FinePasses (shoreKindCharts M) sort (shoreFineWires M d) pc (padded T)}

/-- **The vector `u` of `𝒩 ⊗ T` passes the lift** (Lemma 15.72(iii)): `R_{X,T} (1 ⊗ |u⟩) = P_{D,X^♮} (|u⟩ ⊗ 1)`,
with `P_{D,X^♮}` the projection onto `(𝒩 ⊗ T) ⊗_𝒩 X^♮`. -/
def GoodAt {Xo₁ : Type} [Fintype Xo₁] [DecidableEq Xo₁]
    {cX₁ : ∀ T : List Bool, Matrix ((G × strType q (padded T)) × Xo₁) (Xo₁ × (G × strType q (padded T))) ℂ}
    (Y : PlaceLift (M := M) (sort := sort) (pc := pc) Xo₁ cX₁) (T : List Bool) (u : G × strType q T → ℂ) : Prop :=
  Y.R T * insR (V := Y.Λ.L) u =
    balanceWith sort (adjRight (shoreFamily M) sort ((shoreKindCharts M).strCarrier T)) Y.Λ.bim.l *
      insL (V := Y.Λ.L) u

/-- The zero vector passes every lift. -/
theorem goodAt_zero {Xo : Type} [Fintype Xo] [DecidableEq Xo]
    {cX : ∀ T : List Bool, Matrix ((G × strType q (padded T)) × Xo) (Xo × (G × strType q (padded T))) ℂ}
    (Y : PlaceLift (M := M) (sort := sort) (pc := pc) Xo cX) (T : List Bool) :
    GoodAt Y T 0 := by
  have h1 : insR (V := Y.Λ.L) (0 : G × strType q T → ℂ) = 0 := by
    ext p x
    simp [insR]
  have h2 : insL (V := Y.Λ.L) (0 : G × strType q T → ℂ) = 0 := by
    ext p x
    simp [insL]
  unfold GoodAt
  rw [h1, h2, Matrix.mul_zero, Matrix.mul_zero]

/-- **Carry** (Lemma 15.72(iii)): along a map of bimodules `f^♮ : X^♮ → X'^♮` that commutes with the passages
through `T` and satisfies `f^♮* f^♮ = c 1`, `c ≠ 0`, the vector `u` passes `X^♮` if it passes `X'^♮`. -/
theorem goodAt_of_isometric {Xo : Type} [Fintype Xo] [DecidableEq Xo]
    {cX : ∀ T : List Bool, Matrix ((G × strType q (padded T)) × Xo) (Xo × (G × strType q (padded T))) ℂ} {Xo' : Type} [Fintype Xo'] [DecidableEq Xo']
    {cX' : ∀ T : List Bool, Matrix ((G × strType q (padded T)) × Xo') (Xo' × (G × strType q (padded T))) ℂ}
    {Y : PlaceLift (M := M) (sort := sort) (pc := pc) Xo cX}
    {Y' : PlaceLift (M := M) (sort := sort) (pc := pc) Xo' cX'} {fl : Matrix Y'.Λ.L Y.Λ.L ℂ}
    (hl : ∀ η, fl * Y.Λ.bim.l η = Y'.Λ.bim.l η * fl) {T : List Bool}
    (hnat : Y'.R T * (fl ⊗ₖ (1 : Matrix (G × strType q T) (G × strType q T) ℂ)) =
      ((1 : Matrix (G × strType q T) (G × strType q T) ℂ) ⊗ₖ fl) * Y.R T)
    {c : ℂ} (hc : c ≠ 0) (hiso : flᴴ * fl = c • (1 : Matrix Y.Λ.L Y.Λ.L ℂ)) {u : G × strType q T → ℂ}
    (h : GoodAt Y' T u) : GoodAt Y T u :=
  good_carry_raw hl hnat hc hiso h

/-- **Carry along the lift of a map of `𝔉₀`** (Lemma 15.72(iii), (L2)): if `f : X → X'` is a map of `𝔉₀` with
`f^* f = c 1`, `c ≠ 0`, and `f^♮` its lift, then the vector `u` passes `X^♮` if it passes `X'^♮`. -/
theorem goodAt_of_F0Map {X X' : GradeZeroRange M d sort pc FP} {Y : Lifted X} {Y' : Lifted X'}
    (hL2 : rule_L2 Y Y') (hL2s : rule_L2 Y Y) {f : Matrix X'.Xo X.Xo ℂ} (hf : F0Map X X' f) {c : ℂ} (hc : c ≠ 0)
    (hiso : fᴴ * f = c • (1 : Matrix X.Xo X.Xo ℂ)) {fl : Matrix Y'.Λ.L Y.Λ.L ℂ} (hfl : IsLiftOf Y Y' f fl)
    {T : List Bool} {u : G × strType q T → ℂ} (h : GoodAt Y' T u) : GoodAt Y T u :=
  goodAt_of_isometric (fun η => (hfl.1 η).1) (hL2.2.2 f fl hf hfl T) hc
    (lift_isometry_factor hL2 hL2s hf hiso hfl) h

/-- **Product** (Lemma 15.72(iii), (L2)): the vector `u` passes the lift of a juxtaposition if it passes the lifts of
its two factors. -/
theorem goodAt_of_productLift {Xo : Type} [Fintype Xo] [DecidableEq Xo]
    {cX : ∀ T : List Bool, Matrix ((G × strType q (padded T)) × Xo) (Xo × (G × strType q (padded T))) ℂ} {Xo' : Type} [Fintype Xo'] [DecidableEq Xo']
    {cX' : ∀ T : List Bool, Matrix ((G × strType q (padded T)) × Xo') (Xo' × (G × strType q (padded T))) ℂ} {Xo'' : Type} [Fintype Xo''] [DecidableEq Xo'']
    {cX'' : ∀ T : List Bool, Matrix ((G × strType q (padded T)) × Xo'') (Xo'' × (G × strType q (padded T))) ℂ}
    {Y : PlaceLift (M := M) (sort := sort) (pc := pc) Xo cX}
    {Y' : PlaceLift (M := M) (sort := sort) (pc := pc) Xo' cX'}
    {Y'' : PlaceLift (M := M) (sort := sort) (pc := pc) Xo'' cX''} {j : Matrix (Xo × Xo') Xo'' ℂ}
    {U : Matrix (Y.Λ.L × Y'.Λ.L) Y''.Λ.L ℂ} (hU : IsProductLift Y Y' Y'' j U) {T : List Bool}
    {u : G × strType q T → ℂ} (h : GoodAt Y T u) (h' : GoodAt Y' T u) : GoodAt Y'' T u := by
  have hpass := hU.2.2.2.2.1 T
  rw [passProd_eq_assoc] at hpass
  exact good_product_raw (fun η => ((Y.isPass T).2.2.2.1 η)) (fun η η' => Y.Λ.bim.comm η η') hU.1 hU.2.1
    hU.2.2.1 hpass h h'

/-- **From the two-letter parts to their juxtapositions**: if the vector `u` passes the lift of every part of grade
zero of a two-letter string, it passes the lift of every juxtaposition of them (L2). -/
theorem goodAt_of_generated (hex : ∀ X : GradeZeroRange M d sort pc FP, Nonempty (Lifted X))
    (hprod : ∀ (X X' X'' : GradeZeroRange M d sort pc FP) (Y : Lifted X) (Y' : Lifted X') (Y'' : Lifted X''),
      rule_L2_product Y Y' Y'')
    {T : List Bool} {u : G × strType q T → ℂ}
    (h2 : ∀ X : GradeZeroRange M d sort pc FP, IsTwoLetterPart X → ∀ Y : Lifted X, GoodAt Y T u) :
    ∀ Z : GradeZeroRange M d sort pc FP, TwoLetterGenerated Z → ∀ Y : Lifted Z, GoodAt Y T u := by
  intro Z hZ
  induction hZ with
  | two h => exact h2 _ h
  | @juxt X X' X'' j hj _ _ ih ih' =>
    intro Y''
    obtain ⟨Y⟩ := hex X
    obtain ⟨Y'⟩ := hex X'
    obtain ⟨U, hU⟩ := hprod X X' X'' Y Y' Y'' j hj
    exact goodAt_of_productLift hU (ih Y) (ih' Y')

end OnePlace

variable {ι : Type} (pcOf : ι → CodeFamily.Tup (shoreFamily M) sort → ℂ)
  (FP : ∀ (c : ι) (T : List Bool), FinePasses (shoreKindCharts M) sort (shoreFineWires M d) (pcOf c) (padded T))

/-- **From the two-letter parts to every object** (Lemma 15.72(iii), with Lemma 15.44(iii) and step 15.p.9.cuts):
if, at every place `c`, the vectors `u c T` pass the lift of every part of grade zero of a two-letter string, they
pass the lift of every object of grade zero. The inputs are those of the finite test: lifts exist, the rules (L2)
for maps and for products, and the embeddings of Lemma 15.44(iii). -/
theorem goodAt_all_of_twoLetterParts
    (hex : ∀ (c : ι) (X : GradeZeroRange M d sort (pcOf c) (FP c)), Nonempty (Lifted X))
    (hL2 : ∀ (c : ι) (X X' : GradeZeroRange M d sort (pcOf c) (FP c)) (Y : Lifted X) (Y' : Lifted X'),
      rule_L2 Y Y')
    (hprod : ∀ (c : ι) (X X' X'' : GradeZeroRange M d sort (pcOf c) (FP c)) (Y : Lifted X) (Y' : Lifted X')
      (Y'' : Lifted X''), rule_L2_product Y Y' Y'')
    (hemb : ∀ (c : ι) (X : GradeZeroRange M d sort (pcOf c) (FP c)),
      ∃ Z : GradeZeroRange M d sort (pcOf c) (FP c), TwoLetterGenerated Z ∧
        ∃ (f : Matrix Z.Xo X.Xo ℂ) (r : ℝ), 0 < r ∧ F0Map X Z f ∧ fᴴ * f = (r : ℂ) • (1 : Matrix X.Xo X.Xo ℂ))
    (u : ∀ (_ : ι) (T : List Bool), G × strType q T → ℂ)
    (h2 : ∀ (c : ι) (X : GradeZeroRange M d sort (pcOf c) (FP c)), IsTwoLetterPart X →
      ∀ (Y : Lifted X) (T : List Bool), GoodAt Y T (u c T)) :
    ∀ (c : ι) (X : GradeZeroRange M d sort (pcOf c) (FP c)) (Y : Lifted X) (T : List Bool), GoodAt Y T (u c T) := by
  intro c X Y T
  obtain ⟨Z, hZ, f, r, hr, hf, hiso⟩ := hemb c X
  obtain ⟨YZ⟩ := hex c Z
  obtain ⟨fl, hfl, -⟩ := (hL2 c X Z Y YZ).1 f hf
  exact goodAt_of_F0Map (hL2 c X Z Y YZ) (hL2 c X X Y Y) hf (by exact_mod_cast hr.ne') hiso hfl
    (goodAt_of_generated (hex c) (hprod c) (fun X' hX' Y' => h2 c X' hX' Y' T) Z hZ YZ)

end Cuts

/-! ### At the places of Lemma 15.39, from one chosen lift of each generating letter -/

section Places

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
  (hR : CapConcatPasses M (shoreKindCharts M) (listR 1)
    (placeOne (shoreFamily M) (listR 1) 0 S.charts.right.referenceClass) (Corner.stringPass M 1 0))
  (hC : CapConcatPasses M (shoreKindCharts M) (listL 1) (Corner.p1C M) (Corner.colCut M))
  {N : ℕ} (sort : Fin (N + 1) → Bool)

namespace Corner

include hR hC in
/-- **From one lift of the generating letter to every two-letter part of that side** (Lemma 15.72(iii)): a part of
grade zero of a two-letter string of the side `b` is the generating letter of `b` up to a unitary map of `𝔉₀`, whose
lift is an isometry commuting with the passages (L2). -/
theorem goodAt_twoLetterPart_of_chosen (c : PlaceIdx M sort)
    {X : GradeZeroRange M d sort c.1 (placesFP M xfer roots conj keep positive d sort c)} {b : Bool}
    (hw : X.word = [(b, false), (b, false)]) (hP : X.incl * X.inclᴴ = X.part.P)
    (Yc : Lifted (generatingLetter M d sort c.1 (placesFP M xfer roots conj keep positive d sort c) b))
    (V : Lifted X) {T : List Bool} {u : (shoreFamily M).Tup sort × strType q T → ℂ} (h : GoodAt Yc T u) :
    GoodAt V T u := by
  obtain ⟨w, hw', hi, -⟩ := twoLetterPart_unitary hw hP
  have H := bothSides_rule_L2 M xfer roots conj keep positive d hR hC c.2 V Yc
  obtain ⟨f, hf, -⟩ := H.1 w hw'
  exact goodAt_of_F0Map H (bothSides_rule_L2 M xfer roots conj keep positive d hR hC c.2 V V) hw' one_ne_zero
    (by rw [hi, one_smul]) hf h

include hR hC in
/-- **From one chosen lift of each generating letter to every object** (Lemma 15.72(iii); step 15.p.9.cuts): at the
places of Lemma 15.39, if the vectors `u c T` pass one chosen lift `Yc c b` of the generating letter of each side at
every place, they pass the lift of every object of grade zero. -/
theorem goodAt_all_of_chosen
    (Yc : ∀ (c : PlaceIdx M sort) (b : Bool),
      Lifted (generatingLetter M d sort c.1 (placesFP M xfer roots conj keep positive d sort c) b))
    (u : ∀ (_ : PlaceIdx M sort) (T : List Bool), (shoreFamily M).Tup sort × strType q T → ℂ)
    (h : ∀ (c : PlaceIdx M sort) (b : Bool) (T : List Bool), GoodAt (Yc c b) T (u c T)) :
    ∀ (c : PlaceIdx M sort) (X : GradeZeroRange M d sort c.1 (placesFP M xfer roots conj keep positive d sort c))
      (Y : Lifted X) (T : List Bool), GoodAt Y T (u c T) :=
  goodAt_all_of_twoLetterParts (fun c : PlaceIdx M sort => c.1) (placesFP M xfer roots conj keep positive d sort)
    (fun c X => (bothSides_lifts_exist M xfer roots conj keep positive d hR hC c.2).1 X)
    (fun c _ _ Y Y' => bothSides_rule_L2 M xfer roots conj keep positive d hR hC c.2 Y Y')
    (fun c _ _ _ Y Y' Y'' => rule_L2_product_shore c.2 Y Y' Y'')
    (fun _ X => twoLetter_embedding xfer conj keep X) u
    (fun c _ ⟨b, hw, hP⟩ V T =>
      goodAt_twoLetterPart_of_chosen M xfer roots conj keep positive d hR hC sort c hw hP (Yc c b) V (h c b T))

include hR hC in
/-- **The agreement over the enlarged algebra passes from the generators to every object** (Lemma 15.72(iii)): for
any agreement `Agree` of the lifts that the comparison of Lemma 15.72(iii) identifies, place by place, with the
passage of the vectors `u c T` through every string `T`, agreement on one chosen lift of the generating letter of
each side at every place gives agreement on the lift of every object of grade zero. -/
theorem agree_all_of_chosen
    (Agree : ∀ (c : PlaceIdx M sort)
      (X : GradeZeroRange M d sort c.1 (placesFP M xfer roots conj keep positive d sort c)), Lifted X → Prop)
    (u : ∀ (_ : PlaceIdx M sort) (T : List Bool), (shoreFamily M).Tup sort × strType q T → ℂ)
    (hend : ∀ (c : PlaceIdx M sort)
      (X : GradeZeroRange M d sort c.1 (placesFP M xfer roots conj keep positive d sort c)) (Y : Lifted X),
      Agree c X Y ↔ ∀ T : List Bool, GoodAt Y T (u c T))
    (Yc : ∀ (c : PlaceIdx M sort) (b : Bool),
      Lifted (generatingLetter M d sort c.1 (placesFP M xfer roots conj keep positive d sort c) b))
    (h : ∀ (c : PlaceIdx M sort) (b : Bool), Agree c _ (Yc c b)) :
    ∀ (c : PlaceIdx M sort) (X : GradeZeroRange M d sort c.1 (placesFP M xfer roots conj keep positive d sort c))
      (Y : Lifted X), Agree c X Y := fun c X Y =>
  (hend c X Y).2 fun T => goodAt_all_of_chosen M xfer roots conj keep positive d hR hC sort Yc u
    (fun c b T => (hend c _ (Yc c b)).1 (h c b) T) c X Y T

include hR hC in
/-- **The agreement over the enlarged algebra, generators and every object** (Lemma 15.72(iii)), with the
comparison through every string `T` as input. -/
theorem agree_all_iff_chosen
    (Agree : ∀ (c : PlaceIdx M sort)
      (X : GradeZeroRange M d sort c.1 (placesFP M xfer roots conj keep positive d sort c)), Lifted X → Prop)
    (u : ∀ (_ : PlaceIdx M sort) (T : List Bool), (shoreFamily M).Tup sort × strType q T → ℂ)
    (hend : ∀ (c : PlaceIdx M sort)
      (X : GradeZeroRange M d sort c.1 (placesFP M xfer roots conj keep positive d sort c)) (Y : Lifted X),
      Agree c X Y ↔ ∀ T : List Bool, GoodAt Y T (u c T))
    (Yc : ∀ (c : PlaceIdx M sort) (b : Bool),
      Lifted (generatingLetter M d sort c.1 (placesFP M xfer roots conj keep positive d sort c) b)) :
    (∀ (c : PlaceIdx M sort) (X : GradeZeroRange M d sort c.1 (placesFP M xfer roots conj keep positive d sort c))
      (Y : Lifted X), Agree c X Y) ↔ ∀ (c : PlaceIdx M sort) (b : Bool), Agree c _ (Yc c b) :=
  ⟨fun h c b => h c _ (Yc c b), agree_all_of_chosen M xfer roots conj keep positive d hR hC sort Agree u hend Yc⟩

include hR hC in
/-- **The agreement over the enlarged algebra passes from the generators to every object** (Lemma 15.72(iii)): for
any agreement `Agree` of the lifts that the comparison of Lemma 15.72(iii) identifies, place by place, with the
passage of one vector `u c` through `T c`, agreement on one chosen lift of the generating letter of each side at
every place gives agreement on the lift of every object of grade zero. -/
theorem agree_all_of_chosen_at
    (Agree : ∀ (c : PlaceIdx M sort)
      (X : GradeZeroRange M d sort c.1 (placesFP M xfer roots conj keep positive d sort c)), Lifted X → Prop)
    (T : PlaceIdx M sort → List Bool) (u : ∀ c : PlaceIdx M sort, (shoreFamily M).Tup sort × strType q (T c) → ℂ)
    (hend : ∀ (c : PlaceIdx M sort)
      (X : GradeZeroRange M d sort c.1 (placesFP M xfer roots conj keep positive d sort c)) (Y : Lifted X),
      Agree c X Y ↔ GoodAt Y (T c) (u c))
    (Yc : ∀ (c : PlaceIdx M sort) (b : Bool),
      Lifted (generatingLetter M d sort c.1 (placesFP M xfer roots conj keep positive d sort c) b))
    (h : ∀ (c : PlaceIdx M sort) (b : Bool), Agree c _ (Yc c b)) :
    ∀ (c : PlaceIdx M sort) (X : GradeZeroRange M d sort c.1 (placesFP M xfer roots conj keep positive d sort c))
      (Y : Lifted X), Agree c X Y := by
  classical
  let uT : ∀ (_ : PlaceIdx M sort) (T' : List Bool), (shoreFamily M).Tup sort × strType q T' → ℂ :=
    fun c T' => if hT : T' = T c then hT ▸ u c else 0
  have key := goodAt_all_of_chosen M xfer roots conj keep positive d hR hC sort Yc uT (fun c b T' => by
    by_cases hT : T' = T c
    · subst hT
      simpa [uT] using (hend c _ (Yc c b)).1 (h c b)
    · simp only [uT, hT, dite_false]
      exact goodAt_zero (Yc c b) T')
  intro c X Y
  refine (hend c X Y).2 ?_
  simpa [uT] using key c X Y (T c)

include hR hC in
/-- **The agreement over the enlarged algebra, generators and every object** (Lemma 15.72(iii)): with the comparison
as input, agreement on the lift of every object of grade zero at every place is agreement on one chosen lift of the
generating letter of each side at every place. -/
theorem agree_all_iff_chosen_at
    (Agree : ∀ (c : PlaceIdx M sort)
      (X : GradeZeroRange M d sort c.1 (placesFP M xfer roots conj keep positive d sort c)), Lifted X → Prop)
    (T : PlaceIdx M sort → List Bool) (u : ∀ c : PlaceIdx M sort, (shoreFamily M).Tup sort × strType q (T c) → ℂ)
    (hend : ∀ (c : PlaceIdx M sort)
      (X : GradeZeroRange M d sort c.1 (placesFP M xfer roots conj keep positive d sort c)) (Y : Lifted X),
      Agree c X Y ↔ GoodAt Y (T c) (u c))
    (Yc : ∀ (c : PlaceIdx M sort) (b : Bool),
      Lifted (generatingLetter M d sort c.1 (placesFP M xfer roots conj keep positive d sort c) b)) :
    (∀ (c : PlaceIdx M sort) (X : GradeZeroRange M d sort c.1 (placesFP M xfer roots conj keep positive d sort c))
      (Y : Lifted X), Agree c X Y) ↔ ∀ (c : PlaceIdx M sort) (b : Bool), Agree c _ (Yc c b) :=
  ⟨fun h c b => h c _ (Yc c b), agree_all_of_chosen_at M xfer roots conj keep positive d hR hC sort Agree T u hend Yc⟩

end Corner

end Places

end SymPlGH.Paper.Section15Steps
