module

public import SymPlGH.Paper.Section15PiecesChartPlaceAgreePlaces
public import SymPlGH.Paper.Section15PiecesChartSummandPlaceCoarse

/-!
# Two lifts at one place, tensored over `𝒩`, lie in the balanced part (Lemma 15.72, Step 8)

With the numbering adjoined, the bundle of `𝔄 ⊗ 𝔄` is the part of the product of two bundles of `𝔄` on which the
labels are equal, the range of `π_=` (11c); at the place `c` it is the product over `𝒩` of two lifts of `𝔄` at `c`
((L2), with (11a) and (11d)). In the coordinates of the realised parts `Θ′_c = Σ_(a,b) R′_(a,b) ⊗ l(e_(a,b))`: when the
right action of the realised place projections, carried through the passage of `𝒩` through `𝔄̲`, reads on `Θ′_c` the
right labels of `𝔄̲` (`ThetaReadsRight`; the print: a label that passes a vector enters with its left label and leaves
with its right label), the product of `Θ′_c` with `Θ′_c` carried past the first factor is fixed by the balance, and the
product with `Θ′_{c′}` at another place is killed by it.

* `indMat_kron_mat`, `indMat_add_mat`, `indMat_sum_mat`: realisation is linear, and `P ⊗ N` realises to `R′ ⊗ N`;
* `carried_kron`, `carried_sum`, `pair_balance_of_reads`: the abstract balance;
* `placeRight`, `zeroAlgTheta_eq_sum`, `ThetaReadsRight`;
* `zeroAlgTheta_pair_balance`: **the product of two lifts at one place is balanced**.

Paper: Lemma 15.72 (Step 8: the lifts are ideals; the product over `𝒩` of two lifts at one place lies wholly in the
part where the labels are equal); Lemma 15.58 (11c); Lemma 15.67; (15.bundlesum); (L2).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 1024

namespace SymPlGH.Paper.Section15Steps

open Matrix
open scoped Kronecker

section Abstract

open SymPlGH.Evaluation.Odd.Fine

variable {X X' Y Z : Type} [Fintype X] [DecidableEq X] [Fintype X'] [DecidableEq X'] [Fintype Y] [DecidableEq Y]
  [Fintype Z] [DecidableEq Z]

/-- The induced matrix of `P ⊗ N` is the right multiplication by the image of `P η`, beside `N`. -/
theorem indMat_kron_mat (m' : Matrix X' (X' × X') ℂ) (η : Matrix X Unit ℂ) (K : Matrix X' X ℂ)
    (P : Matrix X X ℂ) (N : Matrix Z Y ℂ) :
    indMat m' η K (P ⊗ₖ N) = frobRight m' (K * (P * η)) ⊗ₖ N := by
  unfold indMat
  have hcol : ∀ z y, frobRight m' (K * fcol η (P ⊗ₖ N) z y) = N z y • frobRight m' (K * (P * η)) := by
    intro z y
    have hb : blockAt (P ⊗ₖ N) z y = N z y • P := by
      ext a b; simp [blockAt, kroneckerMap_apply, mul_comm]
    ext i j
    simp only [fcol, hb, frobRight, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, Matrix.smul_mul, Matrix.mul_smul,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    ring
  simp only [hcol, Matrix.smul_kronecker]
  ext ⟨a, z⟩ ⟨b, y⟩
  simp only [Matrix.sum_apply, Matrix.smul_apply, kroneckerMap_apply, Matrix.single_apply, smul_eq_mul]
  rw [Finset.sum_eq_single y (fun y' _ hy => Finset.sum_eq_zero fun z' _ => by
      simp only [hy, and_false, ite_false, mul_zero]) (by simp),
    Finset.sum_eq_single z (fun z' _ hz => by simp only [hz, false_and, ite_false, mul_zero]) (by simp)]
  simp only [and_self, ite_true, mul_one]
  ring

theorem indMat_add_mat (m' : Matrix X' (X' × X') ℂ) (η : Matrix X Unit ℂ) (K : Matrix X' X ℂ)
    (f g : Matrix (X × Z) (X × Y) ℂ) : indMat m' η K (f + g) = indMat m' η K f + indMat m' η K g := by
  unfold indMat
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun z _ => ?_
  have hf : fcol η (f + g) z y = fcol η f z y + fcol η g z y := by
    unfold fcol blockAt
    rw [← Matrix.add_mul]
    congr 1
  have hr : ∀ a b : Matrix X' Unit ℂ, frobRight m' (a + b) = frobRight m' a + frobRight m' b := by
    intro a b; ext i j; simp [frobRight, Finset.sum_add_distrib, mul_add]
  rw [hf, Matrix.mul_add, hr, Matrix.add_kronecker]

theorem indMat_sum_mat {ι : Type} (m' : Matrix X' (X' × X') ℂ) (η : Matrix X Unit ℂ) (K : Matrix X' X ℂ)
    (s : Finset ι) (f : ι → Matrix (X × Z) (X × Y) ℂ) :
    indMat m' η K (∑ i ∈ s, f i) = ∑ i ∈ s, indMat m' η K (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      simp only [Finset.sum_empty]
      unfold indMat
      refine Finset.sum_eq_zero fun y _ => Finset.sum_eq_zero fun z _ => ?_
      have : frobRight m' (K * fcol η (0 : Matrix (X × Z) (X × Y) ℂ) z y) = 0 := by
        have h0 : blockAt (0 : Matrix (X × Z) (X × Y) ℂ) z y = 0 := by ext a b; simp [blockAt]
        ext i j; simp [frobRight, fcol, h0]
      rw [this, Matrix.zero_kronecker]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, indMat_add_mat, ih]

variable {N Bt G : Type} [Fintype N] [DecidableEq N] [Fintype Bt] [DecidableEq Bt] [Fintype G] [DecidableEq G]

/-- An operator `Q ⊗ L` carried past a wire by a passage `c` is `c^* (1 ⊗ Q) c ⊗ L`. -/
theorem carried_kron (c : Matrix (Bt × N) (N × Bt) ℂ) (Q : Matrix N N ℂ) (L : Matrix Bt Bt ℂ) :
    (cᴴ ⊗ₖ (1 : Matrix Bt Bt ℂ)) *
        ((1 : Matrix Bt Bt ℂ) ⊗ₖ (Q ⊗ₖ L)).submatrix (Equiv.prodAssoc _ _ _) (Equiv.prodAssoc _ _ _) *
        (c ⊗ₖ (1 : Matrix Bt Bt ℂ)) =
      (cᴴ * ((1 : Matrix Bt Bt ℂ) ⊗ₖ Q) * c) ⊗ₖ L := by
  have e : ((1 : Matrix Bt Bt ℂ) ⊗ₖ (Q ⊗ₖ L)).submatrix (Equiv.prodAssoc _ _ _) (Equiv.prodAssoc _ _ _) =
      ((1 : Matrix Bt Bt ℂ) ⊗ₖ Q) ⊗ₖ L := by
    ext ⟨⟨a, b⟩, t⟩ ⟨⟨a', b'⟩, t'⟩
    simp [kroneckerMap_apply, mul_assoc]
  rw [e, ← Matrix.mul_kronecker_mul, Matrix.one_mul, ← Matrix.mul_kronecker_mul, Matrix.mul_one]

theorem carried_sum {ι : Type} (c : Matrix (Bt × N) (N × Bt) ℂ) (s : Finset ι)
    (X : ι → Matrix (N × Bt) (N × Bt) ℂ) :
    (cᴴ ⊗ₖ (1 : Matrix Bt Bt ℂ)) *
        ((1 : Matrix Bt Bt ℂ) ⊗ₖ (∑ i ∈ s, X i)).submatrix (Equiv.prodAssoc _ _ _) (Equiv.prodAssoc _ _ _) *
        (c ⊗ₖ (1 : Matrix Bt Bt ℂ)) =
      ∑ i ∈ s, (cᴴ ⊗ₖ (1 : Matrix Bt Bt ℂ)) *
        ((1 : Matrix Bt Bt ℂ) ⊗ₖ X i).submatrix (Equiv.prodAssoc _ _ _) (Equiv.prodAssoc _ _ _) *
        (c ⊗ₖ (1 : Matrix Bt Bt ℂ)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih]
      have hs : ∀ A B : Matrix (Bt × (N × Bt)) (Bt × (N × Bt)) ℂ,
          (A + B).submatrix (Equiv.prodAssoc Bt N Bt) (Equiv.prodAssoc Bt N Bt) =
            A.submatrix (Equiv.prodAssoc Bt N Bt) (Equiv.prodAssoc Bt N Bt) +
              B.submatrix (Equiv.prodAssoc Bt N Bt) (Equiv.prodAssoc Bt N Bt) := fun _ _ => rfl
      rw [Matrix.kronecker_add, hs, Matrix.mul_add, Matrix.add_mul]

/-- **Two lifts at one place, tensored over `𝒩`, lie wholly in the balanced part** (the print, Step 8; (11c),
(15.bundlesum)): for `Θ = Σ_g Q_g ⊗ l_g` with orthogonal `l_g` and idempotent `r_g`, if the right action of every
`Q_g` carried through the passage `c` is, on `Θ`, the right label `r_g`, then the product of `Θ` with `Θ` carried past
the first factor is fixed by the balance `Σ_g (1 ⊗ r_g) ⊗ l_g`. -/
theorem pair_balance_of_reads (c : Matrix (Bt × N) (N × Bt) ℂ)
    (Q : G → Matrix N N ℂ) (lg rg : G → Matrix Bt Bt ℂ)
    (hl : ∀ g h, lg g * lg h = if g = h then lg g else 0) (hr : ∀ g, rg g * rg g = rg g)
    (hKF : ∀ g, (∑ g', Q g' ⊗ₖ lg g') * (cᴴ * ((1 : Matrix Bt Bt ℂ) ⊗ₖ Q g) * c) =
      (∑ g', Q g' ⊗ₖ lg g') * ((1 : Matrix N N ℂ) ⊗ₖ rg g)) :
    (((∑ g', Q g' ⊗ₖ lg g') ⊗ₖ (1 : Matrix Bt Bt ℂ)) *
        ((cᴴ ⊗ₖ (1 : Matrix Bt Bt ℂ)) *
          ((1 : Matrix Bt Bt ℂ) ⊗ₖ (∑ g', Q g' ⊗ₖ lg g')).submatrix (Equiv.prodAssoc _ _ _) (Equiv.prodAssoc _ _ _) *
          (c ⊗ₖ (1 : Matrix Bt Bt ℂ)))) *
        (∑ h, ((1 : Matrix N N ℂ) ⊗ₖ rg h) ⊗ₖ lg h) =
      ((∑ g', Q g' ⊗ₖ lg g') ⊗ₖ (1 : Matrix Bt Bt ℂ)) *
        ((cᴴ ⊗ₖ (1 : Matrix Bt Bt ℂ)) *
          ((1 : Matrix Bt Bt ℂ) ⊗ₖ (∑ g', Q g' ⊗ₖ lg g')).submatrix (Equiv.prodAssoc _ _ _) (Equiv.prodAssoc _ _ _) *
          (c ⊗ₖ (1 : Matrix Bt Bt ℂ))) := by
  set Θ := ∑ g', Q g' ⊗ₖ lg g'
  have hA : (cᴴ ⊗ₖ (1 : Matrix Bt Bt ℂ)) *
      ((1 : Matrix Bt Bt ℂ) ⊗ₖ Θ).submatrix (Equiv.prodAssoc _ _ _) (Equiv.prodAssoc _ _ _) *
      (c ⊗ₖ (1 : Matrix Bt Bt ℂ)) = ∑ g, (cᴴ * ((1 : Matrix Bt Bt ℂ) ⊗ₖ Q g) * c) ⊗ₖ lg g := by
    simp only [Θ, carried_sum, carried_kron]
  have hP : (Θ ⊗ₖ (1 : Matrix Bt Bt ℂ)) * ∑ g, (cᴴ * ((1 : Matrix Bt Bt ℂ) ⊗ₖ Q g) * c) ⊗ₖ lg g =
      ∑ g, (Θ * (cᴴ * ((1 : Matrix Bt Bt ℂ) ⊗ₖ Q g) * c)) ⊗ₖ lg g := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun g _ => ?_
    rw [← Matrix.mul_kronecker_mul, Matrix.one_mul]
  rw [hA, hP, Finset.sum_mul]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [Finset.mul_sum, Finset.sum_eq_single g]
  · rw [← Matrix.mul_kronecker_mul, hl]
    simp only [↓reduceIte]
    rw [hKF, Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, Matrix.one_mul, hr]
  · intro h _ hh
    rw [← Matrix.mul_kronecker_mul, hl]
    simp only [Ne.symm hh, ↓reduceIte, Matrix.kronecker_zero]
  · simp

/-- `pair_balance_of_reads` for a part and a balance given by their expansions. -/
theorem pair_balance_of_reads' (c : Matrix (Bt × N) (N × Bt) ℂ) (Θ : Matrix (N × Bt) (N × Bt) ℂ)
    (Bal : Matrix ((N × Bt) × Bt) ((N × Bt) × Bt) ℂ)
    (Q : G → Matrix N N ℂ) (lg rg : G → Matrix Bt Bt ℂ) (hΘ : Θ = ∑ g, Q g ⊗ₖ lg g)
    (hB : Bal = ∑ h, ((1 : Matrix N N ℂ) ⊗ₖ rg h) ⊗ₖ lg h)
    (hl : ∀ g h, lg g * lg h = if g = h then lg g else 0) (hr : ∀ g, rg g * rg g = rg g)
    (hKF : ∀ g, Θ * (cᴴ * ((1 : Matrix Bt Bt ℂ) ⊗ₖ Q g) * c) = Θ * ((1 : Matrix N N ℂ) ⊗ₖ rg g)) :
    ((Θ ⊗ₖ (1 : Matrix Bt Bt ℂ)) *
        ((cᴴ ⊗ₖ (1 : Matrix Bt Bt ℂ)) *
          ((1 : Matrix Bt Bt ℂ) ⊗ₖ Θ).submatrix (Equiv.prodAssoc _ _ _) (Equiv.prodAssoc _ _ _) *
          (c ⊗ₖ (1 : Matrix Bt Bt ℂ)))) * Bal =
      (Θ ⊗ₖ (1 : Matrix Bt Bt ℂ)) *
        ((cᴴ ⊗ₖ (1 : Matrix Bt Bt ℂ)) *
          ((1 : Matrix Bt Bt ℂ) ⊗ₖ Θ).submatrix (Equiv.prodAssoc _ _ _) (Equiv.prodAssoc _ _ _) *
          (c ⊗ₖ (1 : Matrix Bt Bt ℂ))) := by
  subst hΘ hB
  exact pair_balance_of_reads c Q lg rg hl hr hKF

/-- A matrix that multiplies the first factor on the right is left-linear. -/
theorem leftLin_of_rightForm {Y : Type} [Fintype Y] [DecidableEq Y] (m : Matrix N (N × N) ℂ)
    (hA : ∀ i a b c, ∑ t, m i (t, c) * m t (a, b) = ∑ t, m i (a, t) * m t (b, c))
    (Cc : N → Matrix Y Y ℂ) :
    SymPlGH.Evaluation.Odd.Fine.LeftLin m (Matrix.of fun (p q : N × Y) => ∑ s, m p.1 (q.1, s) * Cc s p.2 q.2) := by
  intro a
  ext ⟨i, y⟩ ⟨j, y'⟩
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.of_apply, Matrix.kroneckerMap_apply, Matrix.one_apply,
    SymPlGH.Evaluation.Odd.Structure.frobeniusLeftAction_apply, mul_ite, mul_one, mul_zero, ite_mul, zero_mul,
    Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  simp only [Finset.sum_mul, Finset.mul_sum]
  calc ∑ x, ∑ k, ∑ t, m i (x, t) * Cc t y y' * (m x (k, j) * a k ())
      = ∑ t, ∑ k, ∑ x, m i (x, t) * Cc t y y' * (m x (k, j) * a k ()) := by
        calc _ = ∑ x, ∑ t, ∑ k, m i (x, t) * Cc t y y' * (m x (k, j) * a k ()) :=
              Finset.sum_congr rfl fun x _ => Finset.sum_comm
          _ = ∑ t, ∑ x, ∑ k, m i (x, t) * Cc t y y' * (m x (k, j) * a k ()) := Finset.sum_comm
          _ = _ := Finset.sum_congr rfl fun t _ => Finset.sum_comm
    _ = ∑ t, ∑ k, (∑ x, m i (k, x) * m x (j, t)) * a k () * Cc t y y' := by
        refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun k _ => ?_
        rw [← hA i k j t, Finset.sum_mul, Finset.sum_mul]
        exact Finset.sum_congr rfl fun x _ => by ring
    _ = ∑ t, ∑ k, ∑ x, m i (k, x) * a k () * (m x (j, t) * Cc t y y') := by
        refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun k _ => ?_
        rw [Finset.sum_mul, Finset.sum_mul]
        exact Finset.sum_congr rfl fun x _ => by ring
    _ = ∑ x, ∑ t, ∑ k, m i (k, x) * a k () * (m x (j, t) * Cc t y y') := by
        calc _ = ∑ t, ∑ x, ∑ k, m i (k, x) * a k () * (m x (j, t) * Cc t y y') :=
              Finset.sum_congr rfl fun t _ => Finset.sum_comm
          _ = _ := Finset.sum_comm

/-- **Transport of the reading of the right labels along a chain** `K`: if `c (K ⊗ 1) = (1 ⊗ K) P` for unitaries
`c`, `P`, `Θ′ (K ⊗ 1) = (K ⊗ 1) Θ`, `Q′ K = K S`, and `Θ P^* (1 ⊗ S) P = Θ (1 ⊗ r)`, then
`(Θ′ c^* (1 ⊗ Q′) c - Θ′ (1 ⊗ r)) (K ⊗ 1) = 0`. -/
theorem reads_transport {X X' Bb : Type} [Fintype X] [DecidableEq X] [Fintype X'] [DecidableEq X'] [Fintype Bb]
    [DecidableEq Bb] (K : Matrix X' X ℂ) (c : Matrix (Bb × X') (X' × Bb) ℂ) (P : Matrix (Bb × X) (X × Bb) ℂ)
    (hc : cᴴ * c = 1) (hP : P * Pᴴ = 1)
    (hcK : c * (K ⊗ₖ (1 : Matrix Bb Bb ℂ)) = ((1 : Matrix Bb Bb ℂ) ⊗ₖ K) * P)
    (Θ' : Matrix (X' × Bb) (X' × Bb) ℂ) (Θ : Matrix (X × Bb) (X × Bb) ℂ)
    (hΘ : Θ' * (K ⊗ₖ (1 : Matrix Bb Bb ℂ)) = (K ⊗ₖ (1 : Matrix Bb Bb ℂ)) * Θ)
    (Q' : Matrix X' X' ℂ) (S : Matrix X X ℂ) (hQ : Q' * K = K * S) (r : Matrix Bb Bb ℂ)
    (hco : Θ * (Pᴴ * ((1 : Matrix Bb Bb ℂ) ⊗ₖ S) * P) = Θ * ((1 : Matrix X X ℂ) ⊗ₖ r)) :
    (Θ' * (cᴴ * ((1 : Matrix Bb Bb ℂ) ⊗ₖ Q') * c) - Θ' * ((1 : Matrix X' X' ℂ) ⊗ₖ r)) *
      (K ⊗ₖ (1 : Matrix Bb Bb ℂ)) = 0 := by
  have hK1 : cᴴ * ((1 : Matrix Bb Bb ℂ) ⊗ₖ K) = (K ⊗ₖ (1 : Matrix Bb Bb ℂ)) * Pᴴ := by
    have e : cᴴ * ((1 : Matrix Bb Bb ℂ) ⊗ₖ K) * P = K ⊗ₖ (1 : Matrix Bb Bb ℂ) := by
      rw [Matrix.mul_assoc, ← hcK, ← Matrix.mul_assoc, hc, Matrix.one_mul]
    calc cᴴ * ((1 : Matrix Bb Bb ℂ) ⊗ₖ K) = cᴴ * ((1 : Matrix Bb Bb ℂ) ⊗ₖ K) * P * Pᴴ := by
          rw [Matrix.mul_assoc _ P, hP, Matrix.mul_one]
      _ = _ := by rw [e]
  have hQ1 : ((1 : Matrix Bb Bb ℂ) ⊗ₖ Q') * ((1 : Matrix Bb Bb ℂ) ⊗ₖ K) =
      ((1 : Matrix Bb Bb ℂ) ⊗ₖ K) * ((1 : Matrix Bb Bb ℂ) ⊗ₖ S) := by
    rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, hQ]
  have hr1 : ((1 : Matrix X' X' ℂ) ⊗ₖ r) * (K ⊗ₖ (1 : Matrix Bb Bb ℂ)) =
      (K ⊗ₖ (1 : Matrix Bb Bb ℂ)) * ((1 : Matrix X X ℂ) ⊗ₖ r) := by
    rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one, Matrix.one_mul,
      Matrix.mul_one]
  rw [Matrix.sub_mul, sub_eq_zero]
  calc Θ' * (cᴴ * ((1 : Matrix Bb Bb ℂ) ⊗ₖ Q') * c) * (K ⊗ₖ (1 : Matrix Bb Bb ℂ))
      = Θ' * (cᴴ * (((1 : Matrix Bb Bb ℂ) ⊗ₖ Q') * ((1 : Matrix Bb Bb ℂ) ⊗ₖ K)) * P) := by
        simp only [Matrix.mul_assoc, hcK]
    _ = Θ' * ((K ⊗ₖ (1 : Matrix Bb Bb ℂ)) * (Pᴴ * ((1 : Matrix Bb Bb ℂ) ⊗ₖ S) * P)) := by
        rw [hQ1, ← Matrix.mul_assoc cᴴ, hK1]
        simp only [Matrix.mul_assoc]
    _ = (K ⊗ₖ (1 : Matrix Bb Bb ℂ)) * (Θ * (Pᴴ * ((1 : Matrix Bb Bb ℂ) ⊗ₖ S) * P)) := by
        rw [← Matrix.mul_assoc, hΘ, Matrix.mul_assoc]
    _ = (K ⊗ₖ (1 : Matrix Bb Bb ℂ)) * (Θ * ((1 : Matrix X X ℂ) ⊗ₖ r)) := by rw [hco]
    _ = Θ' * ((1 : Matrix X' X' ℂ) ⊗ₖ r) * (K ⊗ₖ (1 : Matrix Bb Bb ℂ)) := by
        rw [Matrix.mul_assoc Θ', hr1, ← Matrix.mul_assoc Θ', hΘ, Matrix.mul_assoc]

/-- **Two lifts at different places, tensored over `𝒩`, are killed by the balance**: when on `Θ = Σ_g Q_g ⊗ l_g` the
right action of every `Q_g` carried through `c` is the right label `r_g`, and `Q_g Q′_g = 0`, the balance
`Σ_g (1 ⊗ r_g) ⊗ l_g` kills the product of `Θ` with `Θ′ = Σ_g Q′_g ⊗ l_g` carried past the first factor. -/
theorem pair_vanish_of_reads (c : Matrix (Bt × N) (N × Bt) ℂ) (hcc : c * cᴴ = 1)
    (Q Q2 : G → Matrix N N ℂ) (lg rg : G → Matrix Bt Bt ℂ)
    (hl : ∀ g h, lg g * lg h = if g = h then lg g else 0) (hlr : ∀ g h, rg h * lg g = lg g * rg h)
    (hKF : ∀ g, (∑ g', Q g' ⊗ₖ lg g') * (cᴴ * ((1 : Matrix Bt Bt ℂ) ⊗ₖ Q g) * c) =
      (∑ g', Q g' ⊗ₖ lg g') * ((1 : Matrix N N ℂ) ⊗ₖ rg g))
    (hQQ : ∀ g, Q g * Q2 g = 0) :
    (∑ h, ((1 : Matrix N N ℂ) ⊗ₖ rg h) ⊗ₖ lg h) *
      (((∑ g', Q g' ⊗ₖ lg g') ⊗ₖ (1 : Matrix Bt Bt ℂ)) * ((cᴴ ⊗ₖ (1 : Matrix Bt Bt ℂ)) *
        ((1 : Matrix Bt Bt ℂ) ⊗ₖ (∑ g', Q2 g' ⊗ₖ lg g')).submatrix (Equiv.prodAssoc _ _ _) (Equiv.prodAssoc _ _ _) *
        (c ⊗ₖ (1 : Matrix Bt Bt ℂ)))) = 0 := by
  set Θ := ∑ g', Q g' ⊗ₖ lg g'
  have hA : ((cᴴ ⊗ₖ (1 : Matrix Bt Bt ℂ)) *
        ((1 : Matrix Bt Bt ℂ) ⊗ₖ (∑ g', Q2 g' ⊗ₖ lg g')).submatrix (Equiv.prodAssoc _ _ _) (Equiv.prodAssoc _ _ _) *
        (c ⊗ₖ (1 : Matrix Bt Bt ℂ))) = ∑ g, (cᴴ * ((1 : Matrix Bt Bt ℂ) ⊗ₖ Q2 g) * c) ⊗ₖ lg g := by
    simp only [carried_sum, carried_kron]
  have hP : (Θ ⊗ₖ (1 : Matrix Bt Bt ℂ)) * ∑ g, (cᴴ * ((1 : Matrix Bt Bt ℂ) ⊗ₖ Q2 g) * c) ⊗ₖ lg g =
      ∑ g, (Θ * (cᴴ * ((1 : Matrix Bt Bt ℂ) ⊗ₖ Q2 g) * c)) ⊗ₖ lg g := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun g _ => ?_
    rw [← Matrix.mul_kronecker_mul, Matrix.one_mul]
  have hrΘ : ∀ g, ((1 : Matrix N N ℂ) ⊗ₖ rg g) * Θ = Θ * ((1 : Matrix N N ℂ) ⊗ₖ rg g) := by
    intro g
    simp only [Θ, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun g' _ => ?_
    rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one, hlr]
  rw [hA, hP, Finset.sum_mul]
  refine Finset.sum_eq_zero fun h _ => ?_
  rw [Finset.mul_sum, Finset.sum_eq_single h]
  · rw [← Matrix.mul_kronecker_mul, hl]
    simp only [↓reduceIte]
    rw [← Matrix.mul_assoc, hrΘ, ← hKF]
    have e : cᴴ * ((1 : Matrix Bt Bt ℂ) ⊗ₖ Q h) * c * (cᴴ * ((1 : Matrix Bt Bt ℂ) ⊗ₖ Q2 h) * c) = 0 := by
      calc _ = cᴴ * (((1 : Matrix Bt Bt ℂ) ⊗ₖ Q h) * (c * cᴴ) * ((1 : Matrix Bt Bt ℂ) ⊗ₖ Q2 h)) * c := by
            simp only [Matrix.mul_assoc]
        _ = 0 := by
            rw [hcc, Matrix.mul_one, ← Matrix.mul_kronecker_mul, hQQ, Matrix.mul_one, Matrix.kronecker_zero,
              Matrix.mul_zero, Matrix.zero_mul]
    rw [Matrix.mul_assoc, e, Matrix.mul_zero, Matrix.zero_kronecker]
  · intro g _ hg
    rw [← Matrix.mul_kronecker_mul, hl]
    simp only [Ne.symm hg, ↓reduceIte, Matrix.kronecker_zero]
  · simp

/-- `pair_vanish_of_reads` for parts and a balance given by their expansions. -/
theorem pair_vanish_of_reads' (c : Matrix (Bt × N) (N × Bt) ℂ) (hcc : c * cᴴ = 1) (Θ Θ2 : Matrix (N × Bt) (N × Bt) ℂ)
    (Bal : Matrix ((N × Bt) × Bt) ((N × Bt) × Bt) ℂ)
    (Q Q2 : G → Matrix N N ℂ) (lg rg : G → Matrix Bt Bt ℂ) (hΘ : Θ = ∑ g, Q g ⊗ₖ lg g)
    (hΘ2 : Θ2 = ∑ g, Q2 g ⊗ₖ lg g) (hB : Bal = ∑ h, ((1 : Matrix N N ℂ) ⊗ₖ rg h) ⊗ₖ lg h)
    (hl : ∀ g h, lg g * lg h = if g = h then lg g else 0) (hlr : ∀ g h, rg h * lg g = lg g * rg h)
    (hKF : ∀ g, Θ * (cᴴ * ((1 : Matrix Bt Bt ℂ) ⊗ₖ Q g) * c) = Θ * ((1 : Matrix N N ℂ) ⊗ₖ rg g))
    (hQQ : ∀ g, Q g * Q2 g = 0) :
    Bal * ((Θ ⊗ₖ (1 : Matrix Bt Bt ℂ)) * ((cᴴ ⊗ₖ (1 : Matrix Bt Bt ℂ)) *
        ((1 : Matrix Bt Bt ℂ) ⊗ₖ Θ2).submatrix (Equiv.prodAssoc _ _ _) (Equiv.prodAssoc _ _ _) *
        (c ⊗ₖ (1 : Matrix Bt Bt ℂ)))) = 0 := by
  subst hΘ hΘ2 hB
  exact pair_vanish_of_reads c hcc Q Q2 lg rg hl hlr hKF hQQ

end Abstract

section Bundle

open SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily
  SymPlGH.Evaluation.Odd SymPlGH.TwoSorted SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Typed
  SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Codes

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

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
  (lxfer : LocalToFine D period M.X hl hr)
  {pc : (shoreFamily M).Tup bundleSort → ℂ} (hpc : IsPlace M bundleSort pc)

set_option quotPrecheck false in
set_option hygiene false in
local notation "Fp" => jointFamily lxfer (partCFamily M xfer roots conj keep positive d hpc)

set_option quotPrecheck false in
set_option hygiene false in
local notation "HA" => (zeroAlgCode M xfer roots conj keep positive d hpc).H

variable {Cs : (Fp).Coords} {k : ℕ} (R : Cs.FrameResolution k)

set_option quotPrecheck false in
set_option hygiene false in
local notation "BA" => gradeZeroAlgBundle M xfer roots conj keep positive d hpc

set_option quotPrecheck false in
set_option hygiene false in
local notation "Dc" => Codes.FrameChain.frameChainOf (shoreFamily M)
  (bundleFamily lxfer (partCFamily M xfer roots conj keep positive d hpc))
  (bundleMixed lxfer (partCFamily M xfer roots conj keep positive d hpc)) Cs O R

set_option quotPrecheck false in
set_option hygiene false in
local notation "lA" => zeroAlgBimL M xfer roots conj keep positive d hpc

set_option quotPrecheck false in
set_option hygiene false in
local notation "rA" => zeroAlgBimR M xfer roots conj keep positive d hpc

/-- **The place projection `R_{γ_l(e_a) γ_r(e_b)}` of the coarse numbering, realised in `𝒩`**: the right
multiplication by its chained value at the unit. -/
def placeRight (O : OuterOpening (shoreFamily M)) (l r : Fin (O.n + 2)) (a : (shoreFamily M).X false)
    (b : (shoreFamily M).X true) : Matrix (Fin k) (Fin k) ℂ :=
  SymPlGH.Evaluation.Odd.Fine.frobRight (Cs.compMul R.ι)
    ((Dc).K * ((O.res.slotRight ⟨true, b⟩ r * O.res.slotRight ⟨false, a⟩ l) * O.res.unitCol))

set_option maxHeartbeats 1600000 in
/-- **`Θ′_c = Σ_(a,b) R′_(a,b) ⊗ l(e_(a,b))`**: the realised part at a place is the sum of the realised place
projections beside the left labels. -/
theorem zeroAlgTheta_eq_sum (O : OuterOpening (shoreFamily M)) (l r : Fin (O.n + 2)) :
    zeroAlgTheta M xfer roots conj keep positive d lxfer hpc R O l r =
      ∑ a, ∑ b, placeRight M xfer roots conj keep positive d lxfer hpc R O l r a b ⊗ₖ
        lA (bundlePoint (F := shoreFamily M) a b) := by
  unfold zeroAlgTheta numTheta SymPlGH.Evaluation.Odd.Fine.RefChain.realizeMat
  rw [indMat_sum_mat]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [indMat_sum_mat]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [indMat_kron_mat]
  rfl

/-- **The lift at a place reads the right label through the passage** (the right-module half of (15.bundleplace),
in `𝒩`): on `Θ′_c`, the right action of every realised place projection, carried through the passage of `𝒩` through
`𝔄̲`, is the right action of the corresponding point of `𝒪`. -/
def ThetaReadsRight (O : OuterOpening (shoreFamily M)) (l r : Fin (O.n + 2)) : Prop :=
  ∀ (a : (shoreFamily M).X false) (b : (shoreFamily M).X true),
    HMul.hMul (zeroAlgTheta M xfer roots conj keep positive d lxfer hpc R O l r)
        (HMul.hMul (HMul.hMul (bundleObjectPass R (BA))ᴴ
          (show Matrix ((BA).L × Fin k) ((BA).L × Fin k) ℂ from
            (1 : Matrix (BA).L (BA).L ℂ) ⊗ₖ placeRight M xfer roots conj keep positive d lxfer hpc R O l r a b))
          (bundleObjectPass R (BA))) =
      HMul.hMul (zeroAlgTheta M xfer roots conj keep positive d lxfer hpc R O l r)
        ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ rA (bundlePoint (F := shoreFamily M) a b))

set_option maxHeartbeats 1600000 in
theorem zeroAlgTheta_eq_sum_pairs (O : OuterOpening (shoreFamily M)) (l r : Fin (O.n + 2)) :
    zeroAlgTheta M xfer roots conj keep positive d lxfer hpc R O l r =
      ∑ p : (shoreFamily M).X false × (shoreFamily M).X true,
        placeRight M xfer roots conj keep positive d lxfer hpc R O l r p.1 p.2 ⊗ₖ
          lA (bundlePoint (F := shoreFamily M) p.1 p.2) := by
  rw [zeroAlgTheta_eq_sum]
  exact (Fintype.sum_prod_type' _).symm

set_option maxHeartbeats 1600000 in
/-- The balance over `𝒪`, summed over the pairs of a coarse class of rows and a coarse class of columns. -/
theorem zeroAlgBal_eq_sum_pairs :
    (∑ g, ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ rA (Pi.single g 1)) ⊗ₖ lA (Pi.single g 1)) =
      ∑ p : (shoreFamily M).X false × (shoreFamily M).X true,
        ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ rA (bundlePoint (F := shoreFamily M) p.1 p.2)) ⊗ₖ
          lA (bundlePoint (F := shoreFamily M) p.1 p.2) := by
  rw [← sum_bundleMk (F := shoreFamily M), ← Fintype.sum_prod_type']
  refine Finset.sum_congr rfl fun p _ => ?_
  simp only [bundlePoint_single]

set_option maxHeartbeats 1600000 in
/-- The left actions of the points of `𝒪` on `𝔄̲` are orthogonal idempotents. -/
theorem zeroAlgBimL_points_orth (p p' : (shoreFamily M).X false × (shoreFamily M).X true) :
    lA (bundlePoint (F := shoreFamily M) p.1 p.2) * lA (bundlePoint (F := shoreFamily M) p'.1 p'.2) =
      if p = p' then lA (bundlePoint (F := shoreFamily M) p.1 p.2) else 0 := by
  have h := bundleAct_mul (BA).base.Λ.bim (shoreFamily_mixedLiteral M) p.1 p'.1 p.2 p'.2
  change (BA).base.Λ.bim.l _ * (BA).base.Λ.bim.l _ = _
  rw [h]
  by_cases hp : p = p'
  · subst hp
    simp only [and_self, ↓reduceIte]
    rfl
  · have : ¬ (p.1 = p'.1 ∧ p.2 = p'.2) := fun h' => hp (Prod.ext h'.1 h'.2)
    simp only [this, hp, ↓reduceIte]

set_option maxHeartbeats 1600000 in
/-- The right action of a point of `𝒪` on `𝔄̲` is idempotent. -/
theorem zeroAlgBimR_point_idem (p : (shoreFamily M).X false × (shoreFamily M).X true) :
    rA (bundlePoint (F := shoreFamily M) p.1 p.2) * rA (bundlePoint (F := shoreFamily M) p.1 p.2) =
      rA (bundlePoint (F := shoreFamily M) p.1 p.2) := by
  change (BA).base.Λ.bim.r _ * (BA).base.Λ.bim.r _ = (BA).base.Λ.bim.r _
  rw [← (BA).base.Λ.bim.r_mul]
  change (BA).base.Λ.bim.r ((shoreFamily M).frameProd bundleSort _ _) = _
  rw [bundlePoint_mul (shoreFamily_mixedLiteral M)]
  simp only [and_self, ↓reduceIte]

set_option maxHeartbeats 3200000 in
/-- **The lift at a place, carried past itself, lies in the balanced part** (the print, Step 8: the product over `𝒩`
of two lifts at one place lies wholly in the part where the labels are equal). -/
theorem zeroAlgTheta_pair_balance (O : OuterOpening (shoreFamily M)) (l r : Fin (O.n + 2))
    (hKF : ThetaReadsRight M xfer roots conj keep positive d lxfer hpc R O l r) :
    HMul.hMul (HMul.hMul (zeroAlgTheta M xfer roots conj keep positive d lxfer hpc R O l r ⊗ₖ (1 : Matrix HA HA ℂ))
        (afterBundle R (BA) (zeroAlgTheta M xfer roots conj keep positive d lxfer hpc R O l r)))
        (∑ g, ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ rA (Pi.single g 1)) ⊗ₖ lA (Pi.single g 1)) =
      HMul.hMul (zeroAlgTheta M xfer roots conj keep positive d lxfer hpc R O l r ⊗ₖ (1 : Matrix HA HA ℂ))
        (afterBundle R (BA) (zeroAlgTheta M xfer roots conj keep positive d lxfer hpc R O l r)) := by
  kernel_exact pair_balance_of_reads' (N := Fin k) (Bt := HA)
    (G := (shoreFamily M).X false × (shoreFamily M).X true) (bundleObjectPass R (BA))
    (zeroAlgTheta M xfer roots conj keep positive d lxfer hpc R O l r)
    (∑ g, ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ rA (Pi.single g 1)) ⊗ₖ lA (Pi.single g 1))
    (fun p : (shoreFamily M).X false × (shoreFamily M).X true =>
      placeRight M xfer roots conj keep positive d lxfer hpc R O l r p.1 p.2)
    (fun p : (shoreFamily M).X false × (shoreFamily M).X true => lA (bundlePoint (F := shoreFamily M) p.1 p.2))
    (fun p : (shoreFamily M).X false × (shoreFamily M).X true => rA (bundlePoint (F := shoreFamily M) p.1 p.2))
    (zeroAlgTheta_eq_sum_pairs M xfer roots conj keep positive d lxfer hpc R O l r)
    (zeroAlgBal_eq_sum_pairs M xfer roots conj keep positive d hpc (k := k))
    (zeroAlgBimL_points_orth M xfer roots conj keep positive d hpc)
    (zeroAlgBimR_point_idem M xfer roots conj keep positive d hpc) (fun p => hKF p.1 p.2)

set_option quotPrecheck false in
set_option hygiene false in
local notation "WU" => ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ zeroAlgU M xfer roots conj keep positive d hpc)

set_option quotPrecheck false in
set_option hygiene false in
local notation "SP" => zeroAlgPairSplit M xfer roots conj keep positive d hpc

set_option maxHeartbeats 1600000 in
/-- **The balance `1 ⊗ U U^*`, read on `(𝒩 ⊗ 𝔄̲) ⊗ 𝔄̲`**: `Σ_g (1 ⊗ r(e_g)) ⊗ l(e_g)`. -/
theorem zeroAlgBal_split :
    WU * (WU)ᴴ = (∑ g, ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ rA (Pi.single g 1)) ⊗ₖ lA (Pi.single g 1)).submatrix SP SP := by
  rw [oneKron_zeroAlgU_balance M xfer roots conj keep positive d hpc, Fintype.sum_prod_type]
  simp only [coUnit_bundleSort M, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  ext a b
  simp only [Matrix.sum_apply, Matrix.submatrix_apply, Matrix.kroneckerMap_apply, Equiv.prodAssoc_symm_apply]

set_option maxHeartbeats 3200000 in
/-- **The same place, in the coordinates of the bundle of `𝔄 ⊗ 𝔄`** (the print, Step 8: the product over `𝒩` of two
lifts at one place lies wholly in the part where the labels are equal): the balance `1 ⊗ U U^*` fixes
`Θ′_c^{after} (Θ′_c ⊗ 1)`. -/
theorem zeroAlgTheta_pair_balance_split (O : OuterOpening (shoreFamily M)) (l r : Fin (O.n + 2))
    (hKF : ThetaReadsRight M xfer roots conj keep positive d lxfer hpc R O l r) :
    WU * (WU)ᴴ * (HMul.hMul (afterBundle R (BA) (zeroAlgTheta M xfer roots conj keep positive d lxfer hpc R O l r))
        (zeroAlgTheta M xfer roots conj keep positive d lxfer hpc R O l r ⊗ₖ (1 : Matrix HA HA ℂ))).submatrix SP SP =
      (HMul.hMul (afterBundle R (BA) (zeroAlgTheta M xfer roots conj keep positive d lxfer hpc R O l r))
        (zeroAlgTheta M xfer roots conj keep positive d lxfer hpc R O l r ⊗ₖ (1 : Matrix HA HA ℂ))).submatrix SP SP := by
  have h := zeroAlgTheta_pair_balance M xfer roots conj keep positive d lxfer hpc R O l r hKF
  have hΘ := ((zeroAlgTheta_facts M xfer roots conj keep positive d lxfer hpc R O).1 l r).2.1
  set Θ := zeroAlgTheta M xfer roots conj keep positive d lxfer hpc R O l r
  have hPh : (HMul.hMul (Θ ⊗ₖ (1 : Matrix HA HA ℂ)) (afterBundle R (BA) Θ))ᴴ =
      HMul.hMul (afterBundle R (BA) Θ) (Θ ⊗ₖ (1 : Matrix HA HA ℂ)) := by
    rw [Matrix.conjTranspose_mul, afterBundle_conjTranspose, hΘ, Matrix.conjTranspose_kronecker,
      Matrix.conjTranspose_one, hΘ]
  have key : (HMul.hMul (Θ ⊗ₖ (1 : Matrix HA HA ℂ)) (afterBundle R (BA) Θ)).submatrix SP SP * (WU * (WU)ᴴ) =
      (HMul.hMul (Θ ⊗ₖ (1 : Matrix HA HA ℂ)) (afterBundle R (BA) Θ)).submatrix SP SP := by
    rw [zeroAlgBal_split M xfer roots conj keep positive d hpc (k := k), Matrix.submatrix_mul_equiv, h]
  have hW : (WU * (WU)ᴴ)ᴴ = WU * (WU)ᴴ := by
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  have k2 := congrArg Matrix.conjTranspose key
  rw [Matrix.conjTranspose_mul, hW, Matrix.conjTranspose_submatrix, hPh] at k2
  exact k2

set_option maxHeartbeats 3200000 in
/-- **The lift at a place reads the right label through the passage, in `𝒩`** (the right-module half of
(15.bundleplace)): the reading at the coarse numbering (`CoarseThetaReadsRight`) carried along the chain of the
coarse numbering into `𝒩` (Lemma 15.67: the passage of `𝒩` through the bundle restricts to that of the coarse
numbering, and the parts at the places are realised along the chain). -/
theorem thetaReadsRight_of_coarse (O : OuterOpening (shoreFamily M)) (l r : Fin (O.n + 2))
    (hl : O.sort l = false) (hr : O.sort r = true)
    (hco : CoarseThetaReadsRight M xfer roots conj keep positive d hpc O (BA)) :
    ThetaReadsRight M xfer roots conj keep positive d lxfer hpc R O l r := by
  intro a b
  rw [← sub_eq_zero]
  set S : Matrix (Fin O.k) (Fin O.k) ℂ := O.res.slotRight ⟨true, b⟩ r * O.res.slotRight ⟨false, a⟩ l
  set V := bundleJointCarrier lxfer (partCFamily M xfer roots conj keep positive d hpc) (BA)
  have hρ : HMul.hMul (HMul.hMul (bundleObjectPass R (BA))ᴴ
      (show Matrix ((BA).L × Fin k) ((BA).L × Fin k) ℂ from
        (1 : Matrix (BA).L (BA).L ℂ) ⊗ₖ placeRight M xfer roots conj keep positive d lxfer hpc R O l r a b))
      (bundleObjectPass R (BA)) =
      SymPlGH.Paper.numberedRightAct (frobRegAlg R) (frobRefPass R V)
        (fun i => ((Dc).K * (S * O.res.unitCol)) i ()) := by
    rw [← SymPlGH.Paper.passRightAct_eq_numbered (frobRegAlg R) (frobRegAlg_assoc R) (frobRegAlg_mul_unit R)
      (frobRefPass R V) (passLeft_of_passMul (frobRegAlg R) (frobRefPass R V) (frobRefPass_productLaw R V))
      (frobRefPass_unit R V)]
    rfl
  have hSL : SymPlGH.Evaluation.Odd.Fine.LeftLin ((shoreFamily M).compMulOf O.sort O.res.ι)
      (S ⊗ₖ (1 : Matrix Unit Unit ℂ)) := by
    intro x
    have hc : ∀ (c : (shoreFamily M).Pt) (i : Fin (O.n + 2)),
        frobeniusLeftAction ((shoreFamily M).compMulOf O.sort O.res.ι) x * O.res.slotRight c i =
          O.res.slotRight c i * frobeniusLeftAction ((shoreFamily M).compMulOf O.sort O.res.ι) x := by
      intro c i
      rw [SlotResolution.slotRight, ← frobRight_eq_mul_insertRightUnit]
      exact leftAction_mul_frobRight O.res.specialDaggerFrobenius x _
    rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.mul_one]
    congr 1
    simp only [S]
    rw [Matrix.mul_assoc, ← hc ⟨false, a⟩ l, ← Matrix.mul_assoc, ← hc ⟨true, b⟩ r, Matrix.mul_assoc]
  have hQ : placeRight M xfer roots conj keep positive d lxfer hpc R O l r a b * (Dc).K = (Dc).K * S := by
    have hw := (Dc).realizeMat_wire hSL
    have hR : (Dc).realizeMat (S ⊗ₖ (1 : Matrix Unit Unit ℂ)) =
        placeRight M xfer roots conj keep positive d lxfer hpc R O l r a b ⊗ₖ (1 : Matrix Unit Unit ℂ) := by
      unfold SymPlGH.Evaluation.Odd.Fine.RefChain.realizeMat
      rw [indMat_kron_mat]
      rfl
    rw [hR, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.mul_one] at hw
    ext i j
    have := congrFun (congrFun hw (i, ())) (j, ())
    simpa [Matrix.kroneckerMap_apply] using this
  refine SymPlGH.Evaluation.Odd.Fine.eq_zero_of_leftLin_wire (Dc).laws (Dc).K (Dc).unit ?_ ?_
  · refine SymPlGH.Evaluation.Odd.Fine.leftLin_sub (SymPlGH.Evaluation.Odd.Fine.leftLin_mul ?_ ?_)
      (SymPlGH.Evaluation.Odd.Fine.leftLin_mul ?_ ?_)
    · rw [hρ]
      unfold SymPlGH.Paper.numberedRightAct
      exact leftLin_of_rightForm (N := Fin k) (Y := (BA).L) (Cs.compMul R.ι) (frobRegAlg_assoc R)
        (fun s y' y => ∑ t, (frobRefPass R V).cinv (s, y') (y, t) * ((Dc).K * (S * O.res.unitCol)) t ())
    · exact (Dc).leftLin_realizeMat _
    · exact SymPlGH.Evaluation.Odd.Fine.leftLin_one_kron _ _
    · exact (Dc).leftLin_realizeMat _
  · kernel_exact reads_transport (X := Fin O.k) (X' := Fin k) (Bb := (BA).L) (Dc).K (bundleObjectPass R (BA))
      ((shoreFamily M).compPass (bundleCodeCarrier M xfer roots conj keep positive d (BA)) O.sort O.res.ι)
      (bundleObjectPass_unitary R (BA)).1
      (O.res.compPass_unitary' (P := bundleCodeCarrier M xfer roots conj keep positive d (BA))).2
      (Codes.FrameChain.frameChainOf_pass (shoreFamily M) (bundleFamily lxfer (partCFamily M xfer roots conj keep positive d hpc))
        (bundleMixed lxfer (partCFamily M xfer roots conj keep positive d hpc)) Cs O R
        (bundleCodeCarrier M xfer roots conj keep positive d (BA)) V (fun _ => rfl))
      (zeroAlgTheta M xfer roots conj keep positive d lxfer hpc R O l r)
      (numTheta O.res (partBim M xfer roots conj keep positive d (BA)) l r)
      ((Dc).realizeMat_wire (numTheta_leftLin O.res (partBim M xfer roots conj keep positive d (BA)) l r))
      (placeRight M xfer roots conj keep positive d lxfer hpc R O l r a b) S hQ
      (rA (bundlePoint (F := shoreFamily M) a b)) (hco l r a b hl hr)

set_option maxHeartbeats 1600000 in
/-- **Two lifts at one place, tensored over `𝒩`, lie wholly in the balanced part** (the print, Step 8; (11c),
(15.bundlesum), (L2)): at every place `c = (l, r)` of the coarse numbering the balance `1 ⊗ U U^*` fixes
`Θ′_c^{after} (Θ′_c ⊗ 1)`. -/
theorem zeroAlgTheta_same_place (O : OuterOpening (shoreFamily M)) :
    ∀ l r : Fin (O.n + 2), O.sort l = false → O.sort r = true →
      WU * (WU)ᴴ *
          (HMul.hMul (afterBundle R (BA) (zeroAlgTheta M xfer roots conj keep positive d lxfer hpc R O l r))
            (zeroAlgTheta M xfer roots conj keep positive d lxfer hpc R O l r ⊗ₖ (1 : Matrix HA HA ℂ))).submatrix SP SP =
        (HMul.hMul (afterBundle R (BA) (zeroAlgTheta M xfer roots conj keep positive d lxfer hpc R O l r))
          (zeroAlgTheta M xfer roots conj keep positive d lxfer hpc R O l r ⊗ₖ (1 : Matrix HA HA ℂ))).submatrix SP SP :=
  fun l r hl hr => zeroAlgTheta_pair_balance_split M xfer roots conj keep positive d lxfer hpc R O l r
    (thetaReadsRight_of_coarse M xfer roots conj keep positive d lxfer hpc R O l r hl hr
      (coarseThetaReadsRight_holds M xfer roots conj keep positive d lxfer hpc O (BA)))

set_option maxHeartbeats 1600000 in
/-- The realised place projection intertwines the chain: `R′_(a,b) K = K S_(a,b)`. -/
theorem placeRight_mul_K (O : OuterOpening (shoreFamily M)) (l r : Fin (O.n + 2)) (a : (shoreFamily M).X false)
    (b : (shoreFamily M).X true) :
    placeRight M xfer roots conj keep positive d lxfer hpc R O l r a b * (Dc).K =
      (Dc).K * (O.res.slotRight ⟨true, b⟩ r * O.res.slotRight ⟨false, a⟩ l) := by
  set S : Matrix (Fin O.k) (Fin O.k) ℂ := O.res.slotRight ⟨true, b⟩ r * O.res.slotRight ⟨false, a⟩ l
  have hSL : SymPlGH.Evaluation.Odd.Fine.LeftLin ((shoreFamily M).compMulOf O.sort O.res.ι)
      (S ⊗ₖ (1 : Matrix Unit Unit ℂ)) := by
    intro x
    have hc : ∀ (c : (shoreFamily M).Pt) (i : Fin (O.n + 2)),
        frobeniusLeftAction ((shoreFamily M).compMulOf O.sort O.res.ι) x * O.res.slotRight c i =
          O.res.slotRight c i * frobeniusLeftAction ((shoreFamily M).compMulOf O.sort O.res.ι) x := by
      intro c i
      rw [SlotResolution.slotRight, ← frobRight_eq_mul_insertRightUnit]
      exact leftAction_mul_frobRight O.res.specialDaggerFrobenius x _
    rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.mul_one]
    congr 1
    simp only [S]
    rw [Matrix.mul_assoc, ← hc ⟨false, a⟩ l, ← Matrix.mul_assoc, ← hc ⟨true, b⟩ r, Matrix.mul_assoc]
  have hw := (Dc).realizeMat_wire hSL
  have hR : (Dc).realizeMat (S ⊗ₖ (1 : Matrix Unit Unit ℂ)) =
      placeRight M xfer roots conj keep positive d lxfer hpc R O l r a b ⊗ₖ (1 : Matrix Unit Unit ℂ) := by
    unfold SymPlGH.Evaluation.Odd.Fine.RefChain.realizeMat
    rw [indMat_kron_mat]
    rfl
  rw [hR, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.mul_one] at hw
  ext i j
  have := congrFun (congrFun hw (i, ())) (j, ())
  simpa [Matrix.kroneckerMap_apply] using this

set_option maxHeartbeats 1600000 in
/-- **The realised place projections of one point at two different places are orthogonal** (in a numbering
every coarse class is the entry at exactly one number). -/
theorem placeRight_mul_eq_zero (O : OuterOpening (shoreFamily M)) (l r l' r' : Fin (O.n + 2))
    (hne : (l, r) ≠ (l', r')) (a : (shoreFamily M).X false) (b : (shoreFamily M).X true) :
    placeRight M xfer roots conj keep positive d lxfer hpc R O l r a b *
      placeRight M xfer roots conj keep positive d lxfer hpc R O l' r' a b = 0 := by
  have full := (shoreFamily M).card_pt_of_full O.sort O.full
  have hM := shoreFamily_mixedLiteral M
  have hS : O.res.slotRight ⟨true, b⟩ r * O.res.slotRight ⟨false, a⟩ l *
      (O.res.slotRight ⟨true, b⟩ r' * O.res.slotRight ⟨false, a⟩ l') = 0 := by
    have hm : O.res.slotRight ⟨true, b⟩ r * O.res.slotRight ⟨false, a⟩ l *
        (O.res.slotRight ⟨true, b⟩ r' * O.res.slotRight ⟨false, a⟩ l') =
        O.res.slotRight ⟨true, b⟩ r * O.res.slotRight ⟨true, b⟩ r' *
        (O.res.slotRight ⟨false, a⟩ l * O.res.slotRight ⟨false, a⟩ l') := by
      rw [Matrix.mul_assoc, ← Matrix.mul_assoc (O.res.slotRight ⟨false, a⟩ l) (O.res.slotRight ⟨true, b⟩ r'),
        slotRight_comm_mixed O.res hM a b l r']
      simp only [Matrix.mul_assoc]
    rw [hm]
    by_cases hl : l = l'
    · have hr : r ≠ r' := fun hr => hne (by rw [hl, hr])
      rw [slotRight_mul_point O.res full _ r r' hr, Matrix.zero_mul]
    · rw [slotRight_mul_point O.res full _ l l' hl, Matrix.mul_zero]
  set Q := placeRight M xfer roots conj keep positive d lxfer hpc R O l r a b
  set Q2 := placeRight M xfer roots conj keep positive d lxfer hpc R O l' r' a b
  have hK : Q * Q2 * (Dc).K = 0 := by
    rw [Matrix.mul_assoc, placeRight_mul_K, ← Matrix.mul_assoc, placeRight_mul_K, Matrix.mul_assoc, hS,
      Matrix.mul_zero]
  have hLL : SymPlGH.Evaluation.Odd.Fine.LeftLin (Cs.compMul R.ι) ((Q * Q2) ⊗ₖ (1 : Matrix Unit Unit ℂ)) := by
    intro x
    have h1 : frobeniusLeftAction (Cs.compMul R.ι) x * Q = Q * frobeniusLeftAction (Cs.compMul R.ι) x :=
      leftAction_mul_frobRight (Dc).laws x _
    have h2 : frobeniusLeftAction (Cs.compMul R.ι) x * Q2 = Q2 * frobeniusLeftAction (Cs.compMul R.ι) x :=
      leftAction_mul_frobRight (Dc).laws x _
    rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.mul_one]
    congr 1
    rw [Matrix.mul_assoc, ← h2, ← Matrix.mul_assoc, ← h1, Matrix.mul_assoc]
  have h0 : ((Q * Q2) ⊗ₖ (1 : Matrix Unit Unit ℂ)) * ((Dc).K ⊗ₖ (1 : Matrix Unit Unit ℂ)) = 0 := by
    rw [← Matrix.mul_kronecker_mul, hK, Matrix.zero_kronecker]
  have hz := SymPlGH.Evaluation.Odd.Fine.eq_zero_of_leftLin_wire (Dc).laws (Dc).K (Dc).unit hLL h0
  ext i j
  have := congrFun (congrFun hz (i, ())) (j, ())
  simpa [Matrix.kroneckerMap_apply] using this

set_option maxHeartbeats 3200000 in
/-- **Two lifts at different places, tensored over `𝒩`, are orthogonal to the balanced part** (the print, Step 8;
(11c), (15.bundlesum), (L2)): for `c ≠ c′` the balance `U^*` of `𝔄̲ ⊗_𝒪 𝔄̲` kills `(Θ′_c ⊗ 1) Θ′_{c′}^{after}`. -/
theorem thetaPairBalanceVanishes_holds (O : OuterOpening (shoreFamily M)) :
    ThetaPairBalanceVanishes M xfer roots conj keep positive d lxfer hpc R O := by
  intro l r l' r' hl hr hl' hr' hne
  have hKF := thetaReadsRight_of_coarse M xfer roots conj keep positive d lxfer hpc R O l r hl hr
    (coarseThetaReadsRight_holds M xfer roots conj keep positive d lxfer hpc O (BA))
  have hBX : HMul.hMul (∑ g, ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ rA (Pi.single g 1)) ⊗ₖ lA (Pi.single g 1))
      (zeroAlgThetaPair M xfer roots conj keep positive d lxfer hpc R O l r l' r') = 0 := by
    unfold zeroAlgThetaPair afterBundle
    kernel_exact pair_vanish_of_reads' (N := Fin k) (Bt := HA)
      (G := (shoreFamily M).X false × (shoreFamily M).X true) (bundleObjectPass R (BA))
      (bundleObjectPass_unitary R (BA)).2
      (zeroAlgTheta M xfer roots conj keep positive d lxfer hpc R O l r)
      (zeroAlgTheta M xfer roots conj keep positive d lxfer hpc R O l' r')
      (∑ g, ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ rA (Pi.single g 1)) ⊗ₖ lA (Pi.single g 1))
      (fun p : (shoreFamily M).X false × (shoreFamily M).X true =>
        placeRight M xfer roots conj keep positive d lxfer hpc R O l r p.1 p.2)
      (fun p : (shoreFamily M).X false × (shoreFamily M).X true =>
        placeRight M xfer roots conj keep positive d lxfer hpc R O l' r' p.1 p.2)
      (fun p : (shoreFamily M).X false × (shoreFamily M).X true => lA (bundlePoint (F := shoreFamily M) p.1 p.2))
      (fun p : (shoreFamily M).X false × (shoreFamily M).X true => rA (bundlePoint (F := shoreFamily M) p.1 p.2))
      (zeroAlgTheta_eq_sum_pairs M xfer roots conj keep positive d lxfer hpc R O l r)
      (zeroAlgTheta_eq_sum_pairs M xfer roots conj keep positive d lxfer hpc R O l' r')
      (zeroAlgBal_eq_sum_pairs M xfer roots conj keep positive d hpc (k := k))
      (zeroAlgBimL_points_orth M xfer roots conj keep positive d hpc)
      (fun g h => ((BA).base.Λ.bim.comm _ _).symm) (fun p => hKF p.1 p.2)
      (fun p => placeRight_mul_eq_zero M xfer roots conj keep positive d lxfer hpc R O l r l' r' hne p.1 p.2)
  have hiso := zeroAlgU_kron_isometry M xfer roots conj keep positive d hpc (k := k)
  calc (WU)ᴴ * (zeroAlgThetaPair M xfer roots conj keep positive d lxfer hpc R O l r l' r').submatrix SP SP
      = (WU)ᴴ * (WU * (WU)ᴴ *
          (zeroAlgThetaPair M xfer roots conj keep positive d lxfer hpc R O l r l' r').submatrix SP SP) := by
        rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hiso, Matrix.one_mul]
    _ = 0 := by
        rw [zeroAlgBal_split M xfer roots conj keep positive d hpc (k := k), Matrix.submatrix_mul_equiv, hBX]
        ext i j
        simp [Matrix.mul_apply]

end Bundle

end SymPlGH.Paper.Section15Steps
