module

public import SymPlGH.Evaluation.Odd.Record.Completion
public import SymPlGH.Evaluation.Odd.Structure.DatumReaderHerm
public import SymPlGH.Evaluation.Odd.Structure.OpenedInverseLaws
public import SymPlGH.Evaluation.Odd.Codes.FrobFramePassage
public import SymPlGH.Core.OnePortGramProjection
public import SymPlGH.Evaluation.Odd.Record.Member.MemberRootShape
public import SymPlGH.Evaluation.Odd.Record.Member.MemberRootPass
public import SymPlGH.Evaluation.Odd.Record.Member.MemberRootFrame
public import SymPlGH.Evaluation.Odd.Fine.PlacedFrameBank

@[expose] public section

attribute [local simp] Function.swap

/-!
# The full-power representative of a bimodule projection of the regular part

Lemma 15.17 (the projection rule for realisable `R`-bimodule projections; a projection of the unit is available
when it is a realisable bimodule projection), Lemma 13.1 (the powers rule), Theorem 13.16 and Lemma 13.19 (the full
frame power `A` with its slotwise product, the regular projection central), Lemma 13.19 (the opening `A ⊗ Y` with the
left action and the right action through the passage `c` of the frame through the carrier of a word).

Let `m` be a product on `A` with associativity and the Frobenius law (in entries), `c` a unitary passage multiplicative
for `m`, and `ι` coordinates of a central projection `ι ιᴴ` with compressed product `m_R`, special (`m_R m_R* = 1`).
For a map `N` of `A ⊗ Y`:

* `leftAvg m N = (m ⊗ 1)(1 ⊗ N)(m* ⊗ 1) = ∑_a (L_a ⊗ 1) N (L_a* ⊗ 1)`, with `L_a` the left multiplication by the basis
  point `e_a` (`basisLeftMul`); the mirror `swapAvg` on `Y ⊗ A` with the right multiplications (`basisRightMul`); and
  `rightAvg m c N = c* swapAvg m (c N c*) c`, the right average for the right action through `c`;
* the left average commutes with `S ⊗ 1` for every `S` with `S m = m (S ⊗ 1)` and `m* S = (S ⊗ 1) m*`
  (`leftAvg_comm`): the left multiplications and the regular projection; it keeps commuting with the right action
  (`leftAvg_comm_basisRightAct`); the right average commutes with the right action (`rightAvg_comm_basisRightAct`);
* both averages commute with the compression to the regular part (`leftAvg_compress`, `rightAvg_compress`) and fix a
  bimodule map there (`leftAvg_eq_of_comm`, `rightAvg_eq_of_comm`);
* `fullRepOp m c M = L(R(M))` and `fullRep m c M = T* T`: for a map `M` whose opening is a bimodule projection `J`
  of the regular part, `fullRep` is self-adjoint, commutes with both actions and with the regular projection, and
  restricts to `J` (`fullRepOp_restrict`, `gram_restrict_of_comm`); with finitely many rays among its powers and
  `J ≠ 0` it is idempotent by the powers rule (`idem_of_powerRays`): a full-power representative of `J`
  (`FullPowerRep`, `fullRep_spec`);
* for an idempotent `J ≠ 0`, not necessarily self-adjoint: `T` itself restricts to `J`, and with finitely many rays
  among the powers of `T` a power `T^n`, `n ≥ 1`, is idempotent (`pow_idem_of_powerRays`: `T^a = λ T^b` with `a > b`,
  `λ = 1` on the regular part, so the powers of `T` are periodic from `b` on), a full-power representative of `J`
  (`fullRepPow_spec`).

At a resolution of the regular frame of a family of codes, the full slotwise product of the frame word has these laws
(`Coords.fullMul_laws`, from the full frame algebra `fullFrob`, COPY on all points), and the passage of the frame
through a carrier is unitary and multiplicative for it (`Coords.framePass_fullMul`): `frame_fullPowerRep`. At a line
placement, the averages are composites of the frame product, its adjoint, the associators and the passage
(`leftAvg_eq_comp`, `swapAvg_eq_comp`), so the representative of a member is a member (`shapeMem_fullRep`), and the
powers of a member lie on finitely many rays at finite raw type (`powerRays_finite`).
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Odd.Structure
open scoped Kronecker ComplexOrder

section Avg

variable {H Y : Type} [Fintype H] [DecidableEq H] [Fintype Y] [DecidableEq Y]

/-- Left multiplication by the basis point `e_a`. -/
def basisLeftMul (m : Matrix H (H × H) ℂ) (a : H) : Matrix H H ℂ := Matrix.of fun i b => m i (a, b)

/-- Right multiplication by the basis point `e_a`. -/
def basisRightMul (m : Matrix H (H × H) ℂ) (a : H) : Matrix H H ℂ := Matrix.of fun i b => m i (b, a)

/-- **The left average** of a map `N` of `A ⊗ Y`: `(m ⊗ 1)(1 ⊗ N)(m* ⊗ 1) = ∑_a (L_a ⊗ 1) N (L_a* ⊗ 1)`. -/
def leftAvg (m : Matrix H (H × H) ℂ) (N : Matrix (H × Y) (H × Y) ℂ) : Matrix (H × Y) (H × Y) ℂ :=
  ∑ a, (basisLeftMul m a ⊗ₖ (1 : Matrix Y Y ℂ)) * N * ((basisLeftMul m a)ᴴ ⊗ₖ (1 : Matrix Y Y ℂ))

/-- **The right average** of a map `N` of `Y ⊗ A`: `(1 ⊗ m)(N ⊗ 1)(1 ⊗ m*) = ∑_a (1 ⊗ R_a) N (1 ⊗ R_a*)`. -/
def swapAvg (m : Matrix H (H × H) ℂ) (N : Matrix (Y × H) (Y × H) ℂ) : Matrix (Y × H) (Y × H) ℂ :=
  ∑ a, ((1 : Matrix Y Y ℂ) ⊗ₖ basisRightMul m a) * N * ((1 : Matrix Y Y ℂ) ⊗ₖ (basisRightMul m a)ᴴ)

/-- **The right average** of a map `N` of `A ⊗ Y` for the right action through the passage `c`:
`ρ (N ⊗ 1) ρ* = c* (1 ⊗ m)(c N c* ⊗ 1)(1 ⊗ m*) c`. -/
def rightAvg (m : Matrix H (H × H) ℂ) (c : Matrix (Y × H) (H × Y) ℂ) (N : Matrix (H × Y) (H × Y) ℂ) :
    Matrix (H × Y) (H × Y) ℂ :=
  cᴴ * swapAvg m (c * N * cᴴ) * c

/-- An operator `S` with `S m = m (S ⊗ 1)` moves the basis left multiplications: `S L_a = ∑_s S_{s a} L_s`. -/
theorem mul_basisLeftMul_of (m : Matrix H (H × H) ℂ) {S : Matrix H H ℂ}
    (h : S * m = m * (S ⊗ₖ (1 : Matrix H H ℂ))) (a : H) :
    S * basisLeftMul m a = ∑ s, S s a • basisLeftMul m s := by
  ext i b
  have e := congrFun (congrFun h i) (a, b)
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, kroneckerMap_apply, Matrix.one_apply, mul_ite, mul_one,
    mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at e
  simp only [Matrix.mul_apply, basisLeftMul, Matrix.of_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  rw [e]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

/-- An operator `S` with `m* S = (S ⊗ 1) m*` moves the adjoint basis left multiplications. -/
theorem conjTranspose_basisLeftMul_mul_of (m : Matrix H (H × H) ℂ) {S : Matrix H H ℂ}
    (h : mᴴ * S = (S ⊗ₖ (1 : Matrix H H ℂ)) * mᴴ) (a : H) :
    (basisLeftMul m a)ᴴ * S = ∑ s, S a s • (basisLeftMul m s)ᴴ := by
  ext b j
  have e := congrFun (congrFun h (a, b)) j
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, kroneckerMap_apply, Matrix.one_apply, ite_mul,
    zero_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, conjTranspose_apply] at e
  simp only [Matrix.mul_apply, basisLeftMul, Matrix.of_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
    conjTranspose_apply]
  exact e

/-- An operator `S` with `S m = m (1 ⊗ S)` moves the basis right multiplications: `S R_a = ∑_s S_{s a} R_s`. -/
theorem mul_basisRightMul_of (m : Matrix H (H × H) ℂ) {S : Matrix H H ℂ}
    (h : S * m = m * ((1 : Matrix H H ℂ) ⊗ₖ S)) (a : H) :
    S * basisRightMul m a = ∑ s, S s a • basisRightMul m s := by
  ext i b
  have e := congrFun (congrFun h i) (b, a)
  simp only [Matrix.mul_apply, Fintype.sum_prod_type_right, kroneckerMap_apply, Matrix.one_apply, ite_mul, one_mul,
    zero_mul, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at e
  simp only [Matrix.mul_apply, basisRightMul, Matrix.of_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  rw [e]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

/-- An operator `S` with `m* S = (1 ⊗ S) m*` moves the adjoint basis right multiplications. -/
theorem conjTranspose_basisRightMul_mul_of (m : Matrix H (H × H) ℂ) {S : Matrix H H ℂ}
    (h : mᴴ * S = ((1 : Matrix H H ℂ) ⊗ₖ S) * mᴴ) (a : H) :
    (basisRightMul m a)ᴴ * S = ∑ s, S a s • (basisRightMul m s)ᴴ := by
  ext b j
  have e := congrFun (congrFun h (b, a)) j
  simp only [Matrix.mul_apply, Fintype.sum_prod_type_right, kroneckerMap_apply, Matrix.one_apply, ite_mul, one_mul,
    zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, conjTranspose_apply] at e
  simp only [Matrix.mul_apply, basisRightMul, Matrix.of_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
    conjTranspose_apply]
  exact e

/-- **The left average commutes with `S ⊗ 1`** when `S` intertwines the product and the coproduct on the first leg. -/
theorem leftAvg_comm (m : Matrix H (H × H) ℂ) {S : Matrix H H ℂ} (h1 : S * m = m * (S ⊗ₖ (1 : Matrix H H ℂ)))
    (h2 : mᴴ * S = (S ⊗ₖ (1 : Matrix H H ℂ)) * mᴴ) (N : Matrix (H × Y) (H × Y) ℂ) :
    (S ⊗ₖ (1 : Matrix Y Y ℂ)) * leftAvg m N = leftAvg m N * (S ⊗ₖ (1 : Matrix Y Y ℂ)) := by
  have e1 : ∀ a, (S ⊗ₖ (1 : Matrix Y Y ℂ)) * (basisLeftMul m a ⊗ₖ (1 : Matrix Y Y ℂ)) =
      ∑ s, S s a • (basisLeftMul m s ⊗ₖ (1 : Matrix Y Y ℂ)) := fun a => by
    rw [← mul_kronecker_mul, Matrix.mul_one, mul_basisLeftMul_of m h1, sum_kronecker']
    simp only [smul_kronecker]
  have e2 : ∀ a, ((basisLeftMul m a)ᴴ ⊗ₖ (1 : Matrix Y Y ℂ)) * (S ⊗ₖ (1 : Matrix Y Y ℂ)) =
      ∑ s, S a s • ((basisLeftMul m s)ᴴ ⊗ₖ (1 : Matrix Y Y ℂ)) := fun a => by
    rw [← mul_kronecker_mul, Matrix.mul_one, conjTranspose_basisLeftMul_mul_of m h2, sum_kronecker']
    simp only [smul_kronecker]
  unfold leftAvg
  rw [Matrix.mul_sum, Matrix.sum_mul]
  calc ∑ a, (S ⊗ₖ (1 : Matrix Y Y ℂ)) * ((basisLeftMul m a ⊗ₖ (1 : Matrix Y Y ℂ)) * N *
        ((basisLeftMul m a)ᴴ ⊗ₖ (1 : Matrix Y Y ℂ)))
      = ∑ a, ∑ s, S s a • ((basisLeftMul m s ⊗ₖ (1 : Matrix Y Y ℂ)) * N *
          ((basisLeftMul m a)ᴴ ⊗ₖ (1 : Matrix Y Y ℂ))) := by
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, e1 a, Matrix.sum_mul, Matrix.sum_mul]
        simp only [Matrix.smul_mul]
    _ = ∑ s, ∑ a, S s a • ((basisLeftMul m s ⊗ₖ (1 : Matrix Y Y ℂ)) * N *
          ((basisLeftMul m a)ᴴ ⊗ₖ (1 : Matrix Y Y ℂ))) := Finset.sum_comm
    _ = ∑ s, (basisLeftMul m s ⊗ₖ (1 : Matrix Y Y ℂ)) * N *
          ((basisLeftMul m s)ᴴ ⊗ₖ (1 : Matrix Y Y ℂ)) * (S ⊗ₖ (1 : Matrix Y Y ℂ)) := by
        refine Finset.sum_congr rfl fun s _ => ?_
        rw [Matrix.mul_assoc _ _ (S ⊗ₖ (1 : Matrix Y Y ℂ)), e2 s, Matrix.mul_sum]
        simp only [Matrix.mul_smul]

/-- **The right average on `Y ⊗ A` commutes with `1 ⊗ S`** when `S` intertwines the product and the coproduct on the
second leg. -/
theorem swapAvg_comm (m : Matrix H (H × H) ℂ) {S : Matrix H H ℂ} (h1 : S * m = m * ((1 : Matrix H H ℂ) ⊗ₖ S))
    (h2 : mᴴ * S = ((1 : Matrix H H ℂ) ⊗ₖ S) * mᴴ) (N : Matrix (Y × H) (Y × H) ℂ) :
    ((1 : Matrix Y Y ℂ) ⊗ₖ S) * swapAvg m N = swapAvg m N * ((1 : Matrix Y Y ℂ) ⊗ₖ S) := by
  have e1 : ∀ a, ((1 : Matrix Y Y ℂ) ⊗ₖ S) * ((1 : Matrix Y Y ℂ) ⊗ₖ basisRightMul m a) =
      ∑ s, S s a • ((1 : Matrix Y Y ℂ) ⊗ₖ basisRightMul m s) := fun a => by
    rw [← mul_kronecker_mul, Matrix.mul_one, mul_basisRightMul_of m h1, kronecker_sum']
    simp only [kronecker_smul]
  have e2 : ∀ a, ((1 : Matrix Y Y ℂ) ⊗ₖ (basisRightMul m a)ᴴ) * ((1 : Matrix Y Y ℂ) ⊗ₖ S) =
      ∑ s, S a s • ((1 : Matrix Y Y ℂ) ⊗ₖ (basisRightMul m s)ᴴ) := fun a => by
    rw [← mul_kronecker_mul, Matrix.mul_one, conjTranspose_basisRightMul_mul_of m h2, kronecker_sum']
    simp only [kronecker_smul]
  unfold swapAvg
  rw [Matrix.mul_sum, Matrix.sum_mul]
  calc ∑ a, ((1 : Matrix Y Y ℂ) ⊗ₖ S) * (((1 : Matrix Y Y ℂ) ⊗ₖ basisRightMul m a) * N *
        ((1 : Matrix Y Y ℂ) ⊗ₖ (basisRightMul m a)ᴴ))
      = ∑ a, ∑ s, S s a • (((1 : Matrix Y Y ℂ) ⊗ₖ basisRightMul m s) * N *
          ((1 : Matrix Y Y ℂ) ⊗ₖ (basisRightMul m a)ᴴ)) := by
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, e1 a, Matrix.sum_mul, Matrix.sum_mul]
        simp only [Matrix.smul_mul]
    _ = ∑ s, ∑ a, S s a • (((1 : Matrix Y Y ℂ) ⊗ₖ basisRightMul m s) * N *
          ((1 : Matrix Y Y ℂ) ⊗ₖ (basisRightMul m a)ᴴ)) := Finset.sum_comm
    _ = ∑ s, ((1 : Matrix Y Y ℂ) ⊗ₖ basisRightMul m s) * N *
          ((1 : Matrix Y Y ℂ) ⊗ₖ (basisRightMul m s)ᴴ) * ((1 : Matrix Y Y ℂ) ⊗ₖ S) := by
        refine Finset.sum_congr rfl fun s _ => ?_
        rw [Matrix.mul_assoc _ _ ((1 : Matrix Y Y ℂ) ⊗ₖ S), e2 s, Matrix.mul_sum]
        simp only [Matrix.mul_smul]

/-- The left multiplications by the basis points sum, against their adjoints, to `m mᴴ`. -/
theorem sum_basisLeftMul_mul_conjTranspose (m : Matrix H (H × H) ℂ) :
    ∑ a, basisLeftMul m a * (basisLeftMul m a)ᴴ = m * mᴴ := by
  ext i j
  simp only [Matrix.sum_apply, Matrix.mul_apply, basisLeftMul, Matrix.of_apply, conjTranspose_apply,
    Fintype.sum_prod_type]

/-- The right multiplications by the basis points sum, against their adjoints, to `m mᴴ`. -/
theorem sum_basisRightMul_mul_conjTranspose (m : Matrix H (H × H) ℂ) :
    ∑ a, basisRightMul m a * (basisRightMul m a)ᴴ = m * mᴴ := by
  ext i j
  simp only [Matrix.sum_apply, Matrix.mul_apply, basisRightMul, Matrix.of_apply, conjTranspose_apply,
    Fintype.sum_prod_type]
  exact Finset.sum_comm

/-- **A map commuting with the left multiplications is its own left average** (`m m* = 1`). -/
theorem leftAvg_eq_of_comm (m : Matrix H (H × H) ℂ) (hspec : m * mᴴ = 1) {N : Matrix (H × Y) (H × Y) ℂ}
    (hN : ∀ a, (basisLeftMul m a ⊗ₖ (1 : Matrix Y Y ℂ)) * N = N * (basisLeftMul m a ⊗ₖ (1 : Matrix Y Y ℂ))) :
    leftAvg m N = N := by
  unfold leftAvg
  calc ∑ a, (basisLeftMul m a ⊗ₖ (1 : Matrix Y Y ℂ)) * N * ((basisLeftMul m a)ᴴ ⊗ₖ (1 : Matrix Y Y ℂ))
      = ∑ a, N * ((basisLeftMul m a * (basisLeftMul m a)ᴴ) ⊗ₖ (1 : Matrix Y Y ℂ)) := by
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [hN a, Matrix.mul_assoc, ← mul_kronecker_mul, Matrix.mul_one]
    _ = N := by
        rw [← Matrix.mul_sum, ← sum_kronecker', sum_basisLeftMul_mul_conjTranspose, hspec, one_kronecker_one,
          Matrix.mul_one]

/-- **A map commuting with the right multiplications on `Y ⊗ A` is its own right average** (`m m* = 1`). -/
theorem swapAvg_eq_of_comm (m : Matrix H (H × H) ℂ) (hspec : m * mᴴ = 1) {N : Matrix (Y × H) (Y × H) ℂ}
    (hN : ∀ a, ((1 : Matrix Y Y ℂ) ⊗ₖ basisRightMul m a) * N = N * ((1 : Matrix Y Y ℂ) ⊗ₖ basisRightMul m a)) :
    swapAvg m N = N := by
  unfold swapAvg
  calc ∑ a, ((1 : Matrix Y Y ℂ) ⊗ₖ basisRightMul m a) * N * ((1 : Matrix Y Y ℂ) ⊗ₖ (basisRightMul m a)ᴴ)
      = ∑ a, N * ((1 : Matrix Y Y ℂ) ⊗ₖ (basisRightMul m a * (basisRightMul m a)ᴴ)) := by
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [hN a, Matrix.mul_assoc, ← mul_kronecker_mul, Matrix.mul_one]
    _ = N := by
        rw [← Matrix.mul_sum, ← kronecker_sum', sum_basisRightMul_mul_conjTranspose, hspec, one_kronecker_one,
          Matrix.mul_one]

end Avg

section Laws

variable {H : Type} [Fintype H] [DecidableEq H] {m : Matrix H (H × H) ℂ}

/-- Associativity in entries, from the matrix laws. -/
theorem assoc_apply_of_laws {η : Matrix H Unit ℂ} {P : Matrix H H ℂ} (laws : SpecialDaggerFrobeniusMatrix m η P)
    (i a b c : H) : ∑ t, m i (t, c) * m t (a, b) = ∑ t, m i (a, t) * m t (b, c) := by
  have h := congrFun (congrFun laws.assoc i) (a, (b, c))
  simp only [Matrix.mul_apply, multiplyFirstPair, kronecker_apply, Matrix.one_apply, submatrix_apply, id_eq,
    Fintype.sum_prod_type, Equiv.prodAssoc_symm_apply, mul_ite, mul_one, mul_zero, ite_mul,
    one_mul, zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true] at h
  rw [Finset.sum_comm] at h
  simp only [Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true] at h
  exact h

/-- The Frobenius law in entries, from the matrix laws. -/
theorem frobenius_apply_of_laws {η : Matrix H Unit ℂ} {P : Matrix H H ℂ}
    (laws : SpecialDaggerFrobeniusMatrix m η P) (i j a b : H) :
    ∑ t, m i (a, t) * star (m b (t, j)) = ∑ t, star (m t (i, j)) * m t (a, b) := by
  have h := congrFun (congrFun laws.frobenius (i, j)) (a, b)
  simp only [Matrix.mul_apply, multiplyFirstPair, kronecker_apply, Matrix.one_apply, submatrix_apply, id_eq,
    conjTranspose_apply, Fintype.sum_prod_type, Equiv.prodAssoc_symm_apply, mul_ite, mul_one,
    mul_zero, ite_mul, one_mul, zero_mul, star_zero, apply_ite star, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ,
    ite_true] at h
  rw [Finset.sum_comm] at h
  simp only [Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true] at h
  exact h.symm

variable (hassoc : ∀ i a b c, ∑ t, m i (t, c) * m t (a, b) = ∑ t, m i (a, t) * m t (b, c))
  (hfrob : ∀ i j a b, ∑ t, m i (a, t) * star (m b (t, j)) = ∑ t, star (m t (i, j)) * m t (a, b))

include hfrob in
/-- The Frobenius law on the other leg, in entries. -/
theorem frob_swap (x y a b : H) :
    ∑ t, star (m t (x, y)) * m t (a, b) = ∑ t, m y (t, b) * star (m a (x, t)) := by
  have h := congrArg star (hfrob a b x y)
  simp only [star_sum, star_mul', star_star] at h
  calc ∑ t, star (m t (x, y)) * m t (a, b) = ∑ t, m t (a, b) * star (m t (x, y)) :=
        Finset.sum_congr rfl fun _ _ => mul_comm _ _
    _ = ∑ t, star (m a (x, t)) * m y (t, b) := h.symm
    _ = _ := Finset.sum_congr rfl fun _ _ => mul_comm _ _

include hassoc in
/-- Associativity at a basis point: left multiplication by `e_a` after the product is the product after left
multiplication by `e_a` on the first factor. -/
theorem basisLeftMul_mul (a : H) : basisLeftMul m a * m = m * (basisLeftMul m a ⊗ₖ (1 : Matrix H H ℂ)) := by
  ext i ⟨x, y⟩
  simp only [Matrix.mul_apply, basisLeftMul, Matrix.of_apply, Fintype.sum_prod_type, kroneckerMap_apply,
    Matrix.one_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  exact (hassoc i a x y).symm

include hfrob in
/-- The coproduct intertwines left multiplication by `e_a` with left multiplication by `e_a` on the first factor. -/
theorem conjTranspose_mul_basisLeftMul (a : H) :
    mᴴ * basisLeftMul m a = (basisLeftMul m a ⊗ₖ (1 : Matrix H H ℂ)) * mᴴ := by
  ext ⟨x, y⟩ j
  simp only [Matrix.mul_apply, basisLeftMul, Matrix.of_apply, conjTranspose_apply, Fintype.sum_prod_type,
    kroneckerMap_apply, Matrix.one_apply, mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte]
  exact (hfrob x y a j).symm

include hfrob in
/-- The adjoint of left multiplication by `e_a`, after the product, is the product after that adjoint on the first
factor. -/
theorem conjTranspose_basisLeftMul_mul (a : H) :
    (basisLeftMul m a)ᴴ * m = m * ((basisLeftMul m a)ᴴ ⊗ₖ (1 : Matrix H H ℂ)) := by
  ext j ⟨x, y⟩
  simp only [Matrix.mul_apply, basisLeftMul, Matrix.of_apply, conjTranspose_apply, Fintype.sum_prod_type,
    kroneckerMap_apply, Matrix.one_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  exact frob_swap hfrob a j x y

include hassoc in
/-- Associativity at a basis point: right multiplication by `e_a` after the product is the product after right
multiplication by `e_a` on the second factor. -/
theorem basisRightMul_mul (a : H) :
    basisRightMul m a * m = m * ((1 : Matrix H H ℂ) ⊗ₖ basisRightMul m a) := by
  ext i ⟨x, y⟩
  simp only [Matrix.mul_apply, basisRightMul, Matrix.of_apply, Fintype.sum_prod_type_right, kroneckerMap_apply,
    Matrix.one_apply, ite_mul, one_mul, zero_mul, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  exact hassoc i x y a

include hfrob in
/-- The coproduct intertwines right multiplication by `e_a` with right multiplication by `e_a` on the second factor.
-/
theorem conjTranspose_mul_basisRightMul (a : H) :
    mᴴ * basisRightMul m a = ((1 : Matrix H H ℂ) ⊗ₖ basisRightMul m a) * mᴴ := by
  ext ⟨x, y⟩ j
  simp only [Matrix.mul_apply, basisRightMul, Matrix.of_apply, conjTranspose_apply, Fintype.sum_prod_type_right,
    kroneckerMap_apply, Matrix.one_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  exact frob_swap hfrob x y j a

end Laws

section Rep

variable {H Y : Type} [Fintype H] [DecidableEq H] [Fintype Y] [DecidableEq Y] (m : Matrix H (H × H) ℂ)

/-- **A left multiplication commutes with the right action `rightActM`** on `A ⊗ Y` when `S m = m (S ⊗ 1)`. -/
theorem kron_one_comm_rightActM {S : Matrix H H ℂ} (hS : S * m = m * (S ⊗ₖ (1 : Matrix H H ℂ)))
    (c' : Matrix (H × Y) (Y × H) ℂ) (w : H → ℂ) :
    (S ⊗ₖ (1 : Matrix Y Y ℂ)) * rightActM m c' w = rightActM m c' w * (S ⊗ₖ (1 : Matrix Y Y ℂ)) := by
  have hm : ∀ i a s, ∑ i₂, S i i₂ * m i₂ (a, s) = ∑ a₂, m i (a₂, s) * S a₂ a := by
    intro i a s
    have h := congrFun (congrFun hS i) (a, s)
    simp only [Matrix.mul_apply, Fintype.sum_prod_type, kroneckerMap_apply, Matrix.one_apply, mul_ite, mul_one,
      mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true] at h
    exact h
  ext ⟨i, y'⟩ ⟨a, y⟩
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, kroneckerMap_apply, Matrix.one_apply, rightActM, of_apply,
    mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true]
  set W : H → ℂ := fun s => ∑ b, c' (s, y') (y, b) * w b
  calc ∑ x, S i x * ∑ s, m x (a, s) * W s = ∑ s, (∑ x, S i x * m x (a, s)) * W s := by
        simp only [Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    _ = ∑ s, (∑ a₂, m i (a₂, s) * S a₂ a) * W s := by simp_rw [hm]
    _ = ∑ a₂, (∑ s, m i (a₂, s) * W s) * S a₂ a := by
        simp only [Finset.sum_mul]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

/-- **The left average keeps commuting with the right action `rightActM`.** -/
theorem leftAvg_comm_rightActM
    (hA : ∀ a, basisLeftMul m a * m = m * (basisLeftMul m a ⊗ₖ (1 : Matrix H H ℂ)))
    (hA' : ∀ a, (basisLeftMul m a)ᴴ * m = m * ((basisLeftMul m a)ᴴ ⊗ₖ (1 : Matrix H H ℂ)))
    (c' : Matrix (H × Y) (Y × H) ℂ) (w : H → ℂ) {N : Matrix (H × Y) (H × Y) ℂ}
    (hN : rightActM m c' w * N = N * rightActM m c' w) :
    rightActM m c' w * leftAvg m N = leftAvg m N * rightActM m c' w := by
  unfold leftAvg
  rw [Matrix.mul_sum, Matrix.sum_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← kron_one_comm_rightActM m (hA a) c' w,
    Matrix.mul_assoc _ (rightActM m c' w) N, hN, Matrix.mul_assoc, Matrix.mul_assoc,
    ← kron_one_comm_rightActM m (hA' a) c' w]
  simp only [Matrix.mul_assoc]

/-- **The right action of the basis point `e_a`** on `A ⊗ Y` through the passage `c`: `c* (1 ⊗ R_a) c`. -/
def basisRightAct (c : Matrix (Y × H) (H × Y) ℂ) (a : H) : Matrix (H × Y) (H × Y) ℂ :=
  cᴴ * ((1 : Matrix Y Y ℂ) ⊗ₖ basisRightMul m a) * c

/-- Right multiplication by the basis vector `e_a` is `basisRightMul m a`. -/
theorem rightMulM_single (a : H) : rightMulM m (Pi.single a 1) = basisRightMul m a := by
  ext i b
  simp [rightMulM, basisRightMul, Pi.single_apply]

/-- The right action through a unitary passage of the basis vector `e_a` is `basisRightAct c a`. -/
theorem rightActM_single {c : Matrix (Y × H) (H × Y) ℂ} (cu : cᴴ * c = 1) (cu' : c * cᴴ = 1)
    (passMul : ∀ y' v x y'' y, ∑ t, c (y', v) (t, y) * m t (x, y'') =
      ∑ y₁, ∑ s, ∑ t, c (y₁, s) (y'', y) * c (y', t) (x, y₁) * m v (t, s)) (a : H) :
    rightActM m cᴴ (Pi.single a 1) = basisRightAct m c a := by
  rw [rightActM_eq_conj m c cᴴ cu (inverse_productLaw m c cᴴ cu cu' passMul), rightMulM_single]
  rfl

/-- **The left average keeps commuting with the right action through the passage**, the passage being unitary and
multiplicative. -/
theorem leftAvg_comm_basisRightAct (hassoc : ∀ i a b c, ∑ t, m i (t, c) * m t (a, b) = ∑ t, m i (a, t) * m t (b, c))
    (hfrob : ∀ i j a b, ∑ t, m i (a, t) * star (m b (t, j)) = ∑ t, star (m t (i, j)) * m t (a, b))
    {c : Matrix (Y × H) (H × Y) ℂ} (cu : cᴴ * c = 1) (cu' : c * cᴴ = 1)
    (passMul : ∀ y' v x y'' y, ∑ t, c (y', v) (t, y) * m t (x, y'') =
      ∑ y₁, ∑ s, ∑ t, c (y₁, s) (y'', y) * c (y', t) (x, y₁) * m v (t, s)) {N : Matrix (H × Y) (H × Y) ℂ}
    (hN : ∀ a, basisRightAct m c a * N = N * basisRightAct m c a) (a : H) :
    basisRightAct m c a * leftAvg m N = leftAvg m N * basisRightAct m c a := by
  have h := leftAvg_comm_rightActM m (basisLeftMul_mul hassoc) (conjTranspose_basisLeftMul_mul hfrob) cᴴ
    (Pi.single a 1) (N := N) (by rw [rightActM_single m cu cu' passMul]; exact hN a)
  rwa [rightActM_single m cu cu' passMul] at h

/-- **The right average commutes with the right action through the passage** (`c c* = 1`). -/
theorem rightAvg_comm_basisRightAct (hassoc : ∀ i a b c, ∑ t, m i (t, c) * m t (a, b) = ∑ t, m i (a, t) * m t (b, c))
    (hfrob : ∀ i j a b, ∑ t, m i (a, t) * star (m b (t, j)) = ∑ t, star (m t (i, j)) * m t (a, b))
    {c : Matrix (Y × H) (H × Y) ℂ} (cu' : c * cᴴ = 1) (N : Matrix (H × Y) (H × Y) ℂ) (a : H) :
    basisRightAct m c a * rightAvg m c N = rightAvg m c N * basisRightAct m c a := by
  have hs := swapAvg_comm m (basisRightMul_mul hassoc a) (conjTranspose_mul_basisRightMul hfrob a) (c * N * cᴴ)
  unfold rightAvg basisRightAct
  calc cᴴ * ((1 : Matrix Y Y ℂ) ⊗ₖ basisRightMul m a) * c * (cᴴ * swapAvg m (c * N * cᴴ) * c)
      = cᴴ * (((1 : Matrix Y Y ℂ) ⊗ₖ basisRightMul m a) * (c * cᴴ) * swapAvg m (c * N * cᴴ)) * c := by
        simp only [Matrix.mul_assoc]
    _ = cᴴ * (swapAvg m (c * N * cᴴ) * (c * cᴴ) * ((1 : Matrix Y Y ℂ) ⊗ₖ basisRightMul m a)) * c := by
        rw [cu', Matrix.mul_one, Matrix.mul_one, hs]
    _ = cᴴ * swapAvg m (c * N * cᴴ) * c * (cᴴ * ((1 : Matrix Y Y ℂ) ⊗ₖ basisRightMul m a) * c) := by
        simp only [Matrix.mul_assoc]

variable {K : Type} [Fintype K] [DecidableEq K]

/-- The coproduct intertwines a projection regular on the left with the projection on the first factor. -/
theorem conjTranspose_mul_proj_left {ι : Matrix H K ℂ}
    (regL : m * ((ι * ιᴴ) ⊗ₖ (1 : Matrix H H ℂ)) = ι * ιᴴ * m) :
    mᴴ * (ι * ιᴴ) = ((ι * ιᴴ) ⊗ₖ (1 : Matrix H H ℂ)) * mᴴ := by
  have h := congrArg conjTranspose regL
  simp only [conjTranspose_mul, conjTranspose_kronecker, conjTranspose_one, conjTranspose_conjTranspose] at h
  exact h.symm

/-- **The left average commutes with the regular projection** when it is central on the first factor. -/
theorem leftAvg_comm_proj {ι : Matrix H K ℂ} (regL : m * ((ι * ιᴴ) ⊗ₖ (1 : Matrix H H ℂ)) = ι * ιᴴ * m)
    (N : Matrix (H × Y) (H × Y) ℂ) :
    ((ι * ιᴴ) ⊗ₖ (1 : Matrix Y Y ℂ)) * leftAvg m N = leftAvg m N * ((ι * ιᴴ) ⊗ₖ (1 : Matrix Y Y ℂ)) :=
  leftAvg_comm m regL.symm (conjTranspose_mul_proj_left m regL) N

end Rep

section Compress

/-- Expanding a product of two linear combinations around a middle factor. -/
theorem sum_smul_mul_mul_sum_smul {A B C D ι ι' : Type} [Fintype B] [Fintype C] [Fintype ι] [Fintype ι']
    (c : ι → ℂ) (X : ι → Matrix A B ℂ) (N : Matrix B C ℂ) (d : ι' → ℂ) (Z : ι' → Matrix C D ℂ) :
    (∑ r, c r • X r) * N * (∑ r', d r' • Z r') = ∑ r, ∑ r', (c r * d r') • (X r * N * Z r') := by
  rw [Matrix.sum_mul, Matrix.sum_mul]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Matrix.mul_sum]
  refine Finset.sum_congr rfl fun r' _ => ?_
  rw [Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]

variable {H Y K : Type} [Fintype H] [DecidableEq H] [Fintype Y] [DecidableEq Y] [Fintype K] [DecidableEq K]
  (m : Matrix H (H × H) ℂ)

/-- Compressing a left multiplication by a basis point to a subalgebra gives a combination of the left multiplications
of the subalgebra. -/
theorem basisLeftMul_compress {ι : Matrix H K ℂ} {mR : Matrix K (K × K) ℂ} (hm : ιᴴ * m = mR * (ιᴴ ⊗ₖ ιᴴ))
    (a : H) : ιᴴ * basisLeftMul m a = ∑ r, star (ι a r) • (basisLeftMul mR r * ιᴴ) := by
  ext k b
  have e := congrFun (congrFun hm k) (a, b)
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, kroneckerMap_apply, conjTranspose_apply] at e
  simp only [Matrix.mul_apply, basisLeftMul, Matrix.of_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
    conjTranspose_apply, Finset.mul_sum]
  rw [e]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

/-- Compressing a right multiplication by a basis point to a subalgebra gives a combination of the right
multiplications of the subalgebra. -/
theorem basisRightMul_compress {ι : Matrix H K ℂ} {mR : Matrix K (K × K) ℂ} (hm : ιᴴ * m = mR * (ιᴴ ⊗ₖ ιᴴ))
    (a : H) : ιᴴ * basisRightMul m a = ∑ r, star (ι a r) • (basisRightMul mR r * ιᴴ) := by
  ext k b
  have e := congrFun (congrFun hm k) (b, a)
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, kroneckerMap_apply, conjTranspose_apply] at e
  simp only [Matrix.mul_apply, basisRightMul, Matrix.of_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
    conjTranspose_apply, Finset.mul_sum]
  rw [e, Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

/-- The columns of an isometry are orthonormal. -/
theorem sum_star_mul_of_iso {ι : Matrix H K ℂ} (hι : ιᴴ * ι = 1) (r r' : K) :
    ∑ a, star (ι a r) * ι a r' = if r = r' then 1 else 0 := by
  have h := congrFun (congrFun hι r) r'
  simpa only [Matrix.mul_apply, conjTranspose_apply, Matrix.one_apply] using h

/-- **The left average commutes with the compression to the regular part**: with `ιᴴ m = m_R (ιᴴ ⊗ ιᴴ)`,
`(ιᴴ ⊗ 1) L_m(N) (ι ⊗ 1) = L_{m_R}((ιᴴ ⊗ 1) N (ι ⊗ 1))`. -/
theorem leftAvg_compress {ι : Matrix H K ℂ} (hι : ιᴴ * ι = 1) {mR : Matrix K (K × K) ℂ}
    (hm : ιᴴ * m = mR * (ιᴴ ⊗ₖ ιᴴ)) (N : Matrix (H × Y) (H × Y) ℂ) :
    (ιᴴ ⊗ₖ (1 : Matrix Y Y ℂ)) * leftAvg m N * (ι ⊗ₖ (1 : Matrix Y Y ℂ)) =
      leftAvg mR ((ιᴴ ⊗ₖ (1 : Matrix Y Y ℂ)) * N * (ι ⊗ₖ (1 : Matrix Y Y ℂ))) := by
  have e1 : ∀ a, (ιᴴ ⊗ₖ (1 : Matrix Y Y ℂ)) * (basisLeftMul m a ⊗ₖ (1 : Matrix Y Y ℂ)) =
      ∑ r, star (ι a r) • ((basisLeftMul mR r * ιᴴ) ⊗ₖ (1 : Matrix Y Y ℂ)) := fun a => by
    rw [← mul_kronecker_mul, Matrix.mul_one, basisLeftMul_compress m hm a, sum_kronecker']
    simp only [smul_kronecker]
  have e2 : ∀ a, ((basisLeftMul m a)ᴴ ⊗ₖ (1 : Matrix Y Y ℂ)) * (ι ⊗ₖ (1 : Matrix Y Y ℂ)) =
      ∑ r, ι a r • ((ι * (basisLeftMul mR r)ᴴ) ⊗ₖ (1 : Matrix Y Y ℂ)) := fun a => by
    have h : (basisLeftMul m a)ᴴ * ι = (ιᴴ * basisLeftMul m a)ᴴ := by
      rw [conjTranspose_mul, conjTranspose_conjTranspose]
    rw [← mul_kronecker_mul, Matrix.mul_one, h, basisLeftMul_compress m hm a, conjTranspose_sum, sum_kronecker']
    simp only [conjTranspose_smul, star_star, conjTranspose_mul, conjTranspose_conjTranspose, smul_kronecker]
  have hX : ∀ r, (basisLeftMul mR r * ιᴴ) ⊗ₖ (1 : Matrix Y Y ℂ) =
      (basisLeftMul mR r ⊗ₖ (1 : Matrix Y Y ℂ)) * (ιᴴ ⊗ₖ (1 : Matrix Y Y ℂ)) := fun r => by
    rw [← mul_kronecker_mul, Matrix.mul_one]
  have hZ : ∀ r, (ι * (basisLeftMul mR r)ᴴ) ⊗ₖ (1 : Matrix Y Y ℂ) =
      (ι ⊗ₖ (1 : Matrix Y Y ℂ)) * ((basisLeftMul mR r)ᴴ ⊗ₖ (1 : Matrix Y Y ℂ)) := fun r => by
    rw [← mul_kronecker_mul, Matrix.mul_one]
  unfold leftAvg
  rw [Matrix.mul_sum, Matrix.sum_mul]
  calc ∑ a, (ιᴴ ⊗ₖ (1 : Matrix Y Y ℂ)) * ((basisLeftMul m a ⊗ₖ (1 : Matrix Y Y ℂ)) * N *
        ((basisLeftMul m a)ᴴ ⊗ₖ (1 : Matrix Y Y ℂ))) * (ι ⊗ₖ (1 : Matrix Y Y ℂ))
      = ∑ a, ∑ r, ∑ r', (star (ι a r) * ι a r') • (((basisLeftMul mR r * ιᴴ) ⊗ₖ (1 : Matrix Y Y ℂ)) * N *
          ((ι * (basisLeftMul mR r')ᴴ) ⊗ₖ (1 : Matrix Y Y ℂ))) := by
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [show (ιᴴ ⊗ₖ (1 : Matrix Y Y ℂ)) * ((basisLeftMul m a ⊗ₖ (1 : Matrix Y Y ℂ)) * N *
            ((basisLeftMul m a)ᴴ ⊗ₖ (1 : Matrix Y Y ℂ))) * (ι ⊗ₖ (1 : Matrix Y Y ℂ)) =
            ((ιᴴ ⊗ₖ (1 : Matrix Y Y ℂ)) * (basisLeftMul m a ⊗ₖ (1 : Matrix Y Y ℂ))) * N *
            (((basisLeftMul m a)ᴴ ⊗ₖ (1 : Matrix Y Y ℂ)) * (ι ⊗ₖ (1 : Matrix Y Y ℂ))) by
              simp only [Matrix.mul_assoc], e1 a, e2 a, sum_smul_mul_mul_sum_smul]
    _ = ∑ r, ∑ r', (∑ a, star (ι a r) * ι a r') • (((basisLeftMul mR r * ιᴴ) ⊗ₖ (1 : Matrix Y Y ℂ)) * N *
          ((ι * (basisLeftMul mR r')ᴴ) ⊗ₖ (1 : Matrix Y Y ℂ))) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun r' _ => Finset.sum_smul.symm
    _ = _ := by
        simp only [sum_star_mul_of_iso hι, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ,
          ↓reduceIte]
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [hX, hZ]
        simp only [Matrix.mul_assoc]

/-- **The right average on `Y ⊗ A` commutes with the compression to the regular part.** -/
theorem swapAvg_compress {ι : Matrix H K ℂ} (hι : ιᴴ * ι = 1) {mR : Matrix K (K × K) ℂ}
    (hm : ιᴴ * m = mR * (ιᴴ ⊗ₖ ιᴴ)) (N : Matrix (Y × H) (Y × H) ℂ) :
    ((1 : Matrix Y Y ℂ) ⊗ₖ ιᴴ) * swapAvg m N * ((1 : Matrix Y Y ℂ) ⊗ₖ ι) =
      swapAvg mR (((1 : Matrix Y Y ℂ) ⊗ₖ ιᴴ) * N * ((1 : Matrix Y Y ℂ) ⊗ₖ ι)) := by
  have e1 : ∀ a, ((1 : Matrix Y Y ℂ) ⊗ₖ ιᴴ) * ((1 : Matrix Y Y ℂ) ⊗ₖ basisRightMul m a) =
      ∑ r, star (ι a r) • ((1 : Matrix Y Y ℂ) ⊗ₖ (basisRightMul mR r * ιᴴ)) := fun a => by
    rw [← mul_kronecker_mul, Matrix.mul_one, basisRightMul_compress m hm a, kronecker_sum']
    simp only [kronecker_smul]
  have e2 : ∀ a, ((1 : Matrix Y Y ℂ) ⊗ₖ (basisRightMul m a)ᴴ) * ((1 : Matrix Y Y ℂ) ⊗ₖ ι) =
      ∑ r, ι a r • ((1 : Matrix Y Y ℂ) ⊗ₖ (ι * (basisRightMul mR r)ᴴ)) := fun a => by
    have h : (basisRightMul m a)ᴴ * ι = (ιᴴ * basisRightMul m a)ᴴ := by
      rw [conjTranspose_mul, conjTranspose_conjTranspose]
    rw [← mul_kronecker_mul, Matrix.mul_one, h, basisRightMul_compress m hm a, conjTranspose_sum, kronecker_sum']
    simp only [conjTranspose_smul, star_star, conjTranspose_mul, conjTranspose_conjTranspose, kronecker_smul]
  have hX : ∀ r, (1 : Matrix Y Y ℂ) ⊗ₖ (basisRightMul mR r * ιᴴ) =
      ((1 : Matrix Y Y ℂ) ⊗ₖ basisRightMul mR r) * ((1 : Matrix Y Y ℂ) ⊗ₖ ιᴴ) := fun r => by
    rw [← mul_kronecker_mul, Matrix.mul_one]
  have hZ : ∀ r, (1 : Matrix Y Y ℂ) ⊗ₖ (ι * (basisRightMul mR r)ᴴ) =
      ((1 : Matrix Y Y ℂ) ⊗ₖ ι) * ((1 : Matrix Y Y ℂ) ⊗ₖ (basisRightMul mR r)ᴴ) := fun r => by
    rw [← mul_kronecker_mul, Matrix.mul_one]
  unfold swapAvg
  rw [Matrix.mul_sum, Matrix.sum_mul]
  calc ∑ a, ((1 : Matrix Y Y ℂ) ⊗ₖ ιᴴ) * (((1 : Matrix Y Y ℂ) ⊗ₖ basisRightMul m a) * N *
        ((1 : Matrix Y Y ℂ) ⊗ₖ (basisRightMul m a)ᴴ)) * ((1 : Matrix Y Y ℂ) ⊗ₖ ι)
      = ∑ a, ∑ r, ∑ r', (star (ι a r) * ι a r') • (((1 : Matrix Y Y ℂ) ⊗ₖ (basisRightMul mR r * ιᴴ)) * N *
          ((1 : Matrix Y Y ℂ) ⊗ₖ (ι * (basisRightMul mR r')ᴴ))) := by
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [show ((1 : Matrix Y Y ℂ) ⊗ₖ ιᴴ) * (((1 : Matrix Y Y ℂ) ⊗ₖ basisRightMul m a) * N *
            ((1 : Matrix Y Y ℂ) ⊗ₖ (basisRightMul m a)ᴴ)) * ((1 : Matrix Y Y ℂ) ⊗ₖ ι) =
            (((1 : Matrix Y Y ℂ) ⊗ₖ ιᴴ) * ((1 : Matrix Y Y ℂ) ⊗ₖ basisRightMul m a)) * N *
            (((1 : Matrix Y Y ℂ) ⊗ₖ (basisRightMul m a)ᴴ) * ((1 : Matrix Y Y ℂ) ⊗ₖ ι)) by
              simp only [Matrix.mul_assoc], e1 a, e2 a, sum_smul_mul_mul_sum_smul]
    _ = ∑ r, ∑ r', (∑ a, star (ι a r) * ι a r') • (((1 : Matrix Y Y ℂ) ⊗ₖ (basisRightMul mR r * ιᴴ)) * N *
          ((1 : Matrix Y Y ℂ) ⊗ₖ (ι * (basisRightMul mR r')ᴴ))) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun r' _ => Finset.sum_smul.symm
    _ = _ := by
        simp only [sum_star_mul_of_iso hι, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ,
          ↓reduceIte]
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [hX, hZ]
        simp only [Matrix.mul_assoc]

/-- **The right average commutes with the compression to the regular part**, through the compressed passage
`passCompress ι c = (1 ⊗ ιᴴ) c (ι ⊗ 1)`, when the passage commutes with the regular projection. -/
theorem rightAvg_compress {ι : Matrix H K ℂ} (hι : ιᴴ * ι = 1) {mR : Matrix K (K × K) ℂ}
    (hm : ιᴴ * m = mR * (ιᴴ ⊗ₖ ιᴴ)) {c : Matrix (Y × H) (H × Y) ℂ} (creg : MatrixPassNatural c c (ι * ιᴴ))
    (N : Matrix (H × Y) (H × Y) ℂ) :
    (ιᴴ ⊗ₖ (1 : Matrix Y Y ℂ)) * rightAvg m c N * (ι ⊗ₖ (1 : Matrix Y Y ℂ)) =
      rightAvg mR (SymPlGH.Evaluation.Odd.Codes.passCompress ι c)
        ((ιᴴ ⊗ₖ (1 : Matrix Y Y ℂ)) * N * (ι ⊗ₖ (1 : Matrix Y Y ℂ))) := by
  have creg' : c * ((ι * ιᴴ) ⊗ₖ (1 : Matrix Y Y ℂ)) = ((1 : Matrix Y Y ℂ) ⊗ₖ (ι * ιᴴ)) * c := creg
  set cR := SymPlGH.Evaluation.Odd.Codes.passCompress ι c with hcR
  have hcR' : cR = ((1 : Matrix Y Y ℂ) ⊗ₖ ιᴴ) * c * (ι ⊗ₖ (1 : Matrix Y Y ℂ)) := hcR
  have hc1 : c * (ι ⊗ₖ (1 : Matrix Y Y ℂ)) = ((1 : Matrix Y Y ℂ) ⊗ₖ ι) * cR := by
    calc c * (ι ⊗ₖ (1 : Matrix Y Y ℂ))
        = c * ((ι * ιᴴ) ⊗ₖ (1 : Matrix Y Y ℂ)) * (ι ⊗ₖ (1 : Matrix Y Y ℂ)) := by
          rw [Matrix.mul_assoc, ← mul_kronecker_mul, Matrix.mul_assoc, hι]
          simp only [Matrix.mul_one]
      _ = ((1 : Matrix Y Y ℂ) ⊗ₖ ι) * cR := by
          rw [creg', hcR', show ((1 : Matrix Y Y ℂ) ⊗ₖ (ι * ιᴴ)) =
            ((1 : Matrix Y Y ℂ) ⊗ₖ ι) * ((1 : Matrix Y Y ℂ) ⊗ₖ ιᴴ) by rw [← mul_kronecker_mul, Matrix.mul_one]]
          simp only [Matrix.mul_assoc]
  have hc2 : ((1 : Matrix Y Y ℂ) ⊗ₖ ιᴴ) * c = cR * (ιᴴ ⊗ₖ (1 : Matrix Y Y ℂ)) := by
    calc ((1 : Matrix Y Y ℂ) ⊗ₖ ιᴴ) * c
        = ((1 : Matrix Y Y ℂ) ⊗ₖ ιᴴ) * (((1 : Matrix Y Y ℂ) ⊗ₖ (ι * ιᴴ)) * c) := by
          rw [← Matrix.mul_assoc, ← mul_kronecker_mul, ← Matrix.mul_assoc, hι]
          simp only [Matrix.one_mul, Matrix.mul_one]
      _ = cR * (ιᴴ ⊗ₖ (1 : Matrix Y Y ℂ)) := by
          rw [← creg', hcR', show ((ι * ιᴴ) ⊗ₖ (1 : Matrix Y Y ℂ)) =
            (ι ⊗ₖ (1 : Matrix Y Y ℂ)) * (ιᴴ ⊗ₖ (1 : Matrix Y Y ℂ)) by rw [← mul_kronecker_mul, Matrix.mul_one]]
          simp only [Matrix.mul_assoc]
  have hc1' : (ιᴴ ⊗ₖ (1 : Matrix Y Y ℂ)) * cᴴ = cRᴴ * ((1 : Matrix Y Y ℂ) ⊗ₖ ιᴴ) := by
    have h := congrArg conjTranspose hc1
    simpa only [conjTranspose_mul, conjTranspose_kronecker, conjTranspose_one] using h
  have hc2' : cᴴ * ((1 : Matrix Y Y ℂ) ⊗ₖ ι) = (ι ⊗ₖ (1 : Matrix Y Y ℂ)) * cRᴴ := by
    have h := congrArg conjTranspose hc2
    simpa only [conjTranspose_mul, conjTranspose_kronecker, conjTranspose_one, conjTranspose_conjTranspose]
      using h
  have hin : ((1 : Matrix Y Y ℂ) ⊗ₖ ιᴴ) * (c * N * cᴴ) * ((1 : Matrix Y Y ℂ) ⊗ₖ ι) =
      cR * ((ιᴴ ⊗ₖ (1 : Matrix Y Y ℂ)) * N * (ι ⊗ₖ (1 : Matrix Y Y ℂ))) * cRᴴ := by
    rw [show ((1 : Matrix Y Y ℂ) ⊗ₖ ιᴴ) * (c * N * cᴴ) * ((1 : Matrix Y Y ℂ) ⊗ₖ ι) =
      (((1 : Matrix Y Y ℂ) ⊗ₖ ιᴴ) * c) * N * (cᴴ * ((1 : Matrix Y Y ℂ) ⊗ₖ ι)) by simp only [Matrix.mul_assoc],
      hc2, hc2']
    simp only [Matrix.mul_assoc]
  unfold rightAvg
  calc (ιᴴ ⊗ₖ (1 : Matrix Y Y ℂ)) * (cᴴ * swapAvg m (c * N * cᴴ) * c) * (ι ⊗ₖ (1 : Matrix Y Y ℂ))
      = cRᴴ * (((1 : Matrix Y Y ℂ) ⊗ₖ ιᴴ) * swapAvg m (c * N * cᴴ) * ((1 : Matrix Y Y ℂ) ⊗ₖ ι)) * cR := by
        rw [show (ιᴴ ⊗ₖ (1 : Matrix Y Y ℂ)) * (cᴴ * swapAvg m (c * N * cᴴ) * c) * (ι ⊗ₖ (1 : Matrix Y Y ℂ)) =
          ((ιᴴ ⊗ₖ (1 : Matrix Y Y ℂ)) * cᴴ) * swapAvg m (c * N * cᴴ) * (c * (ι ⊗ₖ (1 : Matrix Y Y ℂ))) by
            simp only [Matrix.mul_assoc], hc1', hc1]
        simp only [Matrix.mul_assoc]
    _ = _ := by rw [swapAvg_compress m hι hm, hin]

end Compress

section Restrict

variable {Y K : Type} [Fintype Y] [DecidableEq Y] [Fintype K] [DecidableEq K]

/-- **The right average at the regular part fixes a right-linear map** (`m_R m_R* = 1`, unitary passage). -/
theorem rightAvg_eq_of_comm {mR : Matrix K (K × K) ℂ} (hspec : mR * mRᴴ = 1) {cR : Matrix (Y × K) (K × Y) ℂ}
    (hcR : cRᴴ * cR = 1) (hcR' : cR * cRᴴ = 1) {J : Matrix (K × Y) (K × Y) ℂ}
    (hJ : ∀ a, J * basisRightAct mR cR a = basisRightAct mR cR a * J) : rightAvg mR cR J = J := by
  have hJ' : ∀ a, ((1 : Matrix Y Y ℂ) ⊗ₖ basisRightMul mR a) * (cR * J * cRᴴ) =
      cR * J * cRᴴ * ((1 : Matrix Y Y ℂ) ⊗ₖ basisRightMul mR a) := fun a => by
    have h := hJ a
    unfold basisRightAct at h
    calc ((1 : Matrix Y Y ℂ) ⊗ₖ basisRightMul mR a) * (cR * J * cRᴴ)
        = cR * (cRᴴ * ((1 : Matrix Y Y ℂ) ⊗ₖ basisRightMul mR a) * cR * J) * cRᴴ := by
          simp only [← Matrix.mul_assoc, hcR', Matrix.one_mul]
      _ = cR * (J * (cRᴴ * ((1 : Matrix Y Y ℂ) ⊗ₖ basisRightMul mR a) * cR)) * cRᴴ := by rw [h]
      _ = cR * J * cRᴴ * ((1 : Matrix Y Y ℂ) ⊗ₖ basisRightMul mR a) := by
          simp only [Matrix.mul_assoc, hcR', Matrix.mul_one]
  unfold rightAvg
  rw [swapAvg_eq_of_comm mR hspec hJ']
  simp only [← Matrix.mul_assoc, hcR, Matrix.one_mul]
  simp only [Matrix.mul_assoc, hcR, Matrix.mul_one]

variable {H : Type} [Fintype H] [DecidableEq H]

/-- A map commuting with the regular projection and restricting to `J` moves the regular coordinates by `J`. -/
theorem mul_kron_of_comm {ι : Matrix H K ℂ} (hι : ιᴴ * ι = 1) {T : Matrix (H × Y) (H × Y) ℂ}
    (hT : ((ι * ιᴴ) ⊗ₖ (1 : Matrix Y Y ℂ)) * T = T * ((ι * ιᴴ) ⊗ₖ (1 : Matrix Y Y ℂ)))
    {J : Matrix (K × Y) (K × Y) ℂ} (hTJ : (ιᴴ ⊗ₖ (1 : Matrix Y Y ℂ)) * T * (ι ⊗ₖ (1 : Matrix Y Y ℂ)) = J) :
    T * (ι ⊗ₖ (1 : Matrix Y Y ℂ)) = (ι ⊗ₖ (1 : Matrix Y Y ℂ)) * J := by
  rw [← hTJ]
  calc T * (ι ⊗ₖ (1 : Matrix Y Y ℂ))
      = T * ((ι * ιᴴ) ⊗ₖ (1 : Matrix Y Y ℂ)) * (ι ⊗ₖ (1 : Matrix Y Y ℂ)) := by
        rw [Matrix.mul_assoc, ← mul_kronecker_mul, Matrix.mul_assoc, hι]
        simp only [Matrix.mul_one]
    _ = ((ι * ιᴴ) ⊗ₖ (1 : Matrix Y Y ℂ)) * T * (ι ⊗ₖ (1 : Matrix Y Y ℂ)) := by rw [hT]
    _ = (ι ⊗ₖ (1 : Matrix Y Y ℂ)) * ((ιᴴ ⊗ₖ (1 : Matrix Y Y ℂ)) * T * (ι ⊗ₖ (1 : Matrix Y Y ℂ))) := by
        rw [show ((ι * ιᴴ) ⊗ₖ (1 : Matrix Y Y ℂ)) = (ι ⊗ₖ (1 : Matrix Y Y ℂ)) * (ιᴴ ⊗ₖ (1 : Matrix Y Y ℂ)) by
          rw [← mul_kronecker_mul, Matrix.mul_one]]
        simp only [Matrix.mul_assoc]

/-- **The powers rule for an idempotent restriction** (Section 13): a map commuting with the regular projection,
restricting to a nonzero idempotent and with finitely many rays among its powers has an idempotent power `T^n`,
`n ≥ 1`, restricting to the same idempotent: two powers `T^a = λ T^b`, `a > b ≥ 1`, lie on one ray, `λ = 1` on the
regular part, so the powers of `T` are periodic from `b` on. -/
theorem pow_idem_of_powerRays {ι : Matrix H K ℂ} (hι : ιᴴ * ι = 1) {T : Matrix (H × Y) (H × Y) ℂ}
    (hT : ((ι * ιᴴ) ⊗ₖ (1 : Matrix Y Y ℂ)) * T = T * ((ι * ιᴴ) ⊗ₖ (1 : Matrix Y Y ℂ)))
    {J : Matrix (K × Y) (K × Y) ℂ} (hTJ : (ιᴴ ⊗ₖ (1 : Matrix Y Y ℂ)) * T * (ι ⊗ₖ (1 : Matrix Y Y ℂ)) = J)
    (hJ2 : J * J = J) (hJ0 : J ≠ 0)
    (fin : (Set.range fun n : ℕ => SymPlGH.projectiveRay ℂ (T ^ (n + 1))).Finite) :
    ∃ n : ℕ, 0 < n ∧ T ^ n * T ^ n = T ^ n ∧
      (ιᴴ ⊗ₖ (1 : Matrix Y Y ℂ)) * T ^ n * (ι ⊗ₖ (1 : Matrix Y Y ℂ)) = J := by
  have h1 := mul_kron_of_comm hι hT hTJ
  have hpow : ∀ n : ℕ, T ^ (n + 1) * (ι ⊗ₖ (1 : Matrix Y Y ℂ)) = (ι ⊗ₖ (1 : Matrix Y Y ℂ)) * J := by
    intro n
    induction n with
    | zero => rw [zero_add, pow_one, h1]
    | succ n ih => rw [pow_succ, Matrix.mul_assoc, h1, ← Matrix.mul_assoc, ih, Matrix.mul_assoc, hJ2]
  have hres : ∀ n : ℕ, (ιᴴ ⊗ₖ (1 : Matrix Y Y ℂ)) * T ^ (n + 1) * (ι ⊗ₖ (1 : Matrix Y Y ℂ)) = J := by
    intro n
    rw [Matrix.mul_assoc, hpow n, ← Matrix.mul_assoc, ← mul_kronecker_mul, hι, Matrix.mul_one, one_kronecker_one,
      Matrix.one_mul]
  obtain ⟨i, j, hij, hray⟩ := Set.Finite.exists_lt_map_eq_of_forall_mem
    (f := fun n : ℕ => SymPlGH.projectiveRay ℂ (T ^ (n + 1))) (fun n => Set.mem_range_self n) fin
  have hmem : T ^ (j + 1) ∈ SymPlGH.projectiveRay ℂ (T ^ (i + 1)) := by
    have h := Submodule.mem_span_singleton_self (R := ℂ) (T ^ (j + 1))
    exact (congrArg (fun S : Submodule ℂ _ => T ^ (j + 1) ∈ S) hray).mpr h
  obtain ⟨μ, hμ⟩ := Submodule.mem_span_singleton.mp hmem
  have hJμ : J = μ • J := by
    calc J = (ιᴴ ⊗ₖ (1 : Matrix Y Y ℂ)) * T ^ (j + 1) * (ι ⊗ₖ (1 : Matrix Y Y ℂ)) := (hres j).symm
      _ = μ • ((ιᴴ ⊗ₖ (1 : Matrix Y Y ℂ)) * T ^ (i + 1) * (ι ⊗ₖ (1 : Matrix Y Y ℂ))) := by
        rw [← hμ, Matrix.mul_smul, Matrix.smul_mul]
      _ = μ • J := by rw [hres i]
  have hμ1 : μ = 1 := by
    have h : (μ - 1) • J = 0 := by rw [sub_smul, one_smul, ← hJμ, sub_self]
    rcases smul_eq_zero.mp h with h | h
    · exact sub_eq_zero.mp h
    · exact absurd h hJ0
  rw [hμ1, one_smul] at hμ
  set b := i + 1
  set p := j - i
  have hp : 0 < p := Nat.sub_pos_of_lt hij
  have hbp : T ^ (b + p) = T ^ b := by
    rw [show b + p = j + 1 by omega]
    exact hμ.symm
  have hper : ∀ k r : ℕ, T ^ (b + r + k * p) = T ^ (b + r) := by
    intro k
    induction k with
    | zero => intro r; rw [zero_mul, add_zero]
    | succ k ih =>
      intro r
      rw [show b + r + (k + 1) * p = (b + p) + (r + k * p) by ring, pow_add, hbp, ← pow_add,
        show b + (r + k * p) = b + r + k * p by ring, ih r]
  have hpos : 0 < b * p := Nat.mul_pos (Nat.succ_pos i) hp
  refine ⟨b * p, hpos, ?_, ?_⟩
  · have hb : b ≤ b * p := Nat.le_mul_of_pos_right b hp
    rw [← pow_add, show b * p + b * p = b + (b * p - b) + b * p by omega, hper b (b * p - b),
      show b + (b * p - b) = b * p by omega]
  · obtain ⟨n, hn⟩ : ∃ n, b * p = n + 1 := ⟨b * p - 1, (Nat.succ_pred_eq_of_pos hpos).symm⟩
    rw [hn]
    exact hres n

end Restrict

section FullRep

variable {H Y K : Type} [Fintype H] [DecidableEq H] [Fintype Y] [DecidableEq Y] [Fintype K] [DecidableEq K]
  (m : Matrix H (H × H) ℂ)

/-- **The bimodule extension** `T = L(R(M))` of a map `M` of `A ⊗ Y`: the right average through the passage `c`,
then the left average. -/
def fullRepOp (c : Matrix (Y × H) (H × Y) ℂ) (M : Matrix (H × Y) (H × Y) ℂ) : Matrix (H × Y) (H × Y) ℂ :=
  leftAvg m (rightAvg m c M)

/-- **A full-power representative of an idempotent `J` of the regular part**: an idempotent of `A ⊗ Y`
commuting with the left multiplications, with the right action through the passage `c` and with the regular
projection `ι ιᴴ ⊗ 1`, whose restriction to the regular part is `J`. -/
structure FullPowerRep (c : Matrix (Y × H) (H × Y) ℂ) (ι : Matrix H K ℂ) (J : Matrix (K × Y) (K × Y) ℂ)
    (G : Matrix (H × Y) (H × Y) ℂ) : Prop where
  idem : G * G = G
  left : ∀ x, (leftMulM m x ⊗ₖ (1 : Matrix Y Y ℂ)) * G = G * (leftMulM m x ⊗ₖ (1 : Matrix Y Y ℂ))
  right : ∀ z, cᴴ * ((1 : Matrix Y Y ℂ) ⊗ₖ rightMulM m z) * c * G =
    G * (cᴴ * ((1 : Matrix Y Y ℂ) ⊗ₖ rightMulM m z) * c)
  proj : ((ι * ιᴴ) ⊗ₖ (1 : Matrix Y Y ℂ)) * G = G * ((ι * ιᴴ) ⊗ₖ (1 : Matrix Y Y ℂ))
  restrict : (ιᴴ ⊗ₖ (1 : Matrix Y Y ℂ)) * G * (ι ⊗ₖ (1 : Matrix Y Y ℂ)) = J

/-- The zero map represents the zero projection. -/
theorem fullPowerRep_zero (c : Matrix (Y × H) (H × Y) ℂ) (ι : Matrix H K ℂ) :
    FullPowerRep m c ι 0 0 where
  idem := Matrix.zero_mul 0
  left _ := by rw [Matrix.mul_zero, Matrix.zero_mul]
  right _ := by rw [Matrix.mul_zero, Matrix.zero_mul]
  proj := by rw [Matrix.mul_zero, Matrix.zero_mul]
  restrict := by rw [Matrix.mul_zero, Matrix.zero_mul]

/-- Left multiplication by `x` is the combination of the left multiplications by the basis points. -/
theorem leftMulM_eq_sum (x : H → ℂ) : leftMulM m x = ∑ a, x a • basisLeftMul m a := by
  ext i b
  simp only [leftMulM, basisLeftMul, Matrix.of_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

/-- Right multiplication by `z` is the combination of the right multiplications by the basis points. -/
theorem rightMulM_eq_sum (z : H → ℂ) : rightMulM m z = ∑ a, z a • basisRightMul m a := by
  ext i b
  simp only [rightMulM, basisRightMul, Matrix.of_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

/-- Commuting with the basis left multiplications is commuting with all left multiplications. -/
theorem comm_leftMulM_of_basis {T : Matrix (H × Y) (H × Y) ℂ}
    (hT : ∀ a, (basisLeftMul m a ⊗ₖ (1 : Matrix Y Y ℂ)) * T = T * (basisLeftMul m a ⊗ₖ (1 : Matrix Y Y ℂ)))
    (x : H → ℂ) : (leftMulM m x ⊗ₖ (1 : Matrix Y Y ℂ)) * T = T * (leftMulM m x ⊗ₖ (1 : Matrix Y Y ℂ)) := by
  rw [leftMulM_eq_sum, sum_kronecker', Matrix.sum_mul, Matrix.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [smul_kronecker, Matrix.smul_mul, Matrix.mul_smul, hT a]

/-- Commuting with the basis right actions is commuting with all right actions through the passage. -/
theorem comm_rightAct_of_basis (c : Matrix (Y × H) (H × Y) ℂ) {T : Matrix (H × Y) (H × Y) ℂ}
    (hT : ∀ a, basisRightAct m c a * T = T * basisRightAct m c a) (z : H → ℂ) :
    cᴴ * ((1 : Matrix Y Y ℂ) ⊗ₖ rightMulM m z) * c * T =
      T * (cᴴ * ((1 : Matrix Y Y ℂ) ⊗ₖ rightMulM m z) * c) := by
  have e : cᴴ * ((1 : Matrix Y Y ℂ) ⊗ₖ rightMulM m z) * c = ∑ a, z a • basisRightAct m c a := by
    rw [rightMulM_eq_sum, kronecker_sum', Matrix.mul_sum, Matrix.sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [kronecker_smul, Matrix.mul_smul, Matrix.smul_mul]
    rfl
  rw [e, Matrix.sum_mul, Matrix.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Matrix.smul_mul, Matrix.mul_smul, hT a]

/-- **The regular projection compresses the product** when it is central on each factor:
`ιᴴ m = (ιᴴ m (ι ⊗ ι)) (ιᴴ ⊗ ιᴴ)`. -/
theorem conjTranspose_mul_eq_compress {ι : Matrix H K ℂ} (hι : ιᴴ * ι = 1)
    (regL : m * ((ι * ιᴴ) ⊗ₖ (1 : Matrix H H ℂ)) = ι * ιᴴ * m)
    (regR : m * ((1 : Matrix H H ℂ) ⊗ₖ (ι * ιᴴ)) = ι * ιᴴ * m) :
    ιᴴ * m = ιᴴ * m * (ι ⊗ₖ ι) * (ιᴴ ⊗ₖ ιᴴ) := by
  have hπ : ι * ιᴴ * (ι * ιᴴ) = ι * ιᴴ := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc ιᴴ, hι, Matrix.one_mul]
  have hboth : m * ((ι * ιᴴ) ⊗ₖ (ι * ιᴴ)) = ι * ιᴴ * m := by
    have hk : (ι * ιᴴ) ⊗ₖ (ι * ιᴴ) =
        ((ι * ιᴴ) ⊗ₖ (1 : Matrix H H ℂ)) * ((1 : Matrix H H ℂ) ⊗ₖ (ι * ιᴴ)) := by
      rw [← mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]
    rw [hk, ← Matrix.mul_assoc, regL, Matrix.mul_assoc, regR, ← Matrix.mul_assoc, hπ]
  calc ιᴴ * m = ιᴴ * (ι * ιᴴ * m) := by
        rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hι, Matrix.one_mul]
    _ = ιᴴ * (m * ((ι * ιᴴ) ⊗ₖ (ι * ιᴴ))) := by rw [hboth]
    _ = ιᴴ * m * (ι ⊗ₖ ι) * (ιᴴ ⊗ₖ ιᴴ) := by
        rw [mul_kronecker_mul ι ιᴴ ι ιᴴ]
        simp only [Matrix.mul_assoc]

variable (hassoc : ∀ i a b c, ∑ t, m i (t, c) * m t (a, b) = ∑ t, m i (a, t) * m t (b, c))
  (hfrob : ∀ i j a b, ∑ t, m i (a, t) * star (m b (t, j)) = ∑ t, star (m t (i, j)) * m t (a, b))
  {c : Matrix (Y × H) (H × Y) ℂ} (cu : cᴴ * c = 1) (cu' : c * cᴴ = 1)
  (passMul : ∀ y' v x y'' y, ∑ t, c (y', v) (t, y) * m t (x, y'') =
    ∑ y₁, ∑ s, ∑ t, c (y₁, s) (y'', y) * c (y', t) (x, y₁) * m v (t, s))

include hassoc hfrob in
/-- The bimodule extension commutes with the left multiplications by the basis points. -/
theorem fullRepOp_comm_left (M : Matrix (H × Y) (H × Y) ℂ) (a : H) :
    (basisLeftMul m a ⊗ₖ (1 : Matrix Y Y ℂ)) * fullRepOp m c M =
      fullRepOp m c M * (basisLeftMul m a ⊗ₖ (1 : Matrix Y Y ℂ)) :=
  leftAvg_comm m (basisLeftMul_mul hassoc a) (conjTranspose_mul_basisLeftMul hfrob a) _

include hassoc hfrob cu cu' passMul in
/-- The bimodule extension commutes with the right actions of the basis points. -/
theorem fullRepOp_comm_right (M : Matrix (H × Y) (H × Y) ℂ) (a : H) :
    basisRightAct m c a * fullRepOp m c M = fullRepOp m c M * basisRightAct m c a :=
  leftAvg_comm_basisRightAct m hassoc hfrob cu cu' passMul
    (fun b => rightAvg_comm_basisRightAct m hassoc hfrob cu' M b) a

/-- The bimodule extension commutes with a projection regular on the left, on the first factor. -/
theorem fullRepOp_comm_proj {ι : Matrix H K ℂ} (regL : m * ((ι * ιᴴ) ⊗ₖ (1 : Matrix H H ℂ)) = ι * ιᴴ * m)
    (M : Matrix (H × Y) (H × Y) ℂ) :
    ((ι * ιᴴ) ⊗ₖ (1 : Matrix Y Y ℂ)) * fullRepOp m c M =
      fullRepOp m c M * ((ι * ιᴴ) ⊗ₖ (1 : Matrix Y Y ℂ)) :=
  leftAvg_comm_proj m regL _

/-- **The bimodule extension restricts to the projection**: the compressions of the two averages are the averages
of the regular part, which fix a bimodule map there. -/
theorem fullRepOp_restrict {ι : Matrix H K ℂ} (hι : ιᴴ * ι = 1) {mR : Matrix K (K × K) ℂ}
    (hm : ιᴴ * m = mR * (ιᴴ ⊗ₖ ιᴴ)) (hspec : mR * mRᴴ = 1) (creg : MatrixPassNatural c c (ι * ιᴴ))
    (hcR : (SymPlGH.Evaluation.Odd.Codes.passCompress ι c)ᴴ * SymPlGH.Evaluation.Odd.Codes.passCompress ι c = 1)
    (hcR' : SymPlGH.Evaluation.Odd.Codes.passCompress ι c * (SymPlGH.Evaluation.Odd.Codes.passCompress ι c)ᴴ = 1)
    {M : Matrix (H × Y) (H × Y) ℂ} {J : Matrix (K × Y) (K × Y) ℂ}
    (hMJ : (ιᴴ ⊗ₖ (1 : Matrix Y Y ℂ)) * M = J * (ιᴴ ⊗ₖ (1 : Matrix Y Y ℂ)))
    (hJL : ∀ a, (basisLeftMul mR a ⊗ₖ (1 : Matrix Y Y ℂ)) * J = J * (basisLeftMul mR a ⊗ₖ (1 : Matrix Y Y ℂ)))
    (hJR : ∀ a, J * basisRightAct mR (SymPlGH.Evaluation.Odd.Codes.passCompress ι c) a =
      basisRightAct mR (SymPlGH.Evaluation.Odd.Codes.passCompress ι c) a * J) :
    (ιᴴ ⊗ₖ (1 : Matrix Y Y ℂ)) * fullRepOp m c M * (ι ⊗ₖ (1 : Matrix Y Y ℂ)) = J := by
  have hMJ' : (ιᴴ ⊗ₖ (1 : Matrix Y Y ℂ)) * M * (ι ⊗ₖ (1 : Matrix Y Y ℂ)) = J := by
    rw [hMJ, Matrix.mul_assoc, ← mul_kronecker_mul, hι, Matrix.mul_one, one_kronecker_one, Matrix.mul_one]
  unfold fullRepOp
  rw [leftAvg_compress m hι hm, rightAvg_compress m hι hm creg, hMJ', rightAvg_eq_of_comm hspec hcR hcR' hJR,
    leftAvg_eq_of_comm mR hspec hJL]

include hassoc hfrob cu cu' passMul in
/-- **The full-power representative of an idempotent** (Lemmas 15.16 and 15.17 for idempotents): for a map `M` of
`A ⊗ Y` whose opening is a bimodule idempotent `J ≠ 0` of the regular part, a power `T^n`, `n ≥ 1`, of
`T = L(R(M))` is idempotent, commutes with both actions of `A` and with the regular projection, and restricts to `J`,
when the powers of `T` lie on finitely many rays. -/
theorem fullRepPow_spec {ι : Matrix H K ℂ} (hι : ιᴴ * ι = 1)
    (regL : m * ((ι * ιᴴ) ⊗ₖ (1 : Matrix H H ℂ)) = ι * ιᴴ * m) {mR : Matrix K (K × K) ℂ}
    (hm : ιᴴ * m = mR * (ιᴴ ⊗ₖ ιᴴ)) (hspec : mR * mRᴴ = 1) (creg : MatrixPassNatural c c (ι * ιᴴ))
    (hcR : (SymPlGH.Evaluation.Odd.Codes.passCompress ι c)ᴴ * SymPlGH.Evaluation.Odd.Codes.passCompress ι c = 1)
    (hcR' : SymPlGH.Evaluation.Odd.Codes.passCompress ι c * (SymPlGH.Evaluation.Odd.Codes.passCompress ι c)ᴴ = 1)
    {M : Matrix (H × Y) (H × Y) ℂ} {J : Matrix (K × Y) (K × Y) ℂ}
    (hMJ : (ιᴴ ⊗ₖ (1 : Matrix Y Y ℂ)) * M = J * (ιᴴ ⊗ₖ (1 : Matrix Y Y ℂ))) (hJ2 : J * J = J)
    (hJL : ∀ a, (basisLeftMul mR a ⊗ₖ (1 : Matrix Y Y ℂ)) * J = J * (basisLeftMul mR a ⊗ₖ (1 : Matrix Y Y ℂ)))
    (hJR : ∀ a, J * basisRightAct mR (SymPlGH.Evaluation.Odd.Codes.passCompress ι c) a =
      basisRightAct mR (SymPlGH.Evaluation.Odd.Codes.passCompress ι c) a * J)
    (hJ0 : J ≠ 0) (fin : (Set.range fun n : ℕ => SymPlGH.projectiveRay ℂ (fullRepOp m c M ^ (n + 1))).Finite) :
    ∃ n : ℕ, 0 < n ∧ FullPowerRep m c ι J (fullRepOp m c M ^ n) := by
  have hT := fullRepOp_comm_proj m (c := c) regL M
  have hres := fullRepOp_restrict m hι hm hspec creg hcR hcR' hMJ hJL hJR
  obtain ⟨n, hn, hidem, hrestrict⟩ := pow_idem_of_powerRays hι hT hres hJ2 hJ0 fin
  refine ⟨n, hn, hidem, ?_, ?_, (Commute.pow_right hT n).eq, hrestrict⟩
  · exact comm_leftMulM_of_basis m fun a => (Commute.pow_right (fullRepOp_comm_left m hassoc hfrob M a) n).eq
  · exact comm_rightAct_of_basis m c fun a =>
      (Commute.pow_right (fullRepOp_comm_right m hassoc hfrob cu cu' passMul M a) n).eq

end FullRep

section Composite

variable {H Y : Type} [Fintype H] [DecidableEq H] [Fintype Y] [DecidableEq Y]

/-- The product beside a word after rebracketing: `(a, (b, y)) ↦ m(e_a ⊗ e_b) ⊗ e_y`. -/
def leftComp (m : Matrix H (H × H) ℂ) : Matrix (H × Y) (H × (H × Y)) ℂ :=
  (m ⊗ₖ (1 : Matrix Y Y ℂ)) * (1 : Matrix (H × (H × Y)) (H × (H × Y)) ℂ).submatrix (Equiv.prodAssoc H H Y) id

/-- The product of a word on the right after rebracketing: `((y, b), a) ↦ e_y ⊗ m(e_b ⊗ e_a)`. -/
def swapComp (m : Matrix H (H × H) ℂ) : Matrix (Y × H) ((Y × H) × H) ℂ :=
  ((1 : Matrix Y Y ℂ) ⊗ₖ m) * (1 : Matrix ((Y × H) × H) ((Y × H) × H) ℂ).submatrix (Equiv.prodAssoc Y H H).symm id

/-- The entries of the product beside a word after rebracketing. -/
theorem leftComp_apply (m : Matrix H (H × H) ℂ) (p : H × Y) (a b : H) (y : Y) :
    leftComp m p (a, (b, y)) = if p.2 = y then m p.1 (a, b) else 0 := by
  unfold leftComp
  rw [Matrix.mul_apply, Fintype.sum_eq_single ((a, b), y) (fun q hq => by
    have hne : Equiv.prodAssoc H H Y q ≠ (a, (b, y)) :=
      fun h => hq ((Equiv.prodAssoc H H Y).injective (h.trans rfl))
    show (m ⊗ₖ (1 : Matrix Y Y ℂ)) p q *
      (1 : Matrix (H × (H × Y)) (H × (H × Y)) ℂ) (Equiv.prodAssoc H H Y q) (a, (b, y)) = 0
    rw [Matrix.one_apply_ne hne, mul_zero])]
  simp [kroneckerMap_apply, Matrix.one_apply]

/-- The entries of the product of a word on the right after rebracketing. -/
theorem swapComp_apply (m : Matrix H (H × H) ℂ) (p : Y × H) (y : Y) (b a : H) :
    swapComp m p ((y, b), a) = if p.1 = y then m p.2 (b, a) else 0 := by
  unfold swapComp
  rw [Matrix.mul_apply, Fintype.sum_eq_single (y, (b, a)) (fun q hq => by
    have hne : (Equiv.prodAssoc Y H H).symm q ≠ ((y, b), a) :=
      fun h => hq ((Equiv.prodAssoc Y H H).symm.injective (h.trans rfl))
    show ((1 : Matrix Y Y ℂ) ⊗ₖ m) p q *
      (1 : Matrix ((Y × H) × H) ((Y × H) × H) ℂ) ((Equiv.prodAssoc Y H H).symm q) ((y, b), a) = 0
    rw [Matrix.one_apply_ne hne, mul_zero])]
  simp [kroneckerMap_apply, Matrix.one_apply]

/-- **The left average in composite form**: `L(N) = Λ (1 ⊗ N) Λ*`. -/
theorem leftAvg_eq_comp (m : Matrix H (H × H) ℂ) (N : Matrix (H × Y) (H × Y) ℂ) :
    leftAvg m N = leftComp (Y := Y) m * ((1 : Matrix H H ℂ) ⊗ₖ N) * (leftComp (Y := Y) m)ᴴ := by
  ext ⟨x, y⟩ ⟨x', y'⟩
  simp only [leftAvg, Matrix.sum_apply, Matrix.mul_apply, Fintype.sum_prod_type, kroneckerMap_apply,
    basisLeftMul, Matrix.of_apply, conjTranspose_apply, Matrix.one_apply, leftComp_apply, ite_mul, mul_ite, one_mul,
    mul_one, zero_mul, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
    apply_ite star, star_zero, Finset.sum_ite_irrel, Finset.sum_const_zero]

/-- **The right average on `Y ⊗ A` in composite form**: `(1 ⊗ m)(N ⊗ 1)(1 ⊗ m*) = Ρ (N ⊗ 1) Ρ*`. -/
theorem swapAvg_eq_comp (m : Matrix H (H × H) ℂ) (N : Matrix (Y × H) (Y × H) ℂ) :
    swapAvg m N = swapComp (Y := Y) m * (N ⊗ₖ (1 : Matrix H H ℂ)) * (swapComp (Y := Y) m)ᴴ := by
  ext ⟨y, x⟩ ⟨y', x'⟩
  simp only [swapAvg, Matrix.sum_apply, Matrix.mul_apply, Fintype.sum_prod_type, kroneckerMap_apply,
    basisRightMul, Matrix.of_apply, conjTranspose_apply, Matrix.one_apply, swapComp_apply, ite_mul, mul_ite, one_mul,
    mul_one, zero_mul, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
    apply_ite star, star_zero, Finset.sum_ite_irrel, Finset.sum_const_zero]
  exact Finset.sum_comm

end Composite

end SymPlGH.Evaluation.Odd.Record

namespace SymPlGH.Evaluation.Odd.Codes.FrobCodeFamily

open CategoryTheory Matrix SymPlGH.CopyPartition
open scoped Kronecker

variable {σ : Type} [Fintype σ] [DecidableEq σ] {F : FrobCodeFamily σ}

/-- **The full frame algebra on a word reads as COPY on all points.** -/
theorem Coords.full_wordFrob (C : F.Coords) (w : List σ) :
    WordFrob w 1 (C.read w w (𝟙 (⟨w⟩ : F.Diag))) (C.read (w ++ w) w (F.wordMul w)) (C.read [] w (F.wordUnit w)) := by
  rw [C.read_id, C.read_wordMul, C.read_wordUnit]
  refine WordFrob.of_kron (Matrix.mul_one 1) conjTranspose_one ?_ ?_
  · rw [wordPairMul_submatrix]
    exact copyProduct_supported _
  · rw [wordPairMul_submatrix]
    exact copyProduct_frobenius _

/-- **The full frame algebra on a word** (Theorem 13.16 and Lemma 13.19): the slotwise product and the units of the
letters form a special dagger Frobenius algebra in the code diagrams, supported on the identity of the word. -/
theorem fullFrob (w : List σ) : F.DiagFrob w (𝟙 _) (F.wordMul w) (F.wordUnit w) := by
  obtain ⟨C⟩ := F.nonempty_coords
  exact DiagFrob.of_read C (C.full_wordFrob w)

/-- **The laws of the full slotwise product of the frame word** (Theorem 13.16 and Lemma 13.19). -/
theorem Coords.fullMul_laws (C : F.Coords) :
    SpecialDaggerFrobeniusMatrix C.fullMul C.fullUnit (mat (𝟙 (⟨C.frameWord⟩ : F.Diag))) :=
  (F.fullFrob C.frameWord).word_frob.toFrobCode.frob

/-- **The passage of the frame through a carrier passes the full slotwise product** (Lemma 13.19). -/
theorem Coords.framePass_fullMul (C : F.Coords) {Y : Type} [Fintype Y] [DecidableEq Y] (V : F.Carrier Y) :
    MatrixPassNatural (successiveCablePassage (C.framePass V) (C.framePass V)) (C.framePass V) C.fullMul := by
  have h := MatrixPassNatural.submatrix_source (V.cable_natural (mat_isDiagram (F.wordMul C.frameWord)))
    (wordAppend (fun t => (F.code t).H) C.frameWord C.frameWord).symm
  rw [← V.successive_cable] at h
  exact h

end SymPlGH.Evaluation.Odd.Codes.FrobCodeFamily

namespace SymPlGH.Evaluation.Odd.Record

open Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Codes
open scoped Kronecker ComplexOrder

section Frame

variable {σ : Type} [Fintype σ] [DecidableEq σ] {F : FrobCodeFamily σ} {Cd : F.Coords} {k : ℕ}
  (R : Cd.FrameResolution k) {Y : Type} [Fintype Y] [DecidableEq Y] (V : F.Carrier Y)

/-- **The full-power representative of an idempotent at a resolution of the regular frame** (Lemma 15.17 and Section
13): a map whose opening is a nonzero bimodule idempotent `J` of the regular part has a power `T^n`, `n ≥ 1`, of `T =
L(R(M))` as a full-power representative of `J`, when the powers of `T` lie on finitely many rays. -/
theorem frame_fullPowerRepPow (M : Matrix (Cd.frameCode.H × Y) (Cd.frameCode.H × Y) ℂ)
    (J : Matrix (Fin k × Y) (Fin k × Y) ℂ)
    (hMJ : (R.ιᴴ ⊗ₖ (1 : Matrix Y Y ℂ)) * M = J * (R.ιᴴ ⊗ₖ (1 : Matrix Y Y ℂ))) (hJ2 : J * J = J)
    (hJL : ∀ a, (basisLeftMul (Cd.compMul R.ι) a ⊗ₖ (1 : Matrix Y Y ℂ)) * J =
      J * (basisLeftMul (Cd.compMul R.ι) a ⊗ₖ (1 : Matrix Y Y ℂ)))
    (hJR : ∀ a, J * basisRightAct (Cd.compMul R.ι) (R.carrierPass V) a =
      basisRightAct (Cd.compMul R.ι) (R.carrierPass V) a * J)
    (hJ0 : J ≠ 0)
    (fin : (Set.range fun n : ℕ =>
      SymPlGH.projectiveRay ℂ (fullRepOp Cd.fullMul (Cd.framePass V) M ^ (n + 1))).Finite) :
    ∃ n : ℕ, 0 < n ∧ FullPowerRep Cd.fullMul (Cd.framePass V) R.ι J (fullRepOp Cd.fullMul (Cd.framePass V) M ^ n) := by
  have hm : R.ιᴴ * Cd.fullMul = Cd.compMul R.ι * (R.ιᴴ ⊗ₖ R.ιᴴ) := by
    rw [R.compMul_eq_fullMul]
    exact conjTranspose_mul_eq_compress Cd.fullMul R.iso R.fullMul_mul_range_kronecker_one
      R.fullMul_mul_one_kronecker_range
  exact fullRepPow_spec Cd.fullMul (assoc_apply_of_laws Cd.fullMul_laws) (frobenius_apply_of_laws Cd.fullMul_laws)
    (c := Cd.framePass V) (V.cable_unitary Cd.frameWord).1 (V.cable_unitary Cd.frameWord).2
    (fun y' v x y'' y => passNatural_successive_apply (Cd.framePass_fullMul V) y' v x y y'') R.iso
    R.fullMul_mul_range_kronecker_one hm R.toResolvedFrame.special (R.framePass_range V)
    (R.carrierPass_unitary V).1 (R.carrierPass_unitary V).2 hMJ hJ2 hJL hJR hJ0 fin

end Frame

section Members

open SymPlGH.TwoSorted SymPlGH.TwoSorted.MarkedRectangularOperator SymPlGH.Decision.Spaces
  SymPlGH.Decision.Spaces.Word SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd
  SymPlGH.Evaluation.Odd.Typed SymPlGH.Record.Direct SymPlGH.Evaluation.Odd.Fine
open PlanarCounting.Statement (ExactFieldPresentation)

namespace LinePlacement

variable {L : ExactFieldPresentation} {D : RecordDatum L} {P : Type} [Fintype P] [DecidableEq P]
  {sortP : P → D.sorts} {T : Type} [Fintype T] [DecidableEq T] {qP : ℕ} {Pr : Presentation qP qP}
  {Rp : ResiduePalette Pr} (Lp : LinePlacement D sortP T (Rp := Rp)) (adj : Rp.AdjointClosed)
  {frameMul : Matrix T (T × T) ℂ}
  (mulF : frameMul ∈ Rp.currentCodeMapBank (Fin.append (shores Lp.frameWord) (shores Lp.frameWord))
    (shores Lp.frameWord) (Fin.append (currents Lp.frameWord) (currents Lp.frameWord)) (currents Lp.frameWord)
    (orderedProductChart Lp.frameChart Lp.frameChart) Lp.frameChart)
  (w : List (Fin D.letters))

include mulF in
/-- The product beside a word is a member of the shape bank. -/
theorem shapeMem_leftComp :
    Lp.ShapeMem (.prod .ref (.prod .ref (.word w))) (.prod .ref (.word w))
      (leftComp (Y := WordIdx D.letterDim w) frameMul) :=
  Lp.shapeMem_comp (Lp.shapeMem_assoc_symm .ref .ref (.word w))
    (Lp.shapeMem_kron (Or.inr (ResiduePalette.scaledMem_of_mem (Lp.frameMul_bank mulF))) (Lp.shapeMem_one (.word w)))

include mulF in
/-- The product of a word on the right is a member of the shape bank. -/
theorem shapeMem_swapComp :
    Lp.ShapeMem (.prod (.prod (.word w) .ref) .ref) (.prod (.word w) .ref)
      (swapComp (Y := WordIdx D.letterDim w) frameMul) :=
  Lp.shapeMem_comp (Lp.shapeMem_assoc (.word w) .ref .ref)
    (Lp.shapeMem_kron (Lp.shapeMem_one (.word w)) (Or.inr (ResiduePalette.scaledMem_of_mem (Lp.frameMul_bank mulF))))

include adj mulF in
/-- **The left average of a member is a member**: the frame product, its adjoint and the associators are members. -/
theorem shapeMem_leftAvg {N : Matrix (T × WordIdx D.letterDim w) (T × WordIdx D.letterDim w) ℂ}
    (hN : Lp.ShapeMem (.prod .ref (.word w)) (.prod .ref (.word w)) N) :
    Lp.ShapeMem (.prod .ref (.word w)) (.prod .ref (.word w)) (leftAvg frameMul N) := by
  rw [leftAvg_eq_comp]
  have hL := Lp.shapeMem_leftComp mulF w
  exact Lp.shapeMem_comp (Lp.shapeMem_adjoint adj hL)
    (Lp.shapeMem_comp (Lp.shapeMem_kron (Lp.shapeMem_one .ref) hN) hL)

include adj mulF in
/-- **The right average on the word beside the reference of a member is a member.** -/
theorem shapeMem_swapAvg {N : Matrix (WordIdx D.letterDim w × T) (WordIdx D.letterDim w × T) ℂ}
    (hN : Lp.ShapeMem (.prod (.word w) .ref) (.prod (.word w) .ref) N) :
    Lp.ShapeMem (.prod (.word w) .ref) (.prod (.word w) .ref) (swapAvg frameMul N) := by
  rw [swapAvg_eq_comp]
  have hR := Lp.shapeMem_swapComp mulF w
  exact Lp.shapeMem_comp (Lp.shapeMem_adjoint adj hR)
    (Lp.shapeMem_comp (Lp.shapeMem_kron hN (Lp.shapeMem_one .ref)) hR)

variable {FP : Matrix (WordIdx D.letterDim w × T) (T × WordIdx D.letterDim w) ℂ}
  (passF : FP ∈ Rp.currentCodeMapBank (Fin.append (shores Lp.frameWord) (shores (Lp.wordW w)))
    (Fin.append (shores (Lp.wordW w)) (shores Lp.frameWord)) (Fin.append (currents Lp.frameWord)
      (currents (Lp.wordW w))) (Fin.append (currents (Lp.wordW w)) (currents Lp.frameWord))
    (orderedProductChart Lp.frameChart (Lp.wordCh w)) (orderedProductChart (Lp.wordCh w) Lp.frameChart))

include adj mulF passF in
/-- **The right average of a member is a member**, the passage of the frame through the word being a member. -/
theorem shapeMem_rightAvg {N : Matrix (T × WordIdx D.letterDim w) (T × WordIdx D.letterDim w) ℂ}
    (hN : Lp.ShapeMem (.prod .ref (.word w)) (.prod .ref (.word w)) N) :
    Lp.ShapeMem (.prod .ref (.word w)) (.prod .ref (.word w)) (rightAvg frameMul FP N) := by
  have hc := Lp.shapeMem_framePassage w passF
  have hcs := Lp.shapeMem_adjoint adj hc
  unfold rightAvg
  exact Lp.shapeMem_comp hc (Lp.shapeMem_comp
    (Lp.shapeMem_swapAvg adj mulF w (Lp.shapeMem_comp hcs (Lp.shapeMem_comp hN hc))) hcs)

include adj mulF passF in
/-- **The bimodule extension `T = L(R(M))` of a member is a member.** -/
theorem shapeMem_fullRepOp {M : Matrix (T × WordIdx D.letterDim w) (T × WordIdx D.letterDim w) ℂ}
    (hM : Lp.ShapeMem (.prod .ref (.word w)) (.prod .ref (.word w)) M) :
    Lp.ShapeMem (.prod .ref (.word w)) (.prod .ref (.word w)) (fullRepOp frameMul FP M) :=
  Lp.shapeMem_leftAvg adj mulF w (Lp.shapeMem_rightAvg adj mulF w passF hM)

/-- **The positive powers of a member endomorphism are members.** -/
theorem shapeMem_pow {s : Shape D.letters} {G : Matrix (Shape.Idx T D.letterDim s) (Shape.Idx T D.letterDim s) ℂ}
    (hG : Lp.ShapeMem s s G) : ∀ n : ℕ, 0 < n → Lp.ShapeMem s s (G ^ n)
  | 0, h => absurd h (lt_irrefl 0)
  | 1, _ => by rw [pow_one]; exact hG
  | n + 2, _ => by rw [pow_succ]; exact Lp.shapeMem_comp hG (shapeMem_pow hG (n + 1) (Nat.succ_pos n))

/-- **The powers of a member endomorphism lie on finitely many rays** when the boundary gadgets of the palette have
finitely many rays at every contour. -/
theorem powerRays_finite (hrays : ∀ {n : ℕ} (word : Fin n → Bool), (ResidueBoundaryGadget.rays Rp word).Finite)
    {s : Shape D.letters} {G : Matrix (Shape.Idx T D.letterDim s) (Shape.Idx T D.letterDim s) ℂ}
    (hG : Lp.ShapeMem s s G) : (Set.range fun n : ℕ => SymPlGH.projectiveRay ℂ (G ^ (n + 1))).Finite := by
  have hpow : ∀ n : ℕ, Lp.ShapeMem s s (G ^ (n + 1)) := by
    intro n
    induction n with
    | zero => rw [zero_add, pow_one]; exact hG
    | succ n ih => rw [pow_succ]; exact Lp.shapeMem_comp hG ih
  have hbank := bank_rays_finite (R := Rp) (p := currents (Lp.shapeWord s)) (p' := currents (Lp.shapeWord s))
    (Lp.shapeChart_iso s) (Lp.shapeChart_iso s)
    (hrays (operatorContour (shores (Lp.shapeWord s)) (shores (Lp.shapeWord s))))
  refine (hbank.insert (SymPlGH.projectiveRay ℂ
    (0 : Matrix (Shape.Idx T D.letterDim s) (Shape.Idx T D.letterDim s) ℂ))).subset ?_
  rintro _ ⟨n, rfl⟩
  show SymPlGH.projectiveRay ℂ (G ^ (n + 1)) ∈ _
  rcases hpow n with h0 | hmem
  · rw [h0]
    exact Set.mem_insert _ _
  · exact Set.mem_insert_of_mem _ (ResiduePalette.rays_scaledMem_subset ⟨_, hmem, rfl⟩)

end LinePlacement

end Members

end SymPlGH.Evaluation.Odd.Record
