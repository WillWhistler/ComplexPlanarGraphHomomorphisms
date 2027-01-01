module

public import SymPlGH.Core.MixedProbeCableUnitary
public import SymPlGH.Core.ProbeHalfBraidRangeChart
public import SymPlGH.Core.Checkerboard.CheckerboardReturnCovariance
public import SymPlGH.Core.ChannelAnchoredOperator

/-!
# The own passage of a maximal code permutes the matched diagonal of a current

See Section 14.

Let `C_(h,a)` be the blocks of a passage `A` of a code through one site whose blocks are
projections (`CheckerboardBlockProjections`) and whose vacuum row reads the atoms,
`C_(r,a) = P_a`. Then:

* `ownBlock_mul_atom`: `C_(h,a) P_a = [h = r] P_a` (Section 14);
* `mixedBlock_entries`: the mixed cable of `A` through both sites of the matrix host acts on a
  matrix `X` as `X ↦ ∑_k C_(k,a) X C_(k,a')` from the input `a` to the output `a'`;
* `ownMixed_matched`: on a current spanned by `W P_g` with `W P_g Wᴴ = P_(σ g)`, the restriction of
  the mixed cable sends `e_a ⊗ (W P_(σ⁻¹ a))` to `(W P_(σ⁻¹ a)) ⊗ e_(σ⁻¹ a)`: it permutes the matched
  diagonal of the left action of the atoms, `X ↦ P_a X`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.CopyPartition

open Matrix
open SymPlGH.ChannelProjection (entries)
open scoped Matrix

variable {I X Y : Type} [Fintype I] [DecidableEq I] [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]

/-- **The blocks of the own passage fix the atom at the vacuum** (Section 14):
`C_(h,a) P_a = [h = r] P_a`. -/
theorem ownBlock_mul_atom {A : Matrix (I × X) (X × I) ℂ} (blocks : CheckerboardBlockProjections A)
    {P : X → Matrix I I ℂ} {r : X} (vacuum : ∀ a, passageBlock A r a = P a) (h a : X) :
    passageBlock A h a * P a = if h = r then P a else 0 := by
  rw [← vacuum a, blocks.columnProduct]
  by_cases hr : h = r
  · subst hr; simp
  · simp [hr]

/-- The atoms read by the vacuum row are orthogonal projections. -/
theorem vacuumAtom_mul {A : Matrix (I × X) (X × I) ℂ} (blocks : CheckerboardBlockProjections A)
    {P : X → Matrix I I ℂ} {r : X} (vacuum : ∀ a, passageBlock A r a = P a) (a b : X) :
    P a * P b = if a = b then P a else 0 := by
  rw [← vacuum a, ← vacuum b, blocks.rowProduct]

/-- **The mixed cable on matrices**: the block from the input `a` to the output `a'` acts on the
entries of `M` as `M ↦ ∑_k C_(k,a) M C_(k,a')`. -/
theorem mixedBlock_entries (A : Matrix (I × X) (X × I) ℂ) (a' a : X) (M : Matrix I I ℂ) :
    passageBlock (mixedProbePassage A A) a' a *ᵥ entries M =
      entries (∑ k, passageBlock A k a * M * passageBlock A k a') := by
  funext ⟨u, v⟩
  have rhs : entries (∑ k, passageBlock A k a * M * passageBlock A k a') (u, v) =
      ∑ k, ∑ b, ∑ c, passageBlock A k a u b * M b c * passageBlock A k a' c v := by
    simp only [entries, Matrix.sum_apply, Matrix.mul_apply, Finset.sum_mul]
    exact Finset.sum_congr rfl fun k _ => Finset.sum_comm
  rw [rhs]
  simp only [Matrix.mulVec, dotProduct, entries, Fintype.sum_prod_type]
  change ∑ b, ∑ c, mixedProbePassage A A ((u, v), a') (a, (b, c)) * M b c = _
  simp only [mixedProbePassage_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  rw [Finset.sum_congr rfl fun x _ => Finset.sum_comm, Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ => by ring

/-- **The own passage permutes the matched diagonal of the left atom action** (Section 14). On a
current with the isometric chart `J` whose column `y` is `c · W P_(ψ y)`, with `W` unitary and
`W P_g Wᴴ = P_(σ g)`, the restricted mixed cable of the own passage sends the matched column
`(a, ψ⁻¹ σ⁻¹ a)` to `(ψ⁻¹ σ⁻¹ a, σ⁻¹ a)`. -/
theorem ownMixed_matched {A : Matrix (I × X) (X × I) ℂ} (blocks : CheckerboardBlockProjections A)
    {P : X → Matrix I I ℂ} {r : X} (vacuum : ∀ a, passageBlock A r a = P a)
    (W : Matrix I I ℂ) (unitary : Wᴴ * W = 1) (σ : Equiv.Perm X) (sat : ∀ g, W * P g * Wᴴ = P (σ g))
    (J : Matrix (I × I) Y ℂ) (iso : Jᴴ * J = 1) (ψ : Y ≃ X) (c : ℂ)
    (col : ∀ y i j, J (i, j) y = c * (W * P (ψ y)) i j) (a : X) :
    restrictProbePassage J (mixedProbePassage A A) *ᵥ
        (Pi.single (a, ψ.symm (σ.symm a)) 1 : X × Y → ℂ) =
      Pi.single (ψ.symm (σ.symm a), σ.symm a) 1 := by
  set g := σ.symm a with hg
  set y := ψ.symm g with hy
  have colVec : ∀ y', J *ᵥ (Pi.single y' 1 : Y → ℂ) = c • entries (W * P (ψ y')) := by
    intro y'
    funext ⟨i, j⟩
    rw [Matrix.mulVec_single_one]
    exact col y' i j
  have idem : P g * P g = P g := by rw [vacuumAtom_mul blocks vacuum]; simp
  -- `W P_g = P_a W P_g`
  have left : W * P g = P a * (W * P g) := by
    have hσ : σ g = a := by rw [hg]; exact σ.apply_symm_apply a
    calc W * P g = W * (P g * P g) := by rw [idem]
      _ = (W * P g * Wᴴ) * (W * P g) := by
        simp only [Matrix.mul_assoc]
        rw [← Matrix.mul_assoc Wᴴ W, unitary, Matrix.one_mul]
      _ = P a * (W * P g) := by rw [sat, hσ]
  have act : ∀ j : X, passageBlock (mixedProbePassage A A) j a *ᵥ (J *ᵥ (Pi.single y 1 : Y → ℂ)) =
      if j = g then J *ᵥ (Pi.single y 1 : Y → ℂ) else 0 := by
    intro j
    rw [colVec, Matrix.mulVec_smul, mixedBlock_entries]
    have each : ∀ k, passageBlock A k a * (W * P (ψ y)) * passageBlock A k j =
        if k = r then W * P g * P j else 0 := by
      intro k
      have hψ : ψ y = g := by rw [hy]; exact ψ.apply_symm_apply g
      rw [hψ, left, ← Matrix.mul_assoc, ownBlock_mul_atom blocks vacuum]
      by_cases hk : k = r
      · subst hk
        simp only [ite_true]
        rw [← left, Matrix.mul_assoc, Matrix.mul_assoc, vacuum]
      · simp only [hk, ite_false, Matrix.zero_mul]
    rw [Finset.sum_congr rfl fun k _ => each k, Finset.sum_ite_eq']
    simp only [Finset.mem_univ, ite_true]
    rw [Matrix.mul_assoc, vacuumAtom_mul blocks vacuum]
    have hψ : ψ y = g := by rw [hy]; exact ψ.apply_symm_apply g
    by_cases hj : g = j
    · subst hj
      simp only [ite_true, hψ]
    · have hj' : ¬ j = g := Ne.symm hj
      simp only [hj, hj', ite_false, Matrix.mul_zero]
      funext p
      simp [entries]
  funext ⟨y', j⟩
  have entry : (restrictProbePassage J (mixedProbePassage A A) *ᵥ
      (Pi.single (a, y) 1 : X × Y → ℂ)) (y', j) =
      (Jᴴ *ᵥ (passageBlock (mixedProbePassage A A) j a *ᵥ (J *ᵥ (Pi.single y 1 : Y → ℂ)))) y' := by
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, ← restrictProbePassage_block]
    simp only [mul_one, Matrix.mulVec, dotProduct, Pi.single_apply, Prod.mk.injEq,
      mul_ite, mul_zero, Fintype.sum_prod_type]
    rw [Finset.sum_eq_single a (fun b _ hb => by simp [hb]) (by simp)]
    rw [Finset.sum_eq_single y (fun b _ hb => by simp [hb]) (by simp)]
    simp [passageBlock]
  rw [entry, act]
  by_cases hj : j = g
  · simp only [hj, ite_true]
    rw [Matrix.mulVec_mulVec, iso, Matrix.one_mulVec]
    simp only [Pi.single_apply, Prod.mk.injEq, and_true]
  · simp only [hj, ite_false, Matrix.mulVec_zero]
    simp [hj]

end SymPlGH.CopyPartition
