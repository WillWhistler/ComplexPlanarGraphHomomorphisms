module

public import SymPlGH.Evaluation.Odd.Codes.FrobPassedReader
public import SymPlGH.Evaluation.Odd.Codes.FrobOpenedPlaces
public import SymPlGH.Core.CarrierPassageTensorBlocks

@[expose] public section

attribute [local simp] Function.swap

/-!
# The action of a COPY code by the row of a point of its passage (Section 15)

Section 15, Lemma 13.15 (the diagonal lemma), Lemma 13.19.

For a passage `T` of a COPY code through `Y` and a point `t₀` of the code, the blocks `B_h = B_(t₀ h)` of the row of
`t₀` are orthogonal projections summing to the identity (`FrobPassLaws.magic_of_isCopy`). Beside a second factor `Z`
they are the slices `B_h ⊗ 1` of an action of the code by places (`copyRowAction`, `copyRowAction_placeAction`).

When the point `t₀` crosses a code literally (`C (t₀, u) = e_(u, t₀)` for the crossing `C` of the code through `t₀`'s
code), the half-braid of the two passages through `Y` makes the row natural for the passage of that code
(`passReaderNatural_of_halfBraid`). A family natural for the passage through the first factor of a pair, beside the
identity on the second, is natural for the successive passage through the pair
(`passReaderNatural_successive_kronecker_one`). A unitary matrix with a literal column has the transposed literal row
(`row_literal_of_col`).
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Codes

open Matrix SymPlGH.CopyPartition SymPlGH.Even.Record
open scoped Kronecker

section RowAction

variable {H Y Z : Type} [Fintype H] [DecidableEq H] [Fintype Y] [DecidableEq Y] [Fintype Z] [DecidableEq Z]

/-- **The action of a code by the row of a point of its passage**, beside a second factor: the slice at `h` is
`B_(t₀ h) ⊗ 1`. -/
def copyRowAction (T : Matrix (Y × H) (H × Y) ℂ) (t₀ : H) (Z : Type) [DecidableEq Z] :
    Matrix (Y × Z) (H × (Y × Z)) ℂ :=
  fun yz hyz => passageBlock T t₀ hyz.1 yz.1 hyz.2.1 * (1 : Matrix Z Z ℂ) yz.2 hyz.2.2

/-- The placed slice of the COPY row action at `h` is the passage block at `(t₀, h)` tensored with
    the identity. -/
theorem placeSlice_copyRowAction (T : Matrix (Y × H) (H × Y) ℂ) (t₀ h : H) :
    placeSlice (copyRowAction T t₀ Z) h = passageBlock T t₀ h ⊗ₖ (1 : Matrix Z Z ℂ) := by
  ext ⟨y, z⟩ ⟨y', z'⟩
  rfl

end RowAction

private theorem sum_kron_one {ι A B : Type} [Fintype ι] [Fintype B] [DecidableEq B] (M : ι → Matrix A A ℂ) :
    ∑ i, M i ⊗ₖ (1 : Matrix B B ℂ) = (∑ i, M i) ⊗ₖ (1 : Matrix B B ℂ) := by
  ext ⟨x, z⟩ ⟨y, w⟩
  simp only [kroneckerMap_apply, Matrix.sum_apply, Finset.sum_mul]

/-- The copairing of a COPY code is the identity. -/
theorem FrobCode.cup_of_isCopy {K : FrobCode} (hK : K.IsCopy) (h c : K.H) : K.cup h c = if h = c then 1 else 0 := by
  unfold FrobCode.cup
  rw [hK.2.1, hK.2.2, Matrix.mul_apply]
  simp only [conjTranspose_apply, SymPlGH.Record.Direct.copyProduct, SymPlGH.Record.Direct.unitColumn,
    Matrix.of_apply, mul_one]
  rw [Finset.sum_eq_single h (fun g _ hg => by simp [Ne.symm hg]) (by simp)]
  by_cases e : c = h
  · subst e
    simp
  · simp [e, Ne.symm e]

/-- **The row of a point of a passage of a COPY code is an action by places** (for Lemma 15.17): the
slices `B_(t₀ h) ⊗ 1`
are orthogonal projections summing to the identity, which are the product, unit and dagger laws for the COPY code. -/
theorem copyRowAction_placeAction {K : FrobCode} (hK : K.IsCopy) {Y Z : Type} [Fintype Y] [DecidableEq Y] [Fintype Z]
    [DecidableEq Z] {T : Matrix (Y × K.H) (K.H × Y) ℂ} (hT : FrobPassLaws K T) (t₀ : K.H) :
    K.PlaceAction (copyRowAction T t₀ Z) := by
  have hm := hT.magic_of_isCopy hK
  refine ⟨fun h h' => ?_, ?_, fun h => ?_⟩
  · rw [placeSlice_copyRowAction, placeSlice_copyRowAction, ← mul_kronecker_mul, Matrix.one_mul, hm.rowProduct,
      hK.2.1]
    simp only [placeSlice_copyRowAction]
    rw [Finset.sum_eq_single h (fun g _ hg => by simp [SymPlGH.Record.Direct.copyProduct, Ne.symm hg])
      (by simp)]
    by_cases hh : h = h'
    · subst hh
      simp [SymPlGH.Record.Direct.copyProduct]
    · simp [SymPlGH.Record.Direct.copyProduct, hh, Ne.symm hh]
  · rw [hK.2.2]
    simp only [SymPlGH.Record.Direct.unitColumn, Matrix.of_apply, one_smul, placeSlice_copyRowAction]
    rw [sum_kron_one, hm.rowSum, Matrix.one_kronecker_one]
  · simp only [placeSlice_copyRowAction, FrobCode.cup_of_isCopy hK, ite_smul, one_smul, zero_smul]
    simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    rw [conjTranspose_kronecker, conjTranspose_one, (hm.hermitian t₀ h).eq]

section Natural

variable {P Q Y Z W : Type} [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q] [Fintype Y] [DecidableEq Y]
  [Fintype Z] [DecidableEq Z] [Fintype W] [DecidableEq W]

/-- **The row of a point crossing a code literally is natural for the passage of that code** (for
Lemma 15.17): from the half-braid of the passages `R` of the code and `S` of the point's code through `Y`,
`R_(a c) B_(t₀ x) = Σ_(b, x') C_((x', b), (c, x)) B_(t₀ x') R_(a b)`. -/
theorem passReaderNatural_of_halfBraid {C : Matrix (Q × P) (P × Q) ℂ} {R : Matrix (Y × P) (P × Y) ℂ}
    {S : Matrix (Y × Q) (Q × Y) ℂ} (hC : ProbeHalfBraid C R S) (t₀ : Q)
    (hlit : ∀ u (i : P × Q), C (t₀, u) i = if i = (u, t₀) then 1 else 0) :
    PassReaderNatural R C (passageBlock S t₀) := by
  intro a c x
  have e := hC c a x t₀
  simp only [hlit, ite_smul, one_smul, zero_smul] at e
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true] at e
  rw [e, Fintype.sum_prod_type, Finset.sum_comm]
  rfl

/-- **Naturality through the first factor of a pair gives naturality through the pair** beside the identity on the
second factor. -/
theorem passReaderNatural_successive_kronecker_one {A : Matrix (Y × P) (P × Y) ℂ} {B : Matrix (Z × P) (P × Z) ℂ}
    {line : Matrix (W × P) (P × W) ℂ} {ρ : W → Matrix Y Y ℂ} (h : PassReaderNatural A line ρ) :
    PassReaderNatural (successiveCarrierPassage A B) line (fun x => ρ x ⊗ₖ (1 : Matrix Z Z ℂ)) := by
  intro a c x
  rw [passageBlock_successiveCarrierPassage, Finset.sum_mul]
  have e1 : ∀ g, (passageBlock A g c ⊗ₖ passageBlock B a g) * (ρ x ⊗ₖ (1 : Matrix Z Z ℂ)) =
      ∑ b, ∑ x', passageBlock line b c x' x • ((ρ x' * passageBlock A g b) ⊗ₖ passageBlock B a g) := by
    intro g
    rw [← mul_kronecker_mul, Matrix.mul_one, h g c x]
    ext p q
    simp only [kroneckerMap_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  simp only [e1]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x' _ => ?_
  rw [passageBlock_successiveCarrierPassage, Matrix.mul_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [← mul_kronecker_mul, Matrix.one_mul]

end Natural

/-- **A unitary matrix with a literal column has the literal row**: if `T e_(b₀) = e_(a₀)` and `Tᴴ T = 1`, the row
`a₀` of `T` is `e_(b₀)ᵀ`. -/
theorem row_literal_of_col {A B : Type} [Fintype A] [DecidableEq A] [DecidableEq B] {T : Matrix A B ℂ}
    (hT : Tᴴ * T = 1) (a₀ : A) (b₀ : B) (hcol : ∀ a, T a b₀ = if a = a₀ then 1 else 0) (b : B) :
    T a₀ b = if b = b₀ then 1 else 0 := by
  have e := congrFun (congrFun hT b₀) b
  simp only [Matrix.mul_apply, conjTranspose_apply, hcol] at e
  rw [Finset.sum_eq_single a₀ (fun x _ hx => by simp [hx]) (by simp)] at e
  simp only [ite_true, star_one, one_mul, Matrix.one_apply] at e
  rw [e]
  by_cases hb : b = b₀
  · subst hb
    simp
  · simp [hb, Ne.symm hb]

end SymPlGH.Evaluation.Odd.Codes
