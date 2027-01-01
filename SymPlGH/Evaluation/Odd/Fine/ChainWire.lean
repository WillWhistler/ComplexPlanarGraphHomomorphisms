module

public import SymPlGH.Evaluation.Odd.Fine.ChainReference
public import SymPlGH.Evaluation.Odd.Chains.BimPullback

/-!
# The openings over the old reference inside the openings over the extended reference
(Lemmas 13.19 and 15.17)

Lemma 13.19 (with `F(Y) = K_a ⊗ Y`, left multiplication and right action `r_Y = (m_a ⊗ I)(I ⊗ c_Y^{-1})`),
Lemma 15.17 (`F_R(X_)` is the direct sum over the position pairs `c` of the transported `X^c`, each with its
passage) and Lemma 15.16.

Let `ρ = chainStarAlgHom R' R` be the inclusion of the old reference in the extended reference, with
column map `K = chainMat R' R`. For every carrier `P` of the extended family, the opening of `P` over
the old reference (through the old codes) maps into the opening of `P` over the extended reference by
`K ⊗ 1`:

* `refAlg_chainMat`: `ρ(T) K = K T`: on columns, `L'_(K(Tη)) K = K L_(Tη)` (`chainMat_mul`);
* `frobRight_chainMat`: `R'_(K a) K = K R_a` for the right multiplications;
* `compPass_adj_chainMat`: `c'ᴴ (1 ⊗ K) = (K ⊗ 1) cᴴ`, from `compPass_chainMat` and unitarity;
* `openedRight_chainMat`: hence `K ⊗ 1` intertwines the right actions `openedRight` of `T` and of
  `ρ(T)`;
* `kron_chainMat_iso`: `(K ⊗ 1)ᴴ (K ⊗ 1) = c · 1`.

`chainWire R' R he P`: the map `K ⊗ 1` as a map of bimodules over the old reference, from the opening
of `P` over the old reference to the opening of `P` over the extended reference pulled back along `ρ`
(both at the whole reference, `corner_one`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Evaluation.Odd.Fine

open Matrix MulOpposite SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily
open scoped Kronecker

/-- **The whole reference as a component**: the identity coordinates. -/
theorem corner_one {σ : Type} [Fintype σ] [DecidableEq σ] {F : CodeFamily σ} {n : ℕ} {sort : Fin (n + 2) → σ}
    {k : ℕ} (S : F.SlotResolution sort k) : CornerData S.refAlg (1 : Matrix (Fin k) (Fin k) ℂ) :=
  ⟨by rw [conjTranspose_one, Matrix.mul_one], fun T _ => by
    rw [conjTranspose_one, Matrix.mul_one, Matrix.one_mul, Matrix.mul_one]⟩

/-- The identity lies in the reference algebra of a slot resolution. -/
theorem one_mem_refAlg' {σ : Type} [Fintype σ] [DecidableEq σ] {F : CodeFamily σ} {n : ℕ}
    {sort : Fin (n + 2) → σ} {k : ℕ} (S : F.SlotResolution sort k) :
    (1 : Matrix (Fin k) (Fin k) ℂ) * (1 : Matrix (Fin k) (Fin k) ℂ)ᴴ ∈ S.refAlg := by
  rw [conjTranspose_one, Matrix.mul_one]
  exact one_mem _

variable {σ σ' : Type} [Fintype σ] [DecidableEq σ] [Fintype σ'] [DecidableEq σ'] {F : CodeFamily σ'}
  {e : σ → σ'} {n : ℕ} {old : Fin (n + 2) → σ} {M : ℕ} {new : Fin M → σ'} {k k' : ℕ}
  (R' : F.SlotResolution (extSort (e ∘ old) M new) k') (R : (F.restrictSorts e).SlotResolution old k)
  (he : Function.Injective e)

variable {Y : Type} [Fintype Y] [DecidableEq Y] (P : F.Carrier Y)

/-- The opening of the carrier over the old reference (through the old codes), at the whole reference. -/
abbrev oldOpening : Chains.RefBimodule R.refAlg :=
  R.openedCarrier (Carrier.restrictSorts F e P) (corner_one R) (one_mem_refAlg' R)

end SymPlGH.Evaluation.Odd.Fine
