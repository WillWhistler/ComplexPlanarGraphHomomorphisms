module

public import SymPlGH.Evaluation.Ordinary.Record.Compiler.CompilerValueCodeCharge
public import SymPlGH.Evaluation.Ordinary.ClassChargeCommute
public import SymPlGH.Evaluation.Ordinary.ClassCableReturn
public import SymPlGH.Evaluation.Ordinary.Record.Compiler.CompilerValueOddOverlap

@[expose] public section

attribute [local simp] Function.swap

/-!
# The commutation of the code charges of the compiled lines

Lemma 17.8 (all charges `Pi_w` commute; the transports
of the fields and their commutation). The transport of a state with passage blocks `W_z` acts on
matrices by `T X = Σ_z conj(W_z) X W_zᵀ` (`codeTransport`). On the transposed atoms it is the code
charge: `T (P_bᵀ) = P_{σ b}ᵀ` when `W_z P_b = P_{σ b} W_z` and `Σ_z W_z W_z* = 1`
(`codeTransport_atom`). So two states whose transports commute on the code have commuting charges
(`perm_commute_of_transport`).

For the line letters of the compiled expression (`lineLetterPass`) the charges of two even lines
with overlapping moments commute by the pointwise product of one-strand blocks
(`evenLineCharge_commute`). Every other pair is covered by the commutation of their transports on
the code (`TransportsCommuteOffOverlap`); together these give the pairwise commutation of the code
charges of the lines (`codeLineCharge_commute`), the hypothesis `hcomm` of `hzero_codeLineCharge`.
-/

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Ordinary

open SymPlGH.Evaluation.Parity SymPlGH.Evaluation.Structural SymPlGH.Decision.Spaces Word
open Matrix
open scoped BigOperators

variable {n : ℕ} (C : CodeAtoms (Fin n))

/-- **The transport of a state on matrices** (Lemma 17.8): `T X = Σ_z conj(W_z) X W_zᵀ` for the
passage blocks `W_z` of the state. -/
def codeTransport {Z : Type} [Fintype Z] (W : Z → Matrix (Fin n) (Fin n) ℂ)
    (X : Matrix (Fin n) (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  ∑ z, (W z).map star * X * (W z)ᵀ

/-- **On the transposed atoms the transport is the code charge.** -/
theorem codeTransport_atom {Z : Type} [Fintype Z] {W : Z → Matrix (Fin n) (Fin n) ℂ}
    {σ : Equiv.Perm C.A} (hW : ∀ z b, W z * C.P b = C.P (σ b) * W z)
    (hu : ∑ z, W z * (W z)ᴴ = 1) (b : C.A) :
    codeTransport W (C.P b)ᵀ = (C.P (σ b))ᵀ := by
  have e : ∀ z, (W z).map star * (C.P b)ᵀ * (W z)ᵀ = (W z * C.P b * (W z)ᴴ)ᵀ := by
    intro z
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.mul_assoc]
    first | (refine congrArg (HMul.hMul _) ?_; rfl) | (refine congrArg (HSMul.hSMul _) ?_; rfl) | (refine congrArg (fun t => t * _) ?_; rfl) | congr 1
  have hsum : ∑ z, W z * C.P b * (W z)ᴴ = C.P (σ b) := by
    simp only [hW, Matrix.mul_assoc]
    rw [← Matrix.mul_sum, hu, Matrix.mul_one]
  unfold codeTransport
  simp only [e]
  rw [← Matrix.transpose_sum, hsum]

end SymPlGH.Evaluation.Ordinary

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

open SymPlGH.Evaluation.Parity SymPlGH.Evaluation.Structural SymPlGH.Decision.Spaces Word
open SymPlGH.Evaluation.Ordinary
open Matrix

variable {q : ℕ} {K : Type} [Field K] {ι : K →+* ℂ} {M : Matrix (Fin q) (Fin q) K}
  (Lf : SymPlGH.Assembly.OrdinaryLift fun x y => ι (M x y)) (hdiag : ∀ a, Lf.core a a = 1)
  (scale : Lf.scale = 1) (frt : SymPlGH.FiniteType.OrdinaryFRT M) {N r₀ : ℕ} (hr₀ : Odd r₀)
  (hrh₀ : r₀ < Lf.period) (hW₀ : ∃ a, liftMoment Lf a r₀ ≠ 0)

/-- The passage blocks of the state of a line letter. -/
abbrev letterBlocks (ℓ : LineLetter N) :
    cI (triangleDataOfLift Lf hdiag) (codePK (codeAtomsOf (liftCodeModel Lf frt)))
      (lineLetterPass Lf hdiag scale frt hr₀ hrh₀ hW₀ ℓ).word → Matrix (Fin Lf.order) (Fin Lf.order) ℂ :=
  cableBlock (wordCable (triangleDataOfLift Lf hdiag) (codePK (codeAtomsOf (liftCodeModel Lf frt)))
    (lineLetterPass Lf hdiag scale frt hr₀ hrh₀ hW₀ ℓ).word) (lineLetterPass Lf hdiag scale frt hr₀ hrh₀ hW₀ ℓ).state

/-- The cable block of the empty word at the unit state is the identity. -/
theorem cableBlock_empty_one (D : TriangleData Lf.order)
    (PK : Matrix (Fin Lf.order × Fin Lf.order) (Fin Lf.order × Fin Lf.order) ℂ) (u : Unit) :
    cableBlock (wordCable D PK .empty) (fun _ => (1 : ℂ)) u = 1 := by
  ext i j
  show ∑ x : Unit, wordCable D PK .empty (u, i) (j, x) * 1 = _
  simp only [mul_one, Finset.univ_unique, Finset.sum_singleton]
  rfl

/-- **The blocks and the norm of the state of a line letter**: the blocks permute the code atoms by
the charge of the letter, and the state is a unit vector. -/
theorem lineLetterPass_spec (ℓ : LineLetter N) :
    (∀ y b, letterBlocks Lf hdiag scale frt hr₀ hrh₀ hW₀ ℓ y * (codeAtomsOf (liftCodeModel Lf frt)).P b =
      (codeAtomsOf (liftCodeModel Lf frt)).P ((lineLetterPass Lf hdiag scale frt hr₀ hrh₀ hW₀ ℓ).charge b) *
        letterBlocks Lf hdiag scale frt hr₀ hrh₀ hW₀ ℓ y) ∧
    ∑ x, star ((lineLetterPass Lf hdiag scale frt hr₀ hrh₀ hW₀ ℓ).state x) *
      (lineLetterPass Lf hdiag scale frt hr₀ hrh₀ hW₀ ℓ).state x = 1 := by
  unfold letterBlocks lineLetterPass
  by_cases hW : ∃ a, liftMoment Lf a ((ℓ.1 : ℕ) + N) ≠ 0
  · rw [dite_eq_left_of_eq_true (eq_true hW)]
    by_cases hd : Even ((ℓ.1 : ℕ) + N)
    · rw [dite_eq_left_of_eq_true (eq_true hd)]
      exact ⟨Classical.choose_spec (evenLineCharge_spec Lf hdiag scale frt hd (by omega) hW),
        evenLineT_norm Lf hW⟩
    · rw [dite_eq_right_of_eq_false (eq_false hd)]
      by_cases ho : ℓ.2 = true
      · rw [ite_eq_left_of_eq_true _ _ (eq_true ho)]
        exact ⟨Classical.choose_spec (dualLineCharge_spec Lf hdiag scale frt hr₀
          (odd_dualRep Lf (Nat.not_even_iff_odd.mp hd)) hrh₀ hW₀ (dualRep_live Lf hW)),
          dualLineT_norm Lf hW₀ (dualRep_live Lf hW)⟩
      · rw [ite_eq_right_of_eq_false _ _ (eq_false ho)]
        exact ⟨Classical.choose_spec (lineCharge_spec Lf hdiag scale frt hr₀
          (Nat.not_even_iff_odd.mp hd) hrh₀ hW₀ hW), lineT_norm Lf hW₀ hW⟩
  · rw [dite_eq_right_of_eq_false (eq_false hW)]
    refine ⟨fun y b => ?_, by simp⟩
    rw [cableBlock_empty_one]
    simp

end SymPlGH.Evaluation.Ordinary.TypedRecord
