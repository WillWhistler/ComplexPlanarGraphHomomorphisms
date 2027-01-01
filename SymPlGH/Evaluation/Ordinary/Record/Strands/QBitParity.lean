module

public import SymPlGH.Evaluation.Ordinary.Record.Strands.QBitPhase
public import SymPlGH.Evaluation.Ordinary.Record.Strands.QBitPorts

/-!
# The totals of the bit blocks of a homogeneous family

See Lemma 17.27.

The parity of a letter in bit coordinates is the parity of its bit beside the identity on the matrix part (`parOp`); on
a word it is the parity of the bits of the word beside the identity (`posOp_parOp`). A Kronecker form homogeneous of a
degree `off` for these parities (`hhom`) has every nonzero bit block of total `off` (`bitSum_of_homog`), the hypothesis
`hpar` of the bit split of the atoms.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord.LabelProp

open SymPlGH.Decision.Spaces Word OrderedCoordinateMatrix
open SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Ordinary SymPlGH.Evaluation.Ordinary.TypedRecord
open Matrix
open scoped Matrix Kronecker BigOperators

section Bits

variable {n : ℕ} {μ : Fin n → ℕ}

/-- The parities of the bits of a word by position are the parity of the bits of the word. -/
theorem posOp_parM : ∀ w : List (Fin n), posOp w (fun _ => parM μ) = qWordPar (μ := μ) w
  | [] => by
    ext b b'
    simp [posOp_nil_apply, qWordPar, sgnOf]
  | x :: w => by
    have ih := posOp_parM w
    ext ⟨c, b⟩ ⟨c', b'⟩
    rw [posOp_cons_apply]
    have hs : PosFam.shift 1 (fun _ : ℕ => parM μ) = fun _ => parM μ := rfl
    rw [hs, ih]
    simp only [parM, qWordPar, diagonal_apply, Prod.mk.injEq]
    by_cases hc : c = c'
    · subst hc
      by_cases hb : b = b'
      · subst hb
        simp only [↓reduceIte, and_self, Fin.sum_univ_succ, List.length_cons]
        rw [sgnOf_add]
        rfl
      · simp [hb]
    · simp [hc]

/-- **A bit matrix homogeneous of a degree has every nonzero entry at bit pairs of that total.** -/
theorem bitSum_of_qWordPar {wo wi : List (Fin n)} (B : Matrix (WordIdx μ wo) (WordIdx μ wi) ℂ) (off : Fin 2)
    (h : qWordPar (μ := μ) wo * B * qWordPar (μ := μ) wi = sgnOf off • B) (y' : WordIdx μ wo) (y : WordIdx μ wi)
    (hne : B y' y ≠ 0) : bitSum wo wi (y', y) = off := by
  have e := congrFun (congrFun h y') y
  rw [qWordPar, qWordPar, Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.smul_apply, smul_eq_mul] at e
  have e2 : sgnOf (∑ p : Fin wo.length, fin2 (bitAt wo p y')) * sgnOf (∑ p : Fin wi.length, fin2 (bitAt wi p y)) =
      sgnOf off := by
    have : (sgnOf (∑ p : Fin wo.length, fin2 (bitAt wo p y')) * sgnOf (∑ p : Fin wi.length, fin2 (bitAt wi p y)) -
        sgnOf off) * B y' y = 0 := by
      rw [sub_mul, ← e]
      ring
    exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_right hne)
  rw [← sgnOf_add] at e2
  have e3 := sgnOf_inj e2
  rw [← e3, bitSum, Fintype.sum_sum_type]
  rfl

end Bits

section Coords

variable {J₀ : Type} [Fintype J₀] [DecidableEq J₀] {n : ℕ} {K : KronCoords n J₀} (C : QCoordsK K)

/-- **The parity of a word in bit coordinates** is the parity of its bits beside the identity on the matrix parts. -/
theorem posOp_parOp (w : List (Fin n)) :
    posOp w (fun _ => parOp C) = krW C.sp (diagonal fun _ => (1 : ℂ)) (qWordPar (μ := C.μx) w) := by
  rw [posOp_krW C.sp w (fun _ => parOp C) (fun _ _ => diagonal fun _ => 1) (fun _ => parM C.μx) (fun _ _ => rfl),
    posOp_parM]
  congr 1
  rw [show (fun _ : ℕ => fun _ : Fin n => (diagonal fun _ => (1 : ℂ))) = (1 : PosFam C.dim₀) from by
    funext k x; exact diagonal_one, posOp_one, ← diagonal_one]

/-- **A Kronecker form homogeneous of a degree for the parities of the bits has its nonzero bit blocks of that
total** (the hypothesis `hpar` of the bit split of the atoms). -/
theorem bitSum_of_homog {wo wi : List (Fin n)} (X : Matrix (WordIdx K.dim wo) (WordIdx K.dim wi) ℂ) (off : Fin 2)
    (hhom : posOp wo (fun _ => parOp C) * X * posOp wi (fun _ => parOp C) = sgnOf off • X)
    (j : WordIdx C.dim₀ wo) (i : WordIdx C.dim₀ wi) (y : WordIdx C.μx wo × WordIdx C.μx wi)
    (hne : bitBlk C.sp X j i y.1 y.2 ≠ 0) : bitSum wo wi y = off := by
  have hB : qWordPar (μ := C.μx) wo * bitBlk C.sp X j i * qWordPar (μ := C.μx) wi = sgnOf off • bitBlk C.sp X j i := by
    have e := congrArg (fun M => bitBlk C.sp M j i) hhom
    simp only [posOp_parOp] at e
    rw [Matrix.mul_assoc, bitBlk_krW_diag_mul, bitBlk_mul_krW_diag, bitBlk_smul, one_smul, one_smul] at e
    rw [Matrix.mul_assoc]
    exact e
  exact bitSum_of_qWordPar _ off hB y.1 y.2 hne

end Coords

end SymPlGH.Evaluation.Ordinary.TypedRecord.LabelProp
