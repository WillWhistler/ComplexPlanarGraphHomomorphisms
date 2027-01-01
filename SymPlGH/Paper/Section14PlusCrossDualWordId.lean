module

public import SymPlGH.Paper.Section14PlusCrossDualWord

/-! # Removing identity layers from a plain crossing -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.StepsDiscs

open Matrix SymPlGH.Evaluation.Odd.Record RecordDatum SymPlGH.Record.Direct
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped Kronecker

variable {L : ExactFieldPresentation} {R : RecordDatum L}

theorem plainPass_of_idOnly : ∀ {u v : List (Fin R.letters)} (e : Expr R.signature u v),
    Expr.IdOnly e → Expr.PlainPass R e
  | _, _, .coupon _, h => h.elim
  | _, _, .id _, _ => trivial
  | _, _, .read _, h => h.elim
  | _, _, .comp f g, h => ⟨plainPass_of_idOnly f h.1, plainPass_of_idOnly g h.2⟩
  | _, _, .tensor f g, h => ⟨plainPass_of_idOnly f h.1, plainPass_of_idOnly g h.2⟩

/-- The source and target agree, and the plain value is the identity
matrix on the source indices. -/
theorem value_idOnly : ∀ {u v : List (Fin R.letters)} (e : Expr R.signature u v),
    Expr.IdOnly e → HEq (Expr.value R.letterDim R.signatureMat e)
      (1 : Matrix (WordIdx R.letterDim u) (WordIdx R.letterDim u) L.K)
  | _, _, .coupon _, h => h.elim
  | _, _, .id _, _ => HEq.rfl
  | _, _, .read _, h => h.elim
  | _, _, .comp f g, h => by
      have hf := value_idOnly f h.1
      have hg := value_idOnly g h.2
      have ef := Expr.IdOnly.eq f h.1
      subst ef
      rw [Expr.value, eq_of_heq hf, Matrix.mul_one]
      exact hg
  | _, _, .tensor f g, h => by
      have hf := value_idOnly f h.1
      have hg := value_idOnly g h.2
      have ef := Expr.IdOnly.eq f h.1
      have eg := Expr.IdOnly.eq g h.2
      subst ef eg
      refine heq_of_eq ?_
      rw [Expr.value, eq_of_heq hf, eq_of_heq hg, Matrix.one_kronecker_one, Matrix.submatrix_one_equiv]

variable {u v w : List (Fin R.letters)}

theorem plainValue_comp_idOnly_right (f : Expr R.signature u v) (g : Expr R.signature v w)
    (hg : Expr.IdOnly g) (hf : Expr.PlainPass R f) :
    Expr.PlainPass R (.comp f g) ∧ HEq (Expr.value R.letterDim R.signatureMat (.comp f g))
      (Expr.value R.letterDim R.signatureMat f) := by
  refine ⟨⟨hf, plainPass_of_idOnly g hg⟩, ?_⟩
  have h := value_idOnly g hg
  have e := Expr.IdOnly.eq g hg
  subst e
  rw [Expr.value, eq_of_heq h, Matrix.one_mul]

theorem plainValue_comp_idOnly_left (f : Expr R.signature u v) (g : Expr R.signature v w)
    (hf : Expr.IdOnly f) (hg : Expr.PlainPass R g) :
    Expr.PlainPass R (.comp f g) ∧ HEq (Expr.value R.letterDim R.signatureMat (.comp f g))
      (Expr.value R.letterDim R.signatureMat g) := by
  refine ⟨⟨plainPass_of_idOnly f hf, hg⟩, ?_⟩
  have h := value_idOnly f hf
  have e := Expr.IdOnly.eq f hf
  subst e
  rw [Expr.value, eq_of_heq h, Matrix.mul_one]


end SymPlGH.Paper.StepsDiscs
