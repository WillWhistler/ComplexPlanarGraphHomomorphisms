module

public import SymPlGH.Evaluation.Symmetric.ZeroGradeBentShift
public import SymPlGH.Evaluation.Ordinary.ZeroGradeBentRead
public import SymPlGH.Evaluation.Ordinary.ClassOddExtras
public import SymPlGH.Evaluation.Symmetric.CodeRealizationExtensionAdjoint
public import SymPlGH.Evaluation.Ordinary.OddSplitCentral
public import SymPlGH.Evaluation.Structural.AtomVacuum

@[expose] public section

attribute [local simp] Function.swap

/-!
# The odd extras of an ordinary sheet shift along the grades

Lemmas 17.7 and 17.16 (the central functor from the zero-grade part). On the component with the odd
extras of a realized first opening of an ordinary sheet,
every odd extra has a bent presentation with its letter shift (`oddBentShift`):

* the odd field state is its own bent state, of the pair, with the unitor;
* the split tilde is the left-bent split, a state of five strands, followed by the nested cap;
* the left action tilde on `Xᵛ` is the bent left star followed by the nested cap.

In each case the bent state is generated (the extra bent by a nested cup), its passage has blocks
in the code Lemma 17.7, so the passage reads through the code (`passage_reads`), and
`bentShift_of_reading` applies. The reader is an action of the code at the rank of the atoms
(`atom_readerActionKin`), which is the rank of the opened grades (`grades_d_eq`). Hence the
total-grade-one block of every strand word passes every odd extra (`oddZeroGradePasses`).
-/

noncomputable section

namespace SymPlGH.Evaluation.Ordinary

open PlanarHom SymPlGH SymPlGH.FiniteType SymPlGH.Evaluation.Parity SymPlGH.Assembly
open SymPlGH.Evaluation.Structural SymPlGH.Evaluation.Symmetric SymPlGH.Decision.Spaces Word
open SymPlGH.Evaluation.Symmetric.CodeOpeningData SymPlGH.Evaluation.Ordinary.ZeroGrade
open CategoryTheory OrderedCoordinateMatrix Matrix
open scoped BigOperators Matrix Kronecker

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

variable {q : ℕ} {K : Type} [Field K] {ι : K →+* ℂ} {M : Matrix (Fin q) (Fin q) K}
  (L : OrdinaryLift fun x y => ι (M x y))

/-- The reader is an action of the code at the rank of the opened grades. -/
theorem lift_readerActionKin (hdiag : ∀ a, L.core a a = 1) (scale : L.scale = 1)
    (frt : OrdinaryFRT M) {n : ℕ} {x₀ : Fin n}
    (R : CodeRealization (liftTypedFamily L hdiag scale frt) (liftCodeOpeningInput L hdiag scale frt)
      n x₀) {χ : R.toData.ComponentDatum} (G : R.toData.OpenedGrades χ) :
    ReaderActionKin (Φ := liftTypedFamily L hdiag scale frt)
      (Kin := liftCodeOpeningInput L hdiag scale frt) G.d := by
  have hk := atom_readerActionKin (triangleDataOfLift L hdiag) (codeAtomsOf (liftCodeModel L frt))
    (lift_four_passageNatural L hdiag frt) (lift_four_naturalLeft L hdiag frt)
    (codeTransportRays_of_lift L hdiag scale frt (liftCodeModel L frt))
    (endRailCoefficients_of_lift L hdiag scale frt (liftCodeModel L frt))
    (transpose_mem_code (liftCodeModel L frt))
    (diagonalFiniteType_of_lift L hdiag scale frt (liftCodeModel L frt))
  have hd : 0 < (codeAtomsOf (liftCodeModel L frt)).d := (codeAtomsOf (liftCodeModel L frt)).d_pos
  rw [grades_d_eq χ G hd hk]
  exact hk

/-- The passage of the lifted typed family through a word is the word cable of the lift's triangle
    data. -/
theorem lift_cross_eq (hdiag : ∀ a, L.core a a = 1) (scale : L.scale = 1) (frt : OrdinaryFRT M)
    (Z : Word Unit) :
    (liftTypedFamily L hdiag scale frt).passage.c (.letter ()) Z =
      wordCable (triangleDataOfLift L hdiag) (codePK (codeAtomsOf (liftCodeModel L frt))) Z := rfl

/-- The reader of the lifted code opening input is the code reader of the lifted code atoms. -/
theorem lift_reader_eq (hdiag : ∀ a, L.core a a = 1) (scale : L.scale = 1) (frt : OrdinaryFRT M) :
    (liftCodeOpeningInput L hdiag scale frt).reader = codeReader (codeAtomsOf (liftCodeModel L frt)) :=
  rfl

section Bent

variable (hdiag : ∀ a, L.core a a = 1)

local notation "N" => Fin L.order

/-- The nested cup of the input `A (A A)` of the left action with its reversed copy `(A A) A`. -/
def cupRight : Matrix ((N × (N × N)) × ((N × N) × N)) Unit ℂ :=
  (ofEquiv (Equiv.prodAssoc N (N × N) ((N × N) × N)))ᴴ *
    (((1 : Matrix N N ℂ) ⊗ₖ ofEquiv (Equiv.prodAssoc (N × N) (N × N) N)) *
      (((1 : Matrix N N ℂ) ⊗ₖ ((capTilde (n := L.order))ᴴ ⊗ₖ (1 : Matrix N N ℂ))) *
        (((1 : Matrix N N ℂ) ⊗ₖ (ofEquiv (Equiv.uniqueProd N Unit))ᴴ) * classDiag (n := L.order))))
/-- The entries of the right cup. -/
theorem cupRight_apply (x : N × (N × N)) (y : (N × N) × N) (u : Unit) :
    cupRight L (x, y) u = if y.1.1 = x.2.2 ∧ y.1.2 = x.2.1 ∧ y.2 = x.1 then 1 else 0 := by
  obtain ⟨w, v, u'⟩ := x
  obtain ⟨⟨a, b⟩, w'⟩ := y
  rw [cupRight, ofEquiv_adj, ofEquiv_mul]
  simp only [Matrix.submatrix_apply, Equiv.symm_symm, id, Equiv.prodAssoc_apply, Matrix.mul_apply,
    Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.one_apply, ofEquiv_apply,
    Matrix.conjTranspose_apply, capTilde, classDiag, Equiv.prodAssoc_symm_apply,
    Equiv.uniqueProd_apply, Prod.mk.injEq, apply_ite (star : ℂ → ℂ), star_one, star_zero, ite_and,
    ite_mul, one_mul, zero_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true, Finset.sum_ite_irrel, Finset.sum_const_zero, Fintype.sum_unique]
  by_cases h1 : a = u' <;> by_cases h2 : b = v <;> by_cases h3 : w' = w <;> simp_all [eq_comm]


/-- The right cup lies in the span of the code alphabet of the lift. -/
theorem cupRight_mem (frt : OrdinaryFRT M) :
    cupRight L ∈ (codeAlphabet (triangleDataOfLift L hdiag)
      (codePK (codeAtomsOf (liftCodeModel L frt)))).homSpan .empty
      (.tensor (.tensor (.letter ()) pair) (.tensor pair (.letter ()))) := by
  set D := triangleDataOfLift L hdiag
  set F := codeAlphabet D (codePK (codeAtomsOf (liftCodeModel L frt)))
  have cd := structural_mem D (codePK (codeAtomsOf (liftCodeModel L frt))) (classDiag_mem D)
  have dd := F.tensor_mem (F.one_mem (.letter ())) (F.adjoint_mem (F.read_mem (.unitL (.letter ()))))
  have cc := F.tensor_mem (F.one_mem (.letter ())) (F.tensor_mem (structural_mem D _
    ((structuralAlphabet D).adjoint_mem (capTilde_mem D))) (F.one_mem (.letter ())))
  have bb := F.tensor_mem (F.one_mem (.letter ())) (F.read_mem (.assoc pair pair (.letter ())))
  have aa := F.adjoint_mem (F.read_mem (.assoc (.letter ()) pair (.tensor pair (.letter ()))))
  exact F.comp_mem (F.comp_mem (F.comp_mem (F.comp_mem cd dd) cc) bb) aa

/-- The split tilde of the lifted vector is the split unbending map applied to the bent state. -/
theorem splitTilde_bend {r : ℕ} {c : ℂ} (hc : c ≠ 0) (hW : ∃ a, liftMoment L a r ≠ 0) :
    splitTilde (triangleDataOfLift L hdiag) (liftPhi L r c) = splitUnbendMap L r c *
      (((Matrix.of fun z (_ : Unit) => splitLeftBentT L hdiag r c z) ⊗ₖ
        (1 : Matrix (N × N) (N × N) ℂ)) * (ofEquiv (Equiv.uniqueProd (N × N) Unit))ᴴ) := by
  ext y x
  rw [unbend_apply]
  exact splitTilde_unbend_apply L hdiag hc hW y x

/-- The dual left-action tilde of the lifted vector is the left unbending map applied to the bent
    state. -/
theorem leftActDualTilde_bend {r : ℕ} {c : ℂ} (hc : c ≠ 0) (hW : ∃ a, liftMoment L a r ≠ 0) :
    leftActDualTilde (triangleDataOfLift L hdiag) (liftPhi L r c) = leftUnbendMap L r c *
      (((Matrix.of fun z (_ : Unit) => leftBentT L hdiag r c z) ⊗ₖ
        (1 : Matrix (N × (N × N)) (N × (N × N)) ℂ)) *
          (ofEquiv (Equiv.uniqueProd (N × (N × N)) Unit))ᴴ) := by
  ext y x
  rw [unbend_apply]
  exact leftActDualTilde_unbend_apply L hdiag hc hW y x

end Bent

end SymPlGH.Evaluation.Ordinary
