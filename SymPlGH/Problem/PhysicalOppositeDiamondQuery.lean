module

public import SymPlGH.Problem.SameShoreSubstitutionValue
public import SymPlGH.Problem.Flat.FlatReturnBlockSize
public import SymPlGH.Problem.NonnegativeConstantDiagonalForm
public import SymPlGH.Problem.RealNonnegativePublicDichotomy
public import SymPlGH.Problem.Public.PublicFiniteQueryHardnessTransfer
public import Mathlib.Algebra.BigOperators.Ring.Nat
public import SymPlGH.Problem.Public.PublicFiniteQueryDescent
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import SymPlGH.Problem.OppositeDiamond
public import Mathlib.Analysis.Matrix.Order
public import SymPlGH.Problem.PhysicalOppositeDiamond

/-!
# The paid query for a physical opposite-shore diamond

The original field and mark words determine the official query on every
plane multigraph. The residue hypothesis is checked on the actual output
record, before it is passed to a supplied oracle reduction.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.ShoreTyped

open PlanarCounting.Statement
open PlanarHom (TwoTerminal)
open PlanarHom.Complexity (numberFieldEncoding)
open SymPlGH SymPlGH.Complexity.Structured SymPlGH.Reduction.Exact
open SymPlGH.Problem.GraphMatrix
open scoped Classical BigOperators Matrix

variable {I E : Type} {G : TwoTerminal I E} [Fintype I] [Fintype E]

/-- The fixed physically written matrix in the original field basis. -/
def sameShorePublicPresentation {q r : ℕ} (P : Presentation r q) (g : ShoreTyped G false false)
    (left : I → List (Fin P.leftFields.length)) (right : I → List (Fin P.rightFields.length))
    (symmetric : ∀ i j, g.sameShoreSignature P left right i j =
      g.sameShoreSignature P left right j i) : SymPlGH.GHStatement.Presentation q where
  field := P.field
  interaction := ⟨g.sameShoreSignature P left right, symmetric⟩

private abbrev fieldBits {q r : ℕ} (P : Presentation r q) :=
  (numberFieldEncoding P.field.planarHomBasis).toFinEncoding

/-- A physical return chord gives the exact real diamond in its
original coordinates after the fixed Hadamard embedding. -/
theorem oppositeDiamond_compiled_represents {q : ℕ}
    (P : Presentation q q) (g : ShoreTyped G true true)
    (left : I → List (Fin P.leftFields.length)) (right : I → List (Fin P.rightFields.length))
    (period : ℕ) (period_pos : 0 < period)
    (H : Matrix (Fin q) (Fin q) ℂ) (hadamard : H.IsHadamard)
    (S : Matrix (Fin q) (Fin q) ℝ) (positive : S.PosSemidef)
    (cross : ∀ j a, P.field.complexEmbedding (P.block a j) = H a j)
    (chord : ∀ a b, P.field.complexEmbedding
      (g.privateMarkedPhysicalSum (fun j i => P.block i j)
        (privateMarkWeight P left right) (.inr a) (.inr b)) = (S a b : ℂ))
    (torsion : ∀ a j, H a j ^ period = 1) (i j : Fin q) :
    P.field.complexEmbedding ((g.oppositeDiamond period).sameShoreSignature P
      (Sum.elim (fun _ => []) left) (Sum.elim (fun _ => []) right) i j) =
      (realOppositeDiamond H S i j : ℂ) := by
  have weights : privateMarkWeight P (Sum.elim (fun _ : Bool => []) left)
        (Sum.elim (fun _ : Bool => []) right) =
      Sum.elim (fun _ _ => 1) (privateMarkWeight P left right) := by
    funext v a
    rcases v with (v | v) <;> rcases a with (a | a) <;> rfl
  rw [sameShoreSignature_eq_physical, weights]
  refine (congrArg P.field.complexEmbedding (g.oppositeDiamond_privateMarkedPhysicalSum period
    (fun j a => P.block a j) (privateMarkWeight P left right) i j)).trans ?_
  exact oppositeDiamondFieldKernel_embed_realOppositeDiamond
    P.field.complexEmbedding period period_pos (fun j a => P.block a j) _ H hadamard S
    positive cross chord torsion i j

end SymPlGH.TwoSorted.ShoreTyped
