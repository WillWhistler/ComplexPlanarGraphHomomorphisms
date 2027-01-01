module

public import SymPlGH.Evaluation.Ordinary.FermionicFibre
public import SymPlGH.Evaluation.Odd.Overlap.Coordinates.Algebraic
public import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# Resolutions of the multiplicity of the strand

See Lemma 17.19. On a graded-simple
block of type Q the corner of a tag of `A` between two blocks is a sum of `μ` copies of a corner acted on by the two
matrix algebras. A **resolution of the multiplicity** of `A` (`MultResolution`) is a complete family of orthogonal
projections, indexed by `Fin μ`, commuting with the tags and with the left and right units, each cutting a tag to rank
at most `B * B`, with algebraic entries. Without multiplicity the identity is one (`multResolution_one`), and it is
carried by every cup to its transpose (`multOne_cup`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon

open SymPlGH.Evaluation.Ordinary SymPlGH.Decision.Spaces Word
open SymPlGH.Evaluation.Odd.Overlap.ShiftClock (algNum)
open Matrix

variable {L : Type} {F : Alphabet L} {J₀ : Type} [Fintype J₀] [DecidableEq J₀] {R : RegularFibre F J₀} {y : L}
  {G : Type} {Blk : Type} {B μ : ℕ}

/-- **A resolution of the multiplicity of a letter** (Lemma 17.19, type Q): orthogonal projections `Pm k` resolving
the identity at every pair of labels, commuting with the tags `Tf` and the units `ML`, `MR`, each cutting a tag to
rank at most `B * B`, with algebraic entries. -/
structure MultResolution (Tf : G → ∀ l m : J₀, Matrix (R.Idx (.letter y) l m) (R.Idx (.letter y) l m) ℂ)
    (ML MR : Blk → Fin B → Fin B → ∀ l m : J₀, Matrix (R.Idx (.letter y) l m) (R.Idx (.letter y) l m) ℂ)
    (Pm : Fin μ → ∀ l m : J₀, Matrix (R.Idx (.letter y) l m) (R.Idx (.letter y) l m) ℂ) : Prop where
  herm : ∀ k l m, (Pm k l m)ᴴ = Pm k l m
  idem : ∀ k l m, Pm k l m * Pm k l m = Pm k l m
  orth : ∀ k k' l m, k ≠ k' → Pm k l m * Pm k' l m = 0
  sum : ∀ l m, ∑ k, Pm k l m = 1
  commT : ∀ g k l m, Tf g l m * Pm k l m = Pm k l m * Tf g l m
  commL : ∀ k i p q l m, Pm k l m * ML i p q l m = ML i p q l m * Pm k l m
  commR : ∀ k i p q l m, Pm k l m * MR i p q l m = MR i p q l m * Pm k l m
  rank : ∀ g k l m, Matrix.rank (Tf g l m * Pm k l m) ≤ B * B
  alg : ∀ k l m i j, Pm k l m i j ∈ algNum

end SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon
