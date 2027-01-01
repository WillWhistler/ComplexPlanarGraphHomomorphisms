module

public import SymPlGH.Paper.Section14RecordPlusEntryIslandRails
public import SymPlGH.Even.Direct.Compile.CompileCalculus

/-!
# The values of the pieces of an island (Lemma 14.37, Section 14.10)

A compressed expression **expands without variables to a value** `F` read on index lists (`ExpandsTo`) when its
expansion has no variables and its value, read at the index lists of its two words, is `F`. The comparison of a
detached tree with its island core reads the pieces of both on these values: on the public side the crossing of the
colour wire with the leaves of a word, the equality tensors of one, two and three legs and the identification of the
dual colour wire with the colour wire; on the private side the unit, the split and the strips of the enlarged COPY.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Evaluation.Odd.Record
open SymPlGH.Record.Direct (CExpr CompressedExpansion OExpr WordProgram idxList)

variable {n : ℕ} {S : CouponSignature n} {𝕜 : Type} [CommRing 𝕜]

/-- **An expression has the value `F` read on index lists.** -/
def ExpValue (dim : Fin n → ℕ) (mat : ∀ k, Matrix (WordIdx dim (S.output k)) (WordIdx dim (S.input k)) 𝕜)
    {u v : List (Fin n)} (E : OExpr S u v) (F : List ℕ → List ℕ → 𝕜) : Prop :=
  ∀ o i, Expr.value dim mat E o i = F (idxList dim v o) (idxList dim u i)

/-- **A compressed expression expands without variables to the value `F`** between the words `u` and `v`. -/
def ExpandsTo (dim : Fin n → ℕ) (mat : ∀ k, Matrix (WordIdx dim (S.output k)) (WordIdx dim (S.input k)) 𝕜)
    (X : CompressedExpansion S) (ws : WordProgram) (c : CExpr S) (u v : List (Fin n)) (F : List ℕ → List ℕ → 𝕜) :
    Prop :=
  ∃ E : OExpr S u v, CExpr.expandVars X ws c = some (⟨u, v, E⟩, []) ∧ ExpValue dim mat E F

end SymPlGH.Paper.Section14Record
