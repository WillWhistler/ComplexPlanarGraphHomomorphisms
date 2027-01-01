module

public import SymPlGH.Problem.Binary.BinaryProductTypeRelations

/-!
# Symmetric affine support at a mixed Hamming layer

An affine Boolean support is cut out by parity equations. If one
equation is satisfied by every word of a mixed Hamming weight, comparing
two words that swap a `1` between distinct ports forces those ports to
have the same coefficient in the equation. Hence the equation depends
only on total parity. This is the support part of the symmetric affine
normal-form argument.
-/

@[expose] public section

noncomputable section
namespace SymPlGH.GHStatement

/-- The Boolean word whose one-set is a specified port subset. -/
def binaryWordOfSupport {n : ℕ} (s : Finset (Fin n)) :
    Fin n → Fin 2 :=
  fun i => if i ∈ s then 1 else 0

/-- The support of the word of a set is the set. -/
@[simp] theorem binaryOneSupport_wordOfSupport
    {n : ℕ} (s : Finset (Fin n)) :
    binaryOneSupport (binaryWordOfSupport s) = s := by
  ext i
  simp [binaryOneSupport, binaryWordOfSupport]

/-- The number of ones of the word of a set is its cardinality. -/
@[simp] theorem binaryOneCount_wordOfSupport
    {n : ℕ} (s : Finset (Fin n)) :
    binaryOneCount (binaryWordOfSupport s) = s.card := by
  rw [← binaryOneSupport_card, binaryOneSupport_wordOfSupport]

/-- A linear Boolean equation evaluated on the one-set of a word. -/
def binaryAffineRowEval {n : ℕ}
    (row : Fin n → ZMod 2) (x : Fin n → Fin 2) : ZMod 2 :=
  ∑ i ∈ binaryOneSupport x, row i

/-- Evaluating an affine row on the word with support `s` sums the row over `s`. -/
@[simp] theorem binaryAffineRowEval_wordOfSupport
    {n : ℕ} (row : Fin n → ZMod 2) (s : Finset (Fin n)) :
    binaryAffineRowEval row (binaryWordOfSupport s) =
      ∑ i ∈ s, row i := by
  simp [binaryAffineRowEval]

/-- A finite family of affine Boolean equations. -/
def BinaryAffineSupport {n : ℕ}
    (rows : List ((Fin n → ZMod 2) × ZMod 2))
    (x : Fin n → Fin 2) : Prop :=
  ∀ row ∈ rows, binaryAffineRowEval row.1 x = row.2

/-- The nonzero support of a signature is a Boolean affine support. -/
def IsBinaryAffineSupport {K : Type} [Field K]
    (f : SymPlGH.Statement.Signature K 2) : Prop :=
  ∃ rows : List ((Fin f.arity → ZMod 2) × ZMod 2),
    ∀ x : Fin f.arity → Fin 2,
      f.table x ≠ 0 ↔ BinaryAffineSupport rows x

end SymPlGH.GHStatement
