module

public import SymPlGH.Decision.Compile.Bal.Graded.BrLet
public import SymPlGH.Decision.Compile.Bal.Graded.QEval
public import SymPlGH.Decision.Spaces.Graded.GenN

/-!
# Completeness of the listed identities and of the generated expressions

Section 43 read backwards (Theorem 45.2: the certificate of a sheet of finite raw type).
In a model of a shape with the facts of the letter table:

* two forms reading equal maps give a further identity that holds (`idHolds_of_eq`);
* a map with a generating expression of size `n` (`GenN`) is zero or has a program of the certificate of at
  most `n` operations (`exists_prog`): generators by their index among the generators of the whole category,
  the coherence maps by identities and unitors of letter lists, scalars by fresh scalar slots after a given
  base, listed in the order of the program; on every stack the program pushes a form reading the map. A zero
  subexpression makes its composites, tensor products, adjoints and scalar multiples zero and drops out of
  sums, so only the zero map itself needs no program.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Compile.Bal.Graded

open CategoryTheory MonoidalCategory SymPlGH.Decision.Compile SymPlGH.Decision.Compile.Bal
open SymPlGH.Decision.Spaces SymPlGH.Decision.Spaces.Words SymPlGH.Decision.Spaces.Graded

variable {s : Shape} {A : ℕ → FM} {M : Model s A} {Dt : M.WData} {g : GPart}

local notation "Rd" => Reads M.r (s.mat A) s.rows s.cols

/-- The scalar slots after a base hold the listed scalars. -/
def ScalarsAt (s : Shape) (A : ℕ → FM) (base : ℕ) (cs : List ℂ) : Prop :=
  ∀ i < cs.length, s.rows (base + i) = 1 ∧ s.cols (base + i) = 1 ∧ s.mat A (base + i) = single (cs.getD i 0)

/-- If the expression steps of `a` succeed from `st` with result `st₁`, the steps of `a ++ b` from
    `st` are the steps of `b` from `st₁`. -/
theorem foldl_append_some (V : LTab) (a b : List GOp) (st st₁ : List TM)
    (h : a.foldl (gStep s V) (some st) = some st₁) :
    (a ++ b).foldl (gStep s V) (some st) = b.foldl (gStep s V) (some st₁) := by
  rw [List.foldl_append, h]

section Prog

variable (E : BrEnv M Dt g)
include E

end Prog

end SymPlGH.Decision.Compile.Bal.Graded
