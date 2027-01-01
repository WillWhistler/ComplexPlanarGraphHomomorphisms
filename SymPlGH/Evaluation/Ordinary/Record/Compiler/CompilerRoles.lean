module

public import SymPlGH.Evaluation.Ordinary.Record.Assembly
public import SymPlGH.Evaluation.Odd.Record.Tokens

/-!
# Letters and coupon roles of the compiled typed parity expression

Theorem 17.23 (twin sums, `U = S/√q`, oriented paths of Lemma 17.9, charge collection of Lemma 17.8, sorting of
field occurrences by adjacent exchanges, vertex splitting; COPY split into plane binary trees, readers at the
half-edges), Lemmas 17.8 and 17.9, and Lemma 17.24 (routing).

The compiled closed expression of an input is written over finitely many **letters**
(`CompiledLetter N`): the even sort `A`, the odd sort `X` with its oriented dual `Xᵛ` (an
oriented odd strand reads `X` when it points down the expression and `Xᵛ` when it points up),
and the lines `L_r` of the weights of degree residue `r` modulo the even period `N` and their
duals. Its coupons play finitely many **roles** (`CompiledRole N W`), each with an input and an
output word (`CompiledRole.input`, `CompiledRole.output`):

* `root`: the unit of `A` at the root vertex, the only coupon with empty input;
* `copy`, `counit`: COPY of `A` and its counit;
* `split o`: an odd strand continuing through a vertex with an arm to its centre (an adjoint
  balanced action);
* `cup o`: an odd line turning at a vertex, with an arm (the oriented coevaluation acted on by
  `A`);
* `edge o`: the edge coupon `U` on an odd strand;
* `cap o`: the oriented evaluation of two odd legs of an off-tree edge;
* `evenField r`: the line multiplication `L_r ⊗ A → A` of an even weight;
* `oddField r o`: an odd weight at the end of an oriented odd path, with its arm;
* `oddLeaf r o`: an odd weight closing the odd strand of a vertex of degree one;
* `exch ℓ o`: the state exchange of a line past an odd strand;
* `swap ℓ ℓ'`: the exchange of two lines;
* `block w`: a collected neutral word of lines (bounded length, trivial total charge), beside
  the strand of `A` it is created on.

`CompiledRoles T N W`: a map from the letters and the roles to the letters and coupons of fixed
record tables, carrying the words.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

open SymPlGH.Evaluation.Odd.Record

/-- The letters of the compiled expression. -/
inductive CompiledLetter (N : ℕ) where
  | even
  | odd (down : Bool)
  | line (r : Fin N) (dual : Bool)
  deriving DecidableEq

/-- The line letters. -/
abbrev LineLetter (N : ℕ) := Fin N × Bool

namespace CompiledLetter

/-- The letter of a line. -/
abbrev ofLine {N : ℕ} (ℓ : LineLetter N) : CompiledLetter N := line ℓ.1 ℓ.2

end CompiledLetter

/-- The coupon roles of the compiled expression; `W` is the finite set of collected neutral
words of lines. -/
inductive CompiledRole (N : ℕ) (W : Type) where
  | root
  | copy
  | counit
  | split (o : Bool)
  | cup (o : Bool)
  | edge (o : Bool)
  | cap (o : Bool)
  | evenField (r : Fin N)
  | oddField (r : Fin N) (o : Bool)
  | oddLeaf (r : Fin N) (o : Bool)
  | exch (ℓ : LineLetter N) (o : Bool)
  | swap (ℓ ℓ' : LineLetter N)
  | block (w : W)

namespace CompiledRole

open CompiledLetter

variable {N : ℕ} {W : Type} (words : W → List (LineLetter N))

/-- The input word of a role. -/
def input : CompiledRole N W → List (CompiledLetter N)
  | root => []
  | copy => [even]
  | counit => [even]
  | split o => [odd o]
  | cup _ => [even]
  | edge o => [odd o]
  | cap o => [odd o, odd (!o)]
  | evenField r => [line r false, even]
  | oddField r o => [line r (!o), even]
  | oddLeaf r o => [line r o, odd o]
  | exch ℓ o => [ofLine ℓ, odd o]
  | swap ℓ ℓ' => [ofLine ℓ, ofLine ℓ']
  | block _ => [even]

/-- The output word of a role. -/
def output : CompiledRole N W → List (CompiledLetter N)
  | root => [even]
  | copy => [even, even]
  | counit => []
  | split o => [odd o, even]
  | cup o => [odd o, odd (!o)]
  | edge o => [odd o]
  | cap _ => []
  | evenField _ => [even]
  | oddField _ o => [odd o]
  | oddLeaf _ _ => []
  | exch ℓ o => [odd o, ofLine ℓ]
  | swap ℓ ℓ' => [ofLine ℓ', ofLine ℓ]
  | block w => (words w).map ofLine ++ [even]

/-- Only the root has an empty input word. -/
theorem input_ne_nil : ∀ k : CompiledRole N W, k ≠ root → input k ≠ []
  | root, h => (h rfl).elim
  | copy, _ => by simp [input]
  | counit, _ => by simp [input]
  | split _, _ => by simp [input]
  | cup _, _ => by simp [input]
  | edge _, _ => by simp [input]
  | cap _, _ => by simp [input]
  | evenField _, _ => by simp [input]
  | oddField _ _, _ => by simp [input]
  | oddLeaf _ _, _ => by simp [input]
  | exch _ _, _ => by simp [input]
  | swap _ _, _ => by simp [input]
  | block _, _ => by simp [input]

end CompiledRole

/-- **The roles in fixed record tables**: the letters and the coupons of `T` that the compiled
expression uses, with their words. `W` is the finite set of collected neutral words, `words w`
the lines of the word `w`. -/
structure CompiledRoles {L : PlanarCounting.Statement.ExactFieldPresentation} (T : TypedRecordTables L)
    (N : ℕ) (W : Type) where
  /-- The lines of each collected neutral word. -/
  words : W → List (LineLetter N)
  /-- The letter of `T` of each letter. -/
  letter : CompiledLetter N → Fin T.letters
  /-- The coupon of `T` of each role. -/
  coupon : CompiledRole N W → Fin T.signature.coupons
  /-- The input words agree. -/
  input_eq : ∀ k, T.signature.input (coupon k) = (CompiledRole.input k).map letter
  /-- The output words agree. -/
  output_eq : ∀ k, T.signature.output (coupon k) = (CompiledRole.output words k).map letter
  /-- Distinct letters are distinct letters of `T`. -/
  letter_injective : Function.Injective letter

end SymPlGH.Evaluation.Ordinary.TypedRecord
