module

public import SymPlGH.Evaluation.Ordinary.Record.Strands.FibreRoute
public import SymPlGH.Evaluation.Ordinary.Record.Compiler.CompilerRoles

@[expose] public section

attribute [local simp] Function.swap

/-!
# The dual letters and the letter bends in the fibre

See Lemma 17.27 and Lemmas 17.26 and 17.9 (the line
cups).

Every letter of the compiled record has a dual letter (`CompiledLetter.dualL`): the even strand `A` is
self-dual, the two odd letters `X`, `Xᵛ` are dual to each other, and the line `(r, o)` has the dual line
`(-r, !o)`. The dual is an involution and keeps the number of strands.

A **bend of the letters in the fibre** (`LetterBends`) is, for every letter `x`, a ray-realized cup
`1 → x* ⊗ x` among the generated maps: for `A` the copy after the root, for `X` the root followed by the
odd cup, for a line its line cup. The caps of the witness are the adjoints of the cups of the dual
letters (`LetterBends.capF`), maps `x ⊗ x* → 1`.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

namespace CompiledLetter

variable {N : ℕ} [NeZero N]

/-- **The dual letter**: `A` is self-dual, `X` and `Xᵛ` are dual, the dual of the line `(r, o)` is the
line `(-r, !o)`. -/
def dualL : CompiledLetter N → CompiledLetter N
  | .even => .even
  | .odd o => .odd (!o)
  | .line r d => .line (-r) (!d)

/-- Taking the dual letter is an involution. -/
@[simp] theorem dualL_dualL (x : CompiledLetter N) : dualL (dualL x) = x := by
  cases x <;> simp [dualL]

end CompiledLetter

namespace CodeLegs

open SymPlGH.Decision.Spaces Word
open scoped Matrix

variable {ι : Type} {F : Alphabet (Option ι)} {N : ℕ} [NeZero N] {W : Type}
  {L : PlanarCounting.Statement.ExactFieldPresentation} {T : TypedRecordTables L}

/-- **The letter bends in the fibre**: for every letter `x` a ray-realized cup `1 → x* ⊗ x` among the
generated maps of the alphabet, the letters read through `σ'` (Lemma 17.27, the cups of a reversed wire). -/
structure LetterBends (ρ : CompiledRoles T N W) (F : Alphabet (Option ι)) (σ' : Fin T.letters → ι) where
  /-- The cup of the letter `x`, a map from the empty word to `x* ⊗ x`. -/
  cupF : ∀ x : CompiledLetter N,
    Mat F.dim .empty (ofList (someL σ') [ρ.letter (CompiledLetter.dualL x), ρ.letter x])
  /-- The cup is a multiple of the reading of a typed diagram. -/
  cupF_real : ∀ x, RReal (cupF x)

/-- A ray-realized map stays ray-realized when its source word is rewritten along an equality. -/
theorem rreal_cast_src {X X' Y : Word (Option ι)} (e : X = X') (M : Mat F.dim X Y) (h : RReal M) :
    RReal (cast (congrArg (fun Z => Mat F.dim Z Y) e) M) := by
  subst e; exact h

namespace LetterBends

variable {ρ : CompiledRoles T N W} {σ' : Fin T.letters → ι} (B : LetterBends ρ F σ')

/-- The word `x ⊗ x*` is the word of the cup of the dual letter. -/
theorem capWord (x : CompiledLetter N) :
    ofList (someL σ') [ρ.letter (CompiledLetter.dualL (CompiledLetter.dualL x)), ρ.letter (CompiledLetter.dualL x)] =
      ofList (someL σ') [ρ.letter x, ρ.letter (CompiledLetter.dualL x)] := by
  rw [CompiledLetter.dualL_dualL]

/-- **The cap of the letter `x`**, the adjoint of the cup of its dual: a map from `x ⊗ x*` to the empty
word. -/
def capF (x : CompiledLetter N) :
    Mat F.dim (ofList (someL σ') [ρ.letter x, ρ.letter (CompiledLetter.dualL x)]) .empty :=
  cast (congrArg (fun X => Mat F.dim X .empty) (capWord x))
    ((B.cupF (CompiledLetter.dualL x))ᴴ : Mat F.dim
      (ofList (someL σ') [ρ.letter (CompiledLetter.dualL (CompiledLetter.dualL x)),
        ρ.letter (CompiledLetter.dualL x)]) .empty)

/-- The fibre cap of each letter is real. -/
theorem capF_real (x : CompiledLetter N) : RReal (B.capF x) :=
  rreal_cast_src (capWord x) _ (B.cupF_real (CompiledLetter.dualL x)).adj

end LetterBends

end CodeLegs

end SymPlGH.Evaluation.Ordinary.TypedRecord
