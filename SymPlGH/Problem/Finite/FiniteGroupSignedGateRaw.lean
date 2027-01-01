module

public import SymPlGH.Problem.CSPEncoding
public import SymPlGH.Core.Finite.FiniteGroupSignedChargeChain

/-!
# Raw CSP rows for one signed charge-gate chain

The fixed language supplies one gate template for each charge vertex.
Its label selects the gate for that vertex's bent generator, while
its scope lists the generator's support variables. The last two gate
ports are the probe input and output. An inverse letter exchanges
those two ports. Two equality rows connect the fresh chain to its
existing start and target variables.
-/

@[expose] public section

namespace SymPlGH.Problem.CSP

/-- A supplied fixed-language gate template carries its label and
the ordered support-variable scope before the two probe ports. -/
abbrev SignedGateTemplate := ℕ × List ℕ

/-- The gate row for one signed charge letter at one zero-based
position in the reversed word. -/
def rawSignedChargeGateRow
    (templates : List SignedGateTemplate)
    (fresh index : ℕ) (letter : ℕ × Bool) : RawConstraint :=
  let template := templates.getD letter.1 (0, [])
  { label := template.1
    scope := template.2 ++
      if letter.2 then
        [fresh + index + 1, fresh + index]
      else
        [fresh + index, fresh + index + 1] }

/-- A physical chain uses fresh consecutive boundary variables.
The first and last are equated to supplied existing variables. -/
def rawSignedChargeChainRows
    (templates : List SignedGateTemplate)
    (equalityLabel fresh start target : ℕ)
    (word : List (ℕ × Bool)) : List RawConstraint :=
  ⟨equalityLabel, [start, fresh]⟩ ::
    (word.reverse.mapIdx fun index letter =>
      rawSignedChargeGateRow templates fresh index letter) ++
    [⟨equalityLabel, [fresh + word.length, target]⟩]

/-- The raw signed charge chain has two more rows than the word has letters. -/
@[simp] theorem rawSignedChargeChainRows_length
    (templates : List SignedGateTemplate)
    (equalityLabel fresh start target : ℕ)
    (word : List (ℕ × Bool)) :
    (rawSignedChargeChainRows templates
      equalityLabel fresh start target word).length =
        word.length + 2 := by
  simp [rawSignedChargeChainRows]

/-- The scope of a signed charge gate row is the template scope followed by `fresh + index` and
    `fresh + index + 1`, in reverse order when the letter is inverted. -/
@[simp] theorem rawSignedChargeGateRow_scope
    (templates : List SignedGateTemplate)
    (fresh index : ℕ) (letter : ℕ × Bool) :
    (rawSignedChargeGateRow templates fresh index letter).scope =
      (templates.getD letter.1 (0, [])).2 ++
        if letter.2 then
          [fresh + index + 1, fresh + index]
        else
          [fresh + index, fresh + index + 1] :=
  rfl

end SymPlGH.Problem.CSP
