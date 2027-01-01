module

public import SymPlGH.Paper.Section14DiscLinkedBlocks

/-! Orientation at the coupons of a flattened disc, including the intermediate
inclusions at rotations. The whole crossing is followed here. -/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Composite

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Paper.Section14Record SymPlGH.Evaluation.Odd.Record

variable {P : PlusData} (Cat : PlusCatalogue P)

/-- A port of a coupon, with sign +1 where the wire leaves the coupon. -/
def DiscOccPort (D : CExpr P.R.signature) (x : ℕ × ℕ) (s : ℤ) : Prop :=
  ∃ k, (x.1, CExpr.occ k) ∈ leavesFrom D 0 ∧
    ((∃ a, (P.R.signature.input k)[x.2]? = some a ∧ orientW Cat a = -s) ∨
     (∃ j a, x.2 = (P.R.signature.input k).length + j ∧
      (P.R.signature.output k)[j]? = some a ∧ orientW Cat a = s))

/-- Each visible reader occurs only on an outgoing leg. Colour letters will
be excluded separately by the fact that the reads are reads of wires. -/
def DiscPositiveLegs (ws : WordProgram) (lg : ℕ → Letter → CExpr P.R.signature) (u v : Word) : Prop :=
  (∀ i a, u[i]? = some a → Cat.isColour a = false →
    lg i a ≠ .identity (Cat.leafAddr ws a, false) → a.2 = true) ∧
  (∀ i a, v[i]? = some a → Cat.isColour a = false →
    lg (u.length + i) a ≠ .identity (Cat.leafAddr ws a, false) → a.2 = false)

/-- The blocks with oriented readers. -/
def DiscPositiveBlock (ws : WordProgram) (c : CExpr P.R.signature) : Prop :=
  ∃ lg k u v, BlockLegsOK Cat ws lg u v ∧ DiscPositiveLegs Cat ws lg u v ∧ c = Cat.wrapOcc ws lg k u v

/-- The oriented readers of every block of the flattened disc. -/
def DiscPositive (ws : WordProgram) (D : CExpr P.R.signature) : Prop :=
  BlocksOf (P := P) (DiscPositiveBlock Cat ws) D

end SymPlGH.Paper.Section14Composite
