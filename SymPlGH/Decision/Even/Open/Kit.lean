module

public import SymPlGH.Decision.Even.Open.CTree

/-!
# The kit of the open reduction

Theorem 42.1: the data the open reduction reads at a passing certificate,
for both strands: the colours, the dimensions of the old letters, the passages of the two strands through the old
letters, the decoders of the two shores and the Hadamard matrix of the hosts (`OpenKit`). The two marks are the
names `0` and `1`. A host interval of fringe trees is the product of their leaves `j_s` (`fringeMat`), a corner of
the shore `s` is the projection `P` or `Q` of its colour (`cornerAt`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Even.Open

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner
open scoped BigOperators

/-- **The kit of the open state**: the colours, the dimensions of the old letters, the passages of both strands, the
decoders of both shores, and the Hadamard matrix. -/
structure OpenKit where
  q : ℕ
  dim : ℕ → ℕ
  pass : Bool → Blocks ℂ
  decWord : Bool → ℕ → Word
  decEntry : Bool → ℕ → ℕ → List ℕ → ℂ
  H : Matrix (Fin q) (Fin q) ℂ

/-- The strand data of the shore `s` (`false` the shore `L`). -/
def OpenKit.strand (Kt : OpenKit) (s : Bool) : StrandKit :=
  ⟨Kt.q, Kt.dim, Kt.pass s, Kt.decWord s, Kt.decEntry s⟩

/-- The names of the two marks. -/
def markOne : ℕ := 0
/-- The mark `1` of the second kind. -/
def markTwo : ℕ := 1

/-- The colours of the marks, the other names at `0`. -/
def markBase (m₁ m₂ : ℕ) : ℕ → ℕ := fun k => if k = markOne then m₁ else if k = markTwo then m₂ else 0

variable (Kt : OpenKit)

/-- The corner projection of the shore `s` at a colour, zero out of range. -/
def cornerAt (s : Bool) (c : ℕ) : Matrix (Fin Kt.q) (Fin Kt.q) ℂ :=
  if h : c < Kt.q then corner Kt.H s ⟨c, h⟩ else 0

/-- The product of a fringe interval: the leaves `j_s` of its trees in order. -/
def fringeMat (fs : List (Bool × CTree)) (κ ℓ : ℕ → ℕ) : Matrix (Fin Kt.q) (Fin Kt.q) ℂ :=
  (fs.map fun f => jLeaf Kt.H f.1 (fun x => f.2.val (Kt.strand f.1) x κ ℓ)).prod

end SymPlGH.Decision.Even.Open
