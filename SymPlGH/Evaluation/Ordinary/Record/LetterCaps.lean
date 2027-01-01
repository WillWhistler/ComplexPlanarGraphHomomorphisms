module

public import SymPlGH.Evaluation.Ordinary.Record.StrandWidth

/-!
# The cap of a whole letter on strands

Lemma 17.26 (the partial trace `M_z(u,v) = Σ_{l,r} t(l,u,r) conj(t(l,v,r))` over the outer
words), Lemma 17.24 (the evaluation of a tree). A letter of `g` strands and its dual sit
side by side as a block of `2g` slots; the cap of the letter is the nested identity caps on the block, innermost first
(`capsDown (q + g) g`). After it the state at `A C` is `Σ_x S(A x xʳ C)` over the strands `x` of the letter, `xʳ` the
reversed word (`run_capsDown_nested`), and its squared norm is `Σ_{x, y} M(x xʳ, y yʳ)` with `M` the reduced operator
of `S` on the block (`normSq_capsDown`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

namespace Strand

open Matrix

variable {K : Type} [CommRing K] {d : ℕ} [NeZero d] (par : Fin d → ZMod 2) (σ : K →+* K)

/-- The block word `x xʳ` of the strands `x` of a letter. -/
def pairF {g : ℕ} (x : Fin g → Fin d) : Fin (g + g) → Fin d :=
  fun j => (List.ofFn x ++ (List.ofFn x).reverse).getD j 0

end Strand

end SymPlGH.Evaluation.Ordinary.TypedRecord
