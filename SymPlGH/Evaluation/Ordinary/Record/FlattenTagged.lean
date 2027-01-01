module

public import SymPlGH.Evaluation.Ordinary.Record.Flatten
public import SymPlGH.Evaluation.Ordinary.Record.Tagged

/-!
# Tagged plane expressions as strand programs

Lemma 17.27: at fixed tags a reader is the matrix of
its tag. When the coupons and the tags are given by strand programs on their own slots
(`RibbonForm`, `TagForm`), the tagged expression is the strand program `flattenT`, with the
tag program at every reader, and its kernel is the tagged value (`flattenT_spec`). With parity
shifts (`flattenTS`) and homogeneous kernels, a closed tagged expression is evaluated by
arc states.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

open scoped BigOperators Matrix Kronecker
open SymPlGH.Evaluation.Odd.Record

namespace Strand

variable {K : Type} [CommRing K] {d : ℕ} [NeZero d] (par : Fin d → ZMod 2)
variable {n : ℕ} {S : CouponSignature n} (readers : Fin n → ℕ)

/-- **Tag form**: every tag matrix is the kernel of a strand program on one slot. -/
structure TagForm (tag : ∀ a, Fin (readers a) → Matrix (Fin d) (Fin d) K)
    (tprog : ∀ a, Fin (readers a) → List (Move K d)) : Prop where
  inRange : ∀ a i, InRange (tprog a i) 1
  widthOut : ∀ a i, Strand.widthOut (tprog a i) 1 = 1
  tag_eq : ∀ a i y x, tag a i y x = kern par (tprog a i) [y] [x]

variable {mat : ∀ k, Matrix (WordIdx (fun _ : Fin n => d) (S.output k))
    (WordIdx (fun _ : Fin n => d) (S.input k)) K} {prog : Fin S.coupons → List (Move K d)}
  {tag : ∀ a, Fin (readers a) → Matrix (Fin d) (Fin d) K} {tprog : ∀ a, Fin (readers a) → List (Move K d)}

end Strand

end SymPlGH.Evaluation.Ordinary.TypedRecord
