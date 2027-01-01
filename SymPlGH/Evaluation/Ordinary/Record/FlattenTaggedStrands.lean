module

public import SymPlGH.Evaluation.Ordinary.Record.FlattenStrands
public import SymPlGH.Evaluation.Ordinary.Record.FlattenTagged

/-!
# Tagged plane expressions as strand programs, with several strands per letter

Lemma 17.27: at fixed tags a reader is the matrix of
its tag, acting on the strands of its letter. When the coupons and the tags are given by strand
programs on their own strands (`RibbonFormS`, `TagFormS`), the tagged expression is the strand
program `flattenTSt`, with the tag program at every reader, and its kernel is the tagged value
(`flattenTSt_spec`). With parity shifts (`flattenTSSt`) and homogeneous kernels the moves stay
homogeneous (`homog_flattenTSSt`).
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
variable {n : ℕ} (s : Fin n → ℕ) {S : CouponSignature n} (readers : Fin n → ℕ)

/-- **Tag form on strands**: every tag matrix of a letter is the kernel of a strand program on
the strands of the letter. -/
structure TagFormS (tag : ∀ a, Fin (readers a) → Matrix (Fin (d ^ s a)) (Fin (d ^ s a)) K)
    (tprog : ∀ a, Fin (readers a) → List (Move K d)) : Prop where
  inRange : ∀ a i, InRange (tprog a i) (s a)
  widthOut : ∀ a i, Strand.widthOut (tprog a i) (s a) = s a
  tag_eq : ∀ a i y x, tag a i y x = kern par (tprog a i) (digits s a y) (digits s a x)

variable {mat : ∀ k, Matrix (WordIdx (strandDim (d := d) s) (S.output k))
    (WordIdx (strandDim (d := d) s) (S.input k)) K} {prog : Fin S.coupons → List (Move K d)}
  {tag : ∀ a, Fin (readers a) → Matrix (Fin (d ^ s a)) (Fin (d ^ s a)) K}
  {tprog : ∀ a, Fin (readers a) → List (Move K d)}

end Strand

end SymPlGH.Evaluation.Ordinary.TypedRecord
