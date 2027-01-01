module

public import SymPlGH.Evaluation.Frames.FrameOperationsBank
public import SymPlGH.Problem.Paid.PaidSuccessiveCarrierPassage

/-!
# The threaded frame operations as bank members

See Lemma 13.19 (crossings extend to words by cabling; the frame multiplies slotwise using the symmetries to
interleave the factors; moving `γ_i(d)` from the left to the right of `Y` by `c_Y` equals passing `d` through `Y`
and merging it into that same slot there) and Lemma 13.27 (a leg on the first side is taken to the second reference
and merged there).

A leg of a reference is a code line placed on the word of its code, directly to the right of the
reference. The operations of the record terms move such lines through other cables.

A reference with a block of legs of the sorts `ls` is the word of the frame cable followed by the cable
of the code lines of `ls` (`codeCableWord`, `codeCableChart`).

* `lineCablePass`: the passage of one line through the frame cable, slot by slot (the successive
  passages of the line through the slot words). `currentCodeMapBank_lineCable`: it is a bank member
  when the passage of the line through every slot is (for a code line, the code crossings).
* `currentCodeMapBank_blockCross`: a block of code lines passes a frame cable by the code
  crossings.
* `currentCodeMapBank_blockPassage`: a reference and its block pass a carrier jointly, by the cable
  passages of both.
* `ResiduePalette.currentCodeMapBank_threadedMul`, `currentCodeMapBank_frameThreadedMul`: the
  frame product of two references with their blocks, the first block passing the second reference.
* `ResiduePalette.currentCodeMapBank_threadedRes`, `currentCodeMapBank_frameThreadedRes`: the
  second reference copied by the frame coproduct, the copies passing the first block to sit after the
  first reference.
* `ResiduePalette.currentCodeMapBank_threadedReader`, `currentCodeMapBank_frameThreadedReader`: the
  coaction of a code on a letter puts the point on a new leg line, which passes the block to sit after
  the reference.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Odd.Typed
open SymPlGH.TwoSorted SymPlGH.TwoSorted.MarkedRectangularOperator SymPlGH.Decision.Spaces Word
open scoped Matrix Kronecker

variable {q : ℕ} {P : Presentation q q} {R : ResiduePalette P}

/-- **The passage of a line through the frame cable** (Lemma 13.19): the line `D` on the left passes the slots `0, …, N`
in order, by the passages `A i` of the line through the slot words. -/
def lineCablePass {D : Type} [Fintype D] [DecidableEq D] : ∀ {N : ℕ} {C : Fin (N + 1) → Type}
    [∀ i, Fintype (C i)] [∀ i, DecidableEq (C i)],
    (∀ i, Matrix (C i × D) (D × C i) ℂ) → Matrix ((∀ i, C i) × D) (D × ∀ i, C i) ℂ
  | 0, C, _, _, A => (A 0).submatrix ((oneSlotEquiv C).prodCongr (Equiv.refl D))
      ((Equiv.refl D).prodCongr (oneSlotEquiv C))
  | _ + 1, C, _, _, A => (successiveCarrierPassage (A 0) (lineCablePass (fun i => A i.succ))).submatrix
      ((Fin.consEquiv C).symm.prodCongr (Equiv.refl D)) ((Equiv.refl D).prodCongr (Fin.consEquiv C).symm)

end SymPlGH.Record.Direct

namespace SymPlGH.TwoSorted.ResiduePalette

open SymPlGH.TwoSorted.MarkedRectangularOperator
open scoped Matrix Kronecker

variable {l r : ℕ} {P : Presentation l r} (R : ResiduePalette P)
  {a b c e : ℕ} {TA TB TC TL : Type} [Fintype TA] [Fintype TB] [Fintype TC] [Fintype TL]
  [DecidableEq TA] [DecidableEq TB] [DecidableEq TC] [DecidableEq TL]
  {u : Fin a → Bool} {v : Fin b → Bool} {w : Fin c → Bool} {z : Fin e → Bool}
  {p : Fin a → R.PortCurrent} {p' : Fin b → R.PortCurrent} {p'' : Fin c → R.PortCurrent}
  {p''' : Fin e → R.PortCurrent}
  {CA : Matrix (Fin a → Fin l ⊕ Fin r) TA ℂ} {CB : Matrix (Fin b → Fin l ⊕ Fin r) TB ℂ}
  {CC : Matrix (Fin c → Fin l ⊕ Fin r) TC ℂ} {CL : Matrix (Fin e → Fin l ⊕ Fin r) TL ℂ}

omit [DecidableEq TL] in
/-- **The threaded product** (Lemma 13.19): two references `A` with their leg blocks `B` and `C`; the block `B` passes
the second reference by `cc`, then the two references are multiplied by `m`, the blocks concatenated. -/
theorem currentCodeMapBank_threadedMul (isoA : CAᴴ * CA = 1) (isoB : CBᴴ * CB = 1) (isoC : CCᴴ * CC = 1)
    (wireA : (1 : Matrix TA TA ℂ) ∈ R.currentCodeMapBank u u p p CA CA)
    (wireB : (1 : Matrix TB TB ℂ) ∈ R.currentCodeMapBank v v p' p' CB CB)
    (wireC : (1 : Matrix TC TC ℂ) ∈ R.currentCodeMapBank w w p'' p'' CC CC)
    {m : Matrix TA (TA × TA) ℂ} (mul : m ∈ R.currentCodeMapBank (Fin.append u u) u (Fin.append p p) p
      (orderedProductChart CA CA) CA)
    {cc : Matrix (TA × TB) (TB × TA) ℂ} (cross : cc ∈ R.currentCodeMapBank (Fin.append v u) (Fin.append u v)
      (Fin.append p' p) (Fin.append p p') (orderedProductChart CB CA) (orderedProductChart CA CB)) :
    (m ⊗ₖ (1 : Matrix (TB × TC) (TB × TC) ℂ)) *
      ((((((1 : Matrix TA TA ℂ) ⊗ₖ cc).submatrix (Equiv.prodAssoc TA TA TB) id).submatrix id
        (Equiv.prodAssoc TA TB TA)) ⊗ₖ (1 : Matrix TC TC ℂ)).submatrix id
          (Equiv.prodAssoc (TA × TB) TA TC).symm).submatrix (Equiv.prodAssoc (TA × TA) TB TC).symm id ∈
      R.currentCodeMapBank (Fin.append (Fin.append u v) (Fin.append u w)) (Fin.append u (Fin.append v w))
        (Fin.append (Fin.append p p') (Fin.append p p'')) (Fin.append p (Fin.append p' p''))
        (orderedProductChart (orderedProductChart CA CB) (orderedProductChart CA CC))
        (orderedProductChart CA (orderedProductChart CB CC)) := by
  have h3 := R.currentCodeMapBank_assocInputLeft
    (R.currentCodeMapBank_assocOutputLeft (R.currentCodeMapBank_parallel wireA cross))
  have h6 := R.currentCodeMapBank_assocOutputRight
    (R.currentCodeMapBank_assocInputRight (R.currentCodeMapBank_parallel h3 wireC))
  have wBC := R.currentCodeMapBank_parallel wireB wireC
  rw [Matrix.one_kronecker_one] at wBC
  have h7 := R.currentCodeMapBank_parallel mul wBC
  exact R.currentCodeMapBank_series (by
    convert orderedProductChart_isometry _ _ (orderedProductChart_isometry CA CA isoA isoA)
      (orderedProductChart_isometry CB CC isoB isoC)) h6 h7

end SymPlGH.TwoSorted.ResiduePalette

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Odd.Typed
  SymPlGH.Evaluation.Odd.Opened
open SymPlGH.TwoSorted SymPlGH.TwoSorted.MarkedRectangularOperator SymPlGH.Decision.Spaces Word
open scoped Matrix Kronecker

variable {q : ℕ} {P : Presentation q q} {R : ResiduePalette P}
  {σ : Type} [Fintype σ] [DecidableEq σ] (Fm : CodeFamily σ) (codeWord : σ → Word (Letter R))
  (codeChart : ∀ s, Matrix (Fin (len (codeWord s)) → Fin q ⊕ Fin q) (Fm.X s) ℂ)

end SymPlGH.Record.Direct

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Odd.Typed
  SymPlGH.Evaluation.Odd.Opened
open SymPlGH.TwoSorted SymPlGH.TwoSorted.MarkedRectangularOperator SymPlGH.Decision.Spaces Word
open scoped Matrix Kronecker

variable {q : ℕ} {P : Presentation q q} {R : ResiduePalette P}
  {σ : Type} [Fintype σ] [DecidableEq σ]

variable (Fm : CodeFamily σ) (codeWord : σ → Word (Letter R))
  (codeChart : ∀ s, Matrix (Fin (len (codeWord s)) → Fin q ⊕ Fin q) (Fm.X s) ℂ)
  (iso : ∀ s, (codeChart s)ᴴ * codeChart s = 1)
  (wire : ∀ s, (1 : Matrix (Fm.X s) (Fm.X s) ℂ) ∈ R.currentCodeMapBank (shores (codeWord s))
    (shores (codeWord s)) (currents (codeWord s)) (currents (codeWord s)) (codeChart s) (codeChart s))
  (cross : ∀ s t, Fm.cross s t ∈ R.currentCodeMapBank
    (Fin.append (shores (codeWord s)) (shores (codeWord t)))
    (Fin.append (shores (codeWord t)) (shores (codeWord s)))
    (Fin.append (currents (codeWord s)) (currents (codeWord t)))
    (Fin.append (currents (codeWord t)) (currents (codeWord s)))
    (orderedProductChart (codeChart s) (codeChart t)) (orderedProductChart (codeChart t) (codeChart s)))

include iso wire cross

end SymPlGH.Record.Direct
