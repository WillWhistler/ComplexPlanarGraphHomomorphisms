module

public import SymPlGH.Evaluation.Ordinary.Record.Strands.CompiledRefExpr
public import SymPlGH.Evaluation.Ordinary.Record.Strands.StrandLabels
public import SymPlGH.Evaluation.Ordinary.Record.Strands.FibreBlocks
/-!
# The compiled template is the physical value of the compiled expression

See Section 17.

The coupon programs and the reader programs at a configuration have kernels on the strands of their
words (`matWithReaders`). When the programs have the strand widths of their words at every
configuration (`CouponShape`, `ReaderShape`), these kernels are in ribbon form
(`ribbonFormAt_withReaders`). So the value of the compiled template at two tuples of tags is the
physical value of the compiled expression with references over the generated maps of its atoms
(`compiledTemplateValue_eq_physical`), from the relations of `refTemplateValue_eq_physical_strands`
at the atoms of that expression.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

open SymPlGH.Decision.Spaces Word
open SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Ordinary Strand LabelProp

namespace Ribbon

variable {N : ℕ} {W : Type} {L : PlanarCounting.Statement.ExactFieldPresentation} {T : TypedRecordTables L}
  (ρ : CompiledRoles T N W) (cfg : ConfigRule N W) {m R D : ℕ} [NeZero R] [NeZero D]
  (s : Fin T.letters → ℕ) (couponL : Fin T.signature.coupons → List (LocalEntry m R))
  (readerL : Fin T.letters → List (LocalEntry m R))
  {K : Type} [CommRing K] {sd : ℕ} [NeZero sd] (Tab : Fin m → Matrix (Fin sd) (Fin sd) K)
  (tab : Fin R → Config D → Fin m × ZMod 2) (par : Fin sd → ZMod 2)

/-- **The kernels of the coupon and reader programs** at a configuration, on the strands of their
words. -/
def matWithReaders (τ : Config D) (c : Fin (withReaders T.signature).coupons) :
    Matrix (WordIdx (strandDim (d := sd) s) ((withReaders T.signature).output c))
      (WordIdx (strandDim (d := sd) s) ((withReaders T.signature).input c)) K :=
  fun y x => kern par ((progAt Tab tab (couponsWithReaders couponL readerL) c τ).map Prod.fst)
    (toListS s _ y) (toListS s _ x)

/-- The program of a coupon at a configuration is the coupon's move list with each move replaced by
    its local move at `τ`. -/
theorem progAt_withReaders_coupon (k : Fin T.signature.coupons) (τ : Config D) :
    progAt Tab tab (couponsWithReaders couponL readerL) (Fin.castAdd T.letters k) τ =
      (couponL k).map (localMove Tab tab τ) := by
  unfold progAt couponsWithReaders
  rw [Fin.addCases_left]

/-- The program of a reader at a configuration is the reader's move list with each move replaced by
    its local move at `τ`. -/
theorem progAt_withReaders_reader (a : Fin T.letters) (τ : Config D) :
    progAt Tab tab (couponsWithReaders couponL readerL) (Fin.natAdd T.signature.coupons a) τ =
      (readerL a).map (localMove Tab tab τ) := by
  unfold progAt couponsWithReaders
  rw [Fin.addCases_right]

variable {Lt : Type} {F : Alphabet Lt} {J₀ : Type} [Fintype J₀] [DecidableEq J₀]
  {line neutral evenSort : Lt → Prop} {reader : ∀ W : Word Lt, Set (Mat F.dim W W)}
  (Φ : LabelledSuperFibre F J₀ line neutral evenSort reader) (σ : Fin T.letters → Lt) (ι : K →+* ℂ)

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord
