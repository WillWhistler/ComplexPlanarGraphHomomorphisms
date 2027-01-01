module

public import SymPlGH.Evaluation.Ordinary.Record.Strands.ReaderEnds
public import SymPlGH.Evaluation.Ordinary.Record.Strands.ReaderStrands
public import SymPlGH.Evaluation.Ordinary.Record.Strands.FrameReading

/-!
# The input range of the readers of the strand data

See Lemma 17.27. The reader of a letter at a tag of the closed strand data is the program of one graded
letter per strand at the transition of its tag (`readerAtom_kernel`), so its adjoint sends the graded frame of a label
path into the span of the frame of the same path (`readerHin_strands`): the condition `hrange` of
`AtomFrames.ofAdjointEnds` for the reader atoms.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

namespace Ribbon

open SymPlGH.Decision.Spaces Word SymPlGH.Evaluation.Ordinary SymPlGH.Evaluation.Odd.Record Strand LabelProp CodeLegs
open Matrix
open scoped Matrix BigOperators

variable {G : Type} [CommGroup G] [DecidableEq G] {N : ℕ} {W : Type} {Lp : PlanarCounting.Statement.ExactFieldPresentation}
  {T : TypedRecordTables Lp} (ρ : CompiledRoles T N W) (roleOf : Fin T.signature.coupons → CompiledRole N W)
  (lineR : LineLetter N → G) {n sd : ℕ} [NeZero sd] (crd : G × Fin n ↪ Fin sd) {D : ℕ}
  [NeZero D] (tagTr : Fin D → G)
  (fr : Slot N T.letters T.signature.coupons → Fin D → Fin D → Fin D → Matrix (Fin n) (Fin n) Lp.K)
  (frR : Slot N T.letters T.signature.coupons → Fin D → G → Matrix (Fin n) (Fin n) Lp.K)
  (frSh : Slot N T.letters T.signature.coupons → Config D → ZMod 2)
  (plainM : Slot N T.letters T.signature.coupons → Matrix (Fin sd) (Fin sd) Lp.K) (σc : Lp.K →+* Lp.K)
  (par : Fin sd → ZMod 2)

section Frames

attribute [local instance] LabelledSuperFibre.idxFintype LabelledSuperFibre.idxDecEq

variable {G : Type} [CommGroup G] [Fintype G] [DecidableEq G] {N : ℕ} {W : Type}
  {Lp : PlanarCounting.Statement.ExactFieldPresentation}
  {T : TypedRecordTables Lp} (ρ : CompiledRoles T N W) (roleOf : Fin T.signature.coupons → CompiledRole N W)
  (lineR : LineLetter N → G) {n : ℕ} {d : ℕ} [NeZero d] (tagTr : Fin d → G)
  {ι : Type} {F : Alphabet (Option ι)} {J₀ : Type} [Fintype J₀] [DecidableEq J₀] [MulAction G J₀]
  {line neutral evenSort : Option ι → Prop} {reader : ∀ W : Word (Option ι), Set (Mat F.dim W W)}
  (Φ : LabelledSuperFibre F J₀ line neutral evenSort reader) {Dp : ℕ} (C : CodeFibre Φ Dp)
  (σ' : Fin T.letters → ι) (κ : Lp.K →+* ℂ) (e : Fin d ≃ Fin Dp)
  {sd : ℕ} [NeZero sd] (crd : G × Fin n ↪ Fin sd) (frSh : Slot N T.letters T.signature.coupons → Config d → ZMod 2)
  (plainM : Slot N T.letters T.signature.coupons → Matrix (Fin sd) (Fin sd) Lp.K) (σc : Lp.K →+* Lp.K)
  (par : Fin sd → ZMod 2) (f : ℂ → Lp.K)

end Frames

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord
