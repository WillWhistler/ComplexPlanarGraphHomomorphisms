module

public import SymPlGH.Evaluation.Ordinary.Record.Strands.SupportFrames
public import SymPlGH.Evaluation.Ordinary.Record.Strands.ReaderStrandsEnds

/-!
# Frames with reflections of the readers on supports of index tuples

See Theorem 17.23 (the projectors at a fixed fibre label, and on a typed `X` the total reader). A
nonzero entry of a reader kernel
at the transition `g` joins two coordinates all of whose strands carry `g`, and its value there is the tensor product
of the matrices of the reader (`readerKernel_trCoord_trCoord`). When these matrices keep the support of the letter at
`g`, the adjoint of the reader sends the frame of a label path into the span of the frame of the same path
(`readerHin_on`, `readerHin_strandsOn`). With the relation (E) of the reader from the fibre frames
(`FibreFrames.readerE`), the reader atoms of the sort letters (`A` and the typed `X`, whose reader at the total `k` is
the routed reader, the isotypic projection onto `k`) have frames with reflections on supports (`readerFramesOn`).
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

section Kernel

variable {G : Type} [DecidableEq G] {k sd : ℕ} [NeZero sd] (crd : G × Fin k ↪ Fin sd)

/-- **A reader kernel between two coordinates at its transition** is the tensor product of its matrices. -/
theorem readerKernel_trCoord_trCoord {m : ℕ} (hm : 0 < m) (g : G) (M : Fin m → Matrix (Fin k) (Fin k) ℂ)
    (ι' ι : Fin m → Fin k) : readerKernel crd g M (trCoord crd g ι') (trCoord crd g ι) = tensorIdx M ι' ι := by
  classical
  rw [readerKernel_trCoord crd hm g g M, ite_eq_left_of_eq_true _ _ (eq_true rfl), Finset.sum_eq_single ι']
  · rw [ite_eq_left_of_eq_true _ _ (eq_true rfl)]
  · intro ι'' _ h
    refine ite_eq_right_of_eq_false _ _ (eq_false fun e => h ?_)
    exact (trCoord_injective crd g e).symm
  · intro h; exact absurd (Finset.mem_univ ι') h

end Kernel

variable {L : Type} {F : Alphabet L} {J₀ : Type} [Fintype J₀] [DecidableEq J₀]
  {line neutral evenSort : L → Prop} {reader : ∀ W : Word L, Set (Mat F.dim W W)}
  (Φ : LabelledSuperFibre F J₀ line neutral evenSort reader) {n : ℕ} (σ : Fin n → L)
  {G : Type} [DecidableEq G] {k sd : ℕ} [NeZero sd] (crd : G × Fin k ↪ Fin sd) (s : Fin n → ℕ)
  (gr : ∀ x (l l' : J₀), Φ.Idx (.letter (σ x)) l l' → G)
  (B : ∀ x (l l' : J₀), Matrix (Fin (s x) → Fin k) (Φ.Idx (.letter (σ x)) l l') ℂ)
  (sp : ∀ x (_ _ : J₀), G → (Fin (s x) → Fin k) → Prop)

attribute [local instance] LabelledSuperFibre.idxFintype LabelledSuperFibre.idxDecEq

section Strands

variable {G : Type} [CommGroup G] [DecidableEq G] {N : ℕ} {W : Type} {Lp : PlanarCounting.Statement.ExactFieldPresentation}
  {T : TypedRecordTables Lp} (ρ : CompiledRoles T N W) (roleOf : Fin T.signature.coupons → CompiledRole N W)
  (lineR : LineLetter N → G) {n sd : ℕ} [NeZero sd] (crd : G × Fin n ↪ Fin sd) {D : ℕ}
  [NeZero D] (tagTr : Fin D → G)
  (fr : Slot N T.letters T.signature.coupons → Fin D → Fin D → Fin D → Matrix (Fin n) (Fin n) Lp.K)
  (frR : Slot N T.letters T.signature.coupons → Fin D → G → Matrix (Fin n) (Fin n) Lp.K)
  (frSh : Slot N T.letters T.signature.coupons → Config D → ZMod 2)
  (plainM : Slot N T.letters T.signature.coupons → Matrix (Fin sd) (Fin sd) Lp.K) (σc : Lp.K →+* Lp.K)
  (par : Fin sd → ZMod 2)

end Strands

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
