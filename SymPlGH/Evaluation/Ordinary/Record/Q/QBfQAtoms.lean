module

public import SymPlGH.Evaluation.Ordinary.Record.Q.QCapLinksQ
public import SymPlGH.Evaluation.Ordinary.Record.Strands.QBitPhaseRoles

/-!
# The blocks of the atoms of type Q from the bit split of the atoms

This is necessary since the relative product is zero on mismatched ends; the blocks of type Q (Lemma 17.27).

The blocks `qBfQ` of the atoms of type Q are read from a bit split of their fibre family. They vanish at a pair of
label paths where every restricted matrix part vanishes (`qBfQ_eq_zero_of_blk₀`). For the bit split of the atoms
(`qSplitAtomsP` on a coordinate structure of the family, with the bit parts in phase form and the edge bits of the
blocks at each tuple of tags), this holds where the fibre block of the family vanishes, so the blocks vanish off the
fibre law at common end labels when the fibre blocks do (`qBfQ_hsupp`). The blocks of two atoms of one coupon or reader
agree when the maps of the family and the edge bits at the tuples do and the parity of the atom depends on the
coupon only (`qBfQ_congr`). Hence the blocks read the tags through the configuration of their references
(`qBfQ_hBflag`) and depend only on the tags at the positions of the references (`qBfQ_hMo`) when the maps of the family
and the edge bits do.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

open SymPlGH.Evaluation.Odd.Record Strand LabelProp
open Matrix
open scoped Matrix BigOperators Kronecker

namespace LabelProp

/-- The lift of `0` is `0`. -/
theorem liftK_zero {K : Type} [Field K] (κ : K →+* ℂ) : liftK κ 0 = 0 := by
  unfold liftK
  split_ifs with h
  · exact (map_eq_zero κ).mp h.choose_spec
  · rfl

end LabelProp

namespace Ribbon

open SymPlGH SymPlGH.Core SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Record SymPlGH.GHStatement
open SymPlGH.Problem.CaiChen SymPlGH.Decision.Spaces Word SymPlGH.Evaluation.Ordinary CodeLegs

attribute [local instance] LabelledSuperFibre.idxFintype LabelledSuperFibre.idxDecEq

variable {Gt : Type} [CommGroup Gt] [DecidableEq Gt] {N : ℕ} [NeZero N] {W : Type}
  {L : PlanarCounting.Statement.ExactFieldPresentation} {Tb : TypedRecordTables L} (ρ : CompiledRoles Tb N W)
  (roleOf : Fin Tb.signature.coupons → CompiledRole N W)
  [NeZero Tb.letters]
  {J₀ : Type} [Fintype J₀] [DecidableEq J₀] [MulAction Gt J₀]
  {D : ℕ} [NeZero D] (κ : L.K →+* ℂ)
  {sd : ℕ} [NeZero sd] {Kc : KronCoords Tb.letters J₀} {C : QCoordsK Kc}
  {dQ : Fin Tb.letters → ℕ} (spS : ∀ x, Fin (dQ x) ≃ Fin (sd ^ sOf ρ x) × Fin (C.μx x))
  (W₀ : ∀ x (_ _ : J₀), Matrix (Fin (sd ^ sOf ρ x)) (Fin (C.dim₀ x)) ℂ)
  (tagTr : Fin D → Gt) (lineR : LineLetter N → Equiv.Perm J₀) {kt : ℕ}
  (Ψk : (Fin kt → Fin D) → ∀ (a : RefAtom (withReaders Tb.signature)) (_ _ : J₀),
    Matrix (WordIdx Kc.dim ((withReaders Tb.signature).output a.1))
      (WordIdx Kc.dim ((withReaders Tb.signature).input a.1)) ℂ)

/-- **The blocks vanish where every restricted matrix part does.** -/
theorem qBfQ_eq_zero_of_blk₀ (Sq : ∀ t : Fin kt → Fin D, QSplitK Kc (Ψk t) C)
    (t : Fin kt → Fin D) (a : RefAtom (withReaders Tb.signature))
    (p : Path J₀ ((withReaders Tb.signature).input a.1)) (q : Path J₀ ((withReaders Tb.signature).output a.1))
    (h : ∀ τ, (Sq t).blk₀ a p q τ = 0) : qBfQ ρ κ spS W₀ Sq t a p q = 0 := by
  unfold qBfQ
  refine Finset.sum_eq_zero fun τ _ => ?_
  have h0 : qM₀TableK W₀ κ (Sq t) a p q τ = 0 := by
    unfold qM₀TableK qConjBlkK
    rw [h τ, Matrix.mul_zero, Matrix.zero_mul]
    ext j i
    simp [liftK_zero]
  rw [h0]
  ext j i
  simp [krW_apply]

variable (sec : ∀ x, Fin (C.dim₀ x) → Fin 2) (rS : Fin Tb.letters → Bool)
  (hcoup : ∀ c, ρ.coupon (roleOf c) = c) [DecidablePred (QIsX ρ)]
  (hμ : ∀ x, C.μx x = 1 ∨ C.μx x = 2) (hA : C.μx (ρ.letter .even) = 2)
  (hXo : ∀ o, C.μx (ρ.letter (.odd o)) = 2) (hL : ∀ r b, C.μx (ρ.letter (.line r b)) = 1)
  (hsec0 : ∀ x t, ¬ QIsX ρ x → sec x t = 0)
  (offK : Fin (withReaders Tb.signature).coupons → J₀ → J₀ → Fin 2)
  (uEt : (Fin kt → Fin D) → RefAtom (withReaders Tb.signature) → J₀ → J₀ → Fin 2 × Fin 2)
  (hX : ∀ t : Fin kt → Fin D, ∀ a b c, ∀ r ∈ atomRels ρ roleOf (fun a' => uEt t a' b c) a,
    KHolds C sec rS (Ψk t a b c) r)
  (hpar : ∀ t : Fin kt → Fin D, ∀ a b c j i (y : WordIdx C.μx ((withReaders Tb.signature).output a.1) ×
      WordIdx C.μx ((withReaders Tb.signature).input a.1)),
    bitBlk C.sp (Ψk t a b c) j i y.1 y.2 ≠ 0 →
      bitSum ((withReaders Tb.signature).output a.1) ((withReaders Tb.signature).input a.1) y = offK a.1 b c)

/-- **The bit splits of the atoms at the tuples of tags** (`Sq`): the bit split of the atoms of the family on the
coordinate structure at each tuple, with the parity of each atom given by its coupon and the edge and line bits `uEt`
of the blocks at the tuple and the outer labels (Section 17). -/
def qSqAtoms (t : Fin kt → Fin D) : QSplitK Kc (Ψk t) C :=
  qSplitAtomsL ρ rS C hμ hA hXo hL roleOf hcoup sec hsec0 (fun a => offK a.1) (Ψk t) (uEt t) (hX t) (hpar t)

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord
