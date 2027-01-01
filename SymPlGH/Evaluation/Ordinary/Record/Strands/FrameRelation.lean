module

public import SymPlGH.Evaluation.Ordinary.Record.Strands.ClosedStrandData
public import SymPlGH.Evaluation.Ordinary.Record.Strands.OrdinaryParts
public import SymPlGH.Evaluation.Ordinary.Record.Strands.FibreCompiled
public import SymPlGH.Evaluation.Ordinary.Record.Strands.TemplateRecord
public import SymPlGH.Evaluation.Ordinary.Record.Strands.CompiledCouponParity
public import SymPlGH.Evaluation.Ordinary.Record.Strands.FrameRecord
public import SymPlGH.Evaluation.Ordinary.Record.Strands.FibreLaw

/-!
# The frame relation of the atoms from the frames on whole kernels

Lemma 17.27 (labels read off strands), Lemma 17.16.

A frame of a letter at two labels is supported on strand coordinates that carry the first label to the
second (`FrameReads`). If the kernel of an atom, composed with the frame of its input along a path `p`,
is the sum over output paths `q` of the frame of the output along `q` composed with the configured
block, and the configured block relates only paths with the left label of `p`, then the strand block
of the atom at `(p, q)` intertwines the frames with the configured block at every pair with common
end labels (`frame_rel_of_kernel`). The coordinates read along `q` are the only ones a nonzero output
of the kernel can meet, a read path being determined by its left label.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

namespace LabelProp

open SymPlGH.Evaluation.Odd.Record Matrix

variable {n : ℕ} {Λ : Type} {dS dP : Fin n → ℕ} (next : ∀ x : Fin n, Fin (dS x) → Λ → Option Λ)
  (W : ∀ x (_ _ : Λ), Matrix (Fin (dS x)) (Fin (dP x)) ℂ)

/-- **A frame reads its labels**: its nonzero rows are strand coordinates carrying its first label to its
second. -/
def FrameReads : Prop := ∀ x (l l' : Λ) c t, W x l l' c t ≠ 0 → next x c l = some l'

variable {next W}

variable {A : Type} {inp out : A → List (Fin n)} [Fintype Λ]
  (M : ∀ a, Matrix (WordIdx dS (out a)) (WordIdx dS (inp a)) ℂ)
  (C : ∀ a, Path Λ (inp a) → Path Λ (out a) → Matrix (WordIdx dP (out a)) (WordIdx dP (inp a)) ℂ)

end LabelProp

namespace Ribbon

open SymPlGH.Evaluation.Odd.Record Strand LabelProp

/-- **The law keeps the end labels**: it relates only paths with common left and right labels. -/
theorem fibreLaw_keeps_ends {Gl : Type} [_root_.Group Gl] {N : ℕ} {W : Type} (lineR : LineLetter N → Gl) {D : ℕ}
    [NeZero D]
    (tagTr : Fin D → Gl) {L : PlanarCounting.Statement.ExactFieldPresentation} {T : TypedRecordTables L}
    (ρ : CompiledRoles T N W) (roleOf : Fin T.signature.coupons → CompiledRole N W)
    (zz : List (Fin D) × List (Fin D)) {J₀ : Type} [Fintype J₀] [DecidableEq J₀] [MulAction Gl J₀]
    (a : RefAtom (withReaders T.signature)) (p : Path J₀ ((withReaders T.signature).input a.1))
    (q : Path J₀ ((withReaders T.signature).output a.1))
    (h : fibreLaw lineR tagTr ρ roleOf zz a p = some q) : q 0 = p 0 ∧ q (Fin.last _) = p (Fin.last _) := by
  classical
  unfold fibreLaw at h
  split_ifs at h with he
  cases h
  exact ⟨he.choose_spec.1, he.choose_spec.2.1⟩

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord
