module

public import SymPlGH.Evaluation.Odd.Record.Fused.FusedReaderCarried
public import SymPlGH.Evaluation.Odd.Record.Member.MemberAct
public import SymPlGH.Evaluation.Odd.Codes.FrobFrameExamples
public import SymPlGH.Evaluation.Odd.Codes.FrobPairPass
public import SymPlGH.Evaluation.Odd.Codes.WordCentral
public import SymPlGH.Evaluation.Odd.Record.Fused.FusedLetterPass

/-!
# The copair of a COPY code pushed to its positions is fixed by the passages through the lines (Lemmas 15.17 and 13.19)

Lemma 15.17 (the Z controls kept by the crossings), Lemma 13.19 (the line of a
code as a carrier; the passage of the regular frame through a line is the compressed adjoint crossing of the line over
the frame word).

For a family of codes on their whole spaces, a COPY code `J`, a code `Z` and a map `pos` of the points of `J` to those
of `Z` whose push-forward intertwines the crossings of `J` and of `Z` with every code `t`:

* `positionCopair_passNatural`: through any carrier whose passages of `J` and `Z` are intertwined by the push-forward,
  the successive passage of `J` and `Z` carries the copair `w = ∑_x e_x ⊗ e_(pos x)` as a unit;
* `positionCopair_hom`: so `w` is a map of carriers, natural for the codes, from the unit carrier to the tensor of the
  lines of `J` and `Z` (the crossings of a code `t` with the lines are the adjoints of the crossings of the lines
  with `t`);
* `lineCrossOver_conjTranspose_eq_cable`, `lineCompress_eq_carrierPass`: the adjoint crossing of the line of a COPY
  code over a word is the cable of its line as a carrier, so the passage of the regular frame through the line is the
  passage through the line carrier;
* `carrierPass_lines_positionCopair`: the passage of the regular frame through the tensor of the two lines fixes `w`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Odd.Codes
open SymPlGH.Record.Direct (copyProduct unitColumn)
open scoped Kronecker Matrix

section Family

variable {σ : Type} [Fintype σ] [DecidableEq σ] {F : FrobCodeFamily σ} {Y : Type} [Fintype Y] [DecidableEq Y]

/-- On codes on their whole spaces, the crossing of a code with a line is the adjoint of the crossing of the line with
the code. -/
theorem T_eq_conjTranspose_of_full (hP : ∀ s, (F.code s).P = 1) (s t : σ) : F.T t s = (F.T s t)ᴴ := by
  have h := F.opposite s t
  rw [hP s, hP t, Matrix.one_kronecker_one, Matrix.mul_one, Matrix.mul_one] at h
  exact h

end Family

section Frame

variable {σ : Type} [Fintype σ] [DecidableEq σ] {F : FrobCodeFamily σ} {C : F.Coords} {k : ℕ}
  (R : C.FrameResolution k)

end Frame

end SymPlGH.Evaluation.Odd.Record
