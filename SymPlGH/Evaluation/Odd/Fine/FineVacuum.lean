module

public import SymPlGH.Evaluation.Odd.Fine.FineStrandComponent
public import SymPlGH.Evaluation.Odd.Fine.ReaderVacuum

/-!
# The vacuum reader of the opened fine strand at a component (Section 15)

Lemma 15.16 (`F(P_0)(1)` is the sum over `k` of `z_k δ_k` with `z_k`
central projections of sum one; the unit is split by minimal nonzero central projections passing
every strand, and exactly one `z_k` is one; the vacuum position `0` is the
opening of `P_0`, `μ(P_a ⊗ P_0)μ^* = P_a / s`, and `η` lies in `Π_0 F(D)`).

A component lies under the point image `z_vac = h_(vac,0)` of the vacuum atom at the slot `vac` when
`Vᴴ R(z_vac) = Vᴴ`. The coordinate idempotents `h_(vac,x)` of the slot are orthogonal, so then
`Vᴴ R(h_(vac,x)) = [x = 0] Vᴴ` (`FineCodeData.vacComponent_slotIdem`), and the opened vacuum reader is
`1 ⊗ P_0` on the component: `Wᴴ Θ_vac = (1 ⊗ P_0) Wᴴ` (`FineCodeData.vacComponent_reader`). So the
unit lies in the vacuum reader, since `P_0` fixes the vector of ones
(`FineCodeData.fineUnit_vac`), and the vacuum row holds: an operator `1 ⊗ Q` on the second factor
passes the balance (the unit passes the passage), so
`N (Θ_a ⊗ (1 ⊗ P_0)) N^* = ∑ₓ R(h_(a,x)) ⊗ μ (P_x ⊗ P_0) μ^* = Θ_a / s`
(`openedMul_reader_unitReader`, `FineCodeData.fineVacuum`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Fine

open CategoryTheory MonoidalCategory Matrix
open SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames OrderedCoordinateMatrix
open SymPlGH.Evaluation.Odd.Structure SymPlGH.Even.Record
open SymPlGH.Decision.Spaces SymPlGH.Decision.Spaces.Pair SymPlGH.Decision.Spaces.Pair.BalObj
open scoped Kronecker

open SymPlGH.TwoSorted MarkedRectangularOperator

variable {q : ℕ} {H : Matrix (Fin q) (Fin q) ℂ} {S T : Finset (Fin q)}
  {Xp : SupportFinePalette H S T}
  {CR : MaskedHadamardClassNumbering H S} {CL : MaskedHadamardClassNumbering Hᵀ T}

namespace FineCodeData

variable (d : FineCodeData Xp CR CL) {n : ℕ} {sort : Fin (n + 2) → Bool} {k : ℕ}
  (R : d.codeFamily.SlotResolution sort k) {r : ℕ} {V : Matrix (Fin k) (Fin r) ℂ}

/-- The vacuum atom fixes the vector of ones. -/
theorem root_line (p : Bool) :
    (d.strandReader p).proj (d.root p) *ᵥ (fun _ => (1 : ℂ)) = fun _ => 1 := by
  have h := d.line p (d.root p)
  simp only [ite_true] at h
  exact h

variable (hV : CornerData R.refAlg V) (hp : V * Vᴴ ∈ R.refAlg)
  (pass : ∀ p : Bool, PassesCarrier (d.codeFamily.compMulOf sort R.ι) R.unitCol
      (d.codeFamily.compPass (d.strandCarrier p) sort R.ι) (V * Vᴴ))

/-- The reading `1 ⊗ P_0` of the vacuum reader on the letter at the component. -/
def vacFlat (p : Bool) : Matrix (openedLetters (d.strandLetters R hV hp pass) p).bim.ι
    (openedLetters (d.strandLetters R hV hp pass) p).bim.ι ℂ :=
  rdVacFlat R d.strandCarrier hV hp d.strandCarrier_magic d.strandCarrier_rowUnit pass p (d.strandReader p) d.root

/-- **On a component under the point image, the vacuum reader of the opened strand reads as
`1 ⊗ P_0`.** -/
theorem fineProj_vac_flat (full : ∀ s, d.codeFamily.slotCount sort s = Fintype.card (d.codeFamily.X s))
    (p : Bool) (vac : Fin (d.codeFamily.slotCount sort p))
    (hz : Vᴴ * rightMulM (d.codeFamily.compMulOf sort R.ι) (slotIdem R p vac (d.root p)) = Vᴴ) :
    bflat (d.fineProj R hV hp pass p vac) = d.vacFlat R hV hp pass p :=
  rd_fineProj_vac_flat R d.strandCarrier hV hp d.strandCarrier_magic d.strandCarrier_rowUnit pass p (d.strandReader p) d.root full vac hz

end FineCodeData

end SymPlGH.Evaluation.Odd.Fine
