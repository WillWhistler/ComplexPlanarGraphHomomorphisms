module

public import SymPlGH.Even.Direct.BankCarrier
public import SymPlGH.Even.Record.ReaderLineFacts
public import SymPlGH.Even.Direct.BankAtomNatural
public import SymPlGH.Even.Direct.RailCarrier
public import SymPlGH.Even.Direct.CarrierLetterReader
public import SymPlGH.Evaluation.Odd.Record.DiagonalReaderCarried
public import SymPlGH.Problem.Native.NativeCurrentTransportInterface
public import SymPlGH.Problem.Native.NativeCarriedCurrentCharts

/-!
# The currents of a bank read by the left action of the atoms are lines

See Section 14.

On a current `M_f = W_f Q_s` of a bank, with the representative `W = W_f` permuting the atoms,
`W P_g Wᴴ = P_(σ g)` (`bankAtomPerm`, Section 14), the reader of the code `Q_s` by right
multiplication `X ↦ X P_g` is a right reader; carried through the passage of `Q_s` it is the left
multiplication `X ↦ P_a X` (Section 14). In the carried atom chart (column `g` is `W P_g`) the left
multiplication by `P_a` is the diagonal unit at `σ⁻¹ a` (`bankAtomEquiv`), and the reader of a
current by its own code is this diagonal reader (`bankAtomReader`).

When the passage of the own code `Q_s` through the strand has the atoms as its vacuum row
(`C_(r,a) = P_a`, the own rectangle of Section 14), its restriction to the current permutes the
matched diagonal of this reader (`bankCarrier_pass_matched`): the carried fibres are the right
multiplications by the atoms, and every fibre and carried fibre is an idempotent of rank one
(`bankAtomReader_lineFacts`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Even.Record SymPlGH.TwoSorted
  SymPlGH.TwoSorted.MarkedRectangularOperator
open scoped Matrix Kronecker

section Atoms

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P} {I : Type} [Fintype I] [DecidableEq I]
  [Nonempty I] {side : Bool} {colour : I ↪ (Fin l ⊕ Fin r)} {embed : P.field.K →+* ℂ}
  {C : NativeUniformCodeModel R side colour embed} (Bk : NativeBankShoreData C)

/-- **The permutation of the atoms by a current** (Section 14): the representative of
the current conjugates every atom to an atom, `W P_g Wᴴ = P_(σ g)`. -/
def bankAtomPerm (x : Bk.Label) : Equiv.Perm (Fin C.split.blockCount) :=
  Classical.choose (C.carriedCurrent_atomPermutation_of_channel Bk.control Bk.finiteHost Bk.root
    (by simpa using Bk.line Bk.root) x.selected)

/-- Conjugating a code atom by the representative of a bank current gives the code atom of the
permuted letter. -/
theorem bankAtomPerm_spec (x : Bk.Label) (g : Fin C.split.blockCount) :
    x.selected.representative * C.split.codeAtom g * x.selected.representativeᴴ =
      C.split.codeAtom (bankAtomPerm Bk x g) :=
  Classical.choose_spec (C.carriedCurrent_atomPermutation_of_channel Bk.control Bk.finiteHost Bk.root
    (by simpa using Bk.line Bk.root) x.selected) g

/-- The coordinates of the left action of the atoms on a current: through the numbering
`ψ` of the points of the code by the atoms, the point `a` acts by the diagonal unit at `σ⁻¹ ψ⁻¹ a`. -/
def bankAtomEquiv (x : Bk.Label) {X : Type} (ψ : Fin C.split.blockCount ≃ X) : X ≃ Fin C.split.blockCount :=
  ψ.symm.trans (bankAtomPerm Bk x).symm

end Atoms

variable {l r : ℕ} {P₀ : Presentation l r} {R₀ : ResiduePalette P₀} (D : FramedProductData P₀ R₀)
  {σ : Type} [Fintype σ] [DecidableEq σ] (E : ExchangeFamily D.residuePalette σ)
  (M : MarkedMirrorPlacement D.residuePalette)
  (edge : ∀ i j, D.presentation.field.complexEmbedding (D.presentation.block i j ^ (M.period - 1)) =
    star (D.presentation.field.complexEmbedding (D.presentation.block i j)))
  (left : ∀ i a, D.presentation.field.complexEmbedding (D.presentation.leftFields.get (M.leftLabel i) a) =
    star (D.presentation.field.complexEmbedding (D.presentation.leftFields.get i a)))
  (right : ∀ i a, D.presentation.field.complexEmbedding (D.presentation.rightFields.get (M.rightLabel i) a) =
    star (D.presentation.field.complexEmbedding (D.presentation.rightFields.get i a)))
  (conjK : D.presentation.field.K →+* D.presentation.field.K)
  (keep : ∀ z, D.presentation.field.complexEmbedding (conjK z) = star (D.presentation.field.complexEmbedding z))
  (finite : ∀ m (word : Fin m → Bool), (ResidueBoundaryGadget.rays D.residuePalette word).Finite)
  {I : Type} [Fintype I] [DecidableEq I] [Nonempty I] {side : Bool} {colour : I ↪ (Fin l ⊕ Fin r)}
  {C : NativeUniformCodeModel D.residuePalette side colour D.presentation.field.complexEmbedding}
  (Bk : NativeBankShoreData C)
  (U : ∀ s, NativeProbePlacement D.residuePalette colour D.presentation.field.complexEmbedding side (E.word s) (E.chart s))

include Bk in
/-- **The one-site atom action is natural** (Lemma 13.19): at a point `r` of the code `s` passed by
every exchange, the vacuum row `C_(r,x)` of the passage of `s` through the strand is natural for the
one-site passage of every code `t`. -/
theorem strand_pointNatural (s : σ) (r : E.X s)
    (flips : (exchangeCodes D E M edge left right conjK keep finite).PointFlips s r) (t : σ) (a c : E.X t) (x : E.X s) :
    passageBlock (U t).passage a c * passageBlock (U s).passage r x =
      ∑ b, ∑ x', passageBlock ((exchangeCodes D E M edge left right conjK keep finite).cross t s) b c x' x •
        (passageBlock (U s).passage r x' * passageBlock (U t).passage a b) :=
  ((railCarrier D E M edge left right conjK keep finite Bk.control U).pointReader s r flips).natural t a c x

/-- **The own passage permutes the matched diagonal of the left atom action on a current**
(Section 14): if the passage of the code `s` through the strand has the atoms as its vacuum row,
`C_(r,a) = P_(ψ⁻¹ a)`, then its restriction to the current sends `e_a ⊗ e_(e a)` to
`e_(e a) ⊗ e_(π a)` with `e = bankAtomEquiv` and `π a = ψ σ⁻¹ ψ⁻¹ a`. -/
theorem bankCarrier_pass_matched (x : Bk.Label) (s : σ) (ψ : Fin C.split.blockCount ≃ E.X s) (r : E.X s)
    (vacuum : ∀ a, passageBlock (U s).passage r a = C.split.codeAtom (ψ.symm a)) (a : E.X s) :
    (bankCarrier D E M edge left right conjK keep finite Bk U x).pass s *ᵥ
        (Pi.single (a, bankAtomEquiv Bk x ψ a) 1 : E.X s × Fin C.split.blockCount → ℂ) =
      Pi.single (bankAtomEquiv Bk x ψ a, ((ψ.symm.trans (bankAtomPerm Bk x)).trans ψ).symm a) 1 := by
  have blocks := checkerboardBlockProjections_of_copyNatural (U s).passage (U s).iso (U s).coiso
    (U s).copyNatural (U s).probeUnit
  let τ : Equiv.Perm (E.X s) := (ψ.symm.trans (bankAtomPerm Bk x)).trans ψ
  have sat : ∀ g, x.selected.representative * C.split.codeAtom (ψ.symm g) * x.selected.representativeᴴ =
      C.split.codeAtom (ψ.symm (τ g)) := by
    intro g
    rw [bankAtomPerm_spec]
    simp [τ]
  have m := ownMixed_matched blocks vacuum x.selected.representative x.selected.iso τ sat
    (C.carriedAtomProbeChart x.selected.representative Bk.root)
    (C.carriedAtomProbeChart_isometry _ x.selected.iso x.selected.coiso Bk.root) ψ
    (C.codeAtomLength Bk.root)⁻¹
    (fun y i j => by rw [C.carriedAtomProbeChart_entry]; simp) a
  have he : ψ.symm (τ.symm a) = bankAtomEquiv Bk x ψ a := by
    simp [τ, bankAtomEquiv]
  rw [he] at m
  exact m

/-- **The left action of the atoms on a current is natural** (Section 14): the diagonal
units `E_(e a)` on the carried atom chart satisfy the reader naturality for the passage of every
code, from the naturality of the one-site atom action. -/
theorem bankAtom_natural (x : Bk.Label) (s : σ) (ψ : Fin C.split.blockCount ≃ E.X s) (r : E.X s)
    (vacuum : ∀ a, passageBlock (U s).passage r a = C.split.codeAtom (ψ.symm a))
    (flips : (exchangeCodes D E M edge left right conjK keep finite).PointFlips s r) (t : σ) (a c : E.X t) (y : E.X s) :
    passageBlock ((bankCarrier D E M edge left right conjK keep finite Bk U x).pass t) a c *
        embeddedOperator (diagonalReaderOf (bankAtomEquiv Bk x ψ)) y =
      ∑ b, ∑ y', passageBlock ((exchangeCodes D E M edge left right conjK keep finite).cross t s) b c y' y •
        (embeddedOperator (diagonalReaderOf (bankAtomEquiv Bk x ψ)) y' *
          passageBlock ((bankCarrier D E M edge left right conjK keep finite Bk U x).pass t) a b) := by
  have blocks := checkerboardBlockProjections_of_copyNatural (U s).passage (U s).iso (U s).coiso
    (U s).copyNatural (U s).probeUnit
  let τ : Equiv.Perm (E.X s) := (ψ.symm.trans (bankAtomPerm Bk x)).trans ψ
  have sat : ∀ g, x.selected.representative * passageBlock (U s).passage r g * x.selected.representativeᴴ =
      passageBlock (U s).passage r (τ g) := by
    intro g
    rw [vacuum, vacuum, bankAtomPerm_spec]
    simp [τ]
  have chart : ∀ z, (passageBlock (U s).passage r z ⊗ₖ (1 : Matrix I I ℂ)) *
      C.carriedAtomProbeChart x.selected.representative Bk.root =
      C.carriedAtomProbeChart x.selected.representative Bk.root *
        embeddedOperator (diagonalReaderOf (bankAtomEquiv Bk x ψ)) z := by
    intro z
    rw [leftAtom_chart (fun a b => blocks.rowProduct r a b) x.selected.representative x.selected.iso τ sat
      (C.carriedAtomProbeChart x.selected.representative Bk.root) ψ (C.codeAtomLength Bk.root)⁻¹
      (fun y i j => by rw [C.carriedAtomProbeChart_entry, vacuum]; simp) z]
    congr 1
    ext u v
    have he : ψ.symm (τ.symm z) = bankAtomEquiv Bk x ψ z := by
      simp [τ, bankAtomEquiv]
    rw [he, embeddedOperator_diagonalReaderOf]
    rfl
  exact restrictedBlock_leftAtom_natural (U t).passage (fun z => passageBlock (U s).passage r z)
    ((exchangeCodes D E M edge left right conjK keep finite).cross t s) (strand_pointNatural D E M edge left right conjK keep finite Bk U s r flips t)
    (fun z => (U s).hermitian_block r z) _ _ (fun z => diagonalReaderOf_hermitian _ z) chart a c y

/-- **The reader of a current by its own code** (for Lemma 14.32): the left action of the
atoms, `E_(e a)` on the carried atom chart with `e = bankAtomEquiv`, a natural reader once the
passage of the code has the atoms as its vacuum row at a point `r` passed by every exchange. -/
def bankAtomReader (x : Bk.Label) (s : σ) (ψ : Fin C.split.blockCount ≃ E.X s) (r : E.X s)
    (vacuum : ∀ a, passageBlock (U s).passage r a = C.split.codeAtom (ψ.symm a))
    (flips : (exchangeCodes D E M edge left right conjK keep finite).PointFlips s r) :
    (exchangeCodes D E M edge left right conjK keep finite).Reader (bankCarrier D E M edge left right conjK keep finite Bk U x) s where
  proj := embeddedOperator (diagonalReaderOf (bankAtomEquiv Bk x ψ))
  herm := diagonalReaderOf_hermitian _
  orth := diagonalReaderOf_orth _
  sum := diagonalReaderOf_sum _
  natural := bankAtom_natural D E M edge left right conjK keep finite Bk U x s ψ r vacuum flips

/-- **The three letter facts of a current** (Section 14): the fibres of the
left atom reader are idempotents of rank one, and so are its carried fibres, the right
multiplications by the atoms. -/
theorem bankAtomReader_lineFacts (x : Bk.Label) (s : σ) (ψ : Fin C.split.blockCount ≃ E.X s) (r : E.X s)
    (vacuum : ∀ a, passageBlock (U s).passage r a = C.split.codeAtom (ψ.symm a))
    (flips : (exchangeCodes D E M edge left right conjK keep finite).PointFlips s r) :
    (∀ a, ((bankAtomReader D E M edge left right conjK keep finite Bk U x s ψ r vacuum flips).proj a).rank ≤ 1) ∧
    (∀ a, SymPlGH.Evaluation.Odd.Record.ComplexRecordData.carriedFibre
        ((bankCarrier D E M edge left right conjK keep finite Bk U x).pass s)
        (bankAtomReader D E M edge left right conjK keep finite Bk U x s ψ r vacuum flips).proj a *
      SymPlGH.Evaluation.Odd.Record.ComplexRecordData.carriedFibre
        ((bankCarrier D E M edge left right conjK keep finite Bk U x).pass s)
        (bankAtomReader D E M edge left right conjK keep finite Bk U x s ψ r vacuum flips).proj a =
      SymPlGH.Evaluation.Odd.Record.ComplexRecordData.carriedFibre
        ((bankCarrier D E M edge left right conjK keep finite Bk U x).pass s)
        (bankAtomReader D E M edge left right conjK keep finite Bk U x s ψ r vacuum flips).proj a) ∧
    (∀ a, (SymPlGH.Evaluation.Odd.Record.ComplexRecordData.carriedFibre
        ((bankCarrier D E M edge left right conjK keep finite Bk U x).pass s)
        (bankAtomReader D E M edge left right conjK keep finite Bk U x s ψ r vacuum flips).proj a).rank ≤ 1) :=
  SymPlGH.Evaluation.Odd.Record.ComplexRecordData.diagonal_lineFacts (bankAtomEquiv Bk x ψ)
    ((ψ.symm.trans (bankAtomPerm Bk x)).trans ψ).symm _
    (bankCarrier_pass_matched D E M edge left right conjK keep finite Bk U x s ψ r vacuum) _
    (fun _ _ _ => rfl)

/-- **A current of a bank, and a pad, is a line letter** (for Lemma 14.32): its left atom
reader satisfies the letter facts of Lemma 13.23. -/
theorem bankAtomReader_readerLineFacts (x : Bk.Label) (s : σ) (ψ : Fin C.split.blockCount ≃ E.X s) (r : E.X s)
    (vacuum : ∀ a, passageBlock (U s).passage r a = C.split.codeAtom (ψ.symm a))
    (flips : (exchangeCodes D E M edge left right conjK keep finite).PointFlips s r) :
    ReaderLineFacts (bankCarrier D E M edge left right conjK keep finite Bk U x) s
      (bankAtomReader D E M edge left right conjK keep finite Bk U x s ψ r vacuum flips) :=
  bankAtomReader_lineFacts D E M edge left right conjK keep finite Bk U x s ψ r vacuum flips

end SymPlGH.Record.Direct
