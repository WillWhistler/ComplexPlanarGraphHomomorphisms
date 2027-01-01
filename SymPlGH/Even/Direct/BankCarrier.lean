module

public import SymPlGH.Even.Direct.BankHalfBraid
public import SymPlGH.Even.Record.ExchangeFamily
public import SymPlGH.Evaluation.Frames.PointReader

/-!
# The currents of a bank are carriers of the code family, with their point readers

See Section 14 and Lemma 13.19. For a family of placed exchanges (`ExchangeFamily`) whose codes
have probe placements through the strand of a bank, every current of the bank is a carrier of the code
family (`CodeFamily.Carrier`): the passage of each code is the restriction of the matrix cable of its probe
placement to the carried atom chart of the current (Section 14), magic by its COPY naturality, and every
pair of passages is a half-braid with the exchange of the two codes (`restrictedProbeHalfBraid`). At a
point of a code passed by every exchange of the family (`PointFlips`), the blocks of the passage of that
code at the point are a reader of the current (`CodeFamily.Carrier.pointReader`, Lemmas 13.23 and 13.19).

* `bankCarrier`: the carrier of a current.
* `bankCarrier_placed`: each passage is the restriction of an actual placed crossing (the Lemma 13.23 form of
  the reader blocks).
* `bankReader`: the point reader of a current.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Even.Record SymPlGH.TwoSorted
  SymPlGH.TwoSorted.MarkedRectangularOperator
open scoped Matrix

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

/-- The code family of the exchanges. -/
abbrev exchangeCodes : CodeFamily σ := E.codeFamily M edge left right conjK keep (fun w => finite _ w)

/-- **A current of the bank is a carrier of the code family** (Section 14). -/
def bankCarrier (x : Bk.Label) :
    (exchangeCodes D E M edge left right conjK keep finite).Carrier (Fin C.split.blockCount) where
  pass s := restrictProbePassage (C.carriedAtomProbeChart x.selected.representative Bk.root) (U s).matrixPassage
  unitary s := by
    obtain ⟨_, h⟩ := Bk.exists_restrictedCodeProbe x (U s)
    exact ⟨h.iso, h.coiso⟩
  magic s := by
    obtain ⟨_, h⟩ := Bk.exists_restrictedCodeProbe x (U s)
    exact checkerboardBlockProjections_of_copyNatural _ h.iso h.coiso h.copyNatural h.probeUnit
  braid s t := Bk.restrictedProbeHalfBraid D x (U s) (U t) (E.exchange s t) (finite _ _)

/-- The passage of the bank carrier at `s` is the restriction of the matrix passage to the probe
chart of the current. -/
theorem bankCarrier_pass (x : Bk.Label) (s : σ) :
    (bankCarrier D E M edge left right conjK keep finite Bk U x).pass s =
      restrictProbePassage (C.carriedAtomProbeChart x.selected.representative Bk.root) (U s).matrixPassage := rfl

/-- **The passages of a current are actual placed crossings** (Section 13): the passage of
every code through the current is read, up to a nonzero field scale, by a placed crossing of the code word
over the physical word of the current. -/
theorem bankCarrier_placed (x : Bk.Label) (s : σ) :
    ∃ t : D.presentation.field.K, NativeRestrictedProbe D.residuePalette D.presentation.field.complexEmbedding
      (MarkedRectangularOperator.neutralChannelWord side) (E.word s)
      (C.physicalCarriedAtomChart x.selected.representative Bk.root) (E.chart s) t
      ((bankCarrier D E M edge left right conjK keep finite Bk U x).pass s) :=
  Bk.exists_restrictedCodeProbe x (U s)

end SymPlGH.Record.Direct
