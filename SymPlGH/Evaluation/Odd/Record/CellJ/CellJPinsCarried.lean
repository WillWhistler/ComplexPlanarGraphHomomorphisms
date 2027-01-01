module

public import SymPlGH.Evaluation.Odd.Record.PinSlotLineOpened
public import SymPlGH.Evaluation.Odd.Record.PinSlotTie
public import SymPlGH.Evaluation.Odd.Record.PinDataCarry
public import SymPlGH.Evaluation.Odd.Record.ChargedInputsOver

/-!
# The twisted old pins cross the images of a comparison code carried by the line (Lemmas 13.19 and 15.17)

Lemma 13.19 (moving `γ_i(d)` from the left to the right of `Y` by `c_Y` equals passing `d` through
`Y`), Lemma 13.27, Lemma 15.17 (an old passage can move points; on a copy an
old passage can permute the points of a new code).

At the cell's resolved data, the images `y_h` of the points of a new code `t` at a place of its sort pass the regular
frame through the line of `t` (`RNatCell.cellJ_imagesPass`). The line carries the twisted images `b_s = α_g K p_(e s)`
of the old pins of the last two slots with the conjugate entries `d(s, z, x, s')` of the passage of those slots
through `t` (`RNatCell.cellJ_pins_carried_line`). Hence, for a central `c`, the twisted pins cross the factors
`R(c y_z)` carried by `d` (`RNatCell.cellJ_pinsCross`): the premise `hcross` of the carried reading of the sandwiched
factors (`RecordDatum.rightCutMat_sandwich_carried`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Codes
open SymPlGH.Evaluation.Odd.Structure
open SymPlGH.Even.Record (pointReaders ImagesPass)

namespace RNatCell

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair}
  (N : FrobNewCodes S) {Cd : N.family.Coords} {k' : ℕ} (R' : Cd.FrameResolution k') (O : OuterOpening S.outer)
  {pts : ∀ c, SortPoints R'.toSlotFrame (N.letterSort c)} {rdr : ∀ c, ResolvedReader (pts c) (Fin q)}
  (X : ResolvedChargedData D period R'.toSlotFrame (R'.carrierLetters N.charged) N.letterSort
    (pointReaders R'.toSlotFrame pts rdr))
  (E : X.ExtendedReaders)

/-- **The images of a new code at a place pass the regular frame through its line** (Lemma 13.19), read on the bend
datum: `y_h` lifts the image `γ_x(e_h)` of the point `h` at the place `x` of the sort. -/
theorem cellJ_imagesPass (t : N.τ) (x₀ : Cd.X (Sum.inr t))
    (y : (N.family.code (Sum.inr t)).H → (X.bendWireDatum E false).Reg → X.L.K)
    (hy : ∀ h r, X.L.complexEmbedding (y h r) = R'.image ⟨Sum.inr t, h⟩ ⟨Sum.inr t, x₀⟩ r ()) :
    ImagesPass R'.toSlotFrame.mul (fun h r => X.L.complexEmbedding (y h r)) (R'.lineCompress (Sum.inr t)) := by
  have e : (fun h r => X.L.complexEmbedding (y h r)) = R'.placeImage (Sum.inr t) x₀ := by
    funext h r
    rw [hy]
    simp only [FrobCodeFamily.Coords.FrameResolution.placeImage, FrobCodeFamily.Coords.FrameResolution.copyImage,
      Equiv.symm_apply_apply]
  exact (congrArg (fun f => ImagesPass R'.toSlotFrame.mul f (R'.lineCompress (Sum.inr t))) e).mpr
    (R'.placeImages_pass (Sum.inr t) x₀)

/-- **The line of a new code carries the twisted old pins of the cell** (Lemmas 13.19, 13.27 and 15.17), with the slot
twist of the bend datum. -/
theorem cellJ_pins_carried_line (hP : ∀ s, (N.family.code s).P = 1) (t : N.τ) {ι : Type} [Fintype ι]
    (e : ι ≃ S.outer.Tup (Fine.lastTwo O.sort)) (g : (X.bendWireDatum E false).Perms) (p : ι)
    (z x : (N.G.code t).H) (u : Fin k') :
    ∑ w, (R'.lineCompress (Sum.inr t))ᴴ (u, x) (z, w) *
        (((X.bendWireDatum E false).slotAction g).map X.L.complexEmbedding *ᵥ
          fun r => ((FrameChain.frameChainOf S.outer N.G N.mixed Cd O R').K * Fine.pairPinCol O.res (e p)) r ()) w =
      ∑ p', star (S.outer.framePassage (N.newCodeCarrier t) (Fine.lastTwo O.sort) (z, e p) (e p', x)) *
        (((X.bendWireDatum E false).slotAction g).map X.L.complexEmbedding *ᵥ
          fun r => ((FrameChain.frameChainOf S.outer N.G N.mixed Cd O R').K * Fine.pairPinCol O.res (e p')) r ()) u :=
  by
  have h := N.lineCompress_pins_carried_equiv R' O hP t e
    (R'.α (SymPlGH.Evaluation.Frames.typedSlotPerm Cd.X (fun s => Fintype.equivFin (Cd.X s)) g)) _ rfl p z x u
  rw [X.bendWire_slotAction_map E g]
  exact h

/-- **The twisted old pins cross the factors of a comparison code carried by the line** (Lemmas 13.19 and 15.17):
`R(b_s) R(c y_z) = Σ_(x, s') d(s, z, x, s') R(c y_x) R(b_(s'))`, `b_s = α_g K p_(e s)`, `d` the conjugate entries of
the passage of the last two old slots through the new code. -/
theorem cellJ_pinsCross (hP : ∀ s, (N.family.code s).P = 1) (t : N.τ) (x₀ : Cd.X (Sum.inr t))
    {c : (X.bendWireDatum E false).Reg → X.L.K} (hc : (X.bendWireDatum E false).IsCentral c)
    (y : (N.family.code (Sum.inr t)).H → (X.bendWireDatum E false).Reg → X.L.K)
    (hy : ∀ h r, X.L.complexEmbedding (y h r) = R'.image ⟨Sum.inr t, h⟩ ⟨Sum.inr t, x₀⟩ r ())
    {ι : Type} [Fintype ι] (e : ι ≃ S.outer.Tup (Fine.lastTwo O.sort)) (g : (X.bendWireDatum E false).Perms)
    (s : ι) (z : (N.G.code t).H) :
    rightMulM (show Matrix (X.bendWireDatum E false).Reg
          ((X.bendWireDatum E false).Reg × (X.bendWireDatum E false).Reg) ℂ from Cd.compMul R'.ι)
          (((X.bendWireDatum E false).slotAction g).map X.L.complexEmbedding *ᵥ
          fun r => ((FrameChain.frameChainOf S.outer N.G N.mixed Cd O R').K * Fine.pairPinCol O.res (e s)) r ()) *
        ((X.bendWireDatum E false).rightMul ((X.bendWireDatum E false).prod c (y z))).map X.L.complexEmbedding =
      ∑ x, ∑ s', star (S.outer.framePassage (N.newCodeCarrier t) (Fine.lastTwo O.sort) (z, e s) (e s', x)) •
        (((X.bendWireDatum E false).rightMul ((X.bendWireDatum E false).prod c (y x))).map X.L.complexEmbedding *
          rightMulM (show Matrix (X.bendWireDatum E false).Reg
          ((X.bendWireDatum E false).Reg × (X.bendWireDatum E false).Reg) ℂ from Cd.compMul R'.ι)
          (((X.bendWireDatum E false).slotAction g).map X.L.complexEmbedding *ᵥ
            fun r => ((FrameChain.frameChainOf S.outer N.G N.mixed Cd O R').K * Fine.pairPinCol O.res (e s')) r ())) :=
  RecordDatum.pinsCross_carried_of_line R'.toSlotFrame.mul_assoc
    (fun i a b => X.emb_mul_eq i a b) hc y
    (cellJ_imagesPass N R' X E t x₀ y hy)
    (fun s => ((X.bendWireDatum E false).slotAction g).map X.L.complexEmbedding *ᵥ
      fun r' => ((FrameChain.frameChainOf S.outer N.G N.mixed Cd O R').K * Fine.pairPinCol O.res (e s)) r' ())
    (fun s z x s' => star (S.outer.framePassage (N.newCodeCarrier t) (Fine.lastTwo O.sort) (z, e s) (e s', x)))
    (fun s z x u => cellJ_pins_carried_line N R' O X E hP t e g s z x u) s z

end RNatCell

end SymPlGH.Evaluation.Odd.Record
