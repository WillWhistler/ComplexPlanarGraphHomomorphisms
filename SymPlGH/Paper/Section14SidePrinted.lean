module

public import SymPlGH.Paper.Section14SideFamily
public import SymPlGH.Paper.Section14WireSystemPassages
public import SymPlGH.Paper.Section14StepsSideAlgebraChannel
public import SymPlGH.Paper.Section14StepsTransportSystem
public import SymPlGH.Paper.Section14StepsClassChannelDatum

/-!
# The algebra of a side at the datum, with its numbering (Lemmas 14.30, 14.31)

At the datum, `𝒜` is the algebra of the side (Theorem 13.6, `IsAlgebraOfSide`) and `𝕄` a displacement wire of it
(`IsDisplacementWire`). The colour passes `𝕄` by its own passage, a realisable magic unitary
(`passM_realisableC`), so `𝕄` with this passage is a wire the colour passes; by
Corollary 13.8(a) `T^𝕄` keeps `𝒜 ⊗ 𝕄` (`restrictedPassage_spec`). For `𝕄 = 𝒜` this is the self-passage `S`, and
`𝒜` is closed under conjugation (Lemma 14.17). So `𝒜` with `S` is a family of label wires, and every
displacement wire is a carrier of it, with the passages the restrictions (the paragraphs `The passages of 𝒜_s through the factors'
and `Self-passages').

* `sideLaws_datum`, `wireLaws_datum`: the laws at the datum.
* `printedFamily`, `printedCarrier`: the family of `𝒜` with its self-passage, and a displacement wire as a carrier.
* `lemma_14_30_printed`, `lemma_14_31_printed`: **Lemmas 14.30 and 14.31** at the algebra of the side.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.StepsSidePrinted

open Matrix SymPlGH.CopyPartition SymPlGH.TwoSorted MarkedRectangularOperator SymPlGH.Evaluation.Frames
  SymPlGH.Paper.StepsDisplacement SymPlGH.Paper.StepsFiveWire SymPlGH.Paper.StepsBothLegs
  SymPlGH.Paper.StepsDisplacementFrame SymPlGH.Paper.StepsTransport SymPlGH.Paper.StepsLabelsPassSide
  SymPlGH.Paper.StepsFromRight SymPlGH.Paper.StepsDecompositions SymPlGH.Paper.StepsBothLegsPrinted
  SymPlGH.Paper.StepsSideFamily SymPlGH.Paper.StepsChannelWire
open scoped Kronecker

variable {q : ℕ} {P : Presentation q q} {R : ResiduePalette P} (D : FramedProductData P R)
variable {side : Bool} {colour : Fin q ↪ Fin q ⊕ Fin q}
  (c : CheckerboardEncoderControl D.residuePalette side colour D.presentation.field.complexEmbedding)

variable {r d : ℕ} [NeZero r] {A : SideAlgebra (Fin q) r d}

variable (entryPeriod : ℕ) (positive : 0 < entryPeriod)
  (periodic : ∀ x y, D.presentation.block x y ^ entryPeriod = 1)
  (conjugation : ∃ conj : P.field.K →+* P.field.K,
    ∀ z, P.field.complexEmbedding (conj z) = star (P.field.complexEmbedding z))
  (finite : FiniteAt D (neutralChannelWord side))

include positive periodic conjugation finite

/-- The algebra of the side is closed under conjugation and its family `E` is a channel. -/
theorem algebra_conj_channel [Nonempty (Fin q)] (hA : IsAlgebraOfSide D c A) :
    IsChannel D (controlWire D c) A.E ∧ ∀ g, ∃ h, (A.E g).map star = A.E h := by
  obtain ⟨E, hE, least, Dm, one, e, hAE⟩ := hA
  exact ⟨isChannel_sideE_of_atoms D c finite A hE Dm one e hAE,
    (isSideAlgebra_of_atoms D c entryPeriod positive periodic finite A hE least Dm one e hAE).2⟩

/-- **The projection onto a displacement wire of the algebra of the side is realisable.** -/
theorem dispProj_datum [Nonempty (Fin q)] (hA : IsAlgebraOfSide D c A) {M : DisplacementWire A}
    (hM : IsDisplacementWire D (controlWire D c) M) : RealisableOnMatrices (controlWire D c) (dispProj M) := by
  obtain ⟨hch, hconj⟩ := algebra_conj_channel D c entryPeriod positive periodic conjugation finite hA
  exact dispProj_realisable_of_isDisplacementWire entryPeriod positive periodic (controlWire_dualWord D c)
    (controlWire_dualChart D c) (StepsClassChannelDatum.controlWire_chart_mapStar D c) hch hconj hM

/-- **A displacement wire is passed by `𝒜` by the restriction of `T^𝕄`** (Corollary 13.8(a)). -/
theorem wireLaws_datum [Nonempty (Fin q)] (hA : IsAlgebraOfSide D c A) {M : DisplacementWire A}
    (hM : IsDisplacementWire D (controlWire D c) M) : WireLaws A (StepsFromRight.passM M) := by
  have proj := dispProj_datum D c entryPeriod positive periodic conjugation finite hA hM
  obtain ⟨G, s, hs, t⟩ := (dispFrameC (controlWire D c) M proj).unit
  obtain ⟨H, u, hu, w⟩ := StepsSystemBV.passM_realisableC c M proj
  let A₀ : NativePacketCut D.residuePalette D.presentation.field.complexEmbedding (dispFrameC (controlWire D c) M proj).word
      (dispFrameC (controlWire D c) M proj).cur (Fin r) :=
    ⟨(dispFrameC (controlWire D c) M proj).chart, (dispFrameC (controlWire D c) M proj).iso, 1, G, Units.mk0 s hs,
      by simpa only [Matrix.mul_one, Units.val_mk0] using t⟩
  let W : LabelPacketPassage A₀ side (controlWire D c).chart :=
    ⟨StepsFromRight.passM M, StepsOwnColour.passM_blocks M, H, Units.mk0 u hu, by rw [Units.val_mk0]; exact w⟩
  obtain ⟨h1, h2⟩ := restrictedPassage_spec D c hA entryPeriod positive periodic conjugation finite W
  exact ⟨StepsOwnColour.passM_blocks M, h1, h2⟩

/-- **The self-passage of `𝒜`** is the restriction of `T^𝒜`, and `𝒜` is closed under conjugation. -/
theorem sideLaws_datum [Nonempty (Fin q)] (hA : IsAlgebraOfSide D c A) : SideLaws A := by
  obtain ⟨hch, hconj⟩ := algebra_conj_channel D c entryPeriod positive periodic conjugation finite hA
  have W := wireLaws_datum D c entryPeriod positive periodic conjugation finite hA
    (StepsDisplacementWireClass.isDisplacementWire_one hch)
  exact ⟨W.restricts, W.coiso, hconj⟩

/-- **The family of the algebra of the side**: the code `𝒜`, with the labels `Fin r` and the self-passage `S`. -/
def printedFamily [Nonempty (Fin q)] (hA : IsAlgebraOfSide D c A) : CodeFamily Unit :=
  sideFamily A (sideLaws_datum D c entryPeriod positive periodic conjugation finite hA)

/-- **A displacement wire as a carrier of the family**, passed by `𝒜` by the restriction of `T^𝕄`. -/
def printedCarrier [Nonempty (Fin q)] (hA : IsAlgebraOfSide D c A) {M : DisplacementWire A}
    (hM : IsDisplacementWire D (controlWire D c) M) :
    (printedFamily D c entryPeriod positive periodic conjugation finite hA).Carrier (Fin r) :=
  wireCarrier A _ (StepsFromRight.passM M) (wireLaws_datum D c entryPeriod positive periodic conjugation finite hA hM)

theorem printedFamily_cross [Nonempty (Fin q)] (hA : IsAlgebraOfSide D c A) :
    (printedFamily D c entryPeriod positive periodic conjugation finite hA).cross () () =
      restrictedPassage A (StepsFromRight.passM (algWire A)) := rfl

theorem printedCarrier_pass [Nonempty (Fin q)] (hA : IsAlgebraOfSide D c A) {M : DisplacementWire A}
    (hM : IsDisplacementWire D (controlWire D c) M) :
    (printedCarrier D c entryPeriod positive periodic conjugation finite hA hM).pass () =
      restrictedPassage A (StepsFromRight.passM M) := rfl

/-- The self-passage of the family is the restriction (`IsSidePassage`). -/
theorem printed_hA [Nonempty (Fin q)] (hA : IsAlgebraOfSide D c A) :
    IsSidePassage A (printedFamily D c entryPeriod positive periodic conjugation finite hA) () (Equiv.refl (Fin r))
      (sidePassA A (printedFamily D c entryPeriod positive periodic conjugation finite hA) () (Equiv.refl (Fin r)))
      ((printedFamily D c entryPeriod positive periodic conjugation finite hA).cross () ()) :=
  sideFamily_isSidePassage A _

/-- The passage through a displacement wire is the restriction (`IsSidePassage`). -/
theorem printed_hM [Nonempty (Fin q)] (hA : IsAlgebraOfSide D c A) {M : DisplacementWire A}
    (hM : IsDisplacementWire D (controlWire D c) M) :
    IsSidePassage A (printedFamily D c entryPeriod positive periodic conjugation finite hA) () (Equiv.refl (Fin r))
      (StepsFromRight.passM M) ((printedCarrier D c entryPeriod positive periodic conjugation finite hA hM).pass ()) :=
  wireCarrier_isSidePassage A _ _ _


section Printed

open SymPlGH.Paper.StepsNumbering SymPlGH.Paper.StepsNumbers SymPlGH.Paper.StepsSeenRight

variable [Nonempty (Fin q)] (hA : IsAlgebraOfSide D c A) {n : ℕ}

local notation "𝔽" => printedFamily D c entryPeriod positive periodic conjugation finite hA
local notation "ℙ" hM:max => printedCarrier D c entryPeriod positive periodic conjugation finite hA hM

/-- **Lemma 14.30 (numbers)** at the algebra `𝒜` of the side. Let `X_1 ⋯ X_k` be a string of displacement wires
`Ms j` of `𝒜`, with a numbering adjoined to `𝒜` (its `n + 2` labels, its self-passage `S` the restriction of
`T^𝒜`), each `Ms j` a carrier passed by `𝒜` by the restriction of `T^{Ms j}`, and `Θ^{(j)}` formed with the
decomposition of `Ms j` by the multiplication from the left. Then: the formula
`Θ^{(j)}_i (ϱ ⊗ X) = ∑_g ϱ · γ_i(e_g) ⊗ Π_g X`; for each `j < k` the `Θ^{(j)}_i` are projections, pairwise
orthogonal, with sum `1`; those of different indices commute; and `N ⊗ X_1 ⊗ ⋯ ⊗ X_k` is the orthogonal sum,
over the tuples of numbers, of the ranges of `Θ^{(1)}_{i_1} ⋯ Θ^{(k)}_{i_k}`. -/
theorem lemma_14_30_printed (full : r = n + 2) (Ms : ℕ → DisplacementWire A)
    (hMs : ∀ j, IsDisplacementWire D (controlWire D c) (Ms j)) :
    let Ps : ℕ → (𝔽).Carrier (Fin r) := fun j => ℙ (hMs j)
    let Dec : ∀ j, Decomposition 𝔽 () (Ps j) := fun j =>
      leftDecomposition (printed_hM D c entryPeriod positive periodic conjugation finite hA (hMs j))
        (printed_hA D c entryPeriod positive periodic conjugation finite hA)
    (∀ (j : ℕ) (i : Fin (n + 2)), thetaStr 𝔽 () n Ps Dec (j + 1) j i =
      reN 𝔽 () n (∑ g, rightAct 𝔽 () n ((strCarrier 𝔽 Ps j).pass ()) (gam 𝔽 () n i g) ⊗ₖ
        (Matrix.of fun y y' => leftMat 𝔽 () (Equiv.refl (Fin r)) (Ms j) y (g, y')))) ∧
    (∀ k j, j < k →
      (∀ i, (thetaStr 𝔽 () n Ps Dec k j i)ᴴ = thetaStr 𝔽 () n Ps Dec k j i) ∧
      (∀ i i', thetaStr 𝔽 () n Ps Dec k j i * thetaStr 𝔽 () n Ps Dec k j i' =
        if i = i' then thetaStr 𝔽 () n Ps Dec k j i else 0) ∧
      ∑ i, thetaStr 𝔽 () n Ps Dec k j i = (𝔽).regularProjection () n ⊗ₖ (1 : Matrix (Str (Fin r) k) _ ℂ)) ∧
    (∀ k j l, j < l → l < k → ∀ i i', thetaStr 𝔽 () n Ps Dec k j i * thetaStr 𝔽 () n Ps Dec k l i' =
      thetaStr 𝔽 () n Ps Dec k l i' * thetaStr 𝔽 () n Ps Dec k j i) ∧
    (∀ k (t : Fin (k + 1) → Fin (n + 2)), tupleProj 𝔽 () n Ps Dec (k + 1) t =
      (List.ofFn fun j : Fin (k + 1) => thetaStr 𝔽 () n Ps Dec (k + 1) j (t j)).prod) ∧
    (∀ k,
      (∀ t, (tupleProj 𝔽 () n Ps Dec k t)ᴴ = tupleProj 𝔽 () n Ps Dec k t ∧
        tupleProj 𝔽 () n Ps Dec k t * tupleProj 𝔽 () n Ps Dec k t = tupleProj 𝔽 () n Ps Dec k t) ∧
      (∀ t t', t ≠ t' → tupleProj 𝔽 () n Ps Dec k t * tupleProj 𝔽 () n Ps Dec k t' = 0) ∧
      ∑ t, tupleProj 𝔽 () n Ps Dec k t = (𝔽).regularProjection () n ⊗ₖ (1 : Matrix (Str (Fin r) k) _ ℂ)) :=
  lemma_14_30 (F := 𝔽) (s := ()) (ℓ := Equiv.refl (Fin r)) (by rw [show Fintype.card ((𝔽).X ()) = r from Fintype.card_fin r, full]) Ms (fun j => ℙ (hMs j))
    (fun j => printed_hM D c entryPeriod positive periodic conjugation finite hA (hMs j))
    (printed_hA D c entryPeriod positive periodic conjugation finite hA)

/-- **Lemma 14.31 (seen from the right), (14.seenright)**, at the algebra `𝒜` of the side: for a displacement wire
`𝕄` of `𝒜`, with a numbering adjoined to `𝒜`, and every number `i`, `P_𝕄 Θ_i = Θ'_i P_𝕄`, where
`Θ'_i (X ⊗ η) = ∑_g Π'_g X ⊗ γ_i(e_g) η` with the projections `Π'_g` of the multiplication from the right; the
passages are the restrictions of `T^𝒜` and `T^𝕄`. -/
theorem lemma_14_31_printed (full : r = n + 2) {M : DisplacementWire A}
    (hM : IsDisplacementWire D (controlWire D c) M) (i : Fin (n + 2)) :
    numPass 𝔽 () n ((ℙ hM).pass ()) *
        Theta 𝔽 () n (leftDecomposition (printed_hM D c entryPeriod positive periodic conjugation finite hA hM)
          (printed_hA D c entryPeriod positive periodic conjugation finite hA)) i =
      thetaRight 𝔽 () n (fun a => Matrix.of fun y y' => rightMat 𝔽 () (Equiv.refl (Fin r)) y (y', a)) i *
        numPass 𝔽 () n ((ℙ hM).pass ()) :=
  lemma_14_31 (by rw [show Fintype.card ((𝔽).X ()) = r from Fintype.card_fin r, full]) (printed_hM D c entryPeriod positive periodic conjugation finite hA hM)
    (printed_hA D c entryPeriod positive periodic conjugation finite hA) i

end Printed

end SymPlGH.Paper.StepsSidePrinted
