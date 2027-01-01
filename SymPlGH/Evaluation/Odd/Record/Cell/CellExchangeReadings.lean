module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellOnePairReadAt
public import SymPlGH.Evaluation.Odd.Fine.ExchangeReadings
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# The reading with the exchanges erased at the cell (Section 15)

Lemma 15.16 (with the exchanges erased the expression is read at the coincident position: the
one-position calculation) and Lemma 15.17 (the base change: the realisation of a lift at the
pair of slots of the cell is `F_B(U X)`).

At the cell of a support pair (`RNatCell`), the full member of a map of words over the alphabet of the cell is the
opening by the slots before the last two of its reading at the cell, `cellFullMember Y g = 1_B ⊗ (reading of g)`. On
the actual maps it takes composites to products (`cellFullMember_comp`), so an equation `f₁ ≫ f₂ = g₁ ≫ g₂` of actual
maps gives `FM f₂ · FM f₁ − FM g₂ · FM g₁ = 0` on all tuples (`cellFullMember_sub_eq_zero`), and its regular reading
vanishes. On the words of the letters `W`, `Wᵛ` (`RNatCell.onePairRead`) this is the reading `G₁₂` of the
reflection through two exchanges for a square `(U ◁ h) ≫ x′ = x ≫ (h ▷ U)` of actual maps
(`cellWire_erasedReading_eq_zero`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency.types false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed
  SymPlGH.Evaluation.Odd.Detectors
open scoped Kronecker

namespace RNatCell

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)

open scoped Notation.YB Notation.LObjY Notation.EActY Notation.CBaseY Notation.CRY

/-- **The full member at the cell of a map of words over the alphabet of the cell** (Lemma 15.17 of the base
change: `F_B(U X)`): the opening by the slots before the last two of its reading at the cell. -/
def cellFullMember {U W : Detectors.Alpha.AWords (LObjY)} (g : U ⟶ W) :=
  Fine.lastPairOpen Y.O.sort ((CRY) g)

/-- **The full member at the cell takes composites of actual maps to products.** -/
theorem cellFullMember_comp {U V W : Detectors.Alpha.AWords (LObjY)} {f : U ⟶ V} {g : V ⟶ W}
    (hf : f.hom ∈ (EActY).actual) (hg : g.hom ∈ (EActY).actual) :
    cellFullMember Y (f ≫ g) = cellFullMember Y g * cellFullMember Y f := by
  have h := cellLastRead_comp Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
    (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
    (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
    (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.d Y.lastSlotL
    Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw (by rw [Matrix.conjTranspose_one, Matrix.mul_one]) hf hg
  exact (congrArg (Fine.lastPairOpen Y.O.sort) h).trans (Fine.lastPairOpen_mul _ _ _)

/-- **An equation of composites of actual maps holds between the products of their full members** on all tuples. -/
theorem cellFullMember_sub_eq_zero {U V V' W : Detectors.Alpha.AWords (LObjY)} {f₁ : U ⟶ V} {f₂ : V ⟶ W}
    {g₁ : U ⟶ V'} {g₂ : V' ⟶ W} (hf₁ : f₁.hom ∈ (EActY).actual) (hf₂ : f₂.hom ∈ (EActY).actual)
    (hg₁ : g₁.hom ∈ (EActY).actual) (hg₂ : g₂.hom ∈ (EActY).actual) (h : f₁ ≫ f₂ = g₁ ≫ g₂) :
    cellFullMember Y f₂ * cellFullMember Y f₁ - cellFullMember Y g₂ * cellFullMember Y g₁ = 0 := by
  rw [sub_eq_zero]
  exact (cellFullMember_comp Y hf₁ hf₂).symm.trans ((congrArg (cellFullMember Y) h).trans
    (cellFullMember_comp Y hg₁ hg₂))

/-- **The reading with both exchanges erased** (`G₁₂` of the reflection through two exchanges, Lemma 15.16): for a
square `(U ◁ h) ≫ x′ = x ≫ (h ▷ U)` of actual maps of the words of the letters `W`, `Wᵛ`, the expression
`FM(x′) · FM(U ◁ h) − FM(h ▷ U) · FM(x)` vanishes on all tuples, hence so does its regular reading. -/
theorem cellWire_erasedReading_eq_zero {A B B' E : (onePairRead Y).𝒜} {k₁ : A ⟶ B} {x₂ : B ⟶ E} {x : A ⟶ B'}
    {k₂ : B' ⟶ E} (h₁ : (onePairRead Y).act k₁) (hx₂ : (onePairRead Y).act x₂) (hx : (onePairRead Y).act x)
    (h₂ : (onePairRead Y).act k₂) (sq : k₁ ≫ x₂ = x ≫ k₂) :
    cellFullMember Y x₂.hom * cellFullMember Y k₁.hom - cellFullMember Y k₂.hom * cellFullMember Y x.hom = 0 :=
  cellFullMember_sub_eq_zero Y h₁ hx₂ hx h₂ (congrArg (fun φ => φ.hom) sq)

end RNatCell

end SymPlGH.Evaluation.Odd.Record
