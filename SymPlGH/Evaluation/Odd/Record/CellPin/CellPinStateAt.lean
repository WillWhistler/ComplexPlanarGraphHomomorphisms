module

public import SymPlGH.Evaluation.Odd.Record.CellPin.CellPinCopyProj
public import SymPlGH.Evaluation.Odd.Record.CellCopy.CellCopyPinState
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation
public import SymPlGH.Evaluation.Odd.Record.CellCopy.Notation

/-!
# The cut caps of the pins on the word of the pins of `U` (Lemma 15.17)

Lemma 15.17.

* `pinWordList_eq_pinList`, `copyPinWord_eq`: the carried word `(W Wᵛ)^n` of a list of `p` position pairs is the
  carried word of `pinList p`;
* `pinStateAt`, `pinStateAt_transparent`: **the cut caps `copyPinState` read on the word of the pins of `U`**, passed
  literally by the strand of each vacuum lift.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency.types false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces.Pair
  SymPlGH.Evaluation.Odd.Detectors SymPlGH.Evaluation.Odd.Codes SymPlGH.OrderedCoordinateMatrix
open scoped Kronecker

namespace RNatCell


variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)

open scoped Notation.YB Notation.PcY Notation.FExtY Notation.FSidesY Notation.FUnitY Notation.FVacY Notation.FRngY
  Notation.FAlphY Notation.FObjY Notation.FFixY Notation.FHutY Notation.FLawY Notation.FFamY Notation.FEWY Notation.FBWY
  Notation.FJCY Notation.FWAY Notation.FBaseY Notation.FCTY Notation.FYw Notation.FXl Notation.FId Notation.LObjY
  Notation.AlphY Notation.CTY Notation.ExtCY_2 Notation.RngY Notation.WAY Notation.CBaseY Notation.LiftsY_2
  Notation.URealY_2 Notation.FixY_2 Notation.HutY_2 Notation.StrandY_2 Notation.bw Notation.EActY Notation.VacY
  Notation.Xc Notation.Wv Notation.GW Notation.PPY

/-- The letters of the cut caps of `n` cuts are `pinList n`. -/
theorem pinWordList_eq_pinList {𝒞 : Type*} [Category 𝒞] [MonoidalCategory 𝒞] :
    ∀ zs : List (𝟙_ 𝒞 ⟶ 𝟙_ 𝒞), ChainData.pinWordList zs = pinList zs.length
  | [] => rfl
  | _ :: zs => congrArg (fun l => false :: true :: l) (pinWordList_eq_pinList zs)

/-- **A state passed literally by a cut strand up to its cut, carried along an equality of words.** -/
theorem cutStrand_state_cast (Z : Detectors.Alpha.AWords (FObjY))
    (p : ∀ U : Detectors.Alpha.AWords (FObjY), Z ⊗ U ⟶ U ⊗ Z) (ec : Z ⟶ Z) {U U' : Detectors.Alpha.AWords (FObjY)}
    (e : U = U') (s : 𝟙_ (Detectors.Alpha.AWords (FObjY)) ⟶ U)
    (hs : (ρ_ Z).inv ≫ (Z ◁ s) ≫ p U = (λ_ Z).inv ≫ (s ▷ Z) ≫ (U ◁ ec)) :
    (ρ_ Z).inv ≫ (Z ◁ (s ≫ eqToHom e)) ≫ p U' = (λ_ Z).inv ≫ ((s ≫ eqToHom e) ▷ Z) ≫ (U' ◁ ec) := by
  subst e
  simp only [eqToHom_refl, Category.comp_id]
  exact hs

/-- A state passed literally by the strand stays so along an equality of words. -/
theorem strand_state_cast (x : Bool) {U U' : Detectors.Alpha.AWords (FObjY)} (e : U = U')
    (s : 𝟙_ (Detectors.Alpha.AWords (FObjY)) ⟶ U)
    (hs : (ρ_ (copyLiftLetter Y x)).inv ≫ (copyLiftLetter Y x ◁ s) ≫ copyStrandPassF Y x U =
      (λ_ (copyLiftLetter Y x)).inv ≫ (s ▷ copyLiftLetter Y x)) :
    (ρ_ (copyLiftLetter Y x)).inv ≫ (copyLiftLetter Y x ◁ (s ≫ eqToHom e)) ≫ copyStrandPassF Y x U' =
      (λ_ (copyLiftLetter Y x)).inv ≫ ((s ≫ eqToHom e) ▷ copyLiftLetter Y x) := by
  subst e
  simp only [eqToHom_refl, Category.comp_id]
  exact hs

/-- **The carried word `(W Wᵛ)^n` of `p` position pairs is the carried word of `pinList p`.** -/
theorem copyPinWord_eq (cs : List PPY) {p : ℕ} (h : cs.length = p) :
    copyPinWord Y cs = cellWordAtPair Y.M Y.O (cellPair₀ Y) (wireListWord Y (pinList p)) :=
  congrArg (fun l => cellWordAtPair Y.M Y.O (cellPair₀ Y) (wireListWord Y l))
    ((pinWordList_eq_pinList _).trans (congrArg pinList ((List.length_map _).trans h)))

/-- **The cut caps of the pins at the position pairs `cs` on the word of the pins of `U`.** -/
def pinStateAt (cs : List PPY) {p : ℕ} (h : cs.length = p) :
    𝟙_ (Detectors.Alpha.AWords (FObjY)) ⟶ cellWordAtPair Y.M Y.O (cellPair₀ Y) (wireListWord Y (pinList p)) :=
  copyPinState Y cs ≫ eqToHom (copyPinWord_eq Y cs h)

/-- **The cut caps of the pins on the word of the pins are passed literally by a cut strand up to its cut**, when
the cut caps of every list of pairs are. -/
theorem strandPinStateAt_transparent (Z : Detectors.Alpha.AWords (FObjY))
    (p : ∀ U : Detectors.Alpha.AWords (FObjY), Z ⊗ U ⟶ U ⊗ Z) (ec : Z ⟶ Z)
    (hpin : ∀ cs : List PPY, (ρ_ Z).inv ≫ (Z ◁ copyPinState Y cs) ≫ p (copyPinWord Y cs) =
      (λ_ Z).inv ≫ (copyPinState Y cs ▷ Z) ≫ (copyPinWord Y cs ◁ ec))
    (cs : List PPY) {pn : ℕ} (h : cs.length = pn) :
    (ρ_ Z).inv ≫ (Z ◁ pinStateAt Y cs h) ≫ p (cellWordAtPair Y.M Y.O (cellPair₀ Y) (wireListWord Y (pinList pn))) =
      (λ_ Z).inv ≫ (pinStateAt Y cs h ▷ Z) ≫
        (copyWordAt Y (cellPair₀ Y) (wireListWord Y (pinList pn)) ◁ ec) :=
  cutStrand_state_cast Y Z p ec (copyPinWord_eq Y cs h) (copyPinState Y cs) (hpin cs)

/-- **The strand of each vacuum lift passes the cut caps on the word of the pins of `U` literally.** -/
theorem pinStateAt_transparent (x : Bool) (cs : List PPY) {p : ℕ} (h : cs.length = p) :
    (ρ_ (copyLiftLetter Y x)).inv ≫ (copyLiftLetter Y x ◁ pinStateAt Y cs h) ≫
        copyStrandPassF Y x (cellWordAtPair Y.M Y.O (cellPair₀ Y) (wireListWord Y (pinList p))) =
      (λ_ (copyLiftLetter Y x)).inv ≫ (pinStateAt Y cs h ▷ copyLiftLetter Y x) :=
  strand_state_cast Y x (copyPinWord_eq Y cs h) (copyPinState Y cs) (copyPinState_transparent Y x cs)

end RNatCell

end SymPlGH.Evaluation.Odd.Record
