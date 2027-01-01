module

public import SymPlGH.Evaluation.Odd.Record.Opened.OpenedPlacement
public import SymPlGH.Evaluation.Odd.Record.R.RNatCell
public import SymPlGH.Evaluation.Odd.Record.OneSlotModel
public import SymPlGH.Evaluation.Odd.Record.CarriedFibreScalar
public import SymPlGH.Evaluation.Odd.Record.PlaceTraceCounit
public import SymPlGH.Evaluation.Odd.Codes.FrobOpenedPlaces
public import SymPlGH.Evaluation.Odd.Record.Notation

/-!
# Ranked readers of the comparison codes at the places of the frame (Lemma 15.17)

Lemma 15.17 (the COPY coordinates of the bundles by the symmetric functor of Lemma 13.28),
Lemmas 15.16 and 15.17 (the readers of the fused letters: the projections of the points of
the opened `J`), Lemma 15.17 (the rank `d_B` of a point of `J`), Lemmas 13.19 and 13.28 (the coordinate rule, opened
points).

A comparison code `J` acts on the pair word `Y = Wᵛ ⊗ W` of its fused letter by an action `ρ : Y ← J ⊗ Y`, read in
the coordinates of the code; it need not be commutative there. Its points are the places `x` of its sort in the regular
frame of coordinates `Cd` of the family of new codes, at a resolution `R` of the frame, and act on the opened strand
`Fin k × Y` by the opened projections `Θ_x = ∑_h (z_h x)ᴴ ⊗ ρ_h` (`FrameResolution.openedProj`), with `z` the slot
readers of the resolution and `ρ_h` the action of the coordinate `h` of the code. The action is a natural dagger
action of the code by its slices (`FrobCode.PlaceAction`), so the `Θ_x` are orthogonal self-adjoint projections summing
to the identity; the coaction of its adjoint slices is an actual map from the pin chart of the pair to the range chart
of the code and the pin chart (`OpenedCompReaders`). Ranked readers add weights `live` of the unit read
by the action (the unit itself, or its part at the live rows of a code that acts only at a corner) and the trace
`d conj tr Z_x` of each `Θ_x`, `Z_x = ∑_h live_h z_h x` the weights read at the place (a place of a code acting at a
corner reads only part of the unit, as the slots of the regular frame carry every point of the code), the same for the
fibres carried through a passage of the places through the opened strand, positions of the places at centre points and
the copies of the centre points on the letters of the pair
(`OpenedRankedReaders`); `OpenedRankedReadersAct` adds that the action of every coordinate of `J` is through the legs
of the pair (Section 15).

* `OpenedCompReaders.trace_Θ_of_counit`: the rank `k d` of a place from the counit form of the action;
* `OpenedCompReaders.toRanked`: ranked readers from the counit form and a passage scalar on the places;
* `OpenedRankedReaders.card_mul_rank`: `d conj ⟨live, η⟩` is the dimension of the pair word;
  `OpenedRankedReaders.unit_mul_rank`: the squared norm of the unit of `J` times `d` is the dimension of the pair word.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix SymPlGH.TwoSorted SymPlGH.TwoSorted.MarkedRectangularOperator SymPlGH.CopyPartition
  SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Odd.Typed SymPlGH.Evaluation.Odd.Codes
  SymPlGH.Decision.Spaces Word
open scoped Kronecker
open ComplexRecordData (carriedFibre codeBlock trace_carriedFibre_of_scalar)

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair}

open scoped Notation.Lp

/-- **The actions of the comparison codes on the pair words, with their places** (Lemmas 13.19, 15.16 and 15.17):
for each fused letter `j`, an action `ρ j` of the comparison code on the pair word with algebraic entries,
the coaction of its adjoint slices an actual map from the pin chart of the pair to the range chart of the code
and the pin chart (Lemma 15.17: the reader and its adjoint are actual), a natural dagger action by its slices; its
places `x` in the regular frame of the coordinates `Cd`, at a resolution `R`, act on the opened strand by
`Θ_x = ∑_h (z_h x)ᴴ ⊗ ρ_h` (`OpenedCompReaders.Θ`). -/
structure OpenedCompReaders (Dt : RNatSort → OpenedCode S) (L : CrossLaws Dt) {Cd : (openedNewCodes Dt L).family.Coords}
    {k : ℕ} (R : Cd.FrameResolution k) where
  /-- The action of the comparison code on the pair word. -/
  ρ : ∀ j, Matrix (WordIdx (fun _ : Fin (Charged.dLetters period) => q) (chargedPair period j))
    ((Dt (RNatSort.comp j)).code.H × WordIdx (fun _ : Fin (Charged.dLetters period) => q) (chargedPair period j)) ℂ
  algebraic : ∀ j u v, IsAlgebraic ℚ (ρ j u v)
  /-- The coaction of the adjoint slices is actual. -/
  actualAdj : ∀ j, (fun (cy : (Dt (RNatSort.comp j)).code.H × WordIdx (fun _ : Fin (Charged.dLetters period) => q)
      (chargedPair period j)) y => (placeSlice (ρ j) cy.1)ᴴ cy.2 y) ∈ (Lp).currentCodeMapBank
    (shores (chargeWord (Lp) period (localPalette_leftOrder_dvd D period) (localPalette_rightOrder_dvd D period)
      (chargedPair period j)))
    (Fin.append (shores (openedKeptWord D period (Dt (RNatSort.comp j)).word)) (shores (chargeWord (Lp) period
      (localPalette_leftOrder_dvd D period) (localPalette_rightOrder_dvd D period) (chargedPair period j))))
    (currents (chargeWord (Lp) period (localPalette_leftOrder_dvd D period) (localPalette_rightOrder_dvd D period)
      (chargedPair period j)))
    (Fin.append (currents (openedKeptWord D period (Dt (RNatSort.comp j)).word)) (currents (chargeWord (Lp) period
      (localPalette_leftOrder_dvd D period) (localPalette_rightOrder_dvd D period) (chargedPair period j))))
    (pairPinChart D period j)
    (orderedProductChart (openedKeptChart S (Dt (RNatSort.comp j)).word * (Dt (RNatSort.comp j)).emb)
      (pairPinChart D period j))
  /-- The action is a natural dagger action of the code by its slices. -/
  hρ : ∀ j, ((openedNewCodes Dt L).family.code (Sum.inr (RNatSort.comp j))).PlaceAction (ρ j)

/-- **Ranked readers at the places of the frame, with positions** (Lemma 15.17): the projections `Θ_x`
of the places have trace `d conj tr Z_x`, `Z_x = ∑_h live_h z_h x` the weights `live` of the unit read at the place,
and so have the fibres carried through the passage `cpass j` of the places through the opened strand; each place
has a position at a centre point `Zc` on the first and on the second letter of the pair, and the copies of the centre
points on one letter cut the projection of a place to itself at its position and to zero elsewhere. -/
structure OpenedRankedReaders (Dt : RNatSort → OpenedCode S) (L : CrossLaws Dt)
    {Cd : (openedNewCodes Dt L).family.Coords} {k : ℕ} (R : Cd.FrameResolution k)
    (cpass : ∀ j, Matrix ((Fin k × WordIdx (fun _ : Fin (Charged.dLetters period) => q) (chargedPair period j)) ×
      Cd.X (Sum.inr (RNatSort.comp j))) (Cd.X (Sum.inr (RNatSort.comp j)) ×
        (Fin k × WordIdx (fun _ : Fin (Charged.dLetters period) => q) (chargedPair period j))) ℂ)
    (Zc : Type) [Fintype Zc] [DecidableEq Zc] (d : ℕ) extends OpenedCompReaders Dt L R where
  /-- The weights of the unit read by the action (the unit at the live rows of the code). -/
  live : ∀ j, ((openedNewCodes Dt L).family.code (Sum.inr (RNatSort.comp j))).H → ℂ
  /-- The projection of a place has trace `d` times the conjugate trace of the weights read at the place,
  `Z_x = ∑_h live_h z_h x`. -/
  rankL : ∀ j x, (R.openedProj (Sum.inr (RNatSort.comp j)) (ρ j) x).trace =
    d * star (∑ h, live j h * (R.z (Sum.inr (RNatSort.comp j)) h x).trace)
  /-- The carried fibre of a place has the same trace. -/
  rankR : ∀ j x, (carriedFibre (cpass j) (R.openedProj (Sum.inr (RNatSort.comp j)) (ρ j)) x).trace =
    d * star (∑ h, live j h * (R.z (Sum.inr (RNatSort.comp j)) h x).trace)
  /-- The position of a place at the first letter of the pair. -/
  posL : ∀ j, Cd.X (Sum.inr (RNatSort.comp j)) → Zc
  /-- The position of a place at the second letter of the pair. -/
  posR : ∀ j, Cd.X (Sum.inr (RNatSort.comp j)) → Zc
  /-- The copies of the centre points on the first letter. -/
  copyL : Zc → Matrix (Fin q) (Fin q) ℂ
  /-- The copies of the centre points on the second letter. -/
  copyR : Zc → Matrix (Fin q) (Fin q) ℂ
  hdiagL : ∀ j x c, ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ (copyL c ⊗ₖ (1 : Matrix (Fin q × Unit) (Fin q × Unit) ℂ))) *
    R.openedProj (Sum.inr (RNatSort.comp j)) (ρ j) x =
      if c = posL j x then R.openedProj (Sum.inr (RNatSort.comp j)) (ρ j) x else 0
  hdiagR : ∀ j x c, ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ ((1 : Matrix (Fin q) (Fin q) ℂ) ⊗ₖ
    (copyR c ⊗ₖ (1 : Matrix Unit Unit ℂ)))) * R.openedProj (Sum.inr (RNatSort.comp j)) (ρ j) x =
      if c = posR j x then R.openedProj (Sum.inr (RNatSort.comp j)) (ρ j) x else 0

/-- **Ranked readers at the places of the frame whose coordinates act through the legs of the pair** (Lemma 15.17): at
every coordinate `h` of `J` a field element `κ` and, at every outer pin `p`, a vector
`c_p` fixed by the reading `lam p` of the loop projection, the action `ρ_h` being `∑_p ∑_v c_p(v) G(p, κ, v)` (at one
pin the unit acts as the projection of the pin; the sum over the pins is the identity). -/
structure OpenedRankedReadersAct {I : Type} [Fintype I] (lam : oneSlotPt S → I → I → ℂ)
    (G : oneSlotPt S → D.presentation.field.K → I → Matrix (Fin q × (Fin q × Unit)) (Fin q × (Fin q × Unit)) ℂ)
    (Dt : RNatSort → OpenedCode S) (L : CrossLaws Dt) {Cd : (openedNewCodes Dt L).family.Coords} {k : ℕ}
    (R : Cd.FrameResolution k)
    (cpass : ∀ j, Matrix ((Fin k × WordIdx (fun _ : Fin (Charged.dLetters period) => q) (chargedPair period j)) ×
      Cd.X (Sum.inr (RNatSort.comp j))) (Cd.X (Sum.inr (RNatSort.comp j)) ×
        (Fin k × WordIdx (fun _ : Fin (Charged.dLetters period) => q) (chargedPair period j))) ℂ)
    (Zc : Type) [Fintype Zc] [DecidableEq Zc] (d : ℕ) extends OpenedRankedReaders Dt L R cpass Zc d where
  /-- The coordinates of `J` act on the pair from its exterior through legs in the range of the loop projection. -/
  act : ∀ j h, ∃ (κ : D.presentation.field.K) (c : oneSlotPt S → I → ℂ),
    (∀ p v, ∑ v', lam p v v' * c p v' = c p v) ∧
      placeSlice (ρ j) h = ∑ p, ∑ v, c p v • G p κ v

variable {Dt : RNatSort → OpenedCode S} {L : CrossLaws Dt} {Cd : (openedNewCodes Dt L).family.Coords} {k : ℕ}
  {R : Cd.FrameResolution k}

/-- **The opened projection of a place of `J`** (Lemmas 13.19 and 15.17): `Θ_x = ∑_h (z_h x)ᴴ ⊗ ρ_h`. -/
abbrev OpenedCompReaders.Θ (J : OpenedCompReaders Dt L R) (j : Fin 2) (x : Cd.X (Sum.inr (RNatSort.comp j))) :
    Matrix (Fin k × WordIdx (fun _ : Fin (Charged.dLetters period) => q) (chargedPair period j))
      (Fin k × WordIdx (fun _ : Fin (Charged.dLetters period) => q) (chargedPair period j)) ℂ :=
  R.openedProj (Sum.inr (RNatSort.comp j)) (J.ρ j) x

/-- **The unit read at a place has the trace of the opened strand**: `∑_h η_h tr z_h x = k`. -/
theorem trace_unit_read_z {σ : Type} [Fintype σ] [DecidableEq σ] {F : FrobCodeFamily σ} {C : F.Coords} {k : ℕ}
    (R : C.FrameResolution k) (s : σ) (x : C.X s) :
    ∑ h, (F.code s).η h () * (R.z s h x).trace = k := by
  have e := congrArg Matrix.trace (R.sum_unit_smul_z s x)
  rw [Matrix.trace_sum, Matrix.trace_one, Fintype.card_fin] at e
  rw [← e]
  exact Finset.sum_congr rfl fun h _ => by rw [Matrix.trace_smul, smul_eq_mul]

/-- **The rank of the carried fibres from a passage scalar on the places** (Lemma 15.17): when the passage
of the places through the opened strand is `B_(x'x) = t_(x'x) I` with blocks summing to the identity over the input
place (the places pass the pair literally at the opening by `R`), the carried fibres have the trace `k d` of the
projections of the places. -/
theorem OpenedCompReaders.rankR_of_scalar (J : OpenedCompReaders Dt L R) (d : ℕ)
    (cpass : ∀ j, Matrix ((Fin k × WordIdx (fun _ : Fin (Charged.dLetters period) => q) (chargedPair period j)) ×
      Cd.X (Sum.inr (RNatSort.comp j))) (Cd.X (Sum.inr (RNatSort.comp j)) ×
        (Fin k × WordIdx (fun _ : Fin (Charged.dLetters period) => q) (chargedPair period j))) ℂ)
    (hrankL : ∀ j x, (R.openedProj (Sum.inr (RNatSort.comp j)) (J.ρ j) x).trace = k * d)
    (t : ∀ j, Cd.X (Sum.inr (RNatSort.comp j)) → Cd.X (Sum.inr (RNatSort.comp j)) → ℂ)
    (hsc : ∀ j x' x, codeBlock (cpass j) x' x = t j x' x • (1 : Matrix _ _ ℂ))
    (hrow : ∀ j x', ∑ x, codeBlock (cpass j) x' x = 1) (j : Fin 2) (x : Cd.X (Sum.inr (RNatSort.comp j))) :
    (carriedFibre (cpass j) (R.openedProj (Sum.inr (RNatSort.comp j)) (J.ρ j)) x).trace = k * d :=
  trace_carriedFibre_of_scalar _ (t j) (hsc j) (hrow j) _ _ (hrankL j) x

/-- **The rank of a place from the counit form of the action** (Lemma 15.17): if every slice of the action has the
trace `tr ρ_h = d conj(η_h)` of the counit (the adjoint of the unit `η` of `J`), every opened projection of a place has
trace `k d`, the slot readers reading the unit as the identity (`FrameResolution.sum_unit_smul_z`). -/
theorem OpenedCompReaders.trace_Θ_of_counit (J : OpenedCompReaders Dt L R) (d : ℕ)
    (htr : ∀ j h, (placeSlice (J.ρ j) h).trace =
      d * star (((openedNewCodes Dt L).family.code (Sum.inr (RNatSort.comp j))).η h ()))
    (j : Fin 2) (x : Cd.X (Sum.inr (RNatSort.comp j))) :
    (R.openedProj (Sum.inr (RNatSort.comp j)) (J.ρ j) x).trace = k * d := by
  have e := trace_placeProj_of_unit (fun h => R.z (Sum.inr (RNatSort.comp j)) h x) (placeSlice (J.ρ j)) (d : ℂ)
    (fun h => ((openedNewCodes Dt L).family.code (Sum.inr (RNatSort.comp j))).η h ()) (htr j)
    (R.sum_unit_smul_z (Sum.inr (RNatSort.comp j)) x)
  rw [Fintype.card_fin] at e
  rw [mul_comm]
  exact e

/-- **Ranked readers from the counit form of the action** (Lemma 15.17): if every slice of the action has
the trace of the counit times `d` and the passage of the places through the opened strand is scalar on the places with
blocks summing to the identity over the input place, the readers are ranked of rank `d`, with given positions and
copies of the centre points. -/
def OpenedCompReaders.toRanked (J : OpenedCompReaders Dt L R)
    (cpass : ∀ j, Matrix ((Fin k × WordIdx (fun _ : Fin (Charged.dLetters period) => q) (chargedPair period j)) ×
      Cd.X (Sum.inr (RNatSort.comp j))) (Cd.X (Sum.inr (RNatSort.comp j)) ×
        (Fin k × WordIdx (fun _ : Fin (Charged.dLetters period) => q) (chargedPair period j))) ℂ)
    {Zc : Type} [Fintype Zc] [DecidableEq Zc] (d : ℕ)
    (htr : ∀ j h, (placeSlice (J.ρ j) h).trace =
      d * star (((openedNewCodes Dt L).family.code (Sum.inr (RNatSort.comp j))).η h ()))
    (t : ∀ j, Cd.X (Sum.inr (RNatSort.comp j)) → Cd.X (Sum.inr (RNatSort.comp j)) → ℂ)
    (hsc : ∀ j x' x, codeBlock (cpass j) x' x = t j x' x • (1 : Matrix _ _ ℂ))
    (hrow : ∀ j x', ∑ x, codeBlock (cpass j) x' x = 1)
    (posL posR : ∀ j, Cd.X (Sum.inr (RNatSort.comp j)) → Zc) (copyL copyR : Zc → Matrix (Fin q) (Fin q) ℂ)
    (hdiagL : ∀ j x c, ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ (copyL c ⊗ₖ (1 : Matrix (Fin q × Unit) (Fin q × Unit) ℂ))) *
      R.openedProj (Sum.inr (RNatSort.comp j)) (J.ρ j) x =
        if c = posL j x then R.openedProj (Sum.inr (RNatSort.comp j)) (J.ρ j) x else 0)
    (hdiagR : ∀ j x c, ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ ((1 : Matrix (Fin q) (Fin q) ℂ) ⊗ₖ
      (copyR c ⊗ₖ (1 : Matrix Unit Unit ℂ)))) * R.openedProj (Sum.inr (RNatSort.comp j)) (J.ρ j) x =
        if c = posR j x then R.openedProj (Sum.inr (RNatSort.comp j)) (J.ρ j) x else 0) :
    OpenedRankedReaders Dt L R cpass Zc d where
  toOpenedCompReaders := J
  live j h := ((openedNewCodes Dt L).family.code (Sum.inr (RNatSort.comp j))).η h ()
  rankL j x := by rw [J.trace_Θ_of_counit d htr j x, trace_unit_read_z, Complex.star_def, Complex.conj_natCast,
    mul_comm]
  rankR j x := by rw [J.rankR_of_scalar d cpass (J.trace_Θ_of_counit d htr) t hsc hrow j x, trace_unit_read_z,
    Complex.star_def, Complex.conj_natCast, mul_comm]
  posL := posL
  posR := posR
  copyL := copyL
  copyR := copyR
  hdiagL := hdiagL
  hdiagR := hdiagR

section Count

variable {cpass : ∀ j, Matrix ((Fin k × WordIdx (fun _ : Fin (Charged.dLetters period) => q) (chargedPair period j)) ×
      Cd.X (Sum.inr (RNatSort.comp j))) (Cd.X (Sum.inr (RNatSort.comp j)) ×
        (Fin k × WordIdx (fun _ : Fin (Charged.dLetters period) => q) (chargedPair period j))) ℂ}
  {Zc : Type} [Fintype Zc] [DecidableEq Zc] {d : ℕ}

end Count

end SymPlGH.Evaluation.Odd.Record
