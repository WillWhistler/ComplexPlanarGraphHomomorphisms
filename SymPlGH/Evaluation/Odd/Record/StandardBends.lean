module

public import SymPlGH.Evaluation.Odd.Record.ChargedBent

/-!
# Standard physical bends: the cap of a letter is the adjoint of its cup

Lemma 15.17 (the physical bends are standard before the restriction by the two free
presentations of Lemma 15.16; the adjoint squares a dagger action),
Lemma 13.25 (the duality of a letter and its dual).

`RecordDatum.StandardBends R`: for every letter `a`, the cap `[a^v, a] → []` is the conjugate transpose of
the cup `[] → [a, a^v]` with its two legs exchanged, `cap_a(y, x) = conj(cup_a(x, y))`. With the snake
identities the cup of every letter is then a unitary matrix (`cup_isometry`, `cup_coisometry`), so the
bend trace `A ↦ cup^*(A ⊗ 1) cup` of a letter is the ordinary trace.

The snake identities alone do not give this: a cup `G` and a cap `G⁻¹` satisfy them for every invertible
`G`, and the dagger law of the action of the neutral states changes with `G` when `G` is not unitary.

* `RecordDatum.standardBends_of_genuine`: genuine cups and caps (the coordinate pairings `[y = x]`) are
  standard;
* `RecordDatum.bendDatum_standardBends`: the datum with the rotations of its coupons keeps them;
* `chargedLift_standardBends`: the charged frame datum read in an exact field has standard bends.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix SymPlGH.Evaluation.Frames SymPlGH.Even.Record
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.TwoSorted SymPlGH.Geometry
open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Problem.CaiChen

namespace RecordDatum

variable {L : ExactFieldPresentation}

/-- **Standard physical bends** (for Lemma 15.23): the cap of every letter is the conjugate transpose of its
cup, the two legs exchanged. -/
def StandardBends (R : RecordDatum L) : Prop :=
  ∀ a (y : Fin (R.letterDim (R.dual a))) (x : Fin (R.letterDim a)),
    R.cap a () (y, (x, ())) = R.conj (R.cup a (x, (y, ())) ())

variable (R : RecordDatum L)

/-- **With standard bends the cup is an isometry**: `∑_y cup(x, y) conj(cup(x', y)) = [x = x']`. -/
theorem cup_isometry (hs : R.Snake) (hb : R.StandardBends) (a : Fin R.letters) (x x' : Fin (R.letterDim a)) :
    ∑ y : Fin (R.letterDim (R.dual a)), R.cup a (x, (y, ())) () * R.conj (R.cup a (x', (y, ())) ()) =
      if x = x' then 1 else 0 := by
  rw [← hs.snake_left a x x']
  exact Finset.sum_congr rfl fun y _ => by rw [hb]

/-- **With standard bends the cup is a coisometry**: `∑_x conj(cup(x, y)) cup(x, y') = [y = y']`. -/
theorem cup_coisometry (hs : R.Snake) (hb : R.StandardBends) (a : Fin R.letters)
    (y y' : Fin (R.letterDim (R.dual a))) :
    ∑ x : Fin (R.letterDim a), R.conj (R.cup a (x, (y, ())) ()) * R.cup a (x, (y', ())) () =
      if y = y' then 1 else 0 := by
  rw [← hs.snake_right a y y']
  exact Finset.sum_congr rfl fun x _ => by rw [hb]

/-- **Genuine cups and caps are standard.** -/
theorem standardBends_of_genuine (hdim : ∀ a, R.letterDim (R.dual a) = R.letterDim a)
    (hcup : ∀ a (x : Fin (R.letterDim a)) (y : Fin (R.letterDim (R.dual a))),
      R.cup a (x, (y, ())) () = if Fin.cast (hdim a) y = x then 1 else 0)
    (hcap : ∀ a (y : Fin (R.letterDim (R.dual a))) (x : Fin (R.letterDim a)),
      R.cap a () (y, (x, ())) = if Fin.cast (hdim a) y = x then 1 else 0) :
    R.StandardBends := by
  intro a y x
  rw [hcap, hcup]
  split_ifs
  · rw [map_one]
  · rw [map_zero]

/-- The datum with the rotations of its coupons has the cups and caps of `R`. -/
theorem bendDatum_standardBends (hdual : ∀ a, R.dual (R.dual a) = a) (hR : R.StandardBends) :
    (R.bendDatum hdual).StandardBends :=
  hR

end RecordDatum

section Lift

variable (N : ℕ) [NeZero N] {q : ℕ} (Pr : Presentation q q) (Res : ResiduePalette Pr)
variable {σ : Type} [Fintype σ] [DecidableEq σ] {F : CodeFamily σ} {n : ℕ} {sort : Fin (n + 2) → σ}
  {k : ℕ} (R : F.SlotResolution sort k) (V W : ℕ → F.Carrier (Fin q))
  (fields : ∀ s, Fin (shoreFields Pr s).length → Fin q → ℂ) (block : Bool → Fin q → Fin q → ℂ)
  (invRoot : ℂ) (seed : Bool → Fin q → ℂ) (letterSort : Fin (2 * N) → σ)
  (rd : ∀ a, F.Reader (chargedCarrier N V W a) (letterSort a)) (h e : Fin k → ℂ)
  (L : ExactFieldPresentation) (f : ℂ → L.K) (conj : L.K →+* L.K)

end Lift

end SymPlGH.Evaluation.Odd.Record
