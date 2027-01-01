module

public import SymPlGH.Paper.IsingTestAdjoinable

/-!
# The further conclusions of the Ising test for an even gadget value

Lemma 31.2(b) is stated for an even gadget value that is real, nonnegative, positive
semidefinite and without zero row (`nonnegEndpoint_of_classActual`): such a matrix is a
nonnegative endpoint. Lemma 31.2(c) adds, for insertable matrices, that the indicators of the row
classes and of the components are insertable, that the entries are positive within the
components and zero between them, that the rank is the order divided by the size of a row class,
and that the kernel consists of the vectors whose sums over the row classes vanish
(`isingTest_realAdjoinable`).

An even gadget value is insertable (`realAdjoinable_of_classActual`), so all these assertions
hold for the matrix of 31.2(b) as well (`isingTest_classActual`).
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Paper.IsingTest

open SymPlGH.Assembly PlanarCounting.Statement SymPlGH.GHStatement SymPlGH
open SymPlGH.Hardness.Ordinary SymPlGH.Hardness.Ordinary.Chart
open scoped BigOperators Matrix

variable {q : ℕ} {P : Presentation q} {L : OrdLift P}

/-- Within the components of a nonnegative endpoint with nonnegative entries the entries are
positive, and between components they vanish. -/
theorem nonnegEndpoint_pos_and_zero {n : Type} [Fintype n] [DecidableEq n] {X : Matrix n n ℝ}
    (E : NonnegEndpoint X) (nn : ∀ a b, 0 ≤ X a b) :
    (∀ a b, E.supp.r a b → 0 < X a b) ∧ ∀ a b, ¬ E.supp.r a b → X a b = 0 := by
  refine ⟨fun a b h => lt_of_le_of_ne (nn a b) (Ne.symm ((E.supp_iff a b).mpr h)), fun a b h => ?_⟩
  by_contra h0
  exact h ((E.supp_iff a b).mp h0)

open Classical in
/-- **The Ising test for an even gadget value, all conclusions** (Lemma 31.2(b) with the
assertions of 31.2(c)): if the problem is not hard, an even gadget value `X` on indices that is
real, has nonnegative entries, is positive semidefinite and has no zero row is a nonnegative
endpoint `E` (constant diagonal, row classes of `E.t` indices, a strict Ising product on each
component), and moreover

* the indicators of its row classes and of its components are insertable;
* its entries are positive within the components and zero between them;
* its rank times the size `E.t` of a row class is the number of indices;
* a vector lies in its kernel exactly when its sum over every row class vanishes. -/
theorem isingTest_classActual (nh : ¬ IsTuringHard P)
    {X : Matrix (Fin L.order) (Fin L.order) ℝ} (hX : ClassActual P L X)
    (nn : ∀ a b, 0 ≤ X a b) (psd : X.PosSemidef) (full : FullRow X) :
    ∃ E : NonnegEndpoint X,
      RealAdjoinable L (setoidIndicator L (Setoid.ker fun a => X a)) ∧
      RealAdjoinable L (setoidIndicator L E.supp) ∧
      (∀ a b, E.supp.r a b → 0 < X a b) ∧ (∀ a b, ¬ E.supp.r a b → X a b = 0) ∧
      X.rank * E.t = L.order ∧
      ∀ v : Fin L.order → ℝ,
        X *ᵥ v = 0 ↔ ∀ a, ∑ b ∈ Finset.univ.filter (fun b => X b = X a), v b = 0 := by
  obtain ⟨E, hrow, hcomp, hker⟩ :=
    isingTest_realAdjoinable nh (realAdjoinable_of_classActual hX nn) nn psd full
  obtain ⟨hpos, hzero⟩ := nonnegEndpoint_pos_and_zero E nn
  refine ⟨E, hrow, hcomp, hpos, hzero, ?_, hker⟩
  have := E.rank_mul
  rwa [Fintype.card_fin] at this

end SymPlGH.Paper.IsingTest
