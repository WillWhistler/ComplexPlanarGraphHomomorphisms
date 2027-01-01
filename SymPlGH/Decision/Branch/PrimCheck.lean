module

public import SymPlGH.Decision.Branch.PrimSound
public import SymPlGH.Decision.Branch.Search

/-!
# The check of a certificate of Lemma 45.1

Lemma 45.1(b). In the sorted case these checks are run first. A failed test rules out physical FRT.
At success they give one cyclic datum (Lemma 45.1). `primaryCert c w` checks that
`c` is sorted and that the certificate `w` passes the combinatorial and the numerical
tests and the dyadic test (`twoPowB`): the index `t` is positive and `2 ^ t` divides the
coupon exponent and the period. The cyclic datum of Lemma 45.1 has both moduli and
both indices equal to the `2`-part `h₂` of the period, and the index `h₂` is always even.
At a code denoting a sorted sheet a passing certificate gives the outcome of
Lemma 45.1 (`primaryCert_data`), with the sizes, periods, classes and split of `w`
(`buildData` at `toIn`); this is `PrimarySound primaryCert` (`primaryCert_sound`). Its index
and its divisibilities are `primaryCert_twoPow`.
-/

@[expose] public section

namespace SymPlGH.Decision.Branch

open SymPlGH.Decision.Run SymPlGH.Decision.RealTest SymPlGH.Assembly PlanarCounting.Statement

/-- **The dyadic test of Lemma 45.1**: the index `t` is positive and `2 ^ t` divides the coupon
exponent and the period. -/
def twoPowB (w : PrimCert) : Bool :=
  decide (1 ≤ w.t) && decide (2 ^ w.t ∣ w.couponExponent) && decide (2 ^ w.t ∣ w.period)

/-- The two-power test of a certificate passes exactly when `1 ≤ t` and `2^t` divides both the
    coupon exponent and the period. -/
theorem twoPowB_iff (w : PrimCert) :
    twoPowB w = true ↔ 1 ≤ w.t ∧ 2 ^ w.t ∣ w.couponExponent ∧ 2 ^ w.t ∣ w.period := by
  simp only [twoPowB, Bool.and_eq_true, decide_eq_true_eq, and_assoc]

/-- **The check of a certificate of Lemma 45.1.** -/
def primaryCert (c : SheetCode) (w : PrimCert) : Bool :=
  !c.ordinary && shapeB w c.rows c.cols && numB c w && twoPowB w

/-- The entries of a code of a sorted sheet are its embedded entries, all nonzero. -/
theorem entryVals_of_denotes {c : SheetCode} {l r : ℕ} {F : ExactFieldPresentation}
    {B : Fin l → Fin r → F.K} (hd : Denotes c (.sorted F B)) (hs : (EdgeProblem.sorted F B).IsSheet) :
    ∃ L, List.Forall₂ Describes c.vars L ∧ EntryVals c L (fun x y => F.complexEmbedding (B x y)) := by
  obtain ⟨-, hr, hc, L, hL, he⟩ := hd
  refine ⟨L, hL, ⟨hr, hc, fun x y => (he x y).1, fun x y => (he x y).2.symm, fun x y => ?_⟩⟩
  have P := Classical.choice hs
  rw [P.entry]
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero P.scale_ne_zero (rowPhase_ne P x)) (colPhase_ne P y))
    (core_ne P _ _)

/-- **A passing certificate gives the outcome of Lemma 45.1.** -/
theorem primaryCert_data {c : SheetCode} {w : PrimCert} {l r : ℕ} {F : ExactFieldPresentation}
    {B : Fin l → Fin r → F.K} (hd : Denotes c (.sorted F B)) (hs : (EdgeProblem.sorted F B).IsSheet)
    (hp : primaryCert c w = true) :
    ∃ h : ShapeOK w l r, BuildFacts B (toIn h) := by
  obtain ⟨L, hL, E⟩ := entryVals_of_denotes hd hs
  simp only [primaryCert, Bool.and_eq_true] at hp
  obtain ⟨⟨⟨-, hsh⟩, hn⟩, -⟩ := hp
  rw [E.rows, E.cols, shapeB_iff] at hsh
  exact ⟨hsh, buildFacts_of_check hL E hsh hn⟩

/-- **The index of a passing certificate**: `t` is positive and `2 ^ t` divides the coupon
exponent and the period. -/
theorem primaryCert_twoPow {c : SheetCode} {w : PrimCert} (hp : primaryCert c w = true) :
    1 ≤ w.t ∧ 2 ^ w.t ∣ w.couponExponent ∧ 2 ^ w.t ∣ w.period := by
  simp only [primaryCert, Bool.and_eq_true] at hp
  exact (twoPowB_iff w).1 hp.2

end SymPlGH.Decision.Branch
