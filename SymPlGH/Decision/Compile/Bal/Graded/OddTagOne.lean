module

public import SymPlGH.Decision.Even.Open.OddMoments
public import SymPlGH.Problem.RouteSAssembly
public import SymPlGH.Decision.Branch.CycDenoteRight
public import SymPlGH.Problem.RouteSDyadicEntrance

@[expose] public section

attribute [local simp] Function.swap

/-!
# The tag-one word of the cyclic datum of Lemma 45.1 on the odd branch

Section 44, opening (the support pair of Lemma 15.8 at the replica), Lemma 45.1. The odd cyclic
evaluators enter through a nonzero word of actual marks of tag one on the local palette
(`HasLocalTagOneWord`, Lemma 15.5). On the branch `sortedOdd` some odd class moment of a lift of the
sheet is nonzero, and
the cyclic datum of Lemma 45.1 carries it as a mark:

* `not_vanishingOddMoments`: at a code of the branch `sortedOdd`, the odd class moments of the outcome of Lemma 45.1 do
  not all vanish: two factorizations of the rows of the sheet have their odd class moments vanish together
  (`RowFactor.odd_moments`), and some lift has a nonzero one (`branchOf_sorted`).
* `hasLocalTagOneWord_frame`: a nonzero odd class moment of the outcome, at a degree reduced modulo the even period of
  the phases, gives an induced mark of odd degree with a nonzero projected field (`projectedField_eq_pow`); the word of
  this one mark is a label of the frame (`frameLeft_of_word`) of odd local grade with a nonzero table, a live odd
  placement, hence a word of tag one (`hasLocalTagOneWord_of_liveOdd`) when both local orders are `2^t`.
* `hasLocalTagOneWord_buildData`: at a code of the branch `sortedOdd`, the outcome of a certificate passing the check
  of Lemma 45.1 has these properties: its classes are onto, and the dyadic test gives `t ≥ 1` with `2^t` dividing the
  coupon exponent and the period, so `gcd(gradeOrder, 2^t) = 2^t`.
-/

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Decision.Compile.Bal.Graded

open SymPlGH.TwoSorted PlanarCounting.Statement SymPlGH.Decision.Branch SymPlGH.Decision.Run
open SymPlGH.Assembly SymPlGH.TwoSorted.FramedCyclicPresentation SymPlGH.Decision.Even.Open
open SymPlGH.TwoSorted.TwinPhaseCompletionData (HasLocalTagOneWord hasLocalTagOneWord_of_liveOdd)

variable {l r : ℕ} {F : ExactFieldPresentation} {B : Fin l → Fin r → F.K}

/-- **The odd class moments of the outcome of Lemma 45.1 do not all vanish at the odd branch** (Lemma 45.1,
`branchOf_sorted`): a lift of the sheet has a nonzero odd class moment on some shore, and the outcome factors the rows
and the columns of the sheet with the classes of the lift. -/
theorem not_vanishingOddMoments {c : SheetCode} (hb : branchOf c = .sortedOdd) (hd : Denotes c (.sorted F B))
    (hS : (EdgeProblem.sorted F B).IsSheet) (P : PrimaryData F B) (hL : Function.Surjective P.D.leftClass)
    (hR : Function.Surjective P.D.rightClass) : ¬ P.D.HasVanishingOddMoments := by
  intro hvan
  let Lf : PeriodicLift fun x y => F.complexEmbedding (B x y) := Classical.choice hS
  obtain ⟨-, hno⟩ := (branchOf_sorted hd Lf).2.2.1 hb
  refine hno ⟨fun u n hn => RowFactor.odd_moments (primaryFactor P hR) (liftFactor Lf) (fun v k hk => ?_) u n hn,
    fun u n hn => RowFactor.odd_moments (primaryFactorT P hL) (liftFactor Lf.transpose) (fun v k hk => ?_) u n hn⟩
  · exact (classMoment_read _ _ _ _).symm.trans ((congrArg F.complexEmbedding (hvan.1 k hk v)).trans (map_zero _))
  · exact (classMoment_read _ _ _ _).symm.trans ((congrArg F.complexEmbedding (hvan.2 k hk v)).trans (map_zero _))

/-- A class moment depends on its degree only modulo the period of the phases. -/
theorem classMoment_mod_period {colours classes : ℕ} (classOf : Fin colours → Fin classes) (amp : Fin colours → F.K)
    {N : ℕ} (hamp : ∀ x, amp x ^ N = 1) (i : Fin classes) (n : ℕ) :
    SymPlGH.TwoSorted.classMoment classOf amp i n = SymPlGH.TwoSorted.classMoment classOf amp i (n % N) := by
  unfold SymPlGH.TwoSorted.classMoment
  refine Finset.sum_congr rfl fun x _ => ?_
  split_ifs
  · exact pow_eq_pow_mod n (hamp x)
  · rfl

/-- **The frame of the cyclic datum of Lemma 45.1 has a word of tag one** (Section 44, opening;
Lemma 15.5) when some odd class
moment of the outcome is nonzero and `gcd(gradeOrder, 2^t) = 2^t` with `t ≥ 1`: the induced mark of the degree of
that moment modulo the period carries a nonzero projected field, and its one-mark word is a label of the frame of odd
grade modulo the local order `2^t`. -/
theorem hasLocalTagOneWord_frame (P : PrimaryData F B) (hnv : ¬ P.D.HasVanishingOddMoments)
    (hG : Nat.gcd P.D.gradeOrder (2 ^ P.t) = 2 ^ P.t) (ht : 1 ≤ P.t) :
    HasLocalTagOneWord (localPalette P.frame (2 ^ P.t)) := by
  have spec := Primary.primaryLift_spec P.D P.A P.C P.row P.column P.positive P.oddPeriod P.oddPeriodOdd
    P.t P.tensor P.outerRoots P.innerRoots P.hadC P.oddRows P.oddColumns P.parentPeriod P.roots P.laws
  have number := Primary.primaryLift_number P.D P.A P.C P.row P.column P.positive P.oddPeriod
    P.oddPeriodOdd P.t P.tensor P.outerRoots P.innerRoots P.hadC P.oddRows P.oddColumns P.parentPeriod
    P.roots P.laws
  have gauge := Primary.primaryLift_gauge P.D P.A P.C P.row P.column P.positive P.oddPeriod
    P.oddPeriodOdd P.t P.tensor P.outerRoots P.innerRoots P.hadC P.oddRows P.oddColumns P.parentPeriod
    P.roots P.laws
  obtain ⟨p, hp0, hp1⟩ := exists_crtPower P
  -- the local orders are `2^t`, the period of the phases is even
  have hlo : (localPalette P.frame (2 ^ P.t)).leftOrder = 2 ^ P.t := by
    change P.frame.residuePalette.leftOrder.gcd (2 ^ P.t) = _
    rw [frameLeft_order, hG, Nat.gcd_self]
  have hro : (localPalette P.frame (2 ^ P.t)).rightOrder = 2 ^ P.t := by
    change P.frame.residuePalette.rightOrder.gcd (2 ^ P.t) = _
    rw [frameRight_order, hG, Nat.gcd_self]
  have h2 : 2 ∣ P.D.period := by
    have h1 : 2 ∣ 2 ^ P.t := dvd_pow_self 2 (by omega)
    rw [← hG] at h1
    exact (h1.trans (Nat.gcd_dvd_left _ _)).trans (Nat.gcd_dvd_right P.D.couponExponent P.D.period)
  refine hasLocalTagOneWord_of_liveOdd _ (exponent := P.t) (by omega) (by rw [hlo]) (by rw [hro]) ?_
  have hgm : ∀ n', (n' % Nat.gcd P.D.gradeOrder (2 ^ P.t) + 0) % Nat.gcd P.D.gradeOrder (2 ^ P.t) %
      Nat.gcd (Nat.gcd P.D.gradeOrder (2 ^ P.t)) (2 ^ P.t) ≡ n' [MOD 2 ^ P.t] := by
    intro n'
    rw [hG, Nat.gcd_self, add_zero, Nat.mod_mod, Nat.mod_mod]
    exact Nat.mod_modEq n' _
  simp only [TwinPhaseCompletionData.HasVanishingOddMoments, not_and_or] at hnv
  rcases hnv with hl | hr
  · push Not at hl
    obtain ⟨n, hn, i, hi⟩ := hl
    have hlt : n % P.D.period < P.D.period := Nat.mod_lt _ P.D.period_pos
    have hodd : Odd (n % P.D.period) := by
      rw [Nat.odd_iff, Nat.mod_mod_of_dvd _ h2]
      exact Nat.odd_iff.mp hn
    have hmom : classMom P.D false (n % P.D.period) i ≠ 0 := by
      change SymPlGH.TwoSorted.classMoment P.D.leftClass P.D.leftPhase i (n % P.D.period) ≠ 0
      rwa [← classMoment_mod_period _ _ P.D.leftPhase_pow]
    let m : Fin P.lift.inducedPalette.leftFields.length := ⟨n % P.D.period, (inducedLeft_length P).symm ▸ hlt⟩
    obtain ⟨ρ, hρ, hdiv, -⟩ := normalizedMomentAt_eq_div P.D false (n % P.D.period)
    rw [Nat.mod_mod] at hdiv
    have hlive : P.D.normalizedMomentAt false (n % P.D.period) (P.row.symm ((P.row i).1, (P.row i).2)) ≠ 0 := by
      rw [Prod.mk.eta, Equiv.symm_apply_apply, hdiv]
      exact div_ne_zero hmom hρ
    have hx : P.lift.inducedPalette.leftFields.get m (P.row i).2 ≠ 0 := by
      rw [inducedLeft_get, Primary.projectedField_eq_pow P.D P.lift number gauge spec.1 spec.2.1 P.roots hp0 hp1
        false (P.lift.sourceLabel false m) (P.row i).1 (P.row i).2 hlive]
      exact pow_ne_zero _ hlive
    obtain ⟨μ, hμf, hμg⟩ := frameLeft_of_word P [m]
    refine Or.inl ⟨n % P.D.period, hodd, [μ], ?_, fun h0 => hx ?_⟩
    · rw [hlo]
      change (P.frame.residuePalette.left_grade μ % (P.frame.residuePalette.leftOrder.gcd (2 ^ P.t)) + 0) ≡ _ [MOD _]
      rw [hμg, frameLeft_order]
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, inducedLeft_grade, induced_order]
      exact hgm _
    · have h1 : gradedProductTable P.frame.presentation.leftFields [μ] (P.row i).2 = 0 := congrFun h0 (P.row i).2
      have e : gradedProductTable P.frame.presentation.leftFields [μ] (P.row i).2 =
          P.lift.inducedPalette.leftFields.get m (P.row i).2 := by
        simp only [gradedProductTable, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
        rw [hμf]
        simp only [gradedProductTable, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
        rfl
      exact e ▸ h1
  · push Not at hr
    obtain ⟨n, hn, j, hj⟩ := hr
    have hlt : n % P.D.period < P.D.period := Nat.mod_lt _ P.D.period_pos
    have hodd : Odd (n % P.D.period) := by
      rw [Nat.odd_iff, Nat.mod_mod_of_dvd _ h2]
      exact Nat.odd_iff.mp hn
    have hmom : classMom P.D true (n % P.D.period) j ≠ 0 := by
      change SymPlGH.TwoSorted.classMoment P.D.rightClass P.D.rightPhase j (n % P.D.period) ≠ 0
      rwa [← classMoment_mod_period _ _ P.D.rightPhase_pow]
    let m : Fin P.lift.inducedPalette.rightFields.length := ⟨n % P.D.period, (inducedRight_length P).symm ▸ hlt⟩
    obtain ⟨ρ, hρ, hdiv, -⟩ := normalizedMomentAt_eq_div P.D true (n % P.D.period)
    rw [Nat.mod_mod] at hdiv
    have hlive : P.D.normalizedMomentAt true (n % P.D.period)
        (P.column.symm ((P.column j).1, (P.column j).2)) ≠ 0 := by
      rw [Prod.mk.eta, Equiv.symm_apply_apply, hdiv]
      exact div_ne_zero hmom hρ
    have hx : P.lift.inducedPalette.rightFields.get m (P.column j).2 ≠ 0 := by
      rw [inducedRight_get, Primary.projectedField_eq_pow P.D P.lift number gauge spec.1 spec.2.1 P.roots hp0 hp1
        true (P.lift.sourceLabel true m) (P.column j).1 (P.column j).2 hlive]
      exact pow_ne_zero _ hlive
    obtain ⟨μ, hμf, hμg⟩ := frameRight_of_word P [m]
    refine Or.inr ⟨n % P.D.period, hodd, [μ], ?_, fun h0 => hx ?_⟩
    · rw [hro]
      change (P.frame.residuePalette.right_grade μ % (P.frame.residuePalette.rightOrder.gcd (2 ^ P.t)) + 0) ≡ _ [MOD _]
      rw [hμg, frameRight_order]
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, inducedRight_grade, induced_order_right]
      exact hgm _
    · have h1 : gradedProductTable P.frame.presentation.rightFields [μ] (P.column j).2 = 0 :=
        congrFun h0 (P.column j).2
      have e : gradedProductTable P.frame.presentation.rightFields [μ] (P.column j).2 =
          P.lift.inducedPalette.rightFields.get m (P.column j).2 := by
        simp only [gradedProductTable, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
        rw [hμf]
        simp only [gradedProductTable, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
        rfl
      exact e ▸ h1

/-- **The cyclic datum of a passing certificate of Lemma 45.1 has a word of tag one on the odd branch** (Section 44,
opening; Lemma 45.1): the odd class moments of the outcome do not all vanish (its classes are onto, every class
having a representative), and the dyadic test gives `t ≥ 1` with `2^t` dividing the coupon exponent and the period,
so `gcd(gradeOrder, 2^t) = 2^t`. -/
theorem hasLocalTagOneWord_buildData {c : SheetCode} {w : PrimCert} (hb : branchOf c = .sortedOdd)
    (hd : Denotes c (.sorted F B)) (hS : (EdgeProblem.sorted F B).IsSheet) (hp : primaryCert c w = true)
    (h : ShapeOK w l r) (hf : BuildFacts B (toIn h)) :
    HasLocalTagOneWord (localPalette (buildData hf).frame (2 ^ (buildData hf).t)) := by
  have hnv := not_vanishingOddMoments hb hd hS (buildData hf) (fun i => ⟨(toIn h).lrep i, hf.repL i⟩)
    (fun j => ⟨(toIn h).rrep j, hf.repR j⟩)
  obtain ⟨ht, hc, hper⟩ := primaryCert_twoPow hp
  refine hasLocalTagOneWord_frame (buildData hf) hnv ?_ ht
  show Nat.gcd (Nat.gcd w.couponExponent w.period) (2 ^ w.t) = 2 ^ w.t
  exact Nat.gcd_eq_right (Nat.dvd_gcd hc hper)

end SymPlGH.Decision.Compile.Bal.Graded
