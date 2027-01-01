module

public import SymPlGH.Decision.Branch.CycSatSpec
public import SymPlGH.Decision.Branch.CycFrame
public import SymPlGH.Decision.Branch.PrimaryData

/-!
# The generators of the code and of the datum agree up to one constant per moment

Lemma 45.1. At a nonzero moment of index `j` the certificate reads the
two-power part `f_j` of `W(j)/b_j`, with `b_j` the class moment at its class `bLoc`; the cyclic datum
`primaryCyclic` reads the projected field of `W(j)/ρ_j`, with `ρ_j` the reference moment of
`normalizedMomentAt`. At every two-power label the two differ by the constant `(b_j/ρ_j)^p`, nonzero, the
same for all labels (`projectedField_eq_scale`). At a moment that vanishes identically both are zero.

* `PrimaryData.lift`, `PrimaryData.frame`, `PrimaryData.cyclic`: the lift, the frame and the cyclic
  datum of Lemma 45.1 at the outcome `P`.
* `exists_crtPower`: an exponent `p ≡ 0` modulo the odd period and `p ≡ 1` modulo `2^t`.
* `momentPat`: the pattern of the certificate at a shore and a degree (the empty pattern, the zero
  function, at a moment that vanishes identically).
* `projectedField_eq_scale`: the comparison.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Decision.Branch

open SymPlGH.TwoSorted PlanarCounting.Statement

variable {l r : ℕ} {F : ExactFieldPresentation} {B : Fin l → Fin r → F.K}

/-- The lift of Lemma 45.1 at the outcome `P`. -/
abbrev PrimaryData.lift (P : PrimaryData F B) :=
  Primary.primaryLift P.D P.A P.C P.row P.column P.positive P.oddPeriod P.oddPeriodOdd P.t P.tensor
    P.outerRoots P.innerRoots P.hadC P.oddRows P.oddColumns P.parentPeriod P.roots P.laws

/-- The frame of the cyclic datum at the outcome `P`. -/
abbrev PrimaryData.frame (P : PrimaryData F B) :=
  Primary.primaryFrame P.D P.A P.C P.row P.column P.positive P.oddPeriod P.oddPeriodOdd P.t P.tensor
    P.outerRoots P.innerRoots P.hadC P.oddRows P.oddColumns P.parentPeriod P.roots P.laws

/-- **The cyclic datum of Lemma 45.1** at the outcome `P`. -/
abbrev PrimaryData.cyclic (P : PrimaryData F B) :=
  Primary.primaryCyclic P.D P.A P.C P.row P.column P.positive P.oddPeriod P.oddPeriodOdd P.t P.tensor
    P.outerRoots P.innerRoots P.hadC P.oddRows P.oddColumns P.parentPeriod P.roots P.laws

/-- An exponent `p ≡ 0` modulo the odd period and `p ≡ 1` modulo `2^t`. -/
theorem exists_crtPower (P : PrimaryData F B) :
    ∃ p : ℕ, P.oddPeriod ∣ p ∧ p ≡ 1 [MOD 2 ^ P.t] := by
  have co : Nat.Coprime P.oddPeriod (2 ^ P.t) :=
    Nat.Coprime.pow_right _ (Nat.coprime_comm.mp
      (Nat.prime_two.coprime_iff_not_dvd.mpr P.oddPeriodOdd.not_two_dvd_nat))
  let k := Nat.chineseRemainder co 0 1
  exact ⟨k, Nat.modEq_zero_iff_dvd.mp k.2.1, k.2.2⟩

/-- The pattern of the certificate at a shore (`false` rows) and a degree. -/
def momentPat (w : PrimCert) (side : Bool) (d : ℕ) : Pat :=
  ((w.moments.getD (if side then 1 else 0) []).getD d none).getD []

/-- **The generators of the code and of the datum agree up to one constant per moment**
(Lemma 45.1): at every degree `d` below the period there is `c ≠ 0` with
`ι(f_d^{datum}(x)) = ι(c) · f_d^{code}(x)` at every two-power label `x`. -/
theorem projectedField_eq_scale {w : PrimCert} {P : PrimaryData F B} (h : CertMatches w P) (side : Bool)
    (mark : ShoreMark P.D.normalizedCompletedPresentation side) (hd : Primary.momentMarkDegree P.D side mark < P.D.period) :
    ∃ c : F.K, c ≠ 0 ∧ ∀ x : Fin P.n,
      F.complexEmbedding (P.lift.projectedField side mark x) =
        F.complexEmbedding c * patVal (zetaTwo P.t) (momentPat w side (Primary.momentMarkDegree P.D side mark)) x.val := by
  set d := Primary.momentMarkDegree P.D side mark with hdd
  have spec := Primary.primaryLift_spec P.D P.A P.C P.row P.column P.positive P.oddPeriod P.oddPeriodOdd
    P.t P.tensor P.outerRoots P.innerRoots P.hadC P.oddRows P.oddColumns P.parentPeriod P.roots P.laws
  have number := Primary.primaryLift_number P.D P.A P.C P.row P.column P.positive P.oddPeriod
    P.oddPeriodOdd P.t P.tensor P.outerRoots P.innerRoots P.hadC P.oddRows P.oddColumns P.parentPeriod
    P.roots P.laws
  have gauge := Primary.primaryLift_gauge P.D P.A P.C P.row P.column P.positive P.oddPeriod
    P.oddPeriodOdd P.t P.tensor P.outerRoots P.innerRoots P.hadC P.oddRows P.oddColumns P.parentPeriod
    P.roots P.laws
  obtain ⟨p, hp0, hp1⟩ := exists_crtPower P
  obtain ⟨ρ, hρ, hdiv, -⟩ := normalizedMomentAt_eq_div P.D side d
  rw [Nat.mod_eq_of_lt hd] at hdiv
  have hsp : ∀ a x, (if side then P.column.symm else P.row.symm) (a, x) =
      (if side then P.column else P.row).symm (a, x) := by
    intro a x; cases side <;> rfl
  have hm := h.2.2.2.2.2.2.2.2.2.2.2.2 side d (h.2.2.2.2.2.1 ▸ hd)
  simp only at hm
  obtain ⟨hnone, hsome⟩ := hm
  rcases hmo : (w.moments.getD (if side then 1 else 0) []).getD d none with _ | f
  · refine ⟨1, one_ne_zero, fun x => ?_⟩
    have hz : P.lift.projectedField side mark x = 0 := by
      refine Primary.projectedField_eq_zero P.D P.lift number gauge side mark x fun a => ?_
      rw [hdiv, (hnone.mp hmo) _, zero_div]
    rw [hz]; refine (map_zero F.complexEmbedding).trans ?_
    unfold momentPat
    rw [hmo]
    simp [patVal]
  · obtain ⟨i₀, -, hb, hcol⟩ := hsome f hmo
    refine ⟨(classMom P.D side d i₀ / ρ) ^ p, pow_ne_zero _ (div_ne_zero hb hρ), fun x => ?_⟩
    obtain ⟨hdead, hval⟩ := hcol x
    have hpat : momentPat w side d = f := by unfold momentPat; rw [hmo]; rfl
    rw [hpat]
    rcases hfx : f.getD x.val none with _ | e
    · have hz : P.lift.projectedField side mark x = 0 := by
        refine Primary.projectedField_eq_zero P.D P.lift number gauge side mark x fun a => ?_
        rw [hdiv, ← hsp, (hdead.mp hfx) a, zero_div]
      rw [hz]; refine (map_zero F.complexEmbedding).trans ?_
      unfold patVal
      rw [hfx]
      simp
    · have hlive : ∃ a, classMom P.D side d ((if side then P.column.symm else P.row.symm) (a, x)) ≠ 0 := by
        by_contra hno
        push Not at hno
        rw [hdead.mpr hno] at hfx
        exact absurd hfx (by simp)
      obtain ⟨a, ha⟩ := hlive
      have hlive' : P.D.normalizedMomentAt side d ((if side then P.column else P.row).symm (a, x)) ≠ 0 := by
        rw [hdiv, ← hsp]; exact div_ne_zero ha hρ
      have hpf := Primary.projectedField_eq_pow P.D P.lift number gauge spec.1 spec.2.1 P.roots hp0 hp1
        side mark a x hlive'
      rw [hpf, hdiv, ← hsp]
      have hz := hval e hfx a ha p hp0 hp1
      unfold patVal
      rw [hfx, Option.elim_some]
      rw [← hz, ← map_mul, ← mul_pow]
      congr 2
      field_simp

end SymPlGH.Decision.Branch
