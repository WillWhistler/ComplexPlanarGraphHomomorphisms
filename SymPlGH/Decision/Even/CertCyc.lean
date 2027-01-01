module

public import SymPlGH.Decision.Even.CertSize
public import SymPlGH.Decision.Branch.CycSound
public import SymPlGH.Decision.Primary.Bridge
public import SymPlGH.Decision.Branch.PrimBounded

/-!
# The cyclic datum and the decision direction at a passing even certificate

Lemma 45.1, the sorted case. The test of Theorem 11.1 is run, and at success it gives
one cyclic datum, with Theorems 41.3 and 42.1. At a code of the sorted even
branch with a passing certificate `(s, w)`, the certificate `w` describes an outcome `P` of Theorem 11.1
(`primaryCertFull_matches`), whose cyclic datum `P.cyclic` has `P.n = w.n` labels; the even checks make
this the size `q` of the layout (`evenValid_cyc`). `cycAt P hk` is this datum at a size `k = P.n`. The
decision direction of Theorem 11.1 holds for it (`primaryBridge_primaryCyclic`). So the producers of
`evenSpecB_soundBP` reduce to the containment of Theorem 42.1 for the cyclic datum of Theorem 11.1
(`EvenContainAt`, `producers_of_containAt`), and soundness of the branch follows
(`evenSpecB_soundBP_of_containAt`).
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Decision.Even.Cert

open SymPlGH.Decision.Compile SymPlGH.Decision.Compile.Bal SymPlGH.Decision.Run SymPlGH.Decision.Branch
open SymPlGH.Decision.Bounded SymPlGH.Assembly SymPlGH.TwoSorted PlanarCounting.Statement

variable {l r : ℕ} {F : ExactFieldPresentation} {B : Fin l → Fin r → F.K}

/-- **The cyclic datum of Theorem 11.1 at a size equal to its number of labels.** -/
def cycAt (P : PrimaryData F B) {k : ℕ} (hk : P.n = k) :
    Σ' (Pr : Presentation k k) (Rp : ResiduePalette Pr) (Dp : FramedProductData Pr Rp),
      FramedCyclicPresentation Dp (2 ^ P.t) := by
  subst hk
  exact ⟨_, _, P.frame, P.cyclic⟩

/-- The tag period of the cyclic datum of Theorem 11.1 is `2^(t+1)`. -/
theorem cycAt_tagPeriod (P : PrimaryData F B) {k : ℕ} (hk : P.n = k) :
    (cycAt P hk).2.2.2.tagPeriod = 2 ^ (P.t + 1) := by
  subst hk
  rfl

/-- The tag period of the cyclic datum of Theorem 11.1 is not divisible by `3`. -/
theorem coprime_three_cycAt (P : PrimaryData F B) {k : ℕ} (hk : P.n = k) :
    Nat.Coprime 3 (cycAt P hk).2.2.2.tagPeriod := by
  rw [cycAt_tagPeriod]
  exact Nat.Coprime.pow_right _ (by norm_num)

/-- When the neutral tables of the cyclic datum have torsion ratios, so do those of the primary
    data. -/
theorem cycAt_flat (P : PrimaryData F B) {k : ℕ} (hk : P.n = k)
    (h : ∀ f ∈ (cycAt P hk).2.2.2.leftNeutralTables, SymPlGH.HasTorsionRatios f) :
    ∀ f ∈ P.cyclic.leftNeutralTables, SymPlGH.HasTorsionRatios f := by
  subst hk
  exact h

/-- **The decision direction of Theorem 11.1 at its cyclic datum**: flat neutral tables give flat exact tables of the
sheet at its period. -/
theorem bridge_cycAt (P : PrimaryData F B) {k : ℕ} (hk : P.n = k) (sheet : (EdgeProblem.sorted F B).IsSheet)
    (h : ∀ f ∈ (cycAt P hk).2.2.2.leftNeutralTables, SymPlGH.HasTorsionRatios f) :
    (EdgeProblem.sorted F B).ExactFlat ((EdgeProblem.sorted F B).sheetPeriod sheet) :=
  Primary.primaryBridge_primaryCyclic P.D P.factor P.A P.C P.row P.column P.positive P.oddPeriod
    P.oddPeriodOdd P.t P.tensor P.outerRoots P.innerRoots P.hadC P.oddRows P.oddColumns P.read
    P.parentPeriod P.roots P.laws P.quadraticLeft P.quadraticRight sheet (cycAt_flat P hk h)

/-- The cyclic datum computed from a certificate has `w.n` labels. -/
theorem cycOf_n (c : SheetCode) (w : PrimCert) : ∃ d, cycOf c w = some d ∧ d.2.2.1 = w.n := ⟨_, rfl, rfl⟩

/-- The size of the layout of a passing even certificate is the number of labels of the outcome of
Theorem 11.1 that the certificate describes. -/
theorem layOf_q_eq {more : MoreIds} {c : SheetCode} {s : Shape} {w : PrimCert} {P : PrimaryData F B}
    (hv : evenValid more c (cycOf c w) s = true) (hm : CertMatches w P) : P.n = (layOf s).q := by
  obtain ⟨d, hd, hq⟩ := evenValid_cyc hv
  obtain ⟨d', hd', hq'⟩ := cycOf_n c w
  rw [hd] at hd'
  cases hd'
  rw [hm.2.2.1, ← hq', hq]

variable (more : MoreIds)

/-- **The containment of Theorem 42.1 at the cyclic datum of Theorem 11.1**: at every passing certificate
`(s, w)` at a code of the sorted even branch denoting a sorted sheet, for every outcome `P` of Theorem 11.1
described by `w`, a nonzero multiple of the mixed replica of the original representative of every neutral table of
the cyclic datum of `P` (at the size of the layout) is a finite sum of end readings of the names of the slot model,
with the joint frame and rules of the certificate (`EvenContain`). -/
def EvenContainAt : Prop :=
  ∀ (c : SheetCode) {l r : ℕ} (F : ExactFieldPresentation) (B : Fin l → Fin r → F.K) (s : Shape) (w : PrimCert),
    branchOf c = Compile.Bal.Branch.sortedEven → Denotes c (.sorted F B) → (EdgeProblem.sorted F B).IsSheet →
    primaryCertFull c w = true → evenValid more c (cycOf c w) s = true →
    ∀ (P : PrimaryData F B), CertMatches w P → ∀ (hok : LayOK s (layOf s))
      (hq : (layOf s).q ^ 4 = (layOf s).kd (layOf s).mk) (hn : P.n = (layOf s).q),
      EvenContain s (layOf s) hok hq (cycAt P hn).2.2.2

/-- **The producers of the soundness of the even branch from the containment** (for Theorem 42.1):
the cyclic datum is that
of the outcome described by the certificate of Theorem 11.1, and the
decision direction is `primaryBridge_primaryCyclic`. -/
theorem producers_of_containAt (h : EvenContainAt more) :
    ∀ (c : SheetCode) (S : EdgeProblem) (s : Shape) (w : PrimCert),
      branchOf c = Compile.Bal.Branch.sortedEven → Denotes c S → (sheet : S.IsSheet) → PrimaryDataOf S →
        primaryCertFull c w = true → evenValid more c (cycOf c w) s = true → (hok : LayOK s (layOf s)) →
        (hq : (layOf s).q ^ 4 = (layOf s).kd (layOf s).mk) →
        ∃ (entryPeriod : ℕ) (Pr : Presentation (layOf s).q (layOf s).q) (Rp : ResiduePalette Pr)
          (Dp : FramedProductData Pr Rp) (Cy : FramedCyclicPresentation Dp entryPeriod),
          Nat.Coprime 3 Cy.tagPeriod ∧ EvenContain s (layOf s) hok hq Cy ∧
          ((∀ f ∈ Cy.leftNeutralTables, SymPlGH.HasTorsionRatios f) → S.ExactFlat (S.sheetPeriod sheet)) := by
  intro c S s w hb hd sheet _ hw hv hok hq
  cases S with
  | ordinary P =>
    exfalso
    have h1 := hd.1
    have h2 := ordinary_false_of_isSortedB (sorted_of_branch (.inr hb))
    simp [EdgeProblem.isOrdinary] at h1
    rw [h1] at h2
    exact Bool.noConfusion h2
  | sorted F B =>
    obtain ⟨P, hm⟩ := primaryCertFull_matches hd sheet hw
    have hn := layOf_q_eq hv hm
    exact ⟨2 ^ P.t, (cycAt P hn).1, (cycAt P hn).2.1, (cycAt P hn).2.2.1, (cycAt P hn).2.2.2,
      coprime_three_cycAt P hn, h c F B s w hb hd sheet hw hv P hm hok hq hn,
      bridge_cycAt P hn sheet⟩

/-- **Soundness of the even branch in the bounded form from the containment at the cyclic datum of
Theorem 11.1.** -/
theorem evenSpecB_soundBP_of_containAt
    (hmore : Computable fun x : SheetCode × Option CycCode × Shape × EvenLayout => more x.1 x.2.1 x.2.2.1 x.2.2.2)
    {κ : ℕ} (spec : Compile.Bal.Branch → BoundedSpec)
    (he : spec Compile.Bal.Branch.sortedEven = evenSpecB more hmore κ) (h : EvenContainAt more) :
    BranchSoundBP spec Compile.Bal.Branch.sortedEven :=
  evenSpecB_soundBP more hmore spec he (producers_of_containAt more h)

end SymPlGH.Decision.Even.Cert
