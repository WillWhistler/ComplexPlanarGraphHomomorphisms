module

public import SymPlGH.Decision.Compile.Bal.OddPal.Closed
public import SymPlGH.Decision.Primary.Bridge

/-!
# FRT of a sorted sheet of the odd branch from the tested span

Lemma 45.1 (in the sorted case the primary checks come first; with an odd nonzero tag only the neutral pair on
the chosen row shore is tested, and sufficiency holds because a passing test makes the neutral tables flat by
Theorem 41.3, which gives finite type by Theorem 7.1) and Section 44.

The sorted counterpart of `ordOdd_frt_of_drawn`: if the certificate `w` describes an outcome `P` of Theorem 11.1
of a sorted sheet (`CertMatches`), and a set `T` of flat matrices passes the linear tests at the coordinate
pairs `mixedPairs n 3` of `V_{L,0} V_{L,0}` and contains the replicated drawn tables of the code's cyclic
datum (`OddDrawnSpan`), the sheet has FRT (`sortedOdd_frt_of_drawn`). The route: the code's datum denotes a
palette `R` that agrees with the datum of `P` up to nonzero multiples at equal grades (`cycOf_sound`); the
neutral tables of `R` are flat (`oddNeutral_flat`); flatness passes to the neutral tables of the datum
(`neutralTables_flat_of_rescaled`) and, by the bridge of Theorem 11.1 (`primaryBridge_primaryCyclic`), to
the exact tables of the sheet at its period, which is FRT by Theorem 7.1
(`EdgeProblem.frt_iff_exactFlat_isSheet`).
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Decision.Compile.Bal.OddPal

open SymPlGH.Decision.Branch SymPlGH.TwoSorted PlanarCounting.Statement SymPlGH.Assembly

/-- **FRT from the tested span on a sorted sheet of the odd branch** (Theorem 11.1, Theorem 41.3 and
Section 44). -/
theorem sortedOdd_frt_of_drawn {F : ExactFieldPresentation} {l r : ℕ} {B : Fin l → Fin r → F.K}
    (P : PrimaryData F B) (hS : (EdgeProblem.sorted F B).IsSheet) (c : SymPlGH.Decision.Run.SheetCode)
    {w : PrimCert} (hm : CertMatches w P) {cc : CycCode} (hcc : cycOf c w = some cc) [NeZero cc.2.2.1]
    (T : Set SymPlGH.Decision.Compile.FM)
    (htest : ∀ v ∈ T, ∀ p ∈ mixedPairs cc.2.2.1 3, v p.1.1 p.1.2 = v p.2.1 p.2.2)
    (hspan : OddDrawnSpan cc T) :
    (EdgeProblem.sorted F B).FRT := by
  obtain ⟨left, right, R, hden, -, hDR⟩ := cycOf_sound c hm
  have hd := hden cc hcc
  have hcl := cycOf_pairsClosed c w hcc
  have hn : cc.2.2.1 = P.n := hd.1
  have ld' : P.cycPal.leftOrder ∣ P.cyclic.tagPeriod :=
    (Nat.gcd_dvd_left _ _).trans P.cyclic.leftDivides
  have rd' : P.cycPal.rightOrder ∣ P.cyclic.tagPeriod :=
    (Nat.gcd_dvd_left _ _).trans P.cyclic.rightDivides
  have ld : R.leftOrder ∣ P.cyclic.tagPeriod := hDR.1 ▸ ld'
  have rd : R.rightOrder ∣ P.cyclic.tagPeriod := hDR.2.1 ▸ rd'
  have flatR := oddNeutral_flat cc R hd (hn ▸ hcl.1) (hn ▸ hcl.2) P.cyclic.tag_period_positive ld rd T htest hspan
  have flatD := Primary.neutralTables_flat_of_rescaled hDR P.cyclic.tag_period_positive ld rd ld' rd' flatR
  have exact := Primary.primaryBridge_primaryCyclic P.D P.factor P.A P.C P.row P.column P.positive
    P.oddPeriod P.oddPeriodOdd P.t P.tensor P.outerRoots P.innerRoots P.hadC P.oddRows P.oddColumns
    P.read P.parentPeriod P.roots P.laws P.quadraticLeft P.quadraticRight hS flatD
  exact (EdgeProblem.frt_iff_exactFlat_isSheet _ hS).mpr exact

/-- **FRT from the literal containment on a sorted sheet of the odd branch**: as `sortedOdd_frt_of_drawn`,
with the drawn tables supplied by the containment of every literal state on `V_{L,0} V_{L,0}` over the
literal palette (`oddDrawnSpan_of_lit`). -/
theorem sortedOdd_frt_of_lit {F : ExactFieldPresentation} {l r : ℕ} {B : Fin l → Fin r → F.K}
    (P : PrimaryData F B) (hS : (EdgeProblem.sorted F B).IsSheet) (c : SymPlGH.Decision.Run.SheetCode)
    {w : PrimCert} (hm : CertMatches w P) {cc : CycCode} (hcc : cycOf c w = some cc) [NeZero cc.2.2.1]
    {κ Λ : Type} {nL : Λ ⊕ κ → ℕ} {lt : OddSort (2 ^ (cc.1 + 1)) → Λ ⊕ κ}
    (hlt : ∀ s, nL (lt s) = Fintype.card (Fin (repDeg cc) → Fin cc.2.2.1))
    (T : Set SymPlGH.Decision.Compile.FM)
    (htest : ∀ v ∈ T, ∀ p ∈ mixedPairs cc.2.2.1 3, v p.1.1 p.1.2 = v p.2.1 p.2.2)
    (hT : ∀ t : List (Fin (repDeg cc) → Fin cc.2.2.1) → ℂ,
      SymPlGH.Decision.Diagram.LitF nL (OddBase cc lt) .empty (SymPlGH.Decision.Diagram.wT lt [eS, eS]) 0 2
        (fun y _ => t y) →
      SymPlGH.Decision.Diagram.flat (C := Fin (repDeg cc) → Fin cc.2.2.1) 2 0 (fun y _ => t y) ∈
        Submodule.span ℂ T) :
    (EdgeProblem.sorted F B).FRT :=
  sortedOdd_frt_of_drawn P hS c hm hcc T htest
    (oddDrawnSpan_of_lit cc hlt (cycOf_grade_dvd c w hcc) (cycOf_pairsClosed c w hcc).1
      (cycOf_pairsClosed c w hcc).2 T hT)

end SymPlGH.Decision.Compile.Bal.OddPal
