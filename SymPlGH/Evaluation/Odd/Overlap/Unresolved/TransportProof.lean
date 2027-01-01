module

public import SymPlGH.Evaluation.Odd.Overlap.Unresolved.SlotBlockRecs

/-!
# The transport (T)

See Section 15.

Every block spinor is refined: a zero spinor gives one zero record (`zero_block`); a nonzero spinor
gives its pair records and its rest record (`block_recs`), with the pair claim of the block and the
labelled claim. The slot data follow (`slotData_of_blocks`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Overlap

namespace Structure

namespace SlotAlg

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open GradedDensity (SpinIdx idxList tot)

variable {S : SiteAlphabet} {L : ExactFieldPresentation} {conj : L.K →+* L.K}
  {C : ActualCollection L S conj} {F : ∀ t, SiteFactorization C t} (Z : SiteSplit C F)

/-- **A nonzero block spinor gives its pair and rest records.** -/
theorem nonzero_block (spinors : SpinorList L S) (hsp : C.SpinorsActual spinors)
    (hpair : PairClaim C spinors F) (LG : ∀ t, LabelledGroup (F t))
    (hLG : ∀ k (g : (p : Fin (spinors.sites k).length) → (LG (spinors.sites k)[p]).D),
      ModulusZeroOrNorm (cSpinor spinors k)
        (List.ofFn fun p => embedAt (spinors.sites k) p ((LG (spinors.sites k)[p]).u (g p))).prod)
    (k : Fin spinors.size) (hk : cSpinor spinors k ≠ 0) :
    Nonempty (BlockOut spinors Z (slotPaired Z) (slotG Z LG) k) := by
  classical
  obtain ⟨partner, hP⟩ := hpair k hk
  have hpart : ∀ s : Slot F (spinors.sites k), Unlab (F (spinors.sites k)[s.1]) s.2 →
      Unlab (F (spinors.sites k)[(partner s).1]) (partner s).2 ∧ partner s ≠ s ∧
        partner (partner s) = s :=
    fun s hs => ⟨(hP s hs).1, (hP s hs).2.1, (hP s hs).2.2.1⟩
  have hP' : ∀ s : Slot F (spinors.sites k), ∃ P : Matrix (SpinIdx S (spinors.sites k))
      (SpinIdx S (spinors.sites k)) ℂ, Unlab (F (spinors.sites k)[s.1]) s.2 →
        IsPairProjection F (spinors.sites k) s (partner s) P ∧
          P *ᵥ cSpinor spinors k = cSpinor spinors k := by
    intro s
    by_cases hs : Unlab (F (spinors.sites k)[s.1]) s.2
    · obtain ⟨P, hP1⟩ := (hP s hs).2.2.2
      exact ⟨P, fun _ => hP1⟩
    · exact ⟨0, fun h => absurd h hs⟩
  choose Pf hPf using hP'
  have hhom : ∀ a b : SpinIdx S (spinors.sites k), spinors.coeff k (idxList a) ≠ 0 →
      spinors.coeff k (idxList b) ≠ 0 → tot a = tot b := by
    intro a b ha hb
    have := Doubling.homogeneous_of_spinorsActual C spinors hsp k (idxList a) (idxList b)
      (validLetters_of_mem _ _ (idxList_mem a)) (validLetters_of_mem _ _ (idxList_mem b)) ha hb
    rwa [Doubling.sum_letterParities, Doubling.sum_letterParities] at this
  obtain ⟨recs, hgood, hnd, hcov, hlaw⟩ := block_recs Z (spinors.sites k) hpart LG
    (spinors.coeff k) hk hhom (hLG k) Pf hPf
  exact ⟨{
    recs := recs
    scalar := 1
    scalar_alg := isAlgebraic_one
    good := hgood
    nodup := hnd
    cover := hcov
    law := hlaw }⟩

/-- **(for Lemma 15.21), the transport (T).** -/
theorem transportStatement : TransportStatement := by
  intro L S conj C spinors hsp _ F Z hpair hlab
  classical
  obtain ⟨LG, hLG⟩ := hlab
  have hB : ∀ k, Nonempty (BlockOut spinors Z (slotPaired Z) (slotG Z LG) k) := by
    intro k
    by_cases h0 : cSpinor spinors k = 0
    · exact zero_block Z spinors (slotPaired Z) (slotG Z LG) k h0
    · exact nonzero_block Z spinors hsp hpair LG hLG k h0
  exact slotData_of_blocks spinors Z (slotPaired Z) (slotG Z LG) fun k => Classical.choice (hB k)

end SlotAlg

end Structure

end SymPlGH.Evaluation.Odd.Overlap
