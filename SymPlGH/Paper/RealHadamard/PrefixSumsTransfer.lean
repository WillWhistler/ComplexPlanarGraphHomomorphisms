module

public import SymPlGH.Paper.RealHadamard.PrefixSumsTransferProgram
public import SymPlGH.Paper.RealHadamard.PrefixSumsStageProgramLabel
public import SymPlGH.Paper.RealHadamard.PrefixSumsIndexProgram
public import SymPlGH.Paper.RealHadamard.PrefixSumsTransferPairing

/-!
# The transfer to original components: a direct pairing with the added factors

For Lemma 49.4: the transfer to the original components passing the lift with a sorted sheet, when
the residual edge `C` of the primary reduction is a sign Hadamard matrix, the nonzero degree fields `f_j`
are constant on the whole shore and odd degrees have identically zero moments; this gives a direct pairing
even with the added factors.

An original sorted edge `A` passes Lift with zero sheet `D` (`SortedLiftData`); a pinned primary
split of `D` has residual block a real Hadamard matrix `H` and scalar degree fields
(`ScalarSplit`); odd degrees have vanishing zero-word moments. Then the native witnesses of every
coordinate of the value of `A` on plane two-sorted inputs (`sortedWitnesses`) have a direct
pairing (`realHadamard_transfer`). The colourings are read through the recoding of the original
colours (word bits in the dual-tree order, core labels in reverse elimination order, class
indices last), and the prefix sums are computed stage by stage (`stageProgram_prefixValue`).
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Paper.RealHadamard

open PlanarCounting.Statement SymPlGH.TwoSorted SymPlGH.Paper.Witnesses SymPlGH.Paper.Example

variable {F : ExactFieldPresentation} {l r l' r' e q m n : ℕ} {A : Fin l → Fin r → F.K}
  {D : TwinPhaseCompletionData F l' r' q q} {row column : Fin q ≃ Fin m × Fin n}
  {H : Matrix (Fin n) (Fin n) ℤ}

/-- **The transfer of Lemma 49.4** (with Section 20, Theorem 11.1, Lemma 48.1 and Theorem 48.2). Let an
original sorted edge `A` pass Lift with zero sheet `D`, let a pinned
primary split of `D` have the real Hadamard matrix `H` as residual block and scalar degree fields
at free vertices, and let odd degrees have vanishing zero-word moments on both shores. Then for
every coordinate `j` the native witnesses of the value of `A` on plane two-sorted inputs have a
direct pairing: polynomial-time partner, rank and unrank maps. -/
theorem realHadamard_transfer (S : SortedLiftData F A D e) (SP : ScalarSplit D row column H)
    (hH : IsRealHadamard H) (hq : 0 < q)
    (hodd : ∀ d, Odd d → ∀ c, zeroMoment D.leftClass D.leftPhase c d = 0 ∧
      zeroMoment D.rightClass D.rightPhase c d = 0)
    (j : Fin F.dimension) :
    Nonempty (DirectPairing publicInputBits sortedWitnessBits (sortedWitnesses A j true)
      (sortedWitnesses A j false)) :=
  sortedWitnesses_directPairing S j
    (stageProgram e q (wordProgram S SP hH ⟨0, hq⟩) (labelProgram S SP hH ⟨0, hq⟩)
      (indexProgram S ⟨0, hq⟩))
    (fun g u hu => stageProgram_prefixValue S SP hH ⟨0, hq⟩ hodd _ _ _
      (wordProgram_run S SP hH ⟨0, hq⟩) (labelProgram_run S SP hH ⟨0, hq⟩)
      (indexProgram_run S ⟨0, hq⟩) g u hu)

end SymPlGH.Paper.RealHadamard
