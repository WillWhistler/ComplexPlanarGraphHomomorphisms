module

public import SymPlGH.Evaluation.Odd.Fine.ExchangeAgree
public import SymPlGH.Evaluation.Odd.Structure.ShorePairCode
public import SymPlGH.Evaluation.Odd.Structure.ShoreVacuumProducers

/-!
# The cut self-exchanges of the S-hosts are the native fine self-exchanges on the total-zero and vacuum ranges
(Section 15)

Lemma 15.16 (on matching corners the neutral crossing through a fine probe is the native one), at the words `D D`
and `P_0 D` of each fine strand: the self-exchange of the S-host of each shore (the self-exchange of the fine family of
the shore matrices, conjugated at the mirror shore) and the native self-exchange of the fine code data have the same
cuts by the total-zero pair and by the vacuum.

* `cornerPair_native_left`, `cornerPair_native_right`: `(1 ⊗ P_DD) c_r (P_DD ⊗ 1)` with `r` the self-exchange of the
  S-host is the same with `r` the native self-exchange (conjugated at the mirror shore, with the conjugate `P̄_DD`);
* `cornerOne_native_left`, `cornerOne_native_right`: the same for `(1 ⊗ P_0) r (P_0 ⊗ 1)`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd

open Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Fine
  SymPlGH.Evaluation.Odd.Structure SymPlGH.TwoSorted

namespace OddSupportPair.ShoreMatrices

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀}
  {period : ℕ} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {charts : DoubleHadamardCharts D.presentation pair.rightSupport pair.leftSupport}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (M : pair.ShoreMatrices C finite charts)
  (d : FineCodeData M.X charts.right charts.left)

/-- The one-site family of the shore `i` is the shore of the code family. -/
theorem family_site (i : Bool) : (fun _ : Fin 1 => M.family.shore i) = fun _ : Fin 1 => d.F.shore i := by
  rw [M.family_shore, d.shore]

/-- **The cut of the cable of the self-exchange of the left S-host by `P_DD` is that of the native self-exchange**
(Lemma 15.16 at `D_L D_L`). -/
theorem cornerPair_native_left :
    cornerPairMat M.leftSide.r (M.leftPDD d).P = cornerPairMat (d.exch false false) (M.leftPDD d).P :=
  have : Nonempty (FineProbeLabel pair.rightSupport pair.leftSupport false) := ‹Nonempty pair.rightSupport›
  d.exchange_pairAgree false (M.family_site d false) (M.family_chart_eq d false) rfl rfl
    (M.family.exchange false false) (d.F.exchange false false)

/-- **The cut of the cable of the self-exchange of the mirror S-host by `P̄_DD` is that of the conjugate native
self-exchange** (Lemma 15.16 at `D_R D_R`, conjugated). -/
theorem cornerPair_native_right :
    cornerPairMat M.rightSide.r (M.rightPDD d).P = cornerPairMat ((d.exch true true).map star) (M.rightPDD d).P := by
  have : Nonempty (FineProbeLabel pair.rightSupport pair.leftSupport true) := ‹Nonempty pair.leftSupport›
  have h := congrArg (fun A => A.map star) (d.exchange_pairAgree true (M.family_site d true)
    (M.family_chart_eq d true) rfl rfl (M.family.exchange true true) (d.F.exchange true true))
  simp only [cornerPairMat_map_star] at h
  exact h

/-- The vacuum projection has real entries. -/
theorem vacuumProj_map_star (i : Bool) : (d.vacuumProj i).map star = d.vacuumProj i := by
  ext a b
  exact d.vacuumProj_real i a b

/-- **The cut of the self-exchange of the left S-host by the vacuum is that of the native self-exchange**
(Lemma 15.16 at `P_0 D_L`). -/
theorem cornerOne_native_left :
    cornerOneMat M.leftSide.r (d.vacuumProj false) = cornerOneMat (d.exch false false) (d.vacuumProj false) :=
  have : Nonempty (FineProbeLabel pair.rightSupport pair.leftSupport false) := ‹Nonempty pair.rightSupport›
  d.exchange_vacAgree false (M.family_site d false) (M.family_chart_eq d false) rfl rfl
    (M.family.exchange false false) (d.F.exchange false false)

/-- **The cut of the self-exchange of the mirror S-host by the vacuum is that of the conjugate native self-exchange**
(Lemma 15.16 at `P_0 D_R`, conjugated). -/
theorem cornerOne_native_right :
    cornerOneMat M.rightSide.r (d.vacuumProj true) =
      cornerOneMat ((d.exch true true).map star) (d.vacuumProj true) := by
  have : Nonempty (FineProbeLabel pair.rightSupport pair.leftSupport true) := ‹Nonempty pair.leftSupport›
  have h0 := d.exchange_vacAgree true (M.family_site d true) (M.family_chart_eq d true) rfl rfl
    (M.family.exchange true true) (d.F.exchange true true)
  calc cornerOneMat M.rightSide.r (d.vacuumProj true) =
        cornerOneMat ((M.family.exchange true true).exchange.map star) ((d.vacuumProj true).map star) := by
        rw [M.vacuumProj_map_star d]
    _ = (cornerOneMat (M.family.exchange true true).exchange (d.vacuumProj true)).map star :=
        (cornerOneMat_map_star _ _).symm
    _ = (cornerOneMat (d.F.exchange true true).exchange (d.vacuumProj true)).map star := by rw [h0]
    _ = cornerOneMat ((d.exch true true).map star) ((d.vacuumProj true).map star) := cornerOneMat_map_star _ _
    _ = _ := by rw [M.vacuumProj_map_star d]

end OddSupportPair.ShoreMatrices

end SymPlGH.Evaluation.Odd
