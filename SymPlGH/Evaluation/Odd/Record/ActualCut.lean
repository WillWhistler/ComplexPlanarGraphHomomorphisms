module

public import SymPlGH.Evaluation.Odd.Record.Whole.WholeLiftsFinite
public import SymPlGH.Evaluation.Odd.Record.HullMarginals
public import SymPlGH.Evaluation.Odd.Record.LetterCentralAtoms
public import SymPlGH.Evaluation.Odd.Record.PhaseActionWhole
public import SymPlGH.Evaluation.Odd.Record.Support.SupportProjections
public import SymPlGH.Evaluation.Odd.Record.ComponentTransport
public import SymPlGH.Evaluation.Odd.Record.Piece.PieceChartsActual
public import SymPlGH.Evaluation.Odd.Record.Whole.WholeDictionary
public import SymPlGH.Evaluation.Odd.Record.MiddleCut

@[expose] public section

attribute [local simp] Function.swap

/-!
# The transport along the readers cut by a scalar passing the readers

Lemmas 15.17, 15.23 and 15.24 and Section 13.

Let `c` be a central idempotent passing the readers of the pieces (`c Θ_a = Θ_a c`), and cut the readers by `c`. A cut
reader is the reader cut on its left, and, passing it, also on its right; no letter needs to pass `c`. So the reader
passage and the bent cup of the cut readers are those of the readers cut by `c` on the left (`rpass_cutReaders`,
`pieceCup_cutReaders_left`), and the partial trace over a cut reader is the partial trace over the reader cut by `c` on
the right (`pieceTrR_cutReaders`). The adjoint bent cup absorbs the middle cut `1 ⊗ c 1` of the letter algebra as a
right cut (`oadj_pieceCup_middleCut`), so the partial trace commutes with a right cut (`pieceTrR_rcut`). The transport
through a piece at the cut readers is the transport at the readers cut by `c` on both sides (`transport_cutReaders`),
and the transport at the readers commutes with both cuts by `c`. Along a path, the two transports agree after both
cuts (`transportPath_cutReaders`).

At the atoms below a scalar `c`, a neutral map is fixed by both cuts by `c`. So the transport at the cut readers of an
actual neutral diagram at an atom below `c` is the cut of the transport at the uncut readers of a physical map, and it
is an actual neutral diagram again when the whole lifts, the uncut readers and their charts are physical
(`transportPath_mem_actDiag_cut`, `transportPathInv_mem_actDiag_cut`): the actual neutral diagrams below `c` do not
see the cut of the readers. Likewise for the charts cut by `c` (`LocalCharts.cutBy`), when the middle cut fixes the
cut charts (`middleCut_chart_of_reader`: so it does when the cut reader on the physical leg of a cut chart fixes it):
the chart of a path and the bend agree with those at the charts after the cut by `c` (`pathChart_cutBy`,
`bend_cutBy`), so below `c` the cut bend of a map agreeing after the cut with a physical map is the cut bend of that
map (`ocut_bend_cutBy_eq`), an actual neutral diagram when neutral (`ocut_bend_mem_actDiag_cut`), and the cut reader
words agree with the reader words after the cut (`ocut_readerWord_cutReaders_eq`).
-/

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open PlanarCounting.Statement (ExactFieldPresentation)

namespace RecordDatum.WholeLifts

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}

/-- A right cut passes a scalar multiple. -/
theorem rcut_smul {u v : List (Fin R.letters)} (k : R.Reg → L.K) (s : L.K) (f : R.OMap u v) :
    rcut laws k (s • f) = s • rcut laws k f := by
  unfold rcut
  rw [otensor_smul_left, ocast_smul]

variable {c : R.Reg → L.K} {p : ℕ} {base : Fin p → Fin R.letters}

/-- **The bent cup of a cut reader is the cut bent cup.** -/
theorem pieceCup_cutReaders_left (rd : R.PieceReaders base) (hc : R.IsCentral c) (a : Fin p) :
    pieceCup laws (cutReaders R c rd) a = ocut R c (pieceCup laws rd a) := by
  show ocomp laws (otensor laws (ocut R c (rd a)) (oid laws [R.dual (base a)])) (ocup laws (base a)) =
    ocut R c (ocomp laws (otensor laws (rd a) (oid laws [R.dual (base a)])) (ocup laws (base a)))
  rw [otensor_ocut_left laws hc, ← ocut_ocomp]

/-- Two cuts by a central idempotent around a composite with a bimodule map are one cut. -/
theorem ocomp_ocut_ocut_idem (hc : R.IsCentral c) (hcc : R.prod c c = c) {u v w : List (Fin R.letters)}
    {g : R.OMap v w} (hg : R.OBimod laws g) (f : R.OMap u v) :
    ocomp laws (ocut R c g) (ocut R c f) = ocut R c (ocomp laws g f) := by
  rw [ocomp_ocut_right laws hc _ _ (obimod_ocut hc hg).1 (obimod_ocut hc hg).2.1, ← ocut_ocomp, ocut_ocut laws, hcc]

variable {W : R.WholeLifts laws}

/-- **The reader passage of a cut reader is the cut reader passage.** -/
theorem rpass_cutReaders (rd : R.PieceReaders base) (hc : R.IsCentral c) (a : Fin p) (U : List W.T) :
    W.rpass (cutReaders R c rd) a U = ocut R c (W.rpass rd a U) := by
  show ocomp laws (otensor laws (ocut R c (rd a)) (oid laws (W.wword U))) (W.passWord (base a) U) =
    ocut R c (ocomp laws (otensor laws (rd a) (oid laws (W.wword U))) (W.passWord (base a) U))
  rw [otensor_ocut_left laws hc, ← ocut_ocomp]

/-- **A central element passes every bimodule map out of the empty word.** -/
theorem ocut_eq_rcut_of_nil_src (hc : R.IsCentral c) {v : List (Fin R.letters)} {f : R.OMap [] v}
    (hf : R.OBimod laws f) : ocut R c f = rcut laws c f := by
  rw [← ocomp_oid_right laws f, ← ocomp_ocut_right laws hc f (oid laws []) hf.1 hf.2.1,
    (rcut_eq_ocut_of_nil hc (obimod_oid laws [])).symm, ocomp_rcut hc f (oid laws []) hf.1 (obimod_oid laws [])]

variable {rd : R.PieceReaders base} (hc : R.IsCentral c) (hcR : ∀ a, ocut R c (rd a) = rcut laws c (rd a))
  (hcc : R.prod c c = c) (hcs : R.star c = c) (hrdb : ∀ a, R.OBimod laws (rd a))

include hc hcs hrdb in
/-- **The partial trace over a cut reader is the right cut of the partial trace over the reader**: the adjoint bent
cup ends on the empty word, so the cut on it is also a right cut. -/
theorem pieceTrR_cutReaders (a : Fin p) {X₀ X₁ : List (Fin R.letters)}
    {g : R.OMap (X₀ ++ [base a]) (X₁ ++ [base a])} (hg : R.OBimod laws g) :
    pieceTrR laws (cutReaders R c rd) a g = rcut laws c (pieceTrR laws rd a g) := by
  have hpc := obimod_pieceCup hrdb a
  have hH : oadj laws (pieceCup laws (cutReaders R c rd) a) = rcut laws c (oadj laws (pieceCup laws rd a)) := by
    rw [pieceCup_cutReaders_left rd hc a, oadj_ocut laws hc _ hpc.2.1, hcs]
    exact (rcut_eq_ocut_of_nil hc (obimod_oadj laws hpc)).symm
  unfold pieceTrR
  rw [hH, otensor_rcut_right, ← rcut_ocomp hc _ _ (obimod_ocast _ _ (obimod_ocomp
    (obimod_otensor hg (obimod_oid laws _)) (obimod_ocast _ _ (obimod_otensor (obimod_oid laws _)
      (obimod_ocup laws _))))), rcut_ocast]

include hc hcs hcR hrdb in
/-- **The adjoint bent cup of a piece absorbs the middle cut as a right cut**: `θ^* M_c = θ^* c` for the bent cup `θ`
of a reader passing `c`; the middle cut of `θ` is the bend of the right cut of the reader (`letterBend_rcut`), which is
its left cut, and on a map out of the empty word the two cuts agree. -/
theorem oadj_pieceCup_middleCut (a : Fin p) :
    ocomp laws (oadj laws (pieceCup laws rd a)) (middleCut laws (base a) c) =
      rcut laws c (oadj laws (pieceCup laws rd a)) := by
  have hpc := obimod_pieceCup hrdb a
  have hMs : oadj laws (middleCut laws (base a) c) = middleCut laws (base a) c := by
    unfold middleCut
    rw [oadj_otensor laws _ _ (obimod_oid laws _).2.2 (obimod_ocut hc (obimod_oid laws _)).2.1, oadj_oid,
      oadj_ocut laws hc _ (obimod_oid laws _).2.1, hcs, oadj_oid]
  have hM : ocomp laws (middleCut laws (base a) c) (pieceCup laws rd a) = rcut laws c (pieceCup laws rd a) := by
    have e1 : ocomp laws (middleCut laws (base a) c) (pieceCup laws rd a) =
        letterBend laws (base a) (rcut laws c (rd a)) := (letterBend_rcut hc (hrdb a)).symm
    have e2 : letterBend laws (base a) (ocut R c (rd a)) = ocut R c (pieceCup laws rd a) := by
      show ocomp laws (otensor laws (ocut R c (rd a)) (oid laws [R.dual (base a)])) (ocup laws (base a)) =
        ocut R c (ocomp laws (otensor laws (rd a) (oid laws [R.dual (base a)])) (ocup laws (base a)))
      rw [otensor_ocut_left laws hc, ← ocut_ocomp]
    rw [e1, ← hcR a, e2]
    exact ocut_eq_rcut_of_nil_src hc hpc
  calc ocomp laws (oadj laws (pieceCup laws rd a)) (middleCut laws (base a) c)
      = ocomp laws (oadj laws (pieceCup laws rd a)) (oadj laws (middleCut laws (base a) c)) := by rw [hMs]
    _ = oadj laws (ocomp laws (middleCut laws (base a) c) (pieceCup laws rd a)) := (oadj_ocomp laws _ _).symm
    _ = rcut laws c (oadj laws (pieceCup laws rd a)) := by rw [hM, oadj_rcut hc _ hpc.2.2, hcs]

include hc hcs hcR hrdb in
/-- **The partial trace over a reader commutes with a right cut** by a central element passing the reader: the right
cut beside the dual letter is the middle cut on the bent cup, which the adjoint bent cup absorbs as a right cut
(`oadj_pieceCup_middleCut`). -/
theorem pieceTrR_rcut (a : Fin p) {X₀ X₁ : List (Fin R.letters)} {g : R.OMap (X₀ ++ [base a]) (X₁ ++ [base a])}
    (hg : R.OBimod laws g) :
    pieceTrR laws rd a (rcut laws c g) = rcut laws c (pieceTrR laws rd a g) := by
  have hpc := obimod_pieceCup hrdb a
  have hcd : R.OBimod laws (ocut R c (oid laws [R.dual (base a)])) := obimod_ocut hc (obimod_oid laws _)
  have s1 : otensor laws (rcut laws c g) (oid laws [R.dual (base a)]) =
      ocomp laws (otensor laws (oid laws (X₁ ++ [base a])) (ocut R c (oid laws [R.dual (base a)])))
        (otensor laws g (oid laws [R.dual (base a)])) := by
    rw [otensor_rcut_left laws hc _ _ (leftLinear_oid laws _), otensor_ocomp_obimod laws _ _ _ _ hg hcd,
      ocomp_oid_left laws _ hg.1, ocomp_oid_right]
  have e1 : HEq (ocast R (u' := X₁ ++ [base a, R.dual (base a)]) (v' := X₁ ++ [base a, R.dual (base a)])
      (by simp) (by simp) (otensor laws (oid laws (X₁ ++ [base a])) (ocut R c (oid laws [R.dual (base a)]))))
      (otensor laws (oid laws X₁) (middleCut laws (base a) c)) := by
    refine (heq_ocast _ _ _).trans ?_
    rw [← otensor_oid_oid laws X₁ [base a]]
    exact heq_otensor_assoc _ _ _
  have s2 : ocomp laws (otensor laws (oid laws X₁) (oadj laws (pieceCup laws rd a)))
      (ocast R (u' := X₁ ++ [base a, R.dual (base a)]) (v' := X₁ ++ [base a, R.dual (base a)]) (by simp) (by simp)
        (otensor laws (oid laws (X₁ ++ [base a])) (ocut R c (oid laws [R.dual (base a)])))) =
      rcut laws c (otensor laws (oid laws X₁) (oadj laws (pieceCup laws rd a))) := by
    rw [eq_of_heq e1, otensor_ocomp_obimod laws _ _ _ _ (obimod_oid laws _) (obimod_oadj laws hpc), ocomp_oid_right,
      oadj_pieceCup_middleCut hc hcR hcs hrdb a, otensor_rcut_right]
  unfold pieceTrR
  rw [s1, ← ocomp_assoc, rcut_ocast, rcut_ocomp hc _ _ (obimod_ocast _ _ (obimod_ocomp
    (obimod_otensor hg (obimod_oid laws _)) (obimod_ocast _ _ (obimod_otensor (obimod_oid laws _)
      (obimod_ocup laws _))))), ← s2, ← ocomp_assoc, ← ocast_ocomp]

variable (hW : W.Laws)

omit hcR hrdb hcs in
include hc hcc in
/-- Both cuts by `c` applied twice are applied once. -/
theorem rcut_ocut_idem {u v : List (Fin R.letters)} (f : R.OMap u v) :
    rcut laws c (ocut R c (rcut laws c (ocut R c f))) = rcut laws c (ocut R c f) := by
  simp only [rcut_ocut laws hc, ocut_ocut laws, hcc, rcut_rcut hc hc]

include hc hcR hW hrdb in
/-- **The transport at the readers commutes with the left cut by `c`.** -/
theorem transport_ocut_cut (Ch : W.LocalCharts rd) (a : Fin p) {U U' : List W.T}
    (f : R.OMap (W.wword U) (W.wword U')) (hf : R.LeftLinear f) :
    W.transport Ch a (ocut R c f) = ocut R c (W.transport Ch a f) := by
  have hrc : rcut laws c (rd a) = ocut R c (rd a) :=
    (hcR a).symm
  have h1 : otensor laws (rd a) (ocut R c f) = ocut R c (otensor laws (rd a) f) := by
    rw [← otensor_rcut_left laws hc (rd a) f hf, hrc, otensor_ocut_left laws hc]
  have hrb := obimod_oadj laws (obimod_rpass hW hrdb a U')
  unfold transport
  rw [h1, ← ocut_ocomp, ocomp_ocut_right laws hc _ _ hrb.1 hrb.2.1, pieceTrR_ocut hrdb a hc, ocut_smul]

include hc hcR hcs hW hrdb in
/-- **The transport at the readers commutes with the right cut by `c`.** -/
theorem transport_rcut_cut (Ch : W.LocalCharts rd) (a : Fin p) {U U' : List W.T}
    {f : R.OMap (W.wword U) (W.wword U')} (hf : R.OBimod laws f) :
    W.transport Ch a (rcut laws c f) = rcut laws c (W.transport Ch a f) := by
  have hr := obimod_rpass hW hrdb a U
  have hra := obimod_oadj laws (obimod_rpass hW hrdb a U')
  have hrf := obimod_otensor (hrdb a) hf
  unfold transport
  rw [otensor_rcut_right, ← rcut_ocomp hc _ _ hr, ocomp_rcut hc _ _ hra.1 (obimod_ocomp hrf hr),
    pieceTrR_rcut hc hcR hcs hrdb a (obimod_ocomp hra (obimod_ocomp hrf hr)), rcut_smul]

include hc hcc hcs hW hrdb in
/-- **The transport at the cut readers is the transport at the readers cut on both sides**, for charts with the same
whole types. -/
theorem transport_cutReaders (Ch : W.LocalCharts (cutReaders R c rd)) (Ch' : W.LocalCharts rd)
    (hty : ∀ a, Ch.ty a = Ch'.ty a) (a : Fin p) {U U' : List W.T} {T : R.OMap (W.wword U) (W.wword U')}
    (hT : R.OBimod laws T) :
    W.transport Ch a T = rcut laws c (ocut R c (W.transport Ch' a T)) := by
  have hr := obimod_rpass hW hrdb a U
  have hra := obimod_oadj laws (obimod_rpass hW hrdb a U')
  have hrT := obimod_otensor (hrdb a) hT
  have hmid : ocomp laws (oadj laws (W.rpass (cutReaders R c rd) a U'))
      (ocomp laws (otensor laws (cutReaders R c rd a) T) (W.rpass (cutReaders R c rd) a U)) =
      ocut R c (ocomp laws (oadj laws (W.rpass rd a U')) (ocomp laws (otensor laws (rd a) T) (W.rpass rd a U))) := by
    rw [rpass_cutReaders rd hc, rpass_cutReaders rd hc, oadj_ocut laws hc _ (obimod_rpass hW hrdb a U').2.1,
      hcs]
    show ocomp laws (ocut R c (oadj laws (W.rpass rd a U')))
        (ocomp laws (otensor laws (ocut R c (rd a)) T) (ocut R c (W.rpass rd a U))) = _
    rw [otensor_ocut_left laws hc, ocomp_ocut_ocut_idem hc hcc hrT, ocomp_ocut_ocut_idem hc hcc hra]
  have hG := obimod_ocomp hra (obimod_ocomp hrT hr)
  unfold transport
  rw [hmid, pieceTrR_cutReaders hc hcs hrdb a (obimod_ocut hc hG), pieceTrR_ocut hrdb a hc, hty,
    ocut_smul, rcut_smul]

include hc hcR hcc hcs hW hrdb in
/-- **Along a path, the transports at the cut readers and at the readers agree after both cuts by `c`.** -/
theorem transportPath_cutReaders (Ch : W.LocalCharts (cutReaders R c rd)) (Ch' : W.LocalCharts rd)
    (hty : ∀ a, Ch.ty a = Ch'.ty a) (Lw : List (Fin p)) {U U' : List W.T} {T : R.OMap (W.wword U) (W.wword U')}
    (hT : R.OBimod laws T) :
    rcut laws c (ocut R c (W.transportPath Ch Lw T)) = rcut laws c (ocut R c (W.transportPath Ch' Lw T)) := by
  induction Lw with
  | nil => rfl
  | cons a Lw ih =>
    have hb : R.OBimod laws (W.transportPath Ch Lw T) :=
      obimod_transportPath hW (obimod_cutReaders hc hrdb) Lw hT
    have hb' : R.OBimod laws (W.transportPath Ch' Lw T) := obimod_transportPath hW hrdb Lw hT
    show rcut laws c (ocut R c (W.transport Ch a (W.transportPath Ch Lw T))) =
      rcut laws c (ocut R c (W.transport Ch' a (W.transportPath Ch' Lw T)))
    have step : ∀ P : R.OMap (W.wword U) (W.wword U'), R.OBimod laws P →
        W.transport Ch' a (rcut laws c (ocut R c P)) = rcut laws c (ocut R c (W.transport Ch' a P)) :=
      fun P hP => by
        rw [transport_rcut_cut hc hcR hcs hrdb hW Ch' a (obimod_ocut hc hP),
          transport_ocut_cut hc hcR hrdb hW Ch' a P hP.1]
    rw [transport_cutReaders hc hcc hcs hrdb hW Ch Ch' hty a hb, rcut_ocut_idem hc hcc, ← step _ hb, ih,
      step _ hb']


/-! ### The inverse transport -/

include hc hcR hrdb in
/-- **The bent cap of a cut reader is the cut bent cap**: the reader passes the cut to its right end, and on a map to
the empty word the two cuts agree. -/
theorem pieceCap_cutReaders_left (a : Fin p) : pieceCap laws (cutReaders R c rd) a = ocut R c (pieceCap laws rd a) := by
  have h1 : R.OBimod laws (otensor laws (oid laws [R.dual (base a)]) (rd a)) :=
    obimod_otensor (obimod_oid laws _) (hrdb a)
  show ocomp laws (ocap laws (base a)) (otensor laws (oid laws [R.dual (base a)]) (ocut R c (rd a))) =
    ocut R c (ocomp laws (ocap laws (base a)) (otensor laws (oid laws [R.dual (base a)]) (rd a)))
  rw [hcR a, otensor_rcut_right, ocomp_rcut hc _ _ (obimod_ocap laws _).1 h1]
  exact rcut_eq_ocut_of_nil hc (obimod_ocomp (obimod_ocap laws _) h1)

include hc hcR hcc hcs hrdb in
/-- **The partial trace over the mate of a cut reader is the cut partial trace over the mate of the reader.** -/
theorem pieceTrL_cutReaders (a : Fin p) {X₀ X₁ : List (Fin R.letters)}
    {g : R.OMap ([base a] ++ X₀) ([base a] ++ X₁)} (hg : R.OBimod laws g) :
    pieceTrL laws (cutReaders R c rd) a g = ocut R c (pieceTrL laws rd a g) := by
  have hpc := obimod_pieceCap hrdb a
  have hB := obimod_otensor (obimod_oid laws [R.dual (base a)]) hg
  unfold pieceTrL
  rw [pieceCap_cutReaders_left hc hcR hrdb a, oadj_ocut laws hc _ hpc.2.1, hcs, otensor_ocut_left laws hc,
    otensor_ocut_left laws hc,
    ← ocut_ocast, ocomp_ocut_right laws hc _ _ hB.1 hB.2.1, ← ocut_ocast,
    ocomp_ocut_ocut_idem hc hcc (obimod_otensor hpc (obimod_oid laws _)), ← ocut_ocast]

include hc hcR hrdb in
/-- The partial trace over the mate of a reader commutes with the left cut by `c`. -/
theorem pieceTrL_ocut_cut (a : Fin p) {X₀ X₁ : List (Fin R.letters)} {g : R.OMap ([base a] ++ X₀) ([base a] ++ X₁)}
    (hg : R.OBimod laws g) : pieceTrL laws rd a (ocut R c g) = ocut R c (pieceTrL laws rd a g) :=
  pieceTrL_ocut hrdb a hc hc (hcR a) g hg

include hc in
/-- **The partial trace over the mate of a reader commutes with a right cut.** -/
theorem pieceTrL_rcut (hrdb : ∀ a, R.OBimod laws (rd a)) (a : Fin p) {X₀ X₁ : List (Fin R.letters)}
    {g : R.OMap ([base a] ++ X₀) ([base a] ++ X₁)} (hg : R.OBimod laws g) :
    pieceTrL laws rd a (rcut laws c g) = rcut laws c (pieceTrL laws rd a g) := by
  have hpc := obimod_pieceCap hrdb a
  have hK := obimod_otensor (obimod_oadj laws hpc) (obimod_oid laws X₀)
  have hA := obimod_otensor hpc (obimod_oid laws X₁)
  unfold pieceTrL
  rw [otensor_rcut_right, ← rcut_ocomp hc _ _ (obimod_ocast _ _ hK), ← rcut_ocast, ocomp_rcut hc _ _ hA.1 ?_,
    rcut_ocast]
  exact obimod_ocast _ _ (obimod_ocomp (obimod_otensor (obimod_oid laws _) hg) (obimod_ocast _ _ hK))

include hc hcR hW hrdb in
/-- **The inverse transport at the readers commutes with the left cut by `c`.** -/
theorem transportInv_ocut_cut (Ch : W.LocalCharts rd) (a : Fin p) {U U' : List W.T}
    {g : R.OMap (W.wword U) (W.wword U')} (hg : R.OBimod laws g) :
    W.transportInv Ch a (ocut R c g) = ocut R c (W.transportInv Ch a g) := by
  have hr := obimod_rpass hW hrdb a U'
  have hra := obimod_oadj laws (obimod_rpass hW hrdb a U)
  have hgr := obimod_otensor hg (hrdb a)
  unfold transportInv
  rw [otensor_ocut_left laws hc, ← ocut_ocomp, ocomp_ocut_right laws hc _ _ hr.1 hr.2.1,
    pieceTrL_ocut_cut hc hcR hrdb a (obimod_ocomp hr (obimod_ocomp hgr hra)), ocut_smul]

include hc hcR hW hrdb in
/-- **The inverse transport at the readers commutes with the right cut by `c`.** -/
theorem transportInv_rcut_cut (Ch : W.LocalCharts rd) (a : Fin p) {U U' : List W.T}
    {g : R.OMap (W.wword U) (W.wword U')} (hg : R.OBimod laws g) :
    W.transportInv Ch a (rcut laws c g) = rcut laws c (W.transportInv Ch a g) := by
  have hr := obimod_rpass hW hrdb a U'
  have hra := obimod_oadj laws (obimod_rpass hW hrdb a U)
  have hgr := obimod_otensor hg (hrdb a)
  have hrc : rcut laws c (rd a) = ocut R c (rd a) :=
    (hcR a).symm
  have h1 : otensor laws (rcut laws c g) (rd a) = rcut laws c (otensor laws g (rd a)) := by
    rw [otensor_rcut_left laws hc g _ (hrdb a).1, ← hrc, otensor_rcut_right]
  unfold transportInv
  rw [h1, ← rcut_ocomp hc _ _ hra, ocomp_rcut hc _ _ hr.1 (obimod_ocomp hgr hra),
    pieceTrL_rcut hc hrdb a (obimod_ocomp hr (obimod_ocomp hgr hra)), rcut_smul]

include hc hcR hcc hcs hW hrdb in
/-- **The inverse transport at the cut readers is the inverse transport at the readers cut on both sides.** -/
theorem transportInv_cutReaders (Ch : W.LocalCharts (cutReaders R c rd)) (Ch' : W.LocalCharts rd)
    (hty : ∀ a, Ch.ty a = Ch'.ty a) (a : Fin p) {U U' : List W.T} {g : R.OMap (W.wword U) (W.wword U')}
    (hg : R.OBimod laws g) :
    W.transportInv Ch a g = ocut R c (rcut laws c (W.transportInv Ch' a g)) := by
  have hr := obimod_rpass hW hrdb a U'
  have hra := obimod_oadj laws (obimod_rpass hW hrdb a U)
  have hgr := obimod_otensor (obimod_rcut hc hg) (hrdb a)
  have hmid : ocomp laws (W.rpass (cutReaders R c rd) a U')
      (ocomp laws (otensor laws g (cutReaders R c rd a)) (oadj laws (W.rpass (cutReaders R c rd) a U))) =
      ocut R c (ocomp laws (W.rpass rd a U') (ocomp laws (otensor laws (rcut laws c g) (rd a))
        (oadj laws (W.rpass rd a U)))) := by
    rw [rpass_cutReaders rd hc, rpass_cutReaders rd hc, oadj_ocut laws hc _ (obimod_rpass hW hrdb a U).2.1,
      hcs]
    show ocomp laws (ocut R c (W.rpass rd a U'))
        (ocomp laws (otensor laws g (ocut R c (rd a))) (ocut R c (oadj laws (W.rpass rd a U)))) = _
    rw [← otensor_rcut_left laws hc g _ (hrdb a).1, ocomp_ocut_right laws hc _ _ hgr.1 hgr.2.1,
      ocomp_ocut_ocut_idem hc hcc hr]
  unfold transportInv
  rw [hmid, pieceTrL_cutReaders hc hcR hcc hcs hrdb a (obimod_ocut hc (obimod_ocomp hr (obimod_ocomp hgr hra))),
    pieceTrL_ocut_cut hc hcR hrdb a (obimod_ocomp hr (obimod_ocomp hgr hra)), ocut_ocut laws, hcc, hty, ← ocut_smul]
  exact congrArg (ocut R c) (transportInv_rcut_cut hc hcR hrdb hW Ch' a hg)

include hc hcR hW hrdb in
/-- The inverse transport at the readers along a path commutes with both cuts by `c`. -/
theorem transportPathInv_cuts (Ch : W.LocalCharts rd) (Lw : List (Fin p)) {U U' : List W.T}
    {g : R.OMap (W.wword U) (W.wword U')} (hg : R.OBimod laws g) :
    W.transportPathInv Ch Lw (ocut R c (rcut laws c g)) = ocut R c (rcut laws c (W.transportPathInv Ch Lw g)) := by
  induction Lw generalizing g with
  | nil => rfl
  | cons a Lw ih =>
    show W.transportPathInv Ch Lw (W.transportInv Ch a (ocut R c (rcut laws c g))) =
      ocut R c (rcut laws c (W.transportPathInv Ch Lw (W.transportInv Ch a g)))
    rw [transportInv_ocut_cut hc hcR hrdb hW Ch a (obimod_rcut hc hg), transportInv_rcut_cut hc hcR hrdb hW Ch a hg,
      ih (obimod_transportInv hW hrdb a hg)]

include hc hcR hcc hcs hW hrdb in
/-- **Along a path, the inverse transports at the cut readers and at the readers agree after both cuts by `c`.** -/
theorem transportPathInv_cutReaders (Ch : W.LocalCharts (cutReaders R c rd)) (Ch' : W.LocalCharts rd)
    (hty : ∀ a, Ch.ty a = Ch'.ty a) (Lw : List (Fin p)) {U U' : List W.T} {g : R.OMap (W.wword U) (W.wword U')}
    (hg : R.OBimod laws g) :
    ocut R c (rcut laws c (W.transportPathInv Ch Lw g)) = ocut R c (rcut laws c (W.transportPathInv Ch' Lw g)) := by
  induction Lw generalizing g with
  | nil => rfl
  | cons a Lw ih =>
    show ocut R c (rcut laws c (W.transportPathInv Ch Lw (W.transportInv Ch a g))) =
      ocut R c (rcut laws c (W.transportPathInv Ch' Lw (W.transportInv Ch' a g)))
    rw [ih (obimod_transportInv hW (obimod_cutReaders hc hrdb) a hg),
      transportInv_cutReaders hc hcR hcc hcs hrdb hW Ch Ch' hty a hg,
      transportPathInv_cuts hc hcR hrdb hW Ch' Lw (obimod_transportInv hW hrdb a hg)]
    simp only [rcut_ocut laws hc, ocut_ocut laws, hcc, rcut_rcut hc hc]

variable {q : ℕ} {CL : RecordCodeLegs R laws q} {X : LegGens R q}

include hc hcR hcc hcs hW hrdb in
/-- **The transport at the cut readers of an actual neutral diagram at an atom below a scalar `c` is an actual neutral
diagram** when it is neutral, the whole lifts, the readers and the charts `Ch'` of the same whole types being physical:
the cut at the end atom moves to the start (`transportPath_ocut`), both cuts by `c` fix the neutral transport, and the
transports at the cut and the uncut readers agree after both cuts (`transportPath_cutReaders`). -/
theorem transportPath_mem_actDiag_cut (hcS : W.Scalar c) (Ch : W.LocalCharts (cutReaders R c rd))
    (Ch' : W.LocalCharts rd) (hty : ∀ a, Ch.ty a = Ch'.ty a) (hA : W.Actual CL X Ch')
    (hrdadj : ∀ a, oadj laws (rd a) = rd a) (Lw : List (Fin p)) {e k : W.Atom}
    (hek : W.trm (cutReaders R c rd) e Lw = some k) (he : R.prod e.1 c = e.1) {U U' : List W.T}
    {f : R.OMap (W.wword U) (W.wword U')} (hf : f ∈ W.actDiag CL X k.1 U U')
    (hneu : W.NeutralMap (W.transportPath Ch Lw f)) : W.transportPath Ch Lw f ∈ W.actDiag CL X e.1 U U' := by
  obtain ⟨-, T, hT, hTb, rfl⟩ := hf
  have hrdc : ∀ a, R.OBimod laws (cutReaders R c rd a) := obimod_cutReaders hc hrdb
  have hec : R.prod c e.1 = e.1 := by rw [prod_comm_of_central hc]; exact he
  set F := W.transportPath Ch Lw (ocut R k.1 T) with hFdef
  set M := W.transportPath Ch' Lw T with hMdef
  have hM : R.OBimod laws M := obimod_transportPath hW hrdb Lw hTb
  have hP := obimod_projWord hW U
  have hF1 : F = ocut R e.1 (W.transportPath Ch Lw T) := transportPath_ocut hW hrdc Lw hek T hTb
  have hFb : R.OBimod laws F := hneu.1
  have hFP : ocomp laws F (W.projWord U) = F := ocomp_projWord_of_neutral hW hneu
  -- both cuts by `c` fix the neutral transport
  have hFr : rcut laws c F = F := by
    conv_lhs => rw [← hFP]
    rw [← ocomp_rcut hc F _ hFb.1 hP, ← projWord_ocut_eq_rcut W hW hcS U,
      ocomp_ocut_right laws hc _ _ hFb.1 hFb.2.1, hFP, hF1, ocut_ocut laws, hec]
  have hFo : ocut R c F = F := by rw [hF1, ocut_ocut laws, hec]
  have hFM : F = ocut R e.1 (rcut laws c M) := by
    calc F = ocut R c (rcut laws c F) := by rw [hFr, hFo]
      _ = ocut R e.1 (rcut laws c (W.transportPath Ch Lw T)) := by
        rw [hF1, rcut_ocut laws e.2.1.1, ocut_ocut laws, hec]
      _ = ocut R e.1 (rcut laws c (ocut R c (W.transportPath Ch Lw T))) := by
        rw [rcut_ocut laws hc, ocut_ocut laws, he]
      _ = ocut R e.1 (rcut laws c (ocut R c M)) := by
        rw [transportPath_cutReaders hc hcR hcc hcs hrdb hW Ch Ch' hty Lw hTb]
      _ = ocut R e.1 (rcut laws c M) := by
        rw [rcut_ocut laws hc, ocut_ocut laws, he]
  refine ⟨hneu, ocomp laws M (W.projWord U),
    opinHolds_ocomp (opinHolds_transportPath hA hW hrdb hrdadj Lw hT) (opinHolds_projWord_of_actual hA U),
    obimod_ocomp hM hP, ?_⟩
  show F = ocut R e.1 (ocomp laws M (W.projWord U))
  calc F = ocomp laws F (W.projWord U) := hFP.symm
    _ = ocut R e.1 (ocomp laws (rcut laws c M) (W.projWord U)) := by rw [hFM, ← ocut_ocomp]
    _ = ocut R e.1 (ocomp laws M (W.projWord U)) := by
      rw [← rcut_ocomp hc _ _ hP, ← ocomp_rcut hc M _ hM.1 hP, ← projWord_ocut_eq_rcut W hW hcS U,
        ocomp_ocut_right laws hc _ _ hM.1 hM.2.1, ocut_ocut laws, he]

include hc hcR hcc hcs hW hrdb in
/-- **The inverse transport at the cut readers of an actual neutral diagram at an atom below a scalar `c` is an actual
neutral diagram at the end atom** when it is neutral and the end atom lies below `c`, the whole lifts, the readers and
the charts `Ch'` of the same whole types being physical (`transportPathInv_cutReaders`). -/
theorem transportPathInv_mem_actDiag_cut (hcS : W.Scalar c) (Ch : W.LocalCharts (cutReaders R c rd))
    (Ch' : W.LocalCharts rd) (hty : ∀ a, Ch.ty a = Ch'.ty a) (hA : W.Actual CL X Ch')
    (hrdadj : ∀ a, oadj laws (rd a) = rd a) (Lw : List (Fin p)) {e k : W.Atom}
    (hek : W.trm (cutReaders R c rd) e Lw = some k) (hk : R.prod k.1 c = k.1) {U U' : List W.T}
    {g : R.OMap (W.wword U) (W.wword U')} (hg : g ∈ W.actDiag CL X e.1 U U')
    (hneu : W.NeutralMap (W.transportPathInv Ch Lw g)) : W.transportPathInv Ch Lw g ∈ W.actDiag CL X k.1 U U' := by
  obtain ⟨-, T, hT, hTb, rfl⟩ := hg
  have hrdc : ∀ a, R.OBimod laws (cutReaders R c rd a) := obimod_cutReaders hc hrdb
  have hkc : R.prod c k.1 = k.1 := by rw [prod_comm_of_central hc]; exact hk
  set F := W.transportPathInv Ch Lw (ocut R e.1 T) with hFdef
  set M := W.transportPathInv Ch' Lw T with hMdef
  have hM : R.OBimod laws M := obimod_transportPathInv hW hrdb Lw hTb
  have hP := obimod_projWord hW U
  have hF1 : F = ocut R k.1 (W.transportPathInv Ch Lw T) := transportPathInv_ocut hW hrdc Lw hek T hTb
  have hFb : R.OBimod laws F := hneu.1
  have hFP : ocomp laws F (W.projWord U) = F := ocomp_projWord_of_neutral hW hneu
  have hFr : rcut laws c F = F := by
    conv_lhs => rw [← hFP]
    rw [← ocomp_rcut hc F _ hFb.1 hP, ← projWord_ocut_eq_rcut W hW hcS U,
      ocomp_ocut_right laws hc _ _ hFb.1 hFb.2.1, hFP, hF1, ocut_ocut laws, hkc]
  have hFo : ocut R c F = F := by rw [hF1, ocut_ocut laws, hkc]
  have hFM : F = ocut R k.1 (rcut laws c M) := by
    calc F = ocut R c (rcut laws c F) := by rw [hFr, hFo]
      _ = ocut R k.1 (ocut R c (rcut laws c (W.transportPathInv Ch Lw T))) := by
        rw [hF1, rcut_ocut laws k.2.1.1, ocut_ocut laws, hkc, ocut_ocut laws, hk]
      _ = ocut R k.1 (ocut R c (rcut laws c M)) := by
        rw [transportPathInv_cutReaders hc hcR hcc hcs hrdb hW Ch Ch' hty Lw hTb]
      _ = ocut R k.1 (rcut laws c M) := by rw [ocut_ocut laws, hk]
  refine ⟨hneu, ocomp laws M (W.projWord U),
    opinHolds_ocomp (opinHolds_transportPathInv hA hW hrdb hrdadj Lw hT) (opinHolds_projWord_of_actual hA U),
    obimod_ocomp hM hP, ?_⟩
  show F = ocut R k.1 (ocomp laws M (W.projWord U))
  calc F = ocomp laws F (W.projWord U) := hFP.symm
    _ = ocut R k.1 (ocomp laws (rcut laws c M) (W.projWord U)) := by rw [hFM, ← ocut_ocomp]
    _ = ocut R k.1 (ocomp laws M (W.projWord U)) := by
      rw [← rcut_ocomp hc _ _ hP, ← ocomp_rcut hc M _ hM.1 hP, ← projWord_ocut_eq_rcut W hW hcS U,
        ocomp_ocut_right laws hc _ _ hM.1 hM.2.1, ocut_ocut laws, hk]

/-! ### The charts cut by `c` -/

include hW in
/-- The chart of a path is a bimodule map when the charts are. -/
theorem obimod_pathChart_of {Ch' : W.LocalCharts rd} (hch : ∀ a, R.OBimod laws (Ch'.chart a)) :
    ∀ U : List (Fin p), R.OBimod laws (W.pathChart Ch' U)
  | [] => obimod_oid laws []
  | a :: U => obimod_ocast _ _ (obimod_ocomp (obimod_otensor (obimod_oid laws _)
      (obimod_ocomp (obimod_otensor (obimod_pathChart_of hch U) (obimod_oid laws _))
        (obimod_oadj laws (obimod_passWord hW _ _))))
      (obimod_ocast _ _ (obimod_otensor (hch a) (obimod_oid laws _))))

include hc hcR hcc hrdb in
/-- **The middle cut fixes a map fixed by the cut reader on its physical leg**: `M_c (c Θ_a ⊗ 1) = c Θ_a ⊗ 1` for a
reader passing `c`, so `M_c x = x` when `(c Θ_a ⊗ 1) x = x`; for instance a chart of the readers cut by `c`
(`reader_chart`). -/
theorem middleCut_chart_of_reader (a : Fin p) {u : List (Fin R.letters)} {x : R.OMap u [base a, R.dual (base a)]}
    (hx : ocomp laws (otensor laws (ocut R c (rd a)) (oid laws [R.dual (base a)])) x = x) :
    ocomp laws (middleCut laws (base a) c) x = x := by
  have hcr := obimod_ocut hc (hrdb a)
  have hcd : R.OBimod laws (ocut R c (oid laws [R.dual (base a)])) := obimod_ocut hc (obimod_oid laws _)
  have e : ocomp laws (middleCut laws (base a) c) (otensor laws (ocut R c (rd a)) (oid laws [R.dual (base a)])) =
      otensor laws (ocut R c (rd a)) (oid laws [R.dual (base a)]) := by
    unfold middleCut
    rw [otensor_ocomp_obimod laws _ _ _ _ hcr hcd, ocomp_oid_left laws _ hcr.1, ocomp_oid_right,
      ← otensor_rcut_left laws hc _ _ (leftLinear_oid laws _), rcut_ocut laws hc, ← hcR a, ocut_ocut laws, hcc]
  rw [← hx, ocomp_assoc, e]

include hc in
/-- **The middle cut on the leading letter pair moves into the map read after it**: if `M_c x = x`, then
`(1_b ⊗ Y)(x ⊗ 1) = (1_b ⊗ c Y)(x ⊗ 1)`. -/
theorem otensor_oid_ocomp_middleCut {b : Fin R.letters} {u w Z : List (Fin R.letters)}
    (x : R.OMap u [b, R.dual b]) (hx : R.OBimod laws x) (hxM : ocomp laws (middleCut laws b c) x = x)
    (Y : R.OMap ([R.dual b] ++ w) Z) (hY : R.OBimod laws Y) :
    ocomp laws (otensor laws (oid laws [b]) Y)
        (ocast R rfl (List.append_assoc [b] [R.dual b] w) (otensor laws x (oid laws w))) =
      ocomp laws (otensor laws (oid laws [b]) (ocut R c Y))
        (ocast R rfl (List.append_assoc [b] [R.dual b] w) (otensor laws x (oid laws w))) := by
  have e : otensor laws (ocut R c (oid laws [R.dual b])) (oid laws w) = ocut R c (oid laws ([R.dual b] ++ w)) := by
    rw [otensor_ocut_left laws hc, otensor_oid_oid]
  have hMw : HEq (otensor laws (middleCut laws b c) (oid laws w))
      (otensor laws (oid laws [b]) (ocut R c (oid laws ([R.dual b] ++ w)))) :=
    (heq_otensor_assoc _ _ _).trans (heq_of_eq (congrArg (otensor laws (oid laws [b])) e))
  have eM : ocast R (List.append_assoc [b] [R.dual b] w) (List.append_assoc [b] [R.dual b] w)
      (otensor laws (middleCut laws b c) (oid laws w)) =
      otensor laws (oid laws [b]) (ocut R c (oid laws ([R.dual b] ++ w))) :=
    eq_of_heq ((heq_ocast _ _ _).trans hMw)
  have t1 : otensor laws (ocomp laws (middleCut laws b c) x) (oid laws w) =
      ocomp laws (otensor laws (middleCut laws b c) (oid laws w)) (otensor laws x (oid laws w)) := by
    rw [otensor_ocomp_obimod laws _ _ _ _ hx (obimod_oid laws _), ocomp_oid_right]
  calc ocomp laws (otensor laws (oid laws [b]) Y)
        (ocast R rfl (List.append_assoc [b] [R.dual b] w) (otensor laws x (oid laws w)))
      = ocomp laws (otensor laws (oid laws [b]) Y)
        (ocast R rfl (List.append_assoc [b] [R.dual b] w)
          (otensor laws (ocomp laws (middleCut laws b c) x) (oid laws w))) := by rw [hxM]
    _ = ocomp laws (otensor laws (oid laws [b]) Y)
        (ocomp laws (ocast R (List.append_assoc [b] [R.dual b] w) (List.append_assoc [b] [R.dual b] w)
            (otensor laws (middleCut laws b c) (oid laws w)))
          (ocast R rfl (List.append_assoc [b] [R.dual b] w) (otensor laws x (oid laws w)))) := by
        rw [t1, ocast_ocomp laws rfl (List.append_assoc [b] [R.dual b] w) (List.append_assoc [b] [R.dual b] w)]
    _ = ocomp laws (ocomp laws (otensor laws (oid laws [b]) Y)
          (otensor laws (oid laws [b]) (ocut R c (oid laws ([R.dual b] ++ w)))))
        (ocast R rfl (List.append_assoc [b] [R.dual b] w) (otensor laws x (oid laws w))) := by
        rw [eM, ocomp_assoc]
    _ = ocomp laws (otensor laws (oid laws [b]) (ocut R c Y))
        (ocast R rfl (List.append_assoc [b] [R.dual b] w) (otensor laws x (oid laws w))) := by
        rw [otensor_ocomp_obimod laws _ _ _ _ (obimod_oid laws _) hY, ocomp_oid_right,
          ocomp_ocut_right laws hc _ _ hY.1 hY.2.1, ocomp_oid_right]

include hc hcc hW in
/-- **The chart of a path at charts cut by `c`** of the same whole types agrees with the chart at the charts after the
cut by `c`, when the middle cut fixes the cut charts: the cut by `c` on the chart of the first piece moves through the
letter pair onto the chart of the rest of the path (`otensor_oid_ocomp_middleCut`). -/
theorem pathChart_cut_of (Ch' : W.LocalCharts rd) (hch : ∀ a, R.OBimod laws (Ch'.chart a))
    (chart : ∀ a, R.OMap (W.word (Ch'.ty a)) [base a, R.dual (base a)])
    (hchart : ∀ a, chart a = ocut R c (Ch'.chart a))
    (hM : ∀ a, ocomp laws (middleCut laws (base a) c) (chart a) = chart a) :
    ∀ U : List (Fin p),
      ocut R c (W.pathChart (rd := cutReaders R c rd) ⟨Ch'.ty, chart⟩ U) = ocut R c (W.pathChart Ch' U)
  | [] => rfl
  | a :: U => by
    have ih := pathChart_cut_of Ch' hch chart hchart hM U
    have hcb : ∀ a, R.OBimod laws (chart a) := fun a => by rw [hchart a]; exact obimod_ocut hc (hch a)
    have hcx : ocut R c (chart a) = chart a := by rw [hchart a, ocut_ocut laws, hcc]
    have hY : ∀ P : R.OMap (W.wword (U.map Ch'.ty)) (R.nflat base U), R.OBimod laws P →
        R.OBimod laws (ocomp laws (otensor laws P (oid laws [R.dual (base a)]))
          (oadj laws (W.passWord (R.dual (base a)) (U.map Ch'.ty)))) := fun P hP =>
      obimod_ocomp (obimod_otensor hP (obimod_oid laws _)) (obimod_oadj laws (obimod_passWord hW _ _))
    have hYc : ∀ P : R.OMap (W.wword (U.map Ch'.ty)) (R.nflat base U),
        ocut R c (ocomp laws (otensor laws P (oid laws [R.dual (base a)]))
          (oadj laws (W.passWord (R.dual (base a)) (U.map Ch'.ty)))) =
        ocomp laws (otensor laws (ocut R c P) (oid laws [R.dual (base a)]))
          (oadj laws (W.passWord (R.dual (base a)) (U.map Ch'.ty))) := fun P => by
      rw [ocut_ocomp, otensor_ocut_left laws hc]
    have hQ : ∀ P : R.OMap (W.wword (U.map Ch'.ty)) (R.nflat base U), R.OBimod laws P →
        ∀ x : R.OMap (W.word (Ch'.ty a)) [base a, R.dual (base a)],
        ocut R c (ocomp laws (otensor laws (oid laws [base a]) (ocomp laws
            (otensor laws P (oid laws [R.dual (base a)])) (oadj laws (W.passWord (R.dual (base a)) (U.map Ch'.ty)))))
          (ocast R rfl (List.append_assoc [base a] [R.dual (base a)] _)
            (otensor laws x (oid laws (W.wword (U.map Ch'.ty)))))) =
        ocomp laws (otensor laws (oid laws [base a]) (ocomp laws
            (otensor laws P (oid laws [R.dual (base a)])) (oadj laws (W.passWord (R.dual (base a)) (U.map Ch'.ty)))))
          (ocast R rfl (List.append_assoc [base a] [R.dual (base a)] _)
            (otensor laws (ocut R c x) (oid laws (W.wword (U.map Ch'.ty))))) := fun P hP x => by
      have hb := obimod_otensor (obimod_oid laws [base a]) (hY P hP)
      rw [← ocomp_ocut_right laws hc _ _ hb.1 hb.2.1, ocut_ocast, otensor_ocut_left laws hc]
    have hpc := obimod_pathChart_of hW (Ch' := (⟨Ch'.ty, chart⟩ : W.LocalCharts (cutReaders R c rd))) hcb U
    have hpu := obimod_pathChart_of hW hch U
    rw [pathChart, pathChart, ocut_ocast, ocut_ocast]
    refine congrArg (ocast R _ _) ?_
    show ocut R c (ocomp laws (otensor laws (oid laws [base a]) (ocomp laws
        (otensor laws (W.pathChart (rd := cutReaders R c rd) ⟨Ch'.ty, chart⟩ U) (oid laws [R.dual (base a)]))
          (oadj laws (W.passWord (R.dual (base a)) (U.map Ch'.ty)))))
        (ocast R rfl (List.append_assoc [base a] [R.dual (base a)] _)
          (otensor laws (chart a) (oid laws (W.wword (U.map Ch'.ty)))))) =
      ocut R c (ocomp laws (otensor laws (oid laws [base a]) (ocomp laws
        (otensor laws (W.pathChart Ch' U) (oid laws [R.dual (base a)]))
          (oadj laws (W.passWord (R.dual (base a)) (U.map Ch'.ty)))))
        (ocast R rfl (List.append_assoc [base a] [R.dual (base a)] _)
          (otensor laws (Ch'.chart a) (oid laws (W.wword (U.map Ch'.ty))))))
    rw [hQ _ hpc, hQ _ hpu, hcx, ← hchart a, otensor_oid_ocomp_middleCut hc (chart a) (hcb a) (hM a) _ (hY _ hpc),
      otensor_oid_ocomp_middleCut hc (chart a) (hcb a) (hM a) _ (hY _ hpu), hYc, hYc, ih]

include hc hcc hW in
/-- **The chart of a path at the charts cut by `c`** agrees with the chart at the charts after the cut by `c`, when
the middle cut fixes the cut charts. -/
theorem pathChart_cutBy (Ch' : W.LocalCharts rd) (hch : ∀ a, R.OBimod laws (Ch'.chart a))
    (hM : ∀ a, ocomp laws (middleCut laws (base a) c) (ocut R c (Ch'.chart a)) = ocut R c (Ch'.chart a))
    (U : List (Fin p)) : ocut R c (W.pathChart (Ch'.cutBy c) U) = ocut R c (W.pathChart Ch' U) :=
  pathChart_cut_of hc hcc hW Ch' hch _ (fun _ => rfl) hM U

include hc hcc hcs hW in
/-- **The bend at the cut charts agrees with the bend at the charts after the cut by `c`**, when the middle cut fixes
the cut charts. -/
theorem bend_cutBy (Ch' : W.LocalCharts rd) (hch : ∀ a, R.OBimod laws (Ch'.chart a))
    (hM : ∀ a, ocomp laws (middleCut laws (base a) c) (ocut R c (Ch'.chart a)) = ocut R c (Ch'.chart a))
    (U : List (Fin p)) (B : R.OMap (U.map base) (U.map base)) :
    ocut R c (W.bend (Ch'.cutBy c) U B) = ocut R c (W.bend Ch' U B) := by
  have hp := obimod_pathChart_of hW (Ch' := Ch'.cutBy c) (fun a => obimod_ocut hc (hch a)) U
  have hp' := obimod_pathChart_of hW hch U
  have k : ∀ {u v : List (Fin R.letters)} {X : R.OMap u v}, R.OBimod laws X →
      ocut R c (oadj laws X) = oadj laws (ocut R c X) := fun hX => by rw [oadj_ocut laws hc _ hX.2.1, hcs]
  have e : ocut R c (oadj laws (W.pathChart (Ch'.cutBy c) U)) = ocut R c (oadj laws (W.pathChart Ch' U)) := by
    rw [k hp, k hp', pathChart_cutBy hc hcc hW Ch' hch hM U]
    rfl
  unfold bend
  rw [ocut_ocomp, ocut_ocomp, e]
  rfl

/-- **The left cut passes the bend onto the bent map.** -/
theorem bend_ocut_of {Ch : W.LocalCharts rd} (hp : ∀ U, R.OBimod laws (W.pathChart Ch U)) (hcC : R.IsCentral c)
    (U : List (Fin p)) (B : R.OMap (U.map base) (U.map base)) :
    ocut R c (W.bend Ch U B) = W.bend Ch U (ocut R c B) := by
  have hP := obimod_oadj laws (hp U)
  unfold bend unbendMap
  rw [← ocomp_ocut_right laws hcC _ _ hP.1 hP.2.1, ocut_ocast, ocut_ocomp, otensor_ocut_left laws hcC]

include hW in
/-- The chart of a path is physical with its adjoint when the whole lifts and the charts are. -/
theorem opinAdj_pathChart_of {q : ℕ} {CL : RecordCodeLegs R laws q} {X : LegGens R q} {Ch' : W.LocalCharts rd}
    (hA : W.Actual CL X Ch') (hch : ∀ a, R.OBimod laws (Ch'.chart a)) :
    ∀ U : List (Fin p), OPinAdj CL X (W.pathChart Ch' U)
  | [] => OPinAdj.oid []
  | a :: U => OPinAdj.ocast _ _ (OPinAdj.ocomp
      (OPinAdj.otensor (OPinAdj.oid _)
        (OPinAdj.ocomp (OPinAdj.otensor (opinAdj_pathChart_of hA hch U) (OPinAdj.oid _)
            (obimod_pathChart_of hW hch U) (obimod_oid laws _))
          (OPinAdj.oadj (opinAdj_passWord hA hW _ _) (W.obimod_passWord hW _ _).1))
        (obimod_oid laws _)
        (obimod_ocomp (obimod_otensor (obimod_pathChart_of hW hch U) (obimod_oid laws _))
          (obimod_oadj laws (W.obimod_passWord hW _ _))))
      (OPinAdj.ocast _ _ (OPinAdj.otensor ⟨hA.chart a, hA.chart_adj a⟩ (OPinAdj.oid _) (hch a)
        (obimod_oid laws _))))

include hc hcc hcs hW in
/-- **Below `c`, the cut bend at the cut charts is the cut bend at the charts of a map agreeing after the cut by `c`**
(`bend_cutBy`, `bend_ocut_of`), when the middle cut fixes the cut charts. -/
theorem ocut_bend_cutBy_eq (Ch' : W.LocalCharts rd) (hch : ∀ a, R.OBimod laws (Ch'.chart a))
    (hM : ∀ a, ocomp laws (middleCut laws (base a) c) (ocut R c (Ch'.chart a)) = ocut R c (Ch'.chart a))
    (U : List (Fin p))
    {B B' : R.OMap (U.map base) (U.map base)} (hBB : ocut R c B = ocut R c B') (e : W.Atom)
    (he : R.prod e.1 c = e.1) : ocut R e.1 (W.bend (Ch'.cutBy c) U B) = ocut R e.1 (W.bend Ch' U B') := by
  have hp' := obimod_pathChart_of hW hch
  have h1 : ∀ {u v : List (Fin R.letters)} (Y : R.OMap u v), ocut R e.1 Y = ocut R e.1 (ocut R c Y) := fun Y => by
    rw [ocut_ocut laws, he]
  rw [h1, bend_cutBy hc hcc hcs hW Ch' hch hM U B, bend_ocut_of hp' hc, hBB, ← bend_ocut_of hp' hc]
  exact (h1 _).symm

include hW in
/-- **The bend of a bimodule map physical with its adjoint at charts physical with their adjoints** is a physical
bimodule map, when the whole lifts are physical. -/
theorem opinHolds_bend_of {q : ℕ} {CL : RecordCodeLegs R laws q} {X : LegGens R q} {Ch' : W.LocalCharts rd}
    (hA : W.Actual CL X Ch') (hch : ∀ a, R.OBimod laws (Ch'.chart a)) (U : List (Fin p))
    {B' : R.OMap (U.map base) (U.map base)} (hB' : OPinAdj CL X B') (hB'b : R.OBimod laws B') :
    OPinHolds CL X (W.bend Ch' U B') ∧ R.OBimod laws (W.bend Ch' U B') := by
  refine ⟨opinHolds_ocomp (opinAdj_pathChart_of hW hA hch U).2 (opinHolds_ocast _ _ (opinAdj_unbendMap _ hB' hB'b).1),
    ?_⟩
  unfold bend
  exact obimod_ocomp (obimod_oadj laws (obimod_pathChart_of hW hch U)) (obimod_ocast _ _ (obimod_ocomp
    (obimod_otensor hB'b (obimod_oid laws _)) (obimod_cupWord laws _)))

include hc hcR hcc hrdb in
/-- **The cut readers of a word agree with the readers after the cut by `c`.** -/
theorem ocut_readerWord_cutReaders_eq (U : List (Fin p)) :
    ocut R c (readerWord laws (cutReaders R c rd) U) = ocut R c (readerWord laws rd U) := by
  cases U with
  | nil => rfl
  | cons a U =>
    rw [readerWord_cutReaders_cons hc hcc hrdb hcR a U, ocut_ocut laws, hcc]

end RecordDatum.WholeLifts

end SymPlGH.Evaluation.Odd.Record
