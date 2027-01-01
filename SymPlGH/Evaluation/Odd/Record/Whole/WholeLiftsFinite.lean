module

public import SymPlGH.Evaluation.Odd.Record.Whole.WholeNeutral
public import SymPlGH.Evaluation.Odd.Record.PinnedPowers
public import SymPlGH.Evaluation.Odd.Record.PinnedAdjoint
public import SymPlGH.Evaluation.Odd.Record.Opened.OpenedCuts
public import SymPlGH.Evaluation.Odd.Record.Opened.OpenedCutsOn
public import SymPlGH.Evaluation.Odd.Record.Opened.OpenedCalculus
public import SymPlGH.Evaluation.Odd.Record.ProjWord
public import SymPlGH.Evaluation.Odd.Record.VerificationAssembly

/-!
# The actual neutral diagrams at a member and their finite type

Lemma 17.24 (finitely many rays at a fixed boundary), Lemmas 15.16 and 15.17 (the actual maps
and the powers rule), Lemma 15.19.

The whole lifts, the readers of the pieces and their local charts are actual (`WholeLifts.Actual`): each is, with its
adjoint, a map physical at fixed leg values. The actual neutral diagrams at a support `e` (`actDiag`) are the neutral
maps that are the cut by `e` of one physical map; their span (`actSpan`) is the space read at a member. At a fixed
boundary the actual neutral diagrams lie on finitely many rays (`rays_finite_actDiag`), so the span is spanned by
finitely many of them (`actSpan_fg`). Two powers of the Gram of the chart of a piece are proportional when the charts
and their adjoints are physical (`WholeLifts.hpow_of_chart`), in particular for actual whole lifts (`WholeLifts.hpow`),
the input of the normalization of the chart.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix SymPlGH.TwoSorted SymPlGH.Decision.Spaces
open PlanarCounting.Statement (ExactFieldPresentation)

namespace RecordDatum

namespace WholeLifts

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} (W : R.WholeLifts laws) {q : ℕ}
  (CL : RecordCodeLegs R laws q) (X : LegGens R q) {p : ℕ} {base : Fin p → Fin R.letters}
  {rd : R.PieceReaders base} (Ch : W.LocalCharts rd)

/-- **The whole lifts, the readers of the pieces and their charts are actual** (Lemmas 13.28 and 15.16): each of them
and its adjoint is physical at fixed leg values. -/
structure Actual : Prop where
  proj : ∀ t, OPinHolds CL X (W.proj t)
  mul : ∀ t, OPinHolds CL X (W.mul t)
  mul_adj : ∀ t, OPinHolds CL X (oadj laws (W.mul t))
  unit : ∀ t, OPinHolds CL X (W.unit t)
  unit_adj : ∀ t, OPinHolds CL X (oadj laws (W.unit t))
  pass : ∀ t c, OPinHolds CL X (W.pass t c)
  pass_adj : ∀ t c, OPinHolds CL X (oadj laws (W.pass t c))
  cross : ∀ t t', OPinHolds CL X (W.cross t t')
  cross_adj : ∀ t t', OPinHolds CL X (oadj laws (W.cross t t'))
  reader : ∀ a, OPinHolds CL X (rd a)
  chart : ∀ a, OPinHolds CL X (Ch.chart a)
  chart_adj : ∀ a, OPinHolds CL X (oadj laws (Ch.chart a))

/-- **The actual neutral diagrams at a support** (Lemma 17.24): the neutral maps between two words of whole types that
are the cut by the support of one physical bimodule map. -/
def actDiag (e : R.Reg → L.K) (U U' : List W.T) : Set (R.OMap (W.wword U) (W.wword U')) :=
  {f | W.NeutralMap f ∧ ∃ T : R.OMap (W.wword U) (W.wword U'), OPinHolds CL X T ∧ R.OBimod laws T ∧ f = ocut R e T}

/-- **The actual span at a support**: the span of the actual neutral diagrams, read at a member. -/
def actSpan (e : R.Reg → L.K) (U U' : List W.T) : Submodule L.K (R.OMap (W.wword U) (W.wword U')) :=
  Submodule.span L.K (W.actDiag CL X e U U')

variable {CL X}

/-- The actual diagonal maps are among the pinned physical maps. -/
theorem actDiag_subset (e : R.Reg → L.K) (U U' : List W.T) :
    W.actDiag CL X e U U' ⊆ ocut R e '' {T : R.OMap (W.wword U) (W.wword U') | OPinHolds CL X T} := by
  rintro f ⟨-, T, hT, -, rfl⟩
  exact ⟨T, hT, rfl⟩

/-- **Finitely many rays of actual neutral diagrams at a fixed boundary** (Lemma 17.24): they are cuts of physical maps
between fixed words, which lie on finitely many rays. -/
theorem rays_finite_actDiag {PF : PhysicalFrame R q} (C : PhysicalClosure PF laws CL) (top : TopWiring PF)
    (finite : ∀ (s t : Shape R.letters) (a : PF.Attach s) (b : PF.Attach t),
      (projectiveRay ℂ '' Set.range (PF.B.read' : Diagram PF.B.Gen (PF.physWord s a) (PF.physWord t b) → _)).Finite)
    (hX : PhysicalGens PF X) (e : R.Reg → L.K) (U U' : List W.T) :
    (projectiveRay ℂ '' (cplx '' W.actDiag CL X e U U')).Finite :=
  (rays_finite_ocut (rays_finite_opinHolds C top finite hX (W.wword U) (W.wword U')) e).subset
    (Set.image_mono (Set.image_mono (W.actDiag_subset e U U')))

/-! ## The transports of physical maps -/

section Transport

variable {W Ch} (hA : W.Actual CL X Ch) (hW : W.Laws) (hrdb : ∀ a, R.OBimod laws (rd a))
  (hrdadj : ∀ a, oadj laws (rd a) = rd a)

include hA hrdadj in
/-- Every reader is physical together with its adjoint. -/
theorem opinAdj_reader (a : Fin p) : OPinAdj CL X (rd a) := OPinAdj.of_selfAdj (hA.reader a) (hrdadj a)

include hA hW in
/-- The passage of every word past a letter is physical together with its adjoint. -/
theorem opinAdj_passWord (c : Fin R.letters) : ∀ U : List W.T, OPinAdj CL X (W.passWord c U)
  | [] => OPinAdj.ocast _ _ (OPinAdj.oid _)
  | t :: U => OPinAdj.ocast _ _ (OPinAdj.ocomp
      (OPinAdj.otensor ⟨hA.pass t c, hA.pass_adj t c⟩ (OPinAdj.oid _) (hW.obimod_pass t c) (obimod_oid laws _))
      (OPinAdj.ocast _ _ (OPinAdj.otensor (OPinAdj.oid _) (opinAdj_passWord c U) (obimod_oid laws _)
        (W.obimod_passWord hW c U))))

include hW hrdb in
/-- The reader passage is a bimodule map. -/
theorem obimod_rpass (a : Fin p) (U : List W.T) : R.OBimod laws (W.rpass rd a U) :=
  obimod_ocomp (obimod_otensor (hrdb a) (obimod_oid laws _)) (W.obimod_passWord hW (base a) U)

include hA hW hrdb hrdadj in
/-- The reader passage is physical together with its adjoint. -/
theorem opinAdj_rpass (a : Fin p) (U : List W.T) : OPinAdj CL X (W.rpass rd a U) :=
  OPinAdj.ocomp (OPinAdj.otensor (opinAdj_reader hA hrdadj a) (OPinAdj.oid _) (hrdb a) (obimod_oid laws _))
    (opinAdj_passWord hA hW (base a) U)

include hrdb in
/-- The piece cup is a bimodule map. -/
theorem obimod_pieceCup (a : Fin p) : R.OBimod laws (pieceCup laws rd a) :=
  obimod_ocomp (obimod_otensor (hrdb a) (obimod_oid laws _)) (obimod_ocup laws _)

include hA hrdb hrdadj in
/-- The piece cup is physical together with its adjoint. -/
theorem opinAdj_pieceCup (a : Fin p) : OPinAdj CL X (pieceCup laws rd a) :=
  OPinAdj.ocomp (OPinAdj.otensor (opinAdj_reader hA hrdadj a) (OPinAdj.oid _) (hrdb a) (obimod_oid laws _))
    (OPinAdj.ocup CL X _)

include hA hrdb hrdadj in
/-- The right piece transport of a pinned physical map is pinned physical. -/
theorem opinHolds_pieceTrR (a : Fin p) {X₀ X₁ : List (Fin R.letters)} {g : R.OMap (X₀ ++ [base a]) (X₁ ++ [base a])}
    (hg : OPinHolds CL X g) : OPinHolds CL X (pieceTrR laws rd a g) :=
  opinHolds_ocast _ _ (opinHolds_ocomp (opinHolds_otensor (opinHolds_oid _) (opinAdj_pieceCup hA hrdb hrdadj a).2)
    (opinHolds_ocast _ _ (opinHolds_ocomp (opinHolds_otensor hg (opinHolds_oid _))
      (opinHolds_ocast _ _ (opinHolds_otensor (opinHolds_oid _) (opinHolds_ocup CL X _))))))

include hrdb in
/-- The right piece transport of a bimodule map is a bimodule map. -/
theorem obimod_pieceTrR (a : Fin p) {X₀ X₁ : List (Fin R.letters)} {g : R.OMap (X₀ ++ [base a]) (X₁ ++ [base a])}
    (hg : R.OBimod laws g) : R.OBimod laws (pieceTrR laws rd a g) :=
  obimod_ocast _ _ (obimod_ocomp (obimod_otensor (obimod_oid laws _) (obimod_oadj laws (obimod_pieceCup hrdb a)))
    (obimod_ocast _ _ (obimod_ocomp (obimod_otensor hg (obimod_oid laws _))
      (obimod_ocast _ _ (obimod_otensor (obimod_oid laws _) (obimod_ocup laws _))))))

include hA hW hrdb hrdadj in
/-- **The transport of a physical map is physical** (Lemma 17.24): the normalized contraction over the reader is a
composite of the passages, the reader, the cup and their adjoints. -/
theorem opinHolds_transport (a : Fin p) {U U' : List W.T} {f : R.OMap (W.wword U) (W.wword U')}
    (hf : OPinHolds CL X f) : OPinHolds CL X (W.transport Ch a f) :=
  opinHolds_smul _ (opinHolds_pieceTrR hA hrdb hrdadj a (opinHolds_ocomp (opinAdj_rpass hA hW hrdb hrdadj a U').2
    (opinHolds_ocomp (opinHolds_otensor (hA.reader a) hf) (opinAdj_rpass hA hW hrdb hrdadj a U).1)))

include hW hrdb in
/-- The transport along a piece of a bimodule map is a bimodule map. -/
theorem obimod_transport (a : Fin p) {U U' : List W.T} {f : R.OMap (W.wword U) (W.wword U')}
    (hf : R.OBimod laws f) : R.OBimod laws (W.transport Ch a f) :=
  obimod_smul _ (obimod_pieceTrR hrdb a (obimod_ocomp (obimod_oadj laws (obimod_rpass hW hrdb a U'))
    (obimod_ocomp (obimod_otensor (hrdb a) hf) (obimod_rpass hW hrdb a U))))

include hrdb in
/-- The piece cap is a bimodule map. -/
theorem obimod_pieceCap (a : Fin p) : R.OBimod laws (pieceCap laws rd a) :=
  obimod_ocomp (obimod_ocap laws _) (obimod_otensor (obimod_oid laws _) (hrdb a))

include hA hrdb hrdadj in
/-- The piece cap is physical together with its adjoint. -/
theorem opinAdj_pieceCap (a : Fin p) : OPinAdj CL X (pieceCap laws rd a) :=
  OPinAdj.ocomp (OPinAdj.ocap CL X _)
    (OPinAdj.otensor (OPinAdj.oid _) (opinAdj_reader hA hrdadj a) (obimod_oid laws _) (hrdb a))

include hA hrdb hrdadj in
/-- The left piece transport of a pinned physical map is pinned physical. -/
theorem opinHolds_pieceTrL (a : Fin p) {X₀ X₁ : List (Fin R.letters)} {g : R.OMap ([base a] ++ X₀) ([base a] ++ X₁)}
    (hg : OPinHolds CL X g) : OPinHolds CL X (pieceTrL laws rd a g) :=
  opinHolds_ocast _ _ (opinHolds_ocomp (opinHolds_otensor (opinAdj_pieceCap hA hrdb hrdadj a).1 (opinHolds_oid _))
    (opinHolds_ocast _ _ (opinHolds_ocomp (opinHolds_otensor (opinHolds_oid _) hg)
      (opinHolds_ocast _ _ (opinHolds_otensor (opinAdj_pieceCap hA hrdb hrdadj a).2 (opinHolds_oid _))))))

include hrdb in
/-- The left piece transport of a bimodule map is a bimodule map. -/
theorem obimod_pieceTrL (a : Fin p) {X₀ X₁ : List (Fin R.letters)} {g : R.OMap ([base a] ++ X₀) ([base a] ++ X₁)}
    (hg : R.OBimod laws g) : R.OBimod laws (pieceTrL laws rd a g) :=
  obimod_ocast _ _ (obimod_ocomp (obimod_otensor (obimod_pieceCap hrdb a) (obimod_oid laws _))
    (obimod_ocast _ _ (obimod_ocomp (obimod_otensor (obimod_oid laws _) hg)
      (obimod_ocast _ _ (obimod_otensor (obimod_oadj laws (obimod_pieceCap hrdb a)) (obimod_oid laws _))))))

include hA hW hrdb hrdadj in
/-- **The inverse transport of a physical map is physical** (Lemma 17.24): the normalized contraction over the mate of
the reader is a composite of the passages, the reader, the cap and their adjoints. -/
theorem opinHolds_transportInv (a : Fin p) {U U' : List W.T} {g : R.OMap (W.wword U) (W.wword U')}
    (hg : OPinHolds CL X g) : OPinHolds CL X (W.transportInv Ch a g) :=
  opinHolds_smul _ (opinHolds_pieceTrL hA hrdb hrdadj a (opinHolds_ocomp (opinAdj_rpass hA hW hrdb hrdadj a U').1
    (opinHolds_ocomp (opinHolds_otensor hg (hA.reader a)) (opinAdj_rpass hA hW hrdb hrdadj a U).2)))

include hW hrdb in
/-- The inverse transport along a piece of a bimodule map is a bimodule map. -/
theorem obimod_transportInv (a : Fin p) {U U' : List W.T} {g : R.OMap (W.wword U) (W.wword U')}
    (hg : R.OBimod laws g) : R.OBimod laws (W.transportInv Ch a g) :=
  obimod_smul _ (obimod_pieceTrL hrdb a (obimod_ocomp (obimod_rpass hW hrdb a U')
    (obimod_ocomp (obimod_otensor hg (hrdb a)) (obimod_oadj laws (obimod_rpass hW hrdb a U)))))

include hrdb in
/-- **The partial trace over a reader commutes with a central cut on the output.** -/
theorem pieceTrR_ocut (a : Fin p) {X₀ X₁ : List (Fin R.letters)} {z : R.Reg → L.K} (hz : R.IsCentral z)
    (g : R.OMap (X₀ ++ [base a]) (X₁ ++ [base a])) :
    pieceTrR laws rd a (ocut R z g) = ocut R z (pieceTrR laws rd a g) := by
  have hb := obimod_otensor (obimod_oid laws X₁) (obimod_oadj laws (obimod_pieceCup hrdb a))
  unfold pieceTrR
  rw [otensor_ocut_left laws hz, ← ocut_ocomp, ← ocut_ocast, ocomp_ocut_right laws hz _ _ hb.1 hb.2.1,
    ← ocut_ocast]

include hW hrdb in
/-- **The exterior cut through a transport**: the cut at the right atom of the piece on the input becomes the cut at
its left atom on the output (balance at the reader, `e Y_a = Y_a k`). -/
theorem transport_ocut (a : Fin p) {e k : W.Atom} (h : W.reach rd a e = some k) {U U' : List W.T}
    (f : R.OMap (W.wword U) (W.wword U')) (hf : R.LeftLinear f) :
    W.transport Ch a (ocut R k.1 f) = ocut R e.1 (W.transport Ch a f) := by
  have he : R.IsCentral e.1 := e.2.1.1
  have hk : R.IsCentral k.1 := k.2.1.1
  have h1 : otensor laws (rd a) (ocut R k.1 f) = ocut R e.1 (otensor laws (rd a) f) := by
    rw [← otensor_rcut_left laws hk (rd a) f hf, ← (W.reach_some h).2, otensor_ocut_left laws he]
  have hrb := obimod_oadj laws (obimod_rpass hW hrdb a U')
  unfold transport
  rw [h1, ← ocut_ocomp, ocomp_ocut_right laws he _ _ hrb.1 hrb.2.1, pieceTrR_ocut hrdb a he, ocut_smul]

include hA hW hrdb hrdadj in
/-- The transport along a path of a pinned physical map is pinned physical. -/
theorem opinHolds_transportPath (L : List (Fin p)) {U U' : List W.T} {f : R.OMap (W.wword U) (W.wword U')}
    (hf : OPinHolds CL X f) : OPinHolds CL X (W.transportPath Ch L f) := by
  induction L with
  | nil => exact hf
  | cons a L ih => exact opinHolds_transport hA hW hrdb hrdadj a ih

include hW hrdb in
/-- The transport along a path of a bimodule map is a bimodule map. -/
theorem obimod_transportPath (L : List (Fin p)) {U U' : List W.T} {f : R.OMap (W.wword U) (W.wword U')}
    (hf : R.OBimod laws f) : R.OBimod laws (W.transportPath Ch L f) := by
  induction L with
  | nil => exact hf
  | cons a L ih => exact obimod_transport hW hrdb a ih

include hW hrdb in
/-- **The exterior cut through a transport along a path** (Lemmas 17.24 and 15.17): the cut at the end atom on the
input becomes the cut at the starting atom on the output, piece by piece. -/
theorem transportPath_ocut (L : List (Fin p)) {e k : W.Atom} (hek : W.trm rd e L = some k) {U U' : List W.T}
    (f : R.OMap (W.wword U) (W.wword U')) (hf : R.OBimod laws f) :
    W.transportPath Ch L (ocut R k.1 f) = ocut R e.1 (W.transportPath Ch L f) := by
  induction L generalizing e with
  | nil =>
    have hke : e = k := Option.some.inj hek
    subst hke
    rfl
  | cons a L ih =>
    rw [trm_cons] at hek
    obtain ⟨k', hk', hrest⟩ := Option.bind_eq_some_iff.mp hek
    show W.transport Ch a (W.transportPath Ch L (ocut R k.1 f)) = ocut R e.1 (W.transport Ch a (W.transportPath Ch L f))
    rw [ih hrest, transport_ocut hW hrdb a hk' _ (obimod_transportPath hW hrdb L hf).1]

include hA hW hrdb hrdadj in
/-- **The transport along a path of an actual neutral diagram is an actual neutral diagram** at the starting atom,
given that it is neutral (the transport theorem): the cut at the end atom moves to the exterior cut at the start
of the transport of the uncut physical map. -/
theorem transportPath_mem_actDiag (L : List (Fin p)) {e k : W.Atom} (hek : W.trm rd e L = some k)
    {U U' : List W.T} {f : R.OMap (W.wword U) (W.wword U')} (hf : f ∈ W.actDiag CL X k.1 U U')
    (hneu : W.NeutralMap (W.transportPath Ch L f)) : W.transportPath Ch L f ∈ W.actDiag CL X e.1 U U' := by
  obtain ⟨-, T, hT, hTb, rfl⟩ := hf
  exact ⟨hneu, W.transportPath Ch L T, opinHolds_transportPath hA hW hrdb hrdadj L hT,
    obimod_transportPath hW hrdb L hTb, transportPath_ocut hW hrdb L hek T hTb⟩

end Transport

/-- **Two powers of the Gram of a physical chart are proportional** (Lemma 15.17, the powers rule): when the charts and
their adjoints are physical at fixed leg values, the Gram `P_a^† P_a` of the chart of a piece is physical, so two of
its powers read at the unit are proportional. -/
theorem hpow_of_chart (hc : ∀ a, OPinHolds CL X (Ch.chart a)) (hca : ∀ a, OPinHolds CL X (oadj laws (Ch.chart a)))
    {PF : PhysicalFrame R q} (C : PhysicalClosure PF laws CL) (top : TopWiring PF)
    (finite : ∀ (s t : Shape R.letters) (a : PF.Attach s) (b : PF.Attach t),
      (projectiveRay ℂ '' Set.range (PF.B.read' : Diagram PF.B.Gen (PF.physWord s a) (PF.physWord t b) → _)).Finite)
    (hX : PhysicalGens PF X) (a : Fin p) :
    ∃ n m, n < m ∧ ∃ c : L.K, c ≠ 0 ∧
      atUnit (R.regAlgebra laws) (ocomp laws (oadj laws (Ch.chart a)) (Ch.chart a)) ^ m =
        c • atUnit (R.regAlgebra laws) (ocomp laws (oadj laws (Ch.chart a)) (Ch.chart a)) ^ n :=
  exists_pow_eq_smul_of_opinHolds C top finite hX (opinHolds_ocomp (hca a) (hc a))

/-- **Two powers of the Gram of the chart of a piece are proportional** (Lemma 15.17, the powers rule): the Gram
`P_a^† P_a` of an actual chart is physical, so two of its powers read at the unit are proportional. -/
theorem hpow (hA : W.Actual CL X Ch) {PF : PhysicalFrame R q} (C : PhysicalClosure PF laws CL) (top : TopWiring PF)
    (finite : ∀ (s t : Shape R.letters) (a : PF.Attach s) (b : PF.Attach t),
      (projectiveRay ℂ '' Set.range (PF.B.read' : Diagram PF.B.Gen (PF.physWord s a) (PF.physWord t b) → _)).Finite)
    (hX : PhysicalGens PF X) (a : Fin p) :
    ∃ n m, n < m ∧ ∃ c : L.K, c ≠ 0 ∧
      atUnit (R.regAlgebra laws) (ocomp laws (oadj laws (Ch.chart a)) (Ch.chart a)) ^ m =
        c • atUnit (R.regAlgebra laws) (ocomp laws (oadj laws (Ch.chart a)) (Ch.chart a)) ^ n :=
  W.hpow_of_chart Ch hA.chart hA.chart_adj C top finite hX a

end WholeLifts

end RecordDatum

end SymPlGH.Evaluation.Odd.Record
