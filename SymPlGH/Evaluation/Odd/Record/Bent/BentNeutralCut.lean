module

public import SymPlGH.Evaluation.Odd.Record.DensityPowersPass
public import SymPlGH.Evaluation.Odd.Record.PathNeutral
public import SymPlGH.Evaluation.Odd.Record.HullTreeForm
public import SymPlGH.Evaluation.Odd.Record.HullCapForm
public import SymPlGH.Evaluation.Odd.Record.CarriesActualCut

/-!
# The bent densities at the readers and charts cut by a scalar are neutral

Lemmas 15.16 and 15.17 and Theorem 15.20 (the projection rule for the densities of the tree states),
Lemmas 15.17 and 15.23.

A scalar passes the whole types, so the cut by a scalar of a map passing a whole type passes it
(`WholeLifts.passes_ocut_scalar`). Let `c` be a self-adjoint idempotent scalar passing the readers of the pieces. On a
nonempty word the density of a reader state at the readers cut by `c` is the cut by `c` of the density at the uncut
readers, and on the empty word it is that density; so it passes every whole type when the density at the uncut readers
does (`WholeLifts.passes_density_readerWord_cutReaders`). By the projection rule for the physical reader states at
actual uncut readers and charts, the bent densities of the tree states and of the cup states of closing expressions at
the cut readers and charts are neutral (`WholeLifts.neutralMap_bentTree_cutByPass`,
`WholeLifts.neutralMap_bentCap_cutByPass`); in particular when `c` is central on the letters of the pieces and their
duals (`WholeLifts.neutralMap_bentTree_cutBy`, `WholeLifts.neutralMap_bentCap_cutBy`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open SymPlGH.TwoSorted SymPlGH.Decision.Spaces
open PlanarCounting.Statement (ExactFieldPresentation)

namespace RecordDatum.WholeLifts

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {W : R.WholeLifts laws} {q : ℕ}
  {CL : RecordCodeLegs R laws q} {X : LegGens R q} {p : ℕ} {base : Fin p → Fin R.letters}

/-- **The cut by a scalar of a left-linear map passing a whole type passes it**: the scalar passes the range projection
of the whole type, and the passage of the whole type is a bimodule map. -/
theorem passes_ocut_scalar (hW : W.Laws) {z : R.Reg → L.K} (hz : W.Scalar z) {t : W.T}
    {w w' : List (Fin R.letters)} {g : R.OMap w w'} (hg : R.LeftLinear g) (h : W.PassesMap t g) :
    W.PassesMap t (ocut R z g) := by
  unfold PassesMap at *
  have hp := obimod_passPhys hW t w'
  calc ocomp laws (W.passPhys t w') (otensor laws (W.proj t) (ocut R z g))
      = ocomp laws (W.passPhys t w') (otensor laws (rcut laws z (W.proj t)) g) := by
        rw [otensor_rcut_left laws hz.1 _ _ hg]
    _ = ocomp laws (W.passPhys t w') (ocut R z (otensor laws (W.proj t) g)) := by
        rw [← hz.2 t, otensor_ocut_left laws hz.1]
    _ = ocut R z (ocomp laws (W.passPhys t w') (otensor laws (W.proj t) g)) :=
        ocomp_ocut_right laws hz.1 _ _ hp.1 hp.2.1
    _ = ocut R z (ocomp laws (otensor laws g (W.proj t)) (W.passPhys t w)) := by rw [h]
    _ = ocomp laws (otensor laws (ocut R z g) (W.proj t)) (W.passPhys t w) := by
        rw [ocut_ocomp, otensor_ocut_left laws hz.1]

variable {ls : Set (Fin R.letters)} {c : R.Reg → L.K} {rd : R.PieceReaders base}
  (hc : R.IsCentral c) (hcR : ∀ a, ocut R c (rd a) = rcut laws c (rd a)) (hcc : R.prod c c = c)
  (hcs : R.star c = c) (hrdb : ∀ a, R.OBimod laws (rd a)) (hrdadj : ∀ a, oadj laws (rd a) = rd a)

include hc hcR hcc hcs hrdb hrdadj in
/-- **The density of a reader state at the readers cut by `c` passes every whole type passing the density at the
readers**, for a state whose density is a bimodule map and a scalar `c`: on a nonempty word it is the cut by `c` of
that density (`ocut_density_readerWord_cutReaders`), on the empty word it is that density. -/
theorem passes_density_readerWord_cutReaders (hW : W.Laws) (hcS : W.Scalar c) (U : List (Fin p))
    {w : R.OMap [] (U.map base)} (hD : R.OBimod laws (ocomp laws w (oadj laws w))) {t : W.T}
    (h : W.PassesMap t (ocomp laws (ocomp laws (readerWord laws rd U) w)
      (oadj laws (ocomp laws (readerWord laws rd U) w)))) :
    W.PassesMap t (ocomp laws (ocomp laws (readerWord laws (cutReaders R c rd) U) w)
      (oadj laws (ocomp laws (readerWord laws (cutReaders R c rd) U) w))) := by
  cases U with
  | nil => exact h
  | cons a U =>
    have hB' := obimod_density_ocomp_selfAdj (obimod_readerWord_of laws hrdb (a :: U))
      (oadj_readerWord_of hrdb hrdadj (a :: U)) hD
    -- the density at the cut readers is fixed by the cut
    have hfix : ocut R c (ocomp laws (ocomp laws (readerWord laws (cutReaders R c rd) (a :: U)) w)
        (oadj laws (ocomp laws (readerWord laws (cutReaders R c rd) (a :: U)) w))) =
        ocomp laws (ocomp laws (readerWord laws (cutReaders R c rd) (a :: U)) w)
          (oadj laws (ocomp laws (readerWord laws (cutReaders R c rd) (a :: U)) w)) := by
      rw [ocut_ocomp, ocut_ocomp, readerWord_cutReaders_cons hc hcc hrdb hcR a U, ocut_ocut laws, hcc]
    rw [← hfix, ocut_density_readerWord_cutReaders hc hcR hcc hcs hrdb hrdadj (a :: U) hD]
    exact passes_ocut_scalar hW hcS hB'.1 h

include hc hcR hcc hcs hrdb hrdadj in
/-- **The bent density of a tree state at the readers and charts cut by `c` is neutral**
(Section 15), given the projection rule for the densities of the physical states of the kind `Good` at actual uncut
readers and charts: the reader term at the uncut readers is physical with its adjoint, so every whole type passes its
density (`passes_density_of_projRule`), hence the density at the cut readers
(`passes_density_readerWord_cutReaders`), whose bend along the word at the cut charts is neutral
(`neutralMap_bend_density`). -/
theorem neutralMap_bentTree_cutByPass (hcS : W.Scalar c) {ChU : W.LocalCharts rd} (hA : W.Actual CL X ChU)
    {Ch : W.LocalCharts (cutReaders R c rd)} (hW : W.Laws) (hC : Ch.Laws) {PF : PhysicalFrame R q}
    (C : PhysicalClosure PF laws CL) (top : TopWiring PF)
    (finite : ∀ (s t : Shape R.letters) (a : PF.Attach s) (b : PF.Attach t),
      (projectiveRay ℂ '' Set.range (PF.B.read' : Diagram PF.B.Gen (PF.physWord s a) (PF.physWord t b) → _)).Finite)
    (hX : PhysicalGens PF X)
    (Good : ∀ {T : List (Fin R.letters)}, R.OMap [] T → Prop)
    (hPR : ∀ {T : List (Fin R.letters)} (v : R.OMap [] T), OPinAdj CL X v → Good v →
      R.OBimod laws (ocomp laws v (oadj laws v)) → ∀ μ : L.K, μ ≠ 0 →
      ocomp laws (ocomp laws v (oadj laws v)) (ocomp laws v (oadj laws v)) = μ • ocomp laws v (oadj laws v) →
      ∀ t, W.PassesMap t (ocomp laws v (oadj laws v)))
    (M : List (Fin p)) (t : Expr R.signature [] (M.map base)) (ℓ : Expr.Labels R.Perms R.readerCount t)
    (hG : Good (readerTerm laws rd M t ℓ)) : W.NeutralMap (U := []) (W.bentTree Ch M t ℓ) := by
  have hΘ := obimod_readerWord_of laws hrdb M
  have hv : OPinAdj CL X (readerTerm laws rd M t ℓ) :=
    (opinAdj_readerWord hrdb (fun a => opinAdj_reader hA hrdadj a) M).ocomp
      ⟨opinHolds_termOf CL X t ℓ, opinHolds_oadj_termOf CL X t ℓ⟩
  have hD : R.OBimod laws (ocomp laws (termOf R laws t ℓ) (oadj laws (termOf R laws t ℓ))) :=
    obimod_ocomp_oadj_twisted _ (twisted_termOf (R := R) (laws := laws) t ℓ) (olin_termOf laws t ℓ)
      (R.term_leftLinear laws t ℓ)
  have hvv := obimod_density_ocomp_selfAdj hΘ (oadj_readerWord_of hrdb hrdadj M) hD
  have hpU := passes_density_of_projRule C top finite hX Good hPR hv hG hvv
  have hrbc : ∀ a, R.OBimod laws (cutReaders R c rd a) := obimod_cutReaders hc hrdb
  have hvvc := obimod_density_ocomp_selfAdj (obimod_readerWord_of laws hrbc M)
    (oadj_readerWord_of hrbc (cutReaders_adj hc hrdb hcs hrdadj) M) hD
  exact neutralMap_bend_density hW hC M hvvc
    (fun s => passes_density_readerWord_cutReaders hc hcR hcc hcs hrdb hrdadj hW hcS M hD (hpU s))

include hc hcR hcc hcs hrdb hrdadj in
/-- **The bent density of the cup state of a closing expression at the readers and charts cut by `c` is neutral**,
in particular of a cap system (Section 15), given the projection rule as for the tree states. -/
theorem neutralMap_bentCap_cutByPass (hcS : W.Scalar c) {ChU : W.LocalCharts rd} (hA : W.Actual CL X ChU)
    {Ch : W.LocalCharts (cutReaders R c rd)} (hW : W.Laws) (hC : Ch.Laws) {PF : PhysicalFrame R q}
    (C : PhysicalClosure PF laws CL) (top : TopWiring PF)
    (finite : ∀ (s t : Shape R.letters) (a : PF.Attach s) (b : PF.Attach t),
      (projectiveRay ℂ '' Set.range (PF.B.read' : Diagram PF.B.Gen (PF.physWord s a) (PF.physWord t b) → _)).Finite)
    (hX : PhysicalGens PF X)
    (Good : ∀ {T : List (Fin R.letters)}, R.OMap [] T → Prop)
    (hPR : ∀ {T : List (Fin R.letters)} (v : R.OMap [] T), OPinAdj CL X v → Good v →
      R.OBimod laws (ocomp laws v (oadj laws v)) → ∀ μ : L.K, μ ≠ 0 →
      ocomp laws (ocomp laws v (oadj laws v)) (ocomp laws v (oadj laws v)) = μ • ocomp laws v (oadj laws v) →
      ∀ t, W.PassesMap t (ocomp laws v (oadj laws v)))
    (M : List (Fin p)) (cs : Expr R.signature (M.map base) []) (ℓ : Expr.Labels R.Perms R.readerCount cs)
    (hG : Good (readerCup laws rd M cs ℓ)) : W.NeutralMap (U := []) (W.bentCap Ch M cs ℓ) := by
  have hΘ := obimod_readerWord_of laws hrdb M
  have hterm : OPinAdj CL X (termOf R laws cs ℓ) := ⟨opinHolds_termOf CL X cs ℓ, opinHolds_oadj_termOf CL X cs ℓ⟩
  have hv : OPinAdj CL X (readerCup laws rd M cs ℓ) :=
    (opinAdj_readerWord hrdb (fun a => opinAdj_reader hA hrdadj a) M).ocomp
      (hterm.oadj (R.term_leftLinear laws cs ℓ))
  have hD : R.OBimod laws (ocomp laws (cupOf laws cs ℓ) (oadj laws (cupOf laws cs ℓ))) :=
    obimod_ocomp_oadj_twisted _ (twisted_cupOf (laws := laws) cs ℓ) (olin_cupOf (laws := laws) cs ℓ)
      (leftLinear_oadj laws _)
  have hvv := obimod_density_ocomp_selfAdj hΘ (oadj_readerWord_of hrdb hrdadj M) hD
  have hpU := passes_density_of_projRule C top finite hX Good hPR hv hG hvv
  have hrbc : ∀ a, R.OBimod laws (cutReaders R c rd a) := obimod_cutReaders hc hrdb
  have hvvc := obimod_density_ocomp_selfAdj (obimod_readerWord_of laws hrbc M)
    (oadj_readerWord_of hrbc (cutReaders_adj hc hrdb hcs hrdadj) M) hD
  exact neutralMap_bend_density hW hC M hvvc
    (fun s => passes_density_readerWord_cutReaders hc hcR hcc hcs hrdb hrdadj hW hcS M hD (hpU s))

/-- **The bent density of a tree state at the readers and charts cut by a scalar central on their letters is
neutral** (`neutralMap_bentTree_cutByPass`, the scalar passing the readers). -/
theorem neutralMap_bentTree_cutBy (hc : R.LetterCentralOn laws ls c) (hcc : R.prod c c = c) (hcs : R.star c = c)
    (hls : ∀ a, base a ∈ ls ∧ R.dual (base a) ∈ ls) (hrdb : ∀ a, R.OBimod laws (rd a))
    (hrdadj : ∀ a, oadj laws (rd a) = rd a) (hcS : W.Scalar c) {ChU : W.LocalCharts rd} (hA : W.Actual CL X ChU)
    {Ch : W.LocalCharts (cutReaders R c rd)} (hW : W.Laws) (hC : Ch.Laws) {PF : PhysicalFrame R q}
    (C : PhysicalClosure PF laws CL) (top : TopWiring PF)
    (finite : ∀ (s t : Shape R.letters) (a : PF.Attach s) (b : PF.Attach t),
      (projectiveRay ℂ '' Set.range (PF.B.read' : Diagram PF.B.Gen (PF.physWord s a) (PF.physWord t b) → _)).Finite)
    (hX : PhysicalGens PF X)
    (Good : ∀ {T : List (Fin R.letters)}, R.OMap [] T → Prop)
    (hPR : ∀ {T : List (Fin R.letters)} (v : R.OMap [] T), OPinAdj CL X v → Good v →
      R.OBimod laws (ocomp laws v (oadj laws v)) → ∀ μ : L.K, μ ≠ 0 →
      ocomp laws (ocomp laws v (oadj laws v)) (ocomp laws v (oadj laws v)) = μ • ocomp laws v (oadj laws v) →
      ∀ t, W.PassesMap t (ocomp laws v (oadj laws v)))
    (M : List (Fin p)) (t : Expr R.signature [] (M.map base)) (ℓ : Expr.Labels R.Perms R.readerCount t)
    (hG : Good (readerTerm laws rd M t ℓ)) : W.NeutralMap (U := []) (W.bentTree Ch M t ℓ) :=
  neutralMap_bentTree_cutByPass hc.1 (ocut_eq_rcut_readers_of_central hc hls hrdb) hcc hcs hrdb hrdadj hcS hA hW hC
    C top finite hX Good hPR M t ℓ hG

/-- **The bent density of the cup state of a closing expression at the readers and charts cut by a scalar central on
their letters is neutral** (`neutralMap_bentCap_cutByPass`, the scalar passing the readers). -/
theorem neutralMap_bentCap_cutBy (hc : R.LetterCentralOn laws ls c) (hcc : R.prod c c = c) (hcs : R.star c = c)
    (hls : ∀ a, base a ∈ ls ∧ R.dual (base a) ∈ ls) (hrdb : ∀ a, R.OBimod laws (rd a))
    (hrdadj : ∀ a, oadj laws (rd a) = rd a) (hcS : W.Scalar c) {ChU : W.LocalCharts rd} (hA : W.Actual CL X ChU)
    {Ch : W.LocalCharts (cutReaders R c rd)} (hW : W.Laws) (hC : Ch.Laws) {PF : PhysicalFrame R q}
    (C : PhysicalClosure PF laws CL) (top : TopWiring PF)
    (finite : ∀ (s t : Shape R.letters) (a : PF.Attach s) (b : PF.Attach t),
      (projectiveRay ℂ '' Set.range (PF.B.read' : Diagram PF.B.Gen (PF.physWord s a) (PF.physWord t b) → _)).Finite)
    (hX : PhysicalGens PF X)
    (Good : ∀ {T : List (Fin R.letters)}, R.OMap [] T → Prop)
    (hPR : ∀ {T : List (Fin R.letters)} (v : R.OMap [] T), OPinAdj CL X v → Good v →
      R.OBimod laws (ocomp laws v (oadj laws v)) → ∀ μ : L.K, μ ≠ 0 →
      ocomp laws (ocomp laws v (oadj laws v)) (ocomp laws v (oadj laws v)) = μ • ocomp laws v (oadj laws v) →
      ∀ t, W.PassesMap t (ocomp laws v (oadj laws v)))
    (M : List (Fin p)) (cs : Expr R.signature (M.map base) []) (ℓ : Expr.Labels R.Perms R.readerCount cs)
    (hG : Good (readerCup laws rd M cs ℓ)) : W.NeutralMap (U := []) (W.bentCap Ch M cs ℓ) :=
  neutralMap_bentCap_cutByPass hc.1 (ocut_eq_rcut_readers_of_central hc hls hrdb) hcc hcs hrdb hrdadj hcS hA hW hC
    C top finite hX Good hPR M cs ℓ hG

end RecordDatum.WholeLifts

end SymPlGH.Evaluation.Odd.Record
