module

public import SymPlGH.Evaluation.Odd.Record.Whole.WholeLiftsFinite
public import SymPlGH.Evaluation.Odd.Record.TransportPasses
public import SymPlGH.Evaluation.Odd.Record.VerificationSyntax
public import SymPlGH.Evaluation.Odd.Record.PassageWord
public import SymPlGH.Evaluation.Odd.Record.Opened.OpenedCasts

@[expose] public section

attribute [local simp] Function.swap

/-!
# The inverse transport of the actual neutral diagrams and the transport of the actual span

Lemma 15.17 (the transport through a piece, `h Y = Y k`, and its inverse by the mate),
Lemmas 13.28 and 15.24 (the comparisons on nested intervals by composing the
passages).

* `pieceCap_rcut`, `pieceTrL_ocut`: the left bend with the reader of a piece carries the right cut of the dual letter
  by the left atom `e` to the cut by the right atom `k` (`e Θ_a = Θ_a k`); so the left partial trace carries the cut
  by `e` on the output to the cut by `k`.
* `transportInv_ocut`, `transportPathInv_ocut`: the cut at the left atom moves through the inverse transport to the
  cut at the right atom, along a path piece by piece; so the inverse transport along a path of an actual neutral
  diagram at the start atom is one at the end atom, given that it is neutral (`transportPathInv_mem_actDiag`).
* The transports are linear (`transportPathL`, `transportPathInvL`), so they carry the actual span at one end of a
  path into the actual span at the other, given that the transports of the actual neutral diagrams are neutral
  (`transportPath_mem_actSpan`, `transportPathInv_mem_actSpan`).
-/

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix SymPlGH.TwoSorted SymPlGH.Decision.Spaces
open PlanarCounting.Statement (ExactFieldPresentation)

namespace RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {p : ℕ} {base : Fin p → Fin R.letters}
  {rd : R.PieceReaders base}

/-! ## The cuts through the left bend of a piece -/

section Cap

variable (hrdb : ∀ a, R.OBimod laws (rd a))

include hrdb in
/-- **The left bend of a piece absorbs a right cut of the dual letter** (Lemma 15.17): if `e Θ_a = Θ_a k`, then
`cap (1 ⊗ Θ_a) (e' ⊗ 1) = k cap (1 ⊗ Θ_a)`, `e'` the right cut of the dual letter by `e`; the cap is balanced. -/
theorem pieceCap_rcut (a : Fin p) {e k : R.Reg → L.K} (he : R.IsCentral e) (hk : R.IsCentral k)
    (h : ocut R e (rd a) = rcut laws k (rd a)) :
    ocomp laws (pieceCap laws rd a) (otensor laws (rcut laws e (oid laws [R.dual (base a)])) (oid laws [base a])) =
      ocut R k (pieceCap laws rd a) := by
  have h1 : R.OBimod laws (otensor laws (oid laws [R.dual (base a)]) (rd a)) :=
    obimod_otensor (obimod_oid laws _) (hrdb a)
  have h2 : ocomp laws (rd a) (ocut R e (oid laws [base a])) = rcut laws k (rd a) := by
    rw [ocomp_ocut_right laws he _ _ (hrdb a).1 (hrdb a).2.1, ocomp_oid_right, h]
  have h3 : ocomp laws (otensor laws (oid laws [R.dual (base a)]) (rd a))
      (otensor laws (rcut laws e (oid laws [R.dual (base a)])) (oid laws [base a])) =
      rcut laws k (otensor laws (oid laws [R.dual (base a)]) (rd a)) := by
    rw [otensor_rcut_left laws he _ _ (leftLinear_oid laws _),
      otensor_ocomp_obimod laws _ _ _ _ (obimod_oid laws _) (hrdb a), ocomp_oid_right, h2, otensor_rcut_right]
  calc ocomp laws (pieceCap laws rd a)
        (otensor laws (rcut laws e (oid laws [R.dual (base a)])) (oid laws [base a]))
      = ocomp laws (ocap laws (base a)) (ocomp laws (otensor laws (oid laws [R.dual (base a)]) (rd a))
          (otensor laws (rcut laws e (oid laws [R.dual (base a)])) (oid laws [base a]))) :=
        (ocomp_assoc laws _ _ _).symm
    _ = ocomp laws (ocap laws (base a)) (rcut laws k (otensor laws (oid laws [R.dual (base a)]) (rd a))) := by
        rw [h3]
    _ = ocut R k (pieceCap laws rd a) :=
        (ocomp_rcut hk _ _ (obimod_ocap laws _).1 h1).trans
          (rcut_eq_ocut_of_nil hk (obimod_ocomp (obimod_ocap laws _) h1))

include hrdb in
/-- **The left partial trace over a reader carries the cut at the left atom to the cut at the right atom**
(Lemma 15.17): if `e Θ_a = Θ_a k`, the cut by `e` on the output of `g`, to the left of the letter of the piece, becomes
the cut by `k` on the output of the trace. -/
theorem pieceTrL_ocut (a : Fin p) {e k : R.Reg → L.K} (he : R.IsCentral e) (hk : R.IsCentral k)
    (h : ocut R e (rd a) = rcut laws k (rd a)) {X₀ X₁ : List (Fin R.letters)}
    (g : R.OMap ([base a] ++ X₀) ([base a] ++ X₁)) (hg : R.OBimod laws g) :
    pieceTrL laws rd a (ocut R e g) = ocut R k (pieceTrL laws rd a g) := by
  have hr : R.OBimod laws (otensor laws (rcut laws e (oid laws [R.dual (base a)])) (oid laws [base a])) :=
    obimod_otensor (obimod_rcut he (obimod_oid laws _)) (obimod_oid laws _)
  -- the cut on `g` as the right cut of the dual letter on the output
  have s1 : otensor laws (oid laws [R.dual (base a)]) (ocut R e g) =
      ocomp laws (otensor laws (rcut laws e (oid laws [R.dual (base a)])) (oid laws ([base a] ++ X₁)))
        (otensor laws (oid laws [R.dual (base a)]) g) := by
    rw [otensor_ocomp_obimod laws _ _ _ _ (obimod_oid laws _) (obimod_oid laws _), ocomp_oid_right,
      ocomp_oid_left laws _ hg.1, otensor_rcut_left laws he _ _ hg.1]
  -- the left bend absorbs it
  have e1 : HEq (ocast R (u' := [R.dual (base a), base a] ++ X₁) (v' := [R.dual (base a), base a] ++ X₁)
      (by simp) (by simp)
      (otensor laws (rcut laws e (oid laws [R.dual (base a)])) (oid laws ([base a] ++ X₁))))
      (otensor laws (otensor laws (rcut laws e (oid laws [R.dual (base a)])) (oid laws [base a])) (oid laws X₁)) := by
    refine (heq_ocast _ _ _).trans ?_
    rw [← otensor_oid_oid laws [base a] X₁]
    exact (heq_otensor_assoc _ _ _).symm
  have s2 : ocomp laws (otensor laws (pieceCap laws rd a) (oid laws X₁))
      (ocast R (u' := [R.dual (base a), base a] ++ X₁) (v' := [R.dual (base a), base a] ++ X₁) (by simp) (by simp)
        (otensor laws (rcut laws e (oid laws [R.dual (base a)])) (oid laws ([base a] ++ X₁)))) =
      ocut R k (otensor laws (pieceCap laws rd a) (oid laws X₁)) :=
    (congrArg (ocomp laws (otensor laws (pieceCap laws rd a) (oid laws X₁))) (eq_of_heq e1)).trans
      ((otensor_ocomp_obimod laws _ _ _ _ hr (obimod_oid laws _)).trans (by
        rw [ocomp_oid_right, pieceCap_rcut hrdb a he hk h]
        exact otensor_ocut_left laws hk _ _))
  unfold pieceTrL
  rw [ocut_ocast, s1, ← ocomp_assoc, ocut_ocomp, ← s2, ← ocomp_assoc, ← ocast_ocomp]

end Cap

/-! ## Linearity of the partial traces -/

/-- The right piece transport is additive. -/
theorem pieceTrR_add (a : Fin p) {X₀ X₁ : List (Fin R.letters)} (g g' : R.OMap (X₀ ++ [base a]) (X₁ ++ [base a])) :
    pieceTrR laws rd a (g + g') = pieceTrR laws rd a g + pieceTrR laws rd a g' := by
  unfold pieceTrR
  rw [otensor_add_left, ocomp_add_left, ocast_add, ocomp_add_right, ocast_add]

/-- The right piece transport commutes with scalar multiplication. -/
theorem pieceTrR_smul (a : Fin p) {X₀ X₁ : List (Fin R.letters)} (c : L.K)
    (g : R.OMap (X₀ ++ [base a]) (X₁ ++ [base a])) :
    pieceTrR laws rd a (c • g) = c • pieceTrR laws rd a g := by
  unfold pieceTrR
  rw [otensor_smul_left, ocomp_smul_left, ocast_smul, ocomp_smul_right, ocast_smul]

/-- The left piece transport is additive. -/
theorem pieceTrL_add (a : Fin p) {X₀ X₁ : List (Fin R.letters)} (g g' : R.OMap ([base a] ++ X₀) ([base a] ++ X₁)) :
    pieceTrL laws rd a (g + g') = pieceTrL laws rd a g + pieceTrL laws rd a g' := by
  unfold pieceTrL
  rw [otensor_add_right, ocomp_add_left, ocast_add, ocomp_add_right, ocast_add]

/-- The left piece transport commutes with scalar multiplication. -/
theorem pieceTrL_smul (a : Fin p) {X₀ X₁ : List (Fin R.letters)} (c : L.K)
    (g : R.OMap ([base a] ++ X₀) ([base a] ++ X₁)) :
    pieceTrL laws rd a (c • g) = c • pieceTrL laws rd a g := by
  unfold pieceTrL
  rw [otensor_smul_right, ocomp_smul_left, ocast_smul, ocomp_smul_right, ocast_smul]

namespace WholeLifts

variable {W : R.WholeLifts laws} {q : ℕ} {CL : RecordCodeLegs R laws q} {X : LegGens R q}
  {Ch : W.LocalCharts rd}

/-! ## Linearity of the transports -/

/-- The transport along a piece is additive. -/
theorem transport_add (a : Fin p) {U U' : List W.T} (f f' : R.OMap (W.wword U) (W.wword U')) :
    W.transport Ch a (f + f') = W.transport Ch a f + W.transport Ch a f' := by
  unfold transport
  rw [otensor_add_right, ocomp_add_left, ocomp_add_right, pieceTrR_add, smul_add]

/-- The transport along a piece commutes with scalar multiplication. -/
theorem transport_smul (a : Fin p) {U U' : List W.T} (c : L.K) (f : R.OMap (W.wword U) (W.wword U')) :
    W.transport Ch a (c • f) = c • W.transport Ch a f := by
  unfold transport
  rw [otensor_smul_right, ocomp_smul_left, ocomp_smul_right, pieceTrR_smul, smul_comm]

/-- The inverse transport along a piece is additive. -/
theorem transportInv_add (a : Fin p) {U U' : List W.T} (g g' : R.OMap (W.wword U) (W.wword U')) :
    W.transportInv Ch a (g + g') = W.transportInv Ch a g + W.transportInv Ch a g' := by
  unfold transportInv
  rw [otensor_add_left, ocomp_add_left, ocomp_add_right, pieceTrL_add, smul_add]

/-- The inverse transport along a piece commutes with scalar multiplication. -/
theorem transportInv_smul (a : Fin p) {U U' : List W.T} (c : L.K) (g : R.OMap (W.wword U) (W.wword U')) :
    W.transportInv Ch a (c • g) = c • W.transportInv Ch a g := by
  unfold transportInv
  rw [otensor_smul_left, ocomp_smul_left, ocomp_smul_right, pieceTrL_smul, smul_comm]

/-- The transport along a path is additive. -/
theorem transportPath_add (path : List (Fin p)) {U U' : List W.T} (f f' : R.OMap (W.wword U) (W.wword U')) :
    W.transportPath Ch path (f + f') = W.transportPath Ch path f + W.transportPath Ch path f' := by
  induction path with
  | nil => rfl
  | cons a path ih => simp only [transportPath, ih, transport_add]

/-- The transport along a path commutes with scalar multiplication. -/
theorem transportPath_smul (path : List (Fin p)) {U U' : List W.T} (c : L.K)
    (f : R.OMap (W.wword U) (W.wword U')) :
    W.transportPath Ch path (c • f) = c • W.transportPath Ch path f := by
  induction path with
  | nil => rfl
  | cons a path ih => simp only [transportPath, ih, transport_smul]

/-- The inverse transport along a path is additive. -/
theorem transportPathInv_add (path : List (Fin p)) {U U' : List W.T} (g g' : R.OMap (W.wword U) (W.wword U')) :
    W.transportPathInv Ch path (g + g') = W.transportPathInv Ch path g + W.transportPathInv Ch path g' := by
  induction path generalizing g g' with
  | nil => rfl
  | cons a path ih => simp only [transportPathInv, transportInv_add, ih]

/-- The inverse transport along a path commutes with scalar multiplication. -/
theorem transportPathInv_smul (path : List (Fin p)) {U U' : List W.T} (c : L.K)
    (g : R.OMap (W.wword U) (W.wword U')) :
    W.transportPathInv Ch path (c • g) = c • W.transportPathInv Ch path g := by
  induction path generalizing g with
  | nil => rfl
  | cons a path ih => simp only [transportPathInv, transportInv_smul, ih]

variable (Ch) in
/-- **The transport along a path as a linear map.** -/
def transportPathL (path : List (Fin p)) (U U' : List W.T) :
    R.OMap (W.wword U) (W.wword U') →ₗ[L.K] R.OMap (W.wword U) (W.wword U') where
  toFun := W.transportPath Ch path
  map_add' := transportPath_add path
  map_smul' := transportPath_smul path

variable (Ch) in
/-- **The inverse transport along a path as a linear map.** -/
def transportPathInvL (path : List (Fin p)) (U U' : List W.T) :
    R.OMap (W.wword U) (W.wword U') →ₗ[L.K] R.OMap (W.wword U) (W.wword U') where
  toFun := W.transportPathInv Ch path
  map_add' := transportPathInv_add path
  map_smul' := transportPathInv_smul path

/-! ## The inverse transports of actual neutral diagrams -/

section Inverse

variable (hA : W.Actual CL X Ch) (hW : W.Laws) (hrdb : ∀ a, R.OBimod laws (rd a))
  (hrdadj : ∀ a, oadj laws (rd a) = rd a)

include hW hrdb in
/-- **The exterior cut through an inverse transport** (Lemma 15.17): the cut at the left atom of the piece on the input
becomes the cut at its right atom on the output (balance at the reader, `e Y_a = Y_a k`). -/
theorem transportInv_ocut (a : Fin p) {e k : W.Atom} (h : W.reach rd a e = some k) {U U' : List W.T}
    (g : R.OMap (W.wword U) (W.wword U')) (hg : R.OBimod laws g) :
    W.transportInv Ch a (ocut R e.1 g) = ocut R k.1 (W.transportInv Ch a g) := by
  have he : R.IsCentral e.1 := e.2.1.1
  have hk : R.IsCentral k.1 := k.2.1.1
  have hrp := obimod_rpass hW hrdb a U'
  have hin : R.OBimod laws (ocomp laws (W.rpass rd a U') (ocomp laws (otensor laws g (rd a))
      (oadj laws (W.rpass rd a U)))) :=
    obimod_ocomp hrp (obimod_ocomp (obimod_otensor hg (hrdb a)) (obimod_oadj laws (obimod_rpass hW hrdb a U)))
  unfold transportInv
  rw [otensor_ocut_left laws he, ← ocut_ocomp, ocomp_ocut_right laws he _ _ hrp.1 hrp.2.1,
    pieceTrL_ocut hrdb a he hk (W.reach_some h).2 _ hin, ocut_smul]

include hA hW hrdb hrdadj in
/-- The inverse transport along a path of a pinned physical map is pinned physical. -/
theorem opinHolds_transportPathInv (path : List (Fin p)) {U U' : List W.T} {g : R.OMap (W.wword U) (W.wword U')}
    (hg : OPinHolds CL X g) : OPinHolds CL X (W.transportPathInv Ch path g) := by
  induction path generalizing g with
  | nil => exact hg
  | cons a path ih => exact ih (opinHolds_transportInv hA hW hrdb hrdadj a hg)

include hW hrdb in
/-- The inverse transport along a path of a bimodule map is a bimodule map. -/
theorem obimod_transportPathInv (path : List (Fin p)) {U U' : List W.T} {g : R.OMap (W.wword U) (W.wword U')}
    (hg : R.OBimod laws g) : R.OBimod laws (W.transportPathInv Ch path g) := by
  induction path generalizing g with
  | nil => exact hg
  | cons a path ih => exact ih (obimod_transportInv hW hrdb a hg)

include hW hrdb in
/-- **The exterior cut through an inverse transport along a path** (Lemma 15.17): the cut at the starting atom on the
input becomes the cut at the end atom on the output, piece by piece. -/
theorem transportPathInv_ocut (path : List (Fin p)) {e k : W.Atom} (hek : W.trm rd e path = some k)
    {U U' : List W.T} (g : R.OMap (W.wword U) (W.wword U')) (hg : R.OBimod laws g) :
    W.transportPathInv Ch path (ocut R e.1 g) = ocut R k.1 (W.transportPathInv Ch path g) := by
  induction path generalizing e g with
  | nil =>
    have hke : e = k := Option.some.inj hek
    subst hke
    rfl
  | cons a path ih =>
    rw [trm_cons] at hek
    obtain ⟨k', hk', hrest⟩ := Option.bind_eq_some_iff.mp hek
    show W.transportPathInv Ch path (W.transportInv Ch a (ocut R e.1 g)) =
      ocut R k.1 (W.transportPathInv Ch path (W.transportInv Ch a g))
    rw [transportInv_ocut hW hrdb a hk' g hg, ih hrest _ (obimod_transportInv hW hrdb a hg)]

include hA hW hrdb hrdadj in
/-- **The inverse transport along a path of an actual neutral diagram is an actual neutral diagram** at the end atom,
given that it is neutral: the cut at the starting atom moves to the exterior cut at the end of the inverse transport of
the uncut physical map. -/
theorem transportPathInv_mem_actDiag (path : List (Fin p)) {e k : W.Atom} (hek : W.trm rd e path = some k)
    {U U' : List W.T} {g : R.OMap (W.wword U) (W.wword U')} (hg : g ∈ W.actDiag CL X e.1 U U')
    (hneu : W.NeutralMap (W.transportPathInv Ch path g)) :
    W.transportPathInv Ch path g ∈ W.actDiag CL X k.1 U U' := by
  obtain ⟨-, T, hT, hTb, rfl⟩ := hg
  exact ⟨hneu, W.transportPathInv Ch path T, opinHolds_transportPathInv hA hW hrdb hrdadj path hT,
    obimod_transportPathInv hW hrdb path hTb, transportPathInv_ocut hW hrdb path hek T hTb⟩

/-! ## The transports of the actual span -/
include hA hW hrdb hrdadj in
/-- **The transport along a path carries the actual span at the end atom into the actual span at the starting atom**
(Section 15), given that the transports of the actual neutral diagrams are neutral: the transport is
linear and carries each actual neutral diagram to one. -/
theorem transportPath_mem_actSpan (path : List (Fin p)) {e k : W.Atom} (hek : W.trm rd e path = some k)
    {U U' : List W.T} (hneu : ∀ f ∈ W.actDiag CL X k.1 U U', W.NeutralMap (W.transportPath Ch path f))
    {f : R.OMap (W.wword U) (W.wword U')} (hf : f ∈ W.actSpan CL X k.1 U U') :
    W.transportPath Ch path f ∈ W.actSpan CL X e.1 U U' := by
  have hle : (W.actSpan CL X k.1 U U').map (W.transportPathL Ch path U U') ≤ W.actSpan CL X e.1 U U' := by
    unfold actSpan
    rw [Submodule.map_span, Submodule.span_le]
    rintro _ ⟨g, hg, rfl⟩
    exact Submodule.subset_span (transportPath_mem_actDiag hA hW hrdb hrdadj path hek hg (hneu g hg))
  exact hle (Submodule.mem_map_of_mem hf)

include hA hW hrdb hrdadj in
/-- **The inverse transport along a path carries the actual span at the starting atom into the actual span at the end
atom** (Lemma 15.17), given that the inverse transports of the actual neutral diagrams are neutral. -/
theorem transportPathInv_mem_actSpan (path : List (Fin p)) {e k : W.Atom} (hek : W.trm rd e path = some k)
    {U U' : List W.T} (hneu : ∀ g ∈ W.actDiag CL X e.1 U U', W.NeutralMap (W.transportPathInv Ch path g))
    {g : R.OMap (W.wword U) (W.wword U')} (hg : g ∈ W.actSpan CL X e.1 U U') :
    W.transportPathInv Ch path g ∈ W.actSpan CL X k.1 U U' := by
  have hle : (W.actSpan CL X e.1 U U').map (W.transportPathInvL Ch path U U') ≤ W.actSpan CL X k.1 U U' := by
    unfold actSpan
    rw [Submodule.map_span, Submodule.span_le]
    rintro _ ⟨g', hg', rfl⟩
    exact Submodule.subset_span (transportPathInv_mem_actDiag hA hW hrdb hrdadj path hek hg' (hneu g' hg'))
  exact hle (Submodule.mem_map_of_mem hg)


end Inverse

end WholeLifts

end RecordDatum

end SymPlGH.Evaluation.Odd.Record
