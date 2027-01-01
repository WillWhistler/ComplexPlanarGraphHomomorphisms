module

public import SymPlGH.Evaluation.Odd.Record.HullBentDensity
public import SymPlGH.Evaluation.Odd.Record.HullReaderTerms
public import SymPlGH.Evaluation.Odd.Record.PathGap
public import SymPlGH.Evaluation.Odd.Record.Whole.WholeDictTable
public import SymPlGH.Evaluation.Odd.Record.Whole.WholeLiftsTransport

@[expose] public section

attribute [local simp] Function.swap

/-!
# The densities of the flat trees at an atom: rank one, product by intervals, actual marginals

Theorem 15.20 (`u` lies in the range of `1_(T_1) ⊗ J ⊗ 1_(T_2)` by the range identity `J f = f`, and a pure state
supported on a rank-one projection of a subsystem is a product across that cut; each block density is the marginal of
the actual whole density taken by the neutral units).

The marginal of a state of a word of pieces at a mask is the diagram that keeps the masked letters and closes the
others by the adjoints of their units (`Diag.maskDR`); its fibre reading is the plain marginal of the coordinates
(`omega_maskDR`).
-/

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open PlanarCounting.Statement (ExactFieldPresentation)
open Matrix
open SymPlGH.Evaluation.Odd.Overlap (SiteMatrix siteKron siteAdj siteUnit)

namespace RecordDatum

namespace WholeLifts

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {W : R.WholeLifts laws}

/-! ### The marginal diagram -/

section Marginal

variable (G' : VGens R) (ty : Fin G'.pieces → W.T)

/-- **The positive trace of a letter**, as a diagram over the whole letters: the adjoint of its unit. -/
def Diag.traceLetterR (a : Fin G'.pieces) : Diag (readingGens ty G'.spin G'.parity) [a] [] :=
  Diag.adj (Diag.unit (G := readingGens ty G'.spin G'.parity) a)

open HullProduct in
/-- **The marginal of a word of pieces at a mask**, as a diagram over the whole letters: the identity at the kept
letters and the positive trace at the others, tensored in the order of the word. -/
def Diag.maskDR : ∀ (U : List (Fin G'.pieces)) (m : List Bool),
    Diag (readingGens ty G'.spin G'.parity) U (maskW G' U m)
  | [], _ => Diag.id (G := readingGens ty G'.spin G'.parity) []
  | a :: U, true :: m => (Diag.tensor (Diag.id (G := readingGens ty G'.spin G'.parity) [a]) (Diag.maskDR U m) :
      Diag (readingGens ty G'.spin G'.parity) ([a] ++ U) ([a] ++ maskW G' U m))
  | a :: U, false :: m => (Diag.tensor (Diag.traceLetterR G' ty a) (Diag.maskDR U m) :
      Diag (readingGens ty G'.spin G'.parity) ([a] ++ U) ([] ++ maskW G' U m))
  | a :: U, [] => (Diag.tensor (Diag.traceLetterR G' ty a) (Diag.maskDR U []) :
      Diag (readingGens ty G'.spin G'.parity) ([a] ++ U) ([] ++ maskW G' U []))

open HullProduct in
/-- **The fibre reading of the marginal diagram is the plain marginal** of the coordinates (`VDiag.maskD`). -/
theorem omega_maskDR : ∀ (U : List (Fin G'.pieces)) (m : List Bool),
    (Diag.maskDR G' ty U m).omega = (VDiag.maskD G' U m).omega
  | [], _ => rfl
  | a :: U, true :: m => by
    simp only [Diag.maskDR, VDiag.maskD, Diag.omega, VDiag.omega, omega_maskDR U m]
    rfl
  | a :: U, false :: m => by
    simp only [Diag.maskDR, Diag.traceLetterR, VDiag.maskD, Diag.omega, VDiag.omega, VDiag.traceLetter,
      omega_maskDR U m]
    rfl
  | a :: U, [] => by
    simp only [Diag.maskDR, Diag.traceLetterR, VDiag.maskD, Diag.omega, VDiag.omega, VDiag.traceLetter,
      omega_maskDR U []]
    rfl

end Marginal

/-! ### The reading of a placed state -/

section Placed

variable {p : ℕ} {ty : Fin p → W.T} {sp : Fin p → ℕ} {par : Fin p → ℕ → ZMod 2}

/-- The cut unit of a word of pieces is a state at the atom. -/
theorem neutralAt_ocut_unitWord (hW : W.Laws) (e : W.Atom) (M : List (Fin p)) :
    W.NeutralAt e (U := []) (ocut R e.1 (W.unitWord (M.map ty))) :=
  ⟨neutralMap_ocut hW e.2.1 (neutralMap_unitWord hW _), ocut_ocut_atom e _⟩

/-- **The tensor product of two states at the atom, on two words**, is a state at the atom of the joined word. -/
theorem neutralAt_otensor_pair (hW : W.Laws) {e : W.Atom} (M N : List (Fin p))
    {x : R.OMap [] (W.wword (M.map ty))} {y : R.OMap [] (W.wword (N.map ty))}
    (hx : W.NeutralAt e (U := []) x) (hy : W.NeutralAt e (U := []) y) :
    W.NeutralAt e (U := ([] : List (Fin p)).map ty) (U' := (M ++ N).map ty)
      (ocast R (u' := W.wword (([] : List (Fin p)).map ty)) (by simp [wword]) (W.wword_map_append_ty ty M N).symm
        (otensor laws x y)) := by
  refine ⟨neutralMap_of_heq rfl (List.map_append ..).symm ((heq_ocast _ _ _).trans (heq_ocast _ _ _).symm)
    (neutralMap_otensor hW hx.1 hy.1), ?_⟩
  rw [ocut_ocast, ← otensor_ocut_left laws e.2.1.1, show ocut R e.1 x = x from hx.2]

/-- The cut placed state is the joined tensor product of the cut units and the state. -/
theorem ocut_placeMidP (hW : W.Laws) {e : W.Atom} (Lw M Rw : List (Fin p)) {y : R.OMap [] (W.wword (M.map ty))}
    (hy : W.NeutralAt e (U := []) y) :
    ocut R e.1 (W.placeMidP ty Lw M Rw y) =
      ocast R (u' := W.wword (([] : List (Fin p)).map ty)) (by simp [wword])
        (W.wword_map_append_ty ty (Lw ++ M) Rw).symm
        (otensor laws (ocast R (u' := W.wword (([] : List (Fin p)).map ty)) (by simp [wword])
          (W.wword_map_append_ty ty Lw M).symm (otensor laws (ocut R e.1 (W.unitWord (Lw.map ty))) y))
          (ocut R e.1 (W.unitWord (Rw.map ty)))) := by
  have hL := neutralAt_ocut_unitWord (ty := ty) hW e Lw
  have hR := neutralAt_ocut_unitWord (ty := ty) hW e Rw
  have hLy := neutralAt_otensor_pair hW Lw M hL hy
  -- the cuts move to the factors
  have e1 : ocut R e.1 (otensor laws (otensor laws (W.unitWord (Lw.map ty)) y) (W.unitWord (Rw.map ty))) =
      otensor laws (otensor laws (ocut R e.1 (W.unitWord (Lw.map ty))) y) (ocut R e.1 (W.unitWord (Rw.map ty))) := by
    have hA := obimod_otensor (obimod_ocut e.2.1.1 (obimod_unitWord hW (Lw.map ty))) hy.1.1
    refine Eq.symm ((otensor_ocut_right_of_proj hW e.2.1 hA (ocomp_oid_right laws _) _
      (obimod_unitWord hW (Rw.map ty)).1).trans ?_)
    refine (congrArg (ocut R e.1) ((congrArg (fun A => otensor laws A (W.unitWord (Rw.map ty)))
      (otensor_ocut_left laws e.2.1.1 _ _)).trans (otensor_ocut_left laws e.2.1.1 _ _))).trans ?_
    exact ocut_ocut_atom e _
  rw [placeMidP_eq_otensor, ocut_ocast, e1]
  apply eq_of_heq
  refine (heq_ocast _ _ _).trans ((heq_otensor (by simp [wword]) (by simp [wword]) rfl rfl
    (heq_ocast _ _ _).symm HEq.rfl).trans (heq_ocast _ _ _).symm)

/-- **The reading of a placed state** (Section 15): at an atom, the reading of a state of the middle word
placed between the units and cut by the atom is the Kronecker product of the identities of the outer words and its
reading. -/
theorem omega_placeMidP {base : Fin p → Fin R.letters} {rd : R.PieceReaders base} {Ch : W.LocalCharts rd}
    (hW : W.Laws) {e : W.Atom} {ρ : W.AtomReading Ch.ty sp par e} (hρ : ρ.Laws) (Lw M Rw : List (Fin p))
    {y : R.OMap [] (W.wword (M.map Ch.ty))} (hy : W.NeutralAt e (U := []) y) :
    ρ.omega [] (Lw ++ M ++ Rw) (cplx (ocut R e.1 (W.placeMidP Ch.ty Lw M Rw y))) =
      siteKron (siteKron (VerificationData.opCoordsOf par Lw 1) (ρ.omega [] M (cplx y)))
        (VerificationData.opCoordsOf par Rw 1) := by
  have hL := neutralAt_ocut_unitWord (ty := Ch.ty) hW e Lw
  have hR := neutralAt_ocut_unitWord (ty := Ch.ty) hW e Rw
  have hLy := neutralAt_otensor_pair hW Lw M hL hy
  have h1 : ρ.omega [] (Lw ++ M ++ Rw) (cplx (ocast R (u' := W.wword (([] : List (Fin p)).map Ch.ty))
      (by simp [wword]) (W.wword_map_append_ty Ch.ty (Lw ++ M) Rw).symm
      (otensor laws (ocast R (u' := W.wword (([] : List (Fin p)).map Ch.ty)) (by simp [wword])
        (W.wword_map_append_ty Ch.ty Lw M).symm (otensor laws (ocut R e.1 (W.unitWord (Lw.map Ch.ty))) y))
        (ocut R e.1 (W.unitWord (Rw.map Ch.ty)))))) =
      siteKron (ρ.omega [] (Lw ++ M) (cplx (ocast R (u' := W.wword (([] : List (Fin p)).map Ch.ty))
        (by simp [wword]) (W.wword_map_append_ty Ch.ty Lw M).symm
        (otensor laws (ocut R e.1 (W.unitWord (Lw.map Ch.ty))) y))))
        (ρ.omega [] Rw (cplx (ocut R e.1 (W.unitWord (Rw.map Ch.ty))))) :=
    hρ.omega_tensor (U := []) (V := Lw ++ M) (U' := []) (V' := Rw) _ _ hLy hR
  have h2 : ρ.omega [] (Lw ++ M) (cplx (ocast R (u' := W.wword (([] : List (Fin p)).map Ch.ty))
      (by simp [wword]) (W.wword_map_append_ty Ch.ty Lw M).symm
      (otensor laws (ocut R e.1 (W.unitWord (Lw.map Ch.ty))) y))) =
      siteKron (ρ.omega [] Lw (cplx (ocut R e.1 (W.unitWord (Lw.map Ch.ty))))) (ρ.omega [] M (cplx y)) :=
    hρ.omega_tensor (U := []) (V := Lw) (U' := []) (V' := M) _ _ hL hy
  erw [ocut_placeMidP hW Lw M Rw hy, h1, h2, omega_unitWord hW hρ Lw, omega_unitWord hW hρ Rw]

end Placed

/-! ### The normalized bent density of a twisted state -/

section Bent

variable {q : ℕ} {CL : RecordCodeLegs R laws q} {X : LegGens R q} {p : ℕ} {base : Fin p → Fin R.letters}
  {rd : R.PieceReaders base} {Ch : W.LocalCharts rd}

/-- The density of a state cut at the output by `α_g(e₀)` is `v e₀ v^*`. -/
theorem ocut_density_twisted {w : List (Fin R.letters)} (v : R.OMap [] w) {g : R.Perms}
    (hv : R.Twisted laws g (atUnit (R.regAlgebra laws) v)) (hvL : R.LeftLinear v) {e₀ : R.Reg → L.K}
    (he₀ : R.IsCentral e₀) (hee : R.prod e₀ e₀ = e₀) (hes : R.star e₀ = e₀) :
    ocut R (R.slotAction g *ᵥ e₀) (ocomp laws v (oadj laws v)) =
      ocomp laws (ocut R (R.slotAction g *ᵥ e₀) v) (oadj laws (ocut R (R.slotAction g *ᵥ e₀) v)) := by
  rw [ocut_ocomp, ocut_twisted v hv hvL he₀, oadj_ocomp, oadj_ocut_oid he₀ hes,
    ocomp_assoc laws (ocomp laws v (ocut R e₀ (oid laws []))) (ocut R e₀ (oid laws [])) (oadj laws v),
    ← ocomp_assoc laws v (ocut R e₀ (oid laws [])) (ocut R e₀ (oid laws [])),
    VerificationData.ocomp_ocut_oid_self he₀ hee]

/-- **The normalized bent density of a twisted state is a normalized projection state** (Theorem 15.20; if `h f ≠ 0`,
then `f^* h f = λ h 1_(L_g)` with `λ > 0`, and for `u := h f / λ^(1/2)` the projection `P := u u^*` is an actual even
projection whose image has rank one): for a state `v` of a path `U` with actual cut bent densities, live from the atom
`e = α_g(e₀)`, fixed by the readers of the path, twisted by `α_g` and linear on both sides, whose bent density
`x = bend_U(v v^*)` is neutral and pairs with the unit of the word to the scalar `c ≠ 0` at `e`, the state `c⁻¹ e x`
is a normalized projection state at `e`, when the action of a product of states is the composite of their actions
(Lemma 15.17). -/
theorem normProj_bentDensity (hW : W.Laws) (hC : Ch.Laws) (hRd : W.ReaderLaws rd)
    (hrb : ∀ a, R.OBimod laws (rd a)) (hri : ∀ a, ocomp laws (rd a) (rd a) = rd a)
    (hra : ∀ a, oadj laws (rd a) = rd a) (snake : R.Snake) (hb : R.StandardBends)
    (hlsupp : ∀ (a : Fin p) (e : W.Atom), W.reach rd a e ≠ none → R.prod e.1 (Ch.leftSupp a) = e.1)
    (hmul : ∀ (U : List (Fin p)) {x y : R.OMap [] (W.wword (U.map Ch.ty))}, R.OBimod laws x → R.OBimod laws y →
      W.act Ch U (W.stateMul (U.map Ch.ty) x y) = ocomp laws (W.act Ch U x) (W.act Ch U y))
    (U : List (Fin p)) {e k : W.Atom} (he : W.trm rd e U = some k)
    (v : R.OMap [] (U.map base)) (hσ : W.BendActual CL X Ch U v) {g : R.Perms}
    (hv : R.Twisted laws g (atUnit (R.regAlgebra laws) v)) (hvl : R.OLin laws v) (hvL : R.LeftLinear v)
    (hvr : ocomp laws (readerWord laws rd U) v = v)
    {e₀ : R.Reg → L.K} (he₀ : R.IsCentral e₀) (hee : R.prod e₀ e₀ = e₀) (hes : R.star e₀ = e₀)
    (hge : R.slotAction g *ᵥ e₀ = e.1)
    (hx : W.NeutralMap (U := []) (W.bend Ch U (ocomp laws v (oadj laws v)))) {c : L.K} (hc0 : c ≠ 0)
    (hc : ocut R e.1 (ocomp laws (oadj laws (W.unitWord (U.map Ch.ty))) (W.bend Ch U (ocomp laws v (oadj laws v)))) =
      c • ocut R e.1 (oid laws [])) :
    W.NormProj CL X Ch e U (c⁻¹ • ocut R e.1 (W.bend Ch U (ocomp laws v (oadj laws v)))) := by
  have hec : R.IsCentral e.1 := e.2.1.1
  have hB : R.OBimod laws (ocomp laws v (oadj laws v)) := obimod_ocomp_oadj_twisted v hv hvl hvL
  -- the scalar of `v^* v` on the input cut
  have hgram : ocut R e₀ (ocomp laws (oadj laws v) v) = c • ocut R e₀ (oid laws []) :=
    oadj_ocomp_of_bentDensity hW hC hRd hrb hri hra snake hb hlsupp U he v hv hvl hvL hvr he₀ hge hx hc
  -- the scalar is real
  have he₀0 : e₀ ≠ 0 := by
    intro h0
    apply e.2.2.2.2.1
    rw [← hge, h0, Matrix.mulVec_zero]
  have hone : ocut R e₀ (oid laws []) ≠ 0 := VerificationInput.ocut_oid_nil_ne_zero (laws := laws) he₀0
  have hreal : R.conj c = c := by
    have hvv := obimod_oadj_ocomp_twisted v hv hvl
    have h1 : oadj laws (ocut R e₀ (ocomp laws (oadj laws v) v)) = ocut R e₀ (ocomp laws (oadj laws v) v) := by
      rw [oadj_ocut laws he₀ _ hvv.2.1, hes, oadj_ocomp, oadj_oadj laws v hvL]
    have h2 : R.conj c • ocut R e₀ (oid laws []) = c • ocut R e₀ (oid laws []) := by
      have e1 : oadj laws (c • ocut R e₀ (oid laws [])) = R.conj c • ocut R e₀ (oid laws []) := by
        rw [oadj_smul, oadj_ocut_oid he₀ hes]
      rw [← e1, ← hgram, h1]
    have h3 : (R.conj c - c) • ocut R e₀ (oid laws []) = 0 := by rw [sub_smul, h2, sub_self]
    exact sub_eq_zero.mp ((smul_eq_zero.mp h3).resolve_right hone)
  -- the action of the normalized state
  have hBr : ocomp laws (readerWord laws rd U) (ocomp laws (ocomp laws v (oadj laws v)) (readerWord laws rd U)) =
      ocomp laws v (oadj laws v) := readerWord_density (oadj_readerWord_of hrb hra U) v hvr
  have hact : W.act Ch U (c⁻¹ • ocut R e.1 (W.bend Ch U (ocomp laws v (oadj laws v)))) =
      c⁻¹ • ocut R e.1 (ocomp laws v (oadj laws v)) := by
    rw [act_smul, act_ocut hW hC U hec, act_bend hW hC hRd hrb snake U hB, hBr]
  -- the cut density squares to `c` times itself
  have hdens := density_sq_ocut_twisted v hv hvl hvL he₀ hee hes hgram
  rw [← ocut_density_twisted v hv hvL he₀ hee hes, hge] at hdens
  have hsq : ocomp laws (c⁻¹ • ocut R e.1 (ocomp laws v (oadj laws v)))
      (c⁻¹ • ocut R e.1 (ocomp laws v (oadj laws v))) = c⁻¹ • ocut R e.1 (ocomp laws v (oadj laws v)) := by
    rw [ocomp_smul_left, ocomp_smul_right, hdens, smul_smul, smul_smul]
    first | refine congrArg (fun t => t • _) ?_ | congr 1
    field_simp
  -- the normalized state is neutral at `e` and a bimodule map
  have hzb : R.OBimod laws (c⁻¹ • ocut R e.1 (W.bend Ch U (ocomp laws v (oadj laws v)))) :=
    obimod_smul _ (obimod_ocut hec (obimod_bend hW hC U hB))
  have hzN : W.NeutralAt e (U := []) (c⁻¹ • ocut R e.1 (W.bend Ch U (ocomp laws v (oadj laws v)))) :=
    ⟨neutralMap_smul _ (neutralMap_ocut hW e.2.1 hx),
      (ocut_smul _ _ _).trans (congrArg (c⁻¹ • ·) (ocut_ocut_atom e _))⟩
  -- idempotent
  have hidem : W.stateMul (U.map Ch.ty) (c⁻¹ • ocut R e.1 (W.bend Ch U (ocomp laws v (oadj laws v))))
      (c⁻¹ • ocut R e.1 (W.bend Ch U (ocomp laws v (oadj laws v)))) =
        c⁻¹ • ocut R e.1 (W.bend Ch U (ocomp laws v (oadj laws v))) := by
    have hpN := neutralAt_stateMul hW U hzN hzN
    have h := act_inj hW hC hrb snake hri hlsupp U he hpN.1 hzN.1 (by rw [hmul U hzb hzb, hact, hsq])
    exact hpN.2.symm.trans (h.trans hzN.2)
  -- unit trace
  have hua := obimod_oadj laws (obimod_unitWord hW (U.map Ch.ty))
  have htr : ocomp laws (oadj laws (W.unitWord (U.map Ch.ty)))
      (c⁻¹ • ocut R e.1 (W.bend Ch U (ocomp laws v (oadj laws v)))) = ocut R e.1 (oid laws []) := by
    rw [ocomp_smul_right, ocomp_ocut_right laws hec _ _ hua.1 hua.2.1, hc, smul_smul, inv_mul_cancel₀ hc0,
      one_smul]
  -- unit norm, through the bend trace of the action
  have hasa : oadj laws (c⁻¹ • ocut R e.1 (ocomp laws v (oadj laws v))) =
      c⁻¹ • ocut R e.1 (ocomp laws v (oadj laws v)) := by
    rw [oadj_smul, map_inv₀, hreal, oadj_ocut laws hec _ hB.2.1, e.2.2.1, oadj_ocomp, oadj_oadj laws v hvL]
  have hnorm : ocomp laws (oadj laws (c⁻¹ • ocut R e.1 (W.bend Ch U (ocomp laws v (oadj laws v)))))
      (c⁻¹ • ocut R e.1 (W.bend Ch U (ocomp laws v (oadj laws v)))) = ocut R e.1 (oid laws []) := by
    have hza := obimod_oadj laws hzN.1.1
    have hzz : ocut R e.1 (ocomp laws (oadj laws (c⁻¹ • ocut R e.1 (W.bend Ch U (ocomp laws v (oadj laws v)))))
        (c⁻¹ • ocut R e.1 (W.bend Ch U (ocomp laws v (oadj laws v))))) =
        ocomp laws (oadj laws (c⁻¹ • ocut R e.1 (W.bend Ch U (ocomp laws v (oadj laws v)))))
          (c⁻¹ • ocut R e.1 (W.bend Ch U (ocomp laws v (oadj laws v)))) :=
      (ocomp_ocut_right laws hec _ _ hza.1 hza.2.1).symm.trans (congrArg (ocomp laws (oadj laws _)) hzN.2)
    have hu : ocut R e.1 (ocomp laws (oadj laws (W.unitWord (U.map Ch.ty)))
        (c⁻¹ • ocut R e.1 (W.bend Ch U (ocomp laws v (oadj laws v))))) = ocut R e.1 (oid laws []) := by
      rw [htr, ocut_ocut laws, e.2.2.2.1]
    rw [← hzz, ← bendTrace_act_adj hW hC hrb snake hri hlsupp U he hzN.1 hzN.1, hact, hasa, hsq, ← hact,
      bendTrace_act hW hC hrb snake hri hra hlsupp U he hzN.1, hu]
  obtain ⟨T₀, hT₀, hT₀b, hT₀e⟩ := hσ e
  exact ⟨⟨hzN.1, c⁻¹ • T₀, opinHolds_smul c⁻¹ hT₀, obimod_smul _ hT₀b, by rw [hT₀e]; exact (ocut_smul _ _ _).symm⟩,
    hidem, htr, hnorm⟩

/-- The operator of a scaled state is the scaled operator. -/
theorem AtomReading.op_smul {sp : Fin p → ℕ} {par : Fin p → ℕ → ZMod 2} {e : W.Atom}
    (ρ : W.AtomReading Ch.ty sp par e) (U : List (Fin p)) (c : L.K) (x : R.OMap [] (W.wword (U.map Ch.ty))) :
    ρ.op U (c • x) = L.complexEmbedding c • ρ.op U x := by
  have h : ρ.omega [] U (cplx (c • x)) = L.complexEmbedding c • ρ.omega [] U (cplx x) := by
    exact (congrArg (ρ.omega [] U) (SymPlGH.Evaluation.Odd.Record.cplx_smul c x)).trans (map_smul _ _ _)
  unfold AtomReading.op
  rw [h]
  ext s s'
  simp only [opOf, Matrix.smul_apply, smul_eq_mul]
  ring

/-- **The density of a twisted state at an atom has rank one** (Section 15): under the hypotheses of
`normProj_bentDensity`, in a reading at `e` the operator of the cut bent density `e bend_U(v v^*)` is `c` times the
projection on a homogeneous unit vector `φ`, the stored column of the normalized state. -/
theorem op_bentDensity (hW : W.Laws) (hC : Ch.Laws) (hRd : W.ReaderLaws rd)
    (hrb : ∀ a, R.OBimod laws (rd a)) (hri : ∀ a, ocomp laws (rd a) (rd a) = rd a)
    (hra : ∀ a, oadj laws (rd a) = rd a) (snake : R.Snake) (hb : R.StandardBends)
    (hlsupp : ∀ (a : Fin p) (e : W.Atom), W.reach rd a e ≠ none → R.prod e.1 (Ch.leftSupp a) = e.1)
    (hmul : ∀ (U : List (Fin p)) {x y : R.OMap [] (W.wword (U.map Ch.ty))}, R.OBimod laws x → R.OBimod laws y →
      W.act Ch U (W.stateMul (U.map Ch.ty) x y) = ocomp laws (W.act Ch U x) (W.act Ch U y))
    {sp : Fin p → ℕ} {par : Fin p → ℕ → ZMod 2}
    (U : List (Fin p)) {e k : W.Atom} (he : W.trm rd e U = some k) (ρ : W.AtomReading Ch.ty sp par e)
    (hρ : ρ.Laws) (v : R.OMap [] (U.map base)) (hσ : W.BendActual CL X Ch U v) {g : R.Perms}
    (hv : R.Twisted laws g (atUnit (R.regAlgebra laws) v)) (hvl : R.OLin laws v) (hvL : R.LeftLinear v)
    (hvr : ocomp laws (readerWord laws rd U) v = v)
    {e₀ : R.Reg → L.K} (he₀ : R.IsCentral e₀) (hee : R.prod e₀ e₀ = e₀) (hes : R.star e₀ = e₀)
    (hge : R.slotAction g *ᵥ e₀ = e.1)
    (hx : W.NeutralMap (U := []) (W.bend Ch U (ocomp laws v (oadj laws v)))) {c : L.K} (hc0 : c ≠ 0)
    (hc : ocut R e.1 (ocomp laws (oadj laws (W.unitWord (U.map Ch.ty))) (W.bend Ch U (ocomp laws v (oadj laws v)))) =
      c • ocut R e.1 (oid laws [])) :
    ∃ φ : Spinor sp U, ρ.op U (ocut R e.1 (W.bend Ch U (ocomp laws v (oadj laws v)))) =
        L.complexEmbedding c • vecMulVec φ (Star.star φ) ∧ Spinor.Homogeneous par φ ∧
      ∑ s, Star.star (φ s) * φ s = 1 := by
  have hz := normProj_bentDensity hW hC hRd hrb hri hra snake hb hlsupp hmul U he v hσ hv hvl hvL hvr he₀ hee
    hes hge hx hc0 hc
  obtain ⟨h1, h2, h3⟩ := op_normProj hW hρ hz
  refine ⟨_, ?_, h2, h3⟩
  have hcz : ocut R e.1 (W.bend Ch U (ocomp laws v (oadj laws v))) =
      c • (c⁻¹ • ocut R e.1 (W.bend Ch U (ocomp laws v (oadj laws v)))) := by
    rw [smul_smul, mul_inv_cancel₀ hc0, one_smul]
  conv_lhs => rw [hcz]
  rw [AtomReading.op_smul, h1]

/-! ### The placed hull projection multiplies the bent density by its scalar -/

/-- **The placed transported hull projection multiplies the cut bent density by its scalar** (Theorem 15.20; `u` lies
in the range of `1_(T_1) ⊗ J ⊗ 1_(T_2)` by the range identity `J f = f`; the gap equation): for a state
`v = (Θ_L ⊗ v_B ⊗ Θ_{R'}) y` of a path `L M R'` live from the atom `e`, along which `e` reaches `k = α_g(k₀)` after
`L`, with `v_B` of `M` fixed by its readers, twisted by `α_g`, linear on both sides and `v_B^* v_B = c_B` on `k₀`, the
state `P` of `L M R'` placing the transport along `L` of `k bend_M(v_B v_B^*)` between the units satisfies
`(e P) ⋆ (e x) = c_B e x` for the bent density `x = bend(v v^*)`, when the action of a product of states is the
composite of their actions (Lemma 15.17) and the transport along `L` keeps the neutral maps, the cut and the passage
of the readers (Lemma 15.17). -/
theorem stateMul_placed_bentDensity (hW : W.Laws) (hC : Ch.Laws) (hRd : W.ReaderLaws rd)
    (hrb : ∀ a, R.OBimod laws (rd a)) (hri : ∀ a, ocomp laws (rd a) (rd a) = rd a)
    (hra : ∀ a, oadj laws (rd a) = rd a) (snake : R.Snake)
    (hlsupp : ∀ (a : Fin p) (e : W.Atom), W.reach rd a e ≠ none → R.prod e.1 (Ch.leftSupp a) = e.1)
    (hmul : ∀ (U : List (Fin p)) {x y : R.OMap [] (W.wword (U.map Ch.ty))}, R.OBimod laws x → R.OBimod laws y →
      W.act Ch U (W.stateMul (U.map Ch.ty) x y) = ocomp laws (W.act Ch U x) (W.act Ch U y))
    (htrp : ∀ (L' : List (Fin p)) {e k : W.Atom}, W.trm rd e L' = some k → ∀ {U U' : List W.T}
      {f : R.OMap (W.wword U) (W.wword U')}, W.NeutralMap f → ocut R k.1 f = f →
        W.NeutralMap (W.transportPath Ch L' f) ∧ ocut R e.1 (W.transportPath Ch L' f) = W.transportPath Ch L' f ∧
          ocomp laws (W.rpassWord rd L' U') (otensor laws (W.transportPath Ch L' f) (readerWord laws rd L')) =
            ocomp laws (otensor laws (readerWord laws rd L') f) (W.rpassWord rd L' U))
    (Lw Mw Rw : List (Fin p)) {e k k' : W.Atom} (he : W.trm rd e Lw = some k)
    (he' : W.trm rd e (Lw ++ Mw ++ Rw) = some k')
    (vB : R.OMap [] (Mw.map base)) {g : R.Perms} (hv : R.Twisted laws g (atUnit (R.regAlgebra laws) vB))
    (hvl : R.OLin laws vB) (hvL : R.LeftLinear vB) (hvr : ocomp laws (readerWord laws rd Mw) vB = vB)
    {k₀ : R.Reg → L.K} (hk₀ : R.IsCentral k₀) (hkk : R.prod k₀ k₀ = k₀) (hgk : R.slotAction g *ᵥ k₀ = k.1)
    {cB : L.K} (hcB : ocut R k₀ (ocomp laws (oadj laws vB) vB) = cB • ocut R k₀ (oid laws []))
    (hxB : W.NeutralMap (U := []) (W.bend Ch Mw (ocomp laws vB (oadj laws vB))))
    (y : R.OMap [] (Lw.map base ++ [] ++ Rw.map base)) (v : R.OMap [] ((Lw ++ Mw ++ Rw).map base))
    (hvy : v = ocast R rfl (by simp)
      (ocomp laws (otensor laws (otensor laws (readerWord laws rd Lw) vB) (readerWord laws rd Rw)) y))
    (hBv : R.OBimod laws (ocomp laws v (oadj laws v)))
    (hvrv : ocomp laws (readerWord laws rd (Lw ++ Mw ++ Rw))
      (ocomp laws (ocomp laws v (oadj laws v)) (readerWord laws rd (Lw ++ Mw ++ Rw))) = ocomp laws v (oadj laws v))
    (hx : W.NeutralMap (U := []) (W.bend Ch (Lw ++ Mw ++ Rw) (ocomp laws v (oadj laws v)))) :
    W.stateMul ((Lw ++ Mw ++ Rw).map Ch.ty)
        (ocut R e.1 (W.placeMidP Ch.ty Lw Mw Rw
          (W.transportPath Ch Lw (U := []) (ocut R k.1 (W.bend Ch Mw (ocomp laws vB (oadj laws vB)))))))
        (ocut R e.1 (W.bend Ch (Lw ++ Mw ++ Rw) (ocomp laws v (oadj laws v)))) =
      cB • ocut R e.1 (W.bend Ch (Lw ++ Mw ++ Rw) (ocomp laws v (oadj laws v))) := by
  have hec : R.IsCentral e.1 := e.2.1.1
  have hzN : W.NeutralMap (U := []) (ocut R k.1 (W.bend Ch Mw (ocomp laws vB (oadj laws vB)))) :=
    neutralMap_ocut hW k.2.1 hxB
  have hzk : ocut R k.1 (ocut R k.1 (W.bend Ch Mw (ocomp laws vB (oadj laws vB)))) =
      ocut R k.1 (W.bend Ch Mw (ocomp laws vB (oadj laws vB))) := ocut_ocut_atom k _
  obtain ⟨hτN, hτe, -⟩ := htrp Lw he hzN hzk
  -- the placed state and the bent density are states at `e`
  have hPN : W.NeutralAt e (U := []) (ocut R e.1 (W.placeMidP Ch.ty Lw Mw Rw
      (W.transportPath Ch Lw (U := []) (ocut R k.1 (W.bend Ch Mw (ocomp laws vB (oadj laws vB))))))) := by
    erw [ocut_placeMidP hW Lw Mw Rw ⟨hτN, hτe⟩]
    exact neutralAt_otensor_pair hW (Lw ++ Mw) Rw
      (neutralAt_otensor_pair hW Lw Mw (neutralAt_ocut_unitWord hW e Lw) ⟨hτN, hτe⟩)
      (neutralAt_ocut_unitWord hW e Rw)
  have hxN : W.NeutralAt e (U := []) (ocut R e.1 (W.bend Ch (Lw ++ Mw ++ Rw) (ocomp laws v (oadj laws v)))) :=
    ⟨neutralMap_ocut hW e.2.1 hx, ocut_ocut_atom e _⟩
  -- the action of the bent density
  have hactx : W.act Ch (Lw ++ Mw ++ Rw) (W.bend Ch (Lw ++ Mw ++ Rw) (ocomp laws v (oadj laws v))) =
      ocomp laws v (oadj laws v) := by
    rw [act_bend hW hC hRd hrb snake _ hBv, hvrv]
  -- the gap equation and the range identity
  have hgap := act_gap hW hC hrb hRd hri snake htrp Lw Mw Rw he hzN hzk
  have hsand := ocut_sandwich_act_bend hW hC hRd hrb hri hra snake Lw Mw Rw he vB hv hvl hvL hvr hk₀ hkk hgk hcB y
  have hfix : ocut R e.1 (ocomp laws (W.act Ch (Lw ++ Mw ++ Rw) (W.placeMidP Ch.ty Lw Mw Rw
      (W.transportPath Ch Lw (U := []) (ocut R k.1 (W.bend Ch Mw (ocomp laws vB (oadj laws vB))))))) v) =
      cB • ocut R e.1 v := by
    rw [ocut_ocomp, hgap, hvy, ocut_ocast, ← ocast_ocomp, ← ocut_ocomp]
    erw [hsand]
    rw [ocast_smul, ocut_ocast]
  set P := W.placeMidP Ch.ty Lw Mw Rw
    (W.transportPath Ch Lw (U := []) (ocut R k.1 (W.bend Ch Mw (ocomp laws vB (oadj laws vB))))) with hPdef
  set x := W.bend Ch (Lw ++ Mw ++ Rw) (ocomp laws v (oadj laws v)) with hxdef
  -- the range identity on the density
  have hfix2 : ocut R e.1 (ocomp laws (W.act Ch (Lw ++ Mw ++ Rw) P) (ocomp laws v (oadj laws v))) =
      cB • ocut R e.1 (ocomp laws v (oadj laws v)) := by
    rw [ocomp_assoc, ocut_ocomp, hfix, ocomp_smul_left, ← ocut_ocomp]
  -- the action of the product of the cut states
  have hPb : R.OBimod laws (ocut R e.1 P) := hPN.1.1
  have hxb : R.OBimod laws (ocut R e.1 x) := hxN.1.1
  have hg : R.OBimod laws (W.act Ch (Lw ++ Mw ++ Rw) (ocut R e.1 P)) := obimod_act hW hC (Lw ++ Mw ++ Rw) hPb
  have hact2 : W.act Ch (Lw ++ Mw ++ Rw) (W.stateMul _ (ocut R e.1 P) (ocut R e.1 x)) =
      W.act Ch (Lw ++ Mw ++ Rw) (cB • ocut R e.1 x) := by
    rw [hmul (Lw ++ Mw ++ Rw) (x := ocut R e.1 P) (y := ocut R e.1 x) hPb hxb, act_smul, act_ocut hW hC _ hec x,
      hactx, ocomp_ocut_right laws hec _ _ hg.1 hg.2.1, act_ocut hW hC _ hec P, ← ocut_ocomp, ocut_ocut_atom, hfix2]
  have hpN := neutralAt_stateMul hW (Lw ++ Mw ++ Rw) hPN hxN
  have hinj := act_inj hW hC hrb snake hri hlsupp _ he' hpN.1 (neutralMap_smul cB hxN.1)
    (congrArg (ocut R e.1) hact2)
  exact hpN.2.symm.trans (hinj.trans ((ocut_smul _ _ _).trans (congrArg (cB • ·) hxN.2)))

end Bent

/-! ### The placed projection read at an atom fixes the line of the bent density -/

section Fix

/-- **A spinor of a word as a function of the lists of indices**, zero off the basis tuples. -/
def spinorFun {p : ℕ} {sp : Fin p → ℕ} {U : List (Fin p)} (ψ : Spinor sp U) : List ℕ → ℂ :=
  fun l => ((idxOfNats (spin := sp) U l).map ψ).getD 0

/-- The spinor read as a function of the natural numbers of an index is its entry at the index. -/
theorem spinorFun_wordIdxNats {p : ℕ} {sp : Fin p → ℕ} {U : List (Fin p)} (ψ : Spinor sp U) (w : WordIdx sp U) :
    spinorFun ψ (wordIdxNats w) = ψ w := by
  simp only [spinorFun, idxOfNats_wordIdxNats, Option.map_some, Option.getD_some]

open HullProduct in
/-- The reading of the unit diagram of a word is the operator coordinates of the identity. -/
theorem omega_unitWord_eq_opCoordsOf (G : VGens R) : ∀ M : List (Fin G.pieces),
    (VDiag.unitWord (G := G) M).omega = VerificationData.opCoordsOf G.parity M 1
  | [] => by
    show (1 : SiteMatrix ℂ (pieceSites G.spin G.parity) [] []) = _
    ext y u
    simp [VerificationData.opCoordsOf, spinorDensity.signExp, Overlap.sgn]
  | a :: M => by
    change siteKron (siteUnit (S := pieceSites G.spin G.parity) a) (VDiag.unitWord (G := G) M).omega = _
    rw [omega_unitWord_eq_opCoordsOf G M, siteKron_siteUnit_opCoordsOf_one]

open HullProduct in
/-- **The operator coordinates of the identity are the site vector of the diagonal.** -/
theorem opCoordsOf_one_eq_siteVec (G : VGens R) (M : List (Fin G.pieces)) :
    VerificationData.opCoordsOf G.parity M 1 = siteVec (G := G) M fun r c => if r = c then 1 else 0 :=
  (omega_unitWord_eq_opCoordsOf G M).symm.trans (HullProduct.omega_unitWord M)

variable {q : ℕ} {CL : RecordCodeLegs R laws q} {X : LegGens R q} {V : VerShared R laws} {proj : R.LetterProjections
V.base}
  {pass : R.Passages V.base}
  {rd : R.PieceReaders V.base} {Ch : W.LocalCharts rd}

open HullProduct in
/-- **The operator of a placed normalized projection state** (Section 15): at an atom, the cut state placing a
normalized projection state of the middle word between the units has the operator of the placed density of its stored
column (`placedVec`). -/
theorem op_placeMidP_normProj {rd : SymPlGH.Evaluation.Odd.Record.RecordDatum.PieceReaders V.base} {Ch : W.LocalCharts rd} (hW : W.Laws) {e : W.Atom} {ρ : W.AtomReading Ch.ty V.spin V.parity e}
    (hρ : ρ.Laws) (Lw Mw Rw : List (Fin V.pieces)) {y : R.OMap [] (W.wword (Mw.map Ch.ty))}
    (hy : W.NormProj CL X Ch e Mw y) :
    ρ.op (Lw ++ Mw ++ Rw) (ocut R e.1 (W.placeMidP Ch.ty Lw Mw Rw y)) =
      opOf (parity := V.parity) (Lw ++ Mw ++ Rw)
        (placedVec (G := V.gensWith proj pass) Lw Mw Rw (spinorFun (W.storedCol Ch ρ Mw y))) := by
  obtain ⟨h1, -, -⟩ := op_normProj hW hρ hy
  have hω : ρ.omega [] Mw (cplx y) = spinorDensity (parity := V.parity) Mw
      (fun w => spinorFun (W.storedCol Ch ρ Mw y) (wordIdxNats w)) := by
    have hfun : (fun w => spinorFun (W.storedCol Ch ρ Mw y) (wordIdxNats w)) = W.storedCol Ch ρ Mw y :=
      funext (spinorFun_wordIdxNats _)
    rw [← ρ.opCoords_op Mw y, h1, VerificationData.spinorDensity_eq_opCoordsOf, hfun]
  have hP := omega_placeMidP hW hρ Lw Mw Rw hy.neutralAt
  rw [hω, opCoordsOf_one_eq_siteVec (V.gensWith proj pass) Lw,
    opCoordsOf_one_eq_siteVec (V.gensWith proj pass) Rw] at hP
  exact congrArg (opOf (parity := V.parity) (Lw ++ Mw ++ Rw)) hP

/-- A placed scaled state is the scaled placed state. -/
theorem placeMidP_smul {rd : SymPlGH.Evaluation.Odd.Record.RecordDatum.PieceReaders V.base} {Ch : W.LocalCharts rd} (Lw Mw Rw : List (Fin V.pieces)) (c : L.K) (y : R.OMap [] (W.wword (Mw.map Ch.ty))) :
    W.placeMidP Ch.ty Lw Mw Rw (c • y) = c • W.placeMidP Ch.ty Lw Mw Rw y := by
  rw [placeMidP_eq_otensor, placeMidP_eq_otensor, otensor_smul_right, otensor_smul_left, ocast_smul]

open HullProduct in
/-- **A placed normalized projection fixing the bent density fixes its line** (Theorem 15.20; `u` lies in the range of
`1_(T_1) ⊗ J ⊗ 1_(T_2)`): at an atom, if the cut placed state of `c_B y`, for a normalized projection state `y` of the
middle word and `c_B ≠ 0`, multiplies a state `x` by `c_B`, and the operator of `x` is `c F F^*` with `c ≠ 0`, then
the operator of the placed density of the stored column of `y` fixes `F F^*`. -/
theorem opOf_placedVec_fix {rd : SymPlGH.Evaluation.Odd.Record.RecordDatum.PieceReaders V.base} {Ch : W.LocalCharts rd} (hW : W.Laws) {e : W.Atom} {ρ : W.AtomReading Ch.ty V.spin V.parity e} (hρ : ρ.Laws)
    (Lw Mw Rw : List (Fin V.pieces)) {y : R.OMap [] (W.wword (Mw.map Ch.ty))} (hy : W.NormProj CL X Ch e Mw y)
    {x : R.OMap [] (W.wword ((Lw ++ Mw ++ Rw).map Ch.ty))} (hx : W.NeutralAt e (U := []) x)
    {cB : L.K} (hcB : cB ≠ 0)
    (hfix : W.stateMul ((Lw ++ Mw ++ Rw).map Ch.ty) (ocut R e.1 (W.placeMidP Ch.ty Lw Mw Rw (cB • y))) x = cB • x)
    {c : ℂ} (hc : c ≠ 0) (F : Spinor V.spin (Lw ++ Mw ++ Rw)) (hxF : ρ.op _ x = c • vecMulVec F (Star.star F)) :
    opOf (parity := V.parity) (Lw ++ Mw ++ Rw) (placedVec (G := V.gensWith proj pass) Lw Mw Rw
        (spinorFun (W.storedCol Ch ρ Mw y))) * vecMulVec F (Star.star F) = vecMulVec F (Star.star F) := by
  have hyN := hy.neutralAt
  have hcB' : L.complexEmbedding cB ≠ 0 := fun h0 => hcB ((map_eq_zero L.complexEmbedding).mp h0)
  -- the cut placed state is a state at `e`
  have hPN : W.NeutralAt e (U := []) (ocut R e.1 (W.placeMidP Ch.ty Lw Mw Rw y)) := by
    erw [ocut_placeMidP hW Lw Mw Rw hyN]
    exact neutralAt_otensor_pair hW (Lw ++ Mw) Rw
      (neutralAt_otensor_pair hW Lw Mw (neutralAt_ocut_unitWord hW e Lw) hyN) (neutralAt_ocut_unitWord hW e Rw)
  have hscale : ocut R e.1 (W.placeMidP Ch.ty Lw Mw Rw (cB • y)) =
      cB • ocut R e.1 (W.placeMidP Ch.ty Lw Mw Rw y) := by
    rw [placeMidP_smul, ocut_smul]
  have hPN' : W.NeutralAt e (U := []) (cB • ocut R e.1 (W.placeMidP Ch.ty Lw Mw Rw y)) :=
    ⟨neutralMap_smul _ hPN.1, (ocut_smul _ _ _).trans (congrArg (cB • ·) hPN.2)⟩
  rw [hscale] at hfix
  have h1 := ρ.op_stateMul hW hρ (Lw ++ Mw ++ Rw) hPN' hx
  rw [hfix, AtomReading.op_smul, AtomReading.op_smul,
    op_placeMidP_normProj (proj := proj) (pass := pass) hW hρ Lw Mw Rw hy, hxF, Matrix.smul_mul, Matrix.mul_smul] at h1
  exact (smul_right_injective _ hc (smul_right_injective _ hcB' h1)).symm

open HullProduct in
/-- **The block form from the placed hull projections** (Section 15): at an atom, for a state `x` of a word
`U` whose operator is `c F F^*` with `c ≠ 0` and `F ≠ 0`, if for every nonempty group of a built family of positions
there is a normalized projection state `y` on the hull of the group whose placed state, scaled by some `c_B ≠ 0`,
multiplies `x` by `c_B`, then `F` is a product of homogeneous blocks at the groups (`BlockForm`). -/
theorem blockForm_of_placedFixes {rd : SymPlGH.Evaluation.Odd.Record.RecordDatum.PieceReaders V.base} {Ch : W.LocalCharts rd} (hW : W.Laws) {e : W.Atom} {ρ : W.AtomReading Ch.ty V.spin V.parity e}
    (hρ : ρ.Laws) {n : ℕ} {ps : List (List ℕ)} (hB : Built n ps) (U : List (Fin V.pieces)) (hU : U.length = n)
    {x : R.OMap [] (W.wword (U.map Ch.ty))} (hx : W.NeutralAt e (U := []) x) {c : ℂ} (hc : c ≠ 0)
    (F : Spinor V.spin U) (hxF : ρ.op U x = c • vecMulVec F (Star.star F)) (s₀ : WordIdx V.spin U) (hs₀ : F s₀ ≠ 0)
    (hfixes : ∀ q ∈ ps, q ≠ [] → ∃ (Lw Mw Rw : List (Fin V.pieces)) (hLMR : U = Lw ++ Mw ++ Rw)
      (y : R.OMap [] (W.wword (Mw.map Ch.ty))) (cB : L.K), Lw.length = lo q ∧ Mw.length = len q ∧
        W.NormProj CL X Ch e Mw y ∧ cB ≠ 0 ∧
        W.stateMul ((Lw ++ Mw ++ Rw).map Ch.ty) (ocut R e.1 (W.placeMidP Ch.ty Lw Mw Rw (cB • y)))
          (hLMR ▸ x) = cB • (hLMR ▸ x)) :
    BlockForm V.spin V.parity U ps (spinorFun F) := by
  have hFfun : (fun s : WordIdx V.spin U => spinorFun F (wordIdxNats s)) = F := funext (spinorFun_wordIdxNats F)
  refine blockForm_of_placed (G := V.gensWith 0 0) hB U hU (spinorFun F) s₀
    (by rw [spinorFun_wordIdxNats]; exact hs₀) fun q hq hq0 => ?_
  obtain ⟨Lw, Mw, Rw, hLMR, y, cB, h1, h2, hy, hcB, hfix⟩ := hfixes q hq hq0
  subst hLMR
  refine ⟨Lw, Mw, Rw, rfl, spinorFun (W.storedCol Ch ρ Mw y), h1, h2, ?_, ?_⟩
  · have hfun : (fun w : WordIdx V.spin Mw => spinorFun (W.storedCol Ch ρ Mw y) (wordIdxNats w)) =
        W.storedCol Ch ρ Mw y := funext (spinorFun_wordIdxNats _)
    show Spinor.Homogeneous V.parity (fun w : WordIdx V.spin Mw => spinorFun (W.storedCol Ch ρ Mw y) (wordIdxNats w))
    rw [hfun]
    exact (op_normProj hW hρ hy).2.1
  · show opOf (parity := V.parity) (Lw ++ Mw ++ Rw) (placedVec (G := V.gensWith 0 0) Lw Mw Rw
        (spinorFun (W.storedCol Ch ρ Mw y))) * vecMulVec (fun s => spinorFun F (wordIdxNats s))
          (Star.star fun s => spinorFun F (wordIdxNats s)) =
        vecMulVec (fun s => spinorFun F (wordIdxNats s)) (Star.star fun s => spinorFun F (wordIdxNats s))
    rw [hFfun]
    exact opOf_placedVec_fix hW hρ Lw Mw Rw hy hx hcB hfix hc F hxF

end Fix

end WholeLifts

end RecordDatum

end SymPlGH.Evaluation.Odd.Record
