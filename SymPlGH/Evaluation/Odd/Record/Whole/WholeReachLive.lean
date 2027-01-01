module

public import SymPlGH.Evaluation.Odd.Record.Whole.WholeChartLaws
public import SymPlGH.Evaluation.Odd.Record.Whole.WholeReach
public import SymPlGH.Evaluation.Odd.Record.TransportInputs
public import SymPlGH.Evaluation.Odd.Record.UnitComponents
public import SymPlGH.Evaluation.Odd.Record.LetterAtoms

@[expose] public section

attribute [local simp] Function.swap

/-!
# The atom reached through a live reader

Lemma 15.17 (in its proof: right multiplication by a member `k` acts on the reader as
left multiplication by a central projection, so a one-sided cut of the reader by a member is zero or the whole cut
reader; the dual piece gives the inverse; `h Y = Y k`), Lemma 15.17 (the mates of the readers are
the readers of the dual pieces).

The middle cut `M_k = 1 ⊗ k 1` of the letter algebra `F = b b^v` by a central `k` is the left and the right
multiplication by the bend of the right cut of the identity (`physLMul_bent_rcut_oid`, `physRMul_bent_rcut_oid`), so it
commutes with the product on either side (`physMul_middleCut_left`, `physMul_middleCut_right`); for a scalar `k` every
whole type passes it (`WholeLifts.passes_middleCut`). A map `P` carried through the self-crossing conjugates a map that
the type passes to one commuting with the self-crossing (`WholeLifts.cross_conj`), and a multiplicative partial
isometry conjugates a map commuting with the product to one commuting with it (`WholeLifts.conj_mul_left`,
`WholeLifts.conj_mul_right`).

So the conjugate `E_k = P_a^† M_k P_a` of the middle cut by the chart of a piece commutes with the separability map and
is a cut `h π` of the range projection; read through the unit, `h` is a self-adjoint idempotent scalar, and the chart
carries `E_k` back to `M_k`: the right cut of the reader by a scalar idempotent is its left cut by a scalar idempotent,
`Θ_a k = h Θ_a` (`LocalCharts.exists_rcut_reader_eq_ocut`), so at an atom it is zero or the cut reader
(`LocalCharts.ocut_rcut_reader_cases`). The components of the scalar algebra are its atoms (`isAtom_supp`,
`exists_supp_eq`), and the transport of the components through the readers gives, at every atom below a
scalar idempotent passing the readers at which the mates of the readers are readers of pieces, the atom reached through
every live reader (`reach_ne_none_of_passes`); a central idempotent passing the letters of the readers passes the
readers (`reach_ne_none`).
-/

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open PlanarCounting.Statement (ExactFieldPresentation)

namespace RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {b : Fin R.letters}

/-! ### The middle cut of a letter algebra -/

/-- **The middle cut is left multiplication by the bend of the right cut of the identity**: `M_k = L_{(k ⊗ 1) η}`. -/
theorem physLMul_bent_rcut_oid (snake : R.Snake) {k : R.Reg → L.K} (hk : R.IsCentral k) :
    physLMul laws b (letterBend laws b (rcut laws k (oid laws [b]))) = middleCut laws b k :=
  (physLMul_bent snake (obimod_rcut hk (obimod_oid laws [b]))).trans
    (otensor_rcut_left laws hk _ _ (leftLinear_oid laws _))

/-- **The middle cut is right multiplication by the bend of the right cut of the identity**: `M_k = R_{(k ⊗ 1) η}`. -/
theorem physRMul_bent_rcut_oid (snake : R.Snake) {k : R.Reg → L.K} (hk : R.IsCentral k) :
    physRMul laws b (letterBend laws b (rcut laws k (oid laws [b]))) = middleCut laws b k := by
  have e : letterBend laws b (oid laws [b]) = ocup laws b := by
    show ocomp laws (otensor laws (oid laws [b]) (oid laws [R.dual b])) (ocup laws b) = ocup laws b
    rw [otensor_oid_oid]
    exact ocomp_oid_left laws _ (obimod_ocup laws b).1
  rw [physRMul_bent_rcut hk (obimod_oid laws [b]), e]
  exact (congrArg (ocomp laws (middleCut laws b k)) (phys_unitR laws b snake)).trans (ocomp_oid_right laws _)

/-- **The middle cut passes the product on the left**: `μ (M_k ⊗ 1) = M_k μ`. -/
theorem physMul_middleCut_left (snake : R.Snake) {k : R.Reg → L.K} (hk : R.IsCentral k) :
    ocomp laws (physMul laws b) (otensor laws (middleCut laws b k) (oid laws [b, R.dual b])) =
      ocomp laws (middleCut laws b k) (physMul laws b) := by
  rw [← physLMul_bent_rcut_oid snake hk]
  exact physMul_physLMul_otensor (obimod_bent (obimod_rcut hk (obimod_oid laws [b])))

/-- **The middle cut passes the product on the right**: `μ (1 ⊗ M_k) = M_k μ`. -/
theorem physMul_middleCut_right (snake : R.Snake) {k : R.Reg → L.K} (hk : R.IsCentral k) :
    ocomp laws (physMul laws b) (otensor laws (oid laws [b, R.dual b]) (middleCut laws b k)) =
      ocomp laws (middleCut laws b k) (physMul laws b) := by
  rw [← physRMul_bent_rcut_oid snake hk]
  exact physMul_oid_otensor_physRMul (obimod_bent (obimod_rcut hk (obimod_oid laws [b])))

/-- The product of the letter algebra of a piece is the physical product. -/
theorem pieceMul_eq_physMul (c : Fin R.letters) : pieceMul laws c = physMul laws c :=
  otensor_cap_eq_physMul laws c

namespace WholeLifts

variable {W : R.WholeLifts laws}

/-- **A scalar cut of the identity of a word passes every whole type.** -/
theorem passes_ocut_oid (hW : W.Laws) {k : R.Reg → L.K} (hk : W.Scalar k) (s : W.T) (w : List (Fin R.letters)) :
    W.PassesMap s (ocut R k (oid laws w)) := by
  have hpp := obimod_passPhys hW s w
  have eL : otensor laws (W.proj s) (ocut R k (oid laws w)) = ocut R k (otensor laws (W.proj s) (oid laws w)) := by
    rw [← otensor_rcut_left laws hk.1 _ _ (leftLinear_oid laws w), ← hk.2 s, otensor_ocut_left laws hk.1]
  unfold PassesMap
  rw [eL, ocomp_ocut_right laws hk.1 _ _ hpp.1 hpp.2.1, passPhys_proj hW, otensor_ocut_left laws hk.1, ← ocut_ocomp,
    passPhys_range hW]

/-- **Every whole type passes the middle cut by a scalar.** -/
theorem passes_middleCut (hW : W.Laws) {k : R.Reg → L.K} (hk : W.Scalar k) (s : W.T) (b : Fin R.letters) :
    W.PassesMap s (middleCut laws b k) :=
  passes_otensor hW (obimod_oid laws _) (obimod_ocut hk.1 (obimod_oid laws _)) (passes_oid hW s _)
    (passes_ocut_oid hW hk s _)

/-! ### The conjugate of a map that a type passes -/

section Conj

variable (hW : W.Laws) {t : W.T} {v : List (Fin R.letters)} {P : R.OMap (W.word t) v}
include hW

/-- **A map carried through the self-crossing conjugates a map that the type passes to one commuting with the
self-crossing**: `s (1 ⊗ P^† M P) = (P^† M P ⊗ 1) s` when `r (1 ⊗ P) = (P ⊗ 1) s` and `r (π ⊗ M) = (M ⊗ π) r`. -/
theorem cross_conj (hP : R.OBimod laws P) (hPπ : ocomp laws P (W.proj t) = P) {M : R.OMap v v}
    (hM : R.OBimod laws M)
    (hcp : ocomp laws (W.passPhys t v) (otensor laws (oid laws (W.word t)) P) =
      ocomp laws (otensor laws P (oid laws (W.word t))) (W.cross t t))
    (hMp : W.PassesMap t M) :
    ocomp laws (W.cross t t) (otensor laws (oid laws (W.word t)) (ocomp laws (oadj laws P) (ocomp laws M P))) =
      ocomp laws (otensor laws (ocomp laws (oadj laws P) (ocomp laws M P)) (oid laws (W.word t))) (W.cross t t) := by
  have hπ := hW.obimod_proj t
  have hPa := obimod_oadj laws hP
  have hMP := obimod_ocomp hM hP
  have hE := obimod_ocomp hPa hMP
  have hEπ : ocomp laws (ocomp laws (oadj laws P) (ocomp laws M P)) (W.proj t) =
      ocomp laws (oadj laws P) (ocomp laws M P) := by
    rw [← ocomp_assoc, ← ocomp_assoc, hPπ]
  have hπPa : ocomp laws (W.proj t) (oadj laws P) = oadj laws P := by
    have h := congrArg (oadj laws) hPπ
    rwa [oadj_ocomp, hW.proj_adj] at h
  have hπE : ocomp laws (W.proj t) (ocomp laws (oadj laws P) (ocomp laws M P)) =
      ocomp laws (oadj laws P) (ocomp laws M P) := by
    rw [ocomp_assoc, hπPa]
  have hadj : ocomp laws (otensor laws (oid laws (W.word t)) (oadj laws P)) (oadj laws (W.passPhys t v)) =
      ocomp laws (oadj laws (W.cross t t)) (otensor laws (oadj laws P) (oid laws (W.word t))) := by
    have h := congrArg (oadj laws) hcp
    rw [oadj_ocomp, oadj_ocomp, oadj_otensor laws _ _ (obimod_oid laws _).2.2 hP.2.1, oadj_oid,
      oadj_otensor laws _ _ hP.2.2 (obimod_oid laws _).2.1, oadj_oid] at h
    exact h
  -- the passage conjugates `M ⊗ 1` to `π ⊗ M`
  have hpassM : ocomp laws (oadj laws (W.passPhys t v)) (ocomp laws (otensor laws M (oid laws (W.word t)))
      (W.passPhys t v)) = otensor laws (W.proj t) M := by
    have e1 : ocomp laws (otensor laws M (oid laws (W.word t))) (W.passPhys t v) =
        ocomp laws (W.passPhys t v) (otensor laws (W.proj t) M) := by
      conv_lhs => rw [← passPhys_range hW t v]
      rw [ocomp_assoc, otensor_ocomp_obimod laws _ _ _ _ (obimod_oid laws _) (obimod_oid laws _), ocomp_oid_right,
        ocomp_oid_left laws _ hπ.1]
      exact hMp.symm
    rw [e1, ocomp_assoc, (passPhys_unitary hW t v).1, otensor_ocomp_obimod laws _ _ _ _ hπ (obimod_oid laws _),
      hW.proj_idem, ocomp_oid_left laws _ hM.1]
  have e1 : ocomp laws (oadj laws (W.cross t t)) (ocomp laws (otensor laws
      (ocomp laws (oadj laws P) (ocomp laws M P)) (oid laws (W.word t))) (W.cross t t)) =
      otensor laws (W.proj t) (ocomp laws (oadj laws P) (ocomp laws M P)) := by
    calc _ = ocomp laws (ocomp laws (oadj laws (W.cross t t)) (otensor laws (oadj laws P) (oid laws (W.word t))))
          (ocomp laws (otensor laws M (oid laws (W.word t)))
            (ocomp laws (otensor laws P (oid laws (W.word t))) (W.cross t t))) := by
          rw [otensor_ocomp_oid _ _ _ hMP, otensor_ocomp_oid _ _ _ hP]
          simp only [ocomp_assoc]
      _ = ocomp laws (otensor laws (oid laws (W.word t)) (oadj laws P))
          (ocomp laws (ocomp laws (oadj laws (W.passPhys t v)) (ocomp laws (otensor laws M (oid laws (W.word t)))
            (W.passPhys t v))) (otensor laws (oid laws (W.word t)) P)) := by
          rw [← hcp, ← hadj]
          simp only [ocomp_assoc]
      _ = _ := by
          rw [hpassM, otensor_ocomp_obimod laws _ _ _ _ (obimod_oid laws _) hM, ocomp_oid_right,
            otensor_ocomp_obimod laws _ _ _ _ hπ hPa, ocomp_oid_left laws _ hπ.1]
  have eA : otensor laws (W.proj t) (ocomp laws (oadj laws P) (ocomp laws M P)) = ocomp laws
      (otensor laws (W.proj t) (oid laws (W.word t)))
      (otensor laws (oid laws (W.word t)) (ocomp laws (oadj laws P) (ocomp laws M P))) := by
    rw [otensor_ocomp_obimod laws _ _ _ _ (obimod_oid laws _) (obimod_oid laws _), ocomp_oid_right,
      ocomp_oid_left laws _ hE.1]
  calc ocomp laws (W.cross t t) (otensor laws (oid laws (W.word t)) (ocomp laws (oadj laws P) (ocomp laws M P)))
      = ocomp laws (W.cross t t) (otensor laws (W.proj t) (ocomp laws (oadj laws P) (ocomp laws M P))) := by
        rw [eA, ocomp_assoc laws (W.cross t t), cross_proj_left hW t t]
    _ = ocomp laws (W.cross t t) (ocomp laws (oadj laws (W.cross t t)) (ocomp laws (otensor laws
          (ocomp laws (oadj laws P) (ocomp laws M P)) (oid laws (W.word t))) (W.cross t t))) := by
        rw [e1]
    _ = ocomp laws (ocomp laws (otensor laws (W.proj t) (W.proj t))
          (otensor laws (ocomp laws (oadj laws P) (ocomp laws M P)) (oid laws (W.word t)))) (W.cross t t) := by
        rw [ocomp_assoc laws (W.cross t t) (oadj laws (W.cross t t)), (cross_unitary hW t t).2,
          ocomp_assoc laws (otensor laws (W.proj t) (W.proj t))]
    _ = ocomp laws (ocomp laws (otensor laws (ocomp laws (oadj laws P) (ocomp laws M P)) (oid laws (W.word t)))
          (otensor laws (W.proj t) (W.proj t))) (W.cross t t) := by
        rw [otensor_ocomp_obimod laws _ _ _ _ hE hπ, otensor_ocomp_obimod laws _ _ _ _ hπ (obimod_oid laws _), hπE,
          hEπ, ocomp_oid_right, ocomp_oid_left laws _ hπ.1]
    _ = ocomp laws (otensor laws (ocomp laws (oadj laws P) (ocomp laws M P)) (oid laws (W.word t))) (W.cross t t) := by
        rw [← ocomp_assoc, proj_cross hW t t]

/-- **The conjugate of a map passing the product on the left is right linear for the product**: if `P m = μ (P ⊗ P)`,
`μ (M ⊗ 1) = M μ`, `P (P^† M P) = M P`, `P^† P = z π` and `z (P^† M P) = P^† M P`, then
`(P^† M P) m = m (P^† M P ⊗ 1)`. -/
theorem conj_mul_left (hP : R.OBimod laws P) {μ : R.OMap (v ++ v) v} {M : R.OMap v v} (hM : R.OBimod laws M)
    {z : R.Reg → L.K} (hz : R.IsCentral z)
    (hPm : ocomp laws P (W.mul t) = ocomp laws μ (otensor laws P P))
    (hMμ : ocomp laws μ (otensor laws M (oid laws v)) = ocomp laws M μ)
    (hPE : ocomp laws P (ocomp laws (oadj laws P) (ocomp laws M P)) = ocomp laws M P)
    (hPP : ocomp laws (oadj laws P) P = ocut R z (W.proj t))
    (hEz : ocut R z (ocomp laws (oadj laws P) (ocomp laws M P)) = ocomp laws (oadj laws P) (ocomp laws M P)) :
    ocomp laws (ocomp laws (oadj laws P) (ocomp laws M P)) (W.mul t) =
      ocomp laws (W.mul t) (otensor laws (ocomp laws (oadj laws P) (ocomp laws M P)) (oid laws (W.word t))) := by
  have hm := hW.obimod_mul t
  have hE := obimod_ocomp (obimod_oadj laws hP) (obimod_ocomp hM hP)
  have k1 : otensor laws (ocomp laws M P) P = ocomp laws (otensor laws M (oid laws v)) (otensor laws P P) := by
    rw [otensor_ocomp_obimod laws _ _ _ _ hP (obimod_oid laws _), ocomp_oid_left laws _ hP.1]
  have k2 : otensor laws (ocomp laws P (ocomp laws (oadj laws P) (ocomp laws M P))) P =
      ocomp laws (otensor laws P P)
        (otensor laws (ocomp laws (oadj laws P) (ocomp laws M P)) (oid laws (W.word t))) := by
    rw [otensor_ocomp_obimod laws _ _ _ _ hE hP, ocomp_oid_right]
  have s1 : ocomp laws M (ocomp laws P (W.mul t)) = ocomp laws μ (otensor laws (ocomp laws M P) P) := by
    rw [hPm, ocomp_assoc laws M, ← hMμ, ← ocomp_assoc laws μ, ← k1]
  have s2 : otensor laws (ocomp laws M P) P =
      otensor laws (ocomp laws P (ocomp laws (oadj laws P) (ocomp laws M P))) P := by
    rw [hPE]
  rw [← ocomp_assoc laws (oadj laws P), ← ocomp_assoc laws M, s1, s2, k2, ocomp_assoc laws μ, ← hPm,
    ocomp_assoc laws (oadj laws P), ocomp_assoc laws (oadj laws P) P, hPP, ← ocut_ocomp, hW.proj_mul, ← ocut_ocomp,
    ← ocomp_ocut_right laws hz _ _ hm.1 hm.2.1, ← otensor_ocut_left laws hz, hEz]

/-- **The conjugate of a map passing the product on the right is left linear for the product**: as
`conj_mul_left`, with `μ (1 ⊗ M) = M μ`, a scalar `z` and `z (P^† M P) = (P^† M P) z`. -/
theorem conj_mul_right (hP : R.OBimod laws P) {μ : R.OMap (v ++ v) v} {M : R.OMap v v} (hM : R.OBimod laws M)
    {z : R.Reg → L.K} (hz : R.IsCentral z) (hzs : ocut R z (W.proj t) = rcut laws z (W.proj t))
    (hPm : ocomp laws P (W.mul t) = ocomp laws μ (otensor laws P P))
    (hMμ : ocomp laws μ (otensor laws (oid laws v) M) = ocomp laws M μ)
    (hPE : ocomp laws P (ocomp laws (oadj laws P) (ocomp laws M P)) = ocomp laws M P)
    (hPP : ocomp laws (oadj laws P) P = ocut R z (W.proj t))
    (hEz : rcut laws z (ocomp laws (oadj laws P) (ocomp laws M P)) = ocomp laws (oadj laws P) (ocomp laws M P)) :
    ocomp laws (ocomp laws (oadj laws P) (ocomp laws M P)) (W.mul t) =
      ocomp laws (W.mul t) (otensor laws (oid laws (W.word t)) (ocomp laws (oadj laws P) (ocomp laws M P))) := by
  have hm := hW.obimod_mul t
  have hE := obimod_ocomp (obimod_oadj laws hP) (obimod_ocomp hM hP)
  have h1E := obimod_otensor (obimod_oid laws (W.word t)) hE
  have hX := obimod_ocomp hm h1E
  have k1 : otensor laws P (ocomp laws M P) = ocomp laws (otensor laws (oid laws v) M) (otensor laws P P) := by
    rw [otensor_ocomp_obimod laws _ _ _ _ hP hM, ocomp_oid_left laws _ hP.1]
  have k2 : otensor laws P (ocomp laws P (ocomp laws (oadj laws P) (ocomp laws M P))) =
      ocomp laws (otensor laws P P)
        (otensor laws (oid laws (W.word t)) (ocomp laws (oadj laws P) (ocomp laws M P))) := by
    rw [otensor_ocomp_obimod laws _ _ _ _ (obimod_oid laws _) hP, ocomp_oid_right]
  have s1 : ocomp laws M (ocomp laws P (W.mul t)) = ocomp laws μ (otensor laws P (ocomp laws M P)) := by
    rw [hPm, ocomp_assoc laws M, ← hMμ, ← ocomp_assoc laws μ, ← k1]
  have s2 : otensor laws P (ocomp laws M P) =
      otensor laws P (ocomp laws P (ocomp laws (oadj laws P) (ocomp laws M P))) := by
    rw [hPE]
  -- the closing composite is a right cut by `z`, hence also a left cut by `z`
  have hr : rcut laws z (ocomp laws (W.mul t) (otensor laws (oid laws (W.word t))
      (ocomp laws (oadj laws P) (ocomp laws M P)))) =
      ocomp laws (W.mul t) (otensor laws (oid laws (W.word t)) (ocomp laws (oadj laws P) (ocomp laws M P))) := by
    conv_rhs => rw [← hEz, otensor_rcut_right, ocomp_rcut hz _ _ hm.1 h1E]
  have hl : ocut R z (ocomp laws (W.mul t) (otensor laws (oid laws (W.word t))
      (ocomp laws (oadj laws P) (ocomp laws M P)))) =
      rcut laws z (ocomp laws (W.mul t) (otensor laws (oid laws (W.word t))
        (ocomp laws (oadj laws P) (ocomp laws M P)))) := by
    conv_lhs => rw [← hW.proj_mul t, ← ocomp_assoc, ocut_ocomp, hzs]
    rw [← rcut_ocomp hz _ _ hX, ocomp_assoc, hW.proj_mul t]
  rw [← ocomp_assoc laws (oadj laws P), ← ocomp_assoc laws M, s1, s2, k2, ocomp_assoc laws μ, ← hPm,
    ocomp_assoc laws (oadj laws P), ocomp_assoc laws (oadj laws P) P, hPP, ← ocut_ocomp, hW.proj_mul, ← ocut_ocomp,
    hl, hr]

end Conj

/-! ### The right cut of a reader by a scalar is a left cut -/

namespace LocalCharts

variable {p : ℕ} {base : Fin p → Fin R.letters} {rd : R.PieceReaders base} (Ch : W.LocalCharts rd)

/-- **The middle cut conjugated by the chart**: `E_k = P_a^† M_k P_a` on the whole letter of the piece `a`. -/
def midConj (a : Fin p) (k : R.Reg → L.K) : R.OMap (W.word (Ch.ty a)) (W.word (Ch.ty a)) :=
  ocomp laws (oadj laws (Ch.chart a)) (ocomp laws (middleCut laws (base a) k) (Ch.chart a))

variable {Ch}

/-- **The chart intertwines the conjugate with the middle cut**: `P_a E_k = M_k P_a`, the middle cut commuting with the
corner of the piece. -/
theorem chart_midConj (hCh : Ch.Laws) (snake : R.Snake) (hrd : ∀ a, R.OBimod laws (rd a)) (a : Fin p)
    {k : R.Reg → L.K} (hk : R.IsCentral k) :
    ocomp laws (Ch.chart a) (Ch.midConj a k) = ocomp laws (middleCut laws (base a) k) (Ch.chart a) := by
  have hMC : ocomp laws (middleCut laws (base a) k) (pieceCorner laws rd a) =
      ocomp laws (pieceCorner laws rd a) (middleCut laws (base a) k) := middleCut_letterCorner snake hk (hrd a)
  unfold midConj
  rw [ocomp_assoc laws (Ch.chart a), hCh.chart_chart_adj a, ocomp_assoc laws (pieceCorner laws rd a), ← hMC,
    ← ocomp_assoc, hCh.corner_chart a]

/-- **The right cut of a reader by a scalar idempotent is its left cut by a scalar idempotent** (Lemma 15.17, proof
step 1: right multiplication by `k` acts as left multiplication by a central projection): `Θ_a k = h Θ_a`. The
conjugate `E_k = P_a^† M_k P_a` commutes with the product on both sides and with the self-crossing, so it is a cut
`h π` of the range projection by the separability law; read through the unit, `h` is a self-adjoint idempotent
scalar, and the chart carries `E_k` back to the middle cut, `M_k θ = h θ`. -/
theorem exists_rcut_reader_eq_ocut (hCh : Ch.Laws) (hW : W.Laws) (snake : R.Snake) (hR : W.ReaderLaws rd)
    (hrd : ∀ a, R.OBimod laws (rd a)) (a : Fin p) {k : R.Reg → L.K} (hk : W.Scalar k) (hkk : R.prod k k = k) :
    ∃ h : R.Reg → L.K, W.Scalar h ∧ R.star h = h ∧ R.prod h h = h ∧ rcut laws k (rd a) = ocut R h (rd a) := by
  have hP := hCh.obimod_chart a
  have hπ := hW.obimod_proj (Ch.ty a)
  have hu := hW.obimod_unit (Ch.ty a)
  have hM : R.OBimod laws (middleCut laws (base a) k) := obimod_middleCut hk.1
  have hE : R.OBimod laws (Ch.midConj a k) := obimod_ocomp (obimod_oadj laws hP) (obimod_ocomp hM hP)
  have hsc := scalar_leftSupp (Ch := Ch) hW hR hrd a
  have hb := dim_ne_zero hW (Ch.ty a)
  have hPE := chart_midConj hCh snake hrd a hk.1
  have hPPa := hCh.chart_adj_chart a
  have hPm : ocomp laws (Ch.chart a) (W.mul (Ch.ty a)) =
      ocomp laws (physMul laws (base a)) (otensor laws (Ch.chart a) (Ch.chart a)) := by
    rw [hCh.chart_mul a, pieceMul_eq_physMul]
  -- the conjugate absorbs the initial projection of the chart
  have hEπ : ocomp laws (Ch.midConj a k) (W.proj (Ch.ty a)) = Ch.midConj a k := by
    unfold midConj
    rw [← ocomp_assoc, ← ocomp_assoc, hCh.chart_proj a]
  have hEG : ocomp laws (Ch.midConj a k) (ocomp laws (oadj laws (Ch.chart a)) (Ch.chart a)) = Ch.midConj a k := by
    unfold midConj
    rw [← ocomp_assoc, ← ocomp_assoc, chart_chartProj hCh a]
  have hEz : ocut R (Ch.leftSupp a) (Ch.midConj a k) = Ch.midConj a k := by
    conv_rhs => rw [← hEG, hPPa, ocomp_ocut_right laws hsc.1 _ _ hE.1 hE.2.1, hEπ]
  have hEr : rcut laws (Ch.leftSupp a) (Ch.midConj a k) = Ch.midConj a k := by
    conv_rhs => rw [← hEG, hPPa, hsc.2 (Ch.ty a), ocomp_rcut hsc.1 _ _ hE.1 hπ, hEπ]
  have hR' : ocomp laws (Ch.midConj a k) (W.mul (Ch.ty a)) =
      ocomp laws (W.mul (Ch.ty a)) (otensor laws (Ch.midConj a k) (oid laws (W.word (Ch.ty a)))) :=
    conj_mul_left hW hP hM hsc.1 hPm (physMul_middleCut_left snake hk.1) hPE hPPa hEz
  have hL' : ocomp laws (Ch.midConj a k) (W.mul (Ch.ty a)) =
      ocomp laws (W.mul (Ch.ty a)) (otensor laws (oid laws (W.word (Ch.ty a))) (Ch.midConj a k)) :=
    conj_mul_right hW hP hM hsc.1 (hsc.2 _) hPm (physMul_middleCut_right snake hk.1) hPE hPPa hEr
  have hs : ocomp laws (W.cross (Ch.ty a) (Ch.ty a)) (otensor laws (oid laws (W.word (Ch.ty a))) (Ch.midConj a k)) =
      ocomp laws (otensor laws (Ch.midConj a k) (oid laws (W.word (Ch.ty a)))) (W.cross (Ch.ty a) (Ch.ty a)) :=
    cross_conj hW hP (hCh.chart_proj a) hM (hCh.chart_pass a (Ch.ty a)) (passes_middleCut hW hk (Ch.ty a) (base a))
  obtain ⟨z, hz, hEz'⟩ :=
    eq_ocut_proj_of_sepMor hW (Ch.ty a) hE hEπ hR' (sepMor_ocomp_comm hW (Ch.ty a) hE hR' hL' hs)
  -- the cut restricted to the incidence
  have hinc := hW.inc_central (Ch.ty a)
  have hhc : R.IsCentral (R.prod z (W.inc (Ch.ty a))) := R.isCentral_prod laws hz hinc.1
  have hhi : R.prod (R.prod z (W.inc (Ch.ty a))) (W.inc (Ch.ty a)) = R.prod z (W.inc (Ch.ty a)) := by
    rw [R.prod_assoc laws, hinc.2.2]
  have hEh : Ch.midConj a k = ocut R (R.prod z (W.inc (Ch.ty a))) (W.proj (Ch.ty a)) := by
    rw [hEz', ← ocut_ocut laws, ← hW.proj_inc]
  -- the closure through the unit
  have hcu : ∀ w : R.Reg → L.K, R.IsCentral w → ocomp laws (oadj laws (W.unit (Ch.ty a)))
      (ocomp laws (ocut R w (W.proj (Ch.ty a))) (W.unit (Ch.ty a))) =
      ((W.dim (Ch.ty a) : ℕ) : L.K) • ocut R (R.prod w (W.inc (Ch.ty a))) (oid laws []) := by
    intro w hw
    rw [← ocut_ocomp, hW.proj_unit, ocomp_ocut_right laws hw _ _ (obimod_oadj laws hu).1 (obimod_oadj laws hu).2.1,
      hW.loop_unit, ocut_smul, ocut_ocut laws]
  have hθ : ocomp laws (oadj laws (W.unit (Ch.ty a))) (ocomp laws (Ch.midConj a k) (W.unit (Ch.ty a))) =
      ocomp laws (oadj laws (pieceCup laws rd a)) (ocomp laws (middleCut laws (base a) k) (pieceCup laws rd a)) := by
    rw [← hCh.chart_unit a, oadj_ocomp]
    unfold midConj
    simp only [ocomp_assoc]
  have hpcb := obimod_pieceCup hrd a
  have hpc : ∀ s, W.PassesMap s (pieceCup laws rd a) := fun s =>
    passes_ocomp hW (obimod_otensor (hrd a) (obimod_oid laws _)) (obimod_ocup laws _)
      (passes_otensor hW (hrd a) (obimod_oid laws _) (passes_reader hW hR s a) (passes_oid hW s _))
      (passes_ocup hW s _)
  have hpθ : ∀ s, W.PassesMap s (ocomp laws (oadj laws (pieceCup laws rd a))
      (ocomp laws (middleCut laws (base a) k) (pieceCup laws rd a))) := fun s =>
    passes_ocomp hW (obimod_oadj laws hpcb) (obimod_ocomp hM hpcb) (passes_oadj hW hpcb (hpc s))
      (passes_ocomp hW hM hpcb (passes_middleCut hW hk s (base a)) (hpc s))
  have hval : ocut R (((W.dim (Ch.ty a) : ℕ) : L.K) • R.prod z (W.inc (Ch.ty a))) (oid laws []) =
      ocomp laws (oadj laws (pieceCup laws rd a)) (ocomp laws (middleCut laws (base a) k) (pieceCup laws rd a)) := by
    rw [ocut_smul_left]
    conv_lhs => rw [← hhi]
    rw [← hcu _ hhc, ← hEh, hθ]
  have hhs : W.Scalar (R.prod z (W.inc (Ch.ty a))) := by
    refine ⟨hhc, fun s => ?_⟩
    have hp := hpθ s
    rw [← hval] at hp
    have h := ocut_proj_eq_rcut_of_passes hW (R.isCentral_smul _ hhc) s hp
    rw [ocut_smul_left, rcut_smul_left] at h
    exact smul_right_injective _ hb h
  -- idempotence, from that of the conjugate
  have hEE : ocomp laws (Ch.midConj a k) (Ch.midConj a k) = Ch.midConj a k := by
    show ocomp laws (ocomp laws (oadj laws (Ch.chart a)) (ocomp laws (middleCut laws (base a) k) (Ch.chart a)))
      (Ch.midConj a k) = _
    rw [← ocomp_assoc, ← ocomp_assoc, hPE, ocomp_assoc laws (middleCut laws (base a) k), middleCut_idem hk.1 hkk]
    rfl
  have hhh : R.prod (R.prod z (W.inc (Ch.ty a))) (R.prod z (W.inc (Ch.ty a))) = R.prod z (W.inc (Ch.ty a)) := by
    have h1 : ocut R (R.prod (R.prod z (W.inc (Ch.ty a))) (R.prod z (W.inc (Ch.ty a)))) (W.proj (Ch.ty a)) =
        ocut R (R.prod z (W.inc (Ch.ty a))) (W.proj (Ch.ty a)) := by
      have e := hEE
      rw [hEh, ← ocut_ocomp, ocomp_ocut_right laws hhc _ _ hπ.1 hπ.2.1, hW.proj_idem, ocut_ocut laws] at e
      exact e
    have h2 := congrArg (fun f => ocomp laws (oadj laws (W.unit (Ch.ty a))) (ocomp laws f (W.unit (Ch.ty a)))) h1
    rw [hcu _ (R.isCentral_prod laws hhc hhc), hcu _ hhc, hhi, R.prod_assoc laws, hhi] at h2
    exact ocut_oid_nil_injective (smul_right_injective _ hb h2)
  refine ⟨R.prod z (W.inc (Ch.ty a)), hhs, star_eq_of_centralIdem laws hhc hhh, hhh, ?_⟩
  -- the chart carries the conjugate back to the middle cut
  have hMP' : ocomp laws (middleCut laws (base a) k) (Ch.chart a) =
      ocut R (R.prod z (W.inc (Ch.ty a))) (Ch.chart a) := by
    rw [← hPE, hEh, ocomp_ocut_right laws hhc _ _ hP.1 hP.2.1, hCh.chart_proj a]
  have hθk : ocomp laws (middleCut laws (base a) k) (pieceCup laws rd a) =
      ocut R (R.prod z (W.inc (Ch.ty a))) (pieceCup laws rd a) := by
    rw [← hCh.chart_unit a, ocomp_assoc, hMP', ← ocut_ocomp]
  apply letterBend_injective snake (obimod_rcut hk.1 (hrd a)) (obimod_ocut hhc (hrd a))
  rw [letterBend_rcut hk.1 (hrd a), letterBend_ocut hhc]
  exact hθk

/-- **At an atom a scalar idempotent cuts a reader on the right to zero or to the cut reader** (Lemma 15.17, proof
step 1): `e Θ_a k ∈ {0, e Θ_a}`, as `Θ_a k = h Θ_a` with `h` a self-adjoint idempotent scalar, which is `0` or `1` at
the atom. -/
theorem ocut_rcut_reader_cases (hCh : Ch.Laws) (hW : W.Laws) (snake : R.Snake) (hR : W.ReaderLaws rd)
    (hrd : ∀ a, R.OBimod laws (rd a)) (a : Fin p) (e : W.Atom) {k : R.Reg → L.K} (hk : W.Scalar k)
    (hkk : R.prod k k = k) :
    ocut R e.1 (rcut laws k (rd a)) = 0 ∨ ocut R e.1 (rcut laws k (rd a)) = ocut R e.1 (rd a) := by
  obtain ⟨h, hh, hhs, hhh, heq⟩ := exists_rcut_reader_eq_ocut hCh hW snake hR hrd a hk hkk
  rw [heq, ocut_ocut laws]
  rcases atom_prod_cases e hh hhs hhh with h1 | h1
  · exact Or.inr (by rw [h1])
  · exact Or.inl (by rw [h1, ocut_zero_left])

end LocalCharts

/-! ### The components of the scalar algebra and the atom reached through a live reader -/

/-- **The components of the scalar algebra are atoms**: each is a self-adjoint idempotent scalar absorbing or killing
every idempotent of the algebra. -/
theorem isAtom_supp (hW : W.Laws) (S : R.AlgebraComponents (W.scalarAlgebra hW)) (u : S.ι) :
    W.IsAtom (S.supp u) := by
  refine ⟨(W.leftMul_mem_scalarAlgebra hW).1 (S.mem u), S.star_eq u, S.idem u, S.ne_zero u,
    fun z hz _ hi hle => ?_⟩
  have hmz : R.leftMul z ∈ W.scalarAlgebra hW := (W.leftMul_mem_scalarAlgebra hW).2 hz
  have hzz : R.leftMul z * R.leftMul z = R.leftMul z := by rw [leftMul_mul_leftMul laws, hi]
  rcases S.mul_idem_eq_zero_or (W.scalarAlgebra_le hW) u hmz hzz with h | h
  · left
    rw [leftMul_mul_leftMul laws, hle] at h
    exact leftMul_injective laws (h.trans leftMul_zero.symm)
  · right
    rw [leftMul_mul_leftMul laws, hle] at h
    exact leftMul_injective laws h

/-- **Every atom is a component of the scalar algebra**: the components sum to the unit, and an atom lies below a
component, which is an atom. -/
theorem exists_supp_eq (hW : W.Laws) (S : R.AlgebraComponents (W.scalarAlgebra hW)) (e : W.Atom) :
    ∃ u, S.supp u = e.1 := by
  classical
  have hcases : ∀ u, R.prod e.1 (S.supp u) = e.1 ∨ R.prod e.1 (S.supp u) = 0 := fun u =>
    atom_prod_cases e ((W.leftMul_mem_scalarAlgebra hW).1 (S.mem u)) (S.star_eq u) (S.idem u)
  obtain ⟨u, hu⟩ : ∃ u, R.prod e.1 (S.supp u) = e.1 := by
    by_contra hne
    apply e.2.2.2.2.1
    have h1 : R.leftMul e.1 = ∑ u, R.leftMul (R.prod e.1 (S.supp u)) := by
      rw [← Matrix.mul_one (R.leftMul e.1), ← leftMul_unit laws, ← S.sum_eq, leftMul_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun u _ => leftMul_mul_leftMul laws _ _
    have h2 : ∑ u, R.leftMul (R.prod e.1 (S.supp u)) = 0 := Finset.sum_eq_zero fun u _ => by
      rw [(hcases u).resolve_left fun h => hne ⟨u, h⟩, leftMul_zero]
    exact leftMul_injective laws ((h1.trans h2).trans leftMul_zero.symm)
  refine ⟨u, ?_⟩
  have hle : R.prod (S.supp u) e.1 = e.1 := (prod_comm_of_central (S.central u) e.1).trans hu
  rcases (isAtom_supp hW S u).2.2.2.2 e.1 e.2.1 e.2.2.1 e.2.2.2.1 hle with h | h
  · exact absurd h e.2.2.2.2.1
  · exact h.symm

variable {p : ℕ} {base : Fin p → Fin R.letters} {rd : R.PieceReaders base}

/-- **A live reader at an atom below a scalar idempotent passing the readers reaches an atom** (Lemma 15.17, proof
steps 1 and 4: `e Θ = Θ k`): at every atom `e` below `c₀` with `e Θ_a ≠ 0` there is an atom `k` with `e Θ_a = Θ_a k`,
when the mates of the readers are, at the atoms below `c₀`, the readers of pieces (Lemma 15.17, the dual pieces). The
components of the scalar algebra are the atoms; a scalar idempotent cuts a reader at an atom on the right to zero or to
the cut reader (`LocalCharts.ocut_rcut_reader_cases`), and it cuts the mate at an atom below `c₀` in the same way, the
mate there being the reader of a dual piece; the moves of the atoms below `c₀` stay below `c₀`, which passes the
readers. -/
theorem reach_ne_none_of_passes (hW : W.Laws) (snake : R.Snake) (hR : W.ReaderLaws rd)
    (hrd : ∀ a, R.OBimod laws (rd a)) {Ch : W.LocalCharts rd} (hCh : Ch.Laws) {c₀ : R.Reg → L.K}
    (hc₀ : W.Scalar c₀) (hc₀i : R.prod c₀ c₀ = c₀) (hc₀r : ∀ a, ocut R c₀ (rd a) = rcut laws c₀ (rd a))
    (hmate : ∀ k : W.Atom, R.prod k.1 c₀ = k.1 → ∀ a, ∃ (a' : Fin p) (hb : base a' = R.dual (base a)),
      ocut R k.1 (rd a') = ocut R k.1 (ocast R (congrArg (fun x => [x]) hb).symm (congrArg (fun x => [x]) hb).symm
        (mateLetter laws (base a) (rd a)))) :
    ∀ (a : Fin p) (e : W.Atom), R.prod e.1 c₀ = e.1 → ocut R e.1 (rd a) ≠ 0 → W.reach rd a e ≠ none := by
  classical
  obtain ⟨S⟩ := exists_algebraComponents laws (W.scalarAlgebra_le hW) (W.adj_mem_scalarAlgebra hW)
  have hsc : ∀ u, W.Scalar (S.supp u) := fun u => (W.leftMul_mem_scalarAlgebra hW).1 (S.mem u)
  have hat := isAtom_supp hW S
  have hc₀s : R.star c₀ = c₀ := star_eq_of_centralIdem laws hc₀.1 hc₀i
  -- the readers at the components
  have hz : ∀ u, ∀ a, S.toVerComponents.ZeroOrSelf laws (S.supp u) (rd a) := fun u a v =>
    LocalCharts.ocut_rcut_reader_cases hCh hW snake hR hrd a ⟨S.supp u, hat u⟩ (hsc v) (S.idem v)
  -- the mates at the components below `c₀`, through the dual pieces
  have hdual : ∀ u, R.prod (S.supp u) c₀ = S.supp u → ∀ a,
      S.toVerComponents.ZeroOrSelf laws (S.supp u) (mateLetter laws (base a) (rd a)) := by
    intro u hu a
    obtain ⟨a', hb, hra⟩ := hmate ⟨S.supp u, hat u⟩ hu a
    exact S.toVerComponents.zeroOrSelf_ocast hb.symm (S.toVerComponents.zeroOrSelf_of_ocut_eq (S.central u)
      (hz u a') hra)
  -- the moves of the components below `c₀` stay below `c₀`
  have hclosed : ∀ u, R.prod (S.supp u) c₀ = S.supp u → ∀ a w,
      ocut R (S.supp u) (rcut laws (S.supp w) (rd a)) ≠ 0 → R.prod (S.supp w) c₀ = S.supp w := by
    intro u hu a w hne
    rcases atom_prod_cases ⟨S.supp w, hat w⟩ hc₀ hc₀s hc₀i with h | h
    · exact h
    · exfalso
      apply hne
      rw [← hu, ← ocut_ocut laws, ← rcut_ocut laws hc₀.1, hc₀r a, rcut_rcut hc₀.1 (S.central w),
        prod_comm_of_central hc₀.1 (S.supp w), h, rcut_zero_left, ocut_zero]
  intro a e he0 hne
  obtain ⟨u₀, hu₀⟩ := exists_supp_eq hW S e
  have hmem : R.prod (S.supp u₀) c₀ = S.supp u₀ := by rw [hu₀]; exact he0
  obtain ⟨m, hm, -⟩ := S.toVerComponents.exists_transport snake hrd (fun u => R.prod (S.supp u) c₀ = S.supp u)
    (fun u _ => hz u) hdual hclosed hmem a
  rw [hu₀] at hm
  cases m with
  | none =>
    exfalso
    apply hne
    rw [hm]
    exact rcut_zero_left _
  | some w =>
    intro hnone
    have hex : ∃ k : W.Atom, ocut R e.1 (rd a) ≠ 0 ∧ ocut R e.1 (rd a) = rcut laws k.1 (rd a) :=
      ⟨⟨S.supp w, hat w⟩, hne, hm⟩
    unfold reach at hnone
    split_ifs at hnone

/-- **A live reader at an atom below a letter-central scalar idempotent reaches an atom** (Lemma 15.17): as
`reach_ne_none_of_passes`, with `c₀` central and passing the letters of a set containing the letters of the readers,
so that it passes the readers. -/
theorem reach_ne_none (hW : W.Laws) (snake : R.Snake) (hR : W.ReaderLaws rd) (hrd : ∀ a, R.OBimod laws (rd a))
    {Ch : W.LocalCharts rd} (hCh : Ch.Laws) {ls : Set (Fin R.letters)} {c₀ : R.Reg → L.K}
    (hc : R.LetterCentralOn laws ls c₀) (hls : ∀ a, base a ∈ ls) (hc₀ : W.Scalar c₀) (hc₀i : R.prod c₀ c₀ = c₀)
    (hmate : ∀ k : W.Atom, R.prod k.1 c₀ = k.1 → ∀ a, ∃ (a' : Fin p) (hb : base a' = R.dual (base a)),
      ocut R k.1 (rd a') = ocut R k.1 (ocast R (congrArg (fun x => [x]) hb).symm (congrArg (fun x => [x]) hb).symm
        (mateLetter laws (base a) (rd a)))) :
    ∀ (a : Fin p) (e : W.Atom), R.prod e.1 c₀ = e.1 → ocut R e.1 (rd a) ≠ 0 → W.reach rd a e ≠ none :=
  reach_ne_none_of_passes hW snake hR hrd hCh hc₀ hc₀i
    (fun a => ocut_eq_rcut_of_letterCentralOn hc (fun b hb => by rw [List.mem_singleton.mp hb]; exact hls a) (rd a)
      (hrd a)) hmate

end WholeLifts

end RecordDatum

end SymPlGH.Evaluation.Odd.Record
