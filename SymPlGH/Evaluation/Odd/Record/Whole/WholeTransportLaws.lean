module

public import SymPlGH.Evaluation.Odd.Record.Whole.WholeTransportSquare
public import SymPlGH.Evaluation.Odd.Record.Whole.WholeLiftsFinite
public import SymPlGH.Evaluation.Odd.Record.Whole.WholeLiftsAvail
public import SymPlGH.Evaluation.Odd.Record.ClosedPasses
public import SymPlGH.Evaluation.Odd.Record.RootTermLinear
public import SymPlGH.Evaluation.Odd.Record.ReferenceStar
public import SymPlGH.Evaluation.Odd.Record.PhaseMemberAlgebra
public import SymPlGH.Evaluation.Odd.Record.Whole.WholeReading
public import SymPlGH.Evaluation.Odd.Record.Whole.WholeLetterPasses
public import SymPlGH.Evaluation.Odd.Record.Whole.WholeActionLinear

@[expose] public section

attribute [local simp] Function.swap

/-!
# The transport laws between the atoms

Lemma 15.17 (the transport through a piece, `h Y = Y k`, and the supports of a piece),
Lemma 15.17 (the operator algebra of a piece).

The bent Gram `((Θ ⊗ 1) cup)^† ((Θ ⊗ 1) cup)` of the reader of a piece is the cut of the identity of the empty word by
`b p_a`, `p_a` the left support; the left support is a self-adjoint idempotent scalar, the reader lies under it, and
so does every atom at which the reader is live (`prod_leftSupp_of_reach`). At such an atom the partial trace closes the
reader leg against the bent Gram: `Tr^r((1 ⊗ Θ)(g ⊗ 1)) = b g` for every neutral map `g` cut by the atom
(`pieceTrR_reader_atom`), so two neutral maps cut by the atom with the same reader passage are equal
(`transport_unique_atom`).

Both sides of each law below satisfy the transport square, so the uniqueness gives the law: the transport preserves
composition, adjoints and tensor products of the neutral maps cut by the reached atom, and carries the cut structural
maps (range projections, products, units, crossings, the word products and the adjoint units) to the same maps cut by
the starting atom, since the letters pass them (`LetterPasses`). Along a path of pieces the laws follow by
induction (`transportPath_ocomp`, `transportPath_oadj`, `transportPath_otensor`, `transportPath_projWord`,
`transportPath_mul`, `transportPath_unit`, `transportPath_cross`), and so do the laws of the transport on states
(`transportPath_stateMul`, `transportPath_unitTrace`, `transportPath_pairing`, `transportPath_cutUnit`).
-/

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open PlanarCounting.Statement (ExactFieldPresentation)
open Matrix

namespace RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}

/-- **The Gram of a bimodule map from the empty word is the cut of the identity by its value at the unit**, a central
element. -/
theorem oadj_ocomp_eq_ocut_gramValue {w : List (Fin R.letters)} {f : R.OMap [] w} (hf : R.OBimod laws f) :
    R.IsCentral (R.gramValue (atUnit (R.regAlgebra laws) f)) ∧
      ocomp laws (oadj laws f) f = ocut R (R.gramValue (atUnit (R.regAlgebra laws) f)) (oid laws []) := by
  have hG := obimod_ocomp (obimod_oadj laws hf) hf
  obtain ⟨x, hxc, hx⟩ := toReg_mem_centralMul laws _ hG
  have h : toReg (atUnit (R.regAlgebra laws) (ocomp laws (oadj laws f) f)) =
      R.leftMul (R.gramValue (atUnit (R.regAlgebra laws) f)) := by
    have e : atUnit (R.regAlgebra laws) (ocomp laws (oadj laws f) f) =
        R.adj (atUnit (R.regAlgebra laws) f) * atUnit (R.regAlgebra laws) f := by
      unfold ocomp
      rw [atUnit_compNode, atUnit_oadj]
    ext i b
    simp only [toReg, Matrix.submatrix_apply, e]
    exact R.adj_mul_eq_leftMul_gramValue laws hf.2.2 i b
  have hxg : x = R.gramValue (atUnit (R.regAlgebra laws) f) := leftMul_injective laws (hx.symm.trans h)
  subst hxg
  exact ⟨hxc, closed_eq_ocut laws hG hxc hx⟩

/-- The cut of the identity of the empty word determines the cut. -/
theorem ocut_oid_nil_injective {z z' : R.Reg → L.K} (h : ocut R z (oid laws []) = ocut R z' (oid laws [])) : z = z' :=
  leftMul_injective laws ((toReg_atUnit_ocut_oid_nil laws z).symm.trans
    ((congrArg (fun f => toReg (atUnit (R.regAlgebra laws) f)) h).trans (toReg_atUnit_ocut_oid_nil laws z')))

namespace WholeLifts

variable {W : R.WholeLifts laws}

namespace LocalCharts

variable {p : ℕ} {base : Fin p → Fin R.letters} {rd : R.PieceReaders base}
variable {Ch : W.LocalCharts rd} (hCh : Ch.Laws)

/-! ### The left support of a piece -/

omit hCh in
/-- The dimension of every type is nonzero. -/
theorem dim_ne_zero (hW : W.Laws) (t : W.T) : (W.dim t : L.K) ≠ 0 := by
  have : CharZero L.K := algebraRat.charZero L.K
  exact Nat.cast_ne_zero.mpr (hW.dim_pos t).ne'

omit hCh in
/-- **The bent Gram of the reader is the cut of the identity by `b p_a`**, `p_a` the left support, which is central. -/
theorem bentGram_eq (hW : W.Laws) (hrd : ∀ a, R.OBimod laws (rd a)) (a : Fin p) :
    R.IsCentral (Ch.leftSupp a) ∧
      ocomp laws (oadj laws (pieceCup laws rd a)) (pieceCup laws rd a) =
        ocut R ((W.dim (Ch.ty a) : L.K) • Ch.leftSupp a) (oid laws []) := by
  have hb := dim_ne_zero hW (Ch.ty a)
  obtain ⟨hc, he⟩ := oadj_ocomp_eq_ocut_gramValue (obimod_pieceCup hrd a)
  have hbl : (W.dim (Ch.ty a) : L.K) • Ch.leftSupp a =
      R.gramValue (atUnit (R.regAlgebra laws) (pieceCup laws rd a)) := by
    rw [leftSupp, smul_smul, mul_inv_cancel₀ hb, one_smul]
  refine ⟨?_, by rw [hbl, he]⟩
  rw [leftSupp]
  exact R.isCentral_smul _ hc

omit hCh in
/-- **The left support is self-adjoint.** -/
theorem star_leftSupp (hW : W.Laws) (hrd : ∀ a, R.OBimod laws (rd a)) (a : Fin p) :
    R.star (Ch.leftSupp a) = Ch.leftSupp a := by
  have hb := dim_ne_zero hW (Ch.ty a)
  obtain ⟨hc, he⟩ := bentGram_eq (Ch := Ch) hW hrd a
  have hpc := obimod_pieceCup hrd a
  have hbc : R.IsCentral ((W.dim (Ch.ty a) : L.K) • Ch.leftSupp a) := R.isCentral_smul _ hc
  have hadj : oadj laws (ocomp laws (oadj laws (pieceCup laws rd a)) (pieceCup laws rd a)) =
      ocomp laws (oadj laws (pieceCup laws rd a)) (pieceCup laws rd a) := by
    rw [oadj_ocomp, oadj_oadj laws _ hpc.1]
  rw [he, oadj_ocut laws hbc _ (leftComm_oid laws []), oadj_oid] at hadj
  have h := ocut_oid_nil_injective hadj
  rw [PhaseMember.star_smul, map_natCast] at h
  exact smul_right_injective _ hb h

omit hCh in
/-- **Every whole type passes the bent Gram of the reader.** -/
theorem passes_bentGram (hW : W.Laws) (hR : W.ReaderLaws rd) (hrd : ∀ a, R.OBimod laws (rd a)) (s : W.T)
    (a : Fin p) : W.PassesMap s (ocomp laws (oadj laws (pieceCup laws rd a)) (pieceCup laws rd a)) := by
  have hpc := obimod_pieceCup hrd a
  have hT : R.OBimod laws (otensor laws (rd a) (oid laws [R.dual (base a)])) :=
    obimod_otensor (hrd a) (obimod_oid laws _)
  have pc : W.PassesMap s (pieceCup laws rd a) :=
    passes_ocomp hW hT (obimod_ocup laws _) (passes_otensor hW (hrd a) (obimod_oid laws _)
      (passes_reader hW hR s a) (passes_oid hW s _)) (passes_ocup hW s _)
  exact passes_ocomp hW (obimod_oadj laws hpc) hpc (passes_oadj hW hpc pc) pc

omit hCh in
/-- **A central cut of the identity of the empty word that a whole type passes acts equally on both sides of the
type.** -/
theorem ocut_proj_eq_rcut_of_passes (hW : W.Laws) {z : R.Reg → L.K} (hz : R.IsCentral z) (s : W.T)
    (h : W.PassesMap s (ocut R z (oid laws []))) : ocut R z (W.proj s) = rcut laws z (W.proj s) := by
  have hP := hW.obimod_proj s
  unfold PassesMap at h
  have eL : HEq (ocomp laws (W.passPhys s []) (otensor laws (W.proj s) (ocut R z (oid laws []))))
      (rcut laws z (W.proj s)) := by
    have e1 : HEq (otensor laws (W.proj s) (ocut R z (oid laws []))) (rcut laws z (W.proj s)) :=
      (heq_ocast (List.append_nil _) (List.append_nil _) _).symm
    refine (heq_ocomp (List.append_nil _) (List.append_nil _) (List.nil_append _) (W.heq_passPhys_nil s)
      e1).trans ?_
    rw [ocomp_rcut hz _ _ hP.1 hP, hW.proj_idem]
  have eR : HEq (ocomp laws (otensor laws (ocut R z (oid laws [])) (W.proj s)) (W.passPhys s []))
      (ocut R z (W.proj s)) := by
    have g : HEq (otensor laws (ocut R z (oid laws [])) (W.proj s)) (ocut R z (W.proj s)) := by
      rw [otensor_ocut_left laws hz, oid_nil_otensor laws _ hP.1]
    refine (heq_ocomp (List.append_nil _) (List.nil_append _) (List.nil_append _) g
      (W.heq_passPhys_nil s)).trans ?_
    rw [← ocut_ocomp, hW.proj_idem]
  exact eq_of_heq (eR.symm.trans ((heq_of_eq h).symm.trans eL))

omit hCh in
/-- **The left support of a piece is a scalar**: the whole types pass the bent Gram of the reader. -/
theorem scalar_leftSupp (hW : W.Laws) (hR : W.ReaderLaws rd) (hrd : ∀ a, R.OBimod laws (rd a)) (a : Fin p) :
    W.Scalar (Ch.leftSupp a) := by
  obtain ⟨hc, he⟩ := bentGram_eq (Ch := Ch) hW hrd a
  have hbc := R.isCentral_smul ((W.dim (Ch.ty a) : L.K)) hc
  have hb := dim_ne_zero hW (Ch.ty a)
  refine ⟨hc, fun s => ?_⟩
  have hp := passes_bentGram hW hR hrd s a
  rw [he] at hp
  have h := ocut_proj_eq_rcut_of_passes hW hbc s hp
  rw [ocut_smul_left, rcut_smul_left] at h
  exact smul_right_injective _ hb h

include hCh in
/-- **The reader lies under the left support of its piece**: the chart absorbs its initial projection, which is the
range projection cut by the left support, and the reader is the unbent image of the unit under the chart. -/
theorem ocut_leftSupp_reader (hW : W.Laws) (snake : R.Snake) (hrd : ∀ a, R.OBimod laws (rd a)) (a : Fin p) :
    ocut R (Ch.leftSupp a) (rd a) = rd a := by
  obtain ⟨hc, -⟩ := bentGram_eq (Ch := Ch) hW hrd a
  have hPc := hCh.obimod_chart a
  have hP : ocut R (Ch.leftSupp a) (Ch.chart a) = Ch.chart a := by
    conv_rhs => rw [← chart_chartProj hCh a, hCh.chart_adj_chart a]
    rw [ocomp_ocut_right laws hc _ _ hPc.1 hPc.2.1, hCh.chart_proj a]
  have hpc : ocut R (Ch.leftSupp a) (letterBend laws (base a) (rd a)) = letterBend laws (base a) (rd a) := by
    show ocut R (Ch.leftSupp a) (pieceCup laws rd a) = pieceCup laws rd a
    rw [← hCh.chart_unit a, ocut_ocomp, hP]
  have hcap : R.OBimod laws (otensor laws (oid laws [base a]) (ocap laws (base a))) :=
    obimod_otensor (obimod_oid laws _) (obimod_ocap laws _)
  conv_lhs => rw [← unbend_letterBend snake (hrd a)]
  rw [← ocomp_ocut_right laws hc _ _ hcap.1 hcap.2.1, ← otensor_ocut_left laws hc, hpc]
  exact unbend_letterBend snake (hrd a)

include hCh in
/-- **An atom at which the reader of a piece is live lies under the left support of the piece.** -/
theorem prod_leftSupp_of_reach (hW : W.Laws) (snake : R.Snake) (hR : W.ReaderLaws rd)
    (hrd : ∀ a, R.OBimod laws (rd a)) {a : Fin p} {e k : W.Atom} (h : W.reach rd a e = some k) :
    R.prod e.1 (Ch.leftSupp a) = e.1 := by
  obtain ⟨hc, -⟩ := bentGram_eq (Ch := Ch) hW hrd a
  have hs := star_leftSupp (Ch := Ch) hW hrd a
  have hsc := scalar_leftSupp (Ch := Ch) hW hR hrd a
  have hi := hCh.leftSupp_idem a
  have hne : R.prod e.1 (Ch.leftSupp a) ≠ 0 := by
    intro h0
    apply (W.reach_some h).1
    rw [← ocut_leftSupp_reader hCh hW snake hrd a, ocut_ocut laws, h0]
    simpa using ocut_smul_left (0 : L.K) (Ch.leftSupp a) (rd a)
  have hcI : R.IsCentralIdem (R.prod e.1 (Ch.leftSupp a)) :=
    prod_central_idem laws ⟨e.2.1.1, e.2.2.2.1⟩ ⟨hc, hi⟩
  have hst : R.star (R.prod e.1 (Ch.leftSupp a)) = R.prod e.1 (Ch.leftSupp a) := by
    rw [star_prod laws, e.2.2.1, hs, prod_comm_of_central hc]
  have h1 : R.prod e.1 (R.prod e.1 (Ch.leftSupp a)) = R.prod e.1 (Ch.leftSupp a) := by
    rw [← R.prod_assoc laws, e.2.2.2.1]
  rcases e.2.2.2.2.2 _ (W.scalar_prod e.2.1 hsc) hst hcI.2 h1 with h' | h'
  · exact absurd h' hne
  · exact h'

include hCh in
/-- **The partial trace of a map beside the reader** (the single contraction): `Tr^r((1 ⊗ Θ)(g ⊗ 1))` is the right cut
of `g` by `b p_a`. -/
theorem pieceTrR_reader (hW : W.Laws) (snake : R.Snake) (hrd : ∀ a, R.OBimod laws (rd a)) (a : Fin p)
    {Z X : List (Fin R.letters)} {g : R.OMap Z X} (hg : R.OBimod laws g) :
    pieceTrR laws rd a (ocomp laws (otensor laws (oid laws X) (rd a)) (otensor laws g (oid laws [base a]))) =
      rcut laws ((W.dim (Ch.ty a) : L.K) • Ch.leftSupp a) g := by
  have hc := hCh.obimod_chart a
  have hE : R.OBimod laws (ocomp laws (oadj laws (Ch.chart a)) (Ch.chart a)) := obimod_ocomp (obimod_oadj laws hc) hc
  have hEu : R.OBimod laws (ocomp laws (ocomp laws (oadj laws (Ch.chart a)) (Ch.chart a)) (W.unit (Ch.ty a))) :=
    obimod_ocomp hE (hW.obimod_unit _)
  have hpc := obimod_pieceCup hrd a
  have hpcP : R.OBimod laws (ocomp laws (oadj laws (pieceCup laws rd a)) (Ch.chart a)) :=
    obimod_ocomp (obimod_oadj laws hpc) hc
  have hg₀ : R.OBimod laws (ocast R rfl (List.append_nil X).symm g) := obimod_ocast _ _ hg
  have hy : R.OBimod laws (ocomp laws (otensor laws (oid laws X) (ocomp laws (ocomp laws (oadj laws (Ch.chart a))
      (Ch.chart a)) (W.unit (Ch.ty a)))) (ocast R rfl (List.append_nil X).symm g)) :=
    obimod_ocomp (obimod_otensor (obimod_oid laws _) hEu) hg₀
  have e1 := actThrough_unit hCh hW snake hrd a hg₀
  have e2 : ocast R rfl (List.append_nil X) (ocast R rfl (List.append_nil X).symm g) = g :=
    eq_of_heq ((heq_ocast _ _ _).trans (heq_ocast _ _ _))
  rw [e2] at e1
  rw [← e1, pieceTrR_actThrough hCh snake hrd a hy,
    ocomp_assoc laws (otensor laws (oid laws X) (ocomp laws (oadj laws (pieceCup laws rd a)) (Ch.chart a))),
    ← otensor_oid_ocomp _ _ _ hpcP, ← ocomp_assoc laws (oadj laws (pieceCup laws rd a)),
    ocomp_assoc laws (Ch.chart a), chart_chartProj hCh a, hCh.chart_unit a, (bentGram_eq (Ch := Ch) hW hrd a).2]
  have hcut : R.OBimod laws (ocut R ((W.dim (Ch.ty a) : L.K) • Ch.leftSupp a) (oid laws [])) :=
    obimod_ocut (R.isCentral_smul _ (bentGram_eq (Ch := Ch) hW hrd a).1) (obimod_oid laws [])
  have e3 : otensor laws g (ocut R ((W.dim (Ch.ty a) : L.K) • Ch.leftSupp a) (oid laws [])) =
      ocomp laws (otensor laws (oid laws X) (ocut R ((W.dim (Ch.ty a) : L.K) • Ch.leftSupp a) (oid laws [])))
        (otensor laws g (oid laws [])) := by
    rw [otensor_ocomp_obimod laws _ _ _ _ hg hcut, ocomp_oid_left laws _ hg.1, ocomp_oid_right]
  apply eq_of_heq
  refine (heq_ocast _ _ _).trans ?_
  unfold rcut
  refine HEq.trans ?_ (heq_ocast _ _ _).symm
  rw [e3]
  refine heq_ocomp (List.append_nil Z).symm rfl rfl HEq.rfl ((heq_ocast _ _ _).trans ?_)
  rw [otensor_oid_nil laws g hg.1]
  exact (heq_ocast _ _ _).symm

include hCh in
/-- **Closing the reader leg at a live atom** (Lemma 15.17): for a neutral map `g` cut by an atom at which the reader is
live, `Tr^r((1 ⊗ Θ)(g ⊗ 1)) = b g`. -/
theorem pieceTrR_reader_atom (hW : W.Laws) (snake : R.Snake) (hR : W.ReaderLaws rd)
    (hrd : ∀ a, R.OBimod laws (rd a)) {a : Fin p} {e k : W.Atom} (hek : W.reach rd a e = some k)
    {U U' : List W.T} {g : R.OMap (W.wword U) (W.wword U')} (hg : W.NeutralAt e g) :
    pieceTrR laws rd a (ocomp laws (otensor laws (oid laws (W.wword U')) (rd a))
      (otensor laws g (oid laws [base a]))) = (W.dim (Ch.ty a) : L.K) • g := by
  have hsc := scalar_leftSupp (Ch := Ch) hW hR hrd a
  have hle := prod_leftSupp_of_reach hCh hW snake hR hrd hek
  rw [pieceTrR_reader hCh hW snake hrd a hg.1.1, rcut_smul_left,
    rcut_eq_ocut_of_proj hW hsc hg.1.1 (ocomp_projWord_of_neutral hW hg.1)]
  congr 1
  conv_lhs => rw [← hg.2]
  rw [ocut_ocut laws, prod_comm_of_central hsc.1, hle, hg.2]

/-! ### Uniqueness and the laws of the transport through a piece -/

include hCh in
/-- **The transport through a piece is unique at a live atom** (Lemma 15.17, closing the reader leg against the bent
Gram): two neutral maps cut by the atom with the same reader passage are equal. -/
theorem transport_unique_atom (hW : W.Laws) (snake : R.Snake) (hR : W.ReaderLaws rd)
    (hrd : ∀ a, R.OBimod laws (rd a)) (hri : ∀ a, ocomp laws (rd a) (rd a) = rd a)
    (hra : ∀ a, oadj laws (rd a) = rd a) {a : Fin p} {e k : W.Atom} (hek : W.reach rd a e = some k)
    {U U' : List W.T} {g g' : R.OMap (W.wword U) (W.wword U')} (hg : W.NeutralAt e g) (hg' : W.NeutralAt e g')
    (h : ocomp laws (W.rpass rd a U') (otensor laws g (oid laws [base a])) =
      ocomp laws (W.rpass rd a U') (otensor laws g' (oid laws [base a]))) : g = g' := by
  have key : ∀ {G : R.OMap (W.wword U) (W.wword U')}, R.OBimod laws G → ocomp laws (W.projWord U') G = G →
      ocomp laws (oadj laws (W.rpass rd a U')) (ocomp laws (W.rpass rd a U') (otensor laws G (oid laws [base a]))) =
        ocomp laws (otensor laws (oid laws (W.wword U')) (rd a)) (otensor laws G (oid laws [base a])) := by
    intro G hG hPG
    rw [ocomp_assoc, rpass_isom hW hR hrd hri hra a U', otensor_ocomp_obimod laws _ _ _ _ hG (hrd a), hPG,
      ocomp_oid_right, otensor_ocomp_obimod laws _ _ _ _ hG (hrd a), ocomp_oid_left laws _ hG.1, ocomp_oid_right]
  have h2 := congrArg (ocomp laws (oadj laws (W.rpass rd a U'))) h
  rw [key hg.1.1 (projWord_ocomp_of_neutral hW hg.1), key hg'.1.1 (projWord_ocomp_of_neutral hW hg'.1)] at h2
  have h3 := congrArg (pieceTrR laws rd a) h2
  rw [pieceTrR_reader_atom hCh hW snake hR hrd hek hg, pieceTrR_reader_atom hCh hW snake hR hrd hek hg'] at h3
  exact smul_right_injective _ (dim_ne_zero hW (Ch.ty a)) h3

include hCh in
/-- **The transport of a neutral map cut by the right atom is cut by the left atom.** -/
theorem neutralAt_transport (hW : W.Laws) (snake : R.Snake) (hR : W.ReaderLaws rd)
    (hrd : ∀ a, R.OBimod laws (rd a)) (hri : ∀ a, ocomp laws (rd a) (rd a) = rd a)
    (hra : ∀ a, oadj laws (rd a) = rd a) {a : Fin p} {e k : W.Atom} (hek : W.reach rd a e = some k)
    {U U' : List W.T} {f : R.OMap (W.wword U) (W.wword U')} (hf : W.NeutralAt k f) :
    W.NeutralAt e (W.transport Ch a f) := by
  refine ⟨neutralMap_transport hCh hW snake hR hrd hri hra a hf.1, ?_⟩
  conv_lhs => rw [← hf.2]
  conv_rhs => rw [← hf.2]
  rw [transport_ocut hW hrd a hek _ hf.1.1.1, ocut_ocut laws, e.2.2.2.1]

omit hCh in
/-- **The cut by the left atom of a piece moves through the reader passage to the right atom** (balance at the reader,
`e Y = Y k`). -/
theorem rpass_ocut (hrd : ∀ a, R.OBimod laws (rd a)) {a : Fin p} {e k : W.Atom} (hek : W.reach rd a e = some k)
    (U : List W.T) :
    ocut R e.1 (W.rpass rd a U) =
      ocomp laws (otensor laws (oid laws [base a]) (ocut R k.1 (oid laws (W.wword U)))) (W.rpass rd a U) := by
  have hk : R.IsCentral k.1 := k.2.1.1
  have he : R.IsCentral e.1 := e.2.1.1
  have hkb : R.OBimod laws (ocut R k.1 (oid laws (W.wword U))) := obimod_ocut hk (obimod_oid laws _)
  rw [rpass, ocut_ocomp, ← otensor_ocut_left laws he, (W.reach_some hek).2,
    otensor_rcut_left laws hk _ _ (obimod_oid laws _).1, ocomp_assoc,
    otensor_ocomp_obimod laws _ _ _ _ (hrd a) hkb, ocomp_oid_left laws _ (hrd a).1, ocomp_oid_right]

include hCh in
/-- **The transport of a cut map passed by the letter of the piece is the map cut by the left atom** (the structural
maps pass by their whole-lift equations, Lemma 15.17). -/
theorem transport_ocut_letterPasses (hW : W.Laws) (snake : R.Snake) (hR : W.ReaderLaws rd)
    (hrd : ∀ a, R.OBimod laws (rd a)) (hri : ∀ a, ocomp laws (rd a) (rd a) = rd a)
    (hra : ∀ a, oadj laws (rd a) = rd a) {a : Fin p} {e k : W.Atom} (hek : W.reach rd a e = some k)
    {U U' : List W.T} {S : R.OMap (W.wword U) (W.wword U')} (hS : W.NeutralMap S)
    (pS : W.LetterPasses (base a) S) : W.transport Ch a (ocut R k.1 S) = ocut R e.1 S := by
  have hk : R.IsCentral k.1 := k.2.1.1
  have he : R.IsCentral e.1 := e.2.1.1
  have hSk : W.NeutralAt k (ocut R k.1 S) :=
    ⟨neutralMap_ocut hW k.2.1 hS, by rw [ocut_ocut laws, k.2.2.2.1]⟩
  have hSe : W.NeutralAt e (ocut R e.1 S) :=
    ⟨neutralMap_ocut hW e.2.1 hS, by rw [ocut_ocut laws, e.2.2.2.1]⟩
  have hr := obimod_rpass hW hrd a U
  have hr' := obimod_rpass hW hrd a U'
  -- the reader square of the map passed by the letter
  have pr : ocomp laws (W.rpass rd a U') (otensor laws S (oid laws [base a])) =
      ocomp laws (otensor laws (oid laws [base a]) S) (W.rpass rd a U) := by
    unfold LetterPasses at pS
    rw [rpass, rpass, ← ocomp_assoc, pS, ocomp_assoc, ocomp_assoc,
      otensor_ocomp_obimod laws _ _ _ _ (obimod_oid laws _) (obimod_oid laws _),
      otensor_ocomp_obimod laws _ _ _ _ (hrd a) hS.1, ocomp_oid_right, ocomp_oid_right,
      ocomp_oid_left laws _ (hrd a).1, ocomp_oid_left laws _ hS.1.1]
  apply transport_unique_atom hCh hW snake hR hrd hri hra hek
    (neutralAt_transport hCh hW snake hR hrd hri hra hek hSk) hSe
  rw [transport_square hCh hW snake hR hrd hri hra a hSk.1, otensor_ocut_left laws he,
    ocomp_ocut_right laws he _ _ hr'.1 hr'.2.1, pr,
    ← ocomp_ocut_right laws he _ _ (obimod_otensor (obimod_oid laws _) hS.1).1
      (obimod_otensor (obimod_oid laws _) hS.1).2.1, rpass_ocut hrd hek, ocomp_assoc,
    ← otensor_oid_ocomp _ _ _ hS.1, ocomp_ocut_right laws hk _ _ hS.1.1 hS.1.2.1, ocomp_oid_right]

include hCh in
/-- **The transport through a piece preserves composition** of neutral maps cut by the right atom. -/
theorem transport_ocomp (hW : W.Laws) (snake : R.Snake) (hR : W.ReaderLaws rd) (hrd : ∀ a, R.OBimod laws (rd a))
    (hri : ∀ a, ocomp laws (rd a) (rd a) = rd a) (hra : ∀ a, oadj laws (rd a) = rd a) {a : Fin p}
    {e k : W.Atom} (hek : W.reach rd a e = some k) {U U' U'' : List W.T} {f : R.OMap (W.wword U) (W.wword U')}
    {g : R.OMap (W.wword U') (W.wword U'')} (hf : W.NeutralAt k f) (hg : W.NeutralAt k g) :
    W.transport Ch a (ocomp laws g f) = ocomp laws (W.transport Ch a g) (W.transport Ch a f) := by
  have hgf : W.NeutralAt k (ocomp laws g f) := ⟨neutralMap_ocomp hW hf.1 hg.1, by rw [ocut_ocomp, hg.2]⟩
  have htf := neutralAt_transport hCh hW snake hR hrd hri hra hek hf
  have htg := neutralAt_transport hCh hW snake hR hrd hri hra hek hg
  have hcomp : W.NeutralAt e (ocomp laws (W.transport Ch a g) (W.transport Ch a f)) :=
    ⟨neutralMap_ocomp hW htf.1 htg.1, by rw [ocut_ocomp, htg.2]⟩
  apply transport_unique_atom hCh hW snake hR hrd hri hra hek
    (neutralAt_transport hCh hW snake hR hrd hri hra hek hgf) hcomp
  rw [transport_square hCh hW snake hR hrd hri hra a hgf.1, otensor_ocomp_oid _ _ _ htf.1.1, ocomp_assoc,
    transport_square hCh hW snake hR hrd hri hra a hg.1, ← ocomp_assoc,
    transport_square hCh hW snake hR hrd hri hra a hf.1, ocomp_assoc, ← otensor_oid_ocomp _ _ _ hg.1.1]

omit hCh in
/-- Neutrality at an atom is preserved by the adjoint. -/
theorem neutralAt_oadj (hW : W.Laws) {e : W.Atom} {U U' : List W.T} {f : R.OMap (W.wword U) (W.wword U')}
    (hf : W.NeutralAt e f) : W.NeutralAt e (oadj laws f) := by
  refine ⟨neutralMap_oadj hW hf.1, ?_⟩
  have h := oadj_ocut laws e.2.1.1 f hf.1.1.2.1
  rw [hf.2, e.2.2.1] at h
  exact h.symm

include hCh in
/-- **The adjoint square** (Lemma 15.17, dagger by unitarity): `r_U (τ(f)^† ⊗ 1) = (1 ⊗ f^†) r_{U'}`. -/
theorem rpass_oadj_transport (hW : W.Laws) (snake : R.Snake) (hR : W.ReaderLaws rd)
    (hrd : ∀ a, R.OBimod laws (rd a)) (hri : ∀ a, ocomp laws (rd a) (rd a) = rd a)
    (hra : ∀ a, oadj laws (rd a) = rd a) (a : Fin p) {U U' : List W.T} {f : R.OMap (W.wword U) (W.wword U')}
    (hf : W.NeutralMap f) :
    ocomp laws (W.rpass rd a U) (otensor laws (oadj laws (W.transport Ch a f)) (oid laws [base a])) =
      ocomp laws (otensor laws (oid laws [base a]) (oadj laws f)) (W.rpass rd a U') := by
  have htf := neutralMap_transport hCh hW snake hR hrd hri hra a hf
  have hta : R.OBimod laws (oadj laws (W.transport Ch a f)) := obimod_oadj laws htf.1
  have hfa : R.OBimod laws (oadj laws f) := obimod_oadj laws hf.1
  have hPtf : ocomp laws (oadj laws (W.transport Ch a f)) (W.projWord U') = oadj laws (W.transport Ch a f) := by
    conv_lhs => rw [← oadj_projWord hW U']
    rw [← oadj_ocomp, projWord_ocomp_of_neutral hW htf]
  have hPf : ocomp laws (W.projWord U) (oadj laws f) = oadj laws f := by
    conv_lhs => rw [← oadj_projWord hW U]
    rw [← oadj_ocomp, ocomp_projWord_of_neutral hW hf]
  have hrΘ : ocomp laws (otensor laws (rd a) (oid laws (W.wword U'))) (W.rpass rd a U') = W.rpass rd a U' := by
    rw [rpass, ocomp_assoc, otensor_ocomp_obimod laws _ _ _ _ (hrd a) (obimod_oid laws _), hri, ocomp_oid_right]
  have hadj := congrArg (oadj laws) (transport_square hCh hW snake hR hrd hri hra a hf)
  rw [oadj_ocomp, oadj_ocomp, oadj_otensor laws _ _ htf.1.2.2 (obimod_oid laws _).2.1,
    oadj_otensor laws _ _ (obimod_oid laws _).2.2 hf.1.2.1, oadj_oid] at hadj
  have eL : otensor laws (oadj laws (W.transport Ch a f)) (rd a) = ocomp laws (otensor laws (oid laws (W.wword U))
      (rd a)) (otensor laws (oadj laws (W.transport Ch a f)) (oid laws [base a])) := by
    rw [otensor_ocomp_obimod laws _ _ _ _ hta (hrd a), ocomp_oid_left laws _ hta.1, ocomp_oid_right]
  have hL : ocomp laws (W.rpass rd a U) (ocomp laws (otensor laws (oadj laws (W.transport Ch a f)) (oid laws [base a]))
      (ocomp laws (oadj laws (W.rpass rd a U')) (W.rpass rd a U'))) =
      ocomp laws (W.rpass rd a U) (otensor laws (oadj laws (W.transport Ch a f)) (oid laws [base a])) := by
    rw [rpass_isom hW hR hrd hri hra a U', otensor_ocomp_obimod laws _ _ _ _ (obimod_projWord hW U')
      (obimod_oid laws _), hPtf, ocomp_oid_left laws _ (hrd a).1, eL, ocomp_assoc, rpass_reader hW hR hrd hri a U]
  have eR : otensor laws (rd a) (oadj laws f) = ocomp laws (otensor laws (oid laws [base a]) (oadj laws f))
      (otensor laws (rd a) (oid laws (W.wword U'))) := by
    rw [otensor_ocomp_obimod laws _ _ _ _ (hrd a) hfa, ocomp_oid_left laws _ (hrd a).1, ocomp_oid_right]
  have hR' : ocomp laws (W.rpass rd a U) (ocomp laws (ocomp laws (oadj laws (W.rpass rd a U))
      (otensor laws (oid laws [base a]) (oadj laws f))) (W.rpass rd a U')) =
      ocomp laws (otensor laws (oid laws [base a]) (oadj laws f)) (W.rpass rd a U') := by
    rw [← ocomp_assoc laws (oadj laws (W.rpass rd a U)), ocomp_assoc laws (W.rpass rd a U),
      rpass_coisom hW hrd hri hra a U, ocomp_assoc, otensor_ocomp_obimod laws _ _ _ _ (obimod_oid laws _)
        (obimod_projWord hW U), ocomp_oid_right, hPf, eR, ← ocomp_assoc, hrΘ]
  rw [← hL, ← hR', ocomp_assoc laws (otensor laws (oadj laws (W.transport Ch a f)) (oid laws [base a])), hadj]

include hCh in
/-- **The transport through a piece preserves adjoints** of neutral maps cut by the right atom. -/
theorem transport_oadj (hW : W.Laws) (snake : R.Snake) (hR : W.ReaderLaws rd) (hrd : ∀ a, R.OBimod laws (rd a))
    (hri : ∀ a, ocomp laws (rd a) (rd a) = rd a) (hra : ∀ a, oadj laws (rd a) = rd a) {a : Fin p}
    {e k : W.Atom} (hek : W.reach rd a e = some k) {U U' : List W.T} {f : R.OMap (W.wword U) (W.wword U')}
    (hf : W.NeutralAt k f) : W.transport Ch a (oadj laws f) = oadj laws (W.transport Ch a f) := by
  have hfa := neutralAt_oadj hW hf
  apply transport_unique_atom hCh hW snake hR hrd hri hra hek
    (neutralAt_transport hCh hW snake hR hrd hri hra hek hfa)
    (neutralAt_oadj hW (neutralAt_transport hCh hW snake hR hrd hri hra hek hf))
  rw [transport_square hCh hW snake hR hrd hri hra a hfa.1, rpass_oadj_transport hCh hW snake hR hrd hri hra a hf.1]

/-! ### The reader passage of a joined word -/

omit hCh in
/-- **The reader passage of a joined word, the reader after the first part**: `r_{UV} = (r_U ⊗ 1)(1 ⊗ p_V)`. -/
theorem heq_rpass_append_left (hW : W.Laws) (a : Fin p) (U V : List W.T) :
    HEq (W.rpass rd a (U ++ V)) (passStep laws (W.rpass rd a U) (W.passWord (base a) V)) := by
  have hpw := heq_passWord_append hW (base a) U V
  have hpU := obimod_passWord hW (base a) U
  have e : passStep laws (W.rpass rd a U) (W.passWord (base a) V) =
      ocomp laws (otensor laws (otensor laws (rd a) (oid laws (W.wword U))) (oid laws (W.wword V)))
        (passStep laws (W.passWord (base a) U) (W.passWord (base a) V)) := by
    unfold passStep rpass
    rw [otensor_ocomp_oid _ _ _ hpU, ← ocomp_assoc]
  rw [e]
  unfold rpass
  exact heq_ocomp (by simp [wword]) (by simp [wword]) (by simp [wword])
    ((heq_otensor rfl rfl (W.wword_append U V) (W.wword_append U V) HEq.rfl
      ((heq_oid (W.wword_append U V)).trans (heq_oid_append _ _))).trans (heq_otensor_assoc _ _ _).symm) hpw

omit hCh in
/-- **The reader passage of a joined word, the reader after the second part**: `r_{UV} = (p_U ⊗ 1)(1 ⊗ r_V)`. -/
theorem heq_rpass_append_right (hW : W.Laws) (hR : W.ReaderLaws rd) (hrd : ∀ a, R.OBimod laws (rd a)) (a : Fin p)
    (U V : List W.T) :
    HEq (W.rpass rd a (U ++ V)) (passStep laws (W.passWord (base a) U) (W.rpass rd a V)) := by
  have hpU := obimod_passWord hW (base a) U
  have hΘV : R.OBimod laws (otensor laws (rd a) (oid laws (W.wword V))) :=
    obimod_otensor (hrd a) (obimod_oid laws _)
  have hUΘ : R.OBimod laws (otensor laws (oid laws (W.wword U)) (rd a)) :=
    obimod_otensor (obimod_oid laws _) (hrd a)
  refine (heq_rpass_append_left hW a U V).trans ?_
  have e1 : HEq (ocast R rfl (List.append_assoc (W.wword U) [base a] (W.wword V)).symm
      (otensor laws (oid laws (W.wword U)) (ocomp laws (otensor laws (rd a) (oid laws (W.wword V)))
        (W.passWord (base a) V))))
      (ocomp laws (otensor laws (otensor laws (oid laws (W.wword U)) (rd a)) (oid laws (W.wword V)))
        (ocast R rfl (List.append_assoc (W.wword U) [base a] (W.wword V)).symm
          (otensor laws (oid laws (W.wword U)) (W.passWord (base a) V)))) := by
    refine (heq_ocast _ _ _).trans ?_
    rw [otensor_oid_ocomp _ _ _ hΘV]
    exact heq_ocomp rfl (List.append_assoc _ _ _).symm (List.append_assoc _ _ _).symm
      (heq_otensor_assoc _ _ _).symm (heq_ocast _ _ _).symm
  have e2 : ocomp laws (otensor laws (W.passWord (base a) U) (oid laws (W.wword V)))
      (otensor laws (otensor laws (oid laws (W.wword U)) (rd a)) (oid laws (W.wword V))) =
      ocomp laws (otensor laws (otensor laws (rd a) (oid laws (W.wword U))) (oid laws (W.wword V)))
        (otensor laws (W.passWord (base a) U) (oid laws (W.wword V))) := by
    rw [← otensor_ocomp_oid _ _ _ hUΘ, passWord_reader hW hR hrd a U, otensor_ocomp_oid _ _ _ hpU]
  unfold passStep rpass
  rw [otensor_ocomp_oid _ _ _ hpU]
  refine HEq.trans ?_ (heq_ocomp rfl rfl rfl HEq.rfl e1).symm
  rw [ocomp_assoc laws (otensor laws (W.passWord (base a) U) (oid laws (W.wword V))), e2]

omit hCh in
/-- **The tensor square** (Lemma 15.17, tensor by the two cabled steps): the reader squares of two maps give the reader
square of their tensor product. -/
theorem rpass_otensor_square (hW : W.Laws) (hR : W.ReaderLaws rd) (hrd : ∀ a, R.OBimod laws (rd a)) (a : Fin p)
    {U U' V V' : List W.T} {F f : R.OMap (W.wword U) (W.wword U')} {G g : R.OMap (W.wword V) (W.wword V')}
    (hF : R.OBimod laws F) (hg : R.OBimod laws g)
    (sF : ocomp laws (W.rpass rd a U') (otensor laws F (oid laws [base a])) =
      ocomp laws (otensor laws (oid laws [base a]) f) (W.rpass rd a U))
    (sG : ocomp laws (W.rpass rd a V') (otensor laws G (oid laws [base a])) =
      ocomp laws (otensor laws (oid laws [base a]) g) (W.rpass rd a V)) :
    ocomp laws (W.rpass rd a (U' ++ V')) (otensor laws (ocast R (W.wword_append U V).symm
      (W.wword_append U' V').symm (otensor laws F G)) (oid laws [base a])) =
      ocomp laws (otensor laws (oid laws [base a]) (ocast R (W.wword_append U V).symm (W.wword_append U' V').symm
        (otensor laws f g))) (W.rpass rd a (U ++ V)) := by
  have hrV' := obimod_rpass hW hrd a V'
  have hrU := obimod_rpass hW hrd a U
  have hFΘ : R.OBimod laws (otensor laws F (rd a)) := obimod_otensor hF (hrd a)
  have hΘg : R.OBimod laws (otensor laws (rd a) g) := obimod_otensor (hrd a) hg
  -- the second factor passes first
  have I1 : ocomp laws (otensor laws (oid laws (W.wword U')) (W.rpass rd a V'))
      (otensor laws F (otensor laws G (oid laws [base a]))) =
      ocomp laws (otensor laws F (otensor laws (rd a) g)) (otensor laws (oid laws (W.wword U)) (W.passWord (base a) V))
      := by
    rw [otensor_ocomp_obimod laws _ _ _ _ hF hrV', ocomp_oid_left laws _ hF.1, sG, rpass, ocomp_assoc,
      otensor_ocomp_obimod laws _ _ _ _ (hrd a) hg, ocomp_oid_left laws _ (hrd a).1, ocomp_oid_right,
      otensor_ocomp_obimod laws _ _ _ _ (obimod_oid laws _) hΘg, ocomp_oid_right]
  -- then the first factor, with the reader carried along
  have hPF : ocomp laws (W.passWord (base a) U') (otensor laws F (rd a)) =
      ocomp laws (otensor laws (oid laws [base a]) f) (W.rpass rd a U) := by
    have e : otensor laws F (rd a) = ocomp laws (otensor laws (oid laws (W.wword U')) (rd a))
        (otensor laws F (oid laws [base a])) := by
      rw [otensor_ocomp_obimod laws _ _ _ _ hF (hrd a), ocomp_oid_left laws _ hF.1, ocomp_oid_right]
    rw [e, ocomp_assoc, passWord_reader hW hR hrd a U', ← sF, rpass]
  have I2 : ocomp laws (otensor laws (W.passWord (base a) U') (oid laws (W.wword V')))
      (otensor laws (otensor laws F (rd a)) g) =
      ocomp laws (otensor laws (otensor laws (oid laws [base a]) f) g)
        (otensor laws (W.rpass rd a U) (oid laws (W.wword V))) := by
    rw [otensor_ocomp_obimod laws _ _ _ _ hFΘ (obimod_oid laws _), ocomp_oid_left laws _ hg.1, hPF,
      otensor_ocomp_obimod laws _ _ _ _ hrU hg, ocomp_oid_right]
  apply eq_of_heq
  refine (heq_ocomp (by simp [wword]) (by simp [wword]) (by simp [wword]) (heq_rpass_append_right hW hR hrd a U' V')
    ((heq_otensor (W.wword_append U V) (W.wword_append U' V') rfl rfl (heq_ocast _ _ _) HEq.rfl).trans
      (heq_otensor_assoc _ _ _))).trans ?_
  unfold passStep
  rw [← ocomp_assoc, ocomp_ocast_rfl_left, I1]
  refine (heq_ocomp rfl rfl rfl HEq.rfl ((heq_ocast _ _ _).trans (heq_ocomp rfl (List.append_assoc _ _ _).symm
    (List.append_assoc _ _ _).symm (heq_otensor_assoc _ _ _).symm
    (heq_ocast rfl (List.append_assoc (W.wword U) [base a] (W.wword V)).symm _).symm))).trans ?_
  rw [ocomp_assoc, I2, ← ocomp_assoc]
  exact heq_ocomp (by simp [wword]) (by simp [wword]) (by simp [wword])
    ((heq_otensor_assoc _ _ _).trans (heq_otensor rfl rfl (W.wword_append U V).symm (W.wword_append U' V').symm
      HEq.rfl (heq_ocast _ _ _).symm)) (heq_rpass_append_left hW a U V).symm

omit hCh in
/-- Neutrality at an atom is preserved by transported tensor products. -/
theorem neutralAt_otensor (hW : W.Laws) {e : W.Atom} {U U' V V' : List W.T} {f : R.OMap (W.wword U) (W.wword U')}
    {g : R.OMap (W.wword V) (W.wword V')} (hf : W.NeutralAt e f) (hg : W.NeutralAt e g) :
    W.NeutralAt e (ocast R (W.wword_append U V).symm (W.wword_append U' V').symm (otensor laws f g)) :=
  ⟨neutralMap_otensor hW hf.1 hg.1, by rw [ocut_ocast, ← otensor_ocut_left laws e.2.1.1, hf.2]⟩

include hCh in
/-- **The transport through a piece preserves tensor products** of neutral maps cut by the right atom. -/
theorem transport_otensor (hW : W.Laws) (snake : R.Snake) (hR : W.ReaderLaws rd) (hrd : ∀ a, R.OBimod laws (rd a))
    (hri : ∀ a, ocomp laws (rd a) (rd a) = rd a) (hra : ∀ a, oadj laws (rd a) = rd a) {a : Fin p}
    {e k : W.Atom} (hek : W.reach rd a e = some k) {U U' V V' : List W.T} {f : R.OMap (W.wword U) (W.wword U')}
    {g : R.OMap (W.wword V) (W.wword V')} (hf : W.NeutralAt k f) (hg : W.NeutralAt k g) :
    W.transport Ch a (ocast R (W.wword_append U V).symm (W.wword_append U' V').symm (otensor laws f g)) =
      ocast R (W.wword_append U V).symm (W.wword_append U' V').symm
        (otensor laws (W.transport Ch a f) (W.transport Ch a g)) := by
  have hfg := neutralAt_otensor hW hf hg
  have htf := neutralAt_transport hCh hW snake hR hrd hri hra hek hf
  have htg := neutralAt_transport hCh hW snake hR hrd hri hra hek hg
  apply transport_unique_atom hCh hW snake hR hrd hri hra hek
    (neutralAt_transport hCh hW snake hR hrd hri hra hek hfg) (neutralAt_otensor hW htf htg)
  rw [transport_square hCh hW snake hR hrd hri hra a hfg.1, rpass_otensor_square hW hR hrd a htf.1.1 hg.1.1
    (transport_square hCh hW snake hR hrd hri hra a hf.1) (transport_square hCh hW snake hR hrd hri hra a hg.1)]

/-! ### The transport laws along a path -/

include hCh in
/-- **The transport along a path of a neutral map cut by the end atom is cut by the starting atom.** -/
theorem neutralAt_transportPath (hW : W.Laws) (snake : R.Snake) (hR : W.ReaderLaws rd)
    (hrd : ∀ a, R.OBimod laws (rd a)) (hri : ∀ a, ocomp laws (rd a) (rd a) = rd a)
    (hra : ∀ a, oadj laws (rd a) = rd a) (Lw : List (Fin p)) {e k : W.Atom} (hek : W.trm rd e Lw = some k)
    {U U' : List W.T} {f : R.OMap (W.wword U) (W.wword U')} (hf : W.NeutralAt k f) :
    W.NeutralAt e (W.transportPath Ch Lw f) := by
  induction Lw generalizing e with
  | nil =>
    have hke : e = k := Option.some.inj hek
    subst hke
    exact hf
  | cons a L ih =>
    rw [trm_cons] at hek
    obtain ⟨k', hk', hrest⟩ := Option.bind_eq_some_iff.mp hek
    exact neutralAt_transport hCh hW snake hR hrd hri hra hk' (ih hrest)

include hCh in
/-- **The transport along a path preserves composition** of neutral maps cut by the end atom. -/
theorem transportPath_ocomp (hW : W.Laws) (snake : R.Snake) (hR : W.ReaderLaws rd)
    (hrd : ∀ a, R.OBimod laws (rd a)) (hri : ∀ a, ocomp laws (rd a) (rd a) = rd a)
    (hra : ∀ a, oadj laws (rd a) = rd a) {Lw : List (Fin p)} {e k : W.Atom} (hek : W.trm rd e Lw = some k)
    {U U' U'' : List W.T} {f : R.OMap (W.wword U) (W.wword U')} {g : R.OMap (W.wword U') (W.wword U'')}
    (hf : W.NeutralAt k f) (hg : W.NeutralAt k g) :
    W.transportPath Ch Lw (ocomp laws g f) = ocomp laws (W.transportPath Ch Lw g) (W.transportPath Ch Lw f) := by
  induction Lw generalizing e with
  | nil => rfl
  | cons a L ih =>
    rw [trm_cons] at hek
    obtain ⟨k', hk', hrest⟩ := Option.bind_eq_some_iff.mp hek
    show W.transport Ch a (W.transportPath Ch L (ocomp laws g f)) =
      ocomp laws (W.transport Ch a (W.transportPath Ch L g)) (W.transport Ch a (W.transportPath Ch L f))
    rw [ih hrest, transport_ocomp hCh hW snake hR hrd hri hra hk'
      (neutralAt_transportPath hCh hW snake hR hrd hri hra L hrest hf)
      (neutralAt_transportPath hCh hW snake hR hrd hri hra L hrest hg)]

include hCh in
/-- **The transport along a path preserves adjoints** of neutral maps cut by the end atom. -/
theorem transportPath_oadj (hW : W.Laws) (snake : R.Snake) (hR : W.ReaderLaws rd)
    (hrd : ∀ a, R.OBimod laws (rd a)) (hri : ∀ a, ocomp laws (rd a) (rd a) = rd a)
    (hra : ∀ a, oadj laws (rd a) = rd a) {Lw : List (Fin p)} {e k : W.Atom} (hek : W.trm rd e Lw = some k)
    {U U' : List W.T} {f : R.OMap (W.wword U) (W.wword U')} (hf : W.NeutralAt k f) :
    W.transportPath Ch Lw (oadj laws f) = oadj laws (W.transportPath Ch Lw f) := by
  induction Lw generalizing e with
  | nil => rfl
  | cons a L ih =>
    rw [trm_cons] at hek
    obtain ⟨k', hk', hrest⟩ := Option.bind_eq_some_iff.mp hek
    show W.transport Ch a (W.transportPath Ch L (oadj laws f)) = oadj laws (W.transport Ch a (W.transportPath Ch L f))
    rw [ih hrest, transport_oadj hCh hW snake hR hrd hri hra hk'
      (neutralAt_transportPath hCh hW snake hR hrd hri hra L hrest hf)]

include hCh in
/-- **The transport along a path preserves tensor products** of neutral maps cut by the end atom. -/
theorem transportPath_otensor (hW : W.Laws) (snake : R.Snake) (hR : W.ReaderLaws rd)
    (hrd : ∀ a, R.OBimod laws (rd a)) (hri : ∀ a, ocomp laws (rd a) (rd a) = rd a)
    (hra : ∀ a, oadj laws (rd a) = rd a) {Lw : List (Fin p)} {e k : W.Atom} (hek : W.trm rd e Lw = some k)
    {U U' V V' : List W.T} {f : R.OMap (W.wword U) (W.wword U')} {g : R.OMap (W.wword V) (W.wword V')}
    (hf : W.NeutralAt k f) (hg : W.NeutralAt k g) :
    W.transportPath Ch Lw (ocast R (W.wword_append U V).symm (W.wword_append U' V').symm (otensor laws f g)) =
      ocast R (W.wword_append U V).symm (W.wword_append U' V').symm
        (otensor laws (W.transportPath Ch Lw f) (W.transportPath Ch Lw g)) := by
  induction Lw generalizing e with
  | nil => rfl
  | cons a L ih =>
    rw [trm_cons] at hek
    obtain ⟨k', hk', hrest⟩ := Option.bind_eq_some_iff.mp hek
    show W.transport Ch a (W.transportPath Ch L (ocast R (W.wword_append U V).symm (W.wword_append U' V').symm
      (otensor laws f g))) = ocast R (W.wword_append U V).symm (W.wword_append U' V').symm
        (otensor laws (W.transport Ch a (W.transportPath Ch L f)) (W.transport Ch a (W.transportPath Ch L g)))
    rw [ih hrest, transport_otensor hCh hW snake hR hrd hri hra hk'
      (neutralAt_transportPath hCh hW snake hR hrd hri hra L hrest hf)
      (neutralAt_transportPath hCh hW snake hR hrd hri hra L hrest hg)]

include hCh in
/-- **The transport along a path of a cut map passed by every letter** is the map cut by the starting atom. -/
theorem transportPath_ocut_letterPasses (hW : W.Laws) (snake : R.Snake) (hR : W.ReaderLaws rd)
    (hrd : ∀ a, R.OBimod laws (rd a)) (hri : ∀ a, ocomp laws (rd a) (rd a) = rd a)
    (hra : ∀ a, oadj laws (rd a) = rd a) {Lw : List (Fin p)} {e k : W.Atom} (hek : W.trm rd e Lw = some k)
    {U U' : List W.T} {S : R.OMap (W.wword U) (W.wword U')} (hS : W.NeutralMap S)
    (pS : ∀ c, W.LetterPasses c S) : W.transportPath Ch Lw (ocut R k.1 S) = ocut R e.1 S := by
  induction Lw generalizing e with
  | nil =>
    have hke : e = k := Option.some.inj hek
    subst hke
    rfl
  | cons a L ih =>
    rw [trm_cons] at hek
    obtain ⟨k', hk', hrest⟩ := Option.bind_eq_some_iff.mp hek
    show W.transport Ch a (W.transportPath Ch L (ocut R k.1 S)) = ocut R e.1 S
    rw [ih hrest, transport_ocut_letterPasses hCh hW snake hR hrd hri hra hk' hS (pS (base a))]

include hCh in
/-- **The transport along a path carries the range projections cut by the end atom to those cut by the start.** -/
theorem transportPath_projWord (hW : W.Laws) (snake : R.Snake) (hR : W.ReaderLaws rd)
    (hrd : ∀ a, R.OBimod laws (rd a)) (hri : ∀ a, ocomp laws (rd a) (rd a) = rd a)
    (hra : ∀ a, oadj laws (rd a) = rd a) {Lw : List (Fin p)} {e k : W.Atom} (hek : W.trm rd e Lw = some k)
    (U : List W.T) : W.transportPath Ch Lw (ocut R k.1 (W.projWord U)) = ocut R e.1 (W.projWord U) :=
  transportPath_ocut_letterPasses hCh hW snake hR hrd hri hra hek (neutralMap_projWord hW U)
    (fun c => letterPasses_projWord hW c U)

include hCh in
/-- **The transport along a path carries the product of a whole type cut by the end atom to it cut by the start.** -/
theorem transportPath_mul (hW : W.Laws) (snake : R.Snake) (hR : W.ReaderLaws rd)
    (hrd : ∀ a, R.OBimod laws (rd a)) (hri : ∀ a, ocomp laws (rd a) (rd a) = rd a)
    (hra : ∀ a, oadj laws (rd a) = rd a) {Lw : List (Fin p)} {e k : W.Atom} (hek : W.trm rd e Lw = some k)
    (t : W.T) :
    W.transportPath Ch Lw (ocut R k.1 (ocast R (wword_pair t t).symm (wword_single t).symm (W.mul t))) =
      ocut R e.1 (ocast R (wword_pair t t).symm (wword_single t).symm (W.mul t)) :=
  transportPath_ocut_letterPasses hCh hW snake hR hrd hri hra hek (neutralMap_mul hW t)
    (fun c => letterPasses_mul hW c t)

include hCh in
/-- **The transport along a path carries the unit of a whole type cut by the end atom to it cut by the start.** -/
theorem transportPath_unit (hW : W.Laws) (snake : R.Snake) (hR : W.ReaderLaws rd)
    (hrd : ∀ a, R.OBimod laws (rd a)) (hri : ∀ a, ocomp laws (rd a) (rd a) = rd a)
    (hra : ∀ a, oadj laws (rd a) = rd a) {Lw : List (Fin p)} {e k : W.Atom} (hek : W.trm rd e Lw = some k)
    (t : W.T) :
    W.transportPath Ch Lw (U := []) (U' := [t]) (ocut R k.1 (ocast R rfl (wword_single t).symm (W.unit t))) =
      ocut R e.1 (ocast R rfl (wword_single t).symm (W.unit t)) :=
  transportPath_ocut_letterPasses hCh hW snake hR hrd hri hra hek (neutralMap_unit hW t)
    (fun c => letterPasses_unit hW c t)

include hCh in
/-- **The transport along a path carries the crossing of two whole types cut by the end atom to it cut by the
start.** -/
theorem transportPath_cross (hW : W.Laws) (snake : R.Snake) (hR : W.ReaderLaws rd)
    (hrd : ∀ a, R.OBimod laws (rd a)) (hri : ∀ a, ocomp laws (rd a) (rd a) = rd a)
    (hra : ∀ a, oadj laws (rd a) = rd a) {Lw : List (Fin p)} {e k : W.Atom} (hek : W.trm rd e Lw = some k)
    (t t' : W.T) :
    W.transportPath Ch Lw (ocut R k.1 (ocast R (wword_pair t t').symm (wword_pair t' t).symm (W.cross t t'))) =
      ocut R e.1 (ocast R (wword_pair t t').symm (wword_pair t' t).symm (W.cross t t')) :=
  transportPath_ocut_letterPasses hCh hW snake hR hrd hri hra hek (neutralMap_cross hW t t')
    (fun c => letterPasses_cross hW c t t')

/-! ### The laws of the transport on states -/

include hCh in
/-- **The transport along a path carries the pairing of states** (Lemma 15.17): `τ(x)^† τ(y) = τ(x^† y)`. -/
theorem transportPath_pairing (hW : W.Laws) (snake : R.Snake) (hR : W.ReaderLaws rd)
    (hrd : ∀ a, R.OBimod laws (rd a)) (hri : ∀ a, ocomp laws (rd a) (rd a) = rd a)
    (hra : ∀ a, oadj laws (rd a) = rd a) (L : List (Fin p)) {e k : W.Atom} (hek : W.trm rd e L = some k)
    {U : List W.T} {x y : R.OMap [] (W.wword U)} (hx : W.NeutralAt k (U := []) x)
    (hy : W.NeutralAt k (U := []) y) :
    ocomp laws (oadj laws (W.transportPath Ch (U := []) L x)) (W.transportPath Ch (U := []) L y) =
      W.transportPath Ch (U := []) (U' := []) L (ocomp laws (oadj laws x) y) := by
  rw [transportPath_ocomp hCh hW snake hR hrd hri hra hek hy (neutralAt_oadj hW hx),
    transportPath_oadj hCh hW snake hR hrd hri hra hek hx]

include hCh in
/-- **The transport along a path carries the cut unit at the end atom to the cut unit at the start.** -/
theorem transportPath_cutUnit (hW : W.Laws) (snake : R.Snake) (hR : W.ReaderLaws rd)
    (hrd : ∀ a, R.OBimod laws (rd a)) (hri : ∀ a, ocomp laws (rd a) (rd a) = rd a)
    (hra : ∀ a, oadj laws (rd a) = rd a) (L : List (Fin p)) {e k : W.Atom} (hek : W.trm rd e L = some k) :
    W.transportPath Ch (U := []) (U' := []) L (ocut R k.1 (oid laws [])) = ocut R e.1 (oid laws []) :=
  transportPath_projWord hCh hW snake hR hrd hri hra hek []

include hCh in
/-- **The transport along a path carries the unit trace of states** (Lemma 15.17): `u^† τ(x) = τ(u^† x)`. -/
theorem transportPath_unitTrace (hW : W.Laws) (snake : R.Snake) (hR : W.ReaderLaws rd)
    (hrd : ∀ a, R.OBimod laws (rd a)) (hri : ∀ a, ocomp laws (rd a) (rd a) = rd a)
    (hra : ∀ a, oadj laws (rd a) = rd a) (L : List (Fin p)) {e k : W.Atom} (hek : W.trm rd e L = some k)
    {U : List W.T} {x : R.OMap [] (W.wword U)} (hx : W.NeutralAt k (U := []) x) :
    ocomp laws (oadj laws (W.unitWord U)) (W.transportPath Ch (U := []) L x) =
      W.transportPath Ch (U := []) (U' := []) L (ocomp laws (oadj laws (W.unitWord U)) x) := by
  have hu : W.NeutralMap (U := U) (U' := []) (oadj laws (W.unitWord U)) :=
    neutralMap_oadj hW (neutralMap_unitWord hW U)
  have hga : R.OBimod laws (oadj laws (W.unitWord U)) := obimod_oadj laws (obimod_unitWord hW U)
  have hku : W.NeutralAt k (U := U) (U' := []) (ocut R k.1 (oadj laws (W.unitWord U))) :=
    ⟨neutralMap_ocut hW k.2.1 hu, by rw [ocut_ocut laws, k.2.2.2.1]⟩
  have htx := neutralAt_transportPath hCh hW snake hR hrd hri hra L hek hx
  have e1 : ocomp laws (ocut R k.1 (oadj laws (W.unitWord U))) x = ocomp laws (oadj laws (W.unitWord U)) x :=
    (ocut_ocomp laws k.1 _ x).symm.trans ((ocomp_ocut_right laws k.2.1.1 _ x hga.1 hga.2.1).symm.trans
      (congrArg (ocomp laws (oadj laws (W.unitWord U))) hx.2))
  have e2 : ocomp laws (ocut R e.1 (oadj laws (W.unitWord U))) (W.transportPath Ch (U := []) L x) =
      ocomp laws (oadj laws (W.unitWord U)) (W.transportPath Ch (U := []) L x) :=
    (ocut_ocomp laws e.1 _ _).symm.trans ((ocomp_ocut_right laws e.2.1.1 _ _ hga.1 hga.2.1).symm.trans
      (congrArg (ocomp laws (oadj laws (W.unitWord U))) htx.2))
  refine e2.symm.trans ?_
  refine (congrArg (fun F => ocomp laws F (W.transportPath Ch (U := []) L x))
    (transportPath_ocut_letterPasses hCh hW snake hR hrd hri hra hek hu
      (fun c => letterPasses_oadj_unitWord hW c U)).symm).trans ?_
  refine (transportPath_ocomp hCh hW snake hR hrd hri hra hek hx hku).symm.trans ?_
  exact congrArg (W.transportPath Ch (U := []) (U' := []) L) e1

omit hCh in
/-- The state product of two states is their transported tensor product. -/
theorem stateMul_eq (U : List W.T) (x y : R.OMap [] (W.wword U)) :
    W.stateMul U x y = ocomp laws (ocast R (W.wword_append U U).symm rfl (W.mulWord U))
      (ocast R (W.wword_append [] []).symm (W.wword_append U U).symm (otensor laws x y)) :=
  eq_of_heq (heq_ocomp (by simp [wword]) (W.wword_append U U).symm rfl (heq_ocast _ _ _).symm
    (heq_ocast _ _ _).symm)

include hCh in
/-- **The transport along a path carries products of states** (Lemma 15.17, the product passes by its whole-lift
equations): `τ(x ⋆ y) = τ(x) ⋆ τ(y)`. -/
theorem transportPath_stateMul (hW : W.Laws) (snake : R.Snake) (hR : W.ReaderLaws rd)
    (hrd : ∀ a, R.OBimod laws (rd a)) (hri : ∀ a, ocomp laws (rd a) (rd a) = rd a)
    (hra : ∀ a, oadj laws (rd a) = rd a) (L : List (Fin p)) {e k : W.Atom} (hek : W.trm rd e L = some k)
    {U : List W.T} {x y : R.OMap [] (W.wword U)} (hx : W.NeutralAt k (U := []) x)
    (hy : W.NeutralAt k (U := []) y) :
    W.transportPath Ch (U := []) L (W.stateMul U x y) =
      W.stateMul U (W.transportPath Ch (U := []) L x) (W.transportPath Ch (U := []) L y) := by
  have hM := neutralMap_mulWord hW U
  have hkM : W.NeutralAt k (ocut R k.1 (ocast R (W.wword_append U U).symm rfl (W.mulWord U))) :=
    ⟨neutralMap_ocut hW k.2.1 hM, by rw [ocut_ocut laws, k.2.2.2.1]⟩
  have hxy := neutralAt_otensor hW hx hy
  have htxy := neutralAt_otensor hW (neutralAt_transportPath hCh hW snake hR hrd hri hra L hek hx)
    (neutralAt_transportPath hCh hW snake hR hrd hri hra L hek hy)
  have e1 : ocomp laws (ocut R k.1 (ocast R (W.wword_append U U).symm rfl (W.mulWord U)))
      (ocast R (W.wword_append [] []).symm (W.wword_append U U).symm (otensor laws x y)) =
      ocomp laws (ocast R (W.wword_append U U).symm rfl (W.mulWord U))
        (ocast R (W.wword_append [] []).symm (W.wword_append U U).symm (otensor laws x y)) :=
    (ocut_ocomp laws k.1 _ _).symm.trans ((ocomp_ocut_right laws k.2.1.1 _ _ hM.1.1 hM.1.2.1).symm.trans
      (congrArg (ocomp laws _) hxy.2))
  have e2 : ocomp laws (ocut R e.1 (ocast R (W.wword_append U U).symm rfl (W.mulWord U)))
      (ocast R (W.wword_append [] []).symm (W.wword_append U U).symm (otensor laws (W.transportPath Ch (U := []) L x)
        (W.transportPath Ch (U := []) L y))) =
      ocomp laws (ocast R (W.wword_append U U).symm rfl (W.mulWord U))
        (ocast R (W.wword_append [] []).symm (W.wword_append U U).symm (otensor laws (W.transportPath Ch (U := []) L x)
          (W.transportPath Ch (U := []) L y))) :=
    (ocut_ocomp laws e.1 _ _).symm.trans ((ocomp_ocut_right laws e.2.1.1 _ _ hM.1.1 hM.1.2.1).symm.trans
      (congrArg (ocomp laws _) htxy.2))
  refine (congrArg (W.transportPath Ch (U := []) L) ((stateMul_eq U x y).trans e1.symm)).trans ?_
  refine (transportPath_ocomp hCh hW snake hR hrd hri hra hek hxy hkM).trans ?_
  rw [transportPath_ocut_letterPasses hCh hW snake hR hrd hri hra hek hM (fun c => (letterPasses_mulWord hW c U).2),
    transportPath_otensor hCh hW snake hR hrd hri hra hek hx hy]
  exact e2.trans (stateMul_eq U _ _).symm

end LocalCharts

end WholeLifts

end RecordDatum

end SymPlGH.Evaluation.Odd.Record
