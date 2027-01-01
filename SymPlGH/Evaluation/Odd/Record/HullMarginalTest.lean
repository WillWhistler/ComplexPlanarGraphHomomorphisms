module

public import SymPlGH.Evaluation.Odd.Record.HullTreeForm
public import SymPlGH.Evaluation.Odd.Record.Cap.CapWindowPush

@[expose] public section

attribute [local simp] Function.swap

/-!
# The test of the marginal of a group by two physical traces

Theorem 15.20 (the coordinates are computed in polynomial time, by pairing `u u^*` with the input of the group and the
identity elsewhere), Lemmas 15.17 and 15.24.

At an atom `e`, let `v = Θ_U f` be a state of a word of pieces `U` read by its readers, `x = bend_U(v v^*)` its bent
density, and suppose that `x` has unit trace `c ≠ 0` on `e` and operator `c F F^*` in a reading at `e`, `‖F‖² = 1`,
`F` a product of homogeneous blocks (`UnitSpinorAt`). For a state `s` of the letters at some positions of `U`, neutral
at `e` and read as the density of a vector `T`, the placed state `Q = D^† s` (`placeAt`, `D` the marginal diagram cut
by `e`: `s` at the positions, the units elsewhere) has `Q^† e x = d 1_e` with `d` the field scalar of `c` times the
marginal pairing of `T` with `F`. The physical traces `Tr((act_U Q)^† e v v^*)` (`placedTrace`) and `Tr(e v v^*)`
(`densTrace`) are `d Tr(L_e)` and `c Tr(L_e)`: the bend trace of a product of two actions is the pairing of the two
states, and the trace of a bend trace is the trace. So the marginal pairing of `T` is the squared norm of `F` exactly
when the two traces agree (`margPair_eq_nsq_iff_placedTrace`). When the trace of `e v v^*` vanishes, `e v = 0` and
every placed trace vanishes (`placedTrace_eq_zero_of_densTrace`).

With the query state of a stored block at a group (`queryState`), a stored block reads the marginal of `F` at the
group exactly when it fits the pieces there, is a unit vector, and its placed trace is the trace of the density
(`isMarginalBlock_iff_placedTrace`); so the test code of the block is read from two traces (`margCode_spinorOf`). The
tree states are an instance (`margCode_treeSpinorAt`), with the unit spinors of `exists_blockForm_bentTree`.
-/

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open PlanarCounting.Statement (ExactFieldPresentation)
open Matrix Bend
open scoped Kronecker
open SymPlGH.Evaluation.Odd.Overlap (siteAdj)

namespace RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}

namespace WholeLifts

variable {W : R.WholeLifts laws} {q : ℕ} {CL : RecordCodeLegs R laws q} {X : LegGens R q}

section Test

variable {V : VerShared R laws} {proj : R.LetterProjections V.base}
  {pass : R.Passages V.base} {rd : R.PieceReaders V.base} {Ch : W.LocalCharts rd}

open HullProduct

variable (W Ch proj pass) in
/-- **The placed state** (Theorem 15.20; the input of the group and the identity elsewhere): a state `s` of the
letters at the positions `pos` of `U`, put at those positions with the units at the others by the adjoint of the
marginal diagram cut by `e`. -/
def placeAt (e : W.Atom) (U : List (Fin V.pieces)) (pos : List ℕ)
    (s : R.OMap [] (W.wword ((maskW (V.gensWith proj pass) U (maskOf U.length pos)).map Ch.ty))) :
    R.OMap [] (W.wword (U.map Ch.ty)) :=
  ocomp laws (oadj laws ((Diag.maskDR (V.gensWith proj pass) Ch.ty U (maskOf U.length pos)).phys e.1)) s

variable (W Ch) in
/-- **The trace of a placed state against a cut density** (Section 15): `Tr((act_U Q)^† e v v^*)` for
`v = Θ_U f`. -/
def placedTrace (e : W.Atom) (U : List (Fin V.pieces)) (f : R.OMap [] (U.map V.base))
    (Q : R.OMap [] (W.wword (U.map Ch.ty))) : L.K :=
  Matrix.trace (atUnit (R.regAlgebra laws) (ocomp laws (oadj laws (W.act Ch U Q))
    (ocut R e.1 (ocomp laws (ocomp laws (readerWord laws rd U) f)
      (oadj laws (ocomp laws (readerWord laws rd U) f))))))

variable (laws rd) in
/-- **The trace of a cut density** (Section 15): `Tr(e v v^*)` for `v = Θ_U f`. -/
def densTrace (e : W.Atom) (U : List (Fin V.pieces)) (f : R.OMap [] (U.map V.base)) : L.K :=
  Matrix.trace (atUnit (R.regAlgebra laws) (ocut R e.1 (ocomp laws (ocomp laws (readerWord laws rd U) f)
    (oadj laws (ocomp laws (readerWord laws rd U) f)))))

/-- The trace of a multiple of the cut identity of the empty word. -/
theorem trace_smul_ocut_oid (e : W.Atom) (d : L.K) :
    Matrix.trace (atUnit (R.regAlgebra laws) (d • ocut R e.1 (oid laws []))) =
      d * Matrix.trace (atUnit (R.regAlgebra laws) (ocut R e.1 (oid laws []))) := by
  rw [atUnit_smul, Matrix.trace_smul, smul_eq_mul]

/-- **The trace of the cut identity of the empty word at an atom is nonzero** (Section 15). -/
theorem trace_ocut_oid_ne_zero (e : W.Atom) :
    Matrix.trace (atUnit (R.regAlgebra laws) (ocut R e.1 (oid laws ([] : List (Fin R.letters))))) ≠ 0 := by
  rw [trace_atUnit_ocut_oid laws]
  exact trace_leftMul_ne_zero laws e.2.2.2.1 e.2.2.1 e.2.2.2.2.1

/-- **The trace of the product of two actions is the trace of the pairing of the states** (Section 15):
at an atom from which the path is live, for two neutral states at the atom, `Tr((act_U x)^† act_U y) = Tr(x^† y)`. -/
theorem trace_act_adj_act (hW : W.Laws) (hC : Ch.Laws) (hrb : ∀ a, R.OBimod laws (rd a)) (snake : R.Snake)
    (hb : R.StandardBends) (hri : ∀ a, ocomp laws (rd a) (rd a) = rd a)
    (hlsupp : ∀ (a : Fin V.pieces) (e : W.Atom), W.reach rd a e ≠ none → R.prod e.1 (Ch.leftSupp a) = e.1)
    (U : List (Fin V.pieces)) {e k : W.Atom} (he : W.trm rd e U = some k)
    {x y : R.OMap [] (W.wword (U.map Ch.ty))} (hx : W.NeutralAt e (U := []) x) (hy : W.NeutralAt e (U := []) y) :
    Matrix.trace (atUnit (R.regAlgebra laws) (ocomp laws (oadj laws (W.act Ch U x)) (W.act Ch U y))) =
      Matrix.trace (atUnit (R.regAlgebra laws) (ocomp laws (oadj laws x) y)) := by
  have hec : R.IsCentral e.1 := e.2.1.1
  have hax := obimod_oadj laws (obimod_act hW hC U hx.1.1)
  have hxa := obimod_oadj laws hx.1.1
  have hy' : W.act Ch U y = ocut R e.1 (W.act Ch U y) := by
    conv_lhs => rw [← hy.2]
    exact act_ocut hW hC U hec y
  have hcut : ocomp laws (oadj laws (W.act Ch U x)) (W.act Ch U y) =
      ocut R e.1 (ocomp laws (oadj laws (W.act Ch U x)) (W.act Ch U y)) := by
    conv_lhs => rw [hy']
    exact ocomp_ocut_right laws hec _ _ hax.1 hax.2.1
  have hcut' : ocomp laws (oadj laws x) y = ocut R e.1 (ocomp laws (oadj laws x) y) := by
    conv_lhs => rw [← hy.2]
    exact ocomp_ocut_right laws hec _ _ hxa.1 hxa.2.1
  rw [← trace_bendTrace laws snake hb, hcut, bendTrace_ocut laws hec,
    bendTrace_act_adj hW hC hrb snake hri hlsupp U he hx.1 hy.1, ← hcut']

variable (W Ch) in
/-- The bent density of a map from the empty word read by the readers of its word: `bend_U(v v^*)`, `v = Θ_U f`. -/
abbrev bentOf (U : List (Fin V.pieces)) (f : R.OMap [] (U.map V.base)) : R.OMap [] (W.wword (U.map Ch.ty)) :=
  W.bend Ch U (ocomp laws (ocomp laws (readerWord laws rd U) f) (oadj laws (ocomp laws (readerWord laws rd U) f)))

/-- **The action of the cut bent density of a twisted state is the cut density** (Lemma 15.17, the
product chart). -/
theorem act_ocut_bentOf (hW : W.Laws) (hC : Ch.Laws) (hRd : W.ReaderLaws rd)
    (hrb : ∀ a, R.OBimod laws (rd a)) (hri : ∀ a, ocomp laws (rd a) (rd a) = rd a)
    (hra : ∀ a, oadj laws (rd a) = rd a) (snake : R.Snake) (U : List (Fin V.pieces)) {f : R.OMap [] (U.map V.base)}
    {g : R.Perms} (hft : R.Twisted laws g (atUnit (R.regAlgebra laws) f)) (hfl : R.OLin laws f) (e : W.Atom) :
    W.act Ch U (ocut R e.1 (W.bentOf Ch U f)) =
      ocut R e.1
        (ocomp laws (ocomp laws (readerWord laws rd U) f) (oadj laws (ocomp laws (readerWord laws rd U) f))) := by
  have hv := readerMap_props hrb hri U hft hfl
  have hB := obimod_ocomp_oadj_twisted _ hv.1 hv.2.1 hv.2.2.1
  have hBr := readerWord_density (oadj_readerWord_of hrb hra U) _ hv.2.2.2
  exact act_bend_ocut hW hC hRd hrb snake U e.2.1.1 hB hBr

/-- **The trace of the cut density of a twisted state is its unit trace times the trace of the atom**
(Section 15): at an atom from which the path is live, with `u_U^† e x = c 1_e` for the bent density `x`,
`Tr(e v v^*) = c Tr(L_e)`. -/
theorem densTrace_eq (hW : W.Laws) (hC : Ch.Laws) (hRd : W.ReaderLaws rd)
    (hrb : ∀ a, R.OBimod laws (rd a)) (hri : ∀ a, ocomp laws (rd a) (rd a) = rd a)
    (hra : ∀ a, oadj laws (rd a) = rd a) (snake : R.Snake) (hb : R.StandardBends)
    (hlsupp : ∀ (a : Fin V.pieces) (e : W.Atom), W.reach rd a e ≠ none → R.prod e.1 (Ch.leftSupp a) = e.1)
    (U : List (Fin V.pieces)) {f : R.OMap [] (U.map V.base)} {g : R.Perms}
    (hft : R.Twisted laws g (atUnit (R.regAlgebra laws) f)) (hfl : R.OLin laws f)
    (hN : W.NeutralMap (U := []) (W.bentOf Ch U f)) {e e' : W.Atom} (he : W.trm rd e U = some e') {c : L.K}
    (hc : ocut R e.1 (ocomp laws (oadj laws (W.unitWord (U.map Ch.ty))) (W.bentOf Ch U f)) =
      c • ocut R e.1 (oid laws [])) :
    densTrace laws rd e U f = c * Matrix.trace (atUnit (R.regAlgebra laws) (ocut R e.1 (oid laws []))) := by
  have hec : R.IsCentral e.1 := e.2.1.1
  have hact := act_ocut_bentOf hW hC hRd hrb hri hra snake U hft hfl e
  unfold densTrace
  rw [← hact, ← trace_bendTrace laws snake hb, act_ocut hW hC U hec, bendTrace_ocut laws hec,
    bendTrace_act hW hC hrb snake hri hra hlsupp U he hN, hc, trace_smul_ocut_oid]

/-- **A cut density of trace zero vanishes, and so does every placed trace against it**
(Theorem 15.20: the trace form is
positive). -/
theorem placedTrace_eq_zero_of_densTrace (U : List (Fin V.pieces)) (f : R.OMap [] (U.map V.base)) (e : W.Atom)
    (h0 : densTrace laws rd e U f = 0) (Q : R.OMap [] (W.wword (U.map Ch.ty))) : W.placedTrace Ch e U f Q = 0 := by
  set v := ocomp laws (readerWord laws rd U) f with hv
  set E := R.leftMul e.1 ⊗ₖ (1 : Matrix (WordIdx R.letterDim (U.map V.base)) (WordIdx R.letterDim (U.map V.base)) L.K)
    with hE
  have hEE : R.adj E * E = E := by
    rw [hE, R.adj_kron_one, adj_leftMul' laws, e.2.2.1, ← Matrix.mul_kronecker_mul, Matrix.mul_one,
      leftMul_mul_leftMul laws, e.2.2.2.1]
  have hdens : atUnit (R.regAlgebra laws) (ocut R e.1 (ocomp laws v (oadj laws v))) =
      E * (atUnit (R.regAlgebra laws) v * R.adj (atUnit (R.regAlgebra laws) v)) := by
    rw [atUnit_ocut, atUnit_ocomp, atUnit_oadj]
  -- the trace of `e v v^*` is the squared norm of `e v`
  have hA0 : Matrix.trace (R.adj (E * atUnit (R.regAlgebra laws) v) * (E * atUnit (R.regAlgebra laws) v)) = 0 := by
    calc Matrix.trace (R.adj (E * atUnit (R.regAlgebra laws) v) * (E * atUnit (R.regAlgebra laws) v))
        = Matrix.trace (R.adj (atUnit (R.regAlgebra laws) v) * (R.adj E * E) * atUnit (R.regAlgebra laws) v) := by
          rw [R.adj_mul]
          simp only [Matrix.mul_assoc]
      _ = Matrix.trace (atUnit (R.regAlgebra laws) v * R.adj (atUnit (R.regAlgebra laws) v) * E) := by
          rw [hEE, Matrix.trace_mul_cycle]
      _ = densTrace laws rd e U f := by
          rw [Matrix.trace_mul_comm]
          unfold densTrace
          rw [← hv, hdens]
      _ = 0 := h0
  have hz : E * atUnit (R.regAlgebra laws) v = 0 := eq_zero_of_trace_adj_mul_self laws _ hA0
  have hd0 : atUnit (R.regAlgebra laws) (ocut R e.1 (ocomp laws v (oadj laws v))) = 0 := by
    rw [hdens, ← Matrix.mul_assoc, hz, Matrix.zero_mul]
  unfold placedTrace
  rw [← hv, atUnit_ocomp, hd0, Matrix.mul_zero, Matrix.trace_zero]

/-- The reading of a cut state whose operator is `c F F^*` is `c` times the density of `F`. -/
theorem omega_eq_of_op {sp : Fin V.pieces → ℕ} {par : Fin V.pieces → ℕ → ZMod 2} {e : W.Atom}
    (ρ : W.AtomReading Ch.ty sp par e) (M : List (Fin V.pieces)) {x : R.OMap [] (W.wword (M.map Ch.ty))} (c : ℂ)
    (F : WordIdx sp M → ℂ) (hop : ρ.op M x = c • vecMulVec F (Star.star F)) :
    ρ.omega [] M (cplx x) = c • spinorDensity (spin := sp) (parity := par) M F := by
  rw [← ρ.opCoords_op M x, hop, VerificationData.spinorDensity_eq_opCoordsOf]
  ext y u
  simp only [VerificationData.opCoordsOf, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
  ring

/-- **The pairing with a placed state by two traces** (Theorem 15.20, Lemmas 15.17 and 15.24): at an atom `e` from
which
the path `U` is live, for the bent density `x` of a twisted state with unit trace `c ≠ 0` on `e` and operator
`c F F^*`
in a reading at `e`, a diagram `D` from `U` to `M` and a neutral state `s` of `M` at `e` read as the density of `T`,
the
pairing of the density of `T` with `D` after the density of `F` is the squared norm of `F` exactly when the trace of
the placed state `D^† s` against `e v v^*` is the trace of `e v v^*`. -/
theorem pairing_eq_nsq_iff_placedTrace (hW : W.Laws) (hC : Ch.Laws) (hRd : W.ReaderLaws rd)
    (hrb : ∀ a, R.OBimod laws (rd a)) (hri : ∀ a, ocomp laws (rd a) (rd a) = rd a)
    (hra : ∀ a, oadj laws (rd a) = rd a) (snake : R.Snake) (hb : R.StandardBends)
    (hlsupp : ∀ (a : Fin V.pieces) (e : W.Atom), W.reach rd a e ≠ none → R.prod e.1 (Ch.leftSupp a) = e.1)
    {e : W.Atom} {ρ : W.AtomReading Ch.ty V.spin V.parity e} (hρ : ρ.Laws) (U : List (Fin V.pieces))
    {f : R.OMap [] (U.map V.base)} {g : R.Perms} (hft : R.Twisted laws g (atUnit (R.regAlgebra laws) f))
    (hfl : R.OLin laws f) (hN : W.NeutralMap (U := []) (W.bentOf Ch U f)) {e' : W.Atom} (he : W.trm rd e U = some e')
    {c : L.K} (hc0 : c ≠ 0)
    (hc : ocut R e.1 (ocomp laws (oadj laws (W.unitWord (U.map Ch.ty))) (W.bentOf Ch U f)) =
      c • ocut R e.1 (oid laws []))
    (F : List ℕ → ℂ) (hop : ρ.op U (ocut R e.1 (W.bentOf Ch U f)) = L.complexEmbedding c •
      vecMulVec (fun s => F (wordIdxNats s)) (Star.star fun s => F (wordIdxNats s)))
    (hF1 : nsq V.spin U F = 1) {M : List (Fin V.pieces)} (D : Diag (readingGens Ch.ty V.spin V.parity) U M)
    (T : List ℕ → ℂ) {s : R.OMap [] (W.wword (M.map Ch.ty))} (hsN : W.NeutralAt e (U := []) s)
    (hs : ρ.op M s = vecMulVec (fun w => T (wordIdxNats w)) (Star.star fun w => T (wordIdxNats w))) :
    (siteAdj (starRingEnd ℂ) (spinorDensity (spin := V.spin) (parity := V.parity) M fun w => T (wordIdxNats w)) *
        (D.omega * spinorDensity (spin := V.spin) (parity := V.parity) U fun s => F (wordIdxNats s))) () () =
        nsq V.spin U F ↔
      W.placedTrace Ch e U f (ocomp laws (oadj laws (D.phys e.1)) s) = densTrace laws rd e U f := by
  have hec : R.IsCentral e.1 := e.2.1.1
  obtain ⟨x, hx⟩ : ∃ x, x = ocut R e.1 (W.bentOf Ch U f) := ⟨_, rfl⟩
  rw [← hx] at hop
  have hxN : W.NeutralAt e (U := []) x := by
    rw [hx]
    exact ⟨neutralMap_ocut hW e.2.1 hN, ocut_ocut_atom e _⟩
  have hDN : W.NeutralAt e (D.phys e.1) := neutralAt_phys hW D
  -- the neutral maps at `e` used below
  have hDxN : W.NeutralAt e (U := []) (ocomp laws (D.phys e.1) x) :=
    ⟨neutralMap_ocomp hW hxN.1 hDN.1, (ocut_ocomp laws _ _ _).trans (congrArg (fun g => ocomp laws g x) hDN.2)⟩
  have hsaN : W.NeutralAt e (U' := []) (oadj laws s) :=
    ⟨neutralMap_oadj hW hsN.1, (congrArg (fun z => ocut R z (oadj laws s)) e.2.2.1.symm).trans
      ((oadj_ocut laws hec s hsN.1.1.2.1).symm.trans (congrArg (oadj laws) hsN.2))⟩
  have hclN : W.NeutralAt e (U := []) (U' := []) (ocomp laws (oadj laws s) (ocomp laws (D.phys e.1) x)) :=
    ⟨neutralMap_ocomp hW hDxN.1 hsaN.1,
      (ocut_ocomp laws _ _ _).trans (congrArg (fun g => ocomp laws g (ocomp laws (D.phys e.1) x)) hsaN.2)⟩
  have hDa : oadj laws (oadj laws (D.phys e.1)) = D.phys e.1 := oadj_oadj laws _ hDN.1.1.1
  have hQ : ocomp laws (oadj laws (ocomp laws (oadj laws (D.phys e.1)) s)) x =
      ocomp laws (oadj laws s) (ocomp laws (D.phys e.1) x) := by
    rw [oadj_ocomp, hDa, ocomp_assoc]
  have hDaN : W.NeutralAt e (oadj laws (D.phys e.1)) :=
    ⟨neutralMap_oadj hW hDN.1, (congrArg (fun z => ocut R z (oadj laws (D.phys e.1))) e.2.2.1.symm).trans
      ((oadj_ocut laws hec (D.phys e.1) hDN.1.1.2.1).symm.trans (congrArg (oadj laws) hDN.2))⟩
  have hQN : W.NeutralAt e (U := []) (ocomp laws (oadj laws (D.phys e.1)) s) :=
    ⟨neutralMap_ocomp hW hsN.1 hDaN.1, (ocut_ocomp laws _ _ _).trans (congrArg (fun g => ocomp laws g s) hDaN.2)⟩
  -- the closed scalar
  obtain ⟨d, hd⟩ := exists_eq_smul_ocut_oid hW hρ hclN
  -- its reading is `c` times the pairing
  have hωx : ρ.omega [] U (cplx x) = L.complexEmbedding c •
      spinorDensity (spin := V.spin) (parity := V.parity) U (fun s => F (wordIdxNats s)) :=
    omega_eq_of_op ρ U _ _ hop
  have hωs : ρ.omega [] M (cplx s) =
      spinorDensity (spin := V.spin) (parity := V.parity) M (fun w => T (wordIdxNats w)) := by
    have h := omega_eq_of_op ρ M 1 _ (by rw [one_smul]; exact hs)
    rwa [one_smul] at h
  obtain ⟨o, ho⟩ : ∃ o : R.OMap (W.wword (([] : List (Fin V.pieces)).map Ch.ty))
      (W.wword (([] : List (Fin V.pieces)).map Ch.ty)), o = ocut R e.1 (oid laws []) := ⟨_, rfl⟩
  have ho1 : ρ.omega [] [] (cplx o) = 1 := by
    rw [ho]
    exact hρ.omega_id []
  obtain ⟨g', hg'⟩ : ∃ g' : R.OMap (W.wword (([] : List (Fin V.pieces)).map Ch.ty))
      (W.wword (([] : List (Fin V.pieces)).map Ch.ty)),
      g' = ocomp laws (oadj laws s) (ocomp laws (D.phys e.1) x) := ⟨_, rfl⟩
  have hread : L.complexEmbedding d = L.complexEmbedding c *
      (siteAdj (starRingEnd ℂ) (spinorDensity (spin := V.spin) (parity := V.parity) M fun w => T (wordIdxNats w)) *
        (D.omega * spinorDensity (spin := V.spin) (parity := V.parity) U fun s => F (wordIdxNats s))) () () := by
    have h1 : ρ.omega [] [] (cplx g') =
        siteAdj (starRingEnd ℂ) (ρ.omega [] M (cplx s)) * (D.omega * ρ.omega [] U (cplx x)) := by
      rw [hg']
      exact (hρ.omega_comp (U := []) (V := M) (X := []) _ _ hDxN hsaN).trans
        (congrArg₂ (· * ·) (hρ.omega_adj (U := []) (V := M) s hsN)
          ((hρ.omega_comp (U := []) (V := U) (X := M) _ _ hxN hDN).trans
            (congrArg (· * ρ.omega [] U (cplx x)) (AtomReading.omega_phys hW hρ D))))
    have h2 : ρ.omega [] [] (cplx g') = L.complexEmbedding d • (1 : SymPlGH.Evaluation.Odd.Overlap.SiteMatrix ℂ
        (pieceSites V.spin V.parity) [] []) := by
      have hdo : g' = d • o := by
        rw [hg', ho]
        exact hd
      rw [hdo, cplx_smul, map_smul, ho1]
    have h3 := congrFun (congrFun (h2.symm.trans h1) ()) ()
    rw [hωs, hωx, Matrix.mul_smul, Matrix.mul_smul, Matrix.smul_apply, Matrix.smul_apply, Matrix.one_apply_eq,
      smul_eq_mul, smul_eq_mul, mul_one] at h3
    exact h3
  -- the two traces
  have hact : W.act Ch U x = ocut R e.1 (ocomp laws (ocomp laws (readerWord laws rd U) f)
      (oadj laws (ocomp laws (readerWord laws rd U) f))) := by
    rw [hx]
    exact act_ocut_bentOf hW hC hRd hrb hri hra snake U hft hfl e
  have hPT : W.placedTrace Ch e U f (ocomp laws (oadj laws (D.phys e.1)) s) =
      d * Matrix.trace (atUnit (R.regAlgebra laws) (ocut R e.1 (oid laws []))) := by
    unfold placedTrace
    exact (congrArg (fun y => Matrix.trace (atUnit (R.regAlgebra laws) (ocomp laws (oadj laws (W.act Ch U
      (ocomp laws (oadj laws (D.phys e.1)) s))) y))) hact.symm).trans
      ((trace_act_adj_act hW hC hrb snake hb hri hlsupp U he hQN hxN).trans
        ((congrArg (fun g => Matrix.trace (atUnit (R.regAlgebra laws) g)) (hQ.trans hd)).trans
          (trace_smul_ocut_oid e d)))
  have hDT := densTrace_eq hW hC hRd hrb hri hra snake hb hlsupp U hft hfl hN he hc
  rw [hPT, hDT, hF1]
  have hcι : L.complexEmbedding c ≠ 0 := (map_ne_zero _).mpr hc0
  constructor
  · intro hm
    rw [hm, mul_one] at hread
    rw [L.complexEmbedding.injective hread]
  · intro h
    have hdc : d = c := mul_right_cancel₀ (trace_ocut_oid_ne_zero e) h
    rw [hdc] at hread
    exact mul_left_cancel₀ hcι (hread.symm.trans (mul_one _).symm)

/-- **The marginal pairing by two traces** (Theorem 15.20, Lemmas 15.17 and 15.24): at an atom `e` from which the path
`U` is live, for the bent density `x` of a twisted state with unit trace `c ≠ 0` on `e` and operator `c F F^*` in a
reading at `e`, and a neutral state `s` at `e` of the letters at the positions `pos` read as the density of `T`, the
marginal pairing of `T` with `F` is the squared norm of `F` exactly when the trace of the placed state of `s` against
`e v v^*` is the trace of `e v v^*`. -/
theorem margPair_eq_nsq_iff_placedTrace (hW : W.Laws) (hC : Ch.Laws) (hRd : W.ReaderLaws rd)
    (hrb : ∀ a, R.OBimod laws (rd a)) (hri : ∀ a, ocomp laws (rd a) (rd a) = rd a)
    (hra : ∀ a, oadj laws (rd a) = rd a) (snake : R.Snake) (hb : R.StandardBends)
    (hlsupp : ∀ (a : Fin V.pieces) (e : W.Atom), W.reach rd a e ≠ none → R.prod e.1 (Ch.leftSupp a) = e.1)
    {P : Fin V.pieces → ℕ → ZMod 2} {e : W.Atom} {ρ : W.AtomReading Ch.ty V.spin P e} (hρ : ρ.Laws)
    (hP : P = V.parity) (U : List (Fin V.pieces)) {f : R.OMap [] (U.map V.base)} {g : R.Perms}
    (hft : R.Twisted laws g (atUnit (R.regAlgebra laws) f)) (hfl : R.OLin laws f)
    (hN : W.NeutralMap (U := []) (W.bentOf Ch U f)) {e' : W.Atom} (he : W.trm rd e U = some e') {c : L.K}
    (hc0 : c ≠ 0)
    (hc : ocut R e.1 (ocomp laws (oadj laws (W.unitWord (U.map Ch.ty))) (W.bentOf Ch U f)) =
      c • ocut R e.1 (oid laws []))
    (F : List ℕ → ℂ) (hop : ρ.op U (ocut R e.1 (W.bentOf Ch U f)) = L.complexEmbedding c •
      vecMulVec (fun s => F (wordIdxNats s)) (Star.star fun s => F (wordIdxNats s)))
    (hF1 : nsq V.spin U F = 1) (pos : List ℕ) (T : List ℕ → ℂ)
    {s : R.OMap [] (W.wword ((maskW (V.gensWith proj pass) U (maskOf U.length pos)).map Ch.ty))}
    (hsN : W.NeutralAt e (U := []) s)
    (hs : ρ.op _ s = vecMulVec (fun w => T (wordIdxNats w)) (Star.star fun w => T (wordIdxNats w))) :
    V.margPair proj pass U pos T F = nsq V.spin U F ↔
      W.placedTrace Ch e U f (W.placeAt proj pass Ch e U pos s) = densTrace laws rd e U f := by
  subst hP
  have h := pairing_eq_nsq_iff_placedTrace hW hC hRd hrb hri hra snake hb hlsupp hρ U hft hfl hN he hc0 hc F hop hF1
    (Diag.maskDR (V.gensWith proj pass) Ch.ty U (maskOf U.length pos)) T hsN hs
  have hm : V.margPair proj pass U pos T F = (siteAdj (starRingEnd ℂ) (spinorDensity (spin := V.spin) (parity :=
      V.parity)
      (maskW (V.gensWith proj pass) U (maskOf U.length pos)) fun w => T (wordIdxNats w)) *
      ((Diag.maskDR (V.gensWith proj pass) Ch.ty U (maskOf U.length pos)).omega *
        spinorDensity (spin := V.spin) (parity := V.parity) U fun s => F (wordIdxNats s))) () () := by
    unfold VerShared.margPair
    exact congrArg (fun A => (siteAdj (starRingEnd ℂ) (spinorDensity (spin := V.spin) (parity := V.parity)
      (maskW (V.gensWith proj pass) U (maskOf U.length pos)) fun w => T (wordIdxNats w)) *
      (A * spinorDensity (spin := V.spin) (parity := V.parity) U fun s => F (wordIdxNats s))) () ())
      (omega_maskDR (V.gensWith proj pass) Ch.ty U (maskOf U.length pos)).symm
  rw [hm]
  exact h

/-! ### The unit spinor of a state with a block form, and the query states of the stored blocks -/

variable (W Ch) in
/-- **A unit spinor of the bent density of a state at an atom** (Section 15): the unit trace `c ≠ 0` on `e`, the
operator `c F F^*` in the reading `ρ` at `e`, and `F` the product of homogeneous blocks at the groups `ps` with
`‖F‖² = 1`. -/
def UnitSpinorAt {P : Fin V.pieces → ℕ → ZMod 2} {e : W.Atom} (ρ : W.AtomReading Ch.ty V.spin P e)
    (U : List (Fin V.pieces)) (f : R.OMap [] (U.map V.base)) (ps : List (List ℕ)) (F : List ℕ → ℂ) : Prop :=
  ∃ c : L.K, c ≠ 0 ∧
    ocut R e.1 (ocomp laws (oadj laws (W.unitWord (U.map Ch.ty))) (W.bentOf Ch U f)) = c • ocut R e.1 (oid laws []) ∧
    ρ.op U (ocut R e.1 (W.bentOf Ch U f)) = L.complexEmbedding c •
      vecMulVec (fun s => F (wordIdxNats s)) (Star.star fun s => F (wordIdxNats s)) ∧
    nsq V.spin U F = 1 ∧
    ∃ bl : List ((List ℕ → ℂ) × List ℕ), bl.map Prod.snd = ps ∧
      (∀ B ∈ bl, HomogAt V.spin V.parity U B.2 B.1) ∧ F = blkProd (wordProfile V.parity U) bl

open Classical in
variable (W Ch) in
/-- **The unit spinor of a state at an atom** (Section 15): a unit spinor of its bent density with blocks at the
groups `ps` when one exists, else `0`. -/
def spinorOf {P : Fin V.pieces → ℕ → ZMod 2} {e : W.Atom} (ρ : W.AtomReading Ch.ty V.spin P e)
    (U : List (Fin V.pieces)) (f : R.OMap [] (U.map V.base)) (ps : List (List ℕ)) : List ℕ → ℂ :=
  if h : ∃ F, W.UnitSpinorAt Ch ρ U f ps F then Classical.choose h else 0

/-- **The chosen spinor is a unit spinor when one exists.** -/
theorem unitSpinorAt_spinorOf {P : Fin V.pieces → ℕ → ZMod 2} {e : W.Atom} (ρ : W.AtomReading Ch.ty V.spin P e)
    (U : List (Fin V.pieces)) (f : R.OMap [] (U.map V.base)) (ps : List (List ℕ))
    (h : ∃ F, W.UnitSpinorAt Ch ρ U f ps F) : W.UnitSpinorAt Ch ρ U f ps (W.spinorOf Ch ρ U f ps) := by
  unfold spinorOf
  rw [dite_eq_left h]
  exact Classical.choose_spec h

/-- **The chosen spinor is `0` when no unit spinor exists.** -/
theorem spinorOf_eq_zero {P : Fin V.pieces → ℕ → ZMod 2} {e : W.Atom} (ρ : W.AtomReading Ch.ty V.spin P e)
    (U : List (Fin V.pieces)) (f : R.OMap [] (U.map V.base)) (ps : List (List ℕ))
    (h : ¬ ∃ F, W.UnitSpinorAt Ch ρ U f ps F) : W.spinorOf Ch ρ U f ps = 0 := by
  unfold spinorOf
  rw [dite_eq_right h]

open Classical in
variable (W Ch) in
/-- **A realizing state of a stored block at an atom** (Section 15): a neutral state at `e` of the word `M` read as the
density of the block, when one exists, else `0`. -/
def realizer {P : Fin V.pieces → ℕ → ZMod 2} {e : W.Atom} (ρ : W.AtomReading Ch.ty V.spin P e)
    (M : List (Fin V.pieces)) (b : Fin V.blockCount) : R.OMap [] (W.wword (M.map Ch.ty)) :=
  if h : ∃ s : R.OMap [] (W.wword (M.map Ch.ty)), W.NeutralAt e (U := []) s ∧
      ρ.op M s = vecMulVec (fun w => V.blockCoeff b (wordIdxNats w)) (Star.star fun w => V.blockCoeff b (wordIdxNats w))
  then Classical.choose h else 0

/-- When a neutral state at the atom reads to the rank-one projection of the block coefficients, the realizer is such
a state. -/
theorem realizer_spec {P : Fin V.pieces → ℕ → ZMod 2} {e : W.Atom} (ρ : W.AtomReading Ch.ty V.spin P e)
    (M : List (Fin V.pieces)) (b : Fin V.blockCount)
    (h : ∃ s : R.OMap [] (W.wword (M.map Ch.ty)), W.NeutralAt e (U := []) s ∧
      ρ.op M s =
        vecMulVec (fun w => V.blockCoeff b (wordIdxNats w)) (Star.star fun w => V.blockCoeff b (wordIdxNats w))) :
    W.NeutralAt e (U := []) (W.realizer Ch ρ M b) ∧ ρ.op M (W.realizer Ch ρ M b) =
      vecMulVec (fun w => V.blockCoeff b (wordIdxNats w)) (Star.star fun w => V.blockCoeff b (wordIdxNats w)) := by
  unfold realizer
  rw [dite_eq_left h]
  exact Classical.choose_spec h

/-- When no neutral state at the atom reads to the rank-one projection of the block coefficients, the realizer is
zero. -/
theorem realizer_eq_zero {P : Fin V.pieces → ℕ → ZMod 2} {e : W.Atom} (ρ : W.AtomReading Ch.ty V.spin P e)
    (M : List (Fin V.pieces)) (b : Fin V.blockCount)
    (h : ¬ ∃ s : R.OMap [] (W.wword (M.map Ch.ty)), W.NeutralAt e (U := []) s ∧
      ρ.op M s =
        vecMulVec (fun w => V.blockCoeff b (wordIdxNats w)) (Star.star fun w => V.blockCoeff b (wordIdxNats w))) :
    W.realizer Ch ρ M b = 0 := by
  unfold realizer
  rw [dite_eq_right h]

variable (W Ch proj pass) in
/-- **The query state of a stored block at some positions** (Theorem 15.20; `u u^*` is paired with the input of the
group and the identity elsewhere): the realizing state of the block on the letters at the positions, placed there. -/
def queryState {P : Fin V.pieces → ℕ → ZMod 2} {e : W.Atom} (ρ : W.AtomReading Ch.ty V.spin P e)
    (U : List (Fin V.pieces)) (pos : List ℕ) (b : Fin V.blockCount) : R.OMap [] (W.wword (U.map Ch.ty)) :=
  W.placeAt proj pass Ch e U pos (W.realizer Ch ρ (maskW (V.gensWith proj pass) U (maskOf U.length pos)) b)

/-- The placed trace of the zero state vanishes. -/
theorem placedTrace_zero (e : W.Atom) (U : List (Fin V.pieces))
    (f : R.OMap [] (U.map V.base)) : W.placedTrace Ch e U f 0 = 0 := by
  have h0 : W.act Ch U (0 : R.OMap [] (W.wword (U.map Ch.ty))) = 0 := by
    have h := act_smul Ch U (0 : L.K) (0 : R.OMap [] (W.wword (U.map Ch.ty)))
    rwa [zero_smul, zero_smul] at h
  unfold placedTrace
  rw [h0, oadj_zero, ocomp_zero_left]
  simp [atUnit, Matrix.trace]

/-- **The readers of a word vanish on an atom from which its path fails** (Lemma 15.17). -/
theorem ocut_readerWord_eq_zero (hreach : ∀ (a : Fin V.pieces) (e : W.Atom), ocut R e.1 (rd a) ≠ 0 →
    W.reach rd a e ≠ none) :
    ∀ (U : List (Fin V.pieces)) (e : W.Atom), W.trm rd e U = none → ocut R e.1 (readerWord laws rd U) = 0
  | [], e, h => by simp [trm_nil] at h
  | a :: U, e, h => by
    have hec : R.IsCentral e.1 := e.2.1.1
    show ocut R e.1 (otensor laws (rd a) (readerWord laws rd U)) = 0
    rw [trm_cons] at h
    cases hr : W.reach rd a e with
    | none =>
      have h0 : ocut R e.1 (rd a) = 0 := by
        by_contra h0
        exact hreach a e h0 hr
      rw [← otensor_ocut_left laws hec, h0, otensor_zero_left]
    | some k =>
      rw [hr, Option.bind_some] at h
      rw [← otensor_ocut_left laws hec, (W.reach_some hr).2,
        otensor_rcut_left laws k.2.1.1 _ _ (leftLinear_readerWord rd U), ocut_readerWord_eq_zero hreach U k h,
        otensor_zero_right]

/-- **The trace of a cut density vanishes on an atom from which the path fails.** -/
theorem densTrace_eq_zero_of_trm (hreach : ∀ (a : Fin V.pieces) (e : W.Atom), ocut R e.1 (rd a) ≠ 0 →
    W.reach rd a e ≠ none) (U : List (Fin V.pieces)) (f : R.OMap [] (U.map V.base)) (e : W.Atom)
    (h : W.trm rd e U = none) : densTrace laws rd e U f = 0 := by
  have h0 : ocut R e.1 (ocomp laws (ocomp laws (readerWord laws rd U) f)
      (oadj laws (ocomp laws (readerWord laws rd U) f))) = 0 := by
    rw [ocut_ocomp, ocut_ocomp, ocut_readerWord_eq_zero hreach U e h, ocomp_zero_left, ocomp_zero_left]
  unfold densTrace
  rw [h0]
  simp [atUnit, Matrix.trace]

/-- The marginal pairing with the zero spinor is its squared norm. -/
theorem margPair_zero (U : List (Fin V.pieces)) (pos : List ℕ) (T : List ℕ → ℂ) :
    V.margPair proj pass U pos T (0 : List ℕ → ℂ) = nsq V.spin U (0 : List ℕ → ℂ) := by
  have h1 : spinorDensity (spin := V.spin) (parity := V.parity) U (fun s => (0 : List ℕ → ℂ) (wordIdxNats s)) = 0 := by
    rw [VerificationData.spinorDensity_eq_opCoordsOf]
    ext y u
    simp [VerificationData.opCoordsOf, Matrix.vecMulVec_apply]
  unfold VerShared.margPair nsq
  rw [h1]
  simp

/-- **A state with nonzero unit trace on an atom is live from it** (Lemma 15.17): on an atom from which the path fails
the readers vanish, so the bent density and its unit trace vanish there. -/
theorem exists_trm_of_unitTrace (hW : W.Laws) (hC : Ch.Laws)
    (hreach : ∀ (a : Fin V.pieces) (e : W.Atom), ocut R e.1 (rd a) ≠ 0 → W.reach rd a e ≠ none)
    (U : List (Fin V.pieces)) (f : R.OMap [] (U.map V.base)) {e : W.Atom} {c : L.K} (hc0 : c ≠ 0)
    (hc : ocut R e.1 (ocomp laws (oadj laws (W.unitWord (U.map Ch.ty))) (W.bentOf Ch U f)) =
      c • ocut R e.1 (oid laws [])) : ∃ e', W.trm rd e U = some e' := by
  cases htr : W.trm rd e U with
  | some e' => exact ⟨e', rfl⟩
  | none =>
    exfalso
    apply hc0
    have hv0 : ocut R e.1 (ocomp laws (readerWord laws rd U) f) = 0 := by
      rw [ocut_ocomp, ocut_readerWord_eq_zero hreach U e htr, ocomp_zero_left]
    exact scalar_eq_zero_of_ocut hW (ocut_bend_density_eq_zero hW hC U hv0) hc

/-- **A unit spinor makes the trace of the cut density nonzero** (Section 15). -/
theorem densTrace_ne_zero_of_unitSpinorAt (hW : W.Laws) (hC : Ch.Laws)
    (hRd : W.ReaderLaws rd) (hrb : ∀ a, R.OBimod laws (rd a)) (hri : ∀ a, ocomp laws (rd a) (rd a) = rd a)
    (hra : ∀ a, oadj laws (rd a) = rd a) (snake : R.Snake) (hb : R.StandardBends)
    (hlsupp : ∀ (a : Fin V.pieces) (e : W.Atom), W.reach rd a e ≠ none → R.prod e.1 (Ch.leftSupp a) = e.1)
    (hreach : ∀ (a : Fin V.pieces) (e : W.Atom), ocut R e.1 (rd a) ≠ 0 → W.reach rd a e ≠ none)
    (U : List (Fin V.pieces)) {f : R.OMap [] (U.map V.base)} {g : R.Perms}
    (hft : R.Twisted laws g (atUnit (R.regAlgebra laws) f)) (hfl : R.OLin laws f)
    (hN : W.NeutralMap (U := []) (W.bentOf Ch U f)) (ps : List (List ℕ)) {P : Fin V.pieces → ℕ → ZMod 2}
    {e : W.Atom} (ρ : W.AtomReading Ch.ty V.spin P e) {F : List ℕ → ℂ} (hF : W.UnitSpinorAt Ch ρ U f ps F) :
    densTrace laws rd e U f ≠ 0 := by
  obtain ⟨c, hc0, hc, -⟩ := hF
  obtain ⟨e', he⟩ := exists_trm_of_unitTrace hW hC hreach U f hc0 hc
  rw [densTrace_eq hW hC hRd hrb hri hra snake hb hlsupp U hft hfl hN he hc]
  exact mul_ne_zero hc0 (trace_ocut_oid_ne_zero e)

/-- **A stored block reading the marginal of a group is realized at the atom** (Theorem 15.20, the Cauchy–Schwarz case):
the normalized marginal state of the group at `e` is read as the density of the block. -/
theorem exists_realizer_of_margPair (hA : W.CarriesActual CL X Ch) (hW : W.Laws) {P : Fin V.pieces → ℕ → ZMod 2}
    {e : W.Atom} {ρ : W.AtomReading Ch.ty V.spin P e} (hρ : ρ.Laws) (hP : P = V.parity) (U : List (Fin V.pieces))
    {f : R.OMap [] (U.map V.base)} {ps : List (List ℕ)} (hB : Built U.length ps)
    (hact : ocut R e.1 (W.bentOf Ch U f) ∈ W.actDiag CL X e.1 [] (U.map Ch.ty)) {F : List ℕ → ℂ}
    (hF : W.UnitSpinorAt Ch ρ U f ps F) {pos : List ℕ} (hpos : pos ∈ ps) (b : Fin V.blockCount)
    (hfit : pos.map (fun q => U[q]?) = (V.blockSites b).map some)
    (hunit : nsq V.spin (V.blockSites b) (V.blockCoeff b) = 1)
    (hm : V.margPair proj pass U pos (V.blockCoeff b) F = nsq V.spin U F) :
    ∃ s : R.OMap [] (W.wword ((maskW (V.gensWith proj pass) U (maskOf U.length pos)).map Ch.ty)),
      W.NeutralAt e (U := []) s ∧ ρ.op _ s = vecMulVec (fun w => V.blockCoeff b (wordIdxNats w))
        (Star.star fun w => V.blockCoeff b (wordIdxNats w)) := by
  subst hP
  obtain ⟨c, hc0, -, hop, hn1, bl, hbl, hhom, rfl⟩ := hF
  obtain ⟨B, hBmem, hB2⟩ : ∃ B ∈ bl, B.2 = pos := by
    rw [← hbl] at hpos
    obtain ⟨B, hB, h⟩ := List.mem_map.mp hpos
    exact ⟨B, hB, h⟩
  subst hB2
  obtain ⟨y, hy, hmarg⟩ := exists_normProj_marginal hA hW hρ rfl U hB hact hc0 _ hop hn1 bl hbl hhom
    (fun _ => rfl) hBmem
  -- the letters at the positions are the sites of the block
  have hM : maskW (V.gensWith proj pass) U (maskOf U.length B.2) = V.blockSites b := by
    rw [← hbl] at hB
    have hmem : B.2 ∈ bl.map Prod.snd := List.mem_map_of_mem hBmem
    exact (maskW_maskOf (V.gensWith proj pass) U _ (hB.sorted _ hmem) (hB.lt _ hmem)).trans
      (V.lettersAt_eq_of_fit proj pass U _ _ hfit)
  have hβ1 : nsq V.spin (maskW (V.gensWith proj pass) U (maskOf U.length B.2)) (V.blockCoeff b) = 1 := by
    rw [hM]
    exact hunit
  -- the stored column of the marginal state
  obtain ⟨hopy, -, hcol1⟩ := op_normProj hW hρ hy
  have hg : ∀ w, spinorFun (W.storedCol Ch ρ _ y) (wordIdxNats w) = W.storedCol Ch ρ _ y w :=
    spinorFun_wordIdxNats _
  have hdens : spinorDensity (spin := V.spin) (parity := V.parity)
      (maskW (V.gensWith proj pass) U (maskOf U.length B.2)) (W.storedCol Ch ρ _ y) =
      spinorDensity (spin := V.spin) (parity := V.parity) (maskW (V.gensWith proj pass) U (maskOf U.length B.2))
        (fun w => spinorFun (W.storedCol Ch ρ _ y) (wordIdxNats w)) := by
    congr 1
    funext w
    rw [hg]
  have hng : nsq V.spin (maskW (V.gensWith proj pass) U (maskOf U.length B.2))
      (spinorFun (W.storedCol Ch ρ _ y)) = 1 := by
    unfold nsq
    rw [← hcol1]
    exact Finset.sum_congr rfl fun w _ => by rw [hg]
  -- the pairing of the block with the stored column is one
  have hpair : (siteAdj (starRingEnd ℂ) (spinorDensity (spin := V.spin) (parity := V.parity)
      (maskW (V.gensWith proj pass) U (maskOf U.length B.2)) fun w => V.blockCoeff b (wordIdxNats w)) *
      spinorDensity (spin := V.spin) (parity := V.parity) (maskW (V.gensWith proj pass) U (maskOf U.length B.2))
        fun w => spinorFun (W.storedCol Ch ρ _ y) (wordIdxNats w)) () () = 1 := by
    have h := hm
    unfold VerShared.margPair at h
    rw [hmarg, hn1, one_smul, hdens] at h
    exact h
  have hov := (pairing_spinorDensity (G := V.gensWith proj pass)
    (maskW (V.gensWith proj pass) U (maskOf U.length B.2)) (V.blockCoeff b)
    (spinorFun (W.storedCol Ch ρ _ y))).symm.trans (hpair.trans hng.symm)
  have hκ := eq_mul_of_overlap (G := V.gensWith proj pass) (V.blockCoeff b) (spinorFun (W.storedCol Ch ρ _ y)) hβ1 hov
  set κ := ∑ w : WordIdx V.spin (maskW (V.gensWith proj pass) U (maskOf U.length B.2)),
    Star.star (V.blockCoeff b (wordIdxNats w)) * spinorFun (W.storedCol Ch ρ _ y) (wordIdxNats w) with hκdef
  have hκκ : κ * Star.star κ = 1 := hov.trans hng
  refine ⟨y, NormProj.neutralAt hy, hopy.trans ?_⟩
  ext i j
  simp only [Matrix.vecMulVec_apply, Pi.star_apply]
  rw [← hg i, ← hg j, hκ i, hκ j, star_mul']
  calc κ * V.blockCoeff b (wordIdxNats i) * (Star.star κ * Star.star (V.blockCoeff b (wordIdxNats j)))
      = (κ * Star.star κ) * (V.blockCoeff b (wordIdxNats i) * Star.star (V.blockCoeff b (wordIdxNats j))) := by ring
    _ = V.blockCoeff b (wordIdxNats i) * Star.star (V.blockCoeff b (wordIdxNats j)) := by rw [hκκ, one_mul]

/-- **A stored block reads the marginal of a group exactly when its query trace is the trace of the density**
(Section 15): at the atom `e` of the reading, for a twisted state whose cut density has a unit spinor with
blocks at the groups `ps` when its trace is nonzero, the stored block `b` reads the marginal at a group `pos` of the
chosen spinor exactly when it fits the pieces there, is a unit vector and the trace of its query state against
`e v v^*` is the trace of `e v v^*`. -/
theorem isMarginalBlock_iff_placedTrace (hA : W.CarriesActual CL X Ch) (hW : W.Laws) (hC : Ch.Laws)
    (hRd : W.ReaderLaws rd)
    (hrb : ∀ a, R.OBimod laws (rd a)) (hri : ∀ a, ocomp laws (rd a) (rd a) = rd a)
    (hra : ∀ a, oadj laws (rd a) = rd a) (snake : R.Snake) (hb : R.StandardBends)
    (hlsupp : ∀ (a : Fin V.pieces) (e : W.Atom), W.reach rd a e ≠ none → R.prod e.1 (Ch.leftSupp a) = e.1)
    (hreach : ∀ (a : Fin V.pieces) (e : W.Atom), ocut R e.1 (rd a) ≠ 0 → W.reach rd a e ≠ none)
    {P : Fin V.pieces → ℕ → ZMod 2} {e : W.Atom} {ρ : W.AtomReading Ch.ty V.spin P e} (hρ : ρ.Laws)
    (hP : P = V.parity) (U : List (Fin V.pieces)) {f : R.OMap [] (U.map V.base)} {g : R.Perms}
    (hft : R.Twisted laws g (atUnit (R.regAlgebra laws) f)) (hfl : R.OLin laws f)
    (hN : W.NeutralMap (U := []) (W.bentOf Ch U f))
    (hact : ocut R e.1 (W.bentOf Ch U f) ∈ W.actDiag CL X e.1 [] (U.map Ch.ty)) {ps : List (List ℕ)}
    (hB : Built U.length ps) (hex : densTrace laws rd e U f ≠ 0 → ∃ F, W.UnitSpinorAt Ch ρ U f ps F)
    {pos : List ℕ} (hpos : pos ∈ ps) (b : Fin V.blockCount) :
    V.IsMarginalBlock proj pass U pos (W.spinorOf Ch ρ U f ps) b ↔
      pos.map (fun q => U[q]?) = (V.blockSites b).map some ∧ nsq V.spin (V.blockSites b) (V.blockCoeff b) = 1 ∧
        W.placedTrace Ch e U f (W.queryState proj pass Ch ρ U pos b) = densTrace laws rd e U f := by
  have pair_iff : pos.map (fun q => U[q]?) = (V.blockSites b).map some →
      nsq V.spin (V.blockSites b) (V.blockCoeff b) = 1 →
      (V.margPair proj pass U pos (V.blockCoeff b) (W.spinorOf Ch ρ U f ps) = nsq V.spin U (W.spinorOf Ch ρ U f ps) ↔
        W.placedTrace Ch e U f (W.queryState proj pass Ch ρ U pos b) = densTrace laws rd e U f) := by
    intro hfit hunit
    by_cases hD0 : densTrace laws rd e U f = 0
    · have hF0 : W.spinorOf Ch ρ U f ps = 0 :=
        spinorOf_eq_zero ρ U f ps fun ⟨F, hF⟩ =>
          densTrace_ne_zero_of_unitSpinorAt hW hC hRd hrb hri hra snake hb hlsupp hreach U hft hfl hN ps ρ hF hD0
      rw [hF0, placedTrace_eq_zero_of_densTrace U _ e hD0, hD0]
      exact ⟨fun _ => rfl, fun _ => margPair_zero U _ _⟩
    · have hF := unitSpinorAt_spinorOf ρ U f ps (hex hD0)
      have hF' := hF
      obtain ⟨c, hc0, hc, hop, hn1, -⟩ := hF'
      obtain ⟨e', he⟩ := exists_trm_of_unitTrace hW hC hreach U f hc0 hc
      by_cases hreal : ∃ s : R.OMap [] (W.wword ((maskW (V.gensWith proj pass) U (maskOf U.length pos)).map Ch.ty)),
          W.NeutralAt e (U := []) s ∧ ρ.op _ s = vecMulVec (fun w => V.blockCoeff b (wordIdxNats w))
            (Star.star fun w => V.blockCoeff b (wordIdxNats w))
      · have hR := realizer_spec ρ _ b hreal
        exact margPair_eq_nsq_iff_placedTrace hW hC hRd hrb hri hra snake hb hlsupp hρ hP U hft hfl hN he hc0 hc
          _ hop hn1 _ (V.blockCoeff b) hR.1 hR.2
      · have hq : W.queryState proj pass Ch ρ U pos b = 0 := by
          unfold queryState placeAt
          rw [realizer_eq_zero ρ _ b hreal, ocomp_zero_right]
        rw [hq, placedTrace_zero]
        constructor
        · intro hm
          exact absurd (exists_realizer_of_margPair hA hW hρ hP U hB hact hF hpos b hfit hunit hm) hreal
        · intro h0
          exact absurd h0.symm hD0
  constructor
  · rintro ⟨hfit, hunit, hm⟩
    exact ⟨hfit, hunit, (pair_iff hfit hunit).1 hm⟩
  · rintro ⟨hfit, hunit, hPT⟩
    exact ⟨hfit, hunit, (pair_iff hfit hunit).2 hPT⟩

open Classical in
/-- **The test code of a stored block at a group by two traces** (Section 15): under the hypotheses of
`isMarginalBlock_iff_placedTrace`, the test code of `b` at the group `pos` against the chosen spinor is `2` when `b`
fits the pieces there, is a unit vector and its query trace is the trace of the density; `1` when it only fits; `0`
otherwise. -/
theorem margCode_spinorOf (hA : W.CarriesActual CL X Ch) (hW : W.Laws) (hC : Ch.Laws) (hRd : W.ReaderLaws rd)
    (hrb : ∀ a, R.OBimod laws (rd a)) (hri : ∀ a, ocomp laws (rd a) (rd a) = rd a)
    (hra : ∀ a, oadj laws (rd a) = rd a) (snake : R.Snake) (hb : R.StandardBends)
    (hlsupp : ∀ (a : Fin V.pieces) (e : W.Atom), W.reach rd a e ≠ none → R.prod e.1 (Ch.leftSupp a) = e.1)
    (hreach : ∀ (a : Fin V.pieces) (e : W.Atom), ocut R e.1 (rd a) ≠ 0 → W.reach rd a e ≠ none)
    {P : Fin V.pieces → ℕ → ZMod 2} {e : W.Atom} {ρ : W.AtomReading Ch.ty V.spin P e} (hρ : ρ.Laws)
    (hP : P = V.parity) (U : List (Fin V.pieces)) {f : R.OMap [] (U.map V.base)} {g : R.Perms}
    (hft : R.Twisted laws g (atUnit (R.regAlgebra laws) f)) (hfl : R.OLin laws f)
    (hN : W.NeutralMap (U := []) (W.bentOf Ch U f))
    (hact : ocut R e.1 (W.bentOf Ch U f) ∈ W.actDiag CL X e.1 [] (U.map Ch.ty)) {ps : List (List ℕ)}
    (hB : Built U.length ps) (hex : densTrace laws rd e U f ≠ 0 → ∃ F, W.UnitSpinorAt Ch ρ U f ps F)
    {pos : List ℕ} (hpos : pos ∈ ps) (b : Fin V.blockCount) :
    V.margCode proj pass U pos (W.spinorOf Ch ρ U f ps) b =
      if pos.map (fun q => U[q]?) = (V.blockSites b).map some ∧ nsq V.spin (V.blockSites b) (V.blockCoeff b) = 1 ∧
          W.placedTrace Ch e U f (W.queryState proj pass Ch ρ U pos b) = densTrace laws rd e U f
      then 2 else if pos.map (fun q => U[q]?) = (V.blockSites b).map some then 1 else 0 := by
  unfold VerShared.margCode
  exact if_congr (isMarginalBlock_iff_placedTrace hA hW hC hRd hrb hri hra snake hb hlsupp hreach hρ hP U hft hfl hN
    hact hB hex hpos b) rfl rfl

/-! ### The tree states -/

variable (laws) in
/-- The term of a tree state read on a word of pieces over its word. -/
abbrev termOn (U : List (Fin V.pieces)) {w : List (Fin R.letters)} (hw : U.map V.base = w)
    (t : Expr R.signature [] w) (ℓ : Expr.Labels R.Perms R.readerCount t) : R.OMap [] (U.map V.base) :=
  ocast R rfl hw.symm (termOf R laws t ℓ)

variable (W Ch) in
/-- **The unit spinor of every tree state at an atom** (Section 15): a unit spinor of its bent density with blocks at
the groups of its vertices when one exists, else `0`. -/
def treeSpinorAt {P : Fin V.pieces → ℕ → ZMod 2} {e : W.Atom} (ρ : W.AtomReading Ch.ty V.spin P e) :
    V.TreeSpinorFn := fun U {w} t ℓ =>
  if hw : U.map V.base = w then
    W.spinorOf Ch ρ U (termOn laws U hw t ℓ) ((treeVertices R.slotAct t ℓ).map TreeVertex.positions)
  else 0

/-- The spinor of a tree at an atom is the spinor of its term at the positions of its tree vertices. -/
theorem treeSpinorAt_eq {P : Fin V.pieces → ℕ → ZMod 2} {e : W.Atom} (ρ : W.AtomReading Ch.ty V.spin P e)
    (U : List (Fin V.pieces)) {w : List (Fin R.letters)} (hw : U.map V.base = w) (t : Expr R.signature [] w)
    (ℓ : Expr.Labels R.Perms R.readerCount t) :
    W.treeSpinorAt Ch ρ U t ℓ =
      W.spinorOf Ch ρ U (termOn laws U hw t ℓ) ((treeVertices R.slotAct t ℓ).map TreeVertex.positions) := by
  unfold treeSpinorAt
  rw [dite_eq_left hw]

/-- **A tree state whose cut density has nonzero trace has a unit spinor** (Section 15): its unit trace on
`e` is a nonzero scalar, the path is live from `e`, and the bent density is a product of homogeneous blocks at the
groups of the vertices. -/
theorem exists_unitSpinorAt_tree (hA : W.CarriesActual CL X Ch) (hW : W.Laws) (hC : Ch.Laws) (hRd : W.ReaderLaws rd)
    (hrb : ∀ a, R.OBimod laws (rd a)) (hri : ∀ a, ocomp laws (rd a) (rd a) = rd a)
    (hra : ∀ a, oadj laws (rd a) = rd a) (snake : R.Snake) (hb : R.StandardBends)
    (hlsupp : ∀ (a : Fin V.pieces) (e : W.Atom), W.reach rd a e ≠ none → R.prod e.1 (Ch.leftSupp a) = e.1)
    (hmul : ∀ (U : List (Fin V.pieces)) {x y : R.OMap [] (W.wword (U.map Ch.ty))}, R.OBimod laws x →
      R.OBimod laws y → W.act Ch U (W.stateMul (U.map Ch.ty) x y) = ocomp laws (W.act Ch U x) (W.act Ch U y))
    (htrp : ∀ (L' : List (Fin V.pieces)) {e k : W.Atom}, W.trm rd e L' = some k → ∀ {U U' : List W.T}
      {f : R.OMap (W.wword U) (W.wword U')}, W.NeutralMap f → ocut R k.1 f = f →
        W.NeutralMap (W.transportPath Ch L' f) ∧ ocut R e.1 (W.transportPath Ch L' f) = W.transportPath Ch L' f ∧
          ocomp laws (W.rpassWord rd L' U') (otensor laws (W.transportPath Ch L' f) (readerWord laws rd L')) =
            ocomp laws (otensor laws (readerWord laws rd L') f) (W.rpassWord rd L' U))
    (hT : W.TransportStateLaws Ch) {par : W.Atom → Fin V.pieces → ℕ → ZMod 2}
    (ρ : ∀ k : W.Atom, W.AtomReading Ch.ty V.spin (par k) k) {Fa : W.Atom → Prop} (hρ : ∀ k, Fa k → (ρ k).Laws)
    (hFa : ∀ (L' : List (Fin V.pieces)) {k k' : W.Atom}, Fa k → W.trm rd k L' = some k' → Fa k')
    (hneu : ∀ (M : List (Fin V.pieces)) (t' : Expr R.signature [] (M.map V.base)), IsFlatTreeState t' →
      ∀ ℓ', W.NeutralMap (U := []) (W.bentTree Ch M t' ℓ'))
    (hreach : ∀ (a : Fin V.pieces) (e : W.Atom), ocut R e.1 (rd a) ≠ 0 → W.reach rd a e ≠ none)
    (U : List (Fin V.pieces)) {t : Expr R.signature [] (U.map V.base)} (ht : IsFlatTreeState t)
    (ℓ : Expr.Labels R.Perms R.readerCount t) {e : W.Atom} (hFe : Fa e) (hpar : par e = V.parity)
    (hD : densTrace laws rd e U (termOf R laws t ℓ) ≠ 0) :
    ∃ F, W.UnitSpinorAt Ch (ρ e) U (termOf R laws t ℓ) ((treeVertices R.slotAct t ℓ).map TreeVertex.positions) F := by
  have hN := hneu U t ht ℓ
  have hcl : W.NeutralAt e (U := []) (U' := [])
      (ocut R e.1 (ocomp laws (oadj laws (W.unitWord (U.map Ch.ty))) (W.bentTree Ch U t ℓ))) :=
    ⟨neutralMap_ocut hW e.2.1 (neutralMap_ocomp hW hN (neutralMap_oadj hW (neutralMap_unitWord hW _))),
      ocut_ocut_atom e _⟩
  obtain ⟨c, hc⟩ := exists_eq_smul_ocut_oid hW (hρ e hFe) hcl
  have hc0 : c ≠ 0 := by
    intro h0
    apply hD
    cases htr : W.trm rd e U with
    | none => exact densTrace_eq_zero_of_trm hreach U _ e htr
    | some e' => rw [densTrace_eq hW hC hRd hrb hri hra snake hb hlsupp U (twisted_termOf t ℓ) (olin_termOf laws t ℓ)
        hN htr hc, h0, zero_mul]
  obtain ⟨e', he⟩ := exists_trm_of_unitTrace hW hC hreach U (termOf R laws t ℓ) hc0 hc
  obtain ⟨bl, hbl, hhom, hn1, hop⟩ := exists_blockForm_bentTree hA hW hC hRd hrb hri hra snake hb hlsupp hmul htrp hT
    ρ hρ hFa hneu U ht ℓ hFe hpar he hc0 hc
  exact ⟨_, c, hc0, hc, hop, hn1, bl, hbl, hhom, rfl⟩

open Classical in
/-- **The test code of a stored block at a vertex by two traces** (Section 15): at the atom `e` of the
reading, the test code of `b` at the positions of the vertex `n` against the unit spinor of the tree state is `2` when
`b` fits the pieces there, is a unit vector and the trace of its query state against `e v v^*` is the trace of
`e v v^*`; `1` when it only fits; `0` otherwise. -/
theorem margCode_treeSpinorAt (hA : W.CarriesActual CL X Ch) (hW : W.Laws) (hC : Ch.Laws) (hRd : W.ReaderLaws rd)
    (hrb : ∀ a, R.OBimod laws (rd a)) (hri : ∀ a, ocomp laws (rd a) (rd a) = rd a)
    (hra : ∀ a, oadj laws (rd a) = rd a) (snake : R.Snake) (hb : R.StandardBends)
    (hlsupp : ∀ (a : Fin V.pieces) (e : W.Atom), W.reach rd a e ≠ none → R.prod e.1 (Ch.leftSupp a) = e.1)
    (hmul : ∀ (U : List (Fin V.pieces)) {x y : R.OMap [] (W.wword (U.map Ch.ty))}, R.OBimod laws x →
      R.OBimod laws y → W.act Ch U (W.stateMul (U.map Ch.ty) x y) = ocomp laws (W.act Ch U x) (W.act Ch U y))
    (htrp : ∀ (L' : List (Fin V.pieces)) {e k : W.Atom}, W.trm rd e L' = some k → ∀ {U U' : List W.T}
      {f : R.OMap (W.wword U) (W.wword U')}, W.NeutralMap f → ocut R k.1 f = f →
        W.NeutralMap (W.transportPath Ch L' f) ∧ ocut R e.1 (W.transportPath Ch L' f) = W.transportPath Ch L' f ∧
          ocomp laws (W.rpassWord rd L' U') (otensor laws (W.transportPath Ch L' f) (readerWord laws rd L')) =
            ocomp laws (otensor laws (readerWord laws rd L') f) (W.rpassWord rd L' U))
    (hT : W.TransportStateLaws Ch) {par : W.Atom → Fin V.pieces → ℕ → ZMod 2}
    (ρ : ∀ k : W.Atom, W.AtomReading Ch.ty V.spin (par k) k) {Fa : W.Atom → Prop} (hρ : ∀ k, Fa k → (ρ k).Laws)
    (hFa : ∀ (L' : List (Fin V.pieces)) {k k' : W.Atom}, Fa k → W.trm rd k L' = some k' → Fa k')
    (hneu : ∀ (M : List (Fin V.pieces)) (t' : Expr R.signature [] (M.map V.base)), IsFlatTreeState t' →
      ∀ ℓ', W.NeutralMap (U := []) (W.bentTree Ch M t' ℓ'))
    (hreach : ∀ (a : Fin V.pieces) (e : W.Atom), ocut R e.1 (rd a) ≠ 0 → W.reach rd a e ≠ none)
    {e : W.Atom} (hFe : Fa e) (hpar : par e = V.parity) (U : List (Fin V.pieces)) {w : List (Fin R.letters)}
    (hw : U.map V.base = w) {t : Expr R.signature [] w} (ht : IsFlatTreeState t)
    (ℓ : Expr.Labels R.Perms R.readerCount t) (n : ℕ) (hn : n < (treeVertices R.slotAct t ℓ).length)
    (b : Fin V.blockCount) :
    V.margCode proj pass U (VerificationData.vertexPositions t ℓ n) (W.treeSpinorAt Ch (ρ e) U t ℓ) b =
      if (VerificationData.vertexPositions t ℓ n).map (fun q => U[q]?) = (V.blockSites b).map some ∧
          nsq V.spin (V.blockSites b) (V.blockCoeff b) = 1 ∧
          W.placedTrace Ch e U (termOn laws U hw t ℓ)
              (W.queryState proj pass Ch (ρ e) U (VerificationData.vertexPositions t ℓ n) b) =
            densTrace laws rd e U (termOn laws U hw t ℓ)
      then 2 else if (VerificationData.vertexPositions t ℓ n).map (fun q => U[q]?) = (V.blockSites b).map some
      then 1 else 0 := by
  subst hw
  rw [treeSpinorAt_eq (ρ e) U rfl t ℓ]
  have hB : Built U.length ((treeVertices R.slotAct t ℓ).map TreeVertex.positions) := by
    have h := built_treeVertices (act := R.slotAct) ht ℓ
    rwa [List.length_map] at h
  have hpos : VerificationData.vertexPositions t ℓ n ∈ (treeVertices R.slotAct t ℓ).map TreeVertex.positions := by
    have hvp : VerificationData.vertexPositions t ℓ n = ((treeVertices R.slotAct t ℓ)[n]).positions := by
      simp [VerificationData.vertexPositions, List.getElem?_eq_getElem hn]
    rw [hvp]
    exact List.mem_map_of_mem (List.getElem_mem hn)
  exact margCode_spinorOf hA hW hC hRd hrb hri hra snake hb hlsupp hreach (hρ e hFe) hpar U (twisted_termOf t ℓ)
    (olin_termOf laws t ℓ) (hneu U t ht ℓ) (bentTree_mem_actDiag hA hW hC hrb hra U t ℓ (hneu U t ht ℓ) e) hB
    (exists_unitSpinorAt_tree hA hW hC hRd hrb hri hra snake hb hlsupp hmul htrp hT ρ hρ hFa hneu hreach U ht ℓ hFe
        hpar)
    hpos b

end Test

end WholeLifts

end RecordDatum

end SymPlGH.Evaluation.Odd.Record
