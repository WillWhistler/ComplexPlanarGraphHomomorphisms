module

public import SymPlGH.Evaluation.Odd.Record.Cap.CapWindowWireStates
public import SymPlGH.Evaluation.Odd.Record.HullMarginalTest
public import SymPlGH.Evaluation.Odd.Record.DoubledTests
public import SymPlGH.Evaluation.Odd.Record.PermittedTest
public import SymPlGH.Evaluation.Odd.Record.HullRankOne
public import SymPlGH.Evaluation.Odd.Record.ComponentTrace
public import SymPlGH.Evaluation.Odd.Record.PhysicalAdjointTrace
public import SymPlGH.Evaluation.Odd.Record.HullPrintedForm
public import SymPlGH.Evaluation.Odd.Record.MarginalTransport
public import SymPlGH.Evaluation.Odd.Record.WembSelBase

@[expose] public section

attribute [local simp] Function.swap

/-!
# The tree density at an atom

Theorem 15.20 (the density of a tree state, normalised to a projection, is a pure neutral state),
Lemma 15.17 and Theorem 15.20 (the trace form is positive; the unit trace of an actual state at a component).

For a tree state `t` of top label `1` on a word of pieces `U` whose term `T`, cut by a self-adjoint central idempotent
`z` above the atom `e`, is fixed by the readers of `U`, and which survives the cut by `e`, `U` being live from `e`, the
unit trace `c` of the cut bent density `x = bend_U(T T^*)` is a positive real: it is the trace of `e T T^*` divided
by the trace of `L_e`, both positive (`treeDensity_eq_smul_act`). The density `e T T^*` is then `c` times the action
at `e` of the normalized state `c⁻¹ e x`, the action of a bent density being the density (`act_bend_ocut`).

When the printed tree blocks are the stored blocks at `e` of the groups of the vertices, reading there the marginals of
the unit spinor of the tree state, the inverse transport of `c⁻¹ e x` along every path from `e` to an atom `k` is read
at `k` as the density of the printed blocks moved along the path by the automaton of the stored blocks
(`treeBase_of_marginals`). With the spine surviving at a column of `L_e` (`ocut_tree_ne_zero_of_spineNZ`), this gives
the window states of the wire extension from the marginal blocks of the tree states
(`capWindowStatesAt_wire_of_marginals`).
-/

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix SymPlGH.Evaluation.Odd.Overlap
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped Kronecker
open RecordDatum

namespace RecordDatum.WholeLifts

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {W : R.WholeLifts laws}
variable {V : VerShared R laws} {rd : R.PieceReaders V.base} {Ch : W.LocalCharts rd}

/-- **The trace of a cut density is the squared norm of the cut state** (Theorem 15.20: the trace form is positive):
`Tr(e v v^*) = Tr((E v)^* (E v))` for `v = Θ_U f` and `E = L_e ⊗ 1`. -/
theorem densTrace_eq_trace_adj_mul_self (e : W.Atom) (U : List (Fin V.pieces)) (f : R.OMap [] (U.map V.base)) :
    densTrace laws rd e U f =
      Matrix.trace (R.adj ((R.leftMul e.1 ⊗ₖ (1 : Matrix (WordIdx R.letterDim (U.map V.base))
          (WordIdx R.letterDim (U.map V.base)) L.K)) *
          atUnit (R.regAlgebra laws) (ocomp laws (readerWord laws rd U) f)) *
        ((R.leftMul e.1 ⊗ₖ (1 : Matrix (WordIdx R.letterDim (U.map V.base))
          (WordIdx R.letterDim (U.map V.base)) L.K)) *
          atUnit (R.regAlgebra laws) (ocomp laws (readerWord laws rd U) f))) := by
  set v := ocomp laws (readerWord laws rd U) f with hv
  set E := R.leftMul e.1 ⊗ₖ (1 : Matrix (WordIdx R.letterDim (U.map V.base)) (WordIdx R.letterDim (U.map V.base)) L.K)
    with hE
  have hEE : R.adj E * E = E := by
    rw [hE, R.adj_kron_one, adj_leftMul' laws, e.2.2.1, ← Matrix.mul_kronecker_mul, Matrix.mul_one,
      leftMul_mul_leftMul laws, e.2.2.2.1]
  have hdens : atUnit (R.regAlgebra laws) (ocut R e.1 (ocomp laws v (oadj laws v))) =
      E * (atUnit (R.regAlgebra laws) v * R.adj (atUnit (R.regAlgebra laws) v)) := by
    rw [atUnit_ocut, atUnit_ocomp, atUnit_oadj]
  symm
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

/-- **A cut by a self-adjoint central idempotent sees the density of a state twisted by `1` only through the cut
state**: `e A = e B` gives `e (A A^*) = e (B B^*)`. -/
theorem ocut_density_eq_of_ocut_eq {w : List (Fin R.letters)} {A B : R.OMap [] w} (hAl : R.LeftLinear A)
    (hBl : R.LeftLinear B) (hA : R.Twisted laws 1 (atUnit (R.regAlgebra laws) A))
    (hB : R.Twisted laws 1 (atUnit (R.regAlgebra laws) B)) {e : R.Reg → L.K} (heC : R.IsCentral e)
    (hes : R.star e = e) (hee : R.prod e e = e) (h : ocut R e A = ocut R e B) :
    ocut R e (ocomp laws A (oadj laws A)) = ocut R e (ocomp laws B (oadj laws B)) := by
  rw [← ocut_density_ocut_twisted hAl hA heC heC hes hee hee, h,
    ocut_density_ocut_twisted hBl hB heC heC hes hee hee]

/-- **Below `z`, the reader term of a tree state is its term**, when the readers fix the term cut by `z`:
`e (Θ_U T) = e (z Θ_U T) = e Θ_U (z T) = e (z T) = e T` for `e z = e`. -/
theorem ocut_readerTerm_of_fix (hrb : ∀ a, R.OBimod laws (rd a)) {e z : R.Reg → L.K} (hzC : R.IsCentral z)
    (hez : R.prod e z = e) (U : List (Fin V.pieces)) {t : Expr R.signature [] (U.map V.base)}
    (ℓ : Expr.Labels R.Perms R.readerCount t)
    (hfix : ocomp laws (readerWord laws rd U) (ocut R z (termOf R laws t ℓ)) = ocut R z (termOf R laws t ℓ)) :
    ocut R e (ocomp laws (readerWord laws rd U) (termOf R laws t ℓ)) = ocut R e (termOf R laws t ℓ) := by
  have hΘ := obimod_readerWord_of laws hrb U
  calc ocut R e (ocomp laws (readerWord laws rd U) (termOf R laws t ℓ))
      = ocut R e (ocut R z (ocomp laws (readerWord laws rd U) (termOf R laws t ℓ))) := by rw [ocut_ocut laws, hez]
    _ = ocut R e (ocut R z (termOf R laws t ℓ)) := by rw [← ocomp_ocut_right laws hzC _ _ hΘ.1 hΘ.2.1, hfix]
    _ = ocut R e (termOf R laws t ℓ) := by rw [ocut_ocut laws, hez]

open scoped ComplexOrder in
/-- **The tree density at an atom is a positive multiple of the action of its normalized bent
density** (Section 15): for a tree state `t` of top label `1` on `U` whose term `T`, cut by a self-adjoint central
idempotent `z` above the atom `e`, is fixed by the readers of `U`, and survives the cut by `e`, `U` being live from
`e`, with neutral bent density `x`, the unit trace of `e x` is a positive real `c`, and
`e T T^* = c · e act_U(c⁻¹ e x)`. -/
theorem treeDensity_eq_smul_act (hW : W.Laws) (hC : Ch.Laws) (hRd : W.ReaderLaws rd)
    (hrb : ∀ a, R.OBimod laws (rd a)) (hri : ∀ a, ocomp laws (rd a) (rd a) = rd a)
    (hra : ∀ a, oadj laws (rd a) = rd a) (snake : R.Snake) (hb : R.StandardBends)
    (hlsupp : ∀ (a : Fin V.pieces) (e : W.Atom), W.reach rd a e ≠ none → R.prod e.1 (Ch.leftSupp a) = e.1)
    {P : Fin V.pieces → ℕ → ZMod 2} {e e' : W.Atom} (ρe : W.AtomReading Ch.ty V.spin P e) (hρe : ρe.Laws)
    (U : List (Fin V.pieces)) {t : Expr R.signature [] (U.map V.base)} (ℓ : Expr.Labels R.Perms R.readerCount t)
    (hN : W.NeutralMap (U := []) (W.bentTree Ch U t ℓ))
    (htm : R.topLabel t ℓ = 1) {z : R.Reg → L.K} (hzC : R.IsCentral z) (hez : R.prod e.1 z = e.1)
    (hfix : ocomp laws (readerWord laws rd U) (ocut R z (termOf R laws t ℓ)) = ocut R z (termOf R laws t ℓ))
    (he : W.trm rd e U = some e') (hT0 : ocut R e.1 (termOf R laws t ℓ) ≠ 0) :
    ∃ c : L.K, (∃ r : ℝ, 0 < r ∧ L.complexEmbedding c = r) ∧
      ocut R e.1 (ocomp laws (oadj laws (W.unitWord (U.map Ch.ty))) (W.bentTree Ch U t ℓ)) =
        c • ocut R e.1 (oid laws []) ∧
      ocut R e.1 (ocomp laws (termOf R laws t ℓ) (oadj laws (termOf R laws t ℓ))) =
        c • ocut R e.1 (W.act Ch U (c⁻¹ • ocut R e.1 (W.bentTree Ch U t ℓ))) := by
  have hec : R.IsCentral e.1 := e.2.1.1
  have hfe := ocut_readerTerm_of_fix hrb hzC hez U ℓ hfix
  -- the unit trace of the cut bent density
  have hcl : W.NeutralAt e (U := []) (U' := [])
      (ocut R e.1 (ocomp laws (oadj laws (W.unitWord (U.map Ch.ty))) (W.bentTree Ch U t ℓ))) :=
    ⟨neutralMap_ocut hW e.2.1 (neutralMap_ocomp hW hN (neutralMap_oadj hW (neutralMap_unitWord hW _))),
      ocut_ocut_atom e _⟩
  obtain ⟨c, hc⟩ := exists_eq_smul_ocut_oid hW hρe hcl
  have hdt := densTrace_eq hW hC hRd hrb hri hra snake hb hlsupp U (twisted_termOf t ℓ) (olin_termOf laws t ℓ) hN
    he hc
  -- the trace of the cut density is a nonzero square norm
  have h1 : 0 ≤ L.complexEmbedding (densTrace laws rd e U (termOf R laws t ℓ)) := by
    rw [densTrace_eq_trace_adj_mul_self]
    exact R.emb_trace_adj_mul_self_nonneg laws _
  have hD0 : densTrace laws rd e U (termOf R laws t ℓ) ≠ 0 := by
    intro h0
    rw [densTrace_eq_trace_adj_mul_self] at h0
    have hz := eq_zero_of_trace_adj_mul_self laws _ h0
    apply hT0
    have hcutA : atUnit (R.regAlgebra laws) (ocut R e.1 (termOf R laws t ℓ)) = 0 := by
      rw [← hfe, atUnit_ocut]
      exact hz
    have hl : R.LeftLinear (ocut R e.1 (termOf R laws t ℓ)) :=
      leftLinear_ocut_central laws hec (R.term_leftLinear laws _ _)
    rw [R.eq_leftExtend_atUnit laws hl, hcutA, R.leftExtend_zero laws]
  -- the trace of the cut identity is a positive real
  have hL : R.adj (R.leftMul e.1) * R.leftMul e.1 = R.leftMul e.1 := by
    rw [adj_leftMul' laws, e.2.2.1, leftMul_mul_leftMul laws, e.2.2.2.1]
  have h2 := R.emb_trace_adj_mul_self_nonneg laws (R.leftMul e.1)
  rw [hL] at h2
  have h3 : L.complexEmbedding (R.leftMul e.1).trace ≠ 0 := by
    rw [map_ne_zero]
    exact trace_leftMul_ne_zero laws e.2.2.2.1 e.2.2.1 e.2.2.2.2.1
  have hdt' : densTrace laws rd e U (termOf R laws t ℓ) = c * (R.leftMul e.1).trace := by
    rw [hdt, trace_atUnit_ocut_oid]
  rw [hdt', map_mul] at h1
  have hcnn : 0 ≤ L.complexEmbedding c := complex_nonneg_of_mul_nonneg h1 (lt_of_le_of_ne h2 h3.symm)
  have hc0 : c ≠ 0 := by
    rintro rfl
    exact hD0 (by rw [hdt', zero_mul])
  have hcι : L.complexEmbedding c ≠ 0 := (map_ne_zero _).mpr hc0
  obtain ⟨hre, him⟩ := Complex.nonneg_iff.mp hcnn
  have hre' : 0 < (L.complexEmbedding c).re := by
    rcases hre.lt_or_eq with h | h
    · exact h
    · exact absurd (Complex.ext (by rw [Complex.zero_re]; exact h.symm) (by rw [Complex.zero_im]; exact him.symm)) hcι
  refine ⟨c, ⟨_, hre', Complex.ext (Complex.ofReal_re _).symm (by rw [Complex.ofReal_im]; exact him.symm)⟩, hc, ?_⟩
  -- the action of the normalized cut bent density
  have hΘ := obimod_readerWord_of laws hrb U
  have hvt : R.Twisted laws (R.topLabel t ℓ)
      (atUnit (R.regAlgebra laws) (ocomp laws (readerWord laws rd U) (termOf R laws t ℓ))) :=
    twisted_ocomp_of_leftComm hΘ.2.1 (twisted_termOf t ℓ)
  have hB := obimod_ocomp_oadj_twisted _ hvt (olin_ocomp hΘ.2.2 (olin_termOf laws t ℓ))
    (R.leftLinear_compNode laws hΘ.1 _)
  have hvr : ocomp laws (readerWord laws rd U) (ocomp laws (readerWord laws rd U) (termOf R laws t ℓ)) =
      ocomp laws (readerWord laws rd U) (termOf R laws t ℓ) := by
    rw [ocomp_assoc, readerWord_idem_of laws hrb hri U]
  have hBr := readerWord_density (oadj_readerWord_of hrb hra U)
    (ocomp laws (readerWord laws rd U) (termOf R laws t ℓ)) hvr
  have hact : W.act Ch U (ocut R e.1 (W.bentTree Ch U t ℓ)) =
      ocut R e.1 (ocomp laws (ocomp laws (readerWord laws rd U) (termOf R laws t ℓ))
        (oadj laws (ocomp laws (readerWord laws rd U) (termOf R laws t ℓ)))) :=
    act_bend_ocut hW hC hRd hrb snake U hec hB hBr
  rw [act_smul, ocut_smul, smul_smul, mul_inv_cancel₀ hc0, one_smul, hact, ocut_ocut_atom]
  have hT : R.Twisted laws 1 (atUnit (R.regAlgebra laws) (termOf R laws t ℓ)) := by
    have h' := twisted_termOf (R := R) (laws := laws) t ℓ
    rwa [htm] at h'
  rw [htm] at hvt
  exact ocut_density_eq_of_ocut_eq (R.term_leftLinear laws _ _) (R.leftLinear_compNode laws hΘ.1 _) hT hvt hec
    e.2.2.1 e.2.2.2.1 hfe.symm

open HullProduct in
/-- **A stored block is a unit vector** (Theorem 15.20: the block of a normalized projection state at its member). -/
theorem StoredTable.nsq_coeff {q : ℕ} {CL : RecordCodeLegs R laws q} {X : LegGens R q}
    {par : W.Atom → Fin V.pieces → ℕ → ZMod 2} {ρT : ∀ e : W.Atom, W.AtomReading Ch.ty V.spin (par e) e}
    {bound : ℕ} {F : W.Atom → Prop} (T : W.StoredTable CL X Ch V.spin par ρT bound F) (hW : W.Laws)
    (hρT : ∀ e, F e → (ρT e).Laws) (b : Fin T.count) : nsq V.spin (T.sites b) (T.coeff b) = 1 := by
  obtain ⟨-, -, h3⟩ := op_normProj hW (hρT (T.member b) (T.member_mem b)) (T.state_normProj b)
  unfold nsq
  rw [← h3]
  exact Finset.sum_congr rfl fun s _ => by rw [T.coeff_eq b s]

/-- **A nonzero spine at a column of the cut by an atom keeps the tree state at the atom** (Section 15): for a natural
cap system of letter caps after a flat tree state read on every letter, at labels with the root `1` and the last label
`1`, when the state of the spine at depth `j + 1` survives at a column of `L_e`, the prefix after the tree state
survives the cut by `e` (`ocut_spinePrefix_ne_zero_of_spineNZ`), hence so does the term of the tree state, the caps
being bimodule maps. -/
theorem ocut_tree_ne_zero_of_spineNZ {e : W.Atom} {w : List (Fin R.letters)} {t : Expr R.signature [] w}
    {c : Expr R.signature w []} (hcap : R.CapsUse R.IsLetterCap c) (hnat : R.CapsNatural laws c)
    (ℓ : Expr.Labels R.Perms R.readerCount (Expr.comp (Bend.readAll t) c)) (j : ℕ) (hj : j ≤ R.capCount c)
    (htop : R.topLabel _ ℓ = 1) (hlast : R.lastLab (Expr.comp (Bend.readAll t) c) ℓ (j + 1) = 1)
    (hnz : ∃ s, R.spineNZ laws (Expr.comp (Bend.readAll t) c) ℓ (R.cutStart e.1 s) (j + 1)) :
    ocut R e.1 (Record.termOf R laws (Bend.readAll t) ℓ.2.1) ≠ 0 := by
  obtain ⟨-, hones, hcut⟩ := ocut_spinePrefix_ne_zero_of_spineNZ hcap.is_cap_system hnat ℓ j hj htop hlast hnz
  have htopC : R.topLabel (R.spinePrefix c j).2 (R.spinePrefixLabels c ℓ.2.2 j) = 1 := by
    rw [R.topLabel_spinePrefix]
    exact topLabel_of_layersOne hcap.is_cap_system ℓ.2.2 j hones
  exact ocut_ne_zero_of_ocomp e.2.1.1 (R.term_leftLinear laws _ _) (VerificationData.leftComm_termOf_one _ _ htopC)
    hcut

variable {h : R.Reg → L.K}

open HullProduct in
/-- **The tree density at an atom and its reading at the atoms reached from it** (Theorem 15.20, with the reading at
the reached atoms; Lemma 15.17): for a flat tree state `t` on the pieces `U` of its readers, whose term survives the
cut by an atom `e` below `h`, the density `e T T^*` is the positive multiple `c` of the action at `e` of the normalized
cut bent density `x₀ = c⁻¹ e bend_U(T T^*)`. When the printed tree blocks `Jt` are the blocks
`J pos` of the groups `pos`
of the vertices, each stored at `e` and reading there the marginal of the unit spinor of the tree state at its group,
the inverse transport of `x₀` along every path from `e` to an atom `k` below `h` is read at `k` as the density of the
printed blocks moved along the path by the automaton of the stored blocks (`op_transportPathInv_blockVec`; the block
form of the bent density, `exists_blockForm_bentTree`; its placed hull projections, `placedFixes_bentTree`). -/
theorem treeBase_of_marginals (hL : WindowLawsFused W V Ch h)
    (ρ : ∀ i : AtomsBelow W h, W.AtomReading Ch.ty V.spin V.parity i.1) (hρ : ∀ i, (ρ i).Laws)
    {q : ℕ} {CL : RecordCodeLegs R laws q} {X : LegGens R q} {par : W.Atom → Fin V.pieces → ℕ → ZMod 2}
    {ρT : ∀ e : W.Atom, W.AtomReading Ch.ty V.spin (par e) e} {bound : ℕ} {F : W.Atom → Prop}
    (T : W.StoredTable CL X Ch V.spin par ρT bound F) (hρT : ∀ e, F e → (ρT e).Laws)
    (hFa : ∀ (L' : List (Fin V.pieces)) {k k' : W.Atom}, F k → W.trm rd k L' = some k' → F k')
    (hFb : ∀ i : AtomsBelow W h, F i.1)
    (hρop : ∀ (i : AtomsBelow W h) (U : List (Fin V.pieces)) (x : R.OMap [] (W.wword (U.map Ch.ty))),
      (ρT i.1).op U x = (ρ i).op U x)
    (hpar : ∀ i : AtomsBelow W h, par i.1 = V.parity)
    (hA : W.CarriesActual CL X Ch) (hTS : W.TransportStateLaws Ch) (ι : Fin T.fitCount ≃ Fin V.blockCount)
    (hsites : ∀ b, V.blockSites (ι b) = T.fitSites b) (hcoeff : ∀ b, V.blockCoeff (ι b) = T.fitCoeff b)
    (hlsupp : ∀ (a : Fin V.pieces) (e : W.Atom), W.reach rd a e ≠ none → R.prod e.1 (Ch.leftSupp a) = e.1)
    (hT8 : TransportFacts Ch)
    (hreach : ∀ (a : Fin V.pieces) (e : W.Atom), R.prod e.1 h = e.1 → ocut R e.1 (rd a) ≠ 0 →
      W.reach rd a e ≠ none)
    (hneu : ∀ (M : List (Fin V.pieces)) (t' : Expr R.signature [] (M.map V.base)), Bend.IsFlatTreeState t' →
      ∀ ℓ', W.NeutralMap (U := []) (W.bentTree Ch M t' ℓ'))
    (e : AtomsBelow W h) (U : List (Fin V.pieces)) {w : List (Fin R.letters)} (hU : U.map V.base = w)
    {t : Expr R.signature [] w} (ht : Bend.IsFlatTreeState t) (ℓ : Expr.Labels R.Perms R.readerCount t)
    (htm : R.topLabel t ℓ = 1) {z : R.Reg → L.K} (hzC : R.IsCentral z) (hez : R.prod e.1.1 z = e.1.1)
    (hfix : ocomp laws (readerWord laws rd U) (ocast R rfl hU.symm (ocut R z (termOf R laws t ℓ))) =
      ocast R rfl hU.symm (ocut R z (termOf R laws t ℓ)))
    (hT0 : ocut R e.1.1 (termOf R laws t ℓ) ≠ 0)
    (Jt : ℕ → Fin V.blockCount) (J : List ℕ → Fin V.blockCount) {proj : R.LetterProjections V.base}
    {pass : R.Passages V.base}
    (hJt : treeBlockListP R.slotAct (fun n _ => Jt n) t ℓ =
      ((treeVertices R.slotAct t ℓ).map TreeVertex.positions).map fun pos => (J pos, pos))
    (hJ : ∀ pos ∈ (treeVertices R.slotAct t ℓ).map TreeVertex.positions,
      V.IsMarginalBlock proj pass U pos (W.treeSpinorAt Ch (ρ e) U t ℓ) (J pos) ∧
        ∃ b₀ : Fin T.count, J pos = ι (Fin.castAdd (Fintype.card (BoundedWord V.pieces bound)) b₀) ∧
          T.member b₀ = e.1) :
    ∃ (x₀ : R.OMap [] (W.wword (U.map Ch.ty))) (c₀ : L.K), W.NeutralAt e.1 (U := []) x₀ ∧
      (∃ r : ℝ, 0 < r ∧ L.complexEmbedding c₀ = r) ∧
      ocut R e.1.1 (ocast R hU.symm hU.symm (ocomp laws (termOf R laws t ℓ) (oadj laws (termOf R laws t ℓ)))) =
        c₀ • ocut R e.1.1 (W.act Ch U x₀) ∧
      ∀ (k : AtomsBelow W h) (Lp : List (Fin V.pieces)), W.trm rd e.1 Lp = some k.1 →
        (ρ k).op U (W.transportPathInv Ch Lp (U := []) x₀) = Matrix.vecMulVec
          (V.blockVec U (productValueC V.blockCoeff ((treeBlockListP R.slotAct (fun n _ => Jt n) t ℓ).map
            (Prod.map (blockPath (V.blockStepOf T ι) Lp) id))) [] (List.range w.length) U)
          (Star.star (V.blockVec U (productValueC V.blockCoeff ((treeBlockListP R.slotAct (fun n _ => Jt n) t ℓ).map
            (Prod.map (blockPath (V.blockStepOf T ι) Lp) id))) [] (List.range w.length) U)) := by
  subst hU
  rw [ocast_rfl] at hfix
  simp only [ocast_rfl]
  have hW := hL.hW
  have hC := hL.hC
  have hRd := hL.hR
  have snake := hL.snake
  have hb := hL.hb
  have hrb := hL.hrb
  have hri := hL.hri
  have hra := hL.hra
  have hmul : ∀ (U' : List (Fin V.pieces)) {x y : R.OMap [] (W.wword (U'.map Ch.ty))}, R.OBimod laws x →
      R.OBimod laws y → W.act Ch U' (W.stateMul (U'.map Ch.ty) x y) = ocomp laws (W.act Ch U' x) (W.act Ch U' y) :=
    fun U' _ _ hx hy => act_stateMul hW hC U' hx hy
  -- the word is live from `e`, and the density is a positive multiple of the action of the normalized state
  have hzT0 : ocut R e.1.1 (ocut R z (termOf R laws t ℓ)) ≠ 0 := by
    rw [ocut_ocut laws, hez]
    exact hT0
  obtain ⟨e', he⟩ := Option.ne_none_iff_exists'.mp (trm_ne_none_of_ocut hrb hL.hclose hreach e.2 U hfix hzT0)
  have hN := hneu U t ht ℓ
  obtain ⟨c, hcpos, hc, hD⟩ := treeDensity_eq_smul_act hW hC hRd hrb hri hra snake hb hlsupp (ρT e.1) (hρT e.1 (hFb e))
    U ℓ hN htm hzC hez hfix he hT0
  have hc0 : c ≠ 0 := by
    rintro rfl
    obtain ⟨r, hr, hr'⟩ := hcpos
    rw [map_zero] at hr'
    exact hr.ne' (Complex.ofReal_eq_zero.mp hr'.symm)
  have hxN : W.NeutralAt e.1 (U := []) (ocut R e.1.1 (W.bentTree Ch U t ℓ)) :=
    ⟨neutralMap_ocut hW e.1.2.1 hN, ocut_ocut_atom e.1 _⟩
  have hx0cut : ocut R e.1.1 (c⁻¹ • ocut R e.1.1 (W.bentTree Ch U t ℓ)) = c⁻¹ • ocut R e.1.1 (W.bentTree Ch U t ℓ) := by
    rw [ocut_smul, ocut_ocut_atom]
  refine ⟨c⁻¹ • ocut R e.1.1 (W.bentTree Ch U t ℓ), c, ⟨neutralMap_smul _ hxN.1, hx0cut⟩, hcpos, hD, ?_⟩
  intro k Lp hek
  -- the block form of the bent density at `e`, read by the reading below `h`
  obtain ⟨bl, hbl, hhom, hn1, hop⟩ := exists_blockForm_bentTree hA hW hC hRd hrb hri hra snake hb hlsupp hmul hT8.spec
    hTS ρT hρT hFa hneu U ht ℓ (hFb e) (hpar e) he hc0 hc
  have hUS : W.UnitSpinorAt Ch (ρ e) U (termOf R laws t ℓ) ((treeVertices R.slotAct t ℓ).map TreeVertex.positions)
      (blkProd (wordProfile V.parity U) bl) :=
    ⟨c, hc0, hc, (hρop e U _).symm.trans hop, hn1, bl, hbl, hhom, rfl⟩
  obtain ⟨c', hc0', hc', hop', hn1', bl', hbl', hhom', hFbl'⟩ :=
    unitSpinorAt_spinorOf (ρ e) U (termOf R laws t ℓ) ((treeVertices R.slotAct t ℓ).map TreeVertex.positions) ⟨_, hUS⟩
  have hcc : c' = c := smul_left_injective L.K (VerificationInput.ocut_oid_nil_ne_zero laws e.1.2.2.2.2.1)
    (hc'.symm.trans hc)
  subst hcc
  -- the normalized state is a normalized projection state at `e`, fixed by the placed hull projections
  have hv := readerMap_props hrb hri U (twisted_termOf (R := R) (laws := laws) t ℓ) (olin_termOf laws t ℓ)
  have he₀ : R.IsCentral (R.slotAction (R.topLabel t ℓ)⁻¹ *ᵥ e.1.1) :=
    PhaseMember.isCentral_slotAction laws _ e.1.2.1.1
  have hee : R.prod (R.slotAction (R.topLabel t ℓ)⁻¹ *ᵥ e.1.1) (R.slotAction (R.topLabel t ℓ)⁻¹ *ᵥ e.1.1) =
      R.slotAction (R.topLabel t ℓ)⁻¹ *ᵥ e.1.1 := by
    rw [← R.slotAction_prod laws, e.1.2.2.2.1]
  have hes : R.star (R.slotAction (R.topLabel t ℓ)⁻¹ *ᵥ e.1.1) = R.slotAction (R.topLabel t ℓ)⁻¹ *ᵥ e.1.1 := by
    rw [← R.slotAction_star laws, e.1.2.2.1]
  have hge : R.slotAction (R.topLabel t ℓ) *ᵥ (R.slotAction (R.topLabel t ℓ)⁻¹ *ᵥ e.1.1) = e.1.1 :=
    PhaseMember.slotAction_inv_cancel laws _ e.1.1
  have hNP := normProj_bentDensity hW hC hRd hrb hri hra snake hb hlsupp hmul U he
    (readerTerm laws rd U t ℓ) (bendActual_readerTerm hA hW hC hrb hra U t ℓ) hv.1 hv.2.1 hv.2.2.1 hv.2.2.2 he₀ hee
    hes hge hN hc0' hc'
  have hfixes := placedFixes_bentTree hA hW hC hRd hrb hri hra snake hb hlsupp hmul hT8.spec hTS ρT hρT hFa hneu U ht ℓ
    (hFb e) he hc0' hc'
  have hB : Built U.length ((treeVertices R.slotAct t ℓ).map TreeVertex.positions) := by
    have h' := built_treeVertices (act := R.slotAct) ht ℓ
    rwa [List.length_map] at h'
  -- the blocks of the groups read the marginals of the unit spinor and are stored at `e`
  have hJ' : ∀ pos ∈ (treeVertices R.slotAct t ℓ).map TreeVertex.positions,
      V.IsMarginalBlock proj pass U pos (W.spinorOf Ch (ρ e) U (termOf R laws t ℓ)
        ((treeVertices R.slotAct t ℓ).map TreeVertex.positions)) (J pos) := fun pos hpos => by
    have h' := (hJ pos hpos).1
    rw [treeSpinorAt_eq (ρ e) U rfl t ℓ] at h'
    exact h'
  -- the moved blocks read the inverse transports
  have hτ : ∀ pos ∈ (treeVertices R.slotAct t ℓ).map TreeVertex.positions, ∀ (M : List (Fin V.pieces)),
      M = V.blockSites (J pos) → ∀ {s : R.OMap [] (W.wword (M.map Ch.ty))}, W.NeutralAt e.1 (U := []) s →
        (ρ e).op M s = vecMulVec (fun w => V.blockCoeff (J pos) (wordIdxNats w))
          (Star.star fun w => V.blockCoeff (J pos) (wordIdxNats w)) →
        (ρ k).op M (W.transportPathInv Ch Lp (U := []) s) =
          vecMulVec (fun w => V.blockCoeff (blockPath (V.blockStepOf T ι) Lp (J pos)) (wordIdxNats w))
            (Star.star fun w => V.blockCoeff (blockPath (V.blockStepOf T ι) Lp (J pos)) (wordIdxNats w)) := by
    intro pos hpos M hM s hs hden
    obtain ⟨b₀, hb₀, hm₀⟩ := (hJ pos hpos).2
    have hpath := V.blockPath_stored T ι hρT hA hW hrb hra hTS hL.hT.neutral_inv hL.hT.inv_transport
      hL.hT.transport_inv hFa Lp hm₀ hek
    have hMs : M = T.sites b₀ := by rw [hM, hb₀, hsites, T.fitSites_castAdd]
    have hden' : (ρT e.1).op M s = vecMulVec (fun w : WordIdx V.spin M => T.coeff b₀ (wordIdxNats w))
        (Star.star fun w : WordIdx V.spin M => T.coeff b₀ (wordIdxNats w)) := by
      rw [hρop e M s, hden, hb₀, hcoeff, T.fitCoeff_castAdd]
    have key := T.op_transportPathInv_of_density hρT hA hW hrb hra hTS hL.hT.neutral_inv hL.hT.inv_transport
      hL.hT.transport_inv Lp hm₀ hek (hFb k) hMs hs hden'
    have hcf : (fun w : WordIdx V.spin M => V.blockCoeff (blockPath (V.blockStepOf T ι) Lp (J pos)) (wordIdxNats w)) =
        fun w : WordIdx V.spin M => T.coeff (T.pathInv Lp k.1 b₀) (wordIdxNats w) := by
      rw [hb₀, hpath, hcoeff, T.fitCoeff_castAdd]
    rw [hcf]
    exact (hρop k M _).symm.trans key
  have hτsites : ∀ pos ∈ (treeVertices R.slotAct t ℓ).map TreeVertex.positions,
      V.blockSites (blockPath (V.blockStepOf T ι) Lp (J pos)) = V.blockSites (J pos) := by
    intro pos hpos
    obtain ⟨b₀, hb₀, hm₀⟩ := (hJ pos hpos).2
    rw [hb₀, V.blockPath_stored T ι hρT hA hW hrb hra hTS hL.hT.neutral_inv hL.hT.inv_transport
      hL.hT.transport_inv hFa Lp hm₀ hek, hsites, hsites, T.fitSites_castAdd, T.fitSites_castAdd, T.sites_pathInv]
  have hτunit : ∀ pos ∈ (treeVertices R.slotAct t ℓ).map TreeVertex.positions,
      nsq V.spin (V.blockSites (blockPath (V.blockStepOf T ι) Lp (J pos)))
        (V.blockCoeff (blockPath (V.blockStepOf T ι) Lp (J pos))) = 1 := by
    intro pos hpos
    obtain ⟨b₀, hb₀, hm₀⟩ := (hJ pos hpos).2
    rw [hb₀, V.blockPath_stored T ι hρT hA hW hrb hra hTS hL.hT.neutral_inv hL.hT.inv_transport
      hL.hT.transport_inv hFa Lp hm₀ hek, hsites, hcoeff, T.fitSites_castAdd, T.fitCoeff_castAdd]
    exact T.nsq_coeff hW hρT _
  -- the inverse transport commutes with the structure of the states
  have hPN : ∀ (Lw Mw Rw : List (Fin V.pieces)) {y : R.OMap [] (W.wword (Mw.map Ch.ty))},
      W.NeutralAt e.1 (U := []) y → W.NeutralAt e.1 (U := []) (ocut R e.1.1 (W.placeMidP Ch.ty Lw Mw Rw y)) := by
    intro Lw Mw Rw y hy
    have h1 := neutralAt_placeMidP hW Ch.ty Lw Mw Rw hy
    rw [h1.2]
    exact h1
  have hτPlace : ∀ (Lw Mw Rw : List (Fin V.pieces)) {y : R.OMap [] (W.wword (Mw.map Ch.ty))},
      W.NeutralAt e.1 (U := []) y →
        W.transportPathInv Ch Lp (U := []) (ocut R e.1.1 (W.placeMidP Ch.ty Lw Mw Rw y)) =
          ocut R k.1.1 (W.placeMidP Ch.ty Lw Mw Rw (W.transportPathInv Ch Lp (U := []) y)) := by
    intro Lw Mw Rw y hy
    have e1 : ocut R e.1.1 (W.placeMidP Ch.ty Lw Mw Rw y) = W.placeMidP Ch.ty Lw Mw Rw y :=
      (neutralAt_placeMidP hW Ch.ty Lw Mw Rw hy).2
    have e2 : ocut R k.1.1 (W.placeMidP Ch.ty Lw Mw Rw (W.transportPathInv Ch Lp (U := []) y)) =
        W.placeMidP Ch.ty Lw Mw Rw (W.transportPathInv Ch Lp (U := []) y) :=
      (neutralAt_placeMidP hW Ch.ty Lw Mw Rw (neutralAt_transportPathInv_fused hL hek hy)).2
    exact (congrArg (W.transportPathInv Ch Lp (U := [])) e1).trans
      ((transportPathInv_placeMidP hL hek Lw Mw Rw hy).trans e2.symm)
  have key := op_transportPathInv_blockVec hW (hρ e) (hρ k) Lp (blockPath (V.blockStepOf T ι) Lp)
    (fun hz => neutralAt_transportPathInv_fused hL hek hz)
    (fun hz => normProj_transportPathInv hA hW hrb hra hTS hL.hT.neutral_inv hL.hT.inv_transport
      hL.hT.transport_inv Lp hek hz)
    (fun a z => transportPathInv_smul (U := []) Lp a z) (fun hz hz' => transportPathInv_stateMul hL hek _ hz hz')
    hPN hτPlace (fun U' m _ hz => transportPathInv_maskDR hW hC hRd snake hL.hT hek U' m hz hrb hri hra) U hxN hc0'
    hNP hB hop'
    hn1' bl' hbl' hhom' hFbl' J hJ' hτ hτsites hτunit hfixes
  have hl : (((treeVertices R.slotAct t ℓ).map TreeVertex.positions).map fun pos => (J pos, pos)).map
      (Prod.map (blockPath (V.blockStepOf T ι) Lp) id) =
      ((treeVertices R.slotAct t ℓ).map TreeVertex.positions).map
        fun pos => (blockPath (V.blockStepOf T ι) Lp (J pos), pos) := by
    rw [List.map_map]
    rfl
  rw [hJt, hl, List.length_map]
  exact key

end RecordDatum.WholeLifts

/-! ### The window states of the wire extension from the marginal blocks -/

open RecordDatum.WholeLifts

variable {L : ExactFieldPresentation} {F : RecordDatum L} {lawsF : F.Laws} {Wd : F.WireLetters}

/-- **The window states at the atoms below `c₀` of the wire extension, from the marginal blocks of the tree states**
(Section 15): `capWindowStatesAt_wire`, the tree density at an atom and its reading at
the atoms reached from it being derived from the bent density of the tree state (`treeBase_of_marginals`). At every
input of the domain and every atom `e` below `c₀` at which the spine before the `j`-th cap survives, the printed tree
blocks `Jx` at `e` are the blocks `J pos` of the groups `pos` of the vertices, each stored at `e` and reading there the
marginal of the unit spinor of the tree state at its group (`hJx`); the bent densities of the flat tree states are
neutral (`hneu`), and the stored readings at the atoms below `c₀` carry the parity of the datum (`hpar`). -/
theorem capWindowStatesAt_wire_of_marginals (hWd : Wd.Laws)
    {𝒲 : (F.adjoinWire Wd).WholeLifts (adjoinWire_laws lawsF hWd)}
    {V : VerShared (F.adjoinWire Wd) (adjoinWire_laws lawsF hWd)} {rd : (F.adjoinWire Wd).PieceReaders V.base}
    {Ch : 𝒲.LocalCharts rd}
    {c₀ : (F.adjoinWire Wd).Reg → L.K} (hL : WindowLawsFused 𝒲 V Ch c₀)
    (ρ : ∀ i : AtomsBelow 𝒲 c₀, 𝒲.AtomReading Ch.ty V.spin V.parity i.1) (hρ : ∀ i, (ρ i).Laws)
    (pieceAt : (a : Fin F.letters) → Option (Fin (F.readerCount a)) → Fin V.pieces)
    (pa : (b : Fin (F.letters + 2)) → Option (Fin ((F.adjoinWire Wd).readerCount b)) → Fin V.pieces)
    (hpa : ∀ b o, pa (wemb b) o = pieceAt b o) (hpb : ∀ b o, V.base (pieceAt b o) = wemb b)
    {proj : (F.adjoinWire Wd).LetterProjections V.base} {pass : (F.adjoinWire Wd).Passages V.base}
    (P : Fin F.signature.coupons → Prop) (Q : Fin (F.adjoinWire Wd).signature.coupons → Prop)
    (hQ : ∀ k, Q k → (F.adjoinWire Wd).IsLetterCap k)
    {q : ℕ} {CL : RecordCodeLegs (F.adjoinWire Wd) (adjoinWire_laws lawsF hWd) q}
    {X : LegGens (F.adjoinWire Wd) q} {par : 𝒲.Atom → Fin V.pieces → ℕ → ZMod 2}
    {ρT : ∀ e : 𝒲.Atom, 𝒲.AtomReading Ch.ty V.spin (par e) e} {bound : ℕ} {Fm : 𝒲.Atom → Prop}
    (T : 𝒲.StoredTable CL X Ch V.spin par ρT bound Fm) (hρT : ∀ e, Fm e → (ρT e).Laws)
    (hFa : ∀ (L' : List (Fin V.pieces)) {k k' : 𝒲.Atom}, Fm k → 𝒲.trm rd k L' = some k' → Fm k')
    (hFb : ∀ i : AtomsBelow 𝒲 c₀, Fm i.1)
    (hρop : ∀ (i : AtomsBelow 𝒲 c₀) (U : List (Fin V.pieces))
      (x : (F.adjoinWire Wd).OMap [] (𝒲.wword (U.map Ch.ty))), (ρT i.1).op U x = (ρ i).op U x)
    (hpar : ∀ i : AtomsBelow 𝒲 c₀, par i.1 = V.parity)
    (hA : 𝒲.CarriesActual CL X Ch) (hTS : 𝒲.TransportStateLaws Ch) (ι : Fin T.fitCount ≃ Fin V.blockCount)
    (hsites : ∀ b, V.blockSites (ι b) = T.fitSites b) (hcoeff : ∀ b, V.blockCoeff (ι b) = T.fitCoeff b)
    (hp : (F.adjoinWire Wd).PivotalBends')
    (hlsupp : ∀ (a : Fin V.pieces) (e : 𝒲.Atom), 𝒲.reach rd a e ≠ none →
      (F.adjoinWire Wd).prod e.1 (Ch.leftSupp a) = e.1)
    (hT8 : TransportFacts Ch) (hw3 : W3Facts Ch) {z : (F.adjoinWire Wd).Reg → L.K} (hrf : ReadingFacts Ch z)
    (hreach : ∀ (a : Fin V.pieces) (e : 𝒲.Atom), (F.adjoinWire Wd).prod e.1 c₀ = e.1 →
      ocut (F.adjoinWire Wd) e.1 (rd a) ≠ 0 → 𝒲.reach rd a e ≠ none)
    (hzC : (F.adjoinWire Wd).IsCentral z) (hzs : (F.adjoinWire Wd).star z = z)
    (hzz : (F.adjoinWire Wd).prod z z = z) (hez : ∀ e : AtomsBelow 𝒲 c₀, (F.adjoinWire Wd).prod e.1.1 z = e.1.1)
    (hfix : V.TreeCutFixed pa rd z (WembDom Wd lawsF P))
    (hneu : ∀ (M : List (Fin V.pieces)) (t' : Expr (F.adjoinWire Wd).signature [] (M.map V.base)),
      Bend.IsFlatTreeState t' → ∀ ℓ', 𝒲.NeutralMap (U := []) (𝒲.bentTree Ch M t' ℓ'))
    (Jx Jcx : AtomsBelow 𝒲 c₀ → V.InputIdxFn)
    (hJx : ∀ (e : AtomsBelow 𝒲 c₀) {w : List (Fin (F.adjoinWire Wd).letters)}
      (t : Expr (F.adjoinWire Wd).signature [] w) (c : Expr (F.adjoinWire Wd).signature w []),
      WembDom Wd lawsF P t c → ∀ (ht : Bend.IsFlatTreeState t) (hc : IsCapSystem c),
      (F.adjoinWire Wd).CapsNatural (adjoinWire_laws lawsF hWd) c → (F.adjoinWire Wd).CapsUse Q c →
      ∀ (ℓ : Expr.Labels (F.adjoinWire Wd).Perms (F.adjoinWire Wd).readerCount (Expr.comp (Bend.readAll t) c))
        (j : ℕ), j < (F.adjoinWire Wd).capCount c → (F.adjoinWire Wd).topLabel _ ℓ = 1 →
        (F.adjoinWire Wd).lastLab (Expr.comp (Bend.readAll t) c) ℓ (j + 1) = 1 →
        (∃ s, (F.adjoinWire Wd).spineNZ (adjoinWire_laws lawsF hWd) (Expr.comp (Bend.readAll t) c) ℓ
          ((F.adjoinWire Wd).cutStart e.1.1 s) (j + 1)) →
        ∃ J : List ℕ → Fin V.blockCount,
          treeBlockListP (F.adjoinWire Wd).slotAct
              (fun n _ => Jx e ⟨w, Bend.readAll t, c, Bend.readAll_flat ht, hc, ℓ.1, ℓ.2.1, ℓ.2.2⟩ n)
              (Bend.readAll t) ℓ.2.1 =
            ((treeVertices (F.adjoinWire Wd).slotAct (Bend.readAll t) ℓ.2.1).map TreeVertex.positions).map
              (fun pos => (J pos, pos)) ∧
          ∀ pos ∈ (treeVertices (F.adjoinWire Wd).slotAct (Bend.readAll t) ℓ.2.1).map TreeVertex.positions,
            V.IsMarginalBlock proj pass (treeSel (F.adjoinWire Wd).slotAct ((F.adjoinWire Wd).pieceOfTable pa)
                (Bend.readAll t) ℓ.2.1) pos
              (𝒲.treeSpinorAt Ch (ρ e) (treeSel (F.adjoinWire Wd).slotAct
                ((F.adjoinWire Wd).pieceOfTable pa) (Bend.readAll t) ℓ.2.1) (Bend.readAll t) ℓ.2.1) (J pos) ∧
            ∃ b₀ : Fin T.count, J pos = ι (Fin.castAdd (Fintype.card (BoundedWord V.pieces bound)) b₀) ∧
              T.member b₀ = e.1)
    (hprint : ∀ (e : AtomsBelow 𝒲 c₀) {w : List (Fin (F.adjoinWire Wd).letters)}
      (t : Expr (F.adjoinWire Wd).signature [] w) (c : Expr (F.adjoinWire Wd).signature w []),
      WembDom Wd lawsF P t c → ∀ (ht : Bend.IsFlatTreeState t) (hc : IsCapSystem c),
      (F.adjoinWire Wd).CapsNatural (adjoinWire_laws lawsF hWd) c → (F.adjoinWire Wd).CapsUse Q c →
      ∀ (ℓ : Expr.Labels (F.adjoinWire Wd).Perms (F.adjoinWire Wd).readerCount (Expr.comp (Bend.readAll t) c))
        (j : ℕ), j < (F.adjoinWire Wd).capCount c → (F.adjoinWire Wd).topLabel _ ℓ = 1 →
        (F.adjoinWire Wd).lastLab (Expr.comp (Bend.readAll t) c) ℓ (j + 1) = 1 →
        (∃ s, (F.adjoinWire Wd).spineNZ (adjoinWire_laws lawsF hWd) (Expr.comp (Bend.readAll t) c) ℓ
          ((F.adjoinWire Wd).cutStart e.1.1 s) (j + 1)) →
        CapChainPrints Ch e.1 (ρT e.1).op
            (fun i => Jcx e ⟨w, Bend.readAll t, c, Bend.readAll_flat ht, hc, ℓ.1, ℓ.2.1, ℓ.2.2⟩ i) c ℓ.2.2
            (treeSel (F.adjoinWire Wd).slotAct ((F.adjoinWire Wd).pieceOfTable pa) (Bend.readAll t) ℓ.2.1) j ∧
          ∀ i < j, ∃ b₀ : Fin T.count,
            Jcx e ⟨w, Bend.readAll t, c, Bend.readAll_flat ht, hc, ℓ.1, ℓ.2.1, ℓ.2.2⟩ i =
              ι (Fin.castAdd (Fintype.card (BoundedWord V.pieces bound)) b₀) ∧ T.member b₀ = e.1) :
    ∀ a : AtomsBelow 𝒲 c₀,
      V.CapWindowStatesAt (windowReadingFused 𝒲 V Ch c₀ hL ρ hρ)
        (leftOfSel (wembSel Wd (F.pieceOfTable pieceAt))) (wembSel Wd (F.pieceOfTable pieceAt))
        (WembDom Wd lawsF P)
        (V.windowPairSel (wembSel Wd (F.pieceOfTable pieceAt)) Jx Jcx (V.blockStepOf T ι)) Q a := by
  refine capWindowStatesAt_wire hWd hL ρ hρ pieceAt pa hpa P Q hQ T hρT hFa hFb hρop hA hTS ι hsites hcoeff hp hlsupp
    hT8 hw3 hrf hreach hzC hzs hzz hez hfix Jx Jcx ?_ hprint
  intro e w t c hd ht hc hnat hQc ℓ j hj htop hlast hnz
  have hU₀ := treeSel_pieceOfTable_map_of_wembDom Wd pa pieceAt hpa hpb hd ℓ.2.1
  have htm := (ocut_spinePrefix_ne_zero_of_spineNZ (hQc.mono hQ).is_cap_system hnat ℓ j hj.le htop hlast hnz).1
  have hT0 := WholeLifts.ocut_tree_ne_zero_of_spineNZ (hQc.mono hQ) hnat ℓ j hj.le htop hlast hnz
  obtain ⟨J, hJt, hJ⟩ := hJx e t c hd ht hc hnat hQc ℓ j hj htop hlast hnz
  obtain ⟨x₀, c₁, hx₀, hc₁, hD₀, htree⟩ := WholeLifts.treeBase_of_marginals hL ρ hρ T hρT hFa hFb hρop hpar hA hTS ι
    hsites hcoeff hlsupp hT8 hreach hneu e _ hU₀ (Bend.readAll_flat ht) ℓ.2.1 htm hzC (hez e)
    (hfix t c hd ℓ hU₀) hT0 (fun n => Jx e ⟨w, Bend.readAll t, c, Bend.readAll_flat ht, hc, ℓ.1, ℓ.2.1, ℓ.2.2⟩ n)
    J hJt hJ
  exact ⟨hU₀, x₀, c₁, hx₀, hc₁, hD₀, htree⟩

end SymPlGH.Evaluation.Odd.Record
