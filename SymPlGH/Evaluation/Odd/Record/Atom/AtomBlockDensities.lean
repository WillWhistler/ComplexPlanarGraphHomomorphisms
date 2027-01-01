module

public import SymPlGH.Evaluation.Odd.Record.Atom.AtomBlockProduct
public import SymPlGH.Evaluation.Odd.Record.HullTreeForm
public import SymPlGH.Evaluation.Odd.Record.HullMarginalTest
public import SymPlGH.Evaluation.Odd.Record.PhaseActionAtoms
public import SymPlGH.Evaluation.Odd.Record.Atom.AtomPhaseDataOf
public import SymPlGH.Evaluation.Odd.Record.Whole.WholeAlgebraicReading

@[expose] public section

attribute [local simp] Function.swap

/-!
# The block densities of the tree states at an atom

Lemma 15.23 (for `u ≠ 0` the density, normalised to a projection, is a pure neutral state
of `H_T` that factors as a product of pure densities over the groups of external positions of the single
vertices; up to a scalar each block density is an actual neutral state lying on one of finitely many rays),
Lemma 15.24 (these rays are among the finite list of the realisation; the spanning vectors).

At the member of an atom `e` below the corner `c₀` of the action of the whole lifts, the charts being those of the
readers cut by `c₀`: for a tree state with term `T`, the compressed density at the member is the cut of the density of
the reader term `v = Θ_U T` (`stateDensity_atomMember_eq`). When it is not zero, the bent density of `v` cut by `e`,
divided by its unit trace `c`, is a state at `e` whose reading is the density of the unit spinor `F` of the tree state;
at every group of the vertices a block of the table stored at `e` reads the marginal of `F`, and the product of these
stored blocks is a diagram of the generators of the table at `e` (`StoredTable.exists_diag_densL`), so by faithfulness
the normalized bent density is that diagram. The index of the marginal of every group (`VerShared.marginalIdx` at the
unit spinors at `e`) then gives the block density statement at the member with its domain (`densityAtBlocksAt_tree`).
Two blocks reading the marginal of one group of a unit block form are proportional by a unit
(`VerShared.exists_unit_smul_of_isMarginalBlock`), and the stored column of a projection is canonical
(`StoredTable.coeff_eq_of_ray`), so when the density is not zero every block of the indices has zero coefficients or
those of a block stored at `e` (`StoredTable.atBlock_of_isMarginal`). -/

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open scoped Kronecker
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Evaluation.Odd.Overlap (SiteMatrix sgn)
open RecordDatum Bend HullProduct

namespace VerShared

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {V : VerShared R laws}
  {proj : R.LetterProjections V.base} {pass : R.Passages V.base}

/-- **Two blocks reading one marginal of a unit block form are proportional** (Lemma 15.23, the Cauchy–Schwarz case):
at a group of a spinor of squared norm one in block form on a built family, two blocks reading the marginal of the
group have one word, and the coefficients of one are a unit multiple of those of the other. -/
theorem exists_unit_smul_of_isMarginalBlock (U : List (Fin V.pieces)) {ps : List (List ℕ)} (hB : Built U.length ps)
    (bl : List ((List ℕ → ℂ) × List ℕ)) (hbl : bl.map Prod.snd = ps)
    (hhom : ∀ B ∈ bl, HomogAt V.spin V.parity U B.2 B.1) (F : List ℕ → ℂ)
    (hF : ∀ s : WordIdx V.spin U, F (wordIdxNats s) = blkProd (wordProfile V.parity U) bl (wordIdxNats s))
    (hn1 : nsq V.spin U F = 1) {pos : List ℕ} (hpos : pos ∈ ps) {b b' : Fin V.blockCount}
    (hb : V.IsMarginalBlock proj pass U pos F b) (hb' : V.IsMarginalBlock proj pass U pos F b') :
    V.blockSites b' = V.blockSites b ∧ ∃ κ : ℂ, κ * star κ = 1 ∧
      ∀ w : WordIdx V.spin (V.blockSites b), V.blockCoeff b' (wordIdxNats w) = κ * V.blockCoeff b (wordIdxNats w) := by
  obtain ⟨B, hBm, rfl⟩ := List.mem_map.mp (hbl ▸ hpos)
  obtain ⟨n, hn, rfl⟩ := List.getElem_of_mem hBm
  have hm : bl[n].2 ∈ ps := hpos
  have hsites : V.blockSites b = V.blockSites b' :=
    (V.lettersAt_eq_of_fit proj pass U _ _ hb.1).symm.trans (V.lettersAt_eq_of_fit proj pass U _ _ hb'.1)
  have hmask : maskW (V.gensWith proj pass) U (maskOf U.length bl[n].2) = V.blockSites b := by
    rw [maskW_maskOf (V.gensWith proj pass) U _ (hB.sorted _ hm) (hB.lt _ hm)]
    exact V.lettersAt_eq_of_fit proj pass U _ _ hb.1
  have hsplit : bl = bl.take n ++ bl[n] :: bl.drop (n + 1) := by
    rw [← List.drop_eq_getElem_cons hn, List.take_append_drop]
  have hbl' : (bl.take n ++ bl[n] :: bl.drop (n + 1)).map Prod.snd = ps := by rw [← hsplit, hbl]
  have hhom' : ∀ B ∈ bl.take n ++ bl[n] :: bl.drop (n + 1), HomogAt V.spin V.parity U B.2 B.1 := by
    rw [← hsplit]; exact hhom
  have hF' : ∀ s : WordIdx V.spin U, F (wordIdxNats s) =
      1 * blkProd (wordProfile V.parity U) (bl.take n ++ bl[n] :: bl.drop (n + 1)) (wordIdxNats s) := fun s => by
    rw [one_mul, ← hsplit]; exact hF s
  have hnF : nsq V.spin U F ≠ 0 := by rw [hn1]; exact one_ne_zero
  obtain ⟨ov, -, h₁⟩ := overlap_of_margPair (G := V.gensWith proj pass) V.spin_pos hB U rfl _ _ bl[n] hbl'
    hhom' 1 F hF' hnF (V.blockCoeff b) (by rw [hmask]; exact hb.2.1) hb.2.2
  obtain ⟨ov', hov', h₂⟩ := overlap_of_margPair (G := V.gensWith proj pass) V.spin_pos hB U rfl _ _ bl[n] hbl'
    hhom' 1 F hF' hnF (V.blockCoeff b') (by rw [hmask, hsites]; exact hb'.2.1) hb'.2.2
  rw [hmask] at h₁ h₂
  have hκ : ∀ w : WordIdx V.spin (V.blockSites b),
      V.blockCoeff b' (wordIdxNats w) = ov / ov' * V.blockCoeff b (wordIdxNats w) := fun w => by
    rw [div_mul_eq_mul_div, eq_div_iff hov', mul_comm]
    exact ((h₁ w).symm.trans (h₂ w)).symm
  refine ⟨hsites.symm, ov / ov', ?_, hκ⟩
  have hn : nsq V.spin (V.blockSites b) (V.blockCoeff b') =
      ov / ov' * star (ov / ov') * nsq V.spin (V.blockSites b) (V.blockCoeff b) := by
    rw [← nsq_mul]
    unfold nsq
    exact Finset.sum_congr rfl fun w _ => by rw [hκ w]
  have h1' := hb'.2.1
  rw [← hsites] at h1'
  rw [h1', hb.2.1, mul_one] at hn
  exact hn.symm

end VerShared

namespace RecordDatum.WholeLifts

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {W : R.WholeLifts laws}
  {S : VerShared R laws} {c₀ : R.Reg → L.K} {Ch : W.LocalCharts (cutReaders R c₀ S.reader)}

/-- **The compressed density at the member of an atom is the cut density of the reader state**
(Lemmas 15.23 and 15.24, the spanning vectors): for every state `f` of a word of pieces, twisted and
linear on both sides,
`P_U (e f f^*) P_U = e (v v^*)` for `v = Θ_U f`, `Θ_U` the readers cut by `c₀`, at an atom `e` below `c₀`. -/
theorem stateDensity_atomMember_eq (hW : W.Laws) (hsplit : W.Split) (e : W.Atom)
    (he : R.prod e.1 c₀ = e.1) (ρe : W.AtomReading Ch.ty S.spin S.parity e) (hρe : ρe.Laws) (hc₀ : R.IsCentral c₀)
    (hc₀i : R.prod c₀ c₀ = c₀) (hpass : ∀ a, ocut R c₀ (S.reader a) = rcut laws c₀ (S.reader a))
    (U : List (Fin S.pieces)) {f : R.OMap [] (U.map S.base)} {g : R.Perms}
    (hft : R.Twisted laws g (atUnit (R.regAlgebra laws) f)) (hfl : R.OLin laws f) :
    (atomMember S Ch c₀ hW hsplit e he ρe hρe).stateDensity U f =
      ocut R e.1 (ocomp laws (ocomp laws (readerWord laws (cutReaders R c₀ S.reader) U) f)
        (oadj laws (ocomp laws (readerWord laws (cutReaders R c₀ S.reader) U) f))) := by
  have hec : R.IsCentral e.1 := e.2.1.1
  have hRW := obimod_readerWord_of laws S.obimod_reader U
  set P := pieceProj laws S.reader e.1 U with hPdef
  -- the cut reader state is the cut of the reader state
  have hv : ocut R e.1 (ocomp laws (readerWord laws (cutReaders R c₀ S.reader) U) f) =
      ocut R e.1 (ocomp laws (readerWord laws S.reader U) f) := by
    rw [ocut_ocomp, ocut_readerWord_cutReaders hc₀ hc₀i S.obimod_reader hpass he U, ← ocut_ocomp]
  -- the projection applied to the state is the cut reader state
  have hPT : ocomp laws P f = ocut R e.1 (ocomp laws (readerWord laws S.reader U) f) := by
    show ocomp laws (ocut R e.1 (readerWord laws S.reader U)) f = _
    rw [← ocut_ocomp]
  -- the projection absorbs the cut of the state
  have hfixP : ocomp laws P (ocut R e.1 f) = ocomp laws P f := by
    show ocomp laws (ocut R e.1 (readerWord laws S.reader U)) (ocut R e.1 f) =
      ocomp laws (ocut R e.1 (readerWord laws S.reader U)) f
    rw [← ocut_ocomp, ocomp_ocut_right laws hec _ _ hRW.1 hRW.2.1, ocut_ocut laws, e.2.2.2.1, ← ocut_ocomp]
  have hPa : oadj laws P = P := by
    show oadj laws (ocut R e.1 (readerWord laws S.reader U)) = ocut R e.1 (readerWord laws S.reader U)
    rw [oadj_ocut laws hec _ hRW.2.1, e.2.2.1, oadj_readerWord_of S.obimod_reader S.oadj_reader U]
  have hTP : ocomp laws (oadj laws f) P = oadj laws (ocomp laws P f) := by
    rw [oadj_ocomp, hPa]
  -- the densities of a twisted state cut at an atom
  have hrv := readerMap_props (rd := cutReaders R c₀ S.reader) (obimod_cutReaders hc₀ S.obimod_reader)
    (cutReaders_idem hc₀ hc₀i S.obimod_reader S.reader_idem) U hft hfl
  have he₀ : R.IsCentral (R.slotAction g⁻¹ *ᵥ e.1) := PhaseMember.isCentral_slotAction laws _ hec
  have hee : R.prod (R.slotAction g⁻¹ *ᵥ e.1) (R.slotAction g⁻¹ *ᵥ e.1) = R.slotAction g⁻¹ *ᵥ e.1 := by
    rw [← R.slotAction_prod laws, e.2.2.2.1]
  have hes : R.star (R.slotAction g⁻¹ *ᵥ e.1) = R.slotAction g⁻¹ *ᵥ e.1 := by
    rw [← R.slotAction_star laws, e.2.2.1]
  have hge : R.slotAction g *ᵥ (R.slotAction g⁻¹ *ᵥ e.1) = e.1 := PhaseMember.slotAction_inv_cancel laws _ e.1
  have hdv := ocut_density_twisted _ hrv.1 hrv.2.2.1 he₀ hee hes
  rw [hge] at hdv
  rw [hdv, hv, ← hPT]
  show ocomp laws P (ocomp laws (ocut R e.1 (ocomp laws f (oadj laws f))) P) = _
  generalize hQ : ocomp laws P f = Q at hTP hfixP ⊢
  rw [ocut_ocomp, ← ocomp_assoc, hTP, ocomp_assoc, hfixP]

/-- **A cut density of trace zero vanishes** (Lemma 15.17: the trace form is positive). -/
theorem ocut_density_eq_zero_of_densTrace {V : VerShared R laws} {rd : R.PieceReaders V.base}
    (U : List (Fin V.pieces)) (f : R.OMap [] (U.map V.base)) (e : W.Atom) (h0 : densTrace laws rd e U f = 0) :
    ocut R e.1 (ocomp laws (ocomp laws (readerWord laws rd U) f) (oadj laws (ocomp laws (readerWord laws rd U) f))) =
      0 := by
  set v := ocomp laws (readerWord laws rd U) f with hv
  set E := R.leftMul e.1 ⊗ₖ (1 : Matrix (WordIdx R.letterDim (U.map V.base)) (WordIdx R.letterDim (U.map V.base)) L.K)
    with hE
  have hEE : R.adj E * E = E := by
    rw [hE, R.adj_kron_one, adj_leftMul' laws, e.2.2.1, ← Matrix.mul_kronecker_mul, Matrix.mul_one,
      leftMul_mul_leftMul laws, e.2.2.2.1]
  have hdens : atUnit (R.regAlgebra laws) (ocut R e.1 (ocomp laws v (oadj laws v))) =
      E * (atUnit (R.regAlgebra laws) v * R.adj (atUnit (R.regAlgebra laws) v)) := by
    rw [atUnit_ocut, atUnit_ocomp, atUnit_oadj]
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
  have hl : R.LeftLinear (ocut R e.1 (ocomp laws v (oadj laws v))) :=
    leftLinear_ocut_central laws e.2.1.1 (R.leftLinear_compNode laws (R.leftLinear_compNode laws
      (leftLinear_readerWord rd U) _) _)
  rw [R.eq_leftExtend_atUnit laws hl, hd0, R.leftExtend_zero laws]

/-- **Two stored blocks on one word with one ray have the same coefficients** (the stored column of a projection is
canonical). -/
theorem StoredTable.coeff_eq_of_ray {q : ℕ} {CL : RecordCodeLegs R laws q} {X : LegGens R q} {p : ℕ}
    {base : Fin p → Fin R.letters} {rd : R.PieceReaders base} {Ch' : W.LocalCharts rd} {sp : Fin p → ℕ}
    {par : W.Atom → Fin p → ℕ → ZMod 2} {ρ' : ∀ e : W.Atom, W.AtomReading Ch'.ty sp (par e) e} {bound : ℕ}
    {F : W.Atom → Prop} (T : W.StoredTable CL X Ch' sp par ρ' bound F) (hρ : ∀ e, F e → (ρ' e).Laws) (hW : W.Laws)
    {b b' : Fin T.count} (hs : T.sites b = T.sites b')
    (h : vecMulVec (fun s : WordIdx sp (T.sites b) => T.coeff b (wordIdxNats s))
        (Star.star fun s : WordIdx sp (T.sites b) => T.coeff b (wordIdxNats s)) =
      vecMulVec (fun s : WordIdx sp (T.sites b) => T.coeff b' (wordIdxNats s))
        (Star.star fun s : WordIdx sp (T.sites b) => T.coeff b' (wordIdxNats s))) : T.coeff b = T.coeff b' := by
  have hc' := T.coeff_canon hρ hW b'
  have hoff' := T.coeff_off b'
  rw [← hs] at hc' hoff'
  have hcol : (fun s : WordIdx sp (T.sites b) => T.coeff b (wordIdxNats s)) =
      fun s : WordIdx sp (T.sites b) => T.coeff b' (wordIdxNats s) := by
    rw [T.coeff_canon hρ hW b, h, ← hc']
  funext l
  by_cases hl : ∃ s : WordIdx sp (T.sites b), wordIdxNats s = l
  · obtain ⟨s, rfl⟩ := hl
    exact congrFun hcol s
  · push Not at hl
    rw [T.coeff_off b l hl, hoff' l hl]


/-- **A block reading the marginal of a group read by a block stored at an atom is stored at the atom**
(Section 15): in the fitted table, a block reading the marginal at a group of a unit block form, the
group being read by a stored block at `e`, has zero coefficients or the word and the coefficients of a block stored at
`e`. -/
theorem StoredTable.atBlock_of_isMarginal {q : ℕ} {CL : RecordCodeLegs R laws q} {X : LegGens R q}
    {ρ : ∀ k : W.Atom, W.AtomReading Ch.ty S.spin S.parity k} {bound : ℕ} {Fa : W.Atom → Prop}
    {proj : R.LetterProjections S.base} {pass : R.Passages S.base}
    (T : W.StoredTable CL X Ch S.spin (fun _ => S.parity) ρ bound Fa) (ι : Fin T.fitCount ≃ Fin S.blockCount)
    (hsites : ∀ b, S.blockSites (ι b) = T.fitSites b) (hcoeff : ∀ b, S.blockCoeff (ι b) = T.fitCoeff b)
    (hW : W.Laws) (hρ : ∀ k, Fa k → (ρ k).Laws) (e : W.Atom) (U : List (Fin S.pieces)) {ps : List (List ℕ)}
    (hB : Built U.length ps) (bl : List ((List ℕ → ℂ) × List ℕ)) (hbl : bl.map Prod.snd = ps)
    (hhom : ∀ B ∈ bl, HomogAt S.spin S.parity U B.2 B.1) (F : List ℕ → ℂ)
    (hF : ∀ s : WordIdx S.spin U, F (wordIdxNats s) = blkProd (wordProfile S.parity U) bl (wordIdxNats s))
    (hn1 : nsq S.spin U F = 1) {pos : List ℕ} (hpos : pos ∈ ps) {J : Fin S.blockCount}
    (hJ : S.IsMarginalBlock proj pass U pos F J) {b : Fin T.count} (hbe : T.member b = e)
    (hb : S.IsMarginalBlock proj pass U pos F (ι (Fin.castAdd (Fintype.card (BoundedWord S.pieces bound)) b))) :
    T.AtBlock e J := by
  obtain ⟨j, rfl⟩ := ι.surjective J
  obtain ⟨hs, κ, hκ, hc⟩ := S.exists_unit_smul_of_isMarginalBlock U hB bl hbl hhom F hF hn1 hpos hb hJ
  rw [hsites j, hsites (Fin.castAdd _ b), T.fitSites_castAdd] at hs
  rw [hsites (Fin.castAdd _ b), T.fitSites_castAdd, hcoeff j, hcoeff (Fin.castAdd _ b), T.fitCoeff_castAdd] at hc
  refine Fin.addCases (motive := fun j => T.fitSites j = T.sites b →
    (∀ w : WordIdx S.spin (T.sites b), T.fitCoeff j (wordIdxNats w) = κ * T.coeff b (wordIdxNats w)) →
      T.AtBlock e (ι j)) (fun b' hs' hc' => ?_) (fun i _ _ => ?_) j hs hc
  · rw [T.fitSites_castAdd] at hs'
    simp only [T.fitCoeff_castAdd] at hc'
    have hvv : vecMulVec (fun s : WordIdx S.spin (T.sites b) => T.coeff b (wordIdxNats s))
          (Star.star fun s : WordIdx S.spin (T.sites b) => T.coeff b (wordIdxNats s)) =
        vecMulVec (fun s : WordIdx S.spin (T.sites b) => T.coeff b' (wordIdxNats s))
          (Star.star fun s : WordIdx S.spin (T.sites b) => T.coeff b' (wordIdxNats s)) := by
      ext s s'
      simp only [vecMulVec_apply, Pi.star_apply, hc', star_mul']
      linear_combination (-(T.coeff b (wordIdxNats s) * Star.star (T.coeff b (wordIdxNats s')))) * hκ
    have hcb := T.coeff_eq_of_ray hρ hW hs'.symm hvv
    refine Or.inr ⟨b, hbe, ?_, fun l => ?_⟩
    · rw [hsites, T.fitSites_castAdd, hs']
    · rw [hcoeff, T.fitCoeff_castAdd, hcb]
  · exact Or.inl fun l => by rw [hcoeff, T.fitCoeff_natAdd]

section Tree

variable {q : ℕ} {CL : RecordCodeLegs R laws q} {X : LegGens R q}
  {ρ : ∀ k : W.Atom, W.AtomReading Ch.ty S.spin S.parity k} {bound : ℕ} {Fa : W.Atom → Prop}

open Phase in
/-- **(Section 15) for the tree states at the member of an atom** (Section 15): for a tree state
without grows on a word of pieces, at the member of an atom `e` below the corner `c₀` in the family `Fa` of lawful
readings closed along the words, the blocks of the marginal indices of the unit spinors at `e` fit the pieces, the
compressed density is the action of a multiple of a state of the span of the diagrams of the stored blocks at `e` whose
reading, when the multiple is not zero, is the density of the product of the blocks; when the density is not zero, every
block is a block of zero coefficients or a block stored at `e`. -/
theorem densityAtBlocksAt_tree (proj : R.LetterProjections S.base) (pass : R.Passages S.base)
    (T : W.StoredTable CL X Ch S.spin (fun _ => S.parity) ρ bound Fa) (ι : Fin T.fitCount ≃ Fin S.blockCount)
    (hsites : ∀ b, S.blockSites (ι b) = T.fitSites b) (hcoeff : ∀ b, S.blockCoeff (ι b) = T.fitCoeff b)
    (hA : W.CarriesActual CL X Ch) (hW : W.Laws) (hC : Ch.Laws) (hRd : W.ReaderLaws (cutReaders R c₀ S.reader))
    (hc₀ : R.IsCentral c₀) (hc₀i : R.prod c₀ c₀ = c₀) (hc₀s : R.star c₀ = c₀)
    (hpass : ∀ a, ocut R c₀ (S.reader a) = rcut laws c₀ (S.reader a)) (snake : R.Snake) (hb : R.StandardBends)
    (hlsupp : ∀ (a : Fin S.pieces) (e : W.Atom), W.reach (cutReaders R c₀ S.reader) a e ≠ none →
      R.prod e.1 (Ch.leftSupp a) = e.1)
    (hmul : ∀ (U : List (Fin S.pieces)) {x y : R.OMap [] (W.wword (U.map Ch.ty))}, R.OBimod laws x →
      R.OBimod laws y → W.act Ch U (W.stateMul (U.map Ch.ty) x y) = ocomp laws (W.act Ch U x) (W.act Ch U y))
    (htrp : ∀ (L' : List (Fin S.pieces)) {e k : W.Atom}, W.trm (cutReaders R c₀ S.reader) e L' = some k →
      ∀ {U U' : List W.T} {f : R.OMap (W.wword U) (W.wword U')}, W.NeutralMap f → ocut R k.1 f = f →
        W.NeutralMap (W.transportPath Ch L' f) ∧ ocut R e.1 (W.transportPath Ch L' f) = W.transportPath Ch L' f ∧
          ocomp laws (W.rpassWord (cutReaders R c₀ S.reader) L' U')
              (otensor laws (W.transportPath Ch L' f) (readerWord laws (cutReaders R c₀ S.reader) L')) =
            ocomp laws (otensor laws (readerWord laws (cutReaders R c₀ S.reader) L') f)
              (W.rpassWord (cutReaders R c₀ S.reader) L' U))
    (hTS : W.TransportStateLaws Ch) (hρ : ∀ k, Fa k → (ρ k).Laws)
    (hFa : ∀ (L' : List (Fin S.pieces)) {k k' : W.Atom}, Fa k → W.trm (cutReaders R c₀ S.reader) k L' = some k' →
      Fa k')
    (hneu : ∀ (M : List (Fin S.pieces)) (t' : Expr R.signature [] (M.map S.base)), IsFlatTreeState t' →
      ∀ ℓ', W.NeutralMap (U := []) (W.bentTree Ch M t' ℓ'))
    (hreach : ∀ (a : Fin S.pieces) (e : W.Atom), ocut R e.1 (cutReaders R c₀ S.reader a) ≠ 0 →
      W.reach (cutReaders R c₀ S.reader) a e ≠ none)
    (hgrp : ∀ {w : List (Fin R.letters)} (t : Expr R.signature [] w), IsFlatTreeState t →
      ∀ ℓ : Expr.Labels R.Perms R.readerCount t, ∀ v ∈ treeVertices R.slotAct t ℓ, v.positions.length ≤ bound)
    (hsplit : W.Split) (e : W.Atom) (he : R.prod e.1 c₀ = e.1) (hFe : Fa e) (b₀ : Fin S.blockCount)
    (U : List (Fin S.pieces)) {w : List (Fin R.letters)} (hU : U.map S.base = w)
    (t : Expr R.signature [] w) (ht : IsFlatTreeState t) (ℓ : Expr.Labels R.Perms R.readerCount t) :
    (atomMember S Ch c₀ hW hsplit e he (ρ e) (hρ e hFe)).DensityAtBlocksAt
        (fun M => SetLike.coe (genSpan (T.genDataAt e).gens e.1 [] M)) U hU t ℓ
        (S.blocksIdx (S.marginalIdx proj pass b₀ (W.treeSpinorAt Ch (ρ e))) U t ℓ) ∧
      ((atomMember S Ch c₀ hW hsplit e he (ρ e) (hρ e hFe)).stateDensity U (ocast R rfl hU.symm (termOf R laws t ℓ))
          ≠ 0 → ∀ kp ∈ S.blocksIdx (S.marginalIdx proj pass b₀ (W.treeSpinorAt Ch (ρ e))) U t ℓ, T.AtBlock e kp.1) := by
  classical
  subst hU
  simp only [ocast_rfl]
  have hrb := obimod_cutReaders hc₀ S.obimod_reader
  have hri := cutReaders_idem hc₀ hc₀i S.obimod_reader S.reader_idem
  have hra := cutReaders_adj hc₀ S.obimod_reader hc₀s S.oadj_reader
  have hρe := hρ e hFe
  set f := termOf R laws t ℓ with hfdef
  set ps := (treeVertices R.slotAct t ℓ).map TreeVertex.positions with hps
  set Fsp := W.treeSpinorAt Ch (ρ e) with hFsp
  set Jt := S.marginalIdx proj pass b₀ Fsp with hJt
  have hB : Built U.length ps := by
    have h := built_treeVertices (act := R.slotAct) ht ℓ
    rwa [List.length_map] at h
  have hvp : ∀ n (hn : n < (treeVertices R.slotAct t ℓ).length),
      VerificationData.vertexPositions t ℓ n = ((treeVertices R.slotAct t ℓ)[n]).positions := fun n hn => by
    simp [VerificationData.vertexPositions, List.getElem?_eq_getElem hn]
  have hmem : ∀ n (hn : n < (treeVertices R.slotAct t ℓ).length), ((treeVertices R.slotAct t ℓ)[n]).positions ∈ ps :=
    fun n hn => List.mem_map_of_mem (List.getElem_mem hn)
  -- every group has a fitting block of the table
  have hfitEx : ∀ pos ∈ ps, ∃ b, pos.map (fun q => U[q]?) = (S.blockSites b).map some := by
    intro pos hpos
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hpos
    have hlt : ∀ q ∈ v.positions, q < U.length := fun q hq => hB.lt _ hpos q hq
    obtain ⟨b, hbs⟩ := T.fitSites_of_le (v.positions.filterMap fun q => U[q]?)
      ((List.length_filterMap_le _ _).trans (hgrp t ht ℓ v hv))
    exact ⟨ι b, by rw [hsites, hbs]; exact map_getElem?_eq_filterMap U _ hlt⟩
  have hfit : ∀ kp ∈ S.blocksIdx Jt U t ℓ, kp.2.map (fun q => U[q]?) = (S.blockSites kp.1).map some := by
    intro kp hkp
    obtain ⟨n, hn, rfl⟩ := List.mem_mapIdx.mp hkp
    have h := S.marginalIdx_fit (proj := proj) (pass := pass) b₀ Fsp U t ℓ n
      (by rw [hvp n hn]; exact hfitEx _ (hmem n hn))
    rw [hvp n hn] at h
    exact h
  -- the cut density is the cut density of the reader term
  have hft := twisted_termOf (R := R) (laws := laws) t ℓ
  have hfl := olin_termOf laws t ℓ
  have hden := stateDensity_atomMember_eq hW hsplit e he (ρ e) hρe hc₀ hc₀i hpass U hft hfl
  by_cases hD : densTrace laws (cutReaders R c₀ S.reader) e U f = 0
  · -- a zero density
    have h0 := ocut_density_eq_zero_of_densTrace U f e hD
    refine ⟨⟨0, hfit, 0, Submodule.zero_mem _, Submodule.zero_mem _, ?_, fun h => absurd rfl h⟩,
      fun hne => absurd (hden.trans h0) hne⟩
    rw [zero_smul, map_zero]
    exact (hden.trans h0).symm
  -- the unit spinor at the atom
  have hex : ∃ F, W.UnitSpinorAt Ch (ρ e) U f ps F :=
    exists_unitSpinorAt_tree hA hW hC hRd hrb hri hra snake hb hlsupp hmul htrp hTS ρ hρ hFa hneu hreach U ht ℓ
      hFe rfl hD
  have hFeq : Fsp U t ℓ = W.spinorOf Ch (ρ e) U f ps := treeSpinorAt_eq (ρ e) U rfl t ℓ
  obtain ⟨c, hc0, hc, hop, hn1, bl, hbl, hhom, hFbl⟩ := unitSpinorAt_spinorOf (ρ e) U f ps hex
  set F := W.spinorOf Ch (ρ e) U f ps with hFdef
  have hN := hneu U t ht ℓ
  have hxN : W.NeutralAt e (U := []) (ocut R e.1 (W.bentOf Ch U f)) :=
    ⟨neutralMap_ocut hW e.2.1 hN, ocut_ocut_atom e _⟩
  set y := c⁻¹ • ocut R e.1 (W.bentOf Ch U f) with hydef
  have hyN : W.NeutralAt e (U := []) y :=
    ⟨neutralMap_smul _ hxN.1, (ocut_smul _ _ _).trans (congrArg (c⁻¹ • ·) hxN.2)⟩
  -- the reading of the normalized state is the density of the unit spinor
  have hωy : (ρ e).omega [] U (cplx y) = spinorDensity (spin := S.spin) (parity := S.parity) U
      (fun s => F (wordIdxNats s)) := by
    have hcy : cplx y = L.complexEmbedding c⁻¹ • cplx (R.ocut e.1 (W.bentOf Ch U f)) := by
      rw [hydef]
      exact cplx_smul _ _
    erw [hcy, map_smul, omega_eq_of_op (ρ e) U _ _ hop]
    rw [smul_smul, ← map_mul, inv_mul_cancel₀ hc0, map_one, one_smul]
  -- at every group a block stored at the atom reads the marginal of the unit spinor
  have hgroup : ∀ n (hn : n < (treeVertices R.slotAct t ℓ).length), ∃ b : Fin T.count, T.member b = e ∧
      ((treeVertices R.slotAct t ℓ)[n]).positions.map (fun q => U[q]?) = (T.sites b).map some ∧
      S.IsMarginalBlock proj pass U ((treeVertices R.slotAct t ℓ)[n]).positions F
        (ι (Fin.castAdd (Fintype.card (BoundedWord S.pieces bound)) b)) := by
    intro n hn
    have hsort := hB.sorted _ (hmem n hn)
    have hlt : ∀ q ∈ ((treeVertices R.slotAct t ℓ)[n]).positions, q < U.length := fun q hq =>
      hB.lt _ (hmem n hn) q hq
    have hexn := exists_normProj_vertexMarginal (proj := proj) (pass := pass) hA hW hC hrb hra
      hρe rfl U ht ℓ hN hc0 bl hbl hhom (by rw [← hFbl]; exact hn1) (by rw [← hFbl]; exact hop) n hn
    rw [hvp n hn] at hexn
    obtain ⟨yn, hNP, hmarg⟩ := hexn
    have hMw : maskW (S.gensWith proj pass) U (maskOf U.length ((treeVertices R.slotAct t ℓ)[n]).positions) =
        (((treeVertices R.slotAct t ℓ)[n]).positions.filterMap fun q => U[q]?) :=
      maskW_maskOf (S.gensWith proj pass) U _ hsort hlt
    have hbd : (maskW (S.gensWith proj pass) U
        (maskOf U.length ((treeVertices R.slotAct t ℓ)[n]).positions)).length ≤ bound := by
      rw [hMw]
      exact (List.length_filterMap_le _ _).trans (hgrp t ht ℓ _ (List.getElem_mem hn))
    obtain ⟨b, hbm, hbs, hbc, -, hbn⟩ := T.block_of_normProj hW hρ hFe hbd hNP
    refine ⟨b, hbm, ?_, ?_⟩
    · rw [hbs, hMw]
      exact map_getElem?_eq_filterMap U _ hlt
    · refine S.isMarginalBlock_of_marginal hsort hlt ?_ ?_ ?_
      · rw [hsites, T.fitSites_castAdd, hbs, hMw]
        exact map_getElem?_eq_filterMap U _ hlt
      · rw [hsites, hcoeff, T.fitSites_castAdd, T.fitCoeff_castAdd, hbs]
        exact hbn
      · rw [← hFbl] at hmarg
        rw [hmarg]
        congr 2
        funext s
        rw [hcoeff, T.fitCoeff_castAdd, hbc s]
  -- the index of every group reads the marginal
  have hJmarg : ∀ n (hn : n < (treeVertices R.slotAct t ℓ).length),
      S.IsMarginalBlock proj pass U ((treeVertices R.slotAct t ℓ)[n]).positions F (Jt U t ℓ n) := by
    intro n hn
    obtain ⟨b, -, -, hb⟩ := hgroup n hn
    have h := S.marginalIdx_isMarginal (proj := proj) (pass := pass) b₀ Fsp U t ℓ n
      (by rw [hvp n hn, hFeq]; exact ⟨_, hb⟩)
    rw [hvp n hn, hFeq] at h
    exact h
  -- the density of the unit spinor is the density of the product of the blocks
  have hdens : ∀ (tl : List ((List ℕ → ℂ) × List ℕ)), tl.map Prod.snd = ps →
      (∀ Tb ∈ tl, ∃ b, Tb.1 = S.blockCoeff b ∧ S.IsMarginalBlock proj pass U Tb.2 F b) →
      spinorDensity (spin := S.spin) (parity := S.parity) U (fun s => F (wordIdxNats s)) =
        spinorDensity (spin := S.spin) (parity := S.parity) U
          (fun s => blkProd (wordProfile S.parity U) tl (wordIdxNats s)) := fun tl hsnd hmg =>
    S.density_eq_storedBlocks (proj := proj) (pass := pass) U hB bl hbl hhom 1 F (fun s => by rw [one_mul, hFbl]) hn1 tl
      hsnd hmg
  -- the diagram of the stored blocks at the atom
  choose bf hbf using hgroup
  set blE : List (Fin T.count × List ℕ) := List.ofFn fun i : Fin (treeVertices R.slotAct t ℓ).length =>
    (bf i i.2, ((treeVertices R.slotAct t ℓ)[i]).positions) with hblE
  have hblE_snd : blE.map Prod.snd = ps := by
    rw [hblE, List.map_ofFn, hps]
    apply List.ext_getElem (by simp)
    intro i h1 h2
    simp
  have hblE_mem : ∀ kp ∈ blE, ∃ n, ∃ hn : n < (treeVertices R.slotAct t ℓ).length,
      kp = (bf n hn, ((treeVertices R.slotAct t ℓ)[n]).positions) := by
    intro kp hkp
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hkp
    exact ⟨i, i.2, rfl⟩
  obtain ⟨d, hd⟩ := T.exists_diag_densL e hB U rfl blE hblE_snd (fun kp hkp => by
    obtain ⟨n, hn, rfl⟩ := hblE_mem kp hkp
    exact ⟨(hbf n hn).1, (hbf n hn).2.1⟩)
  have hΓ := T.genDataAt_laws e
  have hωd := Diag.omega_phys_of_gens hW hΓ hρe (fun k => T.omega_ocut_state hW hρ e k) d
  have hblE_coeff : (blE.map fun kp => (T.coeff kp.1, kp.2)).map Prod.snd = ps := by
    rw [List.map_map]
    exact hblE_snd
  have hdE := hdens (blE.map fun kp => (T.coeff kp.1, kp.2)) hblE_coeff (fun Tb hTb => by
    obtain ⟨kp, hkp, rfl⟩ := List.mem_map.mp hTb
    obtain ⟨n, hn, rfl⟩ := hblE_mem kp hkp
    refine ⟨ι (Fin.castAdd (Fintype.card (BoundedWord S.pieces bound)) (bf n hn)), ?_, (hbf n hn).2.2⟩
    rw [hcoeff, T.fitCoeff_castAdd])
  have hhomE : ∀ B ∈ blE.map (fun kp => (T.coeff kp.1, kp.2)), HomogAt S.spin S.parity U B.2 B.1 := by
    intro B hB'
    obtain ⟨kp, hkp, rfl⟩ := List.mem_map.mp hB'
    obtain ⟨n, hn, rfl⟩ := hblE_mem kp hkp
    have h := S.homogAt_of_marginal (proj := proj) (pass := pass) U hB
      ⟨1, bl, hbl, hhom, fun s => by rw [one_mul, hFbl]⟩ hn1 (hmem n hn) (hbf n hn).2.2
    rwa [hcoeff, T.fitCoeff_castAdd] at h
  have hdom : y = d.phys e.1 := by
    refine AtomReading.op_injective hρe U hyN (neutralAt_phys_gens hW hΓ d) ?_
    show opOf U ((ρ e).omega [] U (cplx y)) = opOf U ((ρ e).omega [] U (cplx (d.phys e.1)))
    congr 1
    rw [hωy, hωd, hdE]
    ext z u
    obtain ⟨s, s', rfl⟩ : ∃ s s', z = siteIdx (parity := S.parity) s s' := ⟨_, _, (siteIdx_rowOf_colOf z).symm⟩
    rw [hd s s', spinorDensity_apply, rowOf_siteIdx, colOf_siteIdx, signExp_siteIdx,
      density_blkProd S.spin S.parity S.spin_pos hB U rfl _ hblE_coeff hhomE s s',
      List.map_map]
    rfl
  refine ⟨⟨c, hfit, y, hyN, by rw [hdom]; exact phys_mem_genSpan e.1 d, ?_, fun _ => ?_⟩, fun _ kp hkp => ?_⟩
  · show W.act Ch U (c • y) = _
    rw [hydef, smul_smul, mul_inv_cancel₀ hc0, one_smul, act_ocut_bentOf hW hC hRd hrb hri hra snake U hft hfl e]
    simp only [ocast_rfl]
    exact hden.symm
  · show (ρ e).omega [] U (cplx y) = _
    rw [hωy, hdens ((S.blocksIdx Jt U t ℓ).map fun kp => (S.blockCoeff kp.1, kp.2)) ?_ ?_]
    · congr 1
      funext s
      rw [blockProductC_eq_blkProd]
    · rw [List.map_map]
      show (S.blocksIdx Jt U t ℓ).map Prod.snd = ps
      unfold VerShared.blocksIdx treeBlockListP
      rw [hps]
      apply List.ext_getElem (by simp)
      intro i h1 h2
      simp
    · intro Tb hTb
      obtain ⟨kp, hkp, rfl⟩ := List.mem_map.mp hTb
      obtain ⟨n, hn, rfl⟩ := List.mem_mapIdx.mp hkp
      exact ⟨_, rfl, hJmarg n hn⟩
  · -- the blocks of the indices are zero or stored at the atom
    obtain ⟨n, hn, rfl⟩ := List.mem_mapIdx.mp hkp
    exact T.atBlock_of_isMarginal ι hsites hcoeff hW hρ e U hB bl hbl hhom F (fun s => by rw [hFbl]) hn1 (hmem n hn)
      (hJmarg n hn) (hbf n hn).1 (hbf n hn).2.2

end Tree

end RecordDatum.WholeLifts

end SymPlGH.Evaluation.Odd.Record
