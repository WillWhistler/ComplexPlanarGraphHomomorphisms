module

public import SymPlGH.Paper.Section15Theorem1520ClustersMarginals
public import SymPlGH.Evaluation.Odd.Record.Atom.AtomBlockDensities

/-!
# The form of one entry of a tree map at the member of an atom (Theorem 15.20, Steps 3–6)

At the member of an atom `e` below a corner `c₀`, the charts being those of the readers cut by `c₀`, let `t` be a
state of any shape on a word of pieces `U` whose term factors through the hull of every nonempty group of a built
family `ps` of groups of at most `bound` positions; for a tree map these are its nonempty clusters. The compressed
density of `t` at `e` is the cut density of its reader term (`stateDensity_atomMember_eq`). When it is not zero, the
bent density cut by `e`, divided by its unit trace `c`, is a state at `e` whose reading is the density of the unit
spinor `F` of the state (`exists_unitSpinorAt_hulls`); at every group a block of the table stored at `e` reads the
marginal of `F`, so the marginal index of the group reads it, and the density of `F` is the density of the product of
the blocks of the marginal indices. So the compressed density is the action of `c` times a state at `e` read as the
density of the product of the blocks of the marginal indices, which fit the groups, and every block is a block of zero
coefficients or a block stored at `e` (`blockData_hulls`).

* `clusterIdx`: the marginal index of a group against the unit spinor of a state at `e`;
* `hullClusterBlocks`: the groups with their marginal indices.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open RecordDatum Bend HullProduct

namespace RecordDatum.WholeLifts

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {W : R.WholeLifts laws}
  {S : VerShared R laws} {c₀ : R.Reg → L.K} {Ch : W.LocalCharts (cutReaders R c₀ S.reader)}

variable {q : ℕ} {CL : RecordCodeLegs R laws q} {X : LegGens R q}
  {ρ : ∀ k : W.Atom, W.AtomReading Ch.ty S.spin S.parity k} {bound : ℕ} {Fa : W.Atom → Prop}

variable (W Ch ρ) in
/-- **The marginal index of a group** (Theorem 15.20, Step 6): the first block whose test code against the unit spinor
of the state `f` at the atom `e`, at the groups `ps`, is `2`, the default `b₀` when there is none. -/
def clusterIdx (proj : R.LetterProjections S.base) (pass : R.Passages S.base) (b₀ : Fin S.blockCount) (e : W.Atom)
    (U : List (Fin S.pieces)) (f : R.OMap [] (U.map S.base)) (ps : List (List ℕ)) (pos : List ℕ) : Fin S.blockCount :=
  VerificationData.rowIdx b₀ ((List.finRange S.blockCount).map
    (S.margCode proj pass U pos (W.spinorOf Ch (ρ e) U f ps)))

variable (W Ch ρ) in
/-- **The groups with their marginal indices.** -/
def hullClusterBlocks (proj : R.LetterProjections S.base) (pass : R.Passages S.base) (b₀ : Fin S.blockCount)
    (e : W.Atom) (U : List (Fin S.pieces)) (f : R.OMap [] (U.map S.base)) (ps : List (List ℕ)) :
    List (Fin S.blockCount × List ℕ) :=
  ps.map fun pos => (W.clusterIdx Ch ρ proj pass b₀ e U f ps pos, pos)

/-- **A unit spinor of a state with a nonzero density trace at an atom** (Theorem 15.20, Steps 3–5), for a state of
any shape whose term factors through the hull of every nonempty group of a built family. -/
theorem exists_unitSpinorAt_hulls {V : VerShared R laws} {rd : R.PieceReaders V.base} {Ch : W.LocalCharts rd}
    (hA : W.CarriesActual CL X Ch) (hW : W.Laws) (hC : Ch.Laws) (hRd : W.ReaderLaws rd)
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
    (hneu : ∀ (M : List (Fin V.pieces)) (t' : Expr R.signature [] (M.map V.base)) ℓ',
      W.NeutralMap (U := []) (W.bentTree Ch M t' ℓ'))
    (hreach : ∀ (a : Fin V.pieces) (e : W.Atom), ocut R e.1 (rd a) ≠ 0 → W.reach rd a e ≠ none)
    (U : List (Fin V.pieces)) (t : Expr R.signature [] (U.map V.base))
    (ℓ : Expr.Labels R.Perms R.readerCount t) (ps : List (List ℕ)) (hBps : Built U.length ps)
    (hps : ∀ q ∈ ps, q ≠ [] → HullFactAny laws t ℓ (lo q) (len q)) {e : W.Atom} (hFe : Fa e)
    (hpar : par e = V.parity) (hD : densTrace laws rd e U (termOf R laws t ℓ) ≠ 0) :
    ∃ F, W.UnitSpinorAt Ch (ρ e) U (termOf R laws t ℓ) ps F := by
  have hN := hneu U t ℓ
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
  obtain ⟨bl, hbl, hhom, hn1, hop⟩ := exists_blockForm_bentHulls hA hW hC hRd hrb hri hra snake hb hlsupp hmul htrp
    hT ρ hρ hFa hneu U t ℓ ps hBps hps hFe hpar he hc0 hc
  exact ⟨_, c, hc0, hc, hop, hn1, bl, hbl, hhom, rfl⟩

open Phase in
/-- **The block data of a state at the member of an atom** (Theorem 15.20, Steps 3–6): for a state of any shape on a
word of pieces whose term factors through the hull of every nonempty group of a built family of groups of at most
`bound` positions, at an atom `e` below the corner `c₀` in the family of lawful readings closed along the words, the
blocks of the marginal indices fit the groups, the compressed density is the action of a multiple `c` of a state at
`e` whose reading, when `c ≠ 0`, is the density of the product of the blocks, and when the density is not zero every
block is a block of zero coefficients or a block stored at `e`. -/
theorem blockData_hulls (proj : R.LetterProjections S.base) (pass : R.Passages S.base)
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
    (hneu : ∀ (M : List (Fin S.pieces)) (t' : Expr R.signature [] (M.map S.base)) ℓ',
      W.NeutralMap (U := []) (W.bentTree Ch M t' ℓ'))
    (hreach : ∀ (a : Fin S.pieces) (e : W.Atom), ocut R e.1 (cutReaders R c₀ S.reader a) ≠ 0 →
      W.reach (cutReaders R c₀ S.reader) a e ≠ none)
    (hsplit : W.Split) (e : W.Atom) (he : R.prod e.1 c₀ = e.1) (hFe : Fa e) (b₀ : Fin S.blockCount)
    (U : List (Fin S.pieces)) (t : Expr R.signature [] (U.map S.base)) (ℓ : Expr.Labels R.Perms R.readerCount t)
    (ps : List (List ℕ)) (hBps : Built U.length ps) (hps : ∀ q ∈ ps, q ≠ [] → HullFactAny laws t ℓ (lo q) (len q))
    (hbd : ∀ q ∈ ps, q.length ≤ bound) :
    (∀ kp ∈ W.hullClusterBlocks Ch ρ proj pass b₀ e U (termOf R laws t ℓ) ps,
      kp.2.map (fun q => U[q]?) = (S.blockSites kp.1).map some) ∧
    ∃ (c : L.K) (y : R.OMap [] (W.wword (U.map Ch.ty))), W.NeutralAt e (U := []) y ∧
      W.act Ch U (c • y) = (atomMember S Ch c₀ hW hsplit e he (ρ e) (hρ e hFe)).stateDensity U (termOf R laws t ℓ) ∧
      (c ≠ 0 → (ρ e).omega [] U (cplx y) = spinorDensity (spin := S.spin) (parity := S.parity) U fun s =>
        blockProductC S.parity S.blockCoeff U (W.hullClusterBlocks Ch ρ proj pass b₀ e U (termOf R laws t ℓ) ps)
          (wordIdxNats s)) ∧
      ((atomMember S Ch c₀ hW hsplit e he (ρ e) (hρ e hFe)).stateDensity U (termOf R laws t ℓ) ≠ 0 →
        ∀ kp ∈ W.hullClusterBlocks Ch ρ proj pass b₀ e U (termOf R laws t ℓ) ps, T.AtBlock e kp.1) := by
  classical
  have hrb := obimod_cutReaders hc₀ S.obimod_reader
  have hri := cutReaders_idem hc₀ hc₀i S.obimod_reader S.reader_idem
  have hra := cutReaders_adj hc₀ S.obimod_reader hc₀s S.oadj_reader
  have hρe := hρ e hFe
  set f := termOf R laws t ℓ with hfdef
  set F := W.spinorOf Ch (ρ e) U f ps with hFdef
  set J := W.clusterIdx Ch ρ proj pass b₀ e U f ps with hJdef
  -- every group has a fitting block of the table
  have hfitEx : ∀ pos ∈ ps, ∃ b, pos.map (fun q => U[q]?) = (S.blockSites b).map some := by
    intro pos hpos
    have hlt : ∀ q ∈ pos, q < U.length := fun q hq => hBps.lt _ hpos q hq
    obtain ⟨b, hbs⟩ := T.fitSites_of_le (pos.filterMap fun q => U[q]?)
      ((List.length_filterMap_le _ _).trans (hbd pos hpos))
    exact ⟨ι b, by rw [hsites, hbs]; exact map_getElem?_eq_filterMap U _ hlt⟩
  have hfitJ : ∀ pos ∈ ps, pos.map (fun q => U[q]?) = (S.blockSites (J pos)).map some := by
    intro pos hpos
    obtain ⟨b, hb⟩ := hfitEx pos hpos
    exact S.fit_of_margCode (VerificationData.rowIdx_pos b₀ _ (S.margCode_le _ _ _) ⟨b, S.one_le_margCode hb⟩)
  have hfit : ∀ kp ∈ W.hullClusterBlocks Ch ρ proj pass b₀ e U f ps,
      kp.2.map (fun q => U[q]?) = (S.blockSites kp.1).map some := by
    intro kp hkp
    obtain ⟨pos, hpos, rfl⟩ := List.mem_map.mp hkp
    exact hfitJ pos hpos
  refine ⟨hfit, ?_⟩
  have hft := twisted_termOf (R := R) (laws := laws) t ℓ
  have hfl := olin_termOf laws t ℓ
  have hden := stateDensity_atomMember_eq hW hsplit e he (ρ e) hρe hc₀ hc₀i hpass U hft hfl
  by_cases hD : densTrace laws (cutReaders R c₀ S.reader) e U f = 0
  · have h0 := ocut_density_eq_zero_of_densTrace U f e hD
    refine ⟨0, 0, (neutralAtSpan e [] (U.map Ch.ty)).zero_mem, ?_, fun h => absurd rfl h,
      fun hne => absurd (hden.trans h0) hne⟩
    rw [zero_smul, show (0 : R.OMap [] (W.wword (U.map Ch.ty))) = (0 : L.K) • 0 from (zero_smul _ _).symm,
      act_smul, zero_smul]
    exact (hden.trans h0).symm
  have hex : ∃ F, W.UnitSpinorAt Ch (ρ e) U f ps F :=
    exists_unitSpinorAt_hulls hA hW hC hRd hrb hri hra snake hb hlsupp hmul htrp hTS ρ hρ hFa hneu hreach U t ℓ ps
      hBps hps hFe rfl hD
  obtain ⟨c, hc0, hc, hop, hn1, bl, hbl, hhom, hFbl⟩ := unitSpinorAt_spinorOf (ρ e) U f ps hex
  have hN := hneu U t ℓ
  have hxN : W.NeutralAt e (U := []) (ocut R e.1 (W.bentOf Ch U f)) :=
    ⟨neutralMap_ocut hW e.2.1 hN, ocut_ocut_atom e _⟩
  set y := c⁻¹ • ocut R e.1 (W.bentOf Ch U f) with hydef
  have hyN : W.NeutralAt e (U := []) y :=
    ⟨neutralMap_smul _ hxN.1, (ocut_smul _ _ _).trans (congrArg (c⁻¹ • ·) hxN.2)⟩
  have hωy : (ρ e).omega [] U (cplx y) = spinorDensity (spin := S.spin) (parity := S.parity) U
      (fun s => F (wordIdxNats s)) := by
    have hcy : cplx y = L.complexEmbedding c⁻¹ • cplx (R.ocut e.1 (W.bentOf Ch U f)) := by
      rw [hydef]
      exact cplx_smul _ _
    erw [hcy, map_smul, omega_eq_of_op (ρ e) U _ _ hop]
    rw [smul_smul, ← map_mul, inv_mul_cancel₀ hc0, map_one, one_smul]
  -- at every group a block stored at the atom reads the marginal of the unit spinor
  have hgroup : ∀ pos ∈ ps, ∃ b : Fin T.count, T.member b = e ∧
      S.IsMarginalBlock proj pass U pos F (ι (Fin.castAdd (Fintype.card (BoundedWord S.pieces bound)) b)) := by
    intro pos hpos
    have hsort := hBps.sorted _ hpos
    have hlt : ∀ q ∈ pos, q < U.length := fun q hq => hBps.lt _ hpos q hq
    obtain ⟨B, hB, hBpos⟩ : ∃ B ∈ bl, B.2 = pos := by
      rw [← hbl] at hpos
      obtain ⟨B, hB, h⟩ := List.mem_map.mp hpos
      exact ⟨B, hB, h⟩
    obtain ⟨fB, pB⟩ := B
    simp only at hBpos
    subst hBpos
    obtain ⟨yn, hNP, hmarg⟩ := exists_normProj_marginal (proj := proj) (pass := pass) hA hW hρe rfl U hBps
      (bentTree_mem_actDiag hA hW hC hrb hra U t ℓ hN e) hc0 F hop hn1 bl hbl hhom
      (fun s => congrFun hFbl _) hB
    have hMw : maskW (S.gensWith proj pass) U (maskOf U.length pB) = (pB.filterMap fun q => U[q]?) :=
      maskW_maskOf (S.gensWith proj pass) U _ hsort hlt
    have hbd' : (maskW (S.gensWith proj pass) U (maskOf U.length pB)).length ≤ bound := by
      rw [hMw]
      exact (List.length_filterMap_le _ _).trans (hbd _ hpos)
    obtain ⟨b, hbm, hbs, hbc, -, hbn⟩ := T.block_of_normProj hW hρ hFe hbd' hNP
    refine ⟨b, hbm, ?_⟩
    refine S.isMarginalBlock_of_marginal hsort hlt ?_ ?_ ?_
    · rw [hsites, T.fitSites_castAdd, hbs, hMw]
      exact map_getElem?_eq_filterMap U _ hlt
    · rw [hsites, hcoeff, T.fitSites_castAdd, T.fitCoeff_castAdd, hbs]
      exact hbn
    · rw [hmarg]
      congr 2
      funext s
      rw [hcoeff, T.fitCoeff_castAdd, hbc s]
  have hJmarg : ∀ pos ∈ ps, S.IsMarginalBlock proj pass U pos F (J pos) := by
    intro pos hpos
    obtain ⟨b, -, hb⟩ := hgroup pos hpos
    exact S.isMarginal_of_margCode (VerificationData.rowIdx_two b₀ _ ⟨_, S.margCode_two hb⟩)
  have hdens : ∀ (tl : List ((List ℕ → ℂ) × List ℕ)), tl.map Prod.snd = ps →
      (∀ Tb ∈ tl, ∃ b, Tb.1 = S.blockCoeff b ∧ S.IsMarginalBlock proj pass U Tb.2 F b) →
      spinorDensity (spin := S.spin) (parity := S.parity) U (fun s => F (wordIdxNats s)) =
        spinorDensity (spin := S.spin) (parity := S.parity) U
          (fun s => blkProd (wordProfile S.parity U) tl (wordIdxNats s)) := fun tl hsnd hmg =>
    S.density_eq_storedBlocks (proj := proj) (pass := pass) U hBps bl hbl hhom 1 F
      (fun s => by rw [one_mul]; exact congrFun hFbl _) hn1 tl hsnd hmg
  refine ⟨c, y, hyN, ?_, fun _ => ?_, fun _ kp hkp => ?_⟩
  · rw [hydef, smul_smul, mul_inv_cancel₀ hc0, one_smul, act_ocut_bentOf hW hC hRd hrb hri hra snake U hft hfl e]
    exact hden.symm
  · rw [hωy, hdens ((W.hullClusterBlocks Ch ρ proj pass b₀ e U f ps).map fun kp => (S.blockCoeff kp.1, kp.2)) ?_ ?_]
    · congr 1
      funext s
      rw [blockProductC_eq_blkProd]
    · rw [List.map_map]
      show (ps.map fun pos => (J pos, pos)).map Prod.snd = ps
      rw [List.map_map]
      exact List.map_id'' (fun _ => rfl) ps
    · intro Tb hTb
      obtain ⟨kp, hkp, rfl⟩ := List.mem_map.mp hTb
      obtain ⟨pos, hpos, rfl⟩ := List.mem_map.mp hkp
      exact ⟨_, rfl, hJmarg pos hpos⟩
  · obtain ⟨pos, hpos, rfl⟩ := List.mem_map.mp hkp
    obtain ⟨b, hbe, hb⟩ := hgroup pos hpos
    exact T.atBlock_of_isMarginal ι hsites hcoeff hW hρ e U hBps bl hbl hhom F (fun s => congrFun hFbl _) hn1 hpos
      (hJmarg pos hpos) hbe hb

end RecordDatum.WholeLifts

end SymPlGH.Evaluation.Odd.Record
