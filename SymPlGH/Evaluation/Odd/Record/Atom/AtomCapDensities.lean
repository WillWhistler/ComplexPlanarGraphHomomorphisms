module

public import SymPlGH.Evaluation.Odd.Record.Atom.AtomBlockDensities
public import SymPlGH.Evaluation.Odd.Record.HullCapGroups
public import SymPlGH.Evaluation.Odd.Record.HullCapForm

@[expose] public section

attribute [local simp] Function.swap

/-!
# The block densities of the cap systems at an atom

Lemma 15.23 (a cap system is a tree of the same kind as the tree states), Lemma 15.24 (the spanning vectors).

The compressed density of a costate at the member of an atom is that of its adjoint, the cup state
(`costateDensity_atomMember_eq`). For a cap system, at the member of an atom `e` below the corner, block indices of the
caps that are blocks stored at `e` reading the marginals of the unit spinor of the cap system at `e` give the block
density statement of the cap system (`densityAtBlocksCapAt_of_stored`): the product of the stored blocks is a diagram of
the generators of the table at `e`, by faithfulness the normalized bent density, and the block form of the unit spinor,
built with the last cap first, has the density of the product of the blocks in the order of the caps
(`blkProd_reverse`). -/

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Evaluation.Odd.Overlap (SiteMatrix sgn)
open RecordDatum Bend HullProduct

namespace RecordDatum.WholeLifts

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {W : R.WholeLifts laws}
  {S : VerShared R laws} {c₀ : R.Reg → L.K} {Ch : W.LocalCharts (cutReaders R c₀ S.reader)}

/-- **The compressed density of a costate at the member of an atom is that of its adjoint state.** -/
theorem costateDensity_atomMember_eq (hW : W.Laws) (hsplit : W.Split) (e : W.Atom) (he : R.prod e.1 c₀ = e.1)
    (ρe : W.AtomReading Ch.ty S.spin S.parity e) (hρe : ρe.Laws) (U : List (Fin S.pieces))
    (cs : R.OMap (U.map S.base) []) (hcs : R.LeftLinear cs) :
    (atomMember S Ch c₀ hW hsplit e he ρe hρe).costateDensity U cs =
      (atomMember S Ch c₀ hW hsplit e he ρe hρe).stateDensity U (oadj laws cs) := by
  unfold PhaseComp.costateDensity PhaseComp.stateDensity
  rw [oadj_oadj laws cs hcs]

/-- The positions of the caps of a cap system, in the order of the caps. -/
theorem capVertices_positions_ofFn {w : List (Fin R.letters)} {cs : Expr R.signature w []} (hcs : IsCapSystem cs)
    (ℓ : Expr.Labels R.Perms R.readerCount cs) :
    (capVertices cs ℓ (List.range w.length)).map CapVertex.positions =
      List.ofFn fun i : Fin (capVerticesTw cs ℓ (List.range w.length) (List.replicate w.length 1)).length =>
        VerificationData.capPositions cs ℓ i := by
  rw [← capVerticesTw_fst hcs ℓ _ (List.replicate w.length 1), List.map_map]
  apply List.ext_getElem (by simp)
  intro i h1 h2
  simp only [List.getElem_map, List.getElem_ofFn, Function.comp_apply]
  unfold VerificationData.capPositions
  rw [List.getElem?_eq_getElem (by simpa using h1)]
  rfl

section Cap

variable {q : ℕ} {CL : RecordCodeLegs R laws q} {X : LegGens R q}
  {ρ : ∀ k : W.Atom, W.AtomReading Ch.ty S.spin S.parity k} {bound : ℕ} {Fa : W.Atom → Prop}

open Phase in
/-- **(Section 15) for the cap systems at the member of an atom, from stored marginal blocks**
(Section 15): for a cap system on a word of pieces, at the member of an atom `e` below the corner
`c₀` in the family `Fa` of
lawful readings closed along the words, block indices of the caps fitting the pieces which, when the cut cup density has
a nonzero trace, are blocks stored at `e` reading the marginals of the unit spinor of the cap system at `e`: the
compressed density is the action of a multiple of a state of the span of the diagrams of the stored blocks at `e` whose
reading, when the multiple is not zero, is the density of the product of the blocks; when the density is not zero, every
block is stored at `e`. -/
theorem densityAtBlocksCapAt_of_stored (proj : R.LetterProjections S.base) (pass : R.Passages S.base)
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
    (hneuCap : ∀ (M : List (Fin S.pieces)) (cs' : Expr R.signature (M.map S.base) []), IsCapSystem cs' →
      ∀ ℓ', W.NeutralMap (U := []) (W.bentCap Ch M cs' ℓ'))
    (hreach : ∀ (a : Fin S.pieces) (e : W.Atom), ocut R e.1 (cutReaders R c₀ S.reader a) ≠ 0 →
      W.reach (cutReaders R c₀ S.reader) a e ≠ none)
    (hsplit : W.Split) (e : W.Atom) (he : R.prod e.1 c₀ = e.1) (hFe : Fa e) (Jc : S.CapIndexFn)
    (U : List (Fin S.pieces)) {w : List (Fin R.letters)} (hU : U.map S.base = w)
    (cs : Expr R.signature w []) (hcs : IsCapSystem cs) (ℓ : Expr.Labels R.Perms R.readerCount cs)
    (hfit : ∀ kp ∈ S.capBlocksIdx Jc U cs ℓ, kp.2.map (fun q => U[q]?) = (S.blockSites kp.1).map some)
    (hJc : densTrace laws (cutReaders R c₀ S.reader) e U (cupOn laws U hU cs ℓ) ≠ 0 →
      ∀ n (_ : n < (capVerticesTw cs ℓ (List.range w.length) (List.replicate w.length 1)).length),
        ∃ b₁ : Fin T.count, Jc U cs ℓ n = ι (Fin.castAdd (Fintype.card (BoundedWord S.pieces bound)) b₁) ∧
          T.member b₁ = e ∧ S.IsMarginalBlock proj pass U (VerificationData.capPositions cs ℓ n)
            (W.capSpinorAt Ch (ρ e) U cs ℓ) (Jc U cs ℓ n)) :
    (atomMember S Ch c₀ hW hsplit e he (ρ e) (hρ e hFe)).DensityAtBlocksCapAt
        (fun M => SetLike.coe (genSpan (T.genDataAt e).gens e.1 [] M)) U hU cs ℓ (S.capBlocksIdx Jc U cs ℓ) ∧
      ((atomMember S Ch c₀ hW hsplit e he (ρ e) (hρ e hFe)).costateDensity U (ocast R hU.symm rfl (termOf R laws cs ℓ))
          ≠ 0 → ∀ kp ∈ S.capBlocksIdx Jc U cs ℓ, T.AtBlock e kp.1) := by
  classical
  subst hU
  simp only [cupOn, ocast_rfl] at hJc
  simp only [ocast_rfl]
  have hrb := obimod_cutReaders hc₀ S.obimod_reader
  have hri := cutReaders_idem hc₀ hc₀i S.obimod_reader S.reader_idem
  have hra := cutReaders_adj hc₀ S.obimod_reader hc₀s S.oadj_reader
  have hρe := hρ e hFe
  set N := (capVerticesTw cs ℓ (List.range (U.map S.base).length)
    (List.replicate (U.map S.base).length 1)).length with hN
  set f := cupOf laws cs ℓ with hfdef
  set ps := (capVertices cs ℓ (List.range (U.map S.base).length)).reverse.map CapVertex.positions with hps
  have hB : Built U.length ps := by
    have h := built_capVertices hcs ℓ
    convert h using 1
    simp
  have hpos : (capVertices cs ℓ (List.range (U.map S.base).length)).map CapVertex.positions =
      List.ofFn fun i : Fin N => VerificationData.capPositions cs ℓ i := capVertices_positions_ofFn hcs ℓ
  have hps' : ps = (List.ofFn fun i : Fin N => VerificationData.capPositions cs ℓ i).reverse := by
    rw [hps, List.map_reverse, hpos]
  have hmem : ∀ n (hn : n < N), VerificationData.capPositions cs ℓ n ∈ ps := fun n hn => by
    rw [hps', List.mem_reverse, List.mem_ofFn]
    exact ⟨⟨n, hn⟩, rfl⟩
  have hidx : (S.capBlocksIdx Jc U cs ℓ).map Prod.snd =
      List.ofFn fun i : Fin N => VerificationData.capPositions cs ℓ i := by
    rw [← hpos, ← capVerticesTw_fst hcs ℓ _ (List.replicate (U.map S.base).length 1), List.map_map]
    unfold VerShared.capBlocksIdx capBlockListTwP
    apply List.ext_getElem (by simp)
    intro i h1 h2
    simp
  have hmemIdx : ∀ kp ∈ S.capBlocksIdx Jc U cs ℓ, ∃ n, ∃ hn : n < N,
      kp = (Jc U cs ℓ n, VerificationData.capPositions cs ℓ n) := by
    intro kp hkp
    obtain ⟨n, hn, rfl⟩ := List.mem_mapIdx.mp hkp
    refine ⟨n, hn, Prod.ext rfl ?_⟩
    show _ = VerificationData.capPositions cs ℓ n
    unfold VerificationData.capPositions
    rw [List.getElem?_eq_getElem hn]
    rfl
  -- the cut density is the cut density of the reader cup state
  have hft := twisted_cupOf (laws := laws) cs ℓ
  have hfl := olin_cupOf (laws := laws) cs ℓ
  have hcost := costateDensity_atomMember_eq hW hsplit e he (ρ e) hρe U (termOf R laws cs ℓ)
    (R.term_leftLinear laws cs ℓ)
  have hden := hcost.trans (stateDensity_atomMember_eq hW hsplit e he (ρ e) hρe hc₀ hc₀i hpass U hft hfl)
  by_cases hD : densTrace laws (cutReaders R c₀ S.reader) e U f = 0
  · -- a zero density
    have h0 := ocut_density_eq_zero_of_densTrace U f e hD
    refine ⟨⟨0, hfit, 0, Submodule.zero_mem _, Submodule.zero_mem _, ?_, fun h => absurd rfl h⟩,
      fun hne => absurd (hden.trans h0) hne⟩
    rw [zero_smul, map_zero]
    exact (hden.trans h0).symm
  have hJc' := hJc hD
  -- the unit spinor at the atom
  have hex : ∃ F, W.UnitSpinorAt Ch (ρ e) U f ps F :=
    exists_unitSpinorAt_cap hA hW hC hRd hrb hri hra snake hb hlsupp hmul htrp hTS ρ hρ hFa hneuCap hreach U hcs ℓ
      hFe rfl hD
  have hFeq : W.capSpinorAt Ch (ρ e) U cs ℓ = W.spinorOf Ch (ρ e) U f ps := capSpinorAt_eq (ρ e) U rfl cs ℓ
  obtain ⟨c, hc0, hc, hop, hn1, bl, hbl, hhom, hFbl⟩ := unitSpinorAt_spinorOf (ρ e) U f ps hex
  set F := W.spinorOf Ch (ρ e) U f ps with hFdef
  have hNc := hneuCap U cs hcs ℓ
  have hxN : W.NeutralAt e (U := []) (ocut R e.1 (W.bentOf Ch U f)) :=
    ⟨neutralMap_ocut hW e.2.1 hNc, ocut_ocut_atom e _⟩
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
  -- the stored block of every cap
  have hgroup : ∀ n (hn : n < N), ∃ b : Fin T.count, T.member b = e ∧
      (VerificationData.capPositions cs ℓ n).map (fun q => U[q]?) = (T.sites b).map some ∧
      Jc U cs ℓ n = ι (Fin.castAdd (Fintype.card (BoundedWord S.pieces bound)) b) ∧
      S.IsMarginalBlock proj pass U (VerificationData.capPositions cs ℓ n) F (Jc U cs ℓ n) := by
    intro n hn
    obtain ⟨b₁, hJ, hm, hmarg⟩ := hJc' n hn
    rw [hFeq] at hmarg
    refine ⟨b₁, hm, ?_, hJ, hmarg⟩
    rw [← T.fitSites_castAdd, ← hsites, ← hJ]
    exact hmarg.1
  -- the density of the unit spinor is the density of the product of the blocks
  have hdens : ∀ (tl : List ((List ℕ → ℂ) × List ℕ)), tl.map Prod.snd = ps →
      (∀ Tb ∈ tl, ∃ b, Tb.1 = S.blockCoeff b ∧ S.IsMarginalBlock proj pass U Tb.2 F b) →
      spinorDensity (spin := S.spin) (parity := S.parity) U (fun s => F (wordIdxNats s)) =
        spinorDensity (spin := S.spin) (parity := S.parity) U
          (fun s => blkProd (wordProfile S.parity U) tl (wordIdxNats s)) := fun tl hsnd hmg =>
    S.density_eq_storedBlocks (proj := proj) (pass := pass) U hB bl hbl hhom 1 F (fun s => by rw [one_mul, hFbl]) hn1 tl
      hsnd hmg
  -- the diagram of the stored blocks at the atom, the last cap first
  choose bf hbf using hgroup
  set blE : List (Fin T.count × List ℕ) := (List.ofFn fun i : Fin N =>
    (bf i i.2, VerificationData.capPositions cs ℓ i)).reverse with hblE
  have hblE_snd : blE.map Prod.snd = ps := by
    rw [hblE, List.map_reverse, List.map_ofFn, hps']
    rfl
  have hblE_mem : ∀ kp ∈ blE, ∃ n, ∃ hn : n < N, kp = (bf n hn, VerificationData.capPositions cs ℓ n) := by
    intro kp hkp
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp (List.mem_reverse.mp hkp)
    exact ⟨i, i.2, rfl⟩
  obtain ⟨d, hd⟩ := T.exists_diag_densL e hB U rfl blE hblE_snd (fun kp hkp => by
    obtain ⟨n, hn, rfl⟩ := hblE_mem kp hkp
    exact ⟨(hbf n hn).1, (hbf n hn).2.1⟩)
  have hΓ := T.genDataAt_laws e
  have hωd := Diag.omega_phys_of_gens hW hΓ hρe (fun k => T.omega_ocut_state hW hρ e k) d
  have hblE_coeff : (blE.map fun kp => (T.coeff kp.1, kp.2)).map Prod.snd = ps := by
    rw [List.map_map]
    exact hblE_snd
  have hstoredMarg : ∀ n (hn : n < N), S.IsMarginalBlock proj pass U (VerificationData.capPositions cs ℓ n) F
      (ι (Fin.castAdd (Fintype.card (BoundedWord S.pieces bound)) (bf n hn))) := fun n hn => by
    rw [← (hbf n hn).2.2.1]
    exact (hbf n hn).2.2.2
  have hdE := hdens (blE.map fun kp => (T.coeff kp.1, kp.2)) hblE_coeff (fun Tb hTb => by
    obtain ⟨kp, hkp, rfl⟩ := List.mem_map.mp hTb
    obtain ⟨n, hn, rfl⟩ := hblE_mem kp hkp
    refine ⟨ι (Fin.castAdd (Fintype.card (BoundedWord S.pieces bound)) (bf n hn)), ?_, hstoredMarg n hn⟩
    rw [hcoeff, T.fitCoeff_castAdd])
  have hhomE : ∀ B ∈ blE.map (fun kp => (T.coeff kp.1, kp.2)), HomogAt S.spin S.parity U B.2 B.1 := by
    intro B hB'
    obtain ⟨kp, hkp, rfl⟩ := List.mem_map.mp hB'
    obtain ⟨n, hn, rfl⟩ := hblE_mem kp hkp
    have h := S.homogAt_of_marginal (proj := proj) (pass := pass) U hB
      ⟨1, bl, hbl, hhom, fun s => by rw [one_mul, hFbl]⟩ hn1 (hmem n hn) (hstoredMarg n hn)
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
  -- the blocks of the indices, in the order of the caps
  set bI := (S.capBlocksIdx Jc U cs ℓ).map fun kp => (S.blockCoeff kp.1, kp.2) with hbI
  have hbI_snd : bI.reverse.map Prod.snd = ps := by
    rw [List.map_reverse, hbI, List.map_map]
    show ((S.capBlocksIdx Jc U cs ℓ).map Prod.snd).reverse = ps
    rw [hidx, hps']
  have hbI_mem : ∀ Tb ∈ bI, ∃ n, ∃ hn : n < N,
      Tb = (S.blockCoeff (Jc U cs ℓ n), VerificationData.capPositions cs ℓ n) := by
    intro Tb hTb
    obtain ⟨kp, hkp, rfl⟩ := List.mem_map.mp hTb
    obtain ⟨n, hn, rfl⟩ := hmemIdx kp hkp
    exact ⟨n, hn, rfl⟩
  have hbI_hom : ∀ B ∈ bI, HomogAt S.spin S.parity U B.2 B.1 := by
    intro B hB'
    obtain ⟨n, hn, rfl⟩ := hbI_mem B hB'
    exact S.homogAt_of_marginal (proj := proj) (pass := pass) U hB
      ⟨1, bl, hbl, hhom, fun s => by rw [one_mul, hFbl]⟩ hn1 (hmem n hn) (hbf n hn).2.2.2
  have hbI_nd : (bI.flatMap Prod.snd).Nodup := by
    have hperm : (bI.flatMap Prod.snd).Perm (ps.flatMap id) := by
      rw [← hbI_snd]
      refine ((List.reverse_perm bI).symm.flatMap_right Prod.snd).trans ?_
      rw [List.flatMap_map]
      exact List.Perm.refl _
    exact hperm.nodup_iff.mpr (hB.perm.nodup_iff.mpr List.nodup_range)
  have hrev : spinorDensity (spin := S.spin) (parity := S.parity) U
        (fun s => blkProd (wordProfile S.parity U) bI.reverse (wordIdxNats s)) =
      spinorDensity (spin := S.spin) (parity := S.parity) U
        (fun s => blkProd (wordProfile S.parity U) bI (wordIdxNats s)) := by
    obtain ⟨ε, hε⟩ := blkProd_reverse S.spin S.parity U bI hbI_nd hbI_hom
    rw [show (fun s : WordIdx S.spin U => blkProd (wordProfile S.parity U) bI.reverse (wordIdxNats s)) =
        fun s => sgn ℂ ε * blkProd (wordProfile S.parity U) bI (wordIdxNats s) from funext hε, spinorDensity_smul]
    have h1 : sgn ℂ ε * starRingEnd ℂ (sgn ℂ ε) = 1 := by
      unfold sgn
      split_ifs <;> simp
    rw [h1, one_smul]
  refine ⟨⟨c, hfit, y, hyN, by rw [hdom]; exact phys_mem_genSpan e.1 d, ?_, fun _ => ?_⟩, fun _ kp hkp => ?_⟩
  · show W.act Ch U (c • y) = _
    rw [hydef, smul_smul, mul_inv_cancel₀ hc0, one_smul, act_ocut_bentOf hW hC hRd hrb hri hra snake U hft hfl e]
    simp only [ocast_rfl]
    exact hden.symm
  · show (ρ e).omega [] U (cplx y) = _
    rw [hωy, hdens bI.reverse hbI_snd ?_, hrev]
    · refine congrArg (spinorDensity U) ?_
      funext s
      rw [blockProductC_eq_blkProd]
    · intro Tb hTb
      obtain ⟨n, hn, rfl⟩ := hbI_mem Tb (List.mem_reverse.mp hTb)
      exact ⟨_, rfl, (hbf n hn).2.2.2⟩
  · -- the blocks of the indices are stored at the atom
    obtain ⟨n, hn, rfl⟩ := hmemIdx kp hkp
    refine Or.inr ⟨bf n hn, (hbf n hn).1, ?_, fun l => ?_⟩
    · rw [(hbf n hn).2.2.1, hsites, T.fitSites_castAdd]
    · rw [(hbf n hn).2.2.1, hcoeff, T.fitCoeff_castAdd]

end Cap

end RecordDatum.WholeLifts

end SymPlGH.Evaluation.Odd.Record
