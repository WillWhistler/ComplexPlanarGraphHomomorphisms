module

public import SymPlGH.Evaluation.Odd.Record.Atom.AtomBlockIndices
public import SymPlGH.Evaluation.Odd.Record.BlockIndexPrintedOn
public import SymPlGH.Evaluation.Odd.Record.Cap.CapStoredShared

@[expose] public section

attribute [local simp] Function.swap

/-!
# The stored blocks of the caps at an atom along the data of the caps

Theorem 15.20 (the block densities are actual normalized projection states, stored once on
finitely many rays), Lemma 15.23 (the prefix test along the caps), Lemma 15.17 (the transport through a piece;
the atoms reached along a word), Lemma 15.24 (the transport lookups).

The blocks of the caps at an atom `e` read on the original word of pieces at the positions of each cap
(`StoredTable.capBlockAt`) are the stored blocks at `e` of the normalized cap densities transported along the surviving
words (`StoredTable.capChainStored_of_data`): along the data of the caps the original and surviving prefixes reach the
same atom and transport the cap densities alike (`PrefixAgree`). With the masked marginal blocks of the tree state
(`exists_masked_treeBlocks`) this gives the window states of the wire extension at these block indices
(`capWindowStatesAt_wire_atom`).
-/

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open RecordDatum

namespace RecordDatum.WholeLifts

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {W : R.WholeLifts laws}
variable {V : VerShared R laws} {rd : R.PieceReaders V.base} {Ch : W.LocalCharts rd}
variable {q : ℕ} {CL : RecordCodeLegs R laws q} {X : LegGens R q} {par : W.Atom → Fin V.pieces → ℕ → ZMod 2}
  {ρT : ∀ e : W.Atom, W.AtomReading Ch.ty V.spin (par e) e} {bound : ℕ} {F : W.Atom → Prop}

namespace StoredTable

variable (T : W.StoredTable CL X Ch V.spin par ρT bound F)

variable (hρT : ∀ e, F e → (ρT e).Laws) (hA : W.CarriesActual CL X Ch) (hW : W.Laws) (hrb : ∀ a, R.OBimod laws (rd a))
  (hra : ∀ a, oadj laws (rd a) = rd a) (hTS : W.TransportStateLaws Ch)
variable (hC : Ch.Laws) (hRd : W.ReaderLaws rd) (hri : ∀ a, ocomp laws (rd a) (rd a) = rd a)
  (snake : R.Snake) (hb : R.StandardBends)
  (hlsupp : ∀ (a : Fin V.pieces) (e : W.Atom), W.reach rd a e ≠ none → R.prod e.1 (Ch.leftSupp a) = e.1)
  (hw3 : W3Facts Ch) {z : R.Reg → L.K} (hrf : ReadingFacts Ch z)

include hρT hA hW hrb hra hTS hC hRd hri snake hb hlsupp hw3 hrf in
/-- **The blocks of the caps at their original positions are the stored blocks of the transported normalized cap
densities** (Section 15): along the data of the first `n` caps at an atom `e`, a current word `U` at
the remaining positions `orig` of the original word `U₀` with the prefixes agreeing, and blocks that are the blocks of
the caps at their positions in `U₀` (`capBlockAt`), the blocks are the stored blocks at `e` of the normalized densities
of the caps transported along the surviving words (`CapChainStored`): the original prefix before a cap reaches the
atom of the surviving prefix and transports the cap density alike. -/
theorem capChainStored_of_data (hT8 : TransportFacts Ch) (hB : couponArityBound R.signature ≤ bound)
    (hFa : ∀ (L' : List (Fin V.pieces)) {k k' : W.Atom}, F k → W.trm rd k L' = some k' → F k')
    (ι : Fin T.fitCount ≃ Fin V.blockCount) (b₀ : Fin V.blockCount) {e : W.Atom} (hFe : F e)
    (U₀ : List (Fin V.pieces)) :
    ∀ {u : List (Fin R.letters)} {c : Expr R.signature u []}, R.CapsUse R.IsLetterCap c →
      ∀ (ℓ : Expr.Labels R.Perms R.readerCount c) (n : ℕ) (U : List (Fin V.pieces)) (orig : List ℕ)
        (blk : ℕ → Fin V.blockCount),
        (∀ i, blk i = T.capBlockAt ι b₀ e U₀ (((capVertices c ℓ orig)[i]?).elim [] CapVertex.positions)) →
        orig.map (fun q => U₀[q]?) = U.map some → PrefixAgree Ch e U₀ U orig → CapChainData V rd e c ℓ U n →
        CapChainStored T ι e blk c ℓ U n := by
  intro u c hcap
  induction hcap with
  | done => intro _ _ _ _ _ _ _ _ _; trivial
  | @cap l r k hk rest hPk _ ih =>
    intro ℓ n U orig blk hblk horig hagree hd
    rcases n with _ | m
    · trivial
    obtain ⟨Lw', Rw', b', a', hU', hl', hstep, hrest⟩ := hd
    have hin : (R.signature.input k).length = 2 := length_input_of_isLetterCap hPk
    have h2 : 2 ≤ bound := hin ▸ (input_length_le_couponArityBound k).trans hB
    obtain ⟨labels, hcv⟩ := capVertices_cap (G := R.Perms) (readers := R.readerCount) k hk rest ℓ orig
    rw [hin, ← hl'] at hcv
    subst hU'
    obtain ⟨hP, horig'⟩ := map_getElem?_split U₀ orig Lw' [b', a'] Rw' horig
    have hP2 : ((orig.drop Lw'.length).take 2).map (fun q => U₀[q]?) = [some b', some a'] := hP
    have horig2 : (orig.take Lw'.length ++ orig.drop (Lw'.length + 2)).map (fun q => U₀[q]?) =
        (Lw' ++ Rw').map some := horig'
    have hlen : orig.length = Lw'.length + 2 + Rw'.length := by
      have h := congrArg List.length horig
      simp only [List.length_map, List.length_append, List.length_cons, List.length_nil] at h
      omega
    refine ⟨fun Lw Rw b a hba kk a₀ hU hl hek hret hpos hgram => ?_, fun Lw Rw b a hU hl => ?_⟩
    · obtain ⟨rfl, rfl, rfl, rfl⟩ := split_two_unique hU.symm (hl.trans hl'.symm)
      have ha₀ : a₀ ≠ 0 := by
        rintro rfl
        obtain ⟨r', hr', hr''⟩ := hpos
        rw [map_zero] at hr''
        exact hr'.ne' (Complex.ofReal_eq_zero.mp hr''.symm)
      -- the two positions of the cap
      obtain ⟨x, P₁, hPx, hx, hP₁⟩ := List.map_eq_cons_iff.mp hP2
      obtain ⟨y, P₂, hPy, hy, hP₂⟩ := List.map_eq_cons_iff.mp hP₁
      obtain rfl : P₂ = [] := List.map_eq_nil_iff.mp hP₂
      subst hPy
      have hox : orig[Lw.length]? = some x := by
        have h := congrArg (fun P : List ℕ => P[0]?) hPx
        simpa [List.getElem?_take, List.getElem?_drop] using h
      obtain ⟨hi, hxi⟩ := List.getElem?_eq_some_iff.mp hox
      -- the atom and the transport before the cap, on the original word
      obtain ⟨htrm, htp⟩ := hagree Lw.length hi
      have htake : (Lw ++ [b, a] ++ Rw).take Lw.length = Lw := by
        rw [List.append_assoc, List.take_left' rfl]
      rw [hxi, htake, hek] at htrm
      obtain ⟨b₁, hdef, hm, hs, hc⟩ := T.capBlockOf_spec hρT hA hW hrb hra hTS hC hRd hri snake hb hlsupp hw3 hrf
        h2 ι b₀ hFa hFe htrm hba hret ha₀ hgram
      have hz := capDensity_neutral hW hRd hrb hri hra hw3 b a hba kk a₀
      have htz := htp (k := kk) (by rw [htake]; exact hek) (U' := []) hz (capDensity_ocut Ch b a hba kk a₀)
      rw [hxi, htake] at htz
      have hblk0 : blk 0 = T.capBlockOf ι b₀ e (U₀.take x) (some b) (some a) := by
        rw [hblk 0, hcv]
        simp only [List.getElem?_cons_zero, Option.elim_some, hPx]
        rw [T.capBlockAt_pair, hx, hy]
      refine ⟨b₁, hblk0.trans hdef, hm, hs, fun s => ?_⟩
      rw [hc s, htz]
    · obtain ⟨rfl, rfl, rfl, rfl⟩ := split_two_unique hU.symm (hl.trans hl'.symm)
      refine ih ℓ.2.2 m (Lw ++ Rw) (orig.take Lw.length ++ orig.drop (Lw.length + 2)) (fun i => blk (i + 1))
        (fun i => ?_) horig2 (prefixAgree_deleteCap hW hRd hrb hri hT8 hlen hstep hagree) hrest
      show blk (i + 1) = _
      rw [hblk (i + 1), hcv, List.getElem?_cons_succ]

end StoredTable

/-! ### The masked marginal blocks of a tree state -/

/-- **The masked marginal blocks of a tree state at an atom** (Section 15): for a flat tree state on the pieces `U`
of its readers, of top label `1`, whose term cut by a central idempotent `z` above `e` is fixed by the readers and
whose term survives the cut by an atom `e` below `h`, the tree blocks at the masked marginal indices of
the blocks stored at `e` are the blocks `J pos` of the groups of the vertices, each stored at `e` and reading there the
marginal of the unit spinor of the tree state at its group (`exists_atMask_marginal_tree`). -/
theorem exists_masked_treeBlocks (hA : W.CarriesActual CL X Ch) (hW : W.Laws) (hC : Ch.Laws)
    (hRd : W.ReaderLaws rd) (hrb : ∀ a, R.OBimod laws (rd a))
    (hri : ∀ a, ocomp laws (rd a) (rd a) = rd a) (hra : ∀ a, oadj laws (rd a) = rd a)
    (snake : R.Snake) (hb : R.StandardBends)
    (hlsupp : ∀ (a : Fin V.pieces) (e : W.Atom), W.reach rd a e ≠ none → R.prod e.1 (Ch.leftSupp a) = e.1)
    (hT8 : TransportFacts Ch) (hTS : W.TransportStateLaws Ch) {h : R.Reg → L.K} (hclose : ClosedBelow W rd h)
    (hreach : ∀ (a : Fin V.pieces) (e : W.Atom), R.prod e.1 h = e.1 → ocut R e.1 (rd a) ≠ 0 →
      W.reach rd a e ≠ none)
    (T : W.StoredTable CL X Ch V.spin par ρT bound F) (hρT : ∀ e, F e → (ρT e).Laws)
    (hFa : ∀ (L' : List (Fin V.pieces)) {k k' : W.Atom}, F k → W.trm rd k L' = some k' → F k')
    (ι : Fin T.fitCount ≃ Fin V.blockCount)
    (hsites : ∀ b, V.blockSites (ι b) = T.fitSites b) (hcoeff : ∀ b, V.blockCoeff (ι b) = T.fitCoeff b)
    (hneu : ∀ (M : List (Fin V.pieces)) (t' : Expr R.signature [] (M.map V.base)), Bend.IsFlatTreeState t' →
      ∀ ℓ', W.NeutralMap (U := []) (W.bentTree Ch M t' ℓ'))
    (hB : couponArityBound R.signature ≤ bound) (b₀ : Fin V.blockCount) {proj : R.LetterProjections V.base}
    {pass : R.Passages V.base} {e : W.Atom} (hFe : F e)
    (heh : R.prod e.1 h = e.1) (hpar : par e = V.parity) (ρe : W.AtomReading Ch.ty V.spin V.parity e)
    (hρop : ∀ (U : List (Fin V.pieces)) (x : R.OMap [] (W.wword (U.map Ch.ty))), (ρT e).op U x = ρe.op U x)
    (U : List (Fin V.pieces)) {w : List (Fin R.letters)} (hU : U.map V.base = w) {t : Expr R.signature [] w}
    (ht : Bend.IsFlatTreeState t) (ℓ : Expr.Labels R.Perms R.readerCount t) (htm : R.topLabel t ℓ = 1)
    {z : R.Reg → L.K} (hzC : R.IsCentral z) (hez : R.prod e.1 z = e.1)
    (hfix : ocomp laws (readerWord laws rd U) (ocast R rfl hU.symm (ocut R z (termOf R laws t ℓ))) =
      ocast R rfl hU.symm (ocut R z (termOf R laws t ℓ)))
    (hT0 : ocut R e.1 (termOf R laws t ℓ) ≠ 0) :
    ∃ J : List ℕ → Fin V.blockCount,
      treeBlockListP R.slotAct (fun n _ => V.marginalIdxAt proj pass b₀ (W.treeSpinorAt Ch ρe) (T.atMask ι e) U t ℓ n)
        t ℓ =
        ((treeVertices R.slotAct t ℓ).map TreeVertex.positions).map (fun pos => (J pos, pos)) ∧
      ∀ pos ∈ (treeVertices R.slotAct t ℓ).map TreeVertex.positions,
        V.IsMarginalBlock proj pass U pos (W.treeSpinorAt Ch ρe U t ℓ) (J pos) ∧
          ∃ b₁ : Fin T.count, J pos = ι (Fin.castAdd (Fintype.card (BoundedWord V.pieces bound)) b₁) ∧
            T.member b₁ = e := by
  subst hU
  rw [ocast_rfl] at hfix
  have hzT0 : ocut R e.1 (ocut R z (termOf R laws t ℓ)) ≠ 0 := by
    rw [ocut_ocut laws, hez]
    exact hT0
  obtain ⟨e', he⟩ := Option.ne_none_iff_exists'.mp (trm_ne_none_of_ocut hrb hclose hreach heh U hfix hzT0)
  refine ⟨fun pos => VerificationData.rowIdx b₀ ((List.finRange V.blockCount).map fun b =>
    if T.atMask ι e b then V.margCode proj pass U pos (W.treeSpinorAt Ch ρe U t ℓ) b else 0), ?_, fun pos hpos => ?_⟩
  · unfold treeBlockListP
    apply List.ext_getElem (by simp)
    intro i h1 h2
    have hi : i < (treeVertices R.slotAct t ℓ).length := by simpa using h1
    simp [VerShared.marginalIdxAt, VerificationData.vertexPositions, List.getElem?_eq_getElem hi]
  · obtain ⟨hm, hmarg⟩ := V.maskedIdx_isMarginal proj pass b₀ (T.atMask ι e) U pos (W.treeSpinorAt Ch ρe U t ℓ)
      (exists_atMask_marginal_tree hA hW hC hRd hrb hri hra snake hb hlsupp hT8 hTS T hρT hFa ι hsites hcoeff hneu hB
        hFe hpar ρe hρop U ht ℓ htm hzC hez hfix he hT0 pos hpos)
    exact ⟨hmarg, (T.atMask_eq_true_iff ι e _).mp hm⟩

/-- The positions of a cap of a cap system are those of `capVertices`. -/
theorem capPositions_eq_capVertices {w : List (Fin R.letters)} {c : Expr R.signature w []} (hc : IsCapSystem c)
    (ℓ : Expr.Labels R.Perms R.readerCount c) (n : ℕ) :
    VerificationData.capPositions c ℓ n =
      ((capVertices c ℓ (List.range w.length))[n]?).elim [] CapVertex.positions := by
  unfold VerificationData.capPositions
  rw [← capVerticesTw_fst hc ℓ (List.range w.length) (List.replicate w.length 1), List.getElem?_map]
  cases (capVerticesTw c ℓ (List.range w.length) (List.replicate w.length 1))[n]? <;> rfl

end RecordDatum.WholeLifts

/-! ### The window states of the wire extension at the stored block indices -/

open RecordDatum.WholeLifts

variable {L : ExactFieldPresentation} {F : RecordDatum L} {lawsF : F.Laws} {Wd : F.WireLetters}

/-- **The window states at the atoms below `c₀` of the wire extension, at the stored block indices**
(Section 15): `capWindowStatesAt_wire_of_stored` at the tree indices of the masked marginals of the
blocks stored at each atom (`exists_masked_treeBlocks`, the groups being within the largest arity `hB`) and the cap
indices of the stored blocks of the transported normalized cap densities, read on the original word of pieces
(`StoredTable.capStoredIdx`, `StoredTable.capChainStored_of_data`). -/
theorem capWindowStatesAt_wire_atom (hWd : Wd.Laws)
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
    (hB : couponArityBound (F.adjoinWire Wd).signature ≤ bound) (b₀ : Fin V.blockCount) :
    ∀ a : AtomsBelow 𝒲 c₀,
      V.CapWindowStatesAt (windowReadingFused 𝒲 V Ch c₀ hL ρ hρ)
        (leftOfSel (wembSel Wd (F.pieceOfTable pieceAt))) (wembSel Wd (F.pieceOfTable pieceAt))
        (WembDom Wd lawsF P)
        (V.windowPairSel (wembSel Wd (F.pieceOfTable pieceAt))
          (fun e => V.inputIdxAt pa (V.marginalIdxAt proj pass b₀ (𝒲.treeSpinorAt Ch (ρ e)) (T.atMask ι e.1)))
          (fun e => V.inputCapIdxAt pa (T.capStoredIdx ι b₀ e.1)) (V.blockStepOf T ι)) Q a := by
  refine capWindowStatesAt_wire_of_stored (proj := proj) (pass := pass) hWd hL ρ hρ pieceAt pa hpa hpb P Q hQ T hρT
    hFa hFb hρop hpar hA hTS ι hsites hcoeff hp hlsupp hT8 hw3 hrf hreach hzC hzs hzz hez hfix hneu _ _ ?_ ?_
  · intro e w t c hd ht hc hnat hQc ℓ j hj htop hlast hnz
    have hU₀ := treeSel_pieceOfTable_map_of_wembDom Wd pa pieceAt hpa hpb hd ℓ.2.1
    have htm := (ocut_spinePrefix_ne_zero_of_spineNZ (hQc.mono hQ).is_cap_system hnat ℓ j hj.le htop hlast hnz).1
    have hT0 := WholeLifts.ocut_tree_ne_zero_of_spineNZ (hQc.mono hQ) hnat ℓ j hj.le htop hlast hnz
    exact exists_masked_treeBlocks hA hL.hW hL.hC hL.hR hL.hrb hL.hri hL.hra hL.snake hL.hb
      hlsupp hT8 hTS hL.hclose hreach T hρT hFa ι hsites hcoeff hneu hB b₀ (hFb e) e.2 (hpar e) (ρ e) (hρop e) _ hU₀
      (Bend.readAll_flat ht) ℓ.2.1 htm hzC (hez e) (hfix t c hd ℓ hU₀) hT0
  · intro e w t c hd ht hc hnat hQc ℓ j hj htop hlast hnz
    have hU₀ := treeSel_pieceOfTable_map_of_wembDom Wd pa pieceAt hpa hpb hd ℓ.2.1
    obtain ⟨hcd, -⟩ := capChainData_of_spineNZ hL.hW hL.hR hL.hrb hL.hri hL.hra hp
      hL.hsplit hL.hclose hreach e.2 hzC (hez e) (hQc.mono hQ) hnat ℓ j hj.le htop hlast hU₀ (hfix t c hd ℓ hU₀) hnz
    have hlen0 : (treeSel (F.adjoinWire Wd).slotAct ((F.adjoinWire Wd).pieceOfTable pa) (Bend.readAll t)
        ℓ.2.1).length = w.length := by
      have h' := congrArg List.length hU₀
      rwa [List.length_map] at h'
    have horig₀ : (List.range w.length).map
        (fun q => (treeSel (F.adjoinWire Wd).slotAct ((F.adjoinWire Wd).pieceOfTable pa) (Bend.readAll t)
          ℓ.2.1)[q]?) =
        (treeSel (F.adjoinWire Wd).slotAct ((F.adjoinWire Wd).pieceOfTable pa) (Bend.readAll t) ℓ.2.1).map
          some := by
      rw [← hlen0]
      exact map_getElem?_range _
    have hag₀ : PrefixAgree Ch e.1
        (treeSel (F.adjoinWire Wd).slotAct ((F.adjoinWire Wd).pieceOfTable pa) (Bend.readAll t) ℓ.2.1)
        (treeSel (F.adjoinWire Wd).slotAct ((F.adjoinWire Wd).pieceOfTable pa) (Bend.readAll t) ℓ.2.1)
        (List.range w.length) := by
      rw [← hlen0]
      exact prefixAgree_range e.1 _
    exact T.capChainStored_of_data hρT hA hL.hW hL.hrb hL.hra hTS hL.hC hL.hR hL.hri hL.snake
      hL.hb hlsupp hw3 hrf hT8 hB hFa ι b₀ (hFb e) _ (hQc.mono hQ) ℓ.2.2 j _ (List.range w.length) _
      (fun i => congrArg (T.capBlockAt ι b₀ e.1 _) (capPositions_eq_capVertices hc ℓ.2.2 i)) horig₀ hag₀ hcd

end SymPlGH.Evaluation.Odd.Record
