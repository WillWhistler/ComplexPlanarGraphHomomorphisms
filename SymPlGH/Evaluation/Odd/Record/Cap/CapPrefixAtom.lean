module

public import SymPlGH.Evaluation.Odd.Record.Cap.CapPrefixRecord

@[expose] public section

attribute [local simp] Function.swap

/-!
# The prefix test at an atom

Theorem 15.22 and Lemma 15.23 (the partial-overlap test of the two block lists).

At an atom `e` of the scalar algebra of the whole lifts, along a natural cap system of letter caps after a flat tree
state read on every letter, at labels with the root and the last label of the prefix `1`: the state of the spine at
depth `n + 1` started at the cut by `e` is nonzero exactly when the top of the tree state and the labels of the first
`n` layers are `1`, the local tests of the first `n` caps pass at `e` (`CapLiveAt`), and the partial overlap of the
tree blocks against the first `n` printed cap blocks does not vanish (`WholeLifts.atomPrefix_iff`).
-/

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open Bend (IsFlatTreeState readAll)
open scoped Kronecker

namespace RecordDatum

/-! ### The spine test at an atom as the cut density of the prefix -/

section Spine

variable {L : ExactFieldPresentation} {R : RecordDatum L} (laws : R.Laws)

omit laws in
/-- The label of the node after the first layers of a cap system with labels `1` is `1`. -/
theorem depthLab_of_layersOne {w : List (Fin R.letters)} {c : Expr R.signature w []} (hc : IsCapSystem c) :
    ∀ (ℓ : Expr.Labels R.Perms R.readerCount c) (n : ℕ), R.LayersOne c ℓ n → R.depthLab c ℓ n = 1 := by
  induction hc with
  | done => intro ℓ n h; cases n <;> exact h
  | @cap l r k hk rest _ ih =>
    intro ℓ n h
    cases n with
    | zero => exact h
    | succ n => exact ih ℓ.2.2 n h.2.2.2.2.2.2

omit laws in
/-- **The columns of the cut**: some column `s` of `M L_z` is nonzero exactly when `M L_z` is. -/
theorem exists_mulVec_cutStart_ne_zero_iff_cutMat {w : List (Fin R.letters)}
    (M : Matrix (R.Reg × WordIdx R.letterDim w) (R.Reg × WordIdx R.letterDim []) L.K) (z : R.Reg → L.K) :
    (∃ s, M *ᵥ R.cutStart z s ≠ 0) ↔ M * R.cutMat z ≠ 0 := by
  have key : ∀ s, M *ᵥ R.cutStart z s = fun p => (M * R.cutMat z) p (s, ()) := by
    intro s
    funext p
    simp only [Matrix.mulVec, dotProduct, Matrix.mul_apply, cutStart, cutMat, Matrix.of_apply]
  constructor
  · rintro ⟨s, hs⟩ h0
    apply hs
    rw [key s, h0]
    rfl
  · intro h
    by_contra hne
    push Not at hne
    apply h
    ext p ⟨s, ⟨⟩⟩
    have := congrFun (hne s) p
    rw [key s] at this
    exact this

/-- The cut of a term at top label `1` at the unit is the value at the unit times the cut. -/
theorem atUnit_ocut_termOf {w : List (Fin R.letters)} (e : Expr R.signature [] w)
    (ℓ : Expr.Labels R.Perms R.readerCount e) (htop : R.topLabel e ℓ = 1) (z : R.Reg → L.K) :
    atUnit (R.regAlgebra laws) (ocut R z (Record.termOf R laws e ℓ)) = R.termX laws e ℓ * R.cutMat z := by
  rw [atUnit_ocut, ← R.pass_termOf_one laws e ℓ htop z]
  congr 1
  ext ⟨i, ⟨⟩⟩ ⟨b, ⟨⟩⟩
  simp [cutMat, Matrix.kroneckerMap_apply]

/-- **The density of a cut state is the cut density** of a state commuting with the left multiplications, at a central
self-adjoint idempotent. -/
theorem ocomp_ocut_oadj_ocut {w : List (Fin R.letters)} {z : R.Reg → L.K} (hz : R.IsCentral z)
    (hzs : R.star z = z) (hzz : R.prod z z = z) (T : R.OMap [] w) (hT : R.LeftLinear T)
    (hT' : ∀ x, (leftMulR (R.regAlgebra laws) x ⊗ₖ (1 : Matrix (WordIdx R.letterDim w) (WordIdx R.letterDim w) L.K)) *
      atUnit (R.regAlgebra laws) T = atUnit (R.regAlgebra laws) T * (leftMulR (R.regAlgebra laws) x ⊗ₖ
        (1 : Matrix (WordIdx R.letterDim []) (WordIdx R.letterDim []) L.K))) :
    ocomp laws (ocut R z T) (oadj laws (ocut R z T)) = ocut R z (ocomp laws T (oadj laws T)) := by
  rw [oadj_ocut laws hz T hT', hzs, ← ocut_ocomp, ocomp_ocut_right laws hz T _ hT hT', ocut_ocut laws, hzz]

/-- A cast map vanishes iff the map does. -/
theorem ocast_eq_zero_iff {u v u' v' : List (Fin R.letters)} (hu : u = u') (hv : v = v') (G : R.OMap u v) :
    ocast R hu hv G = 0 ↔ G = 0 := by
  subst hu hv
  rfl

/-- **The spine test at a cut is the nonvanishing of the cut density of the prefix** (for Lemma 15.23): at labels with
the root `1` whose first `n` layers and the top label after them are `1`, along a cap system, the state of the spine at
depth `n + 1` started at some column of the cut by a central self-adjoint idempotent `z` is nonzero exactly when the
density of the prefix of depth `n + 1` cut by `z` is. -/
theorem exists_spineNZ_cutStart_iff_ocut {w : List (Fin R.letters)} (m : Expr R.signature [] w)
    {c : Expr R.signature w []} (hc : IsCapSystem c) (ℓ : Expr.Labels R.Perms R.readerCount (Expr.comp m c))
    (htop : R.topLabel _ ℓ = 1) (n : ℕ) (hn : n ≤ R.capCount c) (hones : R.LayersOne c ℓ.2.2 n)
    {z : R.Reg → L.K} (hz : R.IsCentral z) (hzs : R.star z = z) (hzz : R.prod z z = z) :
    (∃ s, R.spineNZ laws (Expr.comp m c) ℓ (R.cutStart z s) (n + 1)) ↔
      ocut R z (ocomp laws (Record.termOf R laws (R.spinePrefix (Expr.comp m c) (n + 1)).2
          (R.spinePrefixLabels (Expr.comp m c) ℓ (n + 1)))
        (oadj laws (Record.termOf R laws (R.spinePrefix (Expr.comp m c) (n + 1)).2
          (R.spinePrefixLabels (Expr.comp m c) ℓ (n + 1))))) ≠ 0 := by
  have hk : n + 1 ≤ R.capCount (Expr.comp m c) := by simp only [capCount]; omega
  have hdl : R.depthLab (Expr.comp m c) ℓ (n + 1) = 1 := depthLab_of_layersOne hc ℓ.2.2 n hones
  have htopP : R.topLabel (R.spinePrefix (Expr.comp m c) (n + 1)).2
      (R.spinePrefixLabels (Expr.comp m c) ℓ (n + 1)) = 1 := by
    rw [R.topLabel_spinePrefix]
    exact htop
  have hTl : R.LeftLinear (Record.termOf R laws (R.spinePrefix (Expr.comp m c) (n + 1)).2
      (R.spinePrefixLabels (Expr.comp m c) ℓ (n + 1))) := R.term_leftLinear laws _ _
  have hT' : ∀ x, (leftMulR (R.regAlgebra laws) x ⊗ₖ
      (1 : Matrix (WordIdx R.letterDim (R.spinePrefix (Expr.comp m c) (n + 1)).1)
        (WordIdx R.letterDim (R.spinePrefix (Expr.comp m c) (n + 1)).1) L.K)) *
      atUnit (R.regAlgebra laws) (Record.termOf R laws (R.spinePrefix (Expr.comp m c) (n + 1)).2
        (R.spinePrefixLabels (Expr.comp m c) ℓ (n + 1))) =
      atUnit (R.regAlgebra laws) (Record.termOf R laws (R.spinePrefix (Expr.comp m c) (n + 1)).2
        (R.spinePrefixLabels (Expr.comp m c) ℓ (n + 1))) * (leftMulR (R.regAlgebra laws) x ⊗ₖ
        (1 : Matrix (WordIdx R.letterDim []) (WordIdx R.letterDim []) L.K)) := fun x => by
    have hX := R.twisted_termX laws (R.spinePrefix (Expr.comp m c) (n + 1)).2
      (R.spinePrefixLabels (Expr.comp m c) ℓ (n + 1)) x
    rw [htopP, laws.slotAction_one, Matrix.one_mulVec] at hX
    exact hX.symm
  rw [← ocomp_ocut_oadj_ocut laws hz hzs hzz _ hTl hT',
    exists_congr fun s => R.spineNZ_iff_termX laws (Expr.comp m c) ℓ (R.cutStart z s) (n + 1) hk hdl,
    exists_mulVec_cutStart_ne_zero_iff_cutMat,
    ← atUnit_ocut_termOf laws _ _ htopP z]
  have hσ := leftLinear_ocut_central laws hz hTl
  constructor
  · intro h h0
    apply h
    rw [VerificationData.eq_zero_of_comp_oadj_self hσ h0]
    ext p q
    simp [atUnit]
  · intro h h0
    apply h
    rw [R.eq_leftExtend_atUnit laws hσ, h0, leftExtend_zero laws]
    ext p q
    simp [ocomp, compNode]

end Spine

namespace WholeLifts

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {W : R.WholeLifts laws}
  {V : VerShared R laws} {rd : R.PieceReaders V.base}

variable (rd) in
/-- **The local tests of the first `n` caps at an atom** (for Lemma 15.23): at every layer `(1_l ⊗ X ⊗ 1_r) ;
rest` the current word is `Lw ++ [b, a] ++ Rw` with `|Lw| = |l|`, the cap returns to the atom `k` reached after `Lw`,
the words with and without the cap are live from `e` and the Gram of the cap state is a positive multiple `a₀` of the
atom `k`; after the `n` caps the remaining word is live from `e`. -/
def CapLiveAt (e : W.Atom) : ∀ {u v : List (Fin R.letters)} (_c : Expr R.signature u v),
    Expr.Labels R.Perms R.readerCount _c → List (Fin V.pieces) → ℕ → Prop
  | _, _, .comp (.tensor (.tensor (.id l) _) (.id _)) rest, ℓ, U, n + 1 =>
      ∃ (Lw Rw : List (Fin V.pieces)) (b a : Fin V.pieces), U = Lw ++ [b, a] ++ Rw ∧ Lw.length = l.length ∧
        (∃ (hba : V.base a = R.dual (V.base b)) (k f f' : W.Atom) (a₀ : L.K),
          W.trm rd e Lw = some k ∧ W.trm rd k [b, a] = some k ∧
          W.trm rd e (Lw ++ [b, a] ++ Rw) = some f ∧ W.trm rd e (Lw ++ Rw) = some f' ∧
          (∃ r : ℝ, 0 < r ∧ L.complexEmbedding a₀ = r) ∧
          ocut R k.1 (ocomp laws (oadj laws (capState laws rd b a hba)) (capState laws rd b a hba)) =
            a₀ • ocut R k.1 (oid laws [])) ∧
        CapLiveAt e rest ℓ.2.2 (Lw ++ Rw) n
  | _, _, _, _, U, _ => (W.trm rd e U).isSome

/-- **The word left by the local tests is live**: after the first `n` letter caps whose local tests pass, the word of
the pieces at the remaining positions is live from `e`. -/
theorem capLiveAt_final (e : W.Atom) (U₀ : List (Fin V.pieces)) {w : List (Fin R.letters)}
    {c : Expr R.signature w []} (hc : R.CapsUse R.IsLetterCap c) :
    ∀ (ℓ : Expr.Labels R.Perms R.readerCount c) (n : ℕ) (U : List (Fin V.pieces)) (orig : List ℕ),
      U.map V.base = w → orig.map (fun q => U₀[q]?) = U.map some → CapLiveAt rd e c ℓ U n →
        ∃ Uf : List (Fin V.pieces), (W.trm rd e Uf).isSome ∧
          (R.capRemainPos c ℓ orig n).map (fun q => U₀[q]?) = Uf.map some := by
  induction hc with
  | done =>
    intro ℓ n U orig _ horig h
    refine ⟨U, ?_, ?_⟩
    · cases n <;> exact h
    · cases n <;> exact horig
  | @cap l r k hk rest hPk _ ih =>
    intro ℓ n U orig hUw horig h
    cases n with
    | zero => exact ⟨U, h, horig⟩
    | succ n =>
      obtain ⟨Lw, Rw, b, a, rfl, hlen, -, hrest⟩ := h
      have hin : R.signature.input k = [R.dual (R.capLetterOf k hPk), R.capLetterOf k hPk] :=
        signature_cap_input k (not_lt_coupons_of_isLetterCap hPk) (not_lt_cups_of_isLetterCap hPk)
      have hlen2 : (R.signature.input k).length = 2 := by rw [hin]; rfl
      have hU' : Lw.map V.base ++ ([b, a].map V.base ++ Rw.map V.base) = l ++ (R.signature.input k ++ r) := by
        simpa only [List.map_append, List.append_assoc] using hUw
      obtain ⟨hl, hU''⟩ := List.append_inj hU' (by rw [List.length_map, hlen])
      obtain ⟨-, hr⟩ := List.append_inj hU'' (by rw [hlen2]; rfl)
      refine ih ℓ.2.2 n (Lw ++ Rw) _ (by rw [List.map_append, hl, hr, List.append_nil]) ?_ hrest
      show (orig.take l.length ++ orig.drop (l.length + (R.signature.input k).length)).map (fun q => U₀[q]?) =
        (Lw ++ Rw).map some
      have h1 : (Lw.map some ++ [b, a].map some ++ Rw.map some).take Lw.length = Lw.map some := by
        rw [List.append_assoc]
        exact List.take_left' (by simp)
      have h2 : (Lw.map some ++ [b, a].map some ++ Rw.map some).drop (Lw.length + 2) = Rw.map some := by
        rw [show Lw.length + 2 = (Lw.map some ++ [b, a].map some).length by simp, List.drop_left]
      rw [hlen2, ← hlen, List.map_append, List.map_take, List.map_drop, horig, List.map_append, List.map_append, h1,
        h2, List.map_append]

/-- **The partial overlap is read on the remaining positions** (Lemma 15.23): some partial overlap of the tree blocks
against the consumed blocks of a nest does not vanish exactly when the vector of the remaining pieces does not. -/
theorem exists_overlap_ne_zero_iff_blockVec (U₀ : List (Fin V.pieces)) (tree bl : List (Fin V.blockCount × List ℕ))
    (orig : List ℕ) (U : List (Fin V.pieces)) (hnest : CapNest U₀.length (bl.map Prod.snd) orig)
    (horig : orig.map (fun q => U₀[q]?) = U.map some) :
    (∃ x : Overlap.Assignment (S := V.pieceAlphabet) U₀,
      blockPartialOverlapC V.blockCoeff ((U₀, (tree, bl)) : Overlap.RawProductPair V.pieceAlphabet V.blockCount) x ≠
        0) ↔ ∃ t : WordIdx V.spin U, V.blockVec U₀ (productValueC V.blockCoeff tree) bl orig U t ≠ 0 := by
  classical
  constructor
  · rintro ⟨x, hx⟩
    rw [blockPartialOverlapC_eq_gvecP (S := V.pieceAlphabet) V.blockCoeff U₀ tree bl orig hnest x] at hx
    obtain ⟨t, ht⟩ := exists_wordIdx_letters (S := V.pieceAlphabet) x horig
    refine ⟨t, ?_⟩
    show gvecP (S := V.pieceAlphabet) V.blockCoeff U₀ (productValueC V.blockCoeff tree) bl orig (wordIdxNats t) ≠ 0
    rw [ht]
    exact hx
  · rintro ⟨t, ht⟩
    have ht' : gvecP (S := V.pieceAlphabet) V.blockCoeff U₀ (productValueC V.blockCoeff tree) bl orig
        (wordIdxNats t) ≠ 0 := ht
    obtain ⟨x, -, hx⟩ := Finset.exists_ne_zero_of_sum_ne_zero ht'
    have hxl : orig.map (Overlap.letterAt x) = wordIdxNats t := by
      by_contra hne
      exact hx (ite_eq_right hne)
    refine ⟨x, ?_⟩
    rw [blockPartialOverlapC_eq_gvecP (S := V.pieceAlphabet) V.blockCoeff U₀ tree bl orig hnest x, hxl]
    exact ht'

variable (hW : W.Laws) {Ch : W.LocalCharts rd} (hC : Ch.Laws) (hRd : W.ReaderLaws rd)
  (hrb : ∀ a, R.OBimod laws (rd a)) (hri : ∀ a, ocomp laws (rd a) (rd a) = rd a)
  (hra : ∀ a, oadj laws (rd a) = rd a) (snake : R.Snake) (hb : R.StandardBends) (hp : R.PivotalBends')
  (hlsupp : ∀ (a : Fin V.pieces) (e : W.Atom), W.reach rd a e ≠ none → R.prod e.1 (Ch.leftSupp a) = e.1)
  (hT : TransportFacts Ch) (hw3 : W3Facts Ch) {z : R.Reg → L.K} (hrf : ReadingFacts Ch z)

include hW hC hRd hrb hri hra snake hb hp hlsupp hT hw3 hrf in
/-- **The prefix test at an atom** (for Lemma 15.23): at labels with the root `1` and the last label of the
prefix `1`, after a flat tree state read on every letter, along a natural cap system of letter caps, the state of the
spine at depth `n + 1` started at the cut by the atom `e` is nonzero exactly when the top of the tree state and the
labels of the first `n` layers are `1`, the local tests of the first `n` caps pass at `e`, and the partial overlap of
the tree blocks `tree` (the marginals of Theorem 15.20 read at `e`) against the first `n` printed cap blocks `blk i`
(the stored blocks of the normalized cap densities) does not vanish. The reading at `e` vanishes
exactly at the zero neutral
state (`hfaith`); a nonzero state passes the local tests (`hliveOf`), and passing local tests give the data of the caps
at `e` (`hchainOf`). -/
theorem atomPrefix_iff {e : W.Atom} (hzC : R.IsCentral z) (hzs : R.star z = z)
    (hzz : R.prod z z = z) (hez : R.prod e.1 z = e.1)
    {op : ∀ U : List (Fin V.pieces), R.OMap [] (W.wword (U.map Ch.ty)) →
      Matrix (WordIdx V.spin U) (WordIdx V.spin U) ℂ} (hop : PrefixReading Ch e op)
    (hfaith : ∀ (U : List (Fin V.pieces)) (x : R.OMap [] (W.wword (U.map Ch.ty))), W.NeutralAt e (U := []) x →
      (op U x = 0 ↔ x = 0))
    {w : List (Fin R.letters)} {t₀ : Expr R.signature [] w} {c : Expr R.signature w []}
    (hcap : R.CapsUse R.IsLetterCap c) (hnat : R.CapsNatural laws c)
    (ℓ : Expr.Labels R.Perms R.readerCount (Expr.comp (readAll t₀) c)) (htop : R.topLabel _ ℓ = 1)
    (n : ℕ) (hn : n ≤ R.capCount c) (hlast : R.lastLab (Expr.comp (readAll t₀) c) ℓ (n + 1) = 1)
    (tree : List (Fin V.blockCount × List ℕ))
    (U₀ : List (Fin V.pieces)) (hU₀ : U₀.map V.base = w)
    (x₀ : R.OMap [] (W.wword (U₀.map Ch.ty)))
    (c₀ : L.K) (hx₀ : W.NeutralAt e (U := []) x₀) (hc₀ : ∃ r : ℝ, 0 < r ∧ L.complexEmbedding c₀ = r)
    (hD₀ : ocut R e.1 (ocast R hU₀.symm hU₀.symm (ocomp laws (Record.termOf R laws (readAll t₀) ℓ.2.1)
        (oadj laws (Record.termOf R laws (readAll t₀) ℓ.2.1)))) =
      c₀ • ocut R e.1 (W.act Ch U₀ x₀))
    (hread₀ : op U₀ x₀ =
      Matrix.vecMulVec
        (V.blockVec U₀
          (productValueC V.blockCoeff tree) [] (List.range w.length)
          U₀)
        (Star.star (V.blockVec U₀
          (productValueC V.blockCoeff tree) [] (List.range w.length)
          U₀)))
    (blk : ℕ → Fin V.blockCount)
    (hliveOf : (∃ s, R.spineNZ laws (Expr.comp (readAll t₀) c) ℓ (R.cutStart e.1 s) (n + 1)) →
      CapLiveAt rd e c ℓ.2.2 U₀ n)
    (hchainOf : CapLiveAt rd e c ℓ.2.2 U₀ n →
      CapChainAt Ch e op blk c ℓ.2.2 U₀ n)
    (hfix₀ : ocomp laws (readerWord laws rd U₀)
        (ocast R rfl hU₀.symm (ocut R z (Record.termOf R laws (readAll t₀) ℓ.2.1))) =
      ocast R rfl hU₀.symm (ocut R z (Record.termOf R laws (readAll t₀) ℓ.2.1))) :
    (∃ s, R.spineNZ laws (Expr.comp (readAll t₀) c) ℓ (R.cutStart e.1 s) (n + 1)) ↔
      R.topLabel (readAll t₀) ℓ.2.1 = 1 ∧ R.LayersOne c ℓ.2.2 n ∧
        CapLiveAt rd e c ℓ.2.2 U₀ n ∧
        ∃ x : Overlap.Assignment (S := V.pieceAlphabet)
            U₀,
          blockPartialOverlapC V.blockCoeff
            ((U₀,
              (tree, ((capVertices c ℓ.2.2 (List.range w.length)).take n).mapIdx fun i y => (blk i, y.positions))) :
              Overlap.RawProductPair V.pieceAlphabet V.blockCount) x ≠ 0 := by
  have hcs : IsCapSystem c := hcap.is_cap_system
  have hlen0 : U₀.length = w.length := by
    have h' := congrArg List.length hU₀
    rwa [List.length_map] at h'
  have hrange : (List.range w.length).map
      (fun q => U₀[q]?) =
      U₀.map some := by
    rw [← hlen0]
    exact map_getElem?_range _
  have hact0 : ∀ U : List (Fin V.pieces), W.act Ch U 0 = 0 := fun U => by
    have h := act_smul Ch U (0 : L.K) 0
    rwa [zero_smul, zero_smul] at h
  have hspine := R.exists_spineNZ_cutStart_iff_ocut laws (readAll t₀) hcs ℓ htop n hn
  constructor
  · rintro ⟨s₀, hs₀⟩
    obtain ⟨htm, hones⟩ := layersOne_of_spineNZ hcs hnat (readAll t₀) ℓ n htop hlast _ hs₀
    have hlive := hliveOf ⟨s₀, hs₀⟩
    obtain ⟨U, hU, hnest, horig, x, c', hxN, -, hD, hread⟩ := capPrefixInv_record hW hC hRd hrb hri hra snake hb
      hp hlsupp hT hw3 hrf hzC hzs hzz hez hop hcap hnat ℓ htop htm n hones tree U₀ hU₀ x₀ c₀ hx₀ hc₀ hD₀ hread₀
      blk (hchainOf hlive) hfix₀
    refine ⟨htm, hones, hlive, ?_⟩
    have hDne := (hspine hones e.2.1.1 e.2.2.1 e.2.2.2.1).mp ⟨s₀, hs₀⟩
    have hDne' : ocut R e.1 (ocast R hU.symm hU.symm
        (ocomp laws (Record.termOf R laws (R.spinePrefix (Expr.comp (readAll t₀) c) (n + 1)).2
            (R.spinePrefixLabels (Expr.comp (readAll t₀) c) ℓ (n + 1)))
          (oadj laws (Record.termOf R laws (R.spinePrefix (Expr.comp (readAll t₀) c) (n + 1)).2
            (R.spinePrefixLabels (Expr.comp (readAll t₀) c) ℓ (n + 1)))))) ≠ 0 := by
      rw [ocut_ocast, Ne, ocast_eq_zero_iff]
      exact hDne
    have hact : ocut R e.1 (W.act Ch U x) ≠ 0 := by
      intro h0
      apply hDne'
      rw [hD, h0, smul_zero]
    have hx0 : x ≠ 0 := by
      rintro rfl
      apply hact
      rw [hact0, ocut_zero]
    have hop0 : op U x ≠ 0 := fun h => hx0 ((hfaith U x hxN).mp h)
    rw [hread] at hop0
    obtain ⟨t, ht⟩ := (vecMulVec_star_ne_zero_iff _).mp hop0
    exact (exists_overlap_ne_zero_iff_blockVec _ tree _ _ U hnest horig).mpr ⟨t, ht⟩
  · rintro ⟨htm, hones, hlive, hov⟩
    obtain ⟨U, hU, hnest, horig, x, c', hxN, ⟨r', hr', hc'⟩, hD, hread⟩ := capPrefixInv_record hW hC hRd hrb hri
      hra snake hb hp hlsupp hT hw3 hrf hzC hzs hzz hez hop hcap hnat ℓ htop htm n hones tree U₀ hU₀ x₀ c₀ hx₀ hc₀
      hD₀ hread₀ blk (hchainOf hlive) hfix₀
    obtain ⟨t, ht⟩ := (exists_overlap_ne_zero_iff_blockVec _ tree _ _ U hnest horig).mp hov
    have hop0 : op U x ≠ 0 := by
      rw [hread]
      exact (vecMulVec_star_ne_zero_iff _).mpr ⟨t, ht⟩
    have hx0 : x ≠ 0 := fun h => hop0 ((hfaith U x hxN).mpr h)
    obtain ⟨Uf, hUf, hUfo⟩ := capLiveAt_final e _ hcap ℓ.2.2 n _ (List.range w.length) hU₀ hrange hlive
    have hUeq : U = Uf := (List.map_injective_iff.mpr (Option.some_injective _)) (horig.symm.trans hUfo)
    obtain ⟨k, hk⟩ := Option.isSome_iff_exists.mp hUf
    rw [← hUeq] at hk
    have hact : ocut R e.1 (W.act Ch U x) ≠ 0 := by
      intro h0
      apply hx0
      have h1 := act_inj hW hC hrb snake hri hlsupp U hk (y := (0 : R.OMap [] (W.wword (U.map Ch.ty)))) hxN.1
        neutralMap_zero
        (h0.trans (by rw [hact0, ocut_zero]))
      exact hxN.2.symm.trans (h1.trans (ocut_zero _))
    have hc'0 : c' ≠ 0 := by
      rintro rfl
      rw [map_zero] at hc'
      exact hr'.ne' (Complex.ofReal_eq_zero.mp hc'.symm)
    refine (hspine hones e.2.1.1 e.2.2.1 e.2.2.2.1).mpr ?_
    intro h0
    apply hact
    have h1 : ocut R e.1 (ocast R hU.symm hU.symm
        (ocomp laws (Record.termOf R laws (R.spinePrefix (Expr.comp (readAll t₀) c) (n + 1)).2
            (R.spinePrefixLabels (Expr.comp (readAll t₀) c) ℓ (n + 1)))
          (oadj laws (Record.termOf R laws (R.spinePrefix (Expr.comp (readAll t₀) c) (n + 1)).2
            (R.spinePrefixLabels (Expr.comp (readAll t₀) c) ℓ (n + 1)))))) = 0 := by
      rw [ocut_ocast, h0]
      exact (ocast_eq_zero_iff _ _ _).mpr rfl
    rw [hD] at h1
    exact (smul_eq_zero.mp h1).resolve_left hc'0

end WholeLifts

end RecordDatum

end SymPlGH.Evaluation.Odd.Record
