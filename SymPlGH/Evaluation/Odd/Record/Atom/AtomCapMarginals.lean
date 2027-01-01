module

public import SymPlGH.Evaluation.Odd.Record.HullCapForm
public import SymPlGH.Evaluation.Odd.Record.Atom.AtomCapCore
public import SymPlGH.Evaluation.Odd.Record.Cap.CapStoredShared

@[expose] public section

attribute [local simp] Function.swap

/-!
# The stored blocks reading the marginals of the cap systems

Lemma 15.23 (the block densities are marginals of the actual whole density, pairing `u u^*` with
the input of the group and the identity elsewhere; on matching supports the cup and its adjoint give the
positive projection up to a scalar), Lemma 15.24 (the bounded tensor trees).

A block on the letters of a cap of a cap system reads the marginal of the unit spinor of the cap system at an atom
exactly when a neutral state at the atom read as the density of the block, put at the positions of the cap with the
units elsewhere, keeps the trace of the cut cup density (`isMarginalBlock_capSpinorAt_of_placedTrace`).

For a natural cap system of letter caps whose cut cup density has nonzero trace, every cap lies at two positions on
pieces `b a`, returns to the atom `k` reached before it with a nonzero Gram `a₀`, and the transport along the word
before it of the normalized density of the cap at `k`, placed at its positions, keeps that trace
(`placedTrace_capSystem`, from `placedMaskTrace_capSystem`). The block of the cap in a table of stored blocks is the
stored block of that transported density (`StoredTable.capBlockOf_spec`), so it reads the marginal of the unit spinor
of the cap system at the cap (`StoredTable.capStoredIdx_isMarginal`).
-/

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open RecordDatum Bend HullProduct

namespace RecordDatum.WholeLifts

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {W : R.WholeLifts laws} {q : ℕ}
  {CL : RecordCodeLegs R laws q} {X : LegGens R q} {V : VerShared R laws} {proj : R.LetterProjections V.base}
  {pass : R.Passages V.base} {rd : R.PieceReaders V.base} {Ch : W.LocalCharts rd}

/-- **A block reads the marginal of a cap system at a cap when its placed realizing state keeps the trace**
(Section 15): at an atom `e` of a lawful family closed along the words, for a cap system whose cut cup
density has nonzero trace, a block fitting the pieces at the positions of the cap `n`, of squared norm one, with a
neutral state `s` at `e` of the letters there read as its density, reads the marginal of the unit spinor of the cap
system at the cap when the trace of `s` placed at the positions of the cap against the cut cup density is the trace of
that density. -/
theorem isMarginalBlock_capSpinorAt_of_placedTrace (hA : W.CarriesActual CL X Ch) (hW : W.Laws) (hC : Ch.Laws)
    (hRd : W.ReaderLaws rd) (hrb : ∀ a, R.OBimod laws (rd a)) (hri : ∀ a, ocomp laws (rd a) (rd a) = rd a)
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
    (hneuCap : ∀ (M : List (Fin V.pieces)) (cs' : Expr R.signature (M.map V.base) []), IsCapSystem cs' →
      ∀ ℓ', W.NeutralMap (U := []) (W.bentCap Ch M cs' ℓ'))
    (hreach : ∀ (a : Fin V.pieces) (e : W.Atom), ocut R e.1 (rd a) ≠ 0 → W.reach rd a e ≠ none)
    {e : W.Atom} (hFe : Fa e) (hpar : par e = V.parity) (U : List (Fin V.pieces))
    {cs : Expr R.signature (U.map V.base) []} (hcs : IsCapSystem cs) (ℓ : Expr.Labels R.Perms R.readerCount cs)
    (hD : densTrace laws rd e U (cupOf laws cs ℓ) ≠ 0) (n : ℕ)
    (hn : n < (capVerticesTw cs ℓ (List.range (U.map V.base).length)
      (List.replicate (U.map V.base).length 1)).length) (J : Fin V.blockCount)
    (hfit : (VerificationData.capPositions cs ℓ n).map (fun q => U[q]?) = (V.blockSites J).map some)
    (hunit : nsq V.spin (V.blockSites J) (V.blockCoeff J) = 1)
    {s : R.OMap [] (W.wword ((maskW (V.gensWith proj pass) U
      (maskOf U.length (VerificationData.capPositions cs ℓ n))).map Ch.ty))}
    (hsN : W.NeutralAt e (U := []) s)
    (hs : (ρ e).op _ s = vecMulVec (fun w => V.blockCoeff J (wordIdxNats w))
      (Star.star fun w => V.blockCoeff J (wordIdxNats w)))
    (htr : W.placedTrace Ch e U (cupOf laws cs ℓ)
        (W.placeAt proj pass Ch e U (VerificationData.capPositions cs ℓ n) s) =
      densTrace laws rd e U (cupOf laws cs ℓ)) :
    V.IsMarginalBlock proj pass U (VerificationData.capPositions cs ℓ n) (W.capSpinorAt Ch (ρ e) U cs ℓ) J := by
  have hρe := hρ e hFe
  have hex := exists_unitSpinorAt_cap hA hW hC hRd hrb hri hra snake hb hlsupp hmul htrp hT ρ hρ hFa hneuCap hreach
    U hcs ℓ hFe hpar hD
  have hFeq := capSpinorAt_eq (ρ e) U rfl cs ℓ
  have hF := unitSpinorAt_spinorOf (ρ e) U (cupOf laws cs ℓ) _ hex
  obtain ⟨c, hc0, hc, hop, hn1, -⟩ := hF
  obtain ⟨e', he⟩ := exists_trm_of_unitTrace hW hC hreach U (cupOf laws cs ℓ) hc0 hc
  have hN := hneuCap U cs hcs ℓ
  rw [hFeq]
  refine ⟨hfit, hunit, ?_⟩
  exact (margPair_eq_nsq_iff_placedTrace (proj := proj) (pass := pass) hW hC hRd hrb hri hra snake hb hlsupp hρe
    hpar U (twisted_cupOf cs ℓ) (olin_cupOf cs ℓ) hN he hc0 hc _ hop hn1 _ (V.blockCoeff J) hsN hs).2 htr

/-- **The placed density of every cap of a natural cap system keeps the trace of the cut cup density**
(Section 15): for a natural cap system of letter caps on `U` whose cut cup density at `e` has
nonzero trace, the cap `n` lies at two positions `i < j` on pieces `b a`, the word before `i` reaches from `e` an atom
`k` to which the cap returns with a nonzero Gram `a₀`, and every bimodule state at the positions of the cap equal to the
transport along `U.take i` of the normalized density of the cap at `k`, placed with the units elsewhere, keeps the
trace of the cut cup density. -/
theorem placedTrace_capSystem (hW : W.Laws) (hC : Ch.Laws) (hRd : W.ReaderLaws rd) (hrb : ∀ a, R.OBimod laws (rd a))
    (hri : ∀ a, ocomp laws (rd a) (rd a) = rd a) (hra : ∀ a, oadj laws (rd a) = rd a) (snake : R.Snake)
    (hsplit : W.Split) (hp : R.PivotalBends')
    (hreach : ∀ (a : Fin V.pieces) (e : W.Atom), ocut R e.1 (rd a) ≠ 0 → W.reach rd a e ≠ none)
    (U : List (Fin V.pieces)) {cs : Expr R.signature (U.map V.base) []} (hcap : R.CapsUse R.IsLetterCap cs)
    (hnat : R.CapsNatural laws cs) (ℓ : Expr.Labels R.Perms R.readerCount cs) (e : W.Atom)
    (hD : densTrace laws rd e U (cupOf laws cs ℓ) ≠ 0) (n : ℕ)
    (hn : n < (capVerticesTw cs ℓ (List.range (U.map V.base).length)
      (List.replicate (U.map V.base).length 1)).length) :
    ∃ (i j : ℕ) (b a : Fin V.pieces) (hba : V.base a = R.dual (V.base b)) (k : W.Atom) (a₀ : L.K),
      VerificationData.capPositions cs ℓ n = [i, j] ∧ i < j ∧ U[i]? = some b ∧ U[j]? = some a ∧
      W.trm rd e (U.take i) = some k ∧ W.trm rd k [b, a] = some k ∧ a₀ ≠ 0 ∧
      ocut R k.1 (ocomp laws (oadj laws (capState laws rd b a hba)) (capState laws rd b a hba)) =
        a₀ • ocut R k.1 (oid laws []) ∧
      ∀ s : R.OMap [] (W.wword ((maskW (V.gensWith proj pass) U
          (maskOf U.length (VerificationData.capPositions cs ℓ n))).map Ch.ty)), R.OBimod laws s →
        HEq s (W.transportPath Ch (U := []) (U.take i) (W.capDensity Ch b a hba k a₀)) →
        W.placedTrace Ch e U (cupOf laws cs ℓ)
            (W.placeAt proj pass Ch e U (VerificationData.capPositions cs ℓ n) s) =
          densTrace laws rd e U (cupOf laws cs ℓ) := by
  have hcs := hcap.is_cap_system
  have hn' : n < (capVertices cs ℓ (List.range (U.map V.base).length)).length := by
    rwa [← capVerticesTw_fst hcs ℓ _ (List.replicate (U.map V.base).length 1), List.length_map]
  have hx := List.getElem?_eq_getElem hn'
  have hP : VerificationData.capPositions cs ℓ n =
      (capVertices cs ℓ (List.range (U.map V.base).length))[n].positions := by
    unfold VerificationData.capPositions
    rw [show (fun x : CapVertex R.signature R.Perms × List R.Perms => x.1.positions) =
      CapVertex.positions ∘ Prod.fst from rfl, ← Option.map_map, ← List.getElem?_map,
      capVerticesTw_fst hcs, hx]
    rfl
  obtain ⟨i, j, b, a, hba, k, a₀, hpos, hij, hb, ha, hek, hret, ha₀, hgram, htr⟩ :=
    placedMaskTrace_capSystem (G' := V.gensWith proj pass) (Ch := Ch) hW hC hRd hrb hri hra snake hsplit hp hreach
      hcap hnat ℓ U rfl e hD n _ hx
  refine ⟨i, j, b, a, hba, k, a₀, hP.trans hpos, hij, hb, ha, hek, hret, ha₀, hgram, ?_⟩
  rw [hP, hpos]
  intro s hsb hs
  have h := htr s hsb hs
  unfold placedTrace
  rw [placeAt_eq_ocut hW e U [i, j] s]
  exact h

/-- **The laws of the readings below the zero element hold**: no atom lies below `0`, so the compression law is void;
the transport and neutrality laws hold at every atom. -/
theorem readingFacts_zero (hW : W.Laws) (hC : Ch.Laws) (hRd : W.ReaderLaws rd) (hrb : ∀ a, R.OBimod laws (rd a))
    (hri : ∀ a, ocomp laws (rd a) (rd a) = rd a) (hra : ∀ a, oadj laws (rd a) = rd a) (snake : R.Snake) :
    ReadingFacts Ch (0 : R.Reg → L.K) where
  compress e he _ _ _ _ _ _ _ _ _ := absurd (he.symm.trans (by funext i; simp [RecordDatum.prod])) e.2.2.2.2.1
  transport_stateMul := LocalCharts.transportPath_stateMul hC hW snake hRd hrb hri hra
  transport_counit := LocalCharts.transportPath_unitTrace hC hW snake hRd hrb hri hra
  transport_cut := LocalCharts.transportPath_cutUnit hC hW snake hRd hrb hri hra
  neutralAt_stateMul _ _ _ _ hx hy := neutralAt_stateMulW hW hx hy
  neutralAt_placeMid _ Lw M Rw _ hy := neutralAt_placeMidP hW Ch.ty Lw M Rw hy
  neutralAt_placeExt _ Lw M Rw _ hy := neutralAt_placeExtP hW Ch.ty Lw M Rw hy
  neutralAt_midTrace _ Lw M Rw _ _ hy hx := neutralAt_midTraceP hW Ch.ty Lw M Rw hy hx

section Producer

variable {par : W.Atom → Fin V.pieces → ℕ → ZMod 2} {ρ : ∀ k : W.Atom, W.AtomReading Ch.ty V.spin (par k) k}
  {bound : ℕ} {Fa : W.Atom → Prop}

/-- **The blocks of the caps at an atom read the marginals of the cap systems** (Lemmas 15.23 and 15.24):
for a table of stored blocks over a family closed along the words, at an atom `e` of the family, for a natural
cap system of letter caps whose cut cup density at `e` has nonzero trace, the block of every cap of the stored cap
indices is, through `ι`, a block stored at `e`, and it reads the marginal of the unit spinor of the cap system at the
positions of the cap: it is the stored block of the transported normalized density of the cap
(`StoredTable.capBlockOf_spec`), whose placement keeps the trace of the cut cup density (`placedTrace_capSystem`). -/
theorem StoredTable.capStoredIdx_isMarginal (hA : W.CarriesActual CL X Ch) (hW : W.Laws) (hC : Ch.Laws)
    (hRd : W.ReaderLaws rd) (hrb : ∀ a, R.OBimod laws (rd a)) (hri : ∀ a, ocomp laws (rd a) (rd a) = rd a)
    (hra : ∀ a, oadj laws (rd a) = rd a) (snake : R.Snake) (hb : R.StandardBends)
    (hlsupp : ∀ (a : Fin V.pieces) (e : W.Atom), W.reach rd a e ≠ none → R.prod e.1 (Ch.leftSupp a) = e.1)
    (hmul : ∀ (U : List (Fin V.pieces)) {x y : R.OMap [] (W.wword (U.map Ch.ty))}, R.OBimod laws x →
      R.OBimod laws y → W.act Ch U (W.stateMul (U.map Ch.ty) x y) = ocomp laws (W.act Ch U x) (W.act Ch U y))
    (htrp : ∀ (L' : List (Fin V.pieces)) {e k : W.Atom}, W.trm rd e L' = some k → ∀ {U U' : List W.T}
      {f : R.OMap (W.wword U) (W.wword U')}, W.NeutralMap f → ocut R k.1 f = f →
        W.NeutralMap (W.transportPath Ch L' f) ∧ ocut R e.1 (W.transportPath Ch L' f) = W.transportPath Ch L' f ∧
          ocomp laws (W.rpassWord rd L' U') (otensor laws (W.transportPath Ch L' f) (readerWord laws rd L')) =
            ocomp laws (otensor laws (readerWord laws rd L') f) (W.rpassWord rd L' U))
    (hT : W.TransportStateLaws Ch) (hρ : ∀ k, Fa k → (ρ k).Laws)
    (hFa : ∀ (L' : List (Fin V.pieces)) {k k' : W.Atom}, Fa k → W.trm rd k L' = some k' → Fa k')
    (hneuCap : ∀ (M : List (Fin V.pieces)) (cs' : Expr R.signature (M.map V.base) []), IsCapSystem cs' →
      ∀ ℓ', W.NeutralMap (U := []) (W.bentCap Ch M cs' ℓ'))
    (hreach : ∀ (a : Fin V.pieces) (e : W.Atom), ocut R e.1 (rd a) ≠ 0 → W.reach rd a e ≠ none)
    (hsplit : W.Split) (hp : R.PivotalBends')
    (T : W.StoredTable CL X Ch V.spin par ρ bound Fa) (ι : Fin T.fitCount ≃ Fin V.blockCount)
    (hsites : ∀ b, V.blockSites (ι b) = T.fitSites b) (hcoeff : ∀ b, V.blockCoeff (ι b) = T.fitCoeff b)
    (h2 : 2 ≤ bound) (b₀ : Fin V.blockCount) {e : W.Atom} (hFe : Fa e) (hpar : par e = V.parity)
    (U : List (Fin V.pieces)) {w : List (Fin R.letters)} (hw : U.map V.base = w) {cs : Expr R.signature w []}
    (hcap : R.CapsUse R.IsLetterCap cs) (hnat : R.CapsNatural laws cs) (ℓ : Expr.Labels R.Perms R.readerCount cs)
    (hD : densTrace laws rd e U (cupOn laws U hw cs ℓ) ≠ 0) (n : ℕ)
    (hn : n < (capVerticesTw cs ℓ (List.range w.length) (List.replicate w.length 1)).length) :
    ∃ b₁ : Fin T.count, T.capStoredIdx ι b₀ e U cs ℓ n =
        ι (Fin.castAdd (Fintype.card (BoundedWord V.pieces bound)) b₁) ∧ T.member b₁ = e ∧
      V.IsMarginalBlock proj pass U (VerificationData.capPositions cs ℓ n) (W.capSpinorAt Ch (ρ e) U cs ℓ)
        (T.capStoredIdx ι b₀ e U cs ℓ n) := by
  subst hw
  have hw3 := w3Facts_of hW hC hRd hrb hri hra snake
  have hrf := readingFacts_zero hW hC hRd hrb hri hra snake
  obtain ⟨i, j, b, a, hba, k, a₀, hP, hij, hbi, haj, hek, hret, ha₀, hgram, htr⟩ :=
    placedTrace_capSystem (proj := proj) (pass := pass) hW hC hRd hrb hri hra snake hsplit hp hreach U hcap hnat ℓ
      e hD n hn
  obtain ⟨b₁, hdef, hm, hs, hc⟩ := T.capBlockOf_spec hρ hA hW hrb hra hT hC hRd hri snake hb hlsupp hw3 hrf h2 ι b₀
    hFa hFe hek hba hret ha₀ hgram
  have hJ : T.capStoredIdx ι b₀ e U cs ℓ n = ι (Fin.castAdd (Fintype.card (BoundedWord V.pieces bound)) b₁) := by
    show T.capBlockAt ι b₀ e U (VerificationData.capPositions cs ℓ n) = _
    rw [hP, T.capBlockAt_pair, hbi, haj, hdef]
  refine ⟨b₁, hJ, hm, ?_⟩
  rw [hJ]
  -- the block on the pieces of the cap, with the stored column of the transported density
  have hsJ : V.blockSites (ι (Fin.castAdd (Fintype.card (BoundedWord V.pieces bound)) b₁)) = [b, a] := by
    rw [hsites, T.fitSites_castAdd, hs]
  have hcJ : ∀ t : WordIdx V.spin [b, a],
      V.blockCoeff (ι (Fin.castAdd (Fintype.card (BoundedWord V.pieces bound)) b₁)) (wordIdxNats t) =
        W.storedCol Ch (ρ e) [b, a] (W.transportPath Ch (U := []) (U.take i) (W.capDensity Ch b a hba k a₀)) t := by
    intro t
    rw [hcoeff, T.fitCoeff_castAdd, hc t]
  have hNP := normProj_transportPath hA hW hrb hra hT (U.take i) hek
    (normProj_capDensity hA hW hC hRd hrb hri hra snake hb hlsupp hw3 hrf b a hba k hret a₀ ha₀ hgram)
  obtain ⟨hop, -, hone⟩ := op_normProj hW (hρ e hFe) hNP
  have hzN := hNP.neutralAt
  -- the realizer of the block on the letters of the positions of the cap
  have key : ∀ (M : List (Fin V.pieces)), M = [b, a] → ∃ s : R.OMap [] (W.wword (M.map Ch.ty)),
      R.OBimod laws s ∧
      HEq s (W.transportPath Ch (U := []) (U.take i) (W.capDensity Ch b a hba k a₀)) ∧ W.NeutralAt e (U := []) s ∧
      (ρ e).op M s = vecMulVec
        (fun t => V.blockCoeff (ι (Fin.castAdd (Fintype.card (BoundedWord V.pieces bound)) b₁)) (wordIdxNats t))
        (Star.star fun t =>
          V.blockCoeff (ι (Fin.castAdd (Fintype.card (BoundedWord V.pieces bound)) b₁)) (wordIdxNats t)) := by
    rintro M rfl
    refine ⟨_, hzN.1.1, HEq.rfl, hzN, ?_⟩
    have hβ : (fun t : WordIdx V.spin [b, a] =>
        V.blockCoeff (ι (Fin.castAdd (Fintype.card (BoundedWord V.pieces bound)) b₁)) (wordIdxNats t)) =
        W.storedCol Ch (ρ e) [b, a] (W.transportPath Ch (U := []) (U.take i) (W.capDensity Ch b a hba k a₀)) :=
      funext hcJ
    rw [hop, hβ]
  have hM : maskW (V.gensWith proj pass) U (maskOf U.length (VerificationData.capPositions cs ℓ n)) = [b, a] := by
    have hi : i < U.length := (List.getElem?_eq_some_iff.mp hbi).1
    have hj : j < U.length := (List.getElem?_eq_some_iff.mp haj).1
    rw [hP, maskW_maskOf (V.gensWith proj pass) U [i, j] (by simp [hij]) (by simp [hi, hj])]
    simp [lettersAt, hbi, haj]
  obtain ⟨s, hsb, hsz, hsN, hsop⟩ := key _ hM
  have hunit : nsq V.spin (V.blockSites (ι (Fin.castAdd (Fintype.card (BoundedWord V.pieces bound)) b₁)))
      (V.blockCoeff (ι (Fin.castAdd (Fintype.card (BoundedWord V.pieces bound)) b₁))) = 1 := by
    rw [hsJ]
    unfold nsq
    refine (Finset.sum_congr rfl fun t _ => ?_).trans hone
    rw [hcJ t]
  have hfit : (VerificationData.capPositions cs ℓ n).map (fun q => U[q]?) =
      (V.blockSites (ι (Fin.castAdd (Fintype.card (BoundedWord V.pieces bound)) b₁))).map some := by
    rw [hP, hsJ]
    simp [hbi, haj]
  exact isMarginalBlock_capSpinorAt_of_placedTrace hA hW hC hRd hrb hri hra snake hb hlsupp hmul htrp hT ρ hρ hFa
    hneuCap hreach hFe hpar U hcap.is_cap_system ℓ hD n hn _ hfit hunit hsN hsop (htr s hsb hsz)

end Producer

end RecordDatum.WholeLifts

end SymPlGH.Evaluation.Odd.Record
