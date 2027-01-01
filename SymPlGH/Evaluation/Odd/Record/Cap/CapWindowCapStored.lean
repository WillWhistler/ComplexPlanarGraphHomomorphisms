module

public import SymPlGH.Evaluation.Odd.Record.Cap.CapWindowTreeBase
public import SymPlGH.Evaluation.Odd.Record.Cap.CapPrefixAtom
public import SymPlGH.Evaluation.Odd.Record.Cap.CapStoredShared

@[expose] public section

attribute [local simp] Function.swap

/-!
# The printed cap blocks as the stored blocks of the transported cap densities

Theorem 15.20 (the block densities are actual normalized projection states, stored once on
finitely many rays), Lemma 15.23 (on matching supports the cup and its adjoint give the positive projection up to a
scalar, by bending the supported identity), Lemma 15.17 (the transport through a piece).

The normalized density `z = a₀⁻¹ k bend_M(σσ^†)` of a cap returning to the atom `k` with Gram `a₀ ≠ 0` is a normalized
projection state at `k` (`normProj_capDensity`), so its transport along the pieces before the cap is one at `e`, read
at `e` as the projection on its stored column. Blocks printed for the caps that are the stored blocks at `e` with these
columns (`CapChainStored`) are therefore read at `e` as the transported normalized cap densities, and are stored at `e`
(`capChainPrints_of_stored`): along the data of the first caps, the split of the word at a layer, the atom reached
before the cap and its Gram are unique. This gives the window states of the wire extension from the stored blocks of
the tree states and of the caps (`capWindowStatesAt_wire_of_stored`). The local tests of the caps at an atom are their
data, with the surviving word live (`capChainData_of_capLiveAt`, `capLiveAt_of_chainData`), and a nonzero spine passes
them (`capLiveAt_of_spineNZ`).
-/

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix SymPlGH.Evaluation.Odd.Overlap
open PlanarCounting.Statement (ExactFieldPresentation)
open RecordDatum

namespace RecordDatum.WholeLifts

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {W : R.WholeLifts laws}
variable {V : VerShared R laws} {rd : R.PieceReaders V.base} {Ch : W.LocalCharts rd}
variable {q : ℕ} {CL : RecordCodeLegs R laws q} {X : LegGens R q} {par : W.Atom → Fin V.pieces → ℕ → ZMod 2}
  {ρT : ∀ e : W.Atom, W.AtomReading Ch.ty V.spin (par e) e} {bound : ℕ} {F : W.Atom → Prop}

/-- **The blocks printed for the first `n` caps are the stored blocks of the transported normalized cap densities**
(Section 15): at every layer `(1_l ⊗ X ⊗ 1_r) ; rest` and every split `U = Lw ++ [b, a] ++ Rw` with `|Lw| = |l|`,
whenever the cap returns to the atom `k` reached after `Lw` with a positive Gram `a₀`, the block `blk 0` is the stored
block at `e` on `[b, a]` whose coefficients are the stored column at `e` of the transport along `Lw` of the normalized
density of the cap; and so on for the rest on `Lw ++ Rw` with the blocks from `blk 1`. -/
def CapChainStored (T : W.StoredTable CL X Ch V.spin par ρT bound F) (ι : Fin T.fitCount ≃ Fin V.blockCount)
    (e : W.Atom) :
    (ℕ → Fin V.blockCount) → ∀ {u v : List (Fin R.letters)} (_c : Expr R.signature u v),
      Expr.Labels R.Perms R.readerCount _c → List (Fin V.pieces) → ℕ → Prop
  | blk, _, _, .comp (.tensor (.tensor (.id l) _) (.id _)) rest, ℓ, U, n + 1 =>
      (∀ (Lw Rw : List (Fin V.pieces)) (b a : Fin V.pieces) (hba : V.base a = R.dual (V.base b)) (k : W.Atom)
          (a₀ : L.K), U = Lw ++ [b, a] ++ Rw → Lw.length = l.length → W.trm rd e Lw = some k →
        W.trm rd k [b, a] = some k → (∃ r : ℝ, 0 < r ∧ L.complexEmbedding a₀ = r) →
        ocut R k.1 (ocomp laws (oadj laws (capState laws rd b a hba)) (capState laws rd b a hba)) =
          a₀ • ocut R k.1 (oid laws []) →
        ∃ b₀ : Fin T.count, blk 0 = ι (Fin.castAdd (Fintype.card (BoundedWord V.pieces bound)) b₀) ∧
          T.member b₀ = e ∧ T.sites b₀ = [b, a] ∧
          ∀ s : WordIdx V.spin [b, a], T.coeff b₀ (wordIdxNats s) =
            W.storedCol Ch (ρT e) [b, a] (transportPath Ch Lw (U := []) (W.capDensity Ch b a hba k a₀)) s) ∧
      ∀ (Lw Rw : List (Fin V.pieces)) (b a : Fin V.pieces), U = Lw ++ [b, a] ++ Rw → Lw.length = l.length →
        CapChainStored T ι e (fun i => blk (i + 1)) rest ℓ.2.2 (Lw ++ Rw) n
  | _, _, _, _, _, _, _ => True

/-- A word split at a given length around two letters splits in one way. -/
theorem split_two_unique {α : Type} {Lw Rw Lw' Rw' : List α} {b a b' a' : α}
    (h : Lw ++ [b, a] ++ Rw = Lw' ++ [b', a'] ++ Rw') (hl : Lw.length = Lw'.length) :
    Lw = Lw' ∧ b = b' ∧ a = a' ∧ Rw = Rw' := by
  rw [List.append_assoc, List.append_assoc] at h
  obtain ⟨h1, h2⟩ := List.append_inj h hl
  simp only [List.cons_append, List.nil_append, List.cons.injEq] at h2
  exact ⟨h1, h2.1, h2.2.1, h2.2.2⟩

variable (hA : W.CarriesActual CL X Ch) (hW : W.Laws) (hC : Ch.Laws) (hRd : W.ReaderLaws rd)
  (hrb : ∀ a, R.OBimod laws (rd a)) (hri : ∀ a, ocomp laws (rd a) (rd a) = rd a)
  (hra : ∀ a, oadj laws (rd a) = rd a) (snake : R.Snake) (hb : R.StandardBends)
  (hlsupp : ∀ (a : Fin V.pieces) (e : W.Atom), W.reach rd a e ≠ none → R.prod e.1 (Ch.leftSupp a) = e.1)
  (hw3 : W3Facts Ch) {z : R.Reg → L.K} (hrf : ReadingFacts Ch z)

include hA hW hC hRd hrb hri hra snake hb hlsupp hw3 hrf in
/-- **Stored cap blocks print the transported normalized cap densities** (Section 15): along the data of the first
`n` caps at an atom `e`, blocks that are the stored blocks at `e` of the transported normalized cap densities
(`CapChainStored`) are read at `e` as those densities (`CapChainPrints`), and the blocks of the caps are stored at `e`.
The split of the word at a layer, the atom reached before the cap and its Gram are unique, the Gram being positive
along the data. -/
theorem capChainPrints_of_stored (hTS : W.TransportStateLaws Ch)
    (T : W.StoredTable CL X Ch V.spin par ρT bound F) (hρT : ∀ e, F e → (ρT e).Laws)
    (ι : Fin T.fitCount ≃ Fin V.blockCount)
    (hsites : ∀ b, V.blockSites (ι b) = T.fitSites b) (hcoeff : ∀ b, V.blockCoeff (ι b) = T.fitCoeff b)
    {e : W.Atom} (hFe : F e) :
    ∀ {u : List (Fin R.letters)} {c : Expr R.signature u []}, R.CapsUse R.IsLetterCap c →
      ∀ (blk : ℕ → Fin V.blockCount) (ℓ : Expr.Labels R.Perms R.readerCount c) (U : List (Fin V.pieces)) (n : ℕ),
        CapChainData V rd e c ℓ U n → CapChainStored T ι e blk c ℓ U n →
        CapChainPrints Ch e (ρT e).op blk c ℓ U n ∧
          ∀ i < n, i < R.capCount c → ∃ b₀ : Fin T.count,
            blk i = ι (Fin.castAdd (Fintype.card (BoundedWord V.pieces bound)) b₀) ∧ T.member b₀ = e := by
  intro u c hcap
  induction hcap with
  | done =>
    intro blk ℓ U n _ _
    exact ⟨trivial, fun i _ hi => absurd hi (Nat.not_lt_zero i)⟩
  | @cap l r k hk rest hPk hrestU ih =>
    intro blk ℓ U n hd hs
    rcases n with _ | m
    · exact ⟨trivial, fun i hi => absurd hi (Nat.not_lt_zero i)⟩
    obtain ⟨Lw', Rw', b', a', hU', hl', ⟨hba', k', f, f', a₀', hek', hret', hlive, hlive', hpos', hgram'⟩, hrest⟩ := hd
    obtain ⟨hs1, hs2⟩ := hs
    have ha₀' : a₀' ≠ 0 := by
      rintro rfl
      obtain ⟨r', hr', hr''⟩ := hpos'
      rw [map_zero] at hr''
      exact hr'.ne' (Complex.ofReal_eq_zero.mp hr''.symm)
    refine ⟨⟨fun Lw Rw b a hba kk a₀ hU hl hek hret hgram => ?_, fun Lw Rw b a hU hl => ?_⟩, fun i hi hic => ?_⟩
    · -- the split, the atom and the Gram are those of the data
      obtain ⟨rfl, rfl, rfl, rfl⟩ := split_two_unique (hU.symm.trans hU') (hl.trans hl'.symm)
      obtain rfl : kk = k' := Option.some.inj (hek.symm.trans hek')
      have hgg : a₀ = a₀' := smul_left_injective L.K (VerificationInput.ocut_oid_nil_ne_zero laws kk.2.2.2.2.1)
        (hgram.symm.trans hgram')
      subst hgg
      obtain ⟨b₀, hblk, hmem, hsite, hcol⟩ := hs1 Lw Rw b a hba kk a₀ hU hl hek hret hpos' hgram
      have hNPk := normProj_capDensity hA hW hC hRd hrb hri hra snake hb hlsupp hw3 hrf b a hba kk hret a₀ ha₀' hgram
      have hNPe := normProj_transportPath hA hW hrb hra hTS Lw hek hNPk
      have hop := (op_normProj hW (hρT e hFe) hNPe).1
      have hcf : (fun s : WordIdx V.spin [b, a] => V.blockCoeff (blk 0) (wordIdxNats s)) =
          W.storedCol Ch (ρT e) [b, a] (transportPath Ch Lw (U := []) (W.capDensity Ch b a hba kk a₀)) := by
        funext s
        rw [hblk, hcoeff, T.fitCoeff_castAdd, hcol s]
      refine ⟨by rw [hblk, hsites, T.fitSites_castAdd, hsite], ?_⟩
      rw [hcf]
      exact hop
    · obtain ⟨rfl, rfl, rfl, rfl⟩ := split_two_unique (hU.symm.trans hU') (hl.trans hl'.symm)
      exact (ih (fun i => blk (i + 1)) ℓ.2.2 (Lw ++ Rw) m hrest (hs2 Lw Rw b a hU hl)).1
    · rcases i with _ | i
      · obtain ⟨b₀, hblk, hmem, -⟩ := hs1 Lw' Rw' b' a' hba' k' a₀' hU' hl' hek' hret' hpos' hgram'
        exact ⟨b₀, hblk, hmem⟩
      · exact (ih (fun i => blk (i + 1)) ℓ.2.2 (Lw' ++ Rw') m hrest (hs2 Lw' Rw' b' a' hU' hl')).2 i
          (by omega) (by simpa [capCount] using hic)

omit hA hW hC hRd hrb hri hra snake hb hlsupp hw3 hrf in
/-- **The data of the caps with the surviving word live are the local tests at the atom** (`CapLiveAt`): along the
data of the first `n` caps at `e`, a current word at the remaining positions `orig` of `U₀` whose surviving word after
the `n` caps is live from `e` passes the local tests of the caps. -/
theorem capLiveAt_of_chainData {e : W.Atom} (U₀ : List (Fin V.pieces)) :
    ∀ {u : List (Fin R.letters)} {c : Expr R.signature u []}, R.CapsUse R.IsLetterCap c →
      ∀ (ℓ : Expr.Labels R.Perms R.readerCount c) (n : ℕ) (U : List (Fin V.pieces)) (orig : List ℕ),
        orig.map (fun q => U₀[q]?) = U.map some → CapChainData V rd e c ℓ U n →
        (∀ U' : List (Fin V.pieces), (R.capRemainPos c ℓ orig n).map (fun q => U₀[q]?) = U'.map some →
          W.trm rd e U' ≠ none) →
        CapLiveAt rd e c ℓ U n := by
  intro u c hcap
  induction hcap with
  | done =>
    intro ℓ n U orig horig _ hlive
    have h := hlive U horig
    cases n <;> exact Option.isSome_iff_ne_none.mpr h
  | @cap l r k hk rest hPk _ ih =>
    intro ℓ n U orig horig hd hlive
    cases n with
    | zero => exact Option.isSome_iff_ne_none.mpr (hlive U horig)
    | succ m =>
      obtain ⟨Lw, Rw, b, a, rfl, hLw, hstep, hrest⟩ := hd
      have hin : (R.signature.input k).length = 2 := length_input_of_isLetterCap hPk
      obtain ⟨-, horig'⟩ := map_getElem?_split U₀ orig Lw [b, a] Rw horig
      have e1 : R.capRemainPos (Expr.comp (Expr.tensor (Expr.tensor (Expr.id l)
          (hk ▸ Expr.coupon k : Expr R.signature (R.signature.input k) [])) (Expr.id r)) rest) ℓ orig (m + 1) =
          R.capRemainPos rest ℓ.2.2 (orig.take Lw.length ++ orig.drop (Lw.length + 2)) m := by
        show R.capRemainPos rest ℓ.2.2 (orig.take l.length ++ orig.drop (l.length + (R.signature.input k).length)) m = _
        rw [hin, hLw]
      refine ⟨Lw, Rw, b, a, rfl, hLw, hstep, ih ℓ.2.2 m (Lw ++ Rw) _ horig' hrest ?_⟩
      intro U' hU'
      exact hlive U' (by rw [e1]; exact hU')

omit hA hW hC hRd hrb hri hra snake hb hlsupp hw3 hrf in
/-- **The local tests of the caps give the data of the caps** (`CapChainData`): at every layer the local test of the
cap is its data, word for word. -/
theorem capChainData_of_capLiveAt {e : W.Atom} :
    ∀ {u : List (Fin R.letters)} {c : Expr R.signature u []}, R.CapsUse R.IsLetterCap c →
      ∀ (ℓ : Expr.Labels R.Perms R.readerCount c) (U : List (Fin V.pieces)) (n : ℕ),
        CapLiveAt rd e c ℓ U n → CapChainData V rd e c ℓ U n := by
  intro u c hcap
  induction hcap with
  | done => intro _ _ _ _; trivial
  | cap _ _ _ _ _ ih =>
    intro ℓ U n h
    rcases n with _ | m
    · trivial
    obtain ⟨Lw, Rw, b, a, hU, hl, hstep, hrest⟩ := h
    exact ⟨Lw, Rw, b, a, hU, hl, hstep, ih ℓ.2.2 (Lw ++ Rw) m hrest⟩

variable {h : R.Reg → L.K}

include hW hRd hrb hri hra in
/-- **The local tests of the first caps pass at an atom where the spine survives** (Section 15): for a natural cap
system of letter caps after a flat tree state read on every letter, at labels with the root `1` and the last label
`1`, when the state of the spine at depth `j + 1` survives at a column of `L_e` for an atom `e` below `h`, the first
`j` caps pass their local tests at `e` (`capChainData_of_spineNZ`), the readers fixing the tree state cut by a
central idempotent `z` above `e`. -/
theorem capLiveAt_of_spineNZ (hp : R.PivotalBends') (hsplit : W.Split) (hclose : ClosedBelow W rd h)
    (hreach : ∀ (a : Fin V.pieces) (e : W.Atom), R.prod e.1 h = e.1 → ocut R e.1 (rd a) ≠ 0 →
      W.reach rd a e ≠ none)
    {e : W.Atom} (heh : R.prod e.1 h = e.1) {z : R.Reg → L.K} (hzC : R.IsCentral z) (hez : R.prod e.1 z = e.1)
    {w : List (Fin R.letters)} {t : Expr R.signature [] w} {c : Expr R.signature w []}
    (hcap : R.CapsUse R.IsLetterCap c)
    (hnat : R.CapsNatural laws c) (ℓ : Expr.Labels R.Perms R.readerCount (Expr.comp (Bend.readAll t) c)) (j : ℕ)
    (hj : j ≤ R.capCount c) (htop : R.topLabel _ ℓ = 1)
    (hlast : R.lastLab (Expr.comp (Bend.readAll t) c) ℓ (j + 1) = 1)
    {pa : (a : Fin R.letters) → Option (Fin (R.readerCount a)) → Fin V.pieces}
    (hU₀ : (treeSel R.slotAct (R.pieceOfTable pa) (Bend.readAll t) ℓ.2.1).map V.base = w)
    (hfix₀ : ocomp laws (readerWord laws rd (treeSel R.slotAct (R.pieceOfTable pa) (Bend.readAll t) ℓ.2.1))
        (ocast R rfl hU₀.symm (ocut R z (Record.termOf R laws (Bend.readAll t) ℓ.2.1))) =
      ocast R rfl hU₀.symm (ocut R z (Record.termOf R laws (Bend.readAll t) ℓ.2.1)))
    (hnz : ∃ s, R.spineNZ laws (Expr.comp (Bend.readAll t) c) ℓ (R.cutStart e.1 s) (j + 1)) :
    CapLiveAt rd e c ℓ.2.2 (treeSel R.slotAct (R.pieceOfTable pa) (Bend.readAll t) ℓ.2.1) j := by
  obtain ⟨hcd, hlive⟩ := capChainData_of_spineNZ hW hRd hrb hri hra hp hsplit hclose hreach heh hzC hez hcap hnat
    ℓ j hj htop hlast hU₀ hfix₀ hnz
  have hlen0 : (treeSel R.slotAct (R.pieceOfTable pa) (Bend.readAll t) ℓ.2.1).length = w.length := by
    have h' := congrArg List.length hU₀
    rwa [List.length_map] at h'
  have horig₀ : (List.range w.length).map
      (fun q => (treeSel R.slotAct (R.pieceOfTable pa) (Bend.readAll t) ℓ.2.1)[q]?) =
      (treeSel R.slotAct (R.pieceOfTable pa) (Bend.readAll t) ℓ.2.1).map some := by
    rw [← hlen0]
    exact map_getElem?_range _
  exact capLiveAt_of_chainData _ hcap ℓ.2.2 j _ _ horig₀ hcd hlive

end RecordDatum.WholeLifts

/-! ### The window states of the wire extension from the stored blocks -/

open RecordDatum.WholeLifts

variable {L : ExactFieldPresentation} {F : RecordDatum L} {lawsF : F.Laws} {Wd : F.WireLetters}

/-- **The window states at the atoms below `c₀` of the wire extension, from the stored blocks**
(Section 15): `capWindowStatesAt_wire_of_marginals`, the printed cap blocks being the stored blocks at
the atom of the transported normalized cap densities (`hJcx`, `CapChainStored`), so that they print those densities and
are stored at the atom (`capChainPrints_of_stored`, with the data of the caps from the nonvanishing of the spine). -/
theorem capWindowStatesAt_wire_of_stored (hWd : Wd.Laws)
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
    (hJcx : ∀ (e : AtomsBelow 𝒲 c₀) {w : List (Fin (F.adjoinWire Wd).letters)}
      (t : Expr (F.adjoinWire Wd).signature [] w) (c : Expr (F.adjoinWire Wd).signature w []),
      WembDom Wd lawsF P t c → ∀ (ht : Bend.IsFlatTreeState t) (hc : IsCapSystem c),
      (F.adjoinWire Wd).CapsNatural (adjoinWire_laws lawsF hWd) c → (F.adjoinWire Wd).CapsUse Q c →
      ∀ (ℓ : Expr.Labels (F.adjoinWire Wd).Perms (F.adjoinWire Wd).readerCount (Expr.comp (Bend.readAll t) c))
        (j : ℕ), j < (F.adjoinWire Wd).capCount c → (F.adjoinWire Wd).topLabel _ ℓ = 1 →
        (F.adjoinWire Wd).lastLab (Expr.comp (Bend.readAll t) c) ℓ (j + 1) = 1 →
        (∃ s, (F.adjoinWire Wd).spineNZ (adjoinWire_laws lawsF hWd) (Expr.comp (Bend.readAll t) c) ℓ
          ((F.adjoinWire Wd).cutStart e.1.1 s) (j + 1)) →
        CapChainStored T ι e.1 (fun i => Jcx e ⟨w, Bend.readAll t, c, Bend.readAll_flat ht, hc, ℓ.1, ℓ.2.1, ℓ.2.2⟩ i)
          c ℓ.2.2 (treeSel (F.adjoinWire Wd).slotAct ((F.adjoinWire Wd).pieceOfTable pa) (Bend.readAll t)
            ℓ.2.1) j) :
    ∀ a : AtomsBelow 𝒲 c₀,
      V.CapWindowStatesAt (windowReadingFused 𝒲 V Ch c₀ hL ρ hρ)
        (leftOfSel (wembSel Wd (F.pieceOfTable pieceAt))) (wembSel Wd (F.pieceOfTable pieceAt))
        (WembDom Wd lawsF P)
        (V.windowPairSel (wembSel Wd (F.pieceOfTable pieceAt)) Jx Jcx (V.blockStepOf T ι)) Q a := by
  refine capWindowStatesAt_wire_of_marginals hWd hL ρ hρ pieceAt pa hpa hpb P Q hQ T hρT hFa hFb hρop hpar hA hTS ι
    hsites hcoeff hp hlsupp hT8 hw3 hrf hreach hzC hzs hzz hez hfix hneu Jx Jcx hJx ?_
  intro e w t c hd ht hc hnat hQc ℓ j hj htop hlast hnz
  have hU₀ := treeSel_pieceOfTable_map_of_wembDom Wd pa pieceAt hpa hpb hd ℓ.2.1
  obtain ⟨hcd, -⟩ := capChainData_of_spineNZ hL.hW hL.hR hL.hrb hL.hri hL.hra hp
    hL.hsplit hL.hclose hreach e.2 hzC (hez e) (hQc.mono hQ) hnat ℓ j hj.le htop hlast hU₀ (hfix t c hd ℓ hU₀) hnz
  obtain ⟨hprints, hstored⟩ := capChainPrints_of_stored hA hL.hW hL.hC hL.hR hL.hrb hL.hri
    hL.hra hL.snake hL.hb hlsupp hw3 hrf hTS T hρT ι hsites hcoeff (hFb e) (hQc.mono hQ) _ ℓ.2.2 _ j hcd
    (hJcx e t c hd ht hc hnat hQc ℓ j hj htop hlast hnz)
  exact ⟨hprints, fun i hi => hstored i hi (hi.trans hj)⟩

end SymPlGH.Evaluation.Odd.Record
