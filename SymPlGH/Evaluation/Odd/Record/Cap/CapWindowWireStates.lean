module

public import SymPlGH.Evaluation.Odd.Record.Cap.CapWindowPrefixStates
public import SymPlGH.Evaluation.Odd.Record.Wire.WirePrinters

/-!
# The window states at the reached atoms of the wire extension

Theorem 15.20 and Lemma 15.23 (the tree density, the cup systems and the window operator before a cap),
Lemma 15.17 (the transport through a piece), Lemma 15.24 (the window states).

At the record datum `R⁺ = R.adjoinWire W`, with the window reading of the atoms below `c₀`, the domain `WembDom` of the
images of the shaped inputs of `R` whose caps satisfy `P`, the selection `wembSel` of the readers of `R` and its left
words `leftOfSel`, the window states hold at every atom below `c₀`, the printed pair being transported along the left
word by the automaton of the stored blocks (`capWindowStatesAt_wire`). The data of the caps along the prefix come from
the nonvanishing of the spine (`capChainData_of_spineNZ`), the selection from the word bridge
(`treeSel_pieceOfTable_eq_wembSel`); the remaining data at an atom `e` are the tree density at `e` with its reading at
every atom reached from `e` (Theorem 15.20), and the blocks printed for the caps at `e`, stored at `e`
and read there as the transported normalized cap densities (Section 15).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix SymPlGH.Evaluation.Odd.Overlap
open PlanarCounting.Statement (ExactFieldPresentation)
open RecordDatum RecordDatum.WholeLifts

variable {L : ExactFieldPresentation} {F : RecordDatum L} {lawsF : F.Laws} {Wd : F.WireLetters}

/-- **The window states at the atoms below `c₀` of the wire extension** (Section 15):
at `R⁺ = F.adjoinWire Wd`, for the window reading of the atoms below `c₀`, the left words `leftOfSel sel` of the
selection `sel = wembSel Wd (F.pieceOfTable pieceAt)` on the domain `WembDom Wd lawsF P`, every atom `a` below `c₀`
has the window states for the pair printed at `a` by the indices `Jx`, `Jcx` and transported along the left word by
the automaton of the stored blocks of `T`. The caps of `Q` are letter caps; a reader live at an atom below `c₀`
reaches an atom (`hreach`); the readers `rd` of the charts fix the tree states of the domain cut by a self-adjoint
central idempotent `z` above the atoms below `c₀` (`hfix`). At every input of the domain and every atom `e` below
`c₀` at which the spine before the `j`-th cap survives: the tree state has a positive multiple of the action at `e` of
a neutral state `x₀` as density, whose inverse transport along every path from `e` to an atom `k` below `c₀` reads at
`k` as the density of the tree blocks `Jx` transported along the path (`hbase`); and the blocks `Jcx` of the first `j`
caps are stored at `e` and read at `e` as the transported normalized densities of the caps (`hprint`). -/
theorem capWindowStatesAt_wire (hWd : Wd.Laws)
    {𝒲 : (F.adjoinWire Wd).WholeLifts (adjoinWire_laws lawsF hWd)}
    {V : VerShared (F.adjoinWire Wd) (adjoinWire_laws lawsF hWd)} {rd : (F.adjoinWire Wd).PieceReaders V.base}
    {Ch : 𝒲.LocalCharts rd}
    {c₀ : (F.adjoinWire Wd).Reg → L.K} (hL : WindowLawsFused 𝒲 V Ch c₀)
    (ρ : ∀ i : AtomsBelow 𝒲 c₀, 𝒲.AtomReading Ch.ty V.spin V.parity i.1) (hρ : ∀ i, (ρ i).Laws)
    (pieceAt : (a : Fin F.letters) → Option (Fin (F.readerCount a)) → Fin V.pieces)
    (pa : (b : Fin (F.letters + 2)) → Option (Fin ((F.adjoinWire Wd).readerCount b)) → Fin V.pieces)
    (hpa : ∀ b o, pa (wemb b) o = pieceAt b o)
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
    (Jx Jcx : AtomsBelow 𝒲 c₀ → V.InputIdxFn)
    (hbase : ∀ (e : AtomsBelow 𝒲 c₀) {w : List (Fin (F.adjoinWire Wd).letters)}
      (t : Expr (F.adjoinWire Wd).signature [] w) (c : Expr (F.adjoinWire Wd).signature w []),
      WembDom Wd lawsF P t c → ∀ (ht : Bend.IsFlatTreeState t) (hc : IsCapSystem c),
      (F.adjoinWire Wd).CapsNatural (adjoinWire_laws lawsF hWd) c → (F.adjoinWire Wd).CapsUse Q c →
      ∀ (ℓ : Expr.Labels (F.adjoinWire Wd).Perms (F.adjoinWire Wd).readerCount (Expr.comp (Bend.readAll t) c))
        (j : ℕ), j < (F.adjoinWire Wd).capCount c → (F.adjoinWire Wd).topLabel _ ℓ = 1 →
        (F.adjoinWire Wd).lastLab (Expr.comp (Bend.readAll t) c) ℓ (j + 1) = 1 →
        (∃ s, (F.adjoinWire Wd).spineNZ (adjoinWire_laws lawsF hWd) (Expr.comp (Bend.readAll t) c) ℓ
          ((F.adjoinWire Wd).cutStart e.1.1 s) (j + 1)) →
        ∃ (hU₀ : (treeSel (F.adjoinWire Wd).slotAct ((F.adjoinWire Wd).pieceOfTable pa) (Bend.readAll t)
            ℓ.2.1).map V.base = w)
          (x₀ : (F.adjoinWire Wd).OMap [] (𝒲.wword ((treeSel (F.adjoinWire Wd).slotAct
            ((F.adjoinWire Wd).pieceOfTable pa) (Bend.readAll t) ℓ.2.1).map Ch.ty))) (c₁ : L.K),
          𝒲.NeutralAt e.1 (U := []) x₀ ∧ (∃ r : ℝ, 0 < r ∧ L.complexEmbedding c₁ = r) ∧
          ocut (F.adjoinWire Wd) e.1.1 (ocast (F.adjoinWire Wd) hU₀.symm hU₀.symm
              (ocomp (adjoinWire_laws lawsF hWd)
                (Record.termOf (F.adjoinWire Wd) (adjoinWire_laws lawsF hWd) (Bend.readAll t) ℓ.2.1)
                (oadj (adjoinWire_laws lawsF hWd)
                  (Record.termOf (F.adjoinWire Wd) (adjoinWire_laws lawsF hWd) (Bend.readAll t) ℓ.2.1)))) =
            c₁ • ocut (F.adjoinWire Wd) e.1.1 (𝒲.act Ch (treeSel (F.adjoinWire Wd).slotAct
              ((F.adjoinWire Wd).pieceOfTable pa) (Bend.readAll t) ℓ.2.1) x₀) ∧
          ∀ (k : AtomsBelow 𝒲 c₀) (Lp : List (Fin V.pieces)), 𝒲.trm rd e.1 Lp = some k.1 →
            (ρ k).op _ (𝒲.transportPathInv Ch Lp (U := []) x₀) = Matrix.vecMulVec
              (V.blockVec (treeSel (F.adjoinWire Wd).slotAct ((F.adjoinWire Wd).pieceOfTable pa)
                  (Bend.readAll t) ℓ.2.1)
                (productValueC V.blockCoeff ((treeBlockListP (F.adjoinWire Wd).slotAct
                  (fun n _ => Jx e ⟨w, Bend.readAll t, c, Bend.readAll_flat ht, hc, ℓ.1, ℓ.2.1, ℓ.2.2⟩ n)
                  (Bend.readAll t) ℓ.2.1).map (Prod.map (blockPath (V.blockStepOf T ι) Lp) id)))
                [] (List.range w.length) (treeSel (F.adjoinWire Wd).slotAct
                  ((F.adjoinWire Wd).pieceOfTable pa) (Bend.readAll t) ℓ.2.1))
              (Star.star (V.blockVec (treeSel (F.adjoinWire Wd).slotAct
                  ((F.adjoinWire Wd).pieceOfTable pa) (Bend.readAll t) ℓ.2.1)
                (productValueC V.blockCoeff ((treeBlockListP (F.adjoinWire Wd).slotAct
                  (fun n _ => Jx e ⟨w, Bend.readAll t, c, Bend.readAll_flat ht, hc, ℓ.1, ℓ.2.1, ℓ.2.2⟩ n)
                  (Bend.readAll t) ℓ.2.1).map (Prod.map (blockPath (V.blockStepOf T ι) Lp) id)))
                [] (List.range w.length) (treeSel (F.adjoinWire Wd).slotAct
                  ((F.adjoinWire Wd).pieceOfTable pa) (Bend.readAll t) ℓ.2.1))))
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
  intro a
  refine capWindowStatesAt_prefix hL ρ hρ T hρT hFa hFb hρop hA hTS ι hsites hcoeff hp hlsupp hT8 hw3 hrf hzC hzs hzz
    hez (leftOfSel (wembSel Wd (F.pieceOfTable pieceAt))) (wembSel Wd (F.pieceOfTable pieceAt)) (WembDom Wd lawsF P) Q
    Jx Jcx (fun t c hd hQc => ⟨hQc.mono hQ, fun ℓ =>
      (treeSel_pieceOfTable_eq_wembSel Wd pa pieceAt hpa hd ℓ).symm⟩) hfix
    (fun t c ℓ j => leftOfSel_comp _ (Bend.readAll t) c ℓ j) ?_ a
  intro e w t c hd ht hc hnat hQc ℓ j hj htop hlast hnz
  obtain ⟨hU₀, x₀, c₁, hx₀, hc₁, hD₀, htree⟩ := hbase e t c hd ht hc hnat hQc ℓ j hj htop hlast hnz
  obtain ⟨hcd, hlive⟩ := capChainData_of_spineNZ hL.hW hL.hR hL.hrb hL.hri hL.hra hp
    hL.hsplit hL.hclose hreach e.2 hzC (hez e) (hQc.mono hQ) hnat ℓ j hj.le htop hlast hU₀
    (hfix t c hd ℓ hU₀) hnz
  obtain ⟨hprints, hstored⟩ := hprint e t c hd ht hc hnat hQc ℓ j hj htop hlast hnz
  exact ⟨hU₀, x₀, c₁, hx₀, hc₁, hD₀, htree, hcd, hlive, hprints, hstored⟩

end SymPlGH.Evaluation.Odd.Record
