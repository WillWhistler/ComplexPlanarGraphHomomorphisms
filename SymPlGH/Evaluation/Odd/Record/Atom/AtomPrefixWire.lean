module

public import SymPlGH.Evaluation.Odd.Record.Cap.CapStoredBlocks
public import SymPlGH.Evaluation.Odd.Record.Cap.CapStoredSharedPrinter
public import SymPlGH.Evaluation.Odd.Record.MarginalRows
public import SymPlGH.Evaluation.Odd.Record.WembSelBase
public import SymPlGH.Evaluation.Odd.Record.ReaderLiveness

@[expose] public section

attribute [local simp] Function.swap

/-!
# The data of the prefix test at an atom of the wire extension

Lemma 15.23 (the tree density at an atom and the blocks of the caps stored there),
Lemmas 15.17 and 15.24.

At an atom `e` below the C-atom `c₀` of the wire extension, on the domain `WembDom`, with the tree blocks at the
masked marginal indices of the blocks stored at `e` and the cap blocks of the stored blocks of the transported
normalized cap densities (`StoredTable.capStoredIdx`):

* a tree state with top label `1` whose state after the first layer survives at a column of `L_e` keeps its term at
  `e` (`ocut_tree_ne_zero_of_spineNZ_one`), so its density at `e` is a positive multiple of the action of a neutral
  state read at `e` as the density of the tree blocks (`treeDensity_wire`);
* the local tests of the caps give the chain of the prefix invariant in the reading at `e` (`capChainAt_wire`), and
  the first blocks are stored at `e` (`blocksStored_wire`);
* the tree blocks and the blocks of all the caps cover the word (`treeBlocksCover_wire`, `capBlocksCover_wire`), so the
  pair of the prefix test is valid (`overlapValid_wire`).
-/

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured
open RecordDatum

namespace RecordDatum.WholeLifts

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {W : R.WholeLifts laws}

/-- **A nonzero state after the first layer keeps the tree state at an atom** (Section 15): when the state after the
tree state, started at a column of `L_e`, does not vanish and the top label of the tree state is `1`, the term of the
tree state survives the cut by `e`. -/
theorem ocut_tree_ne_zero_of_spineNZ_one {e : W.Atom} {w : List (Fin R.letters)} {t : Expr R.signature [] w}
    {c : Expr R.signature w []} (ℓ : Expr.Labels R.Perms R.readerCount (Expr.comp (Bend.readAll t) c))
    (htm : R.topLabel (Bend.readAll t) ℓ.2.1 = 1)
    (hnz : ∃ s, R.spineNZ laws (Expr.comp (Bend.readAll t) c) ℓ (R.cutStart e.1 s) 1) :
    ocut R e.1 (Record.termOf R laws (Bend.readAll t) ℓ.2.1) ≠ 0 := by
  obtain ⟨s, hs⟩ := hnz
  have hs₀ : R.spineNZ laws c ℓ.2.2 (R.spineNext laws (Bend.readAll t) c ℓ (R.cutStart e.1 s)) 0 := hs
  have key : ∀ {u v : List (Fin R.letters)} (c' : Expr R.signature u v) (ℓ' : Expr.Labels R.Perms R.readerCount c')
      (y : R.Reg × WordIdx R.letterDim u → L.K), R.spineNZ laws c' ℓ' y 0 → y ≠ 0 := by
    intro u v c' ℓ' y h
    cases c' <;> exact h
  have hs' := key c ℓ.2.2 _ hs₀
  unfold spineNext at hs'
  split_ifs at hs' with hcond
  · intro h0
    apply (exists_mulVec_cutStart_ne_zero_iff_cutMat (R.termX laws (Bend.readAll t) ℓ.2.1) e.1).mp ⟨s, hs'⟩
    rw [← atUnit_ocut_termOf laws _ _ htm e.1, h0]
    ext p q
    simp [atUnit]
  · exact absurd rfl hs'

end RecordDatum.WholeLifts

open RecordDatum.WholeLifts

variable {L : ExactFieldPresentation} {F : RecordDatum L} {lawsF : F.Laws} {Wd : F.WireLetters} (hWd : Wd.Laws)
  {𝒲 : (F.adjoinWire Wd).WholeLifts (adjoinWire_laws lawsF hWd)}
  {V : VerShared (F.adjoinWire Wd) (adjoinWire_laws lawsF hWd)} {rd : (F.adjoinWire Wd).PieceReaders V.base}
  {Ch : 𝒲.LocalCharts rd}
  {c₀ : (F.adjoinWire Wd).Reg → L.K} (hL : WindowLawsFused 𝒲 V Ch c₀)
  (ρ : ∀ i : AtomsBelow 𝒲 c₀, 𝒲.AtomReading Ch.ty V.spin V.parity i.1) (hρ : ∀ i, (ρ i).Laws)
  (P : Fin F.signature.coupons → Prop)
  {q : ℕ} {CL : RecordCodeLegs (F.adjoinWire Wd) (adjoinWire_laws lawsF hWd) q}
  {X : LegGens (F.adjoinWire Wd) q} {par : 𝒲.Atom → Fin V.pieces → ℕ → ZMod 2}
  {ρT : ∀ e : 𝒲.Atom, 𝒲.AtomReading Ch.ty V.spin (par e) e} {bound : ℕ}
  {Fm : 𝒲.Atom → Prop} (T : 𝒲.StoredTable CL X Ch V.spin par ρT bound Fm) (hρT : ∀ e, Fm e → (ρT e).Laws)
  (hFa : ∀ (L' : List (Fin V.pieces)) {k k' : 𝒲.Atom}, Fm k → 𝒲.trm rd k L' = some k' → Fm k')
  (hFb : ∀ i : AtomsBelow 𝒲 c₀, Fm i.1)
  (hρop : ∀ (i : AtomsBelow 𝒲 c₀) (U : List (Fin V.pieces))
    (x : (F.adjoinWire Wd).OMap [] (𝒲.wword (U.map Ch.ty))), (ρT i.1).op U x = (ρ i).op U x)
  (hpar : ∀ i : AtomsBelow 𝒲 c₀, par i.1 = V.parity)
  (hA : 𝒲.CarriesActual CL X Ch) (hTS : 𝒲.TransportStateLaws Ch) (ι : Fin T.fitCount ≃ Fin V.blockCount)
  (hsites : ∀ b, V.blockSites (ι b) = T.fitSites b) (hcoeff : ∀ b, V.blockCoeff (ι b) = T.fitCoeff b)
  (hlsupp : ∀ (a : Fin V.pieces) (e : 𝒲.Atom), 𝒲.reach rd a e ≠ none →
    (F.adjoinWire Wd).prod e.1 (Ch.leftSupp a) = e.1)
  (hT8 : TransportFacts Ch) (hw3 : W3Facts Ch) {z : (F.adjoinWire Wd).Reg → L.K} (hrf : ReadingFacts Ch z)
  (hreach : ∀ (a : Fin V.pieces) (e : 𝒲.Atom), (F.adjoinWire Wd).prod e.1 c₀ = e.1 →
    ocut (F.adjoinWire Wd) e.1 (rd a) ≠ 0 → 𝒲.reach rd a e ≠ none)
  (hneu : ∀ (M : List (Fin V.pieces)) (t' : Expr (F.adjoinWire Wd).signature [] (M.map V.base)),
    Bend.IsFlatTreeState t' → ∀ ℓ', 𝒲.NeutralMap (U := []) (𝒲.bentTree Ch M t' ℓ'))
  (hB : couponArityBound (F.adjoinWire Wd).signature ≤ bound) (b₀ : Fin V.blockCount)
  (hzC : (F.adjoinWire Wd).IsCentral z)
  (hez : ∀ e : AtomsBelow 𝒲 c₀, (F.adjoinWire Wd).prod e.1.1 z = e.1.1)
  (pieceAt : (a : Fin F.letters) → Option (Fin (F.readerCount a)) → Fin V.pieces)
  (pa : (b : Fin (F.letters + 2)) → Option (Fin ((F.adjoinWire Wd).readerCount b)) → Fin V.pieces)
  (hpa : ∀ b o, pa (wemb b) o = pieceAt b o) (hpb : ∀ b o, V.base (pieceAt b o) = wemb b)
  {proj : (F.adjoinWire Wd).LetterProjections V.base} {pass : (F.adjoinWire Wd).Passages V.base}
  (hfix : V.TreeCutFixed pa rd z (WembDom Wd lawsF P))

include hL hρ hρT hFa hFb hρop hpar hA hTS hsites hcoeff hlsupp hT8 hreach hneu hB hzC hez hfix hpa hpb in
/-- **The tree density at an atom of the wire extension, as the prefix data reads it** (Section 15): on
the domain, for a tree state with top label `1` whose state after the first layer survives at a column of `L_e`, the
tree density at the atom `e` below `c₀` is a positive multiple of the action of a neutral state `x₀`, read at `e` as the
density of the tree blocks at the masked marginal indices of the blocks stored at `e` (`treeBase_of_marginals` along
the empty path, with the masked marginal blocks of `exists_masked_treeBlocks`). -/
theorem treeDensity_wire (e : AtomsBelow 𝒲 c₀) :
    ∀ {w : List (Fin (F.letters + 2))} (t : Expr (F.adjoinWire Wd).signature [] w)
      (c : Expr (F.adjoinWire Wd).signature w []), WembDom Wd lawsF P t c →
      ∀ ℓ : Expr.Labels (F.adjoinWire Wd).Perms (F.adjoinWire Wd).readerCount (Expr.comp (Bend.readAll t) c),
        (F.adjoinWire Wd).topLabel (Bend.readAll t) ℓ.2.1 = 1 →
        (∃ s, (F.adjoinWire Wd).spineNZ (adjoinWire_laws lawsF hWd) (Expr.comp (Bend.readAll t) c) ℓ
          ((F.adjoinWire Wd).cutStart e.1.1 s) 1) →
        ∃ (hU₀ : (treeSel (F.adjoinWire Wd).slotAct ((F.adjoinWire Wd).pieceOfTable pa) (Bend.readAll t)
            ℓ.2.1).map V.base = w)
          (x₀ : (F.adjoinWire Wd).OMap [] (𝒲.wword ((treeSel (F.adjoinWire Wd).slotAct
            ((F.adjoinWire Wd).pieceOfTable pa) (Bend.readAll t) ℓ.2.1).map Ch.ty))) (c₁ : L.K),
          𝒲.NeutralAt e.1 (U := []) x₀ ∧ (∃ r : ℝ, 0 < r ∧ L.complexEmbedding c₁ = r) ∧
          ocut (F.adjoinWire Wd) e.1.1 (ocast (F.adjoinWire Wd) hU₀.symm hU₀.symm
              (ocomp (adjoinWire_laws lawsF hWd) (Record.termOf (F.adjoinWire Wd) (adjoinWire_laws lawsF hWd)
                (Bend.readAll t) ℓ.2.1) (oadj (adjoinWire_laws lawsF hWd) (Record.termOf (F.adjoinWire Wd)
                  (adjoinWire_laws lawsF hWd) (Bend.readAll t) ℓ.2.1)))) =
            c₁ • ocut (F.adjoinWire Wd) e.1.1 (𝒲.act Ch (treeSel (F.adjoinWire Wd).slotAct
              ((F.adjoinWire Wd).pieceOfTable pa) (Bend.readAll t) ℓ.2.1) x₀) ∧
          (ρ e).op (treeSel (F.adjoinWire Wd).slotAct ((F.adjoinWire Wd).pieceOfTable pa) (Bend.readAll t)
              ℓ.2.1) x₀ =
            Matrix.vecMulVec
              (V.blockVec (treeSel (F.adjoinWire Wd).slotAct ((F.adjoinWire Wd).pieceOfTable pa)
                (Bend.readAll t) ℓ.2.1)
                (productValueC V.blockCoeff (V.blocksIdx (V.marginalIdxAt proj pass b₀ (𝒲.treeSpinorAt Ch (ρ e))
                  (T.atMask ι e.1)) (treeSel (F.adjoinWire Wd).slotAct ((F.adjoinWire Wd).pieceOfTable pa)
                    (Bend.readAll t) ℓ.2.1) (Bend.readAll t) ℓ.2.1)) [] (List.range w.length)
                (treeSel (F.adjoinWire Wd).slotAct ((F.adjoinWire Wd).pieceOfTable pa) (Bend.readAll t)
                  ℓ.2.1))
              (Star.star (V.blockVec (treeSel (F.adjoinWire Wd).slotAct
                  ((F.adjoinWire Wd).pieceOfTable pa) (Bend.readAll t) ℓ.2.1)
                (productValueC V.blockCoeff (V.blocksIdx (V.marginalIdxAt proj pass b₀ (𝒲.treeSpinorAt Ch (ρ e))
                  (T.atMask ι e.1)) (treeSel (F.adjoinWire Wd).slotAct ((F.adjoinWire Wd).pieceOfTable pa)
                    (Bend.readAll t) ℓ.2.1) (Bend.readAll t) ℓ.2.1)) [] (List.range w.length)
                (treeSel (F.adjoinWire Wd).slotAct ((F.adjoinWire Wd).pieceOfTable pa) (Bend.readAll t)
                  ℓ.2.1))) := by
  intro w t c hd ℓ htm htree
  obtain ⟨ht, -, -, -⟩ := shapes_of_wembDom Wd lawsF hWd (Q := fun _ => True) (fun _ _ => trivial) hd
  have hU₀ := treeSel_pieceOfTable_map_of_wembDom Wd pa pieceAt hpa hpb hd ℓ.2.1
  have hT0 := WholeLifts.ocut_tree_ne_zero_of_spineNZ_one (e := e.1) ℓ htm htree
  obtain ⟨J, hJt, hJ⟩ := exists_masked_treeBlocks hA hL.hW hL.hC hL.hR hL.hrb hL.hri hL.hra
    hL.snake hL.hb hlsupp hT8 hTS hL.hclose hreach T hρT hFa ι hsites hcoeff
    hneu hB b₀ (hFb e)
      e.2 (hpar e) (ρ e) (hρop e) _
    hU₀ (Bend.readAll_flat ht) ℓ.2.1 htm hzC (hez e) (hfix t c hd ℓ hU₀) hT0
  obtain ⟨x₀, c₁, hx₀, hc₁, hD₀, htree'⟩ := WholeLifts.treeBase_of_marginals hL ρ hρ T hρT
    hFa hFb
    hρop hpar hA hTS ι hsites
    hcoeff hlsupp hT8 hreach hneu e _ hU₀ (Bend.readAll_flat ht) ℓ.2.1 htm hzC (hez e) (hfix t c hd ℓ hU₀) hT0
    (fun n => V.marginalIdxAt proj pass b₀ (𝒲.treeSpinorAt Ch (ρ e)) (T.atMask ι e.1)
      (treeSel (F.adjoinWire Wd).slotAct ((F.adjoinWire Wd).pieceOfTable pa) (Bend.readAll t) ℓ.2.1)
      (Bend.readAll t) ℓ.2.1 n) J hJt hJ
  refine ⟨hU₀, x₀, c₁, hx₀, hc₁, hD₀, ?_⟩
  have h0 := htree' e [] rfl
  have hmap : ∀ l : List (Fin V.blockCount × List ℕ), l.map (Prod.map (blockPath (V.blockStepOf T ι) []) id) = l :=
    fun l => List.map_id'' (fun _ => rfl) l
  rw [hmap] at h0
  exact h0

include hL hρT hFa hFb hρop hA hTS hsites hcoeff hlsupp hT8 hw3 hrf hB hpa hpb in
/-- **The local tests of the caps give the chain of the prefix invariant at an atom of the wire extension**
(Section 15): on the domain, when the local tests of the first `n` caps pass at the atom `e` below `c₀`, the cap
blocks at `e` are read at `e` as the transported normalized cap densities (`capChainData_of_capLiveAt`,
`StoredTable.capChainStored_of_data`, `capChainPrints_of_stored`, `capChainAt_of_prints`). -/
theorem capChainAt_wire (hPQ : ∀ k, P k → (F.adjoinWire Wd).IsLetterCap (wembCoupon Wd k))
    (e : AtomsBelow 𝒲 c₀) :
    ∀ {w : List (Fin (F.letters + 2))} (t : Expr (F.adjoinWire Wd).signature [] w)
      (c : Expr (F.adjoinWire Wd).signature w []), WembDom Wd lawsF P t c →
      ∀ (ℓ : Expr.Labels (F.adjoinWire Wd).Perms (F.adjoinWire Wd).readerCount (Expr.comp (Bend.readAll t) c))
        (n : ℕ),
        CapLiveAt rd e.1 c ℓ.2.2
          (treeSel (F.adjoinWire Wd).slotAct ((F.adjoinWire Wd).pieceOfTable pa) (Bend.readAll t) ℓ.2.1) n →
        CapChainAt Ch e.1 (ρ e).op
          (T.capStoredIdx ι b₀ e.1 (treeSel (F.adjoinWire Wd).slotAct ((F.adjoinWire Wd).pieceOfTable pa)
            (Bend.readAll t) ℓ.2.1) c ℓ.2.2) c ℓ.2.2
          (treeSel (F.adjoinWire Wd).slotAct ((F.adjoinWire Wd).pieceOfTable pa) (Bend.readAll t) ℓ.2.1) n := by
  intro w t c hd ℓ n hlive
  obtain ⟨-, hc, -, hcapU⟩ := shapes_of_wembDom Wd lawsF hWd hPQ hd
  have hU₀ := treeSel_pieceOfTable_map_of_wembDom Wd pa pieceAt hpa hpb hd ℓ.2.1
  have hcd := capChainData_of_capLiveAt hcapU ℓ.2.2 _ n hlive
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
  have hst := T.capChainStored_of_data hρT hA hL.hW hL.hrb hL.hra hTS hL.hC hL.hR hL.hri
    hL.snake hL.hb hlsupp hw3 hrf hT8 hB hFa ι b₀ (hFb e) _ hcapU ℓ.2.2 n _ (List.range
    w.length) _
    (fun i => congrArg (T.capBlockAt ι b₀ e.1 _) (capPositions_eq_capVertices hc ℓ.2.2 i)) horig₀ hag₀ hcd
  obtain ⟨hprints, -⟩ := capChainPrints_of_stored hA hL.hW hL.hC hL.hR hL.hrb hL.hri hL.hra
    hL.snake hL.hb hlsupp hw3 hrf hTS T hρT ι hsites hcoeff (hFb e) hcapU _ ℓ.2.2 _ n hcd hst
  have hop : (ρT e.1).op = (ρ e).op := funext fun U => funext fun x => hρop e U x
  rw [hop] at hprints
  exact capChainAt_of_prints Ch e.1 (ρ e).op hcapU _ ℓ.2.2 _ n hcd hprints

include hL hρT hFa hFb hρop hpar hA hTS hsites hcoeff hlsupp hT8 hw3 hrf hreach hneu hB hzC hez hfix hpa hpb in
/-- **The first blocks are stored at the atom** (Section 15): on the domain, for a tree state with top label `1`
whose state after the first layer survives at a column of `L_e`, and the local tests of the first `n` caps passing at
`e`, the tree blocks and the first `n` cap blocks are blocks of the datum stored at `e` (`StoredTable.atMask`). -/
theorem blocksStored_wire (hPQ : ∀ k, P k → (F.adjoinWire Wd).IsLetterCap (wembCoupon Wd k))
    (e : AtomsBelow 𝒲 c₀) :
    ∀ {w : List (Fin (F.letters + 2))} (t : Expr (F.adjoinWire Wd).signature [] w)
      (c : Expr (F.adjoinWire Wd).signature w []), WembDom Wd lawsF P t c →
      ∀ (ℓ : Expr.Labels (F.adjoinWire Wd).Perms (F.adjoinWire Wd).readerCount (Expr.comp (Bend.readAll t) c))
        (n : ℕ), (F.adjoinWire Wd).topLabel (Bend.readAll t) ℓ.2.1 = 1 →
        (∃ s, (F.adjoinWire Wd).spineNZ (adjoinWire_laws lawsF hWd) (Expr.comp (Bend.readAll t) c) ℓ
          ((F.adjoinWire Wd).cutStart e.1.1 s) 1) →
        CapLiveAt rd e.1 c ℓ.2.2
          (treeSel (F.adjoinWire Wd).slotAct ((F.adjoinWire Wd).pieceOfTable pa) (Bend.readAll t) ℓ.2.1) n →
        ∀ b ∈ V.blocksIdx (V.marginalIdxAt proj pass b₀ (𝒲.treeSpinorAt Ch (ρ e)) (T.atMask ι e.1))
            (treeSel (F.adjoinWire Wd).slotAct ((F.adjoinWire Wd).pieceOfTable pa) (Bend.readAll t) ℓ.2.1)
            (Bend.readAll t) ℓ.2.1 ++
          ((capVertices c ℓ.2.2 (List.range w.length)).take n).mapIdx (fun i y =>
            (T.capStoredIdx ι b₀ e.1 (treeSel (F.adjoinWire Wd).slotAct ((F.adjoinWire Wd).pieceOfTable pa)
              (Bend.readAll t) ℓ.2.1) c ℓ.2.2 i, y.positions)), T.atMask ι e.1 b.1 = true := by
  intro w t c hd ℓ n htm htree hlive b hb
  obtain ⟨ht, hc, -, hcapU⟩ := shapes_of_wembDom Wd lawsF hWd hPQ hd
  have hU₀ := treeSel_pieceOfTable_map_of_wembDom Wd pa pieceAt hpa hpb hd ℓ.2.1
  rcases List.mem_append.mp hb with hbt | hbc
  · -- a tree block
    have hT0 := WholeLifts.ocut_tree_ne_zero_of_spineNZ_one (e := e.1) ℓ htm htree
    obtain ⟨J, hJt, hJ⟩ := exists_masked_treeBlocks hA hL.hW hL.hC hL.hR hL.hrb hL.hri
      hL.hra hL.snake hL.hb hlsupp hT8 hTS hL.hclose hreach T hρT hFa ι hsites
      hcoeff hneu hB b₀ (hFb e)
      e.2 (hpar e)
      (ρ e) (hρop e) _ hU₀ (Bend.readAll_flat ht) ℓ.2.1 htm hzC (hez e) (hfix t c hd ℓ hU₀) hT0
    have hbt' : b ∈ ((treeVertices (F.adjoinWire Wd).slotAct (Bend.readAll t) ℓ.2.1).map TreeVertex.positions).map
        (fun pos => (J pos, pos)) := by
      rw [← hJt]
      exact hbt
    obtain ⟨pos, hpos, rfl⟩ := List.mem_map.mp hbt'
    exact (T.atMask_eq_true_iff ι e.1 _).mpr (hJ pos hpos).2
  · -- a cap block
    obtain ⟨i, hi, rfl⟩ := List.mem_mapIdx.mp hbc
    have hin : i < n := lt_of_lt_of_le hi (List.length_take_le _ _)
    have hic : i < (F.adjoinWire Wd).capCount c := by
      have h' : i < (capVertices c ℓ.2.2 (List.range w.length)).length :=
        lt_of_lt_of_le hi (List.length_take_le' _ _)
      rwa [VerificationData.length_capVertices (R := F.adjoinWire Wd) hc] at h'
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
    have hcd := capChainData_of_capLiveAt hcapU ℓ.2.2 _ n hlive
    have hst := T.capChainStored_of_data hρT hA hL.hW hL.hrb hL.hra hTS hL.hC hL.hR hL.hri
      hL.snake hL.hb hlsupp hw3 hrf hT8 hB hFa ι b₀ (hFb e) _ hcapU ℓ.2.2 n _ (List.range
      w.length) _
      (fun i => congrArg (T.capBlockAt ι b₀ e.1 _) (capPositions_eq_capVertices hc ℓ.2.2 i)) horig₀ hag₀ hcd
    obtain ⟨-, hstored⟩ := capChainPrints_of_stored hA hL.hW hL.hC hL.hR hL.hrb hL.hri
      hL.hra hL.snake hL.hb hlsupp hw3 hrf hTS T hρT ι hsites hcoeff (hFb e) hcapU _ ℓ.2.2 _ n hcd hst
    exact (T.atMask_eq_true_iff ι e.1 _).mpr (hstored i hin hic)

include hL hρT hFa hFb hρop hpar hA hTS hsites hcoeff hlsupp hT8 hreach hneu hB hzC hez hfix hpa hpb in
/-- **The tree blocks cover the word** (Section 15): on the domain, for a tree state with top label `1` whose
state after the first layer survives at a column of `L_e`, the tree blocks at the masked marginal indices fit the pieces
at their groups, which partition the positions of the word. -/
theorem treeBlocksCover_wire (e : AtomsBelow 𝒲 c₀) :
    ∀ {w : List (Fin (F.letters + 2))} (t : Expr (F.adjoinWire Wd).signature [] w)
      (c : Expr (F.adjoinWire Wd).signature w []), WembDom Wd lawsF P t c →
      ∀ ℓ : Expr.Labels (F.adjoinWire Wd).Perms (F.adjoinWire Wd).readerCount (Expr.comp (Bend.readAll t) c),
        (F.adjoinWire Wd).topLabel (Bend.readAll t) ℓ.2.1 = 1 →
        (∃ s, (F.adjoinWire Wd).spineNZ (adjoinWire_laws lawsF hWd) (Expr.comp (Bend.readAll t) c) ℓ
          ((F.adjoinWire Wd).cutStart e.1.1 s) 1) →
        ∀ {L' : ExactFieldPresentation} (coeff : Fin V.blockCount → List ℕ → L'.K),
          Overlap.BlocksCover (V.blockSpinors coeff)
            (treeSel (F.adjoinWire Wd).slotAct ((F.adjoinWire Wd).pieceOfTable pa) (Bend.readAll t) ℓ.2.1)
            (V.blocksIdx (V.marginalIdxAt proj pass b₀ (𝒲.treeSpinorAt Ch (ρ e)) (T.atMask ι e.1))
              (treeSel (F.adjoinWire Wd).slotAct ((F.adjoinWire Wd).pieceOfTable pa) (Bend.readAll t) ℓ.2.1)
              (Bend.readAll t) ℓ.2.1) := by
  intro w t c hd ℓ htm htree L' coeff
  obtain ⟨ht, -, -, -⟩ := shapes_of_wembDom Wd lawsF hWd (Q := fun _ => True) (fun _ _ => trivial) hd
  have hU₀ := treeSel_pieceOfTable_map_of_wembDom Wd pa pieceAt hpa hpb hd ℓ.2.1
  have hlen0 : (treeSel (F.adjoinWire Wd).slotAct ((F.adjoinWire Wd).pieceOfTable pa) (Bend.readAll t)
      ℓ.2.1).length = w.length := by
    have h' := congrArg List.length hU₀
    rwa [List.length_map] at h'
  have hT0 := WholeLifts.ocut_tree_ne_zero_of_spineNZ_one (e := e.1) ℓ htm htree
  obtain ⟨J, hJt, hJ⟩ := exists_masked_treeBlocks hA hL.hW hL.hC hL.hR hL.hrb hL.hri hL.hra
    hL.snake hL.hb hlsupp hT8 hTS hL.hclose hreach T hρT hFa ι hsites hcoeff
    hneu hB b₀ (hFb e)
      e.2 (hpar e) (ρ e) (hρop e) _
    hU₀ (Bend.readAll_flat ht) ℓ.2.1 htm hzC (hez e) (hfix t c hd ℓ hU₀) hT0
  have hP : (Overlap.positions (V.blocksIdx (V.marginalIdxAt proj pass b₀ (𝒲.treeSpinorAt Ch (ρ e)) (T.atMask ι e.1))
      (treeSel (F.adjoinWire Wd).slotAct ((F.adjoinWire Wd).pieceOfTable pa) (Bend.readAll t) ℓ.2.1)
      (Bend.readAll t) ℓ.2.1)).Perm (List.range w.length) := by
    have eP : Overlap.positions (V.blocksIdx (V.marginalIdxAt proj pass b₀ (𝒲.treeSpinorAt Ch (ρ e)) (T.atMask ι e.1))
        (treeSel (F.adjoinWire Wd).slotAct ((F.adjoinWire Wd).pieceOfTable pa) (Bend.readAll t) ℓ.2.1)
        (Bend.readAll t) ℓ.2.1) =
        Overlap.positions (treeBlockList (F.adjoinWire Wd).slotAct (fun _ => (0 : Fin 1)) (Bend.readAll t) ℓ.2.1) := by
      apply VerificationData.positions_eq_of_snd
      simp only [treeBlockListP, treeBlockList, VerificationData.mapIdx_map_snd, List.map_map]
      rfl
    rw [eP]
    exact treeBlockList_positions_flat (F.adjoinWire Wd).slotAct (fun _ => (0 : Fin 1)) (Bend.readAll_flat ht) ℓ.2.1
  refine ⟨⟨hP.nodup_iff.mpr List.nodup_range, fun block hblock => ?_⟩, fun p => ?_⟩
  · have hblock' : block ∈ ((treeVertices (F.adjoinWire Wd).slotAct (Bend.readAll t) ℓ.2.1).map
        TreeVertex.positions).map (fun pos => (J pos, pos)) := by
      rw [← hJt]
      exact hblock
    obtain ⟨pos, hpos, rfl⟩ := List.mem_map.mp hblock'
    exact (hJ pos hpos).1.1
  · exact hP.mem_iff.trans (List.mem_range.trans (iff_of_eq (congrArg (fun k => p < k) hlen0.symm)))

include hsites hB hpa hpb in
/-- **The cap blocks cover the word** (Section 15): on the domain, the blocks of all the caps at an atom fit
the pieces at their positions (`StoredTable.capBlocks_fit`, the fitted block completing a cap whose data fail), which
partition the positions of the word. -/
theorem capBlocksCover_wire (hPQ : ∀ k, P k → (F.adjoinWire Wd).IsLetterCap (wembCoupon Wd k)) (e : 𝒲.Atom) :
    ∀ {w : List (Fin (F.letters + 2))} (t : Expr (F.adjoinWire Wd).signature [] w)
      (c : Expr (F.adjoinWire Wd).signature w []), WembDom Wd lawsF P t c →
      ∀ (ℓ : Expr.Labels (F.adjoinWire Wd).Perms (F.adjoinWire Wd).readerCount (Expr.comp (Bend.readAll t) c))
        {L' : ExactFieldPresentation} (coeff : Fin V.blockCount → List ℕ → L'.K),
        Overlap.BlocksCover (V.blockSpinors coeff)
          (treeSel (F.adjoinWire Wd).slotAct ((F.adjoinWire Wd).pieceOfTable pa) (Bend.readAll t) ℓ.2.1)
          ((capVertices c ℓ.2.2 (List.range w.length)).mapIdx fun i y =>
            (T.capStoredIdx ι b₀ e (treeSel (F.adjoinWire Wd).slotAct ((F.adjoinWire Wd).pieceOfTable pa)
              (Bend.readAll t) ℓ.2.1) c ℓ.2.2 i, y.positions)) := by
  intro w t c hd ℓ L' coeff
  obtain ⟨-, hc, -, hcapU⟩ := shapes_of_wembDom Wd lawsF hWd hPQ hd
  have hU₀ := treeSel_pieceOfTable_map_of_wembDom Wd pa pieceAt hpa hpb hd ℓ.2.1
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
  have hQ : (Overlap.positions ((capVertices c ℓ.2.2 (List.range w.length)).mapIdx fun i y =>
      (T.capStoredIdx ι b₀ e (treeSel (F.adjoinWire Wd).slotAct ((F.adjoinWire Wd).pieceOfTable pa)
        (Bend.readAll t) ℓ.2.1) c ℓ.2.2 i, y.positions))).Perm (List.range w.length) := by
    have eQ : Overlap.positions ((capVertices c ℓ.2.2 (List.range w.length)).mapIdx fun i y =>
        (T.capStoredIdx ι b₀ e (treeSel (F.adjoinWire Wd).slotAct ((F.adjoinWire Wd).pieceOfTable pa)
          (Bend.readAll t) ℓ.2.1) c ℓ.2.2 i, y.positions)) =
        Overlap.positions (capBlockListTw (fun _ => (0 : Fin 1)) c ℓ.2.2) := by
      apply VerificationData.positions_eq_of_snd
      rw [VerificationData.mapIdx_map_snd, capBlockListTw, List.map_map,
        ← capVerticesTw_fst hc ℓ.2.2 (List.range w.length) (List.replicate w.length 1), List.map_map]
      rfl
    rw [eQ]
    exact capBlockListTw_positions (fun _ => (0 : Fin 1)) hc ℓ.2.2
  refine ⟨⟨hQ.nodup_iff.mpr List.nodup_range, fun block hblock => ?_⟩, fun p => ?_⟩
  · obtain ⟨i, hi, rfl⟩ := List.mem_mapIdx.mp hblock
    have hfit := T.capBlocks_fit ι hsites hB b₀ e _ hcapU ℓ.2.2 _ (List.range w.length) hU₀ horig₀ _
      (List.getElem_mem hi)
    have hcp : T.capStoredIdx ι b₀ e (treeSel (F.adjoinWire Wd).slotAct ((F.adjoinWire Wd).pieceOfTable pa)
        (Bend.readAll t) ℓ.2.1) c ℓ.2.2 i = T.capBlockAt ι b₀ e
          (treeSel (F.adjoinWire Wd).slotAct ((F.adjoinWire Wd).pieceOfTable pa) (Bend.readAll t) ℓ.2.1)
          ((capVertices c ℓ.2.2 (List.range w.length))[i]).positions := by
      show T.capBlockAt ι b₀ e _ (VerificationData.capPositions c ℓ.2.2 i) = _
      rw [capPositions_eq_capVertices hc ℓ.2.2 i, List.getElem?_eq_getElem hi]
      rfl
    show ((capVertices c ℓ.2.2 (List.range w.length))[i]).positions.map
        (fun q => (treeSel (F.adjoinWire Wd).slotAct ((F.adjoinWire Wd).pieceOfTable pa) (Bend.readAll t)
          ℓ.2.1)[q]?) = (V.blockSites (T.capStoredIdx ι b₀ e (treeSel (F.adjoinWire Wd).slotAct
            ((F.adjoinWire Wd).pieceOfTable pa) (Bend.readAll t) ℓ.2.1) c ℓ.2.2 i)).map some
    rw [hcp]
    exact hfit
  · exact hQ.mem_iff.trans (List.mem_range.trans (iff_of_eq (congrArg (fun k => p < k) hlen0.symm)))

include hL hρT hFa hFb hρop hpar hA hTS hsites hcoeff hlsupp hT8 hreach hneu hB hzC hez hfix hpa hpb in
/-- **The pair of the prefix test is valid** (Section 15): on the domain, for a tree state with top label
`1` whose state after the first layer survives at a column of `L_e`, the tree blocks and the blocks of all the caps at
the atom `e` cover the word (`treeBlocksCover_wire`, `capBlocksCover_wire`). -/
theorem overlapValid_wire (hPQ : ∀ k, P k → (F.adjoinWire Wd).IsLetterCap (wembCoupon Wd k))
    (e : AtomsBelow 𝒲 c₀) :
    ∀ {w : List (Fin (F.letters + 2))} (t : Expr (F.adjoinWire Wd).signature [] w)
      (c : Expr (F.adjoinWire Wd).signature w []), WembDom Wd lawsF P t c →
      ∀ ℓ : Expr.Labels (F.adjoinWire Wd).Perms (F.adjoinWire Wd).readerCount (Expr.comp (Bend.readAll t) c),
        (F.adjoinWire Wd).topLabel (Bend.readAll t) ℓ.2.1 = 1 →
        (∃ s, (F.adjoinWire Wd).spineNZ (adjoinWire_laws lawsF hWd) (Expr.comp (Bend.readAll t) c) ℓ
          ((F.adjoinWire Wd).cutStart e.1.1 s) 1) →
        ∀ {L' : ExactFieldPresentation} (coeff : Fin V.blockCount → List ℕ → L'.K),
          Overlap.OverlapValid (V.blockSpinors coeff)
            (treeSel (F.adjoinWire Wd).slotAct ((F.adjoinWire Wd).pieceOfTable pa) (Bend.readAll t) ℓ.2.1,
              (V.blocksIdx (V.marginalIdxAt proj pass b₀ (𝒲.treeSpinorAt Ch (ρ e)) (T.atMask ι e.1))
                (treeSel (F.adjoinWire Wd).slotAct ((F.adjoinWire Wd).pieceOfTable pa) (Bend.readAll t) ℓ.2.1)
                (Bend.readAll t) ℓ.2.1,
              (capVertices c ℓ.2.2 (List.range w.length)).mapIdx fun i y =>
                (T.capStoredIdx ι b₀ e.1 (treeSel (F.adjoinWire Wd).slotAct
                  ((F.adjoinWire Wd).pieceOfTable pa) (Bend.readAll t) ℓ.2.1) c ℓ.2.2 i, y.positions))) := by
  intro w t c hd ℓ htm htree L' coeff
  exact ⟨treeBlocksCover_wire hWd hL ρ P T hρT hFa hFb hρop hpar hA hTS ι hsites hcoeff hlsupp hT8 hreach hneu hB b₀
      hzC hez pieceAt pa hpa hpb hfix e t c hd ℓ htm htree coeff,
    capBlocksCover_wire hWd P T ι hsites hB b₀ pieceAt pa hpa hpb hPQ e.1 t c hd ℓ coeff⟩

end SymPlGH.Evaluation.Odd.Record
