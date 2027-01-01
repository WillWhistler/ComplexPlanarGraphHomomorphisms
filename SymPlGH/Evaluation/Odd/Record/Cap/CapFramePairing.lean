module

public import SymPlGH.Evaluation.Odd.Record.Atom.AtomPrefixCutFrame
public import SymPlGH.Evaluation.Odd.Record.Atom.AtomPrefixCut
public import SymPlGH.Evaluation.Odd.Record.WindowKernelGuard

/-!
# The pairings of the window densities at the cut as programs

Lemmas 15.17, 15.23 and 15.24 and Theorems 15.20 and 15.22.

Before the `j`-th cap of an expression of the domain, at two atoms `a`, `a'` below the cut `e` whose spines survive
there, reaching a common atom `k` along the words before the window, the pairing of the reduced densities on the window
of the pairs printed at `a` and `a'` and transported to `k` is decided by one program (`exists_capFramePairing`):

* the pair at an atom is printed on the domain from the word of pieces of the table, the tree blocks at the masked
  marginal indices and the cap blocks of the stored blocks (`exists_pairPrinter_wire`), truncated after the first `j`
  caps and transported along the printed left word; the window of the `j`-th cap is printed
  (`VerShared.exists_windowPosProgramAt`);
* the two pairs satisfy the hypotheses of the kernel test on the window: their blocks cover the word
  (`overlapValid_wire`, `kernelHyp_prefixRawAt_of_valid`), the words agree on the window, and the transport keeps the
  sites (`blockSites_blockPath`);
* the kernel test at `k` is read at the member of `k` with the diagram system of the generators of the stored blocks
  there (`WholeLifts.atomMember`, `WholeLifts.genDiagramSystem`, Lemma 15.16): the blocks of the pairs are stored
  at the atom, so that their transports are stored at `k` (`blocksStored_wire`, `blockPath_stored`), and the blocks
  stored at `k` are diagram blocks there (`StoredTable.diagramBlock_of_atBlock`);
* the assignments of the pair read basis tuples of the pieces of the window (`exists_wordIdx_window`).

The kernel test of `exists_qpProgram` is used with these facts holding at the atoms where the spines survive
(`exists_qpProgramOn`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured
open SymPlGH.Evaluation.Odd.Overlap KernelLists
open PlanarCounting.Statement (ExactFieldPresentation)
open RecordDatum RecordDatum.WholeLifts

local notation "NB" => natBitEncoding
local notation "NL" => listBitEncoding natBitEncoding
local notation "BB" => boolBitEncoding
local notation "TKL" => listBitEncoding (prodBitEncoding natBitEncoding (listBitEncoding natBitEncoding))

namespace VerShared

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} (V : VerShared R laws)

/-! ### The automaton of the datum keeps the sites -/

section Step

variable {W : R.WholeLifts laws} {q : ℕ} {CL : RecordCodeLegs R laws q} {X : LegGens R q}
  {rd : R.PieceReaders V.base} {Ch : W.LocalCharts rd} {par : W.Atom → Fin V.pieces → ℕ → ZMod 2}
  {ρ : ∀ e : W.Atom, W.AtomReading Ch.ty V.spin (par e) e} {bound : ℕ} {F : W.Atom → Prop}

/-- **One step of the automaton of the datum keeps the sites of a block.** -/
theorem blockSites_blockStepOf (T : W.StoredTable CL X Ch V.spin par ρ bound F)
    (ι : Fin T.fitCount ≃ Fin V.blockCount) (hsites : ∀ b, V.blockSites (ι b) = T.fitSites b) (c : Fin V.pieces)
    (b : Fin V.blockCount) : V.blockSites (V.blockStepOf T ι c b) = V.blockSites b := by
  obtain ⟨b', rfl⟩ : ∃ b', b = ι b' := ⟨ι.symm b, (ι.apply_symm_apply b).symm⟩
  unfold blockStepOf
  rw [Equiv.symm_apply_apply, hsites, hsites]
  induction b' using Fin.addCases with
  | left b₀ =>
    rw [T.fitPathInvStep_castAdd, T.fitSites_castAdd, T.fitSites_castAdd]
    unfold WholeLifts.StoredTable.pathInvStep
    split
    · exact T.sites_pathInv _ _ _
    · rfl
  | right i => rw [T.fitPathInvStep_natAdd]

/-- **The automaton of the datum along a word keeps the sites of a block.** -/
theorem blockSites_blockPath (T : W.StoredTable CL X Ch V.spin par ρ bound F)
    (ι : Fin T.fitCount ≃ Fin V.blockCount) (hsites : ∀ b, V.blockSites (ι b) = T.fitSites b) :
    ∀ (Lw : List (Fin V.pieces)) (b : Fin V.blockCount),
      V.blockSites (blockPath (V.blockStepOf T ι) Lw b) = V.blockSites b
  | [], _ => rfl
  | c :: Lw, b => by
    rw [blockPath_cons, blockSites_blockPath T ι hsites Lw, V.blockSites_blockStepOf T ι hsites c b]

end Step

/-! ### The window of a cap as a program -/

/-- **The window of the `j`-th cap is printed** (Section 15): the positions of the `j`-th cap block of the
product pair printed with the table of pieces `pa` and one block `b₀` everywhere, from the token word and the codes of
the labels (`exists_pairProgramConstAt`). -/
theorem exists_windowPosProgramAt (pa : (a : Fin R.letters) → Option (Fin (R.readerCount a)) → Fin V.pieces)
    (b₀ : Fin V.blockCount) {d : ℕ} (code : R.Perms ↪ Fin d) (hr : ∀ a, R.readerCount a ≤ d) :
    ∃ yp : Program (ℕ × (List ExprToken × List (Fin d))) (List ℕ)
        (prodBitEncoding NB (prodBitEncoding TKL (listBitEncoding (finBitEncoding d)))) NL,
      ∀ {w : List (Fin R.letters)} (t : Expr R.signature [] w) (c : Expr R.signature w []),
        Bend.IsFlatTreeState t → IsCapSystem c →
        ∀ (ℓ : Expr.Labels R.Perms R.readerCount (Expr.comp (Bend.readAll t) c)) (j : ℕ),
          yp.run (j, ((Expr.comp (Bend.readAll t) c).tokens, Expr.encode code hr _ ℓ)) =
            capWindowPos (Expr.comp (Bend.readAll t) c) ℓ j := by
  classical
  obtain ⟨pp, hpp⟩ := V.exists_pairProgramConstAt pa code b₀
  let TD := prodBitEncoding TKL (listBitEncoding (finBitEncoding d))
  let BlB := listBitEncoding (prodBitEncoding (finBitEncoding V.blockCount) NL)
  let WB := listBitEncoding (finBitEncoding V.pieceAlphabet.types)
  let capsProgram : Program (ℕ × (List ExprToken × List (Fin d))) (List (List ℕ)) (prodBitEncoding NB TD)
      (listBitEncoding NL) :=
    (mapFramedList (projectSecond (finBitEncoding V.blockCount) NL)).comp ((projectSecond BlB BlB).comp
      ((projectSecond WB (prodBitEncoding BlB BlB)).comp (pp.comp (projectSecond NB TD))))
  refine ⟨(selectFramedListGetD NL []).comp ((projectFirst NB TD).fanout capsProgram), fun t c ht hc ℓ j => ?_⟩
  let x : ShapedInput R := ⟨_, Bend.readAll t, c, Bend.readAll_flat ht, hc, ℓ.1, ℓ.2.1, ℓ.2.2⟩
  obtain ⟨z, hz⟩ : ∃ z : Fin (Expr.arity x.expr) → Fin d, List.ofFn z = Expr.encode code hr _ ℓ :=
    ⟨fun i => (Expr.encode code hr _ ℓ)[i.val]'(by
        rw [Expr.length_encode]
        exact i.isLt),
      List.ext_getElem (by simp [Expr.length_encode]; rfl) fun n h1 h2 => by simp⟩
  have hdec : Expr.decode code x.expr (List.ofFn z) = some (x.labels, []) := by
    rw [hz]
    show Expr.decode code (Expr.comp (Bend.readAll t) c) (Expr.encode code hr _ ℓ) = some (ℓ, [])
    simpa using Expr.decode_encode code hr (Expr.comp (Bend.readAll t) c) ℓ []
  have hp : pp.run ((Expr.comp (Bend.readAll t) c).tokens, Expr.encode code hr _ ℓ) =
      (V.pieceWordAt pa x, (treeBlockList R.slotAct (fun _ => b₀) x.tree x.treeLabels,
        capBlockListTw (fun _ => b₀) x.caps x.capLabels)) := by
    have h := hpp hr x z hdec
    rw [hz] at h
    exact h
  -- the positions of the cap blocks of the pair are those of the caps
  have hcaps : (capBlockListTw (fun _ => b₀) c ℓ.2.2).map Prod.snd =
      (capVertices c ℓ.2.2 (List.range x.word.length)).map CapVertex.positions := by
    unfold capBlockListTw
    rw [List.map_map, ← capVerticesTw_fst hc ℓ.2.2 (List.range x.word.length) (List.replicate x.word.length 1),
      List.map_map] <;> rfl
  show ((pp.run ((Expr.comp (Bend.readAll t) c).tokens, Expr.encode code hr _ ℓ)).2.2.map Prod.snd)[j]?.getD [] =
    ((capVertices c ℓ.2.2 (List.range _))[j]?).elim [] CapVertex.positions
  rw [hp]
  change ((capBlockListTw (fun _ => b₀) c ℓ.2.2).map Prod.snd)[j]?.getD [] =
    ((capVertices c ℓ.2.2 (List.range x.word.length))[j]?).elim [] CapVertex.positions
  rw [hcaps, List.getElem?_map]
  all_goals cases (capVertices c ℓ.2.2 (List.range x.word.length))[j]? <;> rfl

end VerShared


/-! ### The pairing programs at the atoms below the cut -/

section Frame

variable {L : ExactFieldPresentation} {R : RecordDatum L} {W : R.WireLetters} (laws : R.Laws) (hWl : W.Laws)
  {Wh : (R.adjoinWire W).WholeLifts (adjoinWire_laws laws hWl)}
  {V : VerShared (R.adjoinWire W) (adjoinWire_laws laws hWl)} {c : (R.adjoinWire W).Reg → L.K}
  {Ch : Wh.LocalCharts (cutReaders (R.adjoinWire W) c V.reader)}
  (hL : WindowLawsFused Wh V Ch c) {e₀ : (R.adjoinWire W).Reg → L.K} (hLe : WindowLawsFused Wh V Ch e₀)
  {ρT : ∀ e : Wh.Atom, Wh.AtomReading Ch.ty V.spin V.parity e}
  (hρT : ∀ e : Wh.Atom, (R.adjoinWire W).prod e.1 c = e.1 → (ρT e).Laws)
  {q : ℕ} {CL : RecordCodeLegs (R.adjoinWire W) (adjoinWire_laws laws hWl) q} {X : LegGens (R.adjoinWire W) q}
  (T : Wh.StoredTable CL X Ch V.spin (fun _ => V.parity) ρT (couponArityBound (R.adjoinWire W).signature)
    (fun e => (R.adjoinWire W).prod e.1 c = e.1))
  (hA : Wh.CarriesActual CL X Ch) (ι : Fin T.fitCount ≃ Fin V.blockCount)
  (hsites : ∀ b, V.blockSites (ι b) = T.fitSites b) (hcoeff : ∀ b, V.blockCoeff (ι b) = T.fitCoeff b)
  (hlsupp : ∀ (a : Fin V.pieces) (e : Wh.Atom), Wh.reach (cutReaders (R.adjoinWire W) c V.reader) a e ≠ none →
    (R.adjoinWire W).prod e.1 (Ch.leftSupp a) = e.1)
  (hreachV : ∀ (a : Fin V.pieces) (e : Wh.Atom), (R.adjoinWire W).prod e.1 c = e.1 →
    ocut (R.adjoinWire W) e.1 (V.reader a) ≠ 0 → Wh.reach V.reader a e ≠ none)
  (hneu : ∀ (M : List (Fin V.pieces)) (t' : Expr (R.adjoinWire W).signature [] (M.map V.base)),
    Bend.IsFlatTreeState t' → ∀ ℓ', Wh.NeutralMap (U := []) (Wh.bentTree Ch M t' ℓ'))
  (b₀ : Fin V.blockCount) (hcS : Wh.Scalar c)
  (hcC : (R.adjoinWire W).IsCentral c)
  (hcR : ∀ a, ocut (R.adjoinWire W) c (V.reader a) = rcut (adjoinWire_laws laws hWl) c (V.reader a))
  (hcc : (R.adjoinWire W).prod c c = c) (he₀c : (R.adjoinWire W).prod e₀ c = e₀)
  (pieceAt : (a : Fin R.letters) → Option (Fin (R.readerCount a)) → Fin V.pieces)
  (pa : (b : Fin (R.letters + 2)) → Option (Fin ((R.adjoinWire W).readerCount b)) → Fin V.pieces)
  (hpa : ∀ b o, pa (wemb b) o = pieceAt b o) (hpb : ∀ b o, V.base (pieceAt b o) = wemb b)
  (hslot : ∀ a ∈ Set.range V.base, ∀ i, (V.slotOf (pa a (some i)) : ℕ) = i.val)
  {proj : (R.adjoinWire W).LetterProjections V.base} {pass : (R.adjoinWire W).Passages V.base}

include hL hLe hρT hA hsites hcoeff hlsupp hreachV hneu hcS hcC hcR hcc he₀c hpa hpb hslot in
/-- **The pairings of the window densities at the atoms below `c` are decided by programs at the atoms below `e₀`**
(Theorems 15.20 and 15.22 and Lemmas 15.23 and 15.24): for the pairs printed at the atoms below `c` and transported
along the left words by the automaton of the stored blocks (those of `capWindowStatesAt_cut_frame`), at two atoms `a`,
`a'` below `e₀` whose spines survive before the `j`-th cap, reaching a common atom `k` with the same pieces on the
window, one program tells whether the pairing of their reduced densities on the window is nonzero.
The kernel test at `k` is
read at the member of `k` with the diagram system of the generators of the blocks stored there, whose readings lie on
finitely many rays (`hfin`). -/
theorem exists_capFramePairing (ha : V.BlockCoeffAlgebraic) (hp : (R.adjoinWire W).PivotalBends')
    (hfin : ∀ (e : Wh.Atom) (U U' : List (Fin V.pieces)),
      (projectiveRay ℂ '' (cplx '' Set.range (Diag.phys (G := (T.genDataAt e).gens) e.1 (U := U) (V := U')))).Finite)
    {d : ℕ} (code : R.Perms ↪ Fin d) (hr : ∀ a, (R.adjoinWire W).readerCount a ≤ d) :
    ∃ qp : AtomsBelow Wh c → AtomsBelow Wh c → AtomsBelow Wh c →
        Program ((ℕ × (List ExprToken × List (Fin d))) × List (Fin d)) Bool
          (prodBitEncoding (prodBitEncoding NB (prodBitEncoding TKL (listBitEncoding (finBitEncoding d))))
            (listBitEncoding (finBitEncoding d))) BB,
      ∀ {w : List (Fin (R.letters + 2))} (t : Expr (R.adjoinWire W).signature [] w)
        (c' : Expr (R.adjoinWire W).signature w []), WembDom W laws R.IsLetterCap t c' →
        ∀ (ℓ ℓ' : Expr.Labels (R.adjoinWire W).Perms (R.adjoinWire W).readerCount
          (Expr.comp (Bend.readAll t) c')) (j : ℕ), j < (R.adjoinWire W).capCount c' →
          (R.adjoinWire W).topLabel _ ℓ = 1 → (R.adjoinWire W).topLabel _ ℓ' = 1 →
          (R.adjoinWire W).lastLab (Expr.comp (Bend.readAll t) c') ℓ (j + 1) = 1 →
          (R.adjoinWire W).lastLab (Expr.comp (Bend.readAll t) c') ℓ' (j + 1) = 1 → ∀ a a' k : AtomsBelow Wh c,
          (R.adjoinWire W).prod a.1.1 e₀ = a.1.1 → (R.adjoinWire W).prod a'.1.1 e₀ = a'.1.1 →
          (∃ s, (R.adjoinWire W).spineNZ (adjoinWire_laws laws hWl) (Expr.comp (Bend.readAll t) c') ℓ
            ((R.adjoinWire W).cutStart a.1.1 s) (j + 1)) →
          (∃ s, (R.adjoinWire W).spineNZ (adjoinWire_laws laws hWl) (Expr.comp (Bend.readAll t) c') ℓ'
            ((R.adjoinWire W).cutStart a'.1.1 s) (j + 1)) →
          trmBelow hL.hclose a (leftOfSel (wembSel W (R.pieceOfTable pieceAt))
            (Expr.comp (Bend.readAll t) c') ℓ j) = some k →
          trmBelow hL.hclose a' (leftOfSel (wembSel W (R.pieceOfTable pieceAt))
            (Expr.comp (Bend.readAll t) c') ℓ' j) = some k →
          V.capWindowPiecesOf (wembSel W (R.pieceOfTable pieceAt) (Bend.readAll t) ℓ.2.1)
              (Expr.comp (Bend.readAll t) c') ℓ j =
            V.capWindowPiecesOf (wembSel W (R.pieceOfTable pieceAt) (Bend.readAll t) ℓ'.2.1)
              (Expr.comp (Bend.readAll t) c') ℓ' j →
          (((qp a a' k).run ((j, ((Expr.comp (Bend.readAll t) c').tokens, Expr.encode code hr _ ℓ)),
              Expr.encode code hr _ ℓ') = true) ↔
            ∑ s, ∑ s', star (windowDensityC (S := V.pieceAlphabet) V.blockCoeff
                (V.windowPairSel (wembSel W (R.pieceOfTable pieceAt))
                  (fun e : AtomsBelow Wh c =>
                    V.inputIdxAt pa (V.marginalIdxAt proj pass b₀ (Wh.treeSpinorAt Ch (ρT e.1)) (T.atMask ι e.1)))
                  (fun e : AtomsBelow Wh c => V.inputCapIdxAt pa (T.capStoredIdx ι b₀ e.1)) (V.blockStepOf T ι) a k
                  (leftOfSel (wembSel W (R.pieceOfTable pieceAt)) (Expr.comp (Bend.readAll t) c') ℓ j)
                  (Expr.comp (Bend.readAll t) c') ℓ j) (capWindowPos _ ℓ j)
                (V.capWindowPiecesOf (wembSel W (R.pieceOfTable pieceAt) (Bend.readAll t) ℓ.2.1)
                  (Expr.comp (Bend.readAll t) c') ℓ j) s s') *
              windowDensityC (S := V.pieceAlphabet) V.blockCoeff
                (V.windowPairSel (wembSel W (R.pieceOfTable pieceAt))
                  (fun e : AtomsBelow Wh c =>
                    V.inputIdxAt pa (V.marginalIdxAt proj pass b₀ (Wh.treeSpinorAt Ch (ρT e.1)) (T.atMask ι e.1)))
                  (fun e : AtomsBelow Wh c => V.inputCapIdxAt pa (T.capStoredIdx ι b₀ e.1)) (V.blockStepOf T ι) a' k
                  (leftOfSel (wembSel W (R.pieceOfTable pieceAt)) (Expr.comp (Bend.readAll t) c') ℓ' j)
                  (Expr.comp (Bend.readAll t) c') ℓ' j) (capWindowPos _ ℓ' j)
                (V.capWindowPiecesOf (wembSel W (R.pieceOfTable pieceAt) (Bend.readAll t) ℓ.2.1)
                  (Expr.comp (Bend.readAll t) c') ℓ j) s s' ≠ 0) := by
  classical
  -- the laws at the atoms below `e₀`, as in `atomPrefixData_cut_frame`
  have hez := prod_atomsBelow_cut (Wh := Wh) laws hWl he₀c
  have hFa := below_cut_closed laws hWl hcS hcC hcR hcc
  have hTS := transportStateLaws_of hLe.hC hLe.hW hLe.snake hLe.hR hLe.hrb hLe.hri hLe.hra
  have hT8 := transportFacts_of hLe.hW hLe.hC hLe.hR hLe.hrb hLe.hri hLe.hra hLe.snake
  have hw3 := w3Facts_of hLe.hW hLe.hC hLe.hR hLe.hrb hLe.hri hLe.hra hLe.snake
  have hrf := readingFacts_of hLe.hW hLe.hC hLe.hR hLe.hrb hLe.hri hLe.hra hLe.snake c
    (fun e he => ⟨ρT e, hρT e he⟩)
  have hreach : ∀ (a : Fin V.pieces) (e : Wh.Atom), (R.adjoinWire W).prod e.1 e₀ = e.1 →
      ocut (R.adjoinWire W) e.1 (cutReaders (R.adjoinWire W) c V.reader a) ≠ 0 →
        Wh.reach (cutReaders (R.adjoinWire W) c V.reader) a e ≠ none :=
    fun a e _ h => reach_cutReaders_frame laws hWl hreachV hcS hcC hcc a e h
  have hfix : V.TreeCutFixed pa (cutReaders (R.adjoinWire W) c V.reader) c (WembDom W laws R.IsLetterCap) :=
    treeCutFixed_cutReaders_of_pass laws hWl R.IsLetterCap hcC hcR hcc pa hslot
  have hPQ : ∀ k, R.IsLetterCap k → (R.adjoinWire W).IsLetterCap (wembCoupon W k) :=
    fun _ hk => isLetterCap_wembCoupon W hk
  have hTS' : ∀ (e : Wh.Atom) (b : Fin T.count), T.member b = e → ∃ k, ∀ l, V.blockCoeff k l = T.coeff b l :=
    fun _ b _ => T.exists_blockCoeff_eq ι hcoeff b
  let ρe : ∀ i : AtomsBelow Wh e₀, Wh.AtomReading Ch.ty V.spin V.parity i.1 := fun i => ρT i.1
  let sel : ∀ {w : List (Fin (R.letters + 2))} (m : Expr (R.adjoinWire W).signature [] w),
      Expr.Labels (R.adjoinWire W).Perms (R.adjoinWire W).readerCount m → List (Fin V.pieces) :=
    fun m ℓ => wembSel W (R.pieceOfTable pieceAt) m ℓ
  let Ja : AtomsBelow Wh c → V.InputIdxFn := fun a =>
    V.inputIdxAt pa (V.marginalIdxAt proj pass b₀ (Wh.treeSpinorAt Ch (ρT a.1)) (T.atMask ι a.1))
  let Jca : AtomsBelow Wh c → V.InputIdxFn := fun a => V.inputCapIdxAt pa (T.capStoredIdx ι b₀ a.1)
  -- the member of an atom below `c`, with the diagram system of the generators of the blocks stored there
  let mem : ∀ k : AtomsBelow Wh c, PhaseComp (phaseAction V Ch c) := fun k =>
    atomMember V Ch c hL.hW hL.hsplit k.1 k.2 (ρT k.1) (hρT k.1 k.2)
  let dsys : ∀ k : AtomsBelow Wh c, (mem k).DiagramSystem := fun k =>
    genDiagramSystem V Ch c hL.hW hL.hsplit k.1 k.2 (ρT k.1) (hρT k.1 k.2) (T.genDataAt k.1)
      (T.genDataAt_laws k.1) (hfin k.1) (T.omega_gen_genDataAt hL.hW hρT k.1) (T.wval_genDataAt_mem k.1 (hTS' k.1))
  have hAk : ∀ (k : AtomsBelow Wh c) (b : Fin V.blockCount), T.atMask ι k.1 b = true →
      (mem k).DiagramBlock (dsys k) b := fun k b hb =>
    T.diagramBlock_of_atBlock hL.hW hL.hsplit k.1 k.2 k.2 hρT (hfin k.1) (hTS' k.1) b
      (T.atBlock_of_atMask ι hsites hcoeff b hb)
  -- the printers
  obtain ⟨lp, hlp⟩ := exists_leftPrinter_wemb W laws R.IsLetterCap code hr pieceAt
  obtain ⟨yp, hyp⟩ := V.exists_windowPosProgramAt pa b₀ code hr
  choose pp₀ hpp₀ using fun a : AtomsBelow Wh c => exists_pairPrinter_wire hWl (fun i : AtomsBelow Wh c => ρT i.1)
    R.IsLetterCap T ι b₀ pieceAt pa hpa hpb a
    (treeRowsPrinted_frame laws hWl hL hρT hA hlsupp hreachV hneu hcS hcC hcR hcc hcc pa (proj := proj)
      (pass := pass) a) code hr
  let IX := prodBitEncoding TKL (listBitEncoding (finBitEncoding d))
  let xP : Program (ℕ × (List ExprToken × List (Fin d))) (List ExprToken × List (Fin d)) (prodBitEncoding NB IX) IX :=
    projectSecond NB IX
  let nP : Program (ℕ × (List ExprToken × List (Fin d))) ℕ (prodBitEncoding NB IX) NB := projectFirst NB IX
  let rawP : AtomsBelow Wh c → Program (ℕ × (List ExprToken × List (Fin d)))
      (RawProductPair V.pieceAlphabet V.blockCount) (prodBitEncoding NB IX)
      (rawProductPairBits V.pieceAlphabet V.blockCount) := fun a =>
    (truncProgram V.pieceAlphabet V.blockCount).comp (((pp₀ a).comp xP).fanout nP)
  -- on the domain the selected word is the word of the table
  have hsel : ∀ {w : List (Fin (R.letters + 2))} {t : Expr (R.adjoinWire W).signature [] w}
      {c' : Expr (R.adjoinWire W).signature w []}, WembDom W laws R.IsLetterCap t c' →
      ∀ ℓ : Expr.Labels (R.adjoinWire W).Perms (R.adjoinWire W).readerCount (Expr.comp (Bend.readAll t) c'),
        sel (Bend.readAll t) ℓ.2.1 =
          treeSel (R.adjoinWire W).slotAct ((R.adjoinWire W).pieceOfTable pa) (Bend.readAll t) ℓ.2.1 :=
    fun hd ℓ => (treeSel_pieceOfTable_eq_wembSel W pa pieceAt hpa hd ℓ.2.1).symm
  have hlenU : ∀ {w : List (Fin (R.letters + 2))} (t : Expr (R.adjoinWire W).signature [] w)
      (c' : Expr (R.adjoinWire W).signature w []) (ht : Bend.IsFlatTreeState t) (hc : IsCapSystem c')
      (ℓ : Expr.Labels (R.adjoinWire W).Perms (R.adjoinWire W).readerCount (Expr.comp (Bend.readAll t) c')),
      (treeSel (R.adjoinWire W).slotAct ((R.adjoinWire W).pieceOfTable pa) (Bend.readAll t) ℓ.2.1).length =
        w.length := fun t c' ht hc ℓ =>
    V.pieceWordAt_length pa ⟨_, Bend.readAll t, c', Bend.readAll_flat ht, hc, ℓ.1, ℓ.2.1, ℓ.2.2⟩
  -- on the domain the selected pair is the truncated pair at the indices
  have hpre : ∀ {w : List (Fin (R.letters + 2))} (t : Expr (R.adjoinWire W).signature [] w)
      (c' : Expr (R.adjoinWire W).signature w []), WembDom W laws R.IsLetterCap t c' →
      ∀ (ht : Bend.IsFlatTreeState t) (hc : IsCapSystem c')
        (ℓ : Expr.Labels (R.adjoinWire W).Perms (R.adjoinWire W).readerCount (Expr.comp (Bend.readAll t) c'))
        (j : ℕ) (a : AtomsBelow Wh c),
        V.selPrefixRaw sel (Ja a) (Jca a) (Expr.comp (Bend.readAll t) c') ℓ j =
          truncPair (V.pairOfIdxAt pa (Ja a) (Jca a)
            ⟨w, Bend.readAll t, c', Bend.readAll_flat ht, hc, ℓ.1, ℓ.2.1, ℓ.2.2⟩) j := by
    intro w t c' hd ht hc ℓ j a
    rw [V.selPrefixRaw_comp sel _ _ ht hc ℓ j, hsel hd ℓ] <;> rfl
  have hpreP : ∀ {w : List (Fin (R.letters + 2))} (t : Expr (R.adjoinWire W).signature [] w)
      (c' : Expr (R.adjoinWire W).signature w []) (ht : Bend.IsFlatTreeState t) (hc : IsCapSystem c')
      (ℓ : Expr.Labels (R.adjoinWire W).Perms (R.adjoinWire W).readerCount (Expr.comp (Bend.readAll t) c'))
      (j : ℕ) (a : AtomsBelow Wh c),
      V.prefixRawAtP pa (Ja a) (Jca a) (Expr.comp (Bend.readAll t) c') ℓ j =
        truncPair (V.pairOfIdxAt pa (Ja a) (Jca a)
          ⟨w, Bend.readAll t, c', Bend.readAll_flat ht, hc, ℓ.1, ℓ.2.1, ℓ.2.2⟩) j := by
    intro w t c' ht hc ℓ j a
    rw [VerShared.prefixRawAtP, dite_eq_left (show Bend.IsFlatTreeState (Bend.readAll t) ∧ IsCapSystem c' from
      ⟨Bend.readAll_flat ht, hc⟩)]
  have hfst : ∀ {w : List (Fin (R.letters + 2))} (t : Expr (R.adjoinWire W).signature [] w)
      (c' : Expr (R.adjoinWire W).signature w []), WembDom W laws R.IsLetterCap t c' →
      ∀ (ℓ : Expr.Labels (R.adjoinWire W).Perms (R.adjoinWire W).readerCount (Expr.comp (Bend.readAll t) c'))
        (j : ℕ) (a k : AtomsBelow Wh c) (Lw : List (Fin V.pieces)),
        (V.windowPairSel sel Ja Jca (V.blockStepOf T ι) a k Lw (Expr.comp (Bend.readAll t) c') ℓ j).1 =
          treeSel (R.adjoinWire W).slotAct ((R.adjoinWire W).pieceOfTable pa) (Bend.readAll t) ℓ.2.1 := by
    intro w t c' hd ℓ j a k Lw
    obtain ⟨ht, hc, -, -⟩ := shapes_of_wembDom W laws hWl (Q := fun _ => True) (fun _ _ => trivial) hd
    unfold VerShared.windowPairSel transportRaw
    rw [hpre t c' hd ht hc ℓ j a] <;> rfl
  -- the pair printer
  have hrawP : ∀ {w : List (Fin (R.letters + 2))} (t : Expr (R.adjoinWire W).signature [] w)
      (c' : Expr (R.adjoinWire W).signature w []), WembDom W laws R.IsLetterCap t c' →
      ∀ (ℓ : Expr.Labels (R.adjoinWire W).Perms (R.adjoinWire W).readerCount (Expr.comp (Bend.readAll t) c'))
        (j : ℕ) (a : AtomsBelow Wh c),
        (rawP a).run (j, ((Expr.comp (Bend.readAll t) c').tokens, Expr.encode code hr _ ℓ)) =
          V.selPrefixRaw sel (Ja a) (Jca a) (Expr.comp (Bend.readAll t) c') ℓ j := by
    intro w t c' hd ℓ j a
    obtain ⟨ht, hc, -, -⟩ := shapes_of_wembDom W laws hWl (Q := fun _ => True) (fun _ _ => trivial) hd
    rw [hpre t c' hd ht hc ℓ j a]
    simp only [rawP, xP, nP, Program.comp_run, Program.fanout_run, projectFirst_run,
      truncProgram_run]
    show truncPair ((pp₀ a).run ((Expr.comp (Bend.readAll t) c').tokens, Expr.encode code hr _ ℓ)) j = _
    rw [hpp₀ a t c' hd ht hc ℓ]
  let pp : AtomsBelow Wh c → AtomsBelow Wh c → Program (ℕ × (List ExprToken × List (Fin d)))
      (RawProductPair V.pieceAlphabet V.blockCount) (prodBitEncoding NB IX)
      (rawProductPairBits V.pieceAlphabet V.blockCount) := fun a _ =>
    (V.transportRawProgram b₀ (V.blockStepOf T ι)).comp ((rawP a).fanout lp)
  have hpp : ∀ {w : List (Fin (R.letters + 2))} (t : Expr (R.adjoinWire W).signature [] w)
      (c' : Expr (R.adjoinWire W).signature w []), WembDom W laws R.IsLetterCap t c' →
      ∀ (ℓ : Expr.Labels (R.adjoinWire W).Perms (R.adjoinWire W).readerCount (Expr.comp (Bend.readAll t) c'))
        (j : ℕ) (a k : AtomsBelow Wh c),
        (pp a k).run (j, ((Expr.comp (Bend.readAll t) c').tokens, Expr.encode code hr _ ℓ)) =
          V.windowPairSel sel Ja Jca (V.blockStepOf T ι) a k
            (leftOfSel sel (Expr.comp (Bend.readAll t) c') ℓ j) (Expr.comp (Bend.readAll t) c') ℓ j := by
    intro w t c' hd ℓ j a k
    show ((V.transportRawProgram b₀ (V.blockStepOf T ι)).comp ((rawP a).fanout lp)).run _ = _
    rw [Program.comp_run, Program.fanout_run, hrawP t c' hd ℓ j a, hlp t c' hd ℓ j, V.transportRawProgram_run] <;>
      rfl
  -- the facts at one atom below `e₀` where the spine survives
  have side : ∀ {w : List (Fin (R.letters + 2))} (t : Expr (R.adjoinWire W).signature [] w)
      (c' : Expr (R.adjoinWire W).signature w []), WembDom W laws R.IsLetterCap t c' →
      ∀ (ℓ : Expr.Labels (R.adjoinWire W).Perms (R.adjoinWire W).readerCount (Expr.comp (Bend.readAll t) c'))
        (j : ℕ), (R.adjoinWire W).topLabel _ ℓ = 1 →
        (R.adjoinWire W).lastLab (Expr.comp (Bend.readAll t) c') ℓ (j + 1) = 1 → ∀ a k : AtomsBelow Wh c,
        (R.adjoinWire W).prod a.1.1 e₀ = a.1.1 →
        (∃ s, (R.adjoinWire W).spineNZ (adjoinWire_laws laws hWl) (Expr.comp (Bend.readAll t) c') ℓ
          ((R.adjoinWire W).cutStart a.1.1 s) (j + 1)) →
        trmBelow hL.hclose a (leftOfSel sel (Expr.comp (Bend.readAll t) c') ℓ j) = some k →
          (∀ {L' : ExactFieldPresentation} (coeff : Fin V.blockCount → List ℕ → L'.K)
            (ht : Bend.IsFlatTreeState t) (hc : IsCapSystem c'),
            OverlapValid (V.blockSpinors coeff) (V.pairOfIdxAt pa (Ja a) (Jca a)
              ⟨w, Bend.readAll t, c', Bend.readAll_flat ht, hc, ℓ.1, ℓ.2.1, ℓ.2.2⟩)) ∧
          ∀ β ∈ (V.windowPairSel sel Ja Jca (V.blockStepOf T ι) a k
              (leftOfSel sel (Expr.comp (Bend.readAll t) c') ℓ j) (Expr.comp (Bend.readAll t) c') ℓ j).2.1 ++
            (V.windowPairSel sel Ja Jca (V.blockStepOf T ι) a k
              (leftOfSel sel (Expr.comp (Bend.readAll t) c') ℓ j) (Expr.comp (Bend.readAll t) c') ℓ j).2.2,
            T.atMask ι k.1 β.1 = true := by
    intro w t c' hd ℓ j htop hl a k hae hspine hk
    obtain ⟨ht, hc, hnat, -⟩ := shapes_of_wembDom W laws hWl hPQ hd
    let i : AtomsBelow Wh e₀ := ⟨a.1, hae⟩
    obtain ⟨s, hs⟩ := hspine
    obtain ⟨htm, -⟩ := layersOne_of_spineNZ hc hnat (Bend.readAll t) ℓ j htop hl _ hs
    have h1 : ∃ s, (R.adjoinWire W).spineNZ (adjoinWire_laws laws hWl) (Expr.comp (Bend.readAll t) c') ℓ
        ((R.adjoinWire W).cutStart a.1.1 s) 1 :=
      ⟨s, spineNZ_one_of_succ (adjoinWire_laws laws hWl) (Bend.readAll t) c' ℓ _ j hs⟩
    have hlive := capLiveAt_wire hWl hLe R.IsLetterCap hreach hcC hez pieceAt pa hpa hpb hfix hPQ hp i t c' hd ℓ j
      htop hl h1 ⟨s, hs⟩
    refine ⟨fun coeff ht' hc' => ?_, fun β hβ => ?_⟩
    · have hv := overlapValid_wire (proj := proj) (pass := pass) hWl hLe ρe R.IsLetterCap T hρT hFa hez
        (fun _ _ _ => rfl) (fun _ => rfl) hA hTS
        ι hsites hcoeff hlsupp hT8 hreach hneu le_rfl b₀ hcC hez pieceAt pa hpa hpb hfix hPQ i t c' hd ℓ htm h1
        coeff
      rw [← capBlockListTwP_eq_mapIdx _ hc'] at hv
      exact hv
    · have e1 : (V.windowPairSel sel Ja Jca (V.blockStepOf T ι) a k
            (leftOfSel sel (Expr.comp (Bend.readAll t) c') ℓ j) (Expr.comp (Bend.readAll t) c') ℓ j).2.1 ++
          (V.windowPairSel sel Ja Jca (V.blockStepOf T ι) a k
            (leftOfSel sel (Expr.comp (Bend.readAll t) c') ℓ j) (Expr.comp (Bend.readAll t) c') ℓ j).2.2 =
          (V.blocksIdx (V.marginalIdxAt proj pass b₀ (Wh.treeSpinorAt Ch (ρT a.1)) (T.atMask ι a.1))
              (treeSel (R.adjoinWire W).slotAct ((R.adjoinWire W).pieceOfTable pa) (Bend.readAll t) ℓ.2.1)
              (Bend.readAll t) ℓ.2.1 ++
            ((capVertices c' ℓ.2.2 (List.range w.length)).take j).mapIdx fun i y =>
              (T.capStoredIdx ι b₀ a.1 (treeSel (R.adjoinWire W).slotAct ((R.adjoinWire W).pieceOfTable pa)
                (Bend.readAll t) ℓ.2.1) c' ℓ.2.2 i, y.positions)).map
            (Prod.map (blockPath (V.blockStepOf T ι) (leftOfSel sel (Expr.comp (Bend.readAll t) c') ℓ j)) id) := by
        unfold VerShared.windowPairSel transportRaw
        rw [hpre t c' hd ht hc ℓ j a, List.map_append]
        simp only [truncPair, VerShared.pairOfIdxAt]
        rw [capBlockListTwP_eq_mapIdx _ hc, mapIdx_take_comm] <;> rfl
      rw [e1] at hβ
      obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hβ
      have hm := blocksStored_wire (proj := proj) (pass := pass) hWl hLe ρe R.IsLetterCap T hρT hFa hez
        (fun _ _ _ => rfl) (fun _ => rfl) hA hTS
        ι hsites hcoeff hlsupp hT8 hw3 hrf hreach hneu le_rfl b₀ hcC hez pieceAt pa hpa hpb hfix hPQ i t c' hd ℓ j
        htm h1 hlive b hb
      obtain ⟨b₁, hb₁, hm₁⟩ := (T.atMask_eq_true_iff ι a.1 b.1).mp hm
      have hek : Wh.trm (cutReaders (R.adjoinWire W) c V.reader) a.1
          (leftOfSel sel (Expr.comp (Bend.readAll t) c') ℓ j) = some k.1 := trmBelow_some hL.hclose hk
      have hek' : Wh.trm (cutReaders (R.adjoinWire W) c V.reader) (T.member b₁)
          (leftOfSel sel (Expr.comp (Bend.readAll t) c') ℓ j) = some k.1 := by
        rw [hm₁]
        exact hek
      show T.atMask ι k.1
        (blockPath (V.blockStepOf T ι) (leftOfSel sel (Expr.comp (Bend.readAll t) c') ℓ j) b.1) = true
      rw [hb₁, V.blockPath_stored T ι hρT hA hLe.hW hLe.hrb hLe.hra hTS hLe.hT.neutral_inv hLe.hT.inv_transport
        hLe.hT.transport_inv hFa _ hm₁ hek]
      exact (T.atMask_eq_true_iff ι k.1 _).mpr ⟨_, rfl, T.pathInv_member hρT hA hLe.hW hLe.hrb hLe.hra hTS
        hLe.hT.neutral_inv hLe.hT.inv_transport hLe.hT.transport_inv _ hek' k.2⟩
  -- the kernel test at the members
  obtain ⟨qp, hqp⟩ := V.exists_qpProgramOn ha (trmBelow hL.hclose) mem dsys (fun k b => T.atMask ι k.1 b = true) hAk
    code hr (WembDom W laws R.IsLetterCap) (R.adjoinWire W).IsLetterCap (leftOfSel sel)
    (fun e ℓ j => V.capWindowPiecesOf (treePartSel sel e ℓ) e ℓ j)
    (V.windowPairSel sel Ja Jca (V.blockStepOf T ι))
    (fun a e ℓ j => (R.adjoinWire W).prod a.1.1 e₀ = a.1.1 ∧
      ∃ s, (R.adjoinWire W).spineNZ (adjoinWire_laws laws hWl) e ℓ ((R.adjoinWire W).cutStart a.1.1 s) (j + 1))
    pp yp (fun t c' hd _ _ _ _ ℓ j _ _ _ a k _ => hpp t c' hd ℓ j a k)
    (fun t c' _ ht hc _ _ ℓ j _ _ _ => hyp t c' ht hc ℓ j)
    (fun t c' hd ht hc _ _ ℓ ℓ' j _ htop htop' hl hl' a a' k hg hg' hk hk' hwin => by
      obtain ⟨hov, hbl⟩ := side t c' hd ℓ j htop hl a k hg.1 hg.2 hk
      obtain ⟨hov', hbl'⟩ := side t c' hd ℓ' j htop' hl' a' k hg'.1 hg'.2 hk'
      refine ⟨fun coeff => ?_, fun _ _ => trivial, fun _ _ => trivial, fun β hβ => ?_⟩
      · -- the words agree on the window
        have hw1 : ∀ (ℓ₀ : Expr.Labels (R.adjoinWire W).Perms (R.adjoinWire W).readerCount
            (Expr.comp (Bend.readAll t) c')) (a₀ : AtomsBelow Wh c),
            (V.prefixRawAtP pa (Ja a₀) (Jca a₀) (Expr.comp (Bend.readAll t) c') ℓ₀ j).1 =
              treeSel (R.adjoinWire W).slotAct ((R.adjoinWire W).pieceOfTable pa) (Bend.readAll t) ℓ₀.2.1 := by
          intro ℓ₀ a₀
          rw [hpreP t c' ht hc ℓ₀ j a₀] <;> rfl
        have hY := capWindowPos_lt (Bend.readAll t) hc ℓ j
        have hwin' := hwin
        change (capWindowPos (Expr.comp (Bend.readAll t) c') ℓ j).filterMap
            (fun p => (sel (Bend.readAll t) ℓ.2.1)[p]?) =
          (capWindowPos (Expr.comp (Bend.readAll t) c') ℓ' j).filterMap
            (fun p => (sel (Bend.readAll t) ℓ'.2.1)[p]?) at hwin'
        rw [VerificationData.capWindowPos_labels (Bend.readAll t) hc ℓ' ℓ j, hsel hd ℓ, hsel hd ℓ'] at hwin'
        have hK := V.kernelHyp_prefixRawAt_of_valid pa coeff (Bend.readAll_flat ht) hc ℓ ℓ' (hov coeff ht hc)
          (hov' coeff ht hc) (fun p hp => by
            rw [hw1 ℓ a, hw1 ℓ' a']
            exact (filterMap_getElem?_eq_iff _ (fun q hq => by rw [hlenU t c' ht hc ℓ]; exact hY q hq)
              (fun q hq => by rw [hlenU t c' ht hc ℓ']; exact hY q hq)).mp hwin' p hp)
        rw [hpreP t c' ht hc ℓ j a, hpreP t c' ht hc ℓ' j a'] at hK
        unfold VerShared.windowPairSel
        rw [hpre t c' hd ht hc ℓ j a, hpre t c' hd ht hc ℓ' j a']
        exact kernelHyp_transportRaw _ _ (V.blockSites_blockPath T ι hsites _) (V.blockSites_blockPath T ι hsites _) hK
      · simp only [List.mem_append] at hβ
        rcases hβ with ((hβ | hβ) | hβ) | hβ
        · exact hbl β (List.mem_append.mpr (Or.inl hβ))
        · exact hbl β (List.mem_append.mpr (Or.inr hβ))
        · exact hbl' β (List.mem_append.mpr (Or.inl hβ))
        · exact hbl' β (List.mem_append.mpr (Or.inr hβ)))
    (fun t c' hd ht hc _ _ ℓ j _ _ _ a k _ _ x => by
      have hY := capWindowPos_lt (Bend.readAll t) hc ℓ j
      revert x
      rw [hfst t c' hd ℓ j a k]
      intro x
      change ∃ s : WordIdx V.spin ((capWindowPos (Expr.comp (Bend.readAll t) c') ℓ j).filterMap
        fun p => (sel (Bend.readAll t) ℓ.2.1)[p]?),
          wordIdxNats s = (capWindowPos (Expr.comp (Bend.readAll t) c') ℓ j).map (Overlap.letterAt x)
      rw [hsel hd ℓ]
      exact exists_wordIdx_window _ x _ (fun q hq => by rw [hlenU t c' ht hc ℓ]; exact hY q hq))
  refine ⟨qp, fun t c' hd ℓ ℓ' j hj h1 h2 h3 h4 a a' k hae hae' hs hs' hk hk' hwin => ?_⟩
  obtain ⟨ht, hc, hnat, hQ⟩ := shapes_of_wembDom W laws hWl hPQ hd
  exact hqp t c' hd ht hc hnat hQ ℓ ℓ' j hj h1 h2 h3 h4 a a' k ⟨hae, hs⟩ ⟨hae', hs'⟩ hk hk' hwin

end Frame

end SymPlGH.Evaluation.Odd.Record
