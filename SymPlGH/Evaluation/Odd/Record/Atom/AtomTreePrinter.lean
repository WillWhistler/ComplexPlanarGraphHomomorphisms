module

public import SymPlGH.Evaluation.Odd.Record.Atom.AtomPrefixWire
public import SymPlGH.Evaluation.Odd.Record.Tree.TreePrintRaw
public import SymPlGH.Evaluation.Odd.Record.BlockIndexPrintedOn
public import SymPlGH.Evaluation.Odd.Record.Cap.CapStoredSharedPrinter
public import SymPlGH.Evaluation.Odd.Record.WembSelBase
public import SymPlGH.Evaluation.Odd.Record.Cap.CapPrefixRoute

/-!
# The printer of the tree blocks at an atom and the local tests of the caps

Lemmas 15.23 and 15.24 (the block indices are printed).

The masked marginal indices of the vertices are printed with the indices of the caps: each row of test codes of a
vertex is masked by the blocks of the mask and its index read (`VerShared.idxPrintedOn_masked`). At an atom of the
wire extension, on the domain, the pair at these indices is printed (`exists_pairPrinter_wire`), and so are its tree
blocks and its cap blocks (`exists_treePrinter_wire`, `exists_capPrinter_wire`). The local tests
of the first caps pass at an atom where the spine survives, the depth being at most the number of caps
(`capLiveAt_wire`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured
open RecordDatum

namespace VerShared

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} (V : VerShared R laws)
  (pa : (a : Fin R.letters) → Option (Fin (R.readerCount a)) → Fin V.pieces)
  {proj : R.LetterProjections V.base} {pass : R.Passages V.base}

/-- **The masked marginal indices of the vertices and the indices of the caps are printed on a
domain** (Lemmas 15.23 and 15.24): on a domain of inputs whose word of pieces lies over their word,
the rows of the test codes of
the vertices and the indices of the caps being printed, every vertex gets the masked marginal index read from its row
masked by the mask (`idxPrintedOn_of_treeRows` with the mask). -/
theorem idxPrintedOn_masked (b₀ : Fin V.blockCount) (Fsp : V.TreeSpinorFn) (mask : Fin V.blockCount → Bool)
    (ht : V.TreeRowsPrintedAt proj pass pa Fsp) {D : ShapedInput R → Prop}
    (hD : ∀ x, D x → (V.pieceWordAt pa x).map V.base = x.word) {Jc : V.CapIndexFn} (hc : V.CapIdxPrintedOn pa D Jc) :
    V.IdxPrintedOn D (V.inputIdxAt pa (V.marginalIdxAt proj pass b₀ Fsp mask)) (V.inputCapIdxAt pa Jc) := by
  intro d code
  obtain ⟨tp, htp⟩ := ht code
  obtain ⟨cp, hcp⟩ := hc code
  refine ⟨(appendFramedList natBitEncoding).comp (((mapFramedList ((rowIdxProgram b₀.val).comp
      (maskRowProgram ((List.finRange V.blockCount).map mask)))).comp tp).fanout cp), fun hr x z hDx hdec => ?_⟩
  rw [Program.comp_run, Program.fanout_run, Program.comp_run, htp hr x z (hD x hDx) hdec, hcp hr x z hDx hdec,
    appendFramedList_run, mapFramedList_run]
  unfold VerShared.treeRows VerShared.idxNat
  rw [List.map_map]
  congr 1
  refine List.map_congr_left fun n _ => ?_
  simp only [Function.comp_apply, Program.comp_run, maskRowProgram_run, mapIdx_finRange_mask]
  exact rowIdxProgram_finRange b₀ _

end VerShared

open RecordDatum.WholeLifts

variable {L : ExactFieldPresentation} {F : RecordDatum L} {lawsF : F.Laws} {Wd : F.WireLetters} (hWd : Wd.Laws)
  {𝒲 : (F.adjoinWire Wd).WholeLifts (adjoinWire_laws lawsF hWd)}
  {V : VerShared (F.adjoinWire Wd) (adjoinWire_laws lawsF hWd)} {rd : (F.adjoinWire Wd).PieceReaders V.base}
  {Ch : 𝒲.LocalCharts rd}
  {c₀ : (F.adjoinWire Wd).Reg → L.K} (hL : WindowLawsFused 𝒲 V Ch c₀)
  (ρ : ∀ i : AtomsBelow 𝒲 c₀, 𝒲.AtomReading Ch.ty V.spin V.parity i.1)
  (P : Fin F.signature.coupons → Prop)
  {q : ℕ} {CL : RecordCodeLegs (F.adjoinWire Wd) (adjoinWire_laws lawsF hWd) q}
  {X : LegGens (F.adjoinWire Wd) q} {par : 𝒲.Atom → Fin V.pieces → ℕ → ZMod 2}
  {ρT : ∀ e : 𝒲.Atom, 𝒲.AtomReading Ch.ty V.spin (par e) e} {bound : ℕ}
  {Fm : 𝒲.Atom → Prop} (T : 𝒲.StoredTable CL X Ch V.spin par ρT bound Fm) (ι : Fin T.fitCount ≃ Fin V.blockCount)
  (hreach : ∀ (a : Fin V.pieces) (e : 𝒲.Atom), (F.adjoinWire Wd).prod e.1 c₀ = e.1 →
    ocut (F.adjoinWire Wd) e.1 (rd a) ≠ 0 → 𝒲.reach rd a e ≠ none)
  (b₀ : Fin V.blockCount) {z : (F.adjoinWire Wd).Reg → L.K} (hzC : (F.adjoinWire Wd).IsCentral z)
  (hez : ∀ e : AtomsBelow 𝒲 c₀, (F.adjoinWire Wd).prod e.1.1 z = e.1.1)
  (pieceAt : (a : Fin F.letters) → Option (Fin (F.readerCount a)) → Fin V.pieces)
  (pa : (b : Fin (F.letters + 2)) → Option (Fin ((F.adjoinWire Wd).readerCount b)) → Fin V.pieces)
  (hpa : ∀ b o, pa (wemb b) o = pieceAt b o) (hpb : ∀ b o, V.base (pieceAt b o) = wemb b)
  {proj : (F.adjoinWire Wd).LetterProjections V.base} {pass : (F.adjoinWire Wd).Passages V.base}
  (hfix : V.TreeCutFixed pa rd z (WembDom Wd lawsF P))

/-- **The shaped input of an input of the domain**, with its labels coded by a list of codes. -/
theorem exists_codes_wire {w : List (Fin (F.letters + 2))} {t : Expr (F.adjoinWire Wd).signature [] w}
    {c : Expr (F.adjoinWire Wd).signature w []} (ht : Bend.IsFlatTreeState t) (hc : IsCapSystem c) {d : ℕ}
    (code : F.Perms ↪ Fin d) (hr : ∀ a, (F.adjoinWire Wd).readerCount a ≤ d)
    (ℓ : Expr.Labels (F.adjoinWire Wd).Perms (F.adjoinWire Wd).readerCount (Expr.comp (Bend.readAll t) c)) :
    ∃ z : Fin (Expr.arity (⟨w, Bend.readAll t, c, Bend.readAll_flat ht, hc, ℓ.1, ℓ.2.1, ℓ.2.2⟩ :
        ShapedInput (F.adjoinWire Wd)).expr) → Fin d,
      List.ofFn z = Expr.encode code hr _ ℓ ∧
        Expr.decode code (⟨w, Bend.readAll t, c, Bend.readAll_flat ht, hc, ℓ.1, ℓ.2.1, ℓ.2.2⟩ :
          ShapedInput (F.adjoinWire Wd)).expr (List.ofFn z) =
            some ((⟨w, Bend.readAll t, c, Bend.readAll_flat ht, hc, ℓ.1, ℓ.2.1, ℓ.2.2⟩ :
              ShapedInput (F.adjoinWire Wd)).labels, []) := by
  have hlen : (Expr.encode code hr (Expr.comp (Bend.readAll t) c) ℓ).length =
      Expr.arity (⟨w, Bend.readAll t, c, Bend.readAll_flat ht, hc, ℓ.1, ℓ.2.1, ℓ.2.2⟩ :
        ShapedInput (F.adjoinWire Wd)).expr :=
    Expr.length_encode code hr _ ℓ
  let z : Fin (Expr.arity (⟨w, Bend.readAll t, c, Bend.readAll_flat ht, hc, ℓ.1, ℓ.2.1, ℓ.2.2⟩ :
      ShapedInput (F.adjoinWire Wd)).expr) → Fin d :=
    fun i => (Expr.encode code hr (Expr.comp (Bend.readAll t) c) ℓ)[i.val]'(by rw [hlen]; exact i.isLt)
  have hz : List.ofFn z = Expr.encode code hr (Expr.comp (Bend.readAll t) c) ℓ :=
    List.ext_getElem (by rw [List.length_ofFn, hlen]) fun n h1 h2 => by simp [z]
  refine ⟨z, hz, ?_⟩
  rw [hz]
  show Expr.decode code (Expr.comp (Bend.readAll t) c) _ = some (ℓ, [])
  simpa using Expr.decode_encode code hr (Expr.comp (Bend.readAll t) c) ℓ []

include hpa hpb in
/-- **The pair at an atom of the wire extension is printed on the domain** (Lemmas 15.23 and 15.24): the word
of pieces of the table `pa`, the tree blocks at the masked marginal indices of the blocks stored at the atom and the
cap blocks of the stored blocks of the transported cap densities (`VerShared.idxPrintedOn_masked`,
`StoredTable.capIdxPrintedOn`, `VerShared.exists_pairProgramIdxAtOn`). -/
theorem exists_pairPrinter_wire (e : AtomsBelow 𝒲 c₀) (ht : V.TreeRowsPrintedAt proj pass pa (𝒲.treeSpinorAt Ch (ρ e)))
    {d : ℕ} (code : F.Perms ↪ Fin d) (hr : ∀ a, (F.adjoinWire Wd).readerCount a ≤ d) :
    ∃ pp : Program (List ExprToken × List (Fin d)) (Overlap.RawProductPair V.pieceAlphabet V.blockCount)
        (prodBitEncoding tokensBits (listBitEncoding (finBitEncoding d)))
        (Overlap.rawProductPairBits V.pieceAlphabet V.blockCount),
      ∀ {w : List (Fin (F.letters + 2))} (t : Expr (F.adjoinWire Wd).signature [] w)
        (c : Expr (F.adjoinWire Wd).signature w []), WembDom Wd lawsF P t c →
        ∀ (ht' : Bend.IsFlatTreeState t) (hc : IsCapSystem c)
          (ℓ : Expr.Labels (F.adjoinWire Wd).Perms (F.adjoinWire Wd).readerCount (Expr.comp (Bend.readAll t) c)),
          pp.run ((Expr.comp (Bend.readAll t) c).tokens, Expr.encode code hr _ ℓ) =
            V.pairOfIdxAt pa (V.inputIdxAt pa (V.marginalIdxAt proj pass b₀ (𝒲.treeSpinorAt Ch (ρ e))
              (T.atMask ι e.1))) (V.inputCapIdxAt pa (T.capStoredIdx ι b₀ e.1))
              ⟨w, Bend.readAll t, c, Bend.readAll_flat ht', hc, ℓ.1, ℓ.2.1, ℓ.2.2⟩ := by
  obtain ⟨pp, hpp⟩ := V.exists_pairProgramIdxAtOn pa
    (V.idxPrintedOn_masked pa b₀ (𝒲.treeSpinorAt Ch (ρ e)) (T.atMask ι e.1) ht
      (D := fun x => (V.pieceWordAt pa x).map V.base = x.word) (fun _ h => h)
      (T.capIdxPrintedOn ι b₀ e.1 pa _)) code
  refine ⟨pp, fun {w} t c hd ht' hc ℓ => ?_⟩
  obtain ⟨z, hz, hdec⟩ := exists_codes_wire ht' hc code hr ℓ
  have h := hpp hr _ z (treeSel_pieceOfTable_map_of_wembDom Wd pa pieceAt hpa hpb hd ℓ.2.1) hdec
  rw [hz] at h
  exact h

include hpa hpb in
/-- **The printer of the tree blocks at an atom of the wire extension** (Lemmas 15.23 and 15.24): on the
domain, from the token word and the codes of the labels, the tree blocks at the masked marginal indices of the blocks
stored at the atom, with their groups (the tree part of `exists_pairPrinter_wire`). -/
theorem exists_treePrinter_wire (e : AtomsBelow 𝒲 c₀)
    (ht : V.TreeRowsPrintedAt proj pass pa (𝒲.treeSpinorAt Ch (ρ e))) {d : ℕ} (code : F.Perms ↪ Fin d)
    (hr : ∀ a, (F.adjoinWire Wd).readerCount a ≤ d) :
    ∃ trProgram : Program (List ExprToken × List (Fin d)) (List (Fin V.blockCount × List ℕ))
        (prodBitEncoding tokensBits (listBitEncoding (finBitEncoding d))) (listBitEncoding (blockBits V.blockCount)),
      ∀ {w : List (Fin (F.letters + 2))} (t : Expr (F.adjoinWire Wd).signature [] w)
        (c : Expr (F.adjoinWire Wd).signature w []), WembDom Wd lawsF P t c →
        ∀ ℓ : Expr.Labels (F.adjoinWire Wd).Perms (F.adjoinWire Wd).readerCount (Expr.comp (Bend.readAll t) c),
          trProgram.run ((Expr.comp (Bend.readAll t) c).tokens, Expr.encode code hr _ ℓ) =
            V.blocksIdx (V.marginalIdxAt proj pass b₀ (𝒲.treeSpinorAt Ch (ρ e)) (T.atMask ι e.1))
              (treeSel (F.adjoinWire Wd).slotAct ((F.adjoinWire Wd).pieceOfTable pa) (Bend.readAll t) ℓ.2.1)
              (Bend.readAll t) ℓ.2.1 := by
  obtain ⟨pp, hpp⟩ := exists_pairPrinter_wire hWd ρ P T ι b₀ pieceAt pa hpa hpb e ht code hr
  refine ⟨(projectFirst _ _).comp ((projectSecond _ _).comp pp), fun {w} t c hd ℓ => ?_⟩
  obtain ⟨ht', hc, -, -⟩ := shapes_of_wembDom Wd lawsF hWd (Q := fun _ => True) (fun _ _ => trivial) hd
  show (pp.run ((Expr.comp (Bend.readAll t) c).tokens, Expr.encode code hr _ ℓ)).2.1 = _
  rw [hpp t c hd ht' hc ℓ]
  rfl

include hpa hpb in
/-- **The printer of the cap blocks at an atom of the wire extension** (Lemmas 15.23 and 15.24): on the
domain, from the token word and the codes of the labels, the blocks of the caps at the atom with their positions (the
cap part of `exists_pairPrinter_wire`). -/
theorem exists_capPrinter_wire (e : AtomsBelow 𝒲 c₀)
    (ht : V.TreeRowsPrintedAt proj pass pa (𝒲.treeSpinorAt Ch (ρ e))) {d : ℕ} (code : F.Perms ↪ Fin d)
    (hr : ∀ a, (F.adjoinWire Wd).readerCount a ≤ d) :
    ∃ cpP : Program (List ExprToken × List (Fin d)) (List (Fin V.blockCount × List ℕ))
        (prodBitEncoding tokensBits (listBitEncoding (finBitEncoding d))) (listBitEncoding (blockBits V.blockCount)),
      ∀ {w : List (Fin (F.letters + 2))} (t : Expr (F.adjoinWire Wd).signature [] w)
        (c : Expr (F.adjoinWire Wd).signature w []), WembDom Wd lawsF P t c →
        ∀ ℓ : Expr.Labels (F.adjoinWire Wd).Perms (F.adjoinWire Wd).readerCount (Expr.comp (Bend.readAll t) c),
          cpP.run ((Expr.comp (Bend.readAll t) c).tokens, Expr.encode code hr _ ℓ) =
            (capVertices c ℓ.2.2 (List.range w.length)).mapIdx fun i y =>
              (T.capStoredIdx ι b₀ e.1 (treeSel (F.adjoinWire Wd).slotAct ((F.adjoinWire Wd).pieceOfTable pa)
                (Bend.readAll t) ℓ.2.1) c ℓ.2.2 i, y.positions) := by
  obtain ⟨pp, hpp⟩ := exists_pairPrinter_wire hWd ρ P T ι b₀ pieceAt pa hpa hpb e ht code hr
  refine ⟨(projectSecond _ _).comp ((projectSecond _ _).comp pp), fun {w} t c hd ℓ => ?_⟩
  obtain ⟨ht', hc, -, -⟩ := shapes_of_wembDom Wd lawsF hWd (Q := fun _ => True) (fun _ _ => trivial) hd
  show (pp.run ((Expr.comp (Bend.readAll t) c).tokens, Expr.encode code hr _ ℓ)).2.2 = _
  rw [hpp t c hd ht' hc ℓ]
  show capBlockListTwP _ c ℓ.2.2 = _
  unfold capBlockListTwP
  rw [← capVerticesTw_fst hc ℓ.2.2 (List.range _) (List.replicate _ 1), mapIdx_map_fst]

include hL hreach hzC hez hpa hpb hfix in
/-- **The local tests of the first caps pass at an atom of the wire extension where the spine survives**
(Section 15): on the domain, at labels with the root `1` and the last label `1`, when the state of the spine at depth
`n + 1` survives at a column of `L_e`, the first `n` caps pass their local tests at `e` (`capLiveAt_of_spineNZ`, the
depth being at most the number of caps); the state after the first layer surviving there is not needed. -/
theorem capLiveAt_wire (hPQ : ∀ k, P k → (F.adjoinWire Wd).IsLetterCap (wembCoupon Wd k))
    (hp : (F.adjoinWire Wd).PivotalBends') (e : AtomsBelow 𝒲 c₀) :
    ∀ {w : List (Fin (F.letters + 2))} (t : Expr (F.adjoinWire Wd).signature [] w)
      (c : Expr (F.adjoinWire Wd).signature w []), WembDom Wd lawsF P t c →
      ∀ (ℓ : Expr.Labels (F.adjoinWire Wd).Perms (F.adjoinWire Wd).readerCount (Expr.comp (Bend.readAll t) c))
        (n : ℕ), (F.adjoinWire Wd).topLabel _ ℓ = 1 →
        (F.adjoinWire Wd).lastLab (Expr.comp (Bend.readAll t) c) ℓ (n + 1) = 1 →
        (∃ s, (F.adjoinWire Wd).spineNZ (adjoinWire_laws lawsF hWd) (Expr.comp (Bend.readAll t) c) ℓ
          ((F.adjoinWire Wd).cutStart e.1.1 s) 1) →
        (∃ s, (F.adjoinWire Wd).spineNZ (adjoinWire_laws lawsF hWd) (Expr.comp (Bend.readAll t) c) ℓ
          ((F.adjoinWire Wd).cutStart e.1.1 s) (n + 1)) →
        CapLiveAt rd e.1 c ℓ.2.2
          (treeSel (F.adjoinWire Wd).slotAct ((F.adjoinWire Wd).pieceOfTable pa) (Bend.readAll t) ℓ.2.1) n := by
  intro w t c hd ℓ n htop hlast _ hnz
  obtain ⟨-, -, hnat, hcapU⟩ := shapes_of_wembDom Wd lawsF hWd hPQ hd
  have hU₀ := treeSel_pieceOfTable_map_of_wembDom Wd pa pieceAt hpa hpb hd ℓ.2.1
  have hn : n ≤ (F.adjoinWire Wd).capCount c := by
    obtain ⟨s, hs⟩ := hnz
    have h := le_capCount_of_spineNZ (Expr.comp (Bend.readAll t) c) ℓ _ (n + 1) hs
    have h' : n + 1 ≤ (F.adjoinWire Wd).capCount c + 1 := h
    omega
  exact capLiveAt_of_spineNZ hL.hW hL.hR hL.hrb hL.hri hL.hra hp hL.hsplit hL.hclose hreach
    e.2 hzC (hez e) hcapU hnat ℓ n hn htop hlast hU₀ (hfix t c hd ℓ hU₀) hnz

end SymPlGH.Evaluation.Odd.Record
