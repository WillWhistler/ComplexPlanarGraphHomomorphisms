module

public import SymPlGH.Evaluation.Odd.Record.Atom.AtomTreePrinter
public import SymPlGH.Evaluation.Odd.Record.Cap.CapStoredBlocks
public import SymPlGH.Evaluation.Odd.Record.Tree.TreeCutReaders
public import SymPlGH.Evaluation.Odd.Record.Cap.CapPrefixRoute
public import SymPlGH.Evaluation.Odd.Record.Tree.TreeZeroTestWire
public import SymPlGH.Evaluation.Odd.Record.Atom.AtomPhaseDataOf

/-!
# The data of the cap tests at the atoms below the cut, at the cut readers

See Section 15.

At the datum `R⁺ = R.adjoinWire W` with the wire adjoined, let `c` be a central idempotent passing the readers of
the pieces, the shared data with the readers of their pieces cut by `c`, a table of pieces at `R⁺` extending
a table of `R` whose pieces lie over the images of their letters, and `c₀` a cut below `c` (the cut `e = h c` of the
root). With a stored table of the blocks at the atoms, read by the readings of the atoms below `c₀`:

* `atomPrefixData_cut`: the data of the prefix test at every atom below `c₀`, the tree states being cut by `c`
  (`treeCutFixed_cutReaders_of_pass`): the tree blocks at the masked marginal indices and the cap blocks of the stored
  blocks of the transported normalized cap densities with their printers, the zero test of the tree state, the tree
  density (`treeDensity_wire`), the local tests and the chain of the caps (`capLiveAt_wire`, `capChainAt_wire`), the
  validity of the pair (`overlapValid_wire`) and the storage of its blocks (`blocksStored_wire`), the zero test being
  read at the member of the atom with the diagram system of the generators of the stored blocks there
  (`WholeLifts.genDiagramSystem`), whose blocks stored at the atom are diagram blocks
  (`StoredTable.diagramBlock_of_atBlock`);
* `capWindowStatesAt_cut`: the window states at every atom below `c₀` for the pair printed at the atom and transported
  along the left word by the automaton of the stored blocks (`capWindowStatesAt_wire_atom`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured
open RecordDatum RecordDatum.WholeLifts

/-- **The cut readers fix the tree states of the domain cut by `c`** (Lemma 15.24, the spanning vectors at the cut
readers), for a central idempotent `c` passing the readers: the readers of the pieces selected through a table with
its slot law fix the tree state (`VerShared.readerWord_termOf_readAll`), and so do the cut readers after the cut
(`ocomp_cutReaders_ocut_of_fix`). -/
theorem treeCutFixed_cutReaders_of_pass {L : ExactFieldPresentation} {R : RecordDatum L} {W : R.WireLetters}
    (laws : R.Laws) (hWl : W.Laws) (P : Fin R.signature.coupons → Prop)
    {V : VerShared (R.adjoinWire W) (adjoinWire_laws laws hWl)} {c : (R.adjoinWire W).Reg → L.K}
    (hcC : (R.adjoinWire W).IsCentral c)
    (hcR : ∀ a, ocut (R.adjoinWire W) c (V.reader a) = rcut (adjoinWire_laws laws hWl) c (V.reader a))
    (hcc : (R.adjoinWire W).prod c c = c)
    (pa : (b : Fin (R.letters + 2)) → Option (Fin ((R.adjoinWire W).readerCount b)) → Fin V.pieces)
    (hslot : ∀ a ∈ Set.range V.base, ∀ i, (V.slotOf (pa a (some i)) : ℕ) = i.val) :
    V.TreeCutFixed pa (cutReaders (R.adjoinWire W) c V.reader) c (WembDom W laws P) := by
  intro w t c' hd ℓ hU
  obtain ⟨ht, -, -, -⟩ := shapes_of_wembDom W laws hWl (Q := fun _ => True) (fun _ _ => trivial) hd
  have hfix₀ := V.readerWord_termOf_readAll pa hslot _ hU ht (Bend.readAll t) rfl ℓ.2.1 rfl
  rw [← ocut_ocast]
  exact ocomp_cutReaders_ocut_of_fix hcC hcc V.obimod_reader _ (fun b _ => hcR b)
    (leftLinear_ocast _ _ ((R.adjoinWire W).term_leftLinear (adjoinWire_laws laws hWl) _ _)) hfix₀

variable {L : ExactFieldPresentation} {R : RecordDatum L} {W : R.WireLetters} (laws : R.Laws) (hWl : W.Laws)
  {Wh : (R.adjoinWire W).WholeLifts (adjoinWire_laws laws hWl)}
  {V : VerShared (R.adjoinWire W) (adjoinWire_laws laws hWl)} {c : (R.adjoinWire W).Reg → L.K}
  {Ch : Wh.LocalCharts (cutReaders (R.adjoinWire W) c V.reader)}
  {c₀ : (R.adjoinWire W).Reg → L.K} (hL : WindowLawsFused Wh V Ch c₀)
  (ρ : ∀ i : AtomsBelow Wh c₀, Wh.AtomReading Ch.ty V.spin V.parity i.1) (hρ : ∀ i, (ρ i).Laws)
  {q : ℕ} {CL : RecordCodeLegs (R.adjoinWire W) (adjoinWire_laws laws hWl) q}
  {X : LegGens (R.adjoinWire W) q}
  {ρT : ∀ e : Wh.Atom, Wh.AtomReading Ch.ty V.spin V.parity e} {bound : ℕ}
  {Fm : Wh.Atom → Prop} (T : Wh.StoredTable CL X Ch V.spin (fun _ => V.parity) ρT bound Fm)
  (hρT : ∀ e, Fm e → (ρT e).Laws)
  (hFa : ∀ (L' : List (Fin V.pieces)) {k k' : Wh.Atom}, Fm k →
    Wh.trm (cutReaders (R.adjoinWire W) c V.reader) k L' = some k' → Fm k')
  (hFb : ∀ i : AtomsBelow Wh c₀, Fm i.1)
  (hρop : ∀ (i : AtomsBelow Wh c₀) (U : List (Fin V.pieces))
    (x : (R.adjoinWire W).OMap [] (Wh.wword (U.map Ch.ty))), (ρT i.1).op U x = (ρ i).op U x)
  (hA : Wh.CarriesActual CL X Ch) (hTS : Wh.TransportStateLaws Ch) (ι : Fin T.fitCount ≃ Fin V.blockCount)
  (hsites : ∀ b, V.blockSites (ι b) = T.fitSites b) (hcoeff : ∀ b, V.blockCoeff (ι b) = T.fitCoeff b)
  (hlsupp : ∀ (a : Fin V.pieces) (e : Wh.Atom), Wh.reach (cutReaders (R.adjoinWire W) c V.reader) a e ≠ none →
    (R.adjoinWire W).prod e.1 (Ch.leftSupp a) = e.1)
  (hT8 : TransportFacts Ch) (hw3 : W3Facts Ch) (hrf : ReadingFacts Ch c)
  (hreach : ∀ (a : Fin V.pieces) (e : Wh.Atom), (R.adjoinWire W).prod e.1 c₀ = e.1 →
    ocut (R.adjoinWire W) e.1 (cutReaders (R.adjoinWire W) c V.reader a) ≠ 0 →
      Wh.reach (cutReaders (R.adjoinWire W) c V.reader) a e ≠ none)
  (hneu : ∀ (M : List (Fin V.pieces)) (t' : Expr (R.adjoinWire W).signature [] (M.map V.base)),
    Bend.IsFlatTreeState t' → ∀ ℓ', Wh.NeutralMap (U := []) (Wh.bentTree Ch M t' ℓ'))
  (hB : couponArityBound (R.adjoinWire W).signature ≤ bound) (b₀ : Fin V.blockCount)
  (hcC : (R.adjoinWire W).IsCentral c)
  (hcR : ∀ a, ocut (R.adjoinWire W) c (V.reader a) = rcut (adjoinWire_laws laws hWl) c (V.reader a))
  (hcc : (R.adjoinWire W).prod c c = c) (hc₀c : (R.adjoinWire W).prod c₀ c = c₀)
  (pieceAt : (a : Fin R.letters) → Option (Fin (R.readerCount a)) → Fin V.pieces)
  (pa : (b : Fin (R.letters + 2)) → Option (Fin ((R.adjoinWire W).readerCount b)) → Fin V.pieces)
  (hpa : ∀ b o, pa (wemb b) o = pieceAt b o) (hpb : ∀ b o, V.base (pieceAt b o) = wemb b)
  (hslot : ∀ a ∈ Set.range V.base, ∀ i, (V.slotOf (pa a (some i)) : ℕ) = i.val)
  {proj : (R.adjoinWire W).LetterProjections V.base} {pass : (R.adjoinWire W).Passages V.base}

include hc₀c in
/-- **The atoms below `c₀` lie below `c`.** -/
theorem prod_atomsBelow_cut (e : AtomsBelow Wh c₀) : (R.adjoinWire W).prod e.1.1 c = e.1.1 :=
  calc (R.adjoinWire W).prod e.1.1 c
      = (R.adjoinWire W).prod ((R.adjoinWire W).prod e.1.1 c₀) c := by rw [e.2]
    _ = (R.adjoinWire W).prod e.1.1 ((R.adjoinWire W).prod c₀ c) :=
        (R.adjoinWire W).prod_assoc (adjoinWire_laws laws hWl) _ _ _
    _ = e.1.1 := by rw [hc₀c, e.2]

include hL hρ hρT hFa hFb hρop hA hTS hsites hcoeff hlsupp hT8 hw3 hrf hreach hneu hB hcC hcR hcc hc₀c hpa hpb hslot in
/-- **The window states at the atoms below the cut, at the cut readers** (Section 15):
`capWindowStatesAt_wire_atom` with the tree states cut by `c` (`treeCutFixed_cutReaders_of_pass`), for the letter caps
of `R⁺`. -/
theorem capWindowStatesAt_cut (hp : (R.adjoinWire W).PivotalBends') :
    ∀ a : AtomsBelow Wh c₀,
      V.CapWindowStatesAt (windowReadingFused Wh V Ch c₀ hL ρ hρ)
        (leftOfSel (wembSel W (R.pieceOfTable pieceAt))) (wembSel W (R.pieceOfTable pieceAt))
        (WembDom W laws R.IsLetterCap)
        (V.windowPairSel (wembSel W (R.pieceOfTable pieceAt))
          (fun e => V.inputIdxAt pa (V.marginalIdxAt proj pass b₀ (Wh.treeSpinorAt Ch (ρ e)) (T.atMask ι e.1)))
          (fun e => V.inputCapIdxAt pa (T.capStoredIdx ι b₀ e.1)) (V.blockStepOf T ι)) (R.adjoinWire W).IsLetterCap a :=
  capWindowStatesAt_wire_atom hWl hL ρ hρ pieceAt pa hpa hpb R.IsLetterCap _ (fun _ h => h) T hρT
    hFa hFb hρop (fun _ => rfl) hA hTS ι hsites hcoeff hp hlsupp hT8 hw3 hrf hreach hcC
    (star_eq_of_centralIdem (adjoinWire_laws laws hWl) hcC hcc) hcc (prod_atomsBelow_cut laws hWl hc₀c)
    (treeCutFixed_cutReaders_of_pass laws hWl R.IsLetterCap hcC hcR hcc pa hslot) hneu hB b₀

/-- **The data of the prefix test at an atom below the cut, at the cut readers** (Section 15):
`atomPrefixData_route` at the reading of the atom, with the tree blocks at the masked marginal indices of the
blocks stored at the atom, the cap blocks of the stored blocks of the transported normalized cap densities, and the
tree states cut by `c`; the rows of the tree spinors are printed (`hrows`), and the zero test is read at the member of
the atom with the diagram system of the generators of the stored blocks there, whose readings lie on finitely many rays
(`hfin`). -/
def atomPrefixData_cut (hp : (R.adjoinWire W).PivotalBends')
    (hrows : ∀ e : AtomsBelow Wh c₀, V.TreeRowsPrintedAt proj pass pa (Wh.treeSpinorAt Ch (ρ e)))
    (hfin : ∀ (e : Wh.Atom) (U U' : List (Fin V.pieces)),
      (projectiveRay ℂ '' (cplx '' Set.range (Diag.phys (G := (T.genDataAt e).gens) e.1 (U := U) (V := U')))).Finite)
    (hr0 : 0 < R.rdim) {d : ℕ} (code : R.Perms ↪ Fin d) (hr : ∀ a, (R.adjoinWire W).readerCount a ≤ d)
    (i : AtomsBelow Wh c₀) :
    AtomPrefixData W laws hWl R.IsLetterCap Ch code hr pa i.1 c :=
  have hPQ : ∀ k, R.IsLetterCap k → (R.adjoinWire W).IsLetterCap (wembCoupon W k) :=
    fun _ hk => isLetterCap_wembCoupon W hk
  have hzs := star_eq_of_centralIdem (adjoinWire_laws laws hWl) hcC hcc
  have hez := prod_atomsBelow_cut laws hWl hc₀c
  have hfix : V.TreeCutFixed pa (cutReaders (R.adjoinWire W) c V.reader) c (WembDom W laws R.IsLetterCap) :=
    treeCutFixed_cutReaders_of_pass laws hWl R.IsLetterCap hcC hcR hcc pa hslot
  have htr := exists_treePrinter_wire hWl ρ R.IsLetterCap T ι b₀ pieceAt pa hpa hpb i (hrows i) code hr
  have hcp := exists_capPrinter_wire hWl ρ R.IsLetterCap T ι b₀ pieceAt pa hpa hpb i (hrows i) code hr
  have htz := exists_treeZeroTest_wemb W laws hWl R.IsLetterCap i.1 hr0 code hr
  have hTS' : ∀ b, T.member b = i.1 → ∃ k, ∀ l, V.blockCoeff k l = T.coeff b l :=
    fun b _ => T.exists_blockCoeff_eq ι hcoeff b
  atomPrefixData_route W laws hWl R.IsLetterCap hL.hW code hr pa i.1 (ρ i) (hρ i)
    (fun t ℓ' => V.blocksIdx (V.marginalIdxAt proj pass b₀ (Wh.treeSpinorAt Ch (ρ i)) (T.atMask ι i.1))
      (treeSel (R.adjoinWire W).slotAct ((R.adjoinWire W).pieceOfTable pa) (Bend.readAll t) ℓ')
      (Bend.readAll t) ℓ')
    (fun t c' ℓ => T.capStoredIdx ι b₀ i.1
      (treeSel (R.adjoinWire W).slotAct ((R.adjoinWire W).pieceOfTable pa) (Bend.readAll t) ℓ.2.1) c' ℓ.2.2)
    (Classical.choose htr) (Classical.choose hcp) (Classical.choose_spec htr) (Classical.choose_spec hcp)
    (Classical.choose htz) (Classical.choose_spec htz)
    (treeDensity_wire hWl hL ρ hρ R.IsLetterCap T hρT hFa hFb hρop (fun _ => rfl) hA hTS ι hsites hcoeff hlsupp hT8
      hreach hneu hB b₀ hcC hez pieceAt pa hpa hpb hfix i)
    (fun t c' hd ℓ n htop hlast h1 hn => capLiveAt_wire hWl hL R.IsLetterCap hreach hcC hez pieceAt pa hpa hpb hfix
      hPQ hp i t c' hd ℓ n htop hlast h1 hn)
    (fun t c' hd ℓ n _ hlive => capChainAt_wire hWl hL ρ R.IsLetterCap T hρT hFa hFb hρop hA hTS ι hsites hcoeff
      hlsupp hT8 hw3 hrf hB b₀ pieceAt pa hpa hpb hPQ i t c' hd ℓ n hlive)
    (phaseAction V Ch c)
    (atomMember V Ch c hL.hW hL.hsplit i.1 (hez i) (ρT i.1) (hρT i.1 (hFb i)))
    (genDiagramSystem V Ch c hL.hW hL.hsplit i.1 (hez i) (ρT i.1) (hρT i.1 (hFb i)) (T.genDataAt i.1)
      (T.genDataAt_laws i.1) (hfin i.1) (T.omega_gen_genDataAt hL.hW hρT i.1) (T.wval_genDataAt_mem i.1 hTS'))
    (fun b => T.atMask ι i.1 b = true)
    (fun b hb => T.diagramBlock_of_atBlock hL.hW hL.hsplit i.1 (hez i) (hFb i) hρT (hfin i.1) hTS' b
      (T.atBlock_of_atMask ι hsites hcoeff b hb))
    (overlapValid_wire hWl hL ρ R.IsLetterCap T hρT hFa hFb hρop (fun _ => rfl) hA hTS ι hsites hcoeff hlsupp hT8
      hreach hneu hB b₀ hcC hez pieceAt pa hpa hpb hfix hPQ i)
    (fun _ _ _ _ _ _ _ _ _ => fun _ _ => trivial)
    (fun t c' hd ℓ n htm htree _ hlive => blocksStored_wire hWl hL ρ R.IsLetterCap T hρT hFa hFb hρop (fun _ => rfl) hA
      hTS ι hsites hcoeff hlsupp hT8 hw3 hrf hreach hneu hB b₀ hcC hez pieceAt pa hpa hpb hfix hPQ i t c' hd ℓ n htm
      htree hlive)
    hcC hzs hcc (hez i) (fun t c' hd ℓ hU => hfix t c' hd ℓ hU)

end SymPlGH.Evaluation.Odd.Record
