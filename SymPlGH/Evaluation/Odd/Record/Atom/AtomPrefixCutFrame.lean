module

public import SymPlGH.Evaluation.Odd.Record.LetterAtoms
public import SymPlGH.Evaluation.Odd.Record.Cut.CutReadersLaws
public import SymPlGH.Evaluation.Odd.Record.TracePrint
public import SymPlGH.Evaluation.Odd.Record.Whole.WholePrefixLaws
public import SymPlGH.Evaluation.Odd.Record.Atom.AtomPrefixCut

/-!
# The data of the cap tests at the cut from the laws of the window and readings at the atoms below the cut

See Section 15.

`capWindowStatesAt_cut` and `atomPrefixData_cut` with their laws derived, for a table of stored blocks over the atoms
below the cut `c` with lawful readings there, stored with the parity of the datum: the atoms below `c` are closed under
the paths of the cut readers (`closedBelow_of_letterCentralOn`) and contain those below `c₀`; a lawful reading at every
atom below `c` gives such readings, extended by zero (`atomReadingBelow`); the transport, gap, reading and
state laws follow from the laws of the window (`transportFacts_of`, `w3Facts_of`, `readingFacts_of`,
`transportStateLaws_of`); a cut reader live at an atom reaches an atom when the readers do below `c`
(`reach_cutReaders_frame`); the bound of the table is the arity bound of the coupons, and the rows of the tree spinors
are printed from the printed traces (`treeRowsPrinted_of_traces`, `tracesPrinted_of`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured
open RecordDatum RecordDatum.WholeLifts

section Reading

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {W : R.WholeLifts laws} {p : ℕ}
  {ty : Fin p → W.T} {sp : Fin p → ℕ} {par : Fin p → ℕ → ZMod 2} {c : R.Reg → L.K}

end Reading

variable {L : ExactFieldPresentation} {R : RecordDatum L} {W : R.WireLetters} (laws : R.Laws) (hWl : W.Laws)
  {Wh : (R.adjoinWire W).WholeLifts (adjoinWire_laws laws hWl)}
  {V : VerShared (R.adjoinWire W) (adjoinWire_laws laws hWl)} {c : (R.adjoinWire W).Reg → L.K}
  {Ch : Wh.LocalCharts (cutReaders (R.adjoinWire W) c V.reader)}
  {c₀ : (R.adjoinWire W).Reg → L.K} (hL : WindowLawsFused Wh V Ch c₀)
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
  (hcc : (R.adjoinWire W).prod c c = c) (hc₀c : (R.adjoinWire W).prod c₀ c = c₀)
  (pieceAt : (a : Fin R.letters) → Option (Fin (R.readerCount a)) → Fin V.pieces)
  (pa : (b : Fin (R.letters + 2)) → Option (Fin ((R.adjoinWire W).readerCount b)) → Fin V.pieces)
  (hpa : ∀ b o, pa (wemb b) o = pieceAt b o) (hpb : ∀ b o, V.base (pieceAt b o) = wemb b)
  (hslot : ∀ a ∈ Set.range V.base, ∀ i, (V.slotOf (pa a (some i)) : ℕ) = i.val)
  {proj : (R.adjoinWire W).LetterProjections V.base} {pass : (R.adjoinWire W).Passages V.base}

include hcS hcC hcc hreachV in
/-- **A cut reader live at an atom reaches an atom**, from the readers below `c` (`reach_cutReaders_ne_none`). -/
theorem reach_cutReaders_frame :
    ∀ (a : Fin V.pieces) (e : Wh.Atom), ocut (R.adjoinWire W) e.1 (cutReaders (R.adjoinWire W) c V.reader a) ≠ 0 →
      Wh.reach (cutReaders (R.adjoinWire W) c V.reader) a e ≠ none :=
  reach_cutReaders_ne_none hcS (star_eq_of_centralIdem (adjoinWire_laws laws hWl) hcC hcc) hcc hreachV

include hcS hcC hcR hcc in
/-- **The atoms below `c` are closed under the paths of the readers cut by `c`**, `c` being a self-adjoint idempotent
scalar passing the readers, hence the cut readers (`trm_le_of_passes`). -/
theorem below_cut_closed :
    ∀ (L' : List (Fin V.pieces)) {k k' : Wh.Atom}, (R.adjoinWire W).prod k.1 c = k.1 →
      Wh.trm (cutReaders (R.adjoinWire W) c V.reader) k L' = some k' → (R.adjoinWire W).prod k'.1 c = k'.1 := by
  intro _ _ _ hk h
  have hpassC : ∀ a, ocut (R.adjoinWire W) c (cutReaders (R.adjoinWire W) c V.reader a) =
      rcut (adjoinWire_laws laws hWl) c (cutReaders (R.adjoinWire W) c V.reader a) := fun a => by
    show ocut (R.adjoinWire W) c (ocut (R.adjoinWire W) c (V.reader a)) =
      rcut (adjoinWire_laws laws hWl) c (ocut (R.adjoinWire W) c (V.reader a))
    rw [rcut_ocut (adjoinWire_laws laws hWl) hcC, ← hcR a, ocut_ocut (adjoinWire_laws laws hWl), hcc]
  exact trm_le_of_passes hcS (star_eq_of_centralIdem (adjoinWire_laws laws hWl) hcC hcc) hcc hpassC h hk

include hL hρT hA hlsupp hreachV hneu hcS hcC hcR hcc hc₀c in
/-- **The rows of the tree spinors are printed at every atom below `c₀`** (Lemmas 15.23 and 15.24), from the
printed traces. -/
theorem treeRowsPrinted_frame (e : AtomsBelow Wh c₀) :
    V.TreeRowsPrintedAt proj pass pa (Wh.treeSpinorAt Ch (ρT e.1)) :=
  treeRowsPrinted_of_traces hA hL.hW hL.hC hL.hR hL.hrb hL.hri hL.hra hL.snake hL.hb hlsupp
    (fun U _ _ hx hy => act_stateMul hL.hW hL.hC U hx hy)
    (transportPath_gap hL.hW hL.hrb hL.hri hL.hR hL.hra hL.snake hL.hC)
    (transportStateLaws_of hL.hC hL.hW hL.snake hL.hR hL.hrb hL.hri hL.hra) ρT
    (Fa := fun e => (R.adjoinWire W).prod e.1 c = e.1) hρT (below_cut_closed laws hWl hcS hcC hcR hcc) hneu
    (reach_cutReaders_frame laws hWl hreachV hcS hcC hcc) (prod_atomsBelow_cut laws hWl hc₀c e) rfl
    (tracesPrinted_of ((R.adjoinWire W).rdim_pos (adjoinWire_laws laws hWl)) hL.hW hL.hC hL.hR hL.hrb hL.hri hL.hra
      hL.snake (ρT e.1))

include hL hρT hA hsites hcoeff hlsupp hreachV hneu hcS hcC hcR hcc hc₀c hpa hpb hslot in
/-- **The window states at the atoms below `c₀`** (Section 15): `capWindowStatesAt_cut` at the
readings of the table, with the laws of the transport, the gaps, the readings and the states from the laws of the
window. -/
theorem capWindowStatesAt_cut_frame (hp : (R.adjoinWire W).PivotalBends') :
    ∀ a : AtomsBelow Wh c₀,
      V.CapWindowStatesAt
        (windowReadingFused Wh V Ch c₀ hL (fun i => ρT i.1)
          (fun i => hρT i.1 (prod_atomsBelow_cut laws hWl hc₀c i)))
        (leftOfSel (wembSel W (R.pieceOfTable pieceAt))) (wembSel W (R.pieceOfTable pieceAt))
        (WembDom W laws R.IsLetterCap)
        (V.windowPairSel (wembSel W (R.pieceOfTable pieceAt))
          (fun e => V.inputIdxAt pa (V.marginalIdxAt proj pass b₀ (Wh.treeSpinorAt Ch (ρT e.1)) (T.atMask ι e.1)))
          (fun e => V.inputCapIdxAt pa (T.capStoredIdx ι b₀ e.1)) (V.blockStepOf T ι)) (R.adjoinWire W).IsLetterCap a :=
  capWindowStatesAt_cut laws hWl hL (fun i => ρT i.1) (fun i => hρT i.1 (prod_atomsBelow_cut laws hWl hc₀c i)) T
    hρT (below_cut_closed laws hWl hcS hcC hcR hcc) (prod_atomsBelow_cut laws hWl hc₀c) (fun _ _ _ => rfl) hA
    (transportStateLaws_of hL.hC hL.hW hL.snake hL.hR hL.hrb hL.hri hL.hra) ι hsites hcoeff hlsupp
    (transportFacts_of hL.hW hL.hC hL.hR hL.hrb hL.hri hL.hra hL.snake)
    (w3Facts_of hL.hW hL.hC hL.hR hL.hrb hL.hri hL.hra hL.snake)
    (readingFacts_of hL.hW hL.hC hL.hR hL.hrb hL.hri hL.hra hL.snake c (fun e he => ⟨ρT e, hρT e he⟩))
    (fun a e _ h => reach_cutReaders_frame laws hWl hreachV hcS hcC hcc a e h) hneu le_rfl b₀ hcC hcR hcc hc₀c pieceAt
    pa hpa hpb hslot hp

/-- **The data of the prefix test at an atom below `c₀`** (Section 15):
`atomPrefixData_cut` at the readings of the table, with the laws derived as in `capWindowStatesAt_cut_frame` and the
rows of the tree spinors printed (`treeRowsPrinted_frame`); the readings of the generators of the stored blocks lie on
finitely many rays (`hfin`). -/
def atomPrefixData_cut_frame (hp : (R.adjoinWire W).PivotalBends')
    (hfin : ∀ (e : Wh.Atom) (U U' : List (Fin V.pieces)),
      (projectiveRay ℂ '' (cplx '' Set.range (Diag.phys (G := (T.genDataAt e).gens) e.1 (U := U) (V := U')))).Finite)
    {d : ℕ} (code : R.Perms ↪ Fin d) (hr : ∀ a, (R.adjoinWire W).readerCount a ≤ d) (i : AtomsBelow Wh c₀) :
    AtomPrefixData W laws hWl R.IsLetterCap Ch code hr pa i.1 c :=
  atomPrefixData_cut laws hWl hL (fun i => ρT i.1) (fun i => hρT i.1 (prod_atomsBelow_cut laws hWl hc₀c i)) T
    hρT (below_cut_closed laws hWl hcS hcC hcR hcc) (prod_atomsBelow_cut laws hWl hc₀c) (fun _ _ _ => rfl) hA
    (transportStateLaws_of hL.hC hL.hW hL.snake hL.hR hL.hrb hL.hri hL.hra) ι hsites hcoeff hlsupp
    (transportFacts_of hL.hW hL.hC hL.hR hL.hrb hL.hri hL.hra hL.snake)
    (w3Facts_of hL.hW hL.hC hL.hR hL.hrb hL.hri hL.hra hL.snake)
    (readingFacts_of hL.hW hL.hC hL.hR hL.hrb hL.hri hL.hra hL.snake c (fun e he => ⟨ρT e, hρT e he⟩))
    (fun a e _ h => reach_cutReaders_frame laws hWl hreachV hcS hcC hcc a e h) hneu le_rfl b₀ hcC hcR hcc hc₀c pieceAt
    pa hpa hpb hslot hp (fun e => treeRowsPrinted_frame laws hWl hL hρT hA hlsupp hreachV hneu hcS hcC hcR hcc hc₀c
    pa (proj := proj) (pass := pass) e)
    hfin (R.rdim_pos laws) code hr i

end SymPlGH.Evaluation.Odd.Record
