module

public import SymPlGH.Evaluation.Odd.Record.Cap.CapFrameParts
public import SymPlGH.Evaluation.Odd.Record.Cap.CapFramePairing

/-!
# The tests of the cap tests at `R⁺` from a table of stored blocks

See Section 15.

At the base data of the cap tests at `R⁺` (`CapFrameBase`), take lawful readings at the atoms below `c` and a table of
stored blocks over them, the bound being the arity bound of the coupons, carrying the actual diagrams, with the blocks
of the shared data numbered by the fitted table. When the readers reach an atom from every atom below `c` at which they
are live, the bent trees of the charts are neutral, the table of pieces reads the slots of the letters of the pieces,
and the readings of the generators of the stored blocks lie on finitely many rays, the tests of the cap tests follow
(`CapFrameTests.ofTable`):

* the readings are those of the table at the atoms below `c`;
* the data of the prefix test at an atom below `e = h c` are those at the atom below `c` (`atomPrefixData_cut_frame`);
* the window states at the atoms below `c` are those of the pairs printed at the atoms and transported along the left
  words (`capWindowStatesAt_cut_frame`);
* the programs of the pairings are those of `exists_capFramePairing` at `e₀ = c`, the kernel test at an atom being
  read at its member with the diagram system of the generators of the blocks stored there.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix SymPlGH.TwoSorted SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Summation SymPlGH.Decision.Spaces
open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Problem.CaiChen SymPlGH.Record
open SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.CopyPartition SymPlGH.Evaluation.Odd.Codes
open PlanarCounting.Statement (ExactFieldPresentation)
open RecordDatum RecordDatum.WholeLifts

section Assembly

variable {p : ℕ} {P : Presentation p p} {Rp : ResiduePalette P} {D : FramedProductData P Rp} {period : ℕ}

/-- **The cut `e = h c` lies below `c`.** -/
theorem CapFrameBasePass.prod_rootCut {I : OddRecordInputs D period} {W : I.datum.WireLetters} {hWl : W.Laws}
    (B : CapFrameBasePass I W hWl) : (I.datum.adjoinWire W).prod (rootCut I B.c) B.c = rootCut I B.c := by
  show I.datum.prod (I.datum.prod I.datum.root B.c) B.c = I.datum.prod I.datum.root B.c
  rw [I.datum.prod_assoc I.laws, B.hcc]

/-- **The tests of the cap tests at `R⁺` from a table of stored blocks** (Section 15): the
readings of the table below `c`, the data of the prefix tests at the atoms below `e = h c` read at the atoms below
`c` (`atomPrefixData_cut_frame`), the window states of the transported printed pairs
(`capWindowStatesAt_cut_frame`) and the programs of their pairings (`exists_capFramePairing` at `e₀ = c`), the
kernel tests being read at the members of the atoms with the diagram systems of the generators of the blocks stored
there, whose readings lie on finitely many rays (`hfin`). -/
def CapFrameTestsPass.ofTable {I : OddRecordInputs D period} {W : I.datum.WireLetters} {hWl : W.Laws}
    (B : CapFrameBasePass I W hWl) (hs : I.datum.Snake) (hb : I.datum.StandardBends)
    (hp : (I.datum.adjoinWire W).PivotalBends')
    {ρT : ∀ e : B.Wh.Atom, B.Wh.AtomReading B.Ch.ty B.V.spin B.V.parity e}
    (hρT : ∀ e : B.Wh.Atom, (I.datum.adjoinWire W).prod e.1 B.c = e.1 → (ρT e).Laws)
    {q : ℕ} {CL : RecordCodeLegs (I.datum.adjoinWire W) (adjoinWire_laws I.laws hWl) q}
    {X : LegGens (I.datum.adjoinWire W) q}
    (T : B.Wh.StoredTable CL X B.Ch B.V.spin (fun _ => B.V.parity) ρT
      (couponArityBound (I.datum.adjoinWire W).signature) (fun e => (I.datum.adjoinWire W).prod e.1 B.c = e.1))
    (hA : B.Wh.CarriesActual CL X B.Ch) (ι : Fin T.fitCount ≃ Fin B.V.blockCount)
    (hsites : ∀ b, B.V.blockSites (ι b) = T.fitSites b) (hcoeff : ∀ b, B.V.blockCoeff (ι b) = T.fitCoeff b)
    (hreachV : ∀ (a : Fin B.V.pieces) (e : B.Wh.Atom), (I.datum.adjoinWire W).prod e.1 B.c = e.1 →
      ocut (I.datum.adjoinWire W) e.1 (B.V.reader a) ≠ 0 → B.Wh.reach B.V.reader a e ≠ none)
    (hneu : ∀ (M : List (Fin B.V.pieces)) (t' : Expr (I.datum.adjoinWire W).signature [] (M.map B.V.base)),
      Bend.IsFlatTreeState t' → ∀ ℓ', B.Wh.NeutralMap (U := []) (B.Wh.bentTree B.Ch M t' ℓ'))
    (b₀ : Fin B.V.blockCount)
    (hslot : ∀ a ∈ Set.range B.V.base, ∀ i, (B.V.slotOf (B.pa a (some i)) : ℕ) = i.val)
    (proj : (I.datum.adjoinWire W).LetterProjections B.V.base) (pass : (I.datum.adjoinWire W).Passages B.V.base)
    (hfin : ∀ (e : B.Wh.Atom) (U U' : List (Fin B.V.pieces)),
      (projectiveRay ℂ '' (cplx '' Set.range (Diag.phys (G := (T.genDataAt e).gens) e.1 (U := U) (V := U')))).Finite) :
    CapFrameTestsPass B hs hb :=
  let P := exists_capFramePairing I.laws hWl (B.hL hs hb) (B.hL hs hb) hρT T hA ι hsites hcoeff (B.hlsupp hs)
    hreachV hneu b₀ B.hcS B.hcC B.hc_rd B.hcc B.hcc B.pieceAt B.pa B.hpa B.hpb hslot (proj := proj) (pass := pass)
    B.ha hp hfin I.code B.hr
  { ρ := fun i => ρT i.1
    hρ := fun i => hρT i.1 i.2
    data := fun i => atomPrefixData_cut_frame I.laws hWl (B.hL hs hb) hρT T hA ι hsites hcoeff (B.hlsupp hs)
      hreachV hneu b₀ B.hcS B.hcC B.hc_rd B.hcc B.hcc B.pieceAt B.pa B.hpa B.hpb hslot (proj := proj) (pass := pass) hp
      hfin I.code B.hr ⟨i.1, prod_atomsBelow_cut I.laws hWl B.prod_rootCut i⟩
    pairAt := B.V.windowPairSel (wembSel W (I.datum.pieceOfTable B.pieceAt))
      (fun e : AtomsBelow B.Wh B.c => B.V.inputIdxAt B.pa
        (B.V.marginalIdxAt proj pass b₀ (B.Wh.treeSpinorAt B.Ch (ρT e.1)) (T.atMask ι e.1)))
      (fun e : AtomsBelow B.Wh B.c => B.V.inputCapIdxAt B.pa (T.capStoredIdx ι b₀ e.1)) (B.V.blockStepOf T ι)
    hst := capWindowStatesAt_cut_frame I.laws hWl (B.hL hs hb) hρT T hA ι hsites hcoeff (B.hlsupp hs) hreachV
      hneu b₀ B.hcS B.hcC B.hc_rd B.hcc B.hcc B.pieceAt B.pa B.hpa B.hpb hslot (proj := proj) (pass := pass) hp
    qp := P.choose
    hqp := fun t c' hd ℓ ℓ' j hj h1 h2 h3 h4 a a' k _ _ hs₁ hs₂ hk hk' hw =>
      P.choose_spec t c' hd ℓ ℓ' j hj h1 h2 h3 h4 a a' k a.2 a'.2 hs₁ hs₂ hk hk' hw }

/-- **The tests of the cap tests at the base data of an atom from a table of stored blocks**
(`CapFrameTestsPass.ofTable` at `CapFrameBase.toPass`). -/
def CapFrameTests.ofTable {I : OddRecordInputs D period} {W : I.datum.WireLetters} {hWl : W.Laws}
    (B : CapFrameBase I W hWl) (hs : I.datum.Snake) (hb : I.datum.StandardBends)
    (hp : (I.datum.adjoinWire W).PivotalBends')
    {ρT : ∀ e : B.Wh.Atom, B.Wh.AtomReading B.Ch.ty B.V.spin B.V.parity e}
    (hρT : ∀ e : B.Wh.Atom, (I.datum.adjoinWire W).prod e.1 B.c = e.1 → (ρT e).Laws)
    {q : ℕ} {CL : RecordCodeLegs (I.datum.adjoinWire W) (adjoinWire_laws I.laws hWl) q}
    {X : LegGens (I.datum.adjoinWire W) q}
    (T : B.Wh.StoredTable CL X B.Ch B.V.spin (fun _ => B.V.parity) ρT
      (couponArityBound (I.datum.adjoinWire W).signature) (fun e => (I.datum.adjoinWire W).prod e.1 B.c = e.1))
    (hA : B.Wh.CarriesActual CL X B.Ch) (ι : Fin T.fitCount ≃ Fin B.V.blockCount)
    (hsites : ∀ b, B.V.blockSites (ι b) = T.fitSites b) (hcoeff : ∀ b, B.V.blockCoeff (ι b) = T.fitCoeff b)
    (hreachV : ∀ (a : Fin B.V.pieces) (e : B.Wh.Atom), (I.datum.adjoinWire W).prod e.1 B.c = e.1 →
      ocut (I.datum.adjoinWire W) e.1 (B.V.reader a) ≠ 0 → B.Wh.reach B.V.reader a e ≠ none)
    (hneu : ∀ (M : List (Fin B.V.pieces)) (t' : Expr (I.datum.adjoinWire W).signature [] (M.map B.V.base)),
      Bend.IsFlatTreeState t' → ∀ ℓ', B.Wh.NeutralMap (U := []) (B.Wh.bentTree B.Ch M t' ℓ'))
    (b₀ : Fin B.V.blockCount)
    (hslot : ∀ a ∈ Set.range B.V.base, ∀ i, (B.V.slotOf (B.pa a (some i)) : ℕ) = i.val)
    (proj : (I.datum.adjoinWire W).LetterProjections B.V.base) (pass : (I.datum.adjoinWire W).Passages B.V.base)
    (hfin : ∀ (e : B.Wh.Atom) (U U' : List (Fin B.V.pieces)),
      (projectiveRay ℂ '' (cplx '' Set.range (Diag.phys (G := (T.genDataAt e).gens) e.1 (U := U) (V := U')))).Finite) :
    CapFrameTests B hs hb :=
  CapFrameTestsPass.ofTable B.toPass hs hb hp hρT T hA ι hsites hcoeff hreachV hneu b₀ hslot proj pass hfin

/-- **The cut `e = h c` lies below `c`.** -/
theorem CapFrameBase.prod_rootCut {I : OddRecordInputs D period} {W : I.datum.WireLetters} {hWl : W.Laws}
    (B : CapFrameBase I W hWl) : (I.datum.adjoinWire W).prod (rootCut I B.c) B.c = rootCut I B.c :=
  B.toPass.prod_rootCut

end Assembly

end SymPlGH.Evaluation.Odd.Record
