module

public import SymPlGH.Decision.Compile.Bal.Graded.Spec
public import SymPlGH.Decision.Compile.Bal.Graded.DecCheck
public import SymPlGH.Decision.Compile.Bal.OddPal.ColsCheck

/-!
# The column checks and tests of the sorted odd branch at the certificate of (Section 44)

Section 44 (the primitive states and checks of Section 43 with the opening before the rows; the column test
only at `V_{L,0} V_{L,0}`, with the columns on the opened words themselves and the finite lists of
Theorem 44.4), Section 43 and Section 44, with the replica of four digits of Lemma 41.2 (digit exponents
`(1, 1, 1, 3)`; the reduced dyadic data use four copies even on the odd-tag
branch). The palette, the period and the number of
coordinates are read from the certificate `w` of Lemma 45.1 carried by the certificate of the branch:

* `palOf c w`: the literal palette `oddPal` of the cyclic datum `cycOf c w`;
* `oddRV more c w s g`: the checks of a shape in column form (`colsCore`: the palette first as literal constants,
  the codes, the rows of the three tests, their terms, the images, the basis and the identities) at that palette
  and the pull back `oddPullW` of the tested word, the checks of the branch at the cyclic datum (`oddCheckW`,
  `oddColsCheck`: the leaf rows of the primitive states, the carrier cups, the carriers and the tested word), the
  block checks (`blkOK`) and the further identities `more`. When the grading part `g`
  lists bridges, the problem in column form is the original problem (Section 44): these
  checks run at the column shape (`colShape`: the outer letters appended, the original generators of the layout as
  its listed generators), the block checks split into those of the symmetric part of the shape (`blkShapeOK`) and the
  size identities at the column shape (`blkSzOK`), and the checks of the decoding through the bridges (`decOK`)
  follow;
* `oddTests c w s g`: the tests at the coordinate pairs `mixedPairs n 3` with `n` coordinates of `w` (the head tuple
  `(x, x, x, y)` and the tail tuple `(y, y, y, x)` of the four digits, the distinguished digit last in both): those
  of the layout in row form (`testsAtFn`) without bridges, the tests of the decoding entries (`decTests`) otherwise;
* `oddGSpec`: the bounded specification of the branch with these.

At a code whose certificate of Lemma 45.1 is `cert c`, and at a grading part without bridges, the checks and tests
are those of the data in column form `oddColsData` of the branch (`oddRV_eq`, `oddTests_eq`).
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace SymPlGH.Decision.Compile.Bal.Graded

open SymPlGH.Decision.Branch SymPlGH.Decision.Compile.Bal SymPlGH.Decision.Run

/-- The literal palette of the cyclic datum of a certificate of Lemma 45.1. -/
abbrev palOf (c : SheetCode) (w : PrimCert) : Pal := OddPal.oddPalW c w

/-- The checks of the branch at a layout without bridges. -/
def oddRVplain (more : SheetCode → PrimCert → Shape → Cols.ColsLayout → Ids) (c : SheetCode) (w : PrimCert)
    (s : Shape) (lay : Cols.ColsLayout) : Bool :=
  Cols.colsCore s lay (OddPal.oddPalW c w) (OddPal.oddPullW c w) && OddPal.oddCheckW c w s lay &&
    blkOK s lay.toRows && ((more c w s lay).all fun e => memE e s.extra)

/-- The checks of the branch at a layout with bridges: at the column shape, with the decoding. -/
def oddRVbrg (more : SheetCode → PrimCert → Shape → Cols.ColsLayout → Ids) (c : SheetCode) (w : PrimCert)
    (s : Shape) (g : GPart) (lay : Cols.ColsLayout) : Bool :=
  Cols.colsCore (colShape s g lay) lay (OddPal.oddPalW c w) (OddPal.oddPullW c w) &&
    OddPal.oddCheckW c w (colShape s g lay) lay && blkShapeOK s && blkSzOK (colShape s g lay) lay &&
    ((more c w (colShape s g lay) lay).all fun e => memE e s.extra) && decOK s g lay

/-- **The checks of the branch** at the certificate of Lemma 45.1 and a grading part. -/
def oddRV (more : SheetCode → PrimCert → Shape → Cols.ColsLayout → Ids) (c : SheetCode) (w : PrimCert)
    (s : Shape) (g : GPart) : Bool :=
  (s.layout Cols.ColsLayout).elim false fun lay =>
    if g.brg = [] then oddRVplain more c w s lay else oddRVbrg more c w s g lay

/-- **The tests of the branch** at the certificate of Lemma 45.1 and a grading part. -/
def oddTests (_c : SheetCode) (w : PrimCert) (s : Shape) (g : GPart) : List TestSpec :=
  (s.layout Cols.ColsLayout).elim [] fun lay =>
    if g.brg = [] then testsAtFn s lay.toRows (mixedPairs w.n 3)
    else decTests s g lay (mixedPairs w.n 3)

/-- The function `palOf` is computable. -/
theorem palOf_computable : Computable₂ palOf := OddPal.oddPalW_computable

/-- The arguments of the further identities: a code, a shape, a certificate of Lemma 45.1 and a layout. -/
abbrev RVArg := (SheetCode × Shape × PrimCert) × Cols.ColsLayout

/-- The arguments of the checks: a code, a certificate of the branch and a layout. -/
abbrev RVArgG := (SheetCode × (Shape × GPart × PrimCert)) × Cols.ColsLayout

local instance (priority := high) instPrimcodableSSP : Primcodable (SheetCode × Shape × PrimCert) :=
  @Primcodable.prod _ _ inferInstance (@Primcodable.prod _ _ Shape.instPrimcodable inferInstance)

local instance (priority := high) instPrimcodableRVArg : Primcodable RVArg :=
  @Primcodable.prod _ _ instPrimcodableSSP Cols.instPrimcodableColsLayout

local instance (priority := high) instPrimcodableSGP : Primcodable (SheetCode × (Shape × GPart × PrimCert)) :=
  @Primcodable.prod _ _ inferInstance (@Primcodable.prod _ _ Shape.instPrimcodable inferInstance)

local instance (priority := high) instPrimcodableRVArgG : Primcodable RVArgG :=
  @Primcodable.prod _ _ instPrimcodableSGP Cols.instPrimcodableColsLayout

/-- Taking the component `.1.1` of a tuple is computable. -/
theorem rv_code : Computable fun x : RVArgG => x.1.1 := Computable.fst.comp Computable.fst
/-- Taking the component `.1.2.1` of a tuple is computable. -/
theorem rv_shape : Computable fun x : RVArgG => x.1.2.1 := Computable.fst.comp (Computable.snd.comp Computable.fst)
/-- Taking the component `.1.2.2.1` of a tuple is computable. -/
theorem rv_gpart : Computable fun x : RVArgG => x.1.2.2.1 :=
  Computable.fst.comp (Computable.snd.comp (Computable.snd.comp Computable.fst))
/-- Taking the component `.1.2.2.2` of a tuple is computable. -/
theorem rv_cert : Computable fun x : RVArgG => x.1.2.2.2 :=
  Computable.snd.comp (Computable.snd.comp (Computable.snd.comp Computable.fst))
/-- `view` is computable as a function of the tuple of its arguments. -/
theorem rv_view : Computable fun x : RVArgG => x.1.2.1.view := view_primrec.to_comp.comp rv_shape
/-- `palOf` is computable as a function of the tuple of its arguments. -/
theorem rv_pal : Computable fun x : RVArgG => palOf x.1.1 x.1.2.2.2 := palOf_computable.comp rv_code rv_cert
/-- `OddPal.oddPullW` is computable as a function of the tuple of its arguments. -/
theorem rv_pull : Computable fun x : RVArgG => OddPal.oddPullW x.1.1 x.1.2.2.2 :=
  OddPal.oddPullW_computable.comp rv_code rv_cert

/-- `Cols.colsCore` is computable as a function of the tuple of its arguments. -/
theorem oddRV_core_computable : Computable fun x : RVArgG =>
    Cols.colsCore x.1.2.1 x.2 (OddPal.oddPalW x.1.1 x.1.2.2.2) (OddPal.oddPullW x.1.1 x.1.2.2.2) :=
  (Cols.colsCore_primrec.to_comp.comp (Computable.pair rv_pal rv_pull) (Computable.pair rv_shape Computable.snd) :)

/-- `OddPal.oddCheckW` is computable as a function of the tuple of its arguments. -/
theorem oddCheckW_rv_computable : Computable fun x : RVArgG => OddPal.oddCheckW x.1.1 x.1.2.2.2 x.1.2.1 x.2 :=
  Computable.comp (f := fun y : (SheetCode × PrimCert) × Shape × Cols.ColsLayout =>
      OddPal.oddCheckW y.1.1 y.1.2 y.2.1 y.2.2)
    (g := fun x : RVArgG => ((x.1.1, x.1.2.2.2), x.1.2.1, x.2)) OddPal.oddCheckW_computable
    (Computable.pair (Computable.pair rv_code rv_cert) (Computable.pair rv_shape Computable.snd))

/-- `more` is computable in its arguments. -/
theorem oddRV_more_computable (more : SheetCode → PrimCert → Shape → Cols.ColsLayout → Ids)
    (hmore : Computable fun x : RVArg => more x.1.1 x.1.2.2 x.1.2.1 x.2) :
    Computable fun x : RVArgG => (more x.1.1 x.1.2.2.2 x.1.2.1 x.2).all fun e => memE e x.1.2.1.extra := by
  have hm : Computable fun x : RVArgG => more x.1.1 x.1.2.2.2 x.1.2.1 x.2 :=
    Computable.comp (f := fun y : RVArg => more y.1.1 y.1.2.2 y.1.2.1 y.2)
      (g := fun x : RVArgG => ((x.1.1, x.1.2.1, x.1.2.2.2), x.2)) hmore
      (Computable.pair (Computable.pair rv_code (Computable.pair rv_shape rv_cert)) Computable.snd)
  exact (allMem_primrec.to_comp.comp rv_view hm :)

/-- `oddRVplain` is computable in its arguments. -/
theorem oddRVplain_computable (more : SheetCode → PrimCert → Shape → Cols.ColsLayout → Ids)
    (hmore : Computable fun x : RVArg => more x.1.1 x.1.2.2 x.1.2.1 x.2) :
    Computable fun x : RVArgG => oddRVplain more x.1.1 x.1.2.2.2 x.1.2.1 x.2 := by
  have hblk : Computable fun x : RVArgG => blkOK x.1.2.1 x.2.toRows :=
    (blkOK_computable.comp rv_shape (Cols.toRows_primrec.to_comp.comp Computable.snd) :)
  have h := Primrec.and.to_comp.comp (Primrec.and.to_comp.comp (Primrec.and.to_comp.comp oddRV_core_computable
    oddCheckW_rv_computable) hblk) (oddRV_more_computable more hmore)
  exact h.of_eq fun _ => rfl

/-- The column shape of a certificate. -/
theorem rv_col : Computable fun x : RVArgG => colShape x.1.2.1 x.1.2.2.1 x.2 :=
  Computable.comp (f := fun y : DecL => colShape y.1.1 y.1.2 y.2) (g := fun x : RVArgG => ((x.1.2.1, x.1.2.2.1), x.2))
    colShape_primrec.to_comp (Computable.pair (Computable.pair rv_shape rv_gpart) Computable.snd)

/-- `oddRVbrg` is computable in its arguments. -/
theorem oddRVbrg_computable (more : SheetCode → PrimCert → Shape → Cols.ColsLayout → Ids)
    (hmore : Computable fun x : RVArg => more x.1.1 x.1.2.2 x.1.2.1 x.2) :
    Computable fun x : RVArgG => oddRVbrg more x.1.1 x.1.2.2.2 x.1.2.1 x.1.2.2.1 x.2 := by
  have c1 : Computable fun x : RVArgG => Cols.colsCore (colShape x.1.2.1 x.1.2.2.1 x.2) x.2
      (OddPal.oddPalW x.1.1 x.1.2.2.2) (OddPal.oddPullW x.1.1 x.1.2.2.2) :=
    (Cols.colsCore_primrec.to_comp.comp (Computable.pair rv_pal rv_pull) (Computable.pair rv_col Computable.snd) :)
  have c2 : Computable fun x : RVArgG => OddPal.oddCheckW x.1.1 x.1.2.2.2 (colShape x.1.2.1 x.1.2.2.1 x.2) x.2 :=
    Computable.comp (f := fun y : (SheetCode × PrimCert) × Shape × Cols.ColsLayout =>
        OddPal.oddCheckW y.1.1 y.1.2 y.2.1 y.2.2)
      (g := fun x : RVArgG => ((x.1.1, x.1.2.2.2), colShape x.1.2.1 x.1.2.2.1 x.2, x.2)) OddPal.oddCheckW_computable
      (Computable.pair (Computable.pair rv_code rv_cert) (Computable.pair rv_col Computable.snd))
  have c3 : Computable fun x : RVArgG => blkShapeOK x.1.2.1 := blkShapeOK_computable.comp rv_shape
  have c4 : Computable fun x : RVArgG => blkSzOK (colShape x.1.2.1 x.1.2.2.1 x.2) x.2 :=
    Computable.comp (f := fun y : Shape × Cols.ColsLayout => blkSzOK y.1 y.2)
      (g := fun x : RVArgG => (colShape x.1.2.1 x.1.2.2.1 x.2, x.2)) blkSzOK_primrec.to_comp
      (Computable.pair rv_col Computable.snd)
  have hm : Computable fun x : RVArgG => more x.1.1 x.1.2.2.2 (colShape x.1.2.1 x.1.2.2.1 x.2) x.2 :=
    Computable.comp (f := fun y : RVArg => more y.1.1 y.1.2.2 y.1.2.1 y.2)
      (g := fun x : RVArgG => ((x.1.1, colShape x.1.2.1 x.1.2.2.1 x.2, x.1.2.2.2), x.2)) hmore
      (Computable.pair (Computable.pair rv_code (Computable.pair rv_col rv_cert)) Computable.snd)
  have c5 : Computable fun x : RVArgG =>
      (more x.1.1 x.1.2.2.2 (colShape x.1.2.1 x.1.2.2.1 x.2) x.2).all fun e => memE e x.1.2.1.extra :=
    (allMem_primrec.to_comp.comp rv_view hm :)
  have c6 : Computable fun x : RVArgG => decOK x.1.2.1 x.1.2.2.1 x.2 :=
    Computable.comp (f := fun y : DecL => decOK y.1.1 y.1.2 y.2) (g := fun x : RVArgG => ((x.1.2.1, x.1.2.2.1), x.2))
      decOK_computable (Computable.pair (Computable.pair rv_shape rv_gpart) Computable.snd)
  have h := Primrec.and.to_comp.comp (Primrec.and.to_comp.comp (Primrec.and.to_comp.comp (Primrec.and.to_comp.comp
    (Primrec.and.to_comp.comp c1 c2) c3) c4) c5) c6
  exact h.of_eq fun _ => rfl

/-- `oddRV` is computable in its arguments. -/
theorem oddRV_computable (more : SheetCode → PrimCert → Shape → Cols.ColsLayout → Ids)
    (hmore : Computable fun x : RVArg => more x.1.1 x.1.2.2 x.1.2.1 x.2) :
    Computable fun p : SheetCode × (Shape × GPart × PrimCert) => oddRV more p.1 p.2.2.2 p.2.1 p.2.2.1 := by
  have h0 : Computable fun x : RVArgG => decide (x.1.2.2.1.brg = []) :=
    Primrec.eq.decide.to_comp.comp (GPart.brg_primrec.to_comp.comp rv_gpart) (Computable.const [])
  have hat : Computable fun x : RVArgG =>
      if x.1.2.2.1.brg = [] then oddRVplain more x.1.1 x.1.2.2.2 x.1.2.1 x.2
      else oddRVbrg more x.1.1 x.1.2.2.2 x.1.2.1 x.1.2.2.1 x.2 :=
    (Computable.cond h0 (oddRVplain_computable more hmore) (oddRVbrg_computable more hmore)).of_eq fun _ =>
      Bool.cond_decide _ _ _
  have hl : Computable fun p : SheetCode × (Shape × GPart × PrimCert) => p.2.1.layout Cols.ColsLayout :=
    (Shape.layout_computable Cols.ColsLayout).comp (Computable.fst.comp Computable.snd)
  have h := Computable.option_casesOn hl (Computable.const false) hat.to₂
  refine h.of_eq fun p => ?_
  simp only [oddRV]
  cases p.2.1.layout Cols.ColsLayout <;> rfl

/-- `oddTests` is computable as a function of the tuple of its arguments. -/
theorem oddTests_computable :
    Computable fun p : SheetCode × (Shape × GPart × PrimCert) => oddTests p.1 p.2.2.2 p.2.1 p.2.2.1 := by
  have hn : Primrec PrimCert.n :=
    Primrec.fst.comp (Primrec.snd.comp (Primrec.fst.comp (Primrec.snd : Primrec fun w : PrimCert => w.2)))
  have hp : Computable fun x : RVArgG => mixedPairs x.1.2.2.2.n 3 :=
    mixedPairs_primrec.to_comp.comp (hn.to_comp.comp rv_cert) (Computable.const 3)
  have h1 : Computable fun x : RVArgG =>
      testsAtFn x.1.2.1 x.2.toRows (mixedPairs x.1.2.2.2.n 3) :=
    Computable.comp (f := fun y : (Shape × RowsLayout) × List ((ℕ × ℕ) × (ℕ × ℕ)) => testsAtFn y.1.1 y.1.2 y.2)
      (g := fun x : RVArgG => ((x.1.2.1, x.2.toRows), mixedPairs x.1.2.2.2.n 3))
      testsAtFn_computable
      (Computable.pair (Computable.pair rv_shape (Cols.toRows_primrec.to_comp.comp Computable.snd)) hp)
  have h2 : Computable fun x : RVArgG =>
      decTests x.1.2.1 x.1.2.2.1 x.2 (mixedPairs x.1.2.2.2.n 3) :=
    Computable.comp (f := fun y : DecL × List ((ℕ × ℕ) × (ℕ × ℕ)) => decTests y.1.1.1 y.1.1.2 y.1.2 y.2)
      (g := fun x : RVArgG => (((x.1.2.1, x.1.2.2.1), x.2), mixedPairs x.1.2.2.2.n 3))
      decTests_computable (Computable.pair (Computable.pair (Computable.pair rv_shape rv_gpart) Computable.snd) hp)
  have h0 : Computable fun x : RVArgG => decide (x.1.2.2.1.brg = []) :=
    Primrec.eq.decide.to_comp.comp (GPart.brg_primrec.to_comp.comp rv_gpart) (Computable.const [])
  have hat : Computable fun x : RVArgG =>
      if x.1.2.2.1.brg = [] then testsAtFn x.1.2.1 x.2.toRows (mixedPairs x.1.2.2.2.n 3)
      else decTests x.1.2.1 x.1.2.2.1 x.2 (mixedPairs x.1.2.2.2.n 3) :=
    (Computable.cond h0 h1 h2).of_eq fun _ => Bool.cond_decide _ _ _
  have hl : Computable fun p : SheetCode × (Shape × GPart × PrimCert) => p.2.1.layout Cols.ColsLayout :=
    (Shape.layout_computable Cols.ColsLayout).comp (Computable.fst.comp Computable.snd)
  have h := (Computable.option_casesOn hl (Computable.const ([] : List TestSpec)) hat.to₂ :)
  refine h.of_eq fun p => ?_
  simp only [oddTests]
  cases p.2.1.layout Cols.ColsLayout <;> rfl

/-- **The bounded specification of the sorted odd branch** with its checks and tests at the certificate of
Lemma 45.1 and the grading part, further identities `more` and a size bound. -/
def oddGSpec (more : SheetCode → PrimCert → Shape → Cols.ColsLayout → Ids)
    (hmore : Computable fun x : RVArg => more x.1.1 x.1.2.2 x.1.2.1 x.2)
    (size : SheetCode → ℕ) (hsize : Computable size) : SymPlGH.Decision.Bounded.BoundedSpec :=
  gSpec (oddRV more) (oddRV_computable more hmore) oddTests oddTests_computable size hsize

open SymPlGH.Decision.Bounded SymPlGH.Assembly SymPlGH.Decision.RealTest in
/-- **Bounded completeness of the sorted odd branch from its three components**: at every code of the branch, a
certificate of Lemma 45.1 of size at most `sizeW c` passing the full check with a cyclic datum, and for it a shape and
a grading part of total size at most `sizeSG c` whose completion passes the checks of the branch and the graded checks
and whose sentence holds at every chain pinning `ζ`. -/
theorem gSpec_completeB_of {rv : SheetCode → PrimCert → Shape → GPart → Bool}
    {hrv : Computable fun p : SheetCode × (Shape × GPart × PrimCert) => rv p.1 p.2.2.2 p.2.1 p.2.2.1}
    {tests : SheetCode → PrimCert → Shape → GPart → List TestSpec}
    {htests : Computable fun p : SheetCode × (Shape × GPart × PrimCert) => tests p.1 p.2.2.2 p.2.1 p.2.2.1}
    {size : SheetCode → ℕ} {hsize : Computable size}
    (spec : Compile.Bal.Branch → BoundedSpec)
    (he : spec Compile.Bal.Branch.sortedOdd = gSpec rv hrv tests htests size hsize)
    (sizeW sizeSG : SheetCode → ℕ) (hle : ∀ c, sizeSG c + sizeW c ≤ size c)
    (hWSG : ∀ (c : SheetCode) (S : EdgeProblem) (L : List ℝ),
      branchOf c = Compile.Bal.Branch.sortedOdd → Denotes c S → S.IsSheet → S.FRT → Described c S L →
        ∃ w : PrimCert, tyNorm SymPlGH.Decision.Even.primCertT w ≤ sizeW c ∧ primaryCertFull c w = true ∧
          (cycOf c w).isSome = true ∧
          ∃ (s : Shape) (g : GPart), tyNorm Prog.shapeT s + tyNorm gPartT g ≤ sizeSG c ∧
            rv c w s.fillUniv (fillReq s.fillUniv g) = true ∧ gpOK s.fillUniv (fillReq s.fillUniv g) = true ∧
            s.fillUniv.plainGensListed = true ∧
            ∀ Lz : List ℝ, Lz.length = zetaVars (tOf c w) →
              NumC.val (envOf (Lz ++ L)) (zetaN (tOf c w)) = zetaTwo (tOf c w) →
                (s.fillUniv.compileVT (tests c w s.fillUniv (fillReq s.fillUniv g)) (fillReq s.fillUniv g)).Holds
                  (envOf (Lz ++ L))) :
    BranchCompleteB spec Compile.Bal.Branch.sortedOdd := by
  refine gSpec_completeB spec he fun c S L hb hd hS hf hL => ?_
  obtain ⟨w, hwn, hw1, hw2, s, g, hn, h3, h4, h5, hh⟩ := hWSG c S L hb hd hS hf hL
  refine ⟨s, g, w, ?_, hw1, hw2, h3, h4, h5, hh⟩
  have e : tyNorm gCertT ((s, g, w) : Shape × GPart × PrimCert) =
      tyNorm Prog.shapeT s + (tyNorm gPartT g + tyNorm SymPlGH.Decision.Even.primCertT w) := rfl
  have := hle c
  omega

end SymPlGH.Decision.Compile.Bal.Graded
