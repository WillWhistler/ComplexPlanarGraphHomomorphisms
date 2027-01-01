module

public import SymPlGH.Even.Direct.Core.CoreWriterOps
public import SymPlGH.Even.Direct.Bigon.BigonTag1

/-!
# The steps of a sweep on a drawing, as programs

Lemmas 14.9 and 14.23: the sweep of a host interval slides its leaves to the
endpoints of the face. Its steps rewrite the drawing by a few writers, each a program here on programs for its
arguments: a two-leg COPY node before a corner (`insertHostCopyProgram`, `ReplayTable.insertHostCopy`), a grouping junction
after a strip (`junctionAfterProgram`, `Macro.junctionAfter`), the plane slides of a leaf after or before the corner of an
endpoint (`slideAfterPlaneProgram`, `slideBeforePlaneProgram`) with their junctions (`slideAfterJP`, `slideBeforeJP`), the
preparation of an endpoint (`sideAP`, `sideBXP`, `sideBYP`) on the writers of the clearing (`permCopyPC`,
`insertStripPC`, `clearOptPC`), and the closing of the face (`deleteFaceProgram`, `closeFaceProgram`). An endpoint is read as a
tuple of its fields (`SideB`). Every program computes its writer on every input (`*_run`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct.CoreProg

open SymPlGH SymPlGH.NativeOwner SymPlGH.Complexity SymPlGH.Complexity.Structured
open SymPlGH.Record SymPlGH.Record.Direct
open SymPlGH.Record.Direct.CompileProg (NB BB ifProgram ifProgram_run)
open SymPlGH.Evaluation.Odd.Record.EvenProg (appP appP_run singleProgram singleProgram_run consP consP_run addP addP_run
  notP notP_run)

/-! ## The encoding of an endpoint -/

/-- The fields of an endpoint of the sweep. -/
abbrev SideTuple := ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ

/-- The fields of an endpoint. -/
def sideTuple (U : SlideSide) : SideTuple := (U.n, U.r, U.ℓ, U.y₁, U.y₂, U.bin, U.bout, U.others)

/-- The endpoint of its fields. -/
def sideOfTuple (x : SideTuple) : SlideSide :=
  ⟨x.1, x.2.1, x.2.2.1, x.2.2.2.1, x.2.2.2.2.1, x.2.2.2.2.2.1, x.2.2.2.2.2.2.1, x.2.2.2.2.2.2.2⟩

/-- The encoding of the fields of an endpoint. -/
abbrev sideTB : BitEncoding SideTuple :=
  prodBitEncoding NB (prodBitEncoding NB (prodBitEncoding NB (prodBitEncoding NB (prodBitEncoding NB
    (prodBitEncoding NB (prodBitEncoding NB nsB))))))

/-- **The encoding of an endpoint**, by its fields. -/
def SideB : BitEncoding SlideSide :=
  SymPlGH.Evaluation.Odd.Record.EvenProg.BitEncoding.ofPartialInverse sideTB sideTuple
    (fun x => some (sideOfTuple x)) fun _ => rfl

/-- The fields of an endpoint, read off its code. -/
def sideTupleProgram : Program SlideSide SideTuple SideB sideTB :=
  Program.ofEncodedWord sideTB (encodeAsBits SideB) sideTuple fun _ => rfl

/-- Running the program `sideTupleProgram` on `U` returns `sideTuple U`. -/
@[simp] theorem sideTupleProgram_run (U : SlideSide) : sideTupleProgram.run U = sideTuple U := rfl

/-- The code of an endpoint from its fields. -/
def sideOfTupleProgram : Program SideTuple SlideSide sideTB SideB :=
  Program.ofEncodedWord SideB (encodeAsBits sideTB) sideOfTuple fun _ => rfl

/-- Running the program `sideOfTupleProgram` on `x` returns `sideOfTuple x`. -/
@[simp] theorem sideOfTupleProgram_run (x : SideTuple) : sideOfTupleProgram.run x = sideOfTuple x := rfl

section Ctx

variable {I : Type} {eI : BitEncoding I}

section Fields

variable (U : Program I SlideSide eI SideB)

/-- The fields of an endpoint. -/
def sdFieldsProgram : Program I SideTuple eI sideTB := sideTupleProgram.comp U
/-- The COPY leg of the corner of the face. -/
def sdNP : Program I ℕ eI NB := (projectFirst NB _).comp (sdFieldsProgram U)
/-- The COPY leg of the bare corner. -/
def sdRP : Program I ℕ eI NB := (projectFirst NB _).comp ((projectSecond NB _).comp (sdFieldsProgram U))
/-- The tail of the fields after the two legs. -/
def sdT2 := (projectSecond NB _).comp ((projectSecond NB _).comp (sdFieldsProgram U))
/-- The leg of the corner of the face. -/
def sdLP : Program I ℕ eI NB := (projectFirst NB _).comp (sdT2 U)
/-- The tail of the fields after the leg of the corner. -/
def sdT3 := (projectSecond NB _).comp (sdT2 U)
/-- The first wire of the strip. -/
def sdY1Program : Program I ℕ eI NB := (projectFirst NB _).comp (sdT3 U)
/-- The tail of the fields after the first wire. -/
def sdT4 := (projectSecond NB _).comp (sdT3 U)
/-- The second wire of the strip. -/
def sdY2Program : Program I ℕ eI NB := (projectFirst NB _).comp (sdT4 U)
/-- The tail of the fields after the second wire. -/
def sdT5 := (projectSecond NB _).comp (sdT4 U)
/-- The host ribbon read by the bare corner. -/
def sdBinProgram : Program I ℕ eI NB := (projectFirst NB _).comp (sdT5 U)
/-- The tail of the fields after the host ribbon read. -/
def sdT6 := (projectSecond NB _).comp (sdT5 U)
/-- The host ribbon written by the bare corner. -/
def sdBoutProgram : Program I ℕ eI NB := (projectFirst NB nsB).comp (sdT6 U)
/-- The other COPY legs. -/
def sdOthersProgram : Program I (List ℕ) eI nsB := (projectSecond NB nsB).comp (sdT6 U)

/-- Running the program `sdNP U` on `i` returns `(U.run i).n`. -/
@[simp] theorem sdNP_run (i : I) : (sdNP U).run i = (U.run i).n := rfl
/-- Running the program `sdRP U` on `i` returns `(U.run i).r`. -/
@[simp] theorem sdRP_run (i : I) : (sdRP U).run i = (U.run i).r := rfl
/-- Running the program `sdLP U` on `i` returns `(U.run i).ℓ`. -/
@[simp] theorem sdLP_run (i : I) : (sdLP U).run i = (U.run i).ℓ := rfl
/-- Running the program `sdY1Program U` on `i` returns `(U.run i).y₁`. -/
@[simp] theorem sdY1Program_run (i : I) : (sdY1Program U).run i = (U.run i).y₁ := rfl
/-- Running the program `sdY2Program U` on `i` returns `(U.run i).y₂`. -/
@[simp] theorem sdY2Program_run (i : I) : (sdY2Program U).run i = (U.run i).y₂ := rfl
/-- Running the program `sdBinProgram U` on `i` returns `(U.run i).bin`. -/
@[simp] theorem sdBinProgram_run (i : I) : (sdBinProgram U).run i = (U.run i).bin := rfl
/-- Running the program `sdBoutProgram U` on `i` returns `(U.run i).bout`. -/
@[simp] theorem sdBoutProgram_run (i : I) : (sdBoutProgram U).run i = (U.run i).bout := rfl
/-- Running the program `sdOthersProgram U` on `i` returns `(U.run i).others`. -/
@[simp] theorem sdOthersProgram_run (i : I) : (sdOthersProgram U).run i = (U.run i).others := rfl

end Fields

/-- An endpoint from programs for its fields. -/
def mkSideProgram (n r ℓ y₁ y₂ bin bout : Program I ℕ eI NB) (others : Program I (List ℕ) eI nsB) :
    Program I SlideSide eI SideB :=
  sideOfTupleProgram.comp (n.fanout (r.fanout (ℓ.fanout (y₁.fanout (y₂.fanout (bin.fanout (bout.fanout others)))))))

/-- Running the side program returns the side with the computed fields. -/
@[simp] theorem mkSideProgram_run (n r ℓ y₁ y₂ bin bout : Program I ℕ eI NB) (others : Program I (List ℕ) eI nsB) (i : I) :
    (mkSideProgram n r ℓ y₁ y₂ bin bout others).run i =
      ⟨n.run i, r.run i, ℓ.run i, y₁.run i, y₂.run i, bin.run i, bout.run i, others.run i⟩ := rfl

/-! ## A transposition of names on a drawing -/

/-- The double swap with a repeated pair is a transposition. -/
theorem swap2_single (a b c : ℕ) : (swap2 (a, b, c, c) : ℕ → ℕ) = Equiv.swap a b := by
  funext x
  simp [swap2, Equiv.swap_self]

/-- **The renaming of a drawing by one transposition** (`Macro.rename`). -/
def swapMacroProgram (m : Program I Macro eI MB) (a b : Program I ℕ eI NB) : Program I Macro eI MB :=
  swapRenameProgram.comp (m.fanout (a.fanout (b.fanout ((constant _ NB 0).fanout (constant _ NB 0)))))

/-- Running the program `swapMacroProgram m a b` on `i` returns `(m.run i).rename (Equiv.swap (a.run i)
(b.run i))`. -/
@[simp] theorem swapMacroProgram_run (m : Program I Macro eI MB) (a b : Program I ℕ eI NB) (i : I) :
    (swapMacroProgram m a b).run i = (m.run i).rename (Equiv.swap (a.run i) (b.run i)) := by
  simp only [swapMacroProgram, Program.comp_run, Program.fanout_run, swapRenameProgram_run, constant_run]
  rw [swap2_single]

/-! ## The host copy and the junction -/

/-- **A two-leg COPY node before a corner** (`ReplayTable.insertHostCopy`), the corner on the shore `s`. -/
def insertHostCopyProgram (C : CoreLabels) (m : Program I Macro eI MB) (s : Program I Bool eI BB)
    (r bin bout u : Program I ℕ eI NB) : Program I Macro eI MB :=
  replaceProgram m (singleProgram (cornerAtShoreProgram C s r bin bout))
    (consP (cornerAtShoreProgram C s r u bout) (singleProgram (copyNodeProgram C (consP bin (singleProgram u))))) (constant _ _ [])
    (singleProgram (u.fanout (addressProgram m bin)))

/-- Running the program `insertHostCopyProgram (ofTable T) m s r bin bout u` on `i` returns the value of
`T.insertHostCopy` given in the statement. -/
theorem insertHostCopyProgram_run {K : Type} [Field K] [StarRing K] (T : ReplayTable K) (m : Program I Macro eI MB)
    (s : Program I Bool eI BB) (r bin bout u : Program I ℕ eI NB) (i : I) :
    (insertHostCopyProgram (ofTable T) m s r bin bout u).run i =
      T.insertHostCopy (m.run i) (T.L.corner (s.run i)) (r.run i) (bin.run i) (bout.run i) (u.run i) := by
  simp only [insertHostCopyProgram, replaceProgram_run, singleProgram_run, consP_run, cornerAtShoreProgram_run, copyNodeProgram_run,
    constant_run, Program.fanout_run, addressProgram_run, ReplayTable.insertHostCopy]

/-- **A grouping junction after a strip** (`Macro.junctionAfter`), the strip on the shore `s`. -/
def junctionAfterProgram (C : CoreLabels) (m : Program I Macro eI MB) (s : Program I Bool eI BB)
    (legIn yIn y legOut yo e₀ : Program I ℕ eI NB) : Program I Macro eI MB :=
  replaceProgram m (singleProgram (stripAtProgram C s legIn yIn y legOut))
    (consP (stripAtProgram C s legIn yIn yo legOut)
      (singleProgram (bundleNodeProgram e₀ (addressProgram m y) yo (singleProgram (portP y false))))) (constant _ _ [])
    (singleProgram (yo.fanout (addressProgram m y)))

/-- Running the junction program returns the junction written after the strip. -/
theorem junctionAfterProgram_run {K : Type} [Field K] [StarRing K] (T : ReplayTable K) (m : Program I Macro eI MB)
    (s : Program I Bool eI BB) (legIn yIn y legOut yo e₀ : Program I ℕ eI NB) (i : I) :
    (junctionAfterProgram (ofTable T) m s legIn yIn y legOut yo e₀).run i =
      (m.run i).junctionAfter (T.strip (s.run i)) (legIn.run i) (yIn.run i) (y.run i) (legOut.run i) (yo.run i)
        (e₀.run i) := by
  simp only [junctionAfterProgram, replaceProgram_run, singleProgram_run, consP_run, stripAtProgram_run, bundleNodeProgram_run, addressProgram_run,
    portP_run, constant_run, Program.fanout_run, Macro.junctionAfter]


/-! ## The plane slides -/

/-- The leaf moved to just before a corner (`slideLeafBefore`). -/
def slideLeafBeforeProgram (f : Program I FringeLeaf eI fLB) (y₁ ym g bin b₀ : Program I ℕ eI NB) :
    Program I FringeLeaf eI fLB :=
  mkLeafProgram (leafShoreProgram f) (leafDecoderProgram f) (leafInputProgram f) (leafLegProgram f)
    (appP (leafLinksProgram f) (singleProgram (y₁.fanout (ym.fanout (g.fanout (constant _ BB true)))))) bin b₀

/-- Running the program `slideLeafBeforeProgram f y₁ ym g bin b₀` on `i` returns `slideLeafBefore (f.run
i) (y₁.run i) (ym.run i) (g.run i) (bin.run i) (b₀.run i)`. -/
@[simp] theorem slideLeafBeforeProgram_run (f : Program I FringeLeaf eI fLB) (y₁ ym g bin b₀ : Program I ℕ eI NB) (i : I) :
    (slideLeafBeforeProgram f y₁ ym g bin b₀).run i =
      slideLeafBefore (f.run i) (y₁.run i) (ym.run i) (g.run i) (bin.run i) (b₀.run i) := rfl

/-- The leaf moved to a corner (`slideLeaf`). -/
def slideLeafProgram (f : Program I FringeLeaf eI fLB) (ym y₂ g b₀ b : Program I ℕ eI NB) : Program I FringeLeaf eI fLB :=
  mkLeafProgram (leafShoreProgram f) (leafDecoderProgram f) (leafInputProgram f) (leafLegProgram f)
    (appP (leafLinksProgram f) (singleProgram (ym.fanout (y₂.fanout (g.fanout (constant _ BB true)))))) b₀ b

/-- Running the program `slideLeafProgram f ym y₂ g b₀ b` on `i` returns `slideLeaf (f.run i) (ym.run i)
(y₂.run i) (g.run i) (b₀.run i) (b.run i)`. -/
@[simp] theorem slideLeafProgram_run (f : Program I FringeLeaf eI fLB) (ym y₂ g b₀ b : Program I ℕ eI NB) (i : I) :
    (slideLeafProgram f ym y₂ g b₀ b).run i = slideLeaf (f.run i) (ym.run i) (y₂.run i) (g.run i) (b₀.run i) (b.run i) := rfl

/-- The fresh ribbons of a plane slide (`slideFresh`). -/
def slideFreshProgram (m : Program I Macro eI MB) (f : Program I FringeLeaf eI fLB)
    (nA rB ℓA ym y₂ b₀ hmid g : Program I ℕ eI NB) :
    Program I (List (ℕ × ℕ)) eI ribB :=
  appP (consP (nA.fanout (addressProgram m nA)) (consP (rB.fanout (addressProgram m rB)) (consP (ℓA.fanout (addressProgram m ℓA))
      (consP (ym.fanout (addressProgram m y₂)) (singleProgram (b₀.fanout (addressProgram m hmid)))))))
    (appP (addressedProgram m idRenP (linkLegsProgram.comp ((leafLegProgram f).fanout (leafLinksProgram f))))
      (singleProgram (g.fanout (addressProgram m (leafLegProgram f)))))

/-- Running the program `slideFreshProgram m f nA rB ℓA ym y₂ b₀ hmid g` on `i` returns the value of
`slideFresh` given in the statement. -/
@[simp] theorem slideFreshProgram_run (m : Program I Macro eI MB) (f : Program I FringeLeaf eI fLB)
    (nA rB ℓA ym y₂ b₀ hmid g : Program I ℕ eI NB) (i : I) :
    (slideFreshProgram m f nA rB ℓA ym y₂ b₀ hmid g).run i = slideFresh (m.run i) (f.run i) (nA.run i) (rB.run i) (ℓA.run i)
      (ym.run i) (y₂.run i) (b₀.run i) (hmid.run i) (g.run i) := by
  simp [slideFreshProgram, slideFresh]

/-- **The plane slide of a leaf after the corner of `A` to before the corner of `B`**
(`ReplayTable.slideAfterPlane`). -/
def slideAfterPlaneProgram (C : CoreLabels) (m : Program I Macro eI MB) (s : Program I Bool eI BB)
    (f : Program I FringeLeaf eI fLB) (ℓA nA rB y₁ y₂ ym hin hmid hout bin bout b₀ g : Program I ℕ eI NB)
    (others : Program I (List ℕ) eI nsB) : Program I Macro eI MB :=
  swapMacroProgram (replaceProgram m
    (consP (copyNodeProgram C (consP nA (consP rB others))) (consP (stripAtProgram C s ℓA y₁ y₂ nA)
      (consP (cornerAtShoreProgram C s rB bin bout) (consP (cornerAtShoreProgram C s ℓA hin hmid) (leafNodesProgram C f)))))
    (consP (copyNodeProgram C (consP nA (consP rB others))) (consP (stripAtProgram C s ℓA ym y₂ nA)
      (consP (cornerAtShoreProgram C s ℓA hin hout) (appP (leafNodesProgram C (slideLeafBeforeProgram f y₁ ym g bin b₀))
        (singleProgram (cornerAtShoreProgram C s rB b₀ bout))))))
    (consP nA (consP rB (consP ℓA (consP hmid (linkLegsProgram.comp ((leafLegProgram f).fanout (leafLinksProgram f)))))))
    (slideFreshProgram m f nA rB ℓA ym y₁ b₀ hmid g)) b₀ bin

/-- Running the program of the slide after a plane returns the slide of the table. -/
theorem slideAfterPlaneProgram_run {K : Type} [Field K] [StarRing K] (T : ReplayTable K) (m : Program I Macro eI MB)
    (s : Program I Bool eI BB) (f : Program I FringeLeaf eI fLB)
    (ℓA nA rB y₁ y₂ ym hin hmid hout bin bout b₀ g : Program I ℕ eI NB) (others : Program I (List ℕ) eI nsB) (i : I) :
    (slideAfterPlaneProgram (ofTable T) m s f ℓA nA rB y₁ y₂ ym hin hmid hout bin bout b₀ g others).run i =
      T.slideAfterPlane (m.run i) (s.run i) (f.run i) (ℓA.run i) (nA.run i) (rB.run i) (y₁.run i) (y₂.run i)
        (ym.run i) (hin.run i) (hmid.run i) (hout.run i) (bin.run i) (bout.run i) (b₀.run i) (g.run i)
        (others.run i) := by
  simp only [slideAfterPlaneProgram, swapMacroProgram_run, replaceProgram_run, consP_run, singleProgram_run, appP_run, copyNodeProgram_run,
    stripAtProgram_run, cornerAtShoreProgram_run, leafNodesProgram_run, slideLeafBeforeProgram_run, Program.comp_run, Program.fanout_run,
    linkLegsProgram_run, leafLegProgram_run, leafLinksProgram_run, slideFreshProgram_run, ReplayTable.slideAfterPlane,
    ReplayTable.slideAfterOld, ReplayTable.slideNewNodesAfterPlane]

/-- **The plane slide of a leaf before the corner of `A`** (`ReplayTable.slideBeforePlane`). -/
def slideBeforePlaneProgram (C : CoreLabels) (m : Program I Macro eI MB) (s : Program I Bool eI BB)
    (f : Program I FringeLeaf eI fLB) (ℓA nA rB y₁ y₂ ym hin hmid hout bin bout b₀ g : Program I ℕ eI NB)
    (others : Program I (List ℕ) eI nsB) : Program I Macro eI MB :=
  swapMacroProgram (replaceProgram m
    (consP (copyNodeProgram C (consP nA (appP others (singleProgram rB)))) (consP (stripAtProgram C s ℓA y₁ y₂ nA)
      (consP (cornerAtShoreProgram C s rB bin bout) (appP (leafNodesProgram C f) (singleProgram (cornerAtShoreProgram C s ℓA hmid hout))))))
    (consP (copyNodeProgram C (consP nA (appP others (singleProgram rB)))) (consP (stripAtProgram C s ℓA y₁ ym nA)
      (consP (cornerAtShoreProgram C s ℓA hin hout) (consP (cornerAtShoreProgram C s rB bin b₀)
        (leafNodesProgram C (slideLeafProgram f ym y₂ g b₀ bout))))))
    (consP nA (consP rB (consP ℓA (consP hmid (linkLegsProgram.comp ((leafLegProgram f).fanout (leafLinksProgram f)))))))
    (slideFreshProgram m f nA rB ℓA ym y₂ b₀ hmid g)) b₀ bout

/-- Running the program of the slide before a plane returns the slide of the table. -/
theorem slideBeforePlaneProgram_run {K : Type} [Field K] [StarRing K] (T : ReplayTable K) (m : Program I Macro eI MB)
    (s : Program I Bool eI BB) (f : Program I FringeLeaf eI fLB)
    (ℓA nA rB y₁ y₂ ym hin hmid hout bin bout b₀ g : Program I ℕ eI NB) (others : Program I (List ℕ) eI nsB) (i : I) :
    (slideBeforePlaneProgram (ofTable T) m s f ℓA nA rB y₁ y₂ ym hin hmid hout bin bout b₀ g others).run i =
      T.slideBeforePlane (m.run i) (s.run i) (f.run i) (ℓA.run i) (nA.run i) (rB.run i) (y₁.run i) (y₂.run i)
        (ym.run i) (hin.run i) (hmid.run i) (hout.run i) (bin.run i) (bout.run i) (b₀.run i) (g.run i)
        (others.run i) := by
  simp only [slideBeforePlaneProgram, swapMacroProgram_run, replaceProgram_run, consP_run, singleProgram_run, appP_run, copyNodeProgram_run,
    stripAtProgram_run, cornerAtShoreProgram_run, leafNodesProgram_run, slideLeafProgram_run, Program.comp_run, Program.fanout_run,
    linkLegsProgram_run, leafLegProgram_run, leafLinksProgram_run, slideFreshProgram_run, ReplayTable.slideBeforePlane,
    ReplayTable.slideBeforeOldPlane, ReplayTable.slideNewNodesPlane]

/-- **A slide after the corner of `U`, with its junction** (`ReplayTable.slideAfterJ`). -/
def slideAfterJP (C : CoreLabels) (m : Program I Macro eI MB) (s : Program I Bool eI BB)
    (f : Program I FringeLeaf eI fLB) (U : Program I SlideSide eI SideB) (uIn base k e₀ : Program I ℕ eI NB) :
    Program I Macro eI MB :=
  junctionAfterProgram C (slideAfterPlaneProgram C m s f (sdLP U) (sdNP U) (sdRP U) (sdY1Program U) (sdY2Program U) (sweepNameProgram base k (natProgram 0))
      uIn (leafHostInProgram f) (leafHostOutProgram f) (sdBinProgram U) (sdBoutProgram U) (sweepNameProgram base k (natProgram 1))
      (sweepNameProgram base k (natProgram 2)) (sdOthersProgram U)) (leafShoreProgram f) (linkEndProgram (leafLegProgram f) (leafLinksProgram f)) (sdY1Program U)
    (sweepNameProgram base k (natProgram 0)) (sweepNameProgram base k (natProgram 2)) (sweepNameProgram base k (natProgram 3)) e₀

/-- Running the program `slideAfterJP (ofTable T) m s f U uIn base k e₀` on `i` returns the value of
`T.slideAfterJ` given in the statement. -/
theorem slideAfterJP_run {K : Type} [Field K] [StarRing K] (T : ReplayTable K) (m : Program I Macro eI MB)
    (s : Program I Bool eI BB) (f : Program I FringeLeaf eI fLB) (U : Program I SlideSide eI SideB)
    (uIn base k e₀ : Program I ℕ eI NB) (i : I) :
    (slideAfterJP (ofTable T) m s f U uIn base k e₀).run i =
      T.slideAfterJ (m.run i) (s.run i) (f.run i) (U.run i) (uIn.run i) (base.run i) (k.run i) (e₀.run i) := by
  simp only [slideAfterJP, junctionAfterProgram_run, slideAfterPlaneProgram_run, sdLP_run, sdNP_run, sdRP_run, sdY1Program_run,
    sdY2Program_run, sdBinProgram_run, sdBoutProgram_run, sdOthersProgram_run, sweepNameProgram_run, natProgram_run, leafHostInProgram_run, leafHostOutProgram_run,
    leafShoreProgram_run, linkEndProgram_run, leafLegProgram_run, leafLinksProgram_run, ReplayTable.slideAfterJ]

/-- **A slide before the corner of `V` of a passed leaf, with its junction** (`ReplayTable.slideBeforeJ`). -/
def slideBeforeJP (C : CoreLabels) (m : Program I Macro eI MB) (s : Program I Bool eI BB)
    (f' : Program I FringeLeaf eI fLB) (V : Program I SlideSide eI SideB) (uIn vIn base k e₀ : Program I ℕ eI NB) :
    Program I Macro eI MB :=
  junctionAfterProgram C (slideBeforePlaneProgram C m (notP s) f' (sdLP V) (sdNP V) (sdRP V) (sdY1Program V) (sdY2Program V)
      (sweepNameProgram base (addP k (natProgram 1)) (natProgram 0)) (leafHostInProgram f') vIn uIn (sdBinProgram V) (sdBoutProgram V)
      (sweepNameProgram base (addP k (natProgram 1)) (natProgram 1)) (sweepNameProgram base (addP k (natProgram 1)) (natProgram 2)) (sdOthersProgram V))
    (leafShoreProgram f') (linkEndProgram (leafLegProgram f') (leafLinksProgram f')) (sweepNameProgram base (addP k (natProgram 1)) (natProgram 0)) (sdY2Program V)
    (sweepNameProgram base (addP k (natProgram 1)) (natProgram 2)) (sweepNameProgram base k (natProgram 0)) e₀

/-- Running the program `slideBeforeJP (ofTable T) m s f' V uIn vIn base k e₀` on `i` returns the
value of `T.slideBeforeJ` given in the statement. -/
theorem slideBeforeJP_run {K : Type} [Field K] [StarRing K] (T : ReplayTable K) (m : Program I Macro eI MB)
    (s : Program I Bool eI BB) (f' : Program I FringeLeaf eI fLB) (V : Program I SlideSide eI SideB)
    (uIn vIn base k e₀ : Program I ℕ eI NB) (i : I) :
    (slideBeforeJP (ofTable T) m s f' V uIn vIn base k e₀).run i =
      T.slideBeforeJ (m.run i) (s.run i) (f'.run i) (V.run i) (uIn.run i) (vIn.run i) (base.run i) (k.run i)
        (e₀.run i) := by
  simp only [slideBeforeJP, junctionAfterProgram_run, slideBeforePlaneProgram_run, sdLP_run, sdNP_run, sdRP_run, sdY1Program_run,
    sdY2Program_run, sdBinProgram_run, sdBoutProgram_run, sdOthersProgram_run, sweepNameProgram_run, natProgram_run, addP_run, notP_run,
    leafHostInProgram_run, leafShoreProgram_run, linkEndProgram_run, leafLegProgram_run, leafLinksProgram_run, ReplayTable.slideBeforeJ]


/-! ## The writers of the clearing on programs for their arguments -/

/-- A COPY node read from another leg (`ReplayTable.permCopy`). -/
def permCopyPC (C : CoreLabels) (m : Program I Macro eI MB) (l l' : Program I (List ℕ) eI nsB) :
    Program I Macro eI MB :=
  (permCopyProgram C).comp (m.fanout (l.fanout l'))

/-- Running the program `permCopyPC (ofTable T) m l l'` on `i` returns `T.permCopy (m.run i) (l.run
i) (l'.run i)`. -/
theorem permCopyPC_run {K : Type} [Field K] [StarRing K] (T : ReplayTable K) (m : Program I Macro eI MB)
    (l l' : Program I (List ℕ) eI nsB) (i : I) :
    (permCopyPC (ofTable T) m l l').run i = T.permCopy (m.run i) (l.run i) (l'.run i) := by
  simp only [permCopyPC, Program.comp_run, Program.fanout_run, permCopyProgram_run]

/-- A strip on the empty word inserted at a leg (`ReplayTable.insertStrip`). -/
def insertStripPC (C : CoreLabels) (m : Program I Macro eI MB) (s : Program I Bool eI BB)
    (ra ra' y y' e₀ : Program I ℕ eI NB) (others : Program I (List ℕ) eI nsB) : Program I Macro eI MB :=
  (insertStripProgram C).comp (m.fanout (s.fanout (ra.fanout (ra'.fanout (y.fanout (y'.fanout (e₀.fanout others)))))))

/-- Running the program `insertStripPC (ofTable T) m s ra ra' y y' e₀ others` on `i` returns the
value of `T.insertStrip` given in the statement. -/
theorem insertStripPC_run {K : Type} [Field K] [StarRing K] (T : ReplayTable K) (m : Program I Macro eI MB)
    (s : Program I Bool eI BB) (ra ra' y y' e₀ : Program I ℕ eI NB) (others : Program I (List ℕ) eI nsB) (i : I) :
    (insertStripPC (ofTable T) m s ra ra' y y' e₀ others).run i =
      T.insertStrip (m.run i) (s.run i) (ra.run i) (ra'.run i) (y.run i) (y'.run i) (e₀.run i) (others.run i) := by
  simp only [insertStripPC, Program.comp_run, Program.fanout_run, insertStripProgram_run]

/-- The clearing of a stem through a COPY node if the stem is not empty (`ReplayTable.clearOpt`). -/
def clearOptPC (C : CoreLabels) (m : Program I Macro eI MB) (s : Program I Bool eI BB) (root : Program I ℕ eI NB)
    (links : Program I (List StripLink) eI linksB) (ts : Program I (List (ℕ × ℕ × ℕ)) eI tripsB)
    (B B' e₀ : Program I ℕ eI NB) : Program I Macro eI MB :=
  (clearOptProgram C).comp (m.fanout (s.fanout (root.fanout (links.fanout (ts.fanout (B.fanout (B'.fanout e₀)))))))

/-- Running the program `clearOptPC (ofTable T) m s root links ts B B' e₀` on `i` returns the value
of `T.clearOpt` given in the statement. -/
theorem clearOptPC_run {K : Type} [Field K] [StarRing K] (T : ReplayTable K) (m : Program I Macro eI MB)
    (s : Program I Bool eI BB) (root : Program I ℕ eI NB) (links : Program I (List StripLink) eI linksB)
    (ts : Program I (List (ℕ × ℕ × ℕ)) eI tripsB) (B B' e₀ : Program I ℕ eI NB) (i : I) :
    (clearOptPC (ofTable T) m s root links ts B B' e₀).run i =
      T.clearOpt (m.run i) (s.run i) (root.run i) (links.run i) (ts.run i) (B.run i) (B'.run i) (e₀.run i) := by
  simp only [clearOptPC, Program.comp_run, Program.fanout_run, clearOptProgram_run]

/-- The chain of a clearing named in the order of the crossing (`clearChainRev`). -/
def clearChainRevProgram (base K : Program I ℕ eI NB) (os : Program I (List ℕ) eI nsB) :
    Program I (List (ℕ × ℕ × ℕ)) eI tripsB :=
  revChainProgram (clearChainProgram base K (revProgram os) (natProgram 0))

/-- Running the program `clearChainRevProgram base K os` on `i` returns `clearChainRev (base.run i) (K.run
i) (os.run i)`. -/
@[simp] theorem clearChainRevProgram_run (base K : Program I ℕ eI NB) (os : Program I (List ℕ) eI nsB) (i : I) :
    (clearChainRevProgram base K os).run i = clearChainRev (base.run i) (K.run i) (os.run i) := by
  simp [clearChainRevProgram, clearChainRev]

/-! ## The preparation of an endpoint -/

/-- **The first half of the preparation of an endpoint** (`ReplayTable.sideA`). -/
def sideAP (C : CoreLabels) (m : Program I Macro eI MB) (t : Program I Bool eI BB) (ra : Program I ℕ eI NB)
    (others : Program I (List ℕ) eI nsB) (La : Program I (List StripLink) eI linksB) (base K e₀ : Program I ℕ eI NB) :
    Program I Macro eI MB :=
  let K₁ := addP K (natProgram 1)
  let ts := clearChainRevProgram base K₁ others
  clearOptPC C (insertStripPC C m t ra (sweepNameProgram base K (natProgram 0)) (sweepNameProgram base K (natProgram 1))
      (sweepNameProgram base K (natProgram 2)) e₀ others) t (sweepNameProgram base K (natProgram 0))
    (consP ((sweepNameProgram base K (natProgram 1)).fanout ((sweepNameProgram base K (natProgram 2)).fanout
      (ra.fanout (constant _ BB false)))) La) ts (sweepNameProgram base K₁ (natProgram 0))
    (chainOutProgram (sweepNameProgram base K₁ (natProgram 0)) ts) e₀

/-- Running the program `sideAP (ofTable T) m t ra others La base K e₀` on `i` returns the value of
`T.sideA` given in the statement. -/
theorem sideAP_run {K' : Type} [Field K'] [StarRing K'] (T : ReplayTable K') (m : Program I Macro eI MB)
    (t : Program I Bool eI BB) (ra : Program I ℕ eI NB) (others : Program I (List ℕ) eI nsB)
    (La : Program I (List StripLink) eI linksB) (base K e₀ : Program I ℕ eI NB) (i : I) :
    (sideAP (ofTable T) m t ra others La base K e₀).run i =
      T.sideA (m.run i) (t.run i) (ra.run i) (others.run i) (La.run i) (base.run i) (K.run i) (e₀.run i) := by
  simp only [sideAP, clearOptPC_run, insertStripPC_run, sweepNameProgram_run, natProgram_run, addP_run, consP_run,
    Program.fanout_run, constant_run, clearChainRevProgram_run, chainOutProgram_run, ReplayTable.sideA]

/-- **The second half of the preparation of the endpoint `x`** (`ReplayTable.sideBX`). -/
def sideBXP (C : CoreLabels) (m : Program I Macro eI MB) (t : Program I Bool eI BB) (ℓ f : Program I ℕ eI NB)
    (rest : Program I (List ℕ) eI nsB) (L : Program I (List StripLink) eI linksB) (base K e₀ : Program I ℕ eI NB) :
    Program I Macro eI MB :=
  let ts := clearChainRevProgram base K (consP ℓ rest)
  permCopyPC C (clearOptPC C (permCopyPC C m (consP ℓ (appP rest (singleProgram f))) (consP f (consP ℓ rest))) t f L ts
      (sweepNameProgram base K (natProgram 0)) (chainOutProgram (sweepNameProgram base K (natProgram 0)) ts) e₀)
    (consP (linkEndProgram f L) (chainNewsProgram ts))
    (consP (sweepNameProgram base K (addP (natMulProgram (natProgram 2) (lengthProgram rest)) (natProgram 1)))
      (appP (revProgram (chainNewsProgram (clearChainProgram base K (revProgram rest) (natProgram 0)))) (singleProgram (linkEndProgram f L))))

/-- Running the program `sideBXP (ofTable T) m t ℓ f rest L base K e₀` on `i` returns the value of
`T.sideBX` given in the statement. -/
theorem sideBXP_run {K' : Type} [Field K'] [StarRing K'] (T : ReplayTable K') (m : Program I Macro eI MB)
    (t : Program I Bool eI BB) (ℓ f : Program I ℕ eI NB) (rest : Program I (List ℕ) eI nsB)
    (L : Program I (List StripLink) eI linksB) (base K e₀ : Program I ℕ eI NB) (i : I) :
    (sideBXP (ofTable T) m t ℓ f rest L base K e₀).run i =
      T.sideBX (m.run i) (t.run i) (ℓ.run i) (f.run i) (rest.run i) (L.run i) (base.run i) (K.run i) (e₀.run i) := by
  simp only [sideBXP, permCopyPC_run, clearOptPC_run, consP_run, appP_run, singleProgram_run, clearChainRevProgram_run,
    sweepNameProgram_run, natProgram_run, chainOutProgram_run, linkEndProgram_run, chainNewsProgram_run, addP_run, natMulProgram_run, lengthProgram_run,
    revProgram_run, clearChainProgram_run, ReplayTable.sideBX]

/-- **The second half of the preparation of the endpoint `y`** (`ReplayTable.sideBY`). -/
def sideBYP (C : CoreLabels) (m : Program I Macro eI MB) (t : Program I Bool eI BB) (ℓ f : Program I ℕ eI NB)
    (rest : Program I (List ℕ) eI nsB) (L : Program I (List StripLink) eI linksB) (base K e₀ : Program I ℕ eI NB) :
    Program I Macro eI MB :=
  let ts := clearChainRevProgram base K (appP rest (singleProgram ℓ))
  permCopyPC C (clearOptPC C (permCopyPC C m (consP ℓ (consP f rest)) (consP f (appP rest (singleProgram ℓ)))) t f L ts
      (sweepNameProgram base K (natProgram 0)) (chainOutProgram (sweepNameProgram base K (natProgram 0)) ts) e₀)
    (consP (linkEndProgram f L) (chainNewsProgram ts))
    (consP (sweepNameProgram base K (natProgram 1)) (consP (linkEndProgram f L)
      (revProgram (chainNewsProgram (clearChainProgram base K (revProgram rest) (natProgram 2))))))

/-- Running the program `sideBYP (ofTable T) m t ℓ f rest L base K e₀` on `i` returns the value of
`T.sideBY` given in the statement. -/
theorem sideBYP_run {K' : Type} [Field K'] [StarRing K'] (T : ReplayTable K') (m : Program I Macro eI MB)
    (t : Program I Bool eI BB) (ℓ f : Program I ℕ eI NB) (rest : Program I (List ℕ) eI nsB)
    (L : Program I (List StripLink) eI linksB) (base K e₀ : Program I ℕ eI NB) (i : I) :
    (sideBYP (ofTable T) m t ℓ f rest L base K e₀).run i =
      T.sideBY (m.run i) (t.run i) (ℓ.run i) (f.run i) (rest.run i) (L.run i) (base.run i) (K.run i) (e₀.run i) := by
  simp only [sideBYP, permCopyPC_run, clearOptPC_run, consP_run, appP_run, singleProgram_run, clearChainRevProgram_run,
    sweepNameProgram_run, natProgram_run, chainOutProgram_run, linkEndProgram_run, chainNewsProgram_run, revProgram_run, clearChainProgram_run,
    ReplayTable.sideBY]

/-! ## The closing of the face -/

/-- **The deletion of a black face with two bare corners** (`ReplayTable.deleteFace`). -/
def deleteFaceProgram (C : CoreLabels) (m : Program I Macro eI MB) (s : Program I Bool eI BB)
    (ℓA ℓQ h₁ h₂ : Program I ℕ eI NB)
    (ox oy : Program I (List ℕ) eI nsB) : Program I Macro eI MB :=
  replaceProgram m (consP (copyNodeProgram C (consP ℓA ox)) (consP (cornerAtShoreProgram C s ℓA h₂ h₁)
      (consP (cornerAtShoreProgram C (notP s) ℓQ h₁ h₂) (singleProgram (copyNodeProgram C (consP ℓQ oy))))))
    (consP (copyNodeProgram C ox) (singleProgram (copyNodeProgram C oy)))
    (consP ℓA (consP ℓQ (consP h₁ (singleProgram h₂)))) (constant _ _ [])

/-- Running the program `deleteFaceProgram (ofTable T) m s ℓA ℓQ h₁ h₂ ox oy` on `i` returns the value of
`T.deleteFace` given in the statement. -/
theorem deleteFaceProgram_run {K' : Type} [Field K'] [StarRing K'] (T : ReplayTable K') (m : Program I Macro eI MB)
    (s : Program I Bool eI BB) (ℓA ℓQ h₁ h₂ : Program I ℕ eI NB) (ox oy : Program I (List ℕ) eI nsB) (i : I) :
    (deleteFaceProgram (ofTable T) m s ℓA ℓQ h₁ h₂ ox oy).run i =
      T.deleteFace (m.run i) (s.run i) (ℓA.run i) (ℓQ.run i) (h₁.run i) (h₂.run i) (ox.run i) (oy.run i) := by
  simp only [deleteFaceProgram, replaceProgram_run, consP_run, singleProgram_run, copyNodeProgram_run, cornerAtShoreProgram_run, notP_run,
    constant_run, ReplayTable.deleteFace, ReplayTable.deleteFaceNodes]

/-- **The black face closed after the sweep** (`ReplayTable.closeFace`). -/
def closeFaceProgram (C : CoreLabels) (m : Program I Macro eI MB) (s : Program I Bool eI BB)
    (U V : Program I SlideSide eI SideB) (uIn w base k e₀ : Program I ℕ eI NB) : Program I Macro eI MB :=
  let k₁ := addP k (natProgram 1)
  let tsV := clearChainProgram base k (appP (sdOthersProgram V) (singleProgram (sdRP V))) (natProgram 0)
  let tsU := clearChainProgram base k₁ (consP (sdRP U) (sdOthersProgram U)) (natProgram 0)
  let lV := singleProgram ((sdY1Program V).fanout ((sdY2Program V).fanout ((sdLP V).fanout (constant _ BB false))))
  let lU := singleProgram ((sdY1Program U).fanout ((sdY2Program U).fanout ((sdLP U).fanout (constant _ BB false))))
  deleteFaceProgram C (clearOptPC C (clearOptPC C m (notP s) (sdNP V) lV tsV (sweepNameProgram base k (natProgram 0))
      (chainOutProgram (sweepNameProgram base k (natProgram 0)) tsV) e₀) s (sdNP U) lU tsU (sweepNameProgram base k₁ (natProgram 0))
      (chainOutProgram (sweepNameProgram base k₁ (natProgram 0)) tsU) e₀)
    (notP s) (sdLP V) (sdLP U) uIn w (chainNewsProgram tsV) (chainNewsProgram tsU)

/-- Running the program `closeFaceProgram (ofTable T) m s U V uIn w base k e₀` on `i` returns the value of
`T.closeFace` given in the statement. -/
theorem closeFaceProgram_run {K' : Type} [Field K'] [StarRing K'] (T : ReplayTable K') (m : Program I Macro eI MB)
    (s : Program I Bool eI BB) (U V : Program I SlideSide eI SideB) (uIn w base k e₀ : Program I ℕ eI NB) (i : I) :
    (closeFaceProgram (ofTable T) m s U V uIn w base k e₀).run i =
      T.closeFace (m.run i) (s.run i) (U.run i) (V.run i) (uIn.run i) (w.run i) (base.run i) (k.run i) (e₀.run i) := by
  simp only [closeFaceProgram, deleteFaceProgram_run, clearOptPC_run, notP_run, sdNP_run, sdRP_run, sdLP_run, sdY1Program_run,
    sdY2Program_run, sdOthersProgram_run, singleProgram_run, consP_run, appP_run, Program.fanout_run, constant_run, clearChainProgram_run,
    sweepNameProgram_run, natProgram_run, addP_run, chainOutProgram_run, chainNewsProgram_run, ReplayTable.closeFace]

end Ctx

end SymPlGH.Record.Direct.CoreProg
