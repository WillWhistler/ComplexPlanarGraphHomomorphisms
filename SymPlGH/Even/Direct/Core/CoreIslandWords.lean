module

public import SymPlGH.Even.Direct.Core.CoreCross
public import SymPlGH.Even.Direct.Core.CoreRayProgram
public import SymPlGH.Even.Direct.IslandEnlargedProgram

/-!
# The words of the owner of a root tree, as a program

Lemmas 14.22 and 14.23 (: the words of an owner are written by
its program) and Lemma 14.22 (the enlarged ports). The contour ports of a chain of strips
are, in closed form, the outward ports of its strips in order, the input of the decoder, and the return ports of its
strips in reverse order (`graftPorts_eq`). The port lists of the words of an owner (`islandLists`) and of its enlarged
ports (`enlargedLists`) are maps over the grafts and the strips of the tree, so they are computed without folds
(`islandListsProgram_run`, `enlargedListsProgram_run`), and the words of the enlarged owner are written by the writer of crossing
lists (`islandProgramEP_run`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Record.Direct.CoreProg

open SymPlGH SymPlGH.NativeOwner SymPlGH.Complexity SymPlGH.Complexity.Structured
open SymPlGH.Record SymPlGH.Record.Direct
open SymPlGH.Record.Direct.CompileProg (NB BB ifProgram ifProgram_run tableAddr tableB RB)
open SymPlGH.Evaluation.Odd.Record.EvenProg (addP addP_run appP appP_run singleProgram singleProgram_run consP consP_run)

/-! ## The contour ports of a chain in closed form -/

/-- The outward port of a strip of a chain: its first `Y` ribbon read from the root, its second towards the root. -/
def outPort (l : StripLink) : ℕ × Bool := if l.2.2.2 then (l.1, false) else (l.2.1, true)

/-- The return port of a strip of a chain. -/
def backPort (l : StripLink) : ℕ × Bool := if l.2.2.2 then (l.2.1, true) else (l.1, false)

/-- **The contour ports of a chain**: the outward ports of its strips in order, the input of the decoder, and the
return ports of its strips in reverse order. -/
theorem graftPorts_eq : ∀ (links : List StripLink) (input : ℕ),
    graftPorts links input = links.map outPort ++ ((input, false) :: links.reverse.map backPort)
  | [], _ => rfl
  | (y₁, y₂, nx, fr) :: rest, input => by
      rw [graftPorts, graftPorts_eq rest input]
      cases fr <;> simp [outPort, backPort]

/-! ## Programs on strips and grafts -/

/-- The outward port of a strip. -/
def outPortProgram : Program StripLink (ℕ × Bool) LinkB PortB :=
  let fr : Program StripLink Bool LinkB BB :=
    (projectSecond NB BB).comp ((projectSecond NB _).comp (projectSecond NB _))
  let y₁ : Program StripLink ℕ LinkB NB := projectFirst NB _
  let y₂ : Program StripLink ℕ LinkB NB := (projectFirst NB _).comp (projectSecond NB _)
  ifProgram fr (y₁.fanout (constant _ BB false)) (y₂.fanout (constant _ BB true))

/-- Running the program `outPortProgram` on `l` returns `outPort l`. -/
@[simp] theorem outPortProgram_run (l : StripLink) : outPortProgram.run l = outPort l := by
  obtain ⟨y₁, y₂, nx, fr⟩ := l
  cases fr <;> simp [outPortProgram, outPort]

/-- The return port of a strip. -/
def backPortProgram : Program StripLink (ℕ × Bool) LinkB PortB :=
  let fr : Program StripLink Bool LinkB BB :=
    (projectSecond NB BB).comp ((projectSecond NB _).comp (projectSecond NB _))
  let y₁ : Program StripLink ℕ LinkB NB := projectFirst NB _
  let y₂ : Program StripLink ℕ LinkB NB := (projectFirst NB _).comp (projectSecond NB _)
  ifProgram fr (y₂.fanout (constant _ BB true)) (y₁.fanout (constant _ BB false))

/-- Running the program `backPortProgram` on `l` returns `backPort l`. -/
@[simp] theorem backPortProgram_run (l : StripLink) : backPortProgram.run l = backPort l := by
  obtain ⟨y₁, y₂, nx, fr⟩ := l
  cases fr <;> simp [backPortProgram, backPort]

section Graft

variable {I : Type} {eI : BitEncoding I}

/-- The contour ports of a chain, from its links and its input. -/
def graftPortsProgram (links : Program I (List StripLink) eI linksB) (input : Program I ℕ eI NB) :
    Program I (List (ℕ × Bool)) eI RB :=
  appP ((mapFramedList outPortProgram).comp links)
    (consP (input.fanout (constant _ BB false)) ((mapFramedList backPortProgram).comp ((reverseFramedList LinkB).comp links)))

/-- Running the program `graftPortsProgram links input` on `i` returns `graftPorts (links.run i)
(input.run i)`. -/
@[simp] theorem graftPortsProgram_run (links : Program I (List StripLink) eI linksB) (input : Program I ℕ eI NB) (i : I) :
    (graftPortsProgram links input).run i = graftPorts (links.run i) (input.run i) := by
  have h1 : outPortProgram.run = outPort := funext outPortProgram_run
  have h2 : backPortProgram.run = backPort := funext backPortProgram_run
  simp only [graftPortsProgram, appP_run, consP_run, Program.comp_run, Program.fanout_run, constant_run,
    mapFramedList_run, reverseFramedList_run, h1, h2]
  rw [graftPorts_eq]

/-- The links of a grafted decoder. -/
def gLinks (g : Program I GraftedDecoder eI graftBits) : Program I (List StripLink) eI linksB :=
  (projectFirst linksB _).comp ((projectSecond NB _).comp ((projectSecond BB _).comp (graftTupleProgram.comp g)))
/-- The decoder of a grafted decoder. -/
def gDec (g : Program I GraftedDecoder eI graftBits) : Program I ℕ eI NB :=
  (projectFirst NB NB).comp ((projectSecond linksB _).comp ((projectSecond NB _).comp
    ((projectSecond BB _).comp (graftTupleProgram.comp g))))
/-- The input of a grafted decoder. -/
def gInput (g : Program I GraftedDecoder eI graftBits) : Program I ℕ eI NB :=
  (projectSecond NB NB).comp ((projectSecond linksB _).comp ((projectSecond NB _).comp
    ((projectSecond BB _).comp (graftTupleProgram.comp g))))

/-- Running the program `gLinks g` on `i` returns `(g.run i).links`. -/
@[simp] theorem gLinks_run (g : Program I GraftedDecoder eI graftBits) (i : I) : (gLinks g).run i = (g.run i).links := by
  simp [gLinks, graftTuple]
/-- Running the program `gDec g` on `i` returns `(g.run i).decoder`. -/
@[simp] theorem gDec_run (g : Program I GraftedDecoder eI graftBits) (i : I) : (gDec g).run i = (g.run i).decoder := by
  simp [gDec, graftTuple]
/-- Running the program `gInput g` on `i` returns `(g.run i).input`. -/
@[simp] theorem gInput_run (g : Program I GraftedDecoder eI graftBits) (i : I) : (gInput g).run i = (g.run i).input := by
  simp [gInput, graftTuple]

/-- The shore of a root tree. -/
def tShore (t : Program I RootTree eI rootTreeBits) : Program I Bool eI BB :=
  (projectFirst BB _).comp (treeTupleProgram.comp t)
/-- The legs of a root tree. -/
def tLegs (t : Program I RootTree eI rootTreeBits) : Program I (List ℕ) eI (listBitEncoding NB) :=
  (projectFirst (listBitEncoding NB) _).comp ((projectSecond BB _).comp (treeTupleProgram.comp t))
/-- The grafts of a root tree. -/
def tGrafts (t : Program I RootTree eI rootTreeBits) : Program I (List GraftedDecoder) eI (listBitEncoding graftBits) :=
  (projectSecond (listBitEncoding NB) _).comp ((projectSecond BB _).comp (treeTupleProgram.comp t))

/-- Running the program `tShore t` on `i` returns `(t.run i).shore`. -/
@[simp] theorem tShore_run (t : Program I RootTree eI rootTreeBits) (i : I) : (tShore t).run i = (t.run i).shore := by
  simp [tShore, treeTuple]
/-- Running the program `tLegs t` on `i` returns `(t.run i).legs`. -/
@[simp] theorem tLegs_run (t : Program I RootTree eI rootTreeBits) (i : I) : (tLegs t).run i = (t.run i).legs := by
  simp [tLegs, treeTuple]
/-- Running the program `tGrafts t` on `i` returns `(t.run i).grafts`. -/
@[simp] theorem tGrafts_run (t : Program I RootTree eI rootTreeBits) (i : I) : (tGrafts t).run i = (t.run i).grafts := by
  simp [tGrafts, treeTuple]

end Graft

/-- The contour ports of a grafted decoder. -/
def graftPortsOfProgram : Program GraftedDecoder (List (ℕ × Bool)) graftBits RB :=
  graftPortsProgram (gLinks (Program.identity graftBits)) (gInput (Program.identity graftBits))

/-- Running the program `graftPortsOfProgram` on `g` returns `graftPorts g.links g.input`. -/
@[simp] theorem graftPortsOfProgram_run (g : GraftedDecoder) : graftPortsOfProgram.run g = graftPorts g.links g.input := by
  simp [graftPortsOfProgram]

/-- **The contour ports of a root tree**, leg after leg. -/
def portsP {I : Type} {eI : BitEncoding I} (t : Program I RootTree eI rootTreeBits) : Program I (List (ℕ × Bool)) eI RB :=
  (flattenFramedList PortB).comp ((mapFramedList graftPortsOfProgram).comp (tGrafts t))

/-- Running the program `portsP t` on `i` returns `(t.run i).ports`. -/
@[simp] theorem portsProgram_run {I : Type} {eI : BitEncoding I} (t : Program I RootTree eI rootTreeBits) (i : I) :
    (portsP t).run i = (t.run i).ports := by
  have h : graftPortsOfProgram.run = fun g => graftPorts g.links g.input := funext graftPortsOfProgram_run
  simp only [portsP, Program.comp_run, mapFramedList_run, flattenFramedList_run, tGrafts_run, h, RootTree.ports,
    List.flatMap_def]

/-! ## The port lists of the words of the owner -/

/-- The input of the island words: the strand leg ribbon and the tree. -/
abbrev LegTree := ℕ × RootTree
/-- The encoding of the input of the island words. -/
abbrev legTreeB : BitEncoding LegTree := prodBitEncoding NB rootTreeBits
/-- The encoding of a list of port lists. -/
abbrev rLB : BitEncoding (List (List (ℕ × Bool))) := listBitEncoding RB

/-- The strand leg ribbon. -/
def ltL : Program LegTree ℕ legTreeB NB := projectFirst NB rootTreeBits
/-- The tree. -/
def ltT : Program LegTree RootTree legTreeB rootTreeBits := projectSecond NB rootTreeBits

/-- A port at the strand leg ribbon. -/
def lPort (b : Bool) : Program LegTree (ℕ × Bool) legTreeB PortB := ltL.fanout (constant _ BB b)

/-- **The port lists of the first ten words of the owner.** -/
def baseListsProgram : Program LegTree (List (List (ℕ × Bool))) legTreeB rLB :=
  let P := portsP ltT
  let empty : Program LegTree (List (ℕ × Bool)) legTreeB RB := constant _ RB []
  let w5 : Program LegTree (List (ℕ × Bool)) legTreeB RB :=
    consP (lPort false) (appP P (consP (lPort true)
      ((mapFramedList ((projectFirst NB BB).fanout ((ofFiniteDomain BB BB not).comp (projectSecond NB BB)))).comp
        ((reverseFramedList PortB).comp P))))
  let legs : Program LegTree (List (ℕ × Bool)) legTreeB RB :=
    (mapFramedList ((Program.identity NB).fanout (constant _ BB true))).comp (tLegs ltT)
  consP empty (consP (singleProgram (lPort false)) (consP (singleProgram (lPort true))
    (consP (consP (lPort true) (singleProgram (lPort false))) (consP P (consP w5
      (consP (appP P (singleProgram (lPort false))) (consP (consP (lPort true) (consP (lPort false) P))
        (consP (consP (lPort true) (consP (lPort false) (appP P (singleProgram (lPort true)))))
          (singleProgram legs)))))))))

/-- Running the program `baseListsProgram` on `(ℓ, t)` returns `baseLists ℓ t`. -/
theorem baseListsProgram_run (ℓ : ℕ) (t : RootTree) : baseListsProgram.run (ℓ, t) = baseLists ℓ t := by
  simp [baseListsProgram, baseLists, ltL, ltT, lPort, ReplayTable.negCross, ofFiniteDomain_run, List.map_reverse]

/-- The port lists of the four words of a strip. -/
def stripListsProgram : Program (StripLink × ℕ) (List (List (ℕ × Bool))) (prodBitEncoding LinkB NB) rLB :=
  let l : Program (StripLink × ℕ) StripLink (prodBitEncoding LinkB NB) LinkB := projectFirst LinkB NB
  let ℓ : Program (StripLink × ℕ) ℕ (prodBitEncoding LinkB NB) NB := projectSecond LinkB NB
  let fr : Program (StripLink × ℕ) Bool (prodBitEncoding LinkB NB) BB :=
    (projectSecond NB BB).comp ((projectSecond NB _).comp ((projectSecond NB _).comp l))
  let y : Program (StripLink × ℕ) ℕ (prodBitEncoding LinkB NB) NB := (projectFirst NB _).comp l
  let yNot : Program (StripLink × ℕ) (ℕ × Bool) (prodBitEncoding LinkB NB) PortB :=
    y.fanout ((ofFiniteDomain BB BB not).comp fr)
  let yFr : Program (StripLink × ℕ) (ℕ × Bool) (prodBitEncoding LinkB NB) PortB := y.fanout fr
  let lF : Program (StripLink × ℕ) (ℕ × Bool) (prodBitEncoding LinkB NB) PortB := ℓ.fanout (constant _ BB false)
  let lT : Program (StripLink × ℕ) (ℕ × Bool) (prodBitEncoding LinkB NB) PortB := ℓ.fanout (constant _ BB true)
  consP (consP lF (consP yNot (consP lT (singleProgram yFr))))
    (consP (consP yNot (consP lT (singleProgram yFr))) (consP (singleProgram yNot) (singleProgram (singleProgram yFr))))

/-- Running the program `stripListsProgram` on `(l, ℓ)` returns `stripLists ℓ l`. -/
@[simp] theorem stripListsProgram_run (l : StripLink) (ℓ : ℕ) : stripListsProgram.run (l, ℓ) = stripLists ℓ l := by
  simp [stripListsProgram, stripLists, ofFiniteDomain_run]

/-- The port lists of the words of a branch. -/
def branchListsProgram : Program (GraftedDecoder × ℕ) (List (List (ℕ × Bool))) (prodBitEncoding graftBits NB) rLB :=
  let g : Program (GraftedDecoder × ℕ) GraftedDecoder (prodBitEncoding graftBits NB) graftBits :=
    projectFirst graftBits NB
  let ℓ : Program (GraftedDecoder × ℕ) ℕ (prodBitEncoding graftBits NB) NB := projectSecond graftBits NB
  let input : Program (GraftedDecoder × ℕ) (ℕ × Bool) (prodBitEncoding graftBits NB) PortB :=
    (gInput g).fanout (constant _ BB false)
  appP ((flattenFramedList RB).comp ((mapFramedList stripListsProgram).comp
      ((attachRetainedToFramedList LinkB NB).comp ((gLinks g).fanout ℓ))))
    (consP (consP input (singleProgram (ℓ.fanout (constant _ BB false)))) (singleProgram (singleProgram input)))

/-- Running the program `branchListsProgram` on `(g, ℓ)` returns `branchLists ℓ g.links g.input`. -/
@[simp] theorem branchListsProgram_run (g : GraftedDecoder) (ℓ : ℕ) :
    branchListsProgram.run (g, ℓ) = branchLists ℓ g.links g.input := by
  have h : stripListsProgram.run = fun p => stripLists p.2 p.1 := funext fun p => stripListsProgram_run p.1 p.2
  simp only [branchListsProgram, appP_run, consP_run, singleProgram_run, Program.comp_run, Program.fanout_run, constant_run,
    flattenFramedList_run, mapFramedList_run, attachRetainedToFramedList_run, gLinks_run, gInput_run,
    projectFirst_run, projectSecond_run, h, List.map_map, branchLists, List.flatMap_def]
  rfl

/-- The port lists of the words of the branches of a tree. -/
def branchesListsProgram : Program LegTree (List (List (ℕ × Bool))) legTreeB rLB :=
  (flattenFramedList RB).comp ((mapFramedList branchListsProgram).comp
    ((attachRetainedToFramedList graftBits NB).comp ((tGrafts ltT).fanout ltL)))

/-- Running the program `branchesListsProgram` on `(ℓ, t)` returns `t.grafts.flatMap fun g => branchLists
ℓ g.links g.input`. -/
theorem branchesListsProgram_run (ℓ : ℕ) (t : RootTree) :
    branchesListsProgram.run (ℓ, t) = t.grafts.flatMap fun g => branchLists ℓ g.links g.input := by
  have h : branchListsProgram.run = fun p => branchLists p.2 p.1.links p.1.input := funext fun p => branchListsProgram_run p.1 p.2
  simp only [branchesListsProgram, Program.comp_run, Program.fanout_run, flattenFramedList_run, mapFramedList_run,
    attachRetainedToFramedList_run, tGrafts_run, h, List.map_map, List.flatMap_def, ltL, ltT,
    projectFirst_run, projectSecond_run]
  rfl

/-- **The port lists of all words of the owner.** -/
def islandListsProgram : Program LegTree (List (List (ℕ × Bool))) legTreeB rLB := appP baseListsProgram branchesListsProgram

/-- Running the program `islandListsProgram` on `(ℓ, t)` returns `islandLists ℓ t`. -/
theorem islandListsProgram_run (ℓ : ℕ) (t : RootTree) : islandListsProgram.run (ℓ, t) = islandLists ℓ t := by
  simp only [islandListsProgram, appP_run, baseListsProgram_run, branchesListsProgram_run, islandLists]

/-! ## The port lists of the enlarged ports -/

/-- The enlarged port of a leg at the strand leg ribbon. -/
def enlargedLegProgram {I : Type} {eI : BitEncoding I} (ℓ : Program I ℕ eI NB) : Program I (List (ℕ × Bool)) eI RB :=
  consP (ℓ.fanout (constant _ BB true)) (consP (ℓ.fanout (constant _ BB true)) (singleProgram (ℓ.fanout (constant _ BB false))))

/-- Running the program `enlargedLegProgram ℓ` on `i` returns `enlargedLegPorts (ℓ.run i)`. -/
@[simp] theorem enlargedLegProgram_run {I : Type} {eI : BitEncoding I} (ℓ : Program I ℕ eI NB) (i : I) :
    (enlargedLegProgram ℓ).run i = enlargedLegPorts (ℓ.run i) := by
  simp [enlargedLegProgram, enlargedLegPorts]

/-- The target of the strip coupon of a strip on the enlarged port. -/
def stripOutListProgram : Program (StripLink × ℕ) (List (ℕ × Bool)) (prodBitEncoding LinkB NB) RB :=
  let l : Program (StripLink × ℕ) StripLink (prodBitEncoding LinkB NB) LinkB := projectFirst LinkB NB
  let ℓ : Program (StripLink × ℕ) ℕ (prodBitEncoding LinkB NB) NB := projectSecond LinkB NB
  let fr : Program (StripLink × ℕ) Bool (prodBitEncoding LinkB NB) BB :=
    (projectSecond NB BB).comp ((projectSecond NB _).comp ((projectSecond NB _).comp l))
  let y : Program (StripLink × ℕ) ℕ (prodBitEncoding LinkB NB) NB := (projectFirst NB _).comp l
  consP (y.fanout ((ofFiniteDomain BB BB not).comp fr)) (appP (enlargedLegProgram ℓ) (singleProgram (y.fanout fr)))

/-- Running the program `stripOutListProgram` on `(l, ℓ)` returns `[(l.1, !l.2.2.2)] ++ (enlargedLegPorts
ℓ ++ [(l.1, l.2.2.2)])`. -/
@[simp] theorem stripOutListProgram_run (l : StripLink) (ℓ : ℕ) :
    stripOutListProgram.run (l, ℓ) = [(l.1, !l.2.2.2)] ++ (enlargedLegPorts ℓ ++ [(l.1, l.2.2.2)]) := by
  simp [stripOutListProgram, ofFiniteDomain_run]

/-- The port lists of the enlarged ports of a branch. -/
def enlargedBranchListsProgram : Program (GraftedDecoder × ℕ) (List (List (ℕ × Bool))) (prodBitEncoding graftBits NB)
    rLB :=
  let g : Program (GraftedDecoder × ℕ) GraftedDecoder (prodBitEncoding graftBits NB) graftBits :=
    projectFirst graftBits NB
  let ℓ : Program (GraftedDecoder × ℕ) ℕ (prodBitEncoding graftBits NB) NB := projectSecond graftBits NB
  appP ((mapFramedList stripOutListProgram).comp ((attachRetainedToFramedList LinkB NB).comp ((gLinks g).fanout ℓ)))
    (singleProgram (consP (ℓ.fanout (constant _ BB true)) (consP ((gInput g).fanout (constant _ BB false))
      (singleProgram (ℓ.fanout (constant _ BB false))))))

/-- Running the program `enlargedBranchListsProgram` on `(g, ℓ)` returns `enlargedBranchLists ℓ g.links
g.input`. -/
@[simp] theorem enlargedBranchListsProgram_run (g : GraftedDecoder) (ℓ : ℕ) :
    enlargedBranchListsProgram.run (g, ℓ) = enlargedBranchLists ℓ g.links g.input := by
  have h : stripOutListProgram.run = fun p => [(p.1.1, !p.1.2.2.2)] ++ (enlargedLegPorts p.2 ++ [(p.1.1, p.1.2.2.2)]) :=
    funext fun p => stripOutListProgram_run p.1 p.2
  simp only [enlargedBranchListsProgram, appP_run, consP_run, singleProgram_run, Program.comp_run, Program.fanout_run,
    constant_run, mapFramedList_run, attachRetainedToFramedList_run, gLinks_run, gInput_run, projectFirst_run,
    projectSecond_run, h, List.map_map, enlargedBranchLists]
  rfl

/-- **The port lists of the enlarged ports of the owner.** -/
def enlargedListsProgram : Program LegTree (List (List (ℕ × Bool))) legTreeB rLB :=
  consP (enlargedLegProgram ltL) (consP (appP (enlargedLegProgram ltL) (enlargedLegProgram ltL))
    ((flattenFramedList RB).comp ((mapFramedList enlargedBranchListsProgram).comp
      ((attachRetainedToFramedList graftBits NB).comp ((tGrafts ltT).fanout ltL)))))

/-- Running the program `enlargedListsProgram` on `(ℓ, t)` returns `enlargedLists ℓ t`. -/
theorem enlargedListsProgram_run (ℓ : ℕ) (t : RootTree) : enlargedListsProgram.run (ℓ, t) = enlargedLists ℓ t := by
  have h2 : enlargedBranchListsProgram.run = fun p => enlargedBranchLists p.2 p.1.links p.1.input :=
    funext fun p => enlargedBranchListsProgram_run p.1 p.2
  simp only [enlargedListsProgram, consP_run, appP_run, Program.comp_run, Program.fanout_run, flattenFramedList_run,
    mapFramedList_run, attachRetainedToFramedList_run, tGrafts_run, enlargedLegProgram_run, h2, List.map_map,
    enlargedLists, ltL, ltT, projectFirst_run, projectSecond_run, List.flatMap_def, List.cons_append,
    List.singleton_append, List.nil_append]
  rfl

/-! ## The words of the enlarged owner -/

/-- The input of the writer of the owner: the length of the word program, the letter of the current, the strand leg
ribbon, the tree and the ribbon table. -/
abbrev OwnIn := (ℕ × ℕ) × (LegTree × List (ℕ × ℕ))

/-- The encoding of the input of the writer of the owner. -/
abbrev OwnInB : BitEncoding OwnIn := prodBitEncoding (prodBitEncoding NB NB) (prodBitEncoding legTreeB tableB)

/-- The fields of the input of the writer of the owner. -/
def oN : Program OwnIn ℕ OwnInB NB := (projectFirst NB NB).comp (projectFirst _ _)
/-- The letter of the current. -/
def oLetter : Program OwnIn ℕ OwnInB NB := (projectSecond NB NB).comp (projectFirst _ _)
/-- The strand leg ribbon and the tree. -/
def oLT : Program OwnIn LegTree OwnInB legTreeB := (projectFirst legTreeB tableB).comp (projectSecond _ _)
/-- The ribbon table. -/
def oTbl : Program OwnIn (List (ℕ × ℕ)) OwnInB tableB := (projectSecond legTreeB tableB).comp (projectSecond _ _)

/-- Running the program `oN` on `x` returns `x.1.1`. -/
@[simp] theorem oN_run (x : OwnIn) : oN.run x = x.1.1 := by simp [oN]
/-- Running the program `oLetter` on `x` returns `x.1.2`. -/
@[simp] theorem oLetter_run (x : OwnIn) : oLetter.run x = x.1.2 := by simp [oLetter]
/-- Running the program `oLT` on `x` returns `x.2.1`. -/
@[simp] theorem oLT_run (x : OwnIn) : oLT.run x = x.2.1 := by simp [oLT]
/-- Running the program `oTbl` on `x` returns `x.2.2`. -/
@[simp] theorem oTbl_run (x : OwnIn) : oTbl.run x = x.2.2 := by simp [oTbl]

/-- **The words of the plain owner**, written after the word program. -/
def islandProgramProgram : Program OwnIn WordProgram OwnInB WPB :=
  let n2 : Program OwnIn ℕ OwnInB NB := addP oN (constant _ NB 2)
  let lists : Program OwnIn (List (List (ℕ × Bool))) OwnInB rLB := islandListsProgram.comp oLT
  let seqIn : Program OwnIn SeqIn OwnInB seqInB := (n2.fanout lists).fanout oTbl
  consP (letterNodeP oLetter false) (consP (dualNodeP oN)
    (appP (crossSeqProgram.comp seqIn) (singleProgram (catNodeP oN (crossSeqAddrProgram.comp ((constant _ NB 3).fanout seqIn))))))

/-- Running the program `islandProgramProgram` on `((n, N), ((ℓ, t), tbl))` returns `islandProgram
(tableAddr tbl) n N ℓ t`. -/
theorem islandProgramProgram_run (n N ℓ : ℕ) (t : RootTree) (tbl : List (ℕ × ℕ)) :
    islandProgramProgram.run ((n, N), ((ℓ, t), tbl)) = islandProgram (tableAddr tbl) n N ℓ t := by
  simp only [islandProgramProgram, consP_run, appP_run, singleProgram_run, letterNodeP_run, dualNodeP_run, catNodeP_run,
    addP_run, Program.comp_run, Program.fanout_run, constant_run, oN_run, oLetter_run, oLT_run, oTbl_run,
    islandListsProgram_run, crossSeqProgram_run, crossSeqAddrProgram_run, islandProgram]
  rfl

/-- **The words of the enlarged owner**, written after the word program: the words of the plain owner, then the
words of the enlarged ports. -/
def islandProgramEP : Program OwnIn WordProgram OwnInB WPB :=
  let plain : Program OwnIn WordProgram OwnInB WPB := islandProgramProgram
  let start : Program OwnIn ℕ OwnInB NB := addP oN ((lengthFramedList wordNodeBits).comp plain)
  appP plain (crossSeqProgram.comp ((start.fanout (enlargedListsProgram.comp oLT)).fanout oTbl))

/-- Running the program `islandProgramEP` on `((n, N), ((ℓ, t), tbl))` returns `islandProgramE
(tableAddr tbl) n N ℓ t`. -/
theorem islandProgramEP_run (n N ℓ : ℕ) (t : RootTree) (tbl : List (ℕ × ℕ)) :
    islandProgramEP.run ((n, N), ((ℓ, t), tbl)) = islandProgramE (tableAddr tbl) n N ℓ t := by
  simp only [islandProgramEP, appP_run, addP_run, Program.comp_run, Program.fanout_run, lengthFramedList_run,
    oN_run, oLT_run, oTbl_run, enlargedListsProgram_run, crossSeqProgram_run, islandProgramProgram_run, islandProgramE]

end SymPlGH.Record.Direct.CoreProg
