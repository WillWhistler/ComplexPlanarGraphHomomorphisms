module

public import SymPlGH.Paper.Section14RecordProgramShadedPartsNorm
public import SymPlGH.Paper.Section14RecordProgramLeafFlags

/-!
# The parts of the shaded doubled leaf by machines (proof of Lemma 14.23)

The parts of the shaded doubled leaf (`Record.slParts`) are those of the shaded bigon, the tree of each closed end
being the closed tree of its tree and its graft (`closedWith`) before its normal form. Machines compute the side of
the leaf, the final digon, the two normal forms, the closed tree of the leaf, the tree of the hub, the program after
the normal forms and the removed crossings, on records of the shape of the run.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Complexity SymPlGH.Complexity.Structured
open SymPlGH.Record.Direct.CompileProg (ifProgram ifProgram_run)
open SymPlGH.Record.Direct.CoreProg (natProgram natProgram_run lengthProgram lengthProgram_run mapWithProgram mapWithProgram_run entProgram entProgram_run inProgram
  inProgram_run flatMapWithProgram flatMapWithProgram_run eqP eqP_run)
open SymPlGH.Evaluation.Odd.Record.EvenProg (getDP getDP_run singleProgram singleProgram_run appP appP_run addP addP_run
  notP notP_run)

/-- The disjunction of two tests. -/
def slOrP {J : Type} {eJ : BitEncoding J} (x y : Program J Bool eJ BB) : Program J Bool eJ BB :=
  ifProgram x (constant _ BB true) y

@[simp] theorem slOrP_run {J : Type} {eJ : BitEncoding J} (x y : Program J Bool eJ BB) (j : J) :
    (slOrP x y).run j = (x.run j || y.run j) := by
  simp only [slOrP, ifProgram_run, constant_run]; cases x.run j <;> rfl

section Parts

variable {I : Type} {eI : BitEncoding I} (r : Program I Record eI recordData) (d : Program I ℕ eI NB)

/-- The side of the leaf. -/
def slSideP : Program I Bool eI BB := shoreAtP r d

/-- The final digon. -/
def slFinalP : Program I Bool eI BB :=
  eqP (LP (graphP r) (LP (graphP r) (RP (graphP r) d))) (RP (graphP r) d)

@[simp] theorem slSideP_run (i : I) : (slSideP r d).run i = (r.run i).graph.slSide (d.run i) := by
  simp [slSideP, DartCode.slSide]

@[simp] theorem slFinalP_run (i : I) : (slFinalP r d).run i = (r.run i).graph.slFinal (d.run i) := by
  simp [slFinalP, DartCode.slFinal]

/-- **The closed tree of a tree and its graft.** -/
def closedWithP {J : Type} {eJ : BitEncoding J} (t g : Program J RTree eJ rtreeBits) : Program J RTree eJ rtreeBits :=
  rtreeP (appP (numsP [natProgram 0, natProgram 2]) (appP (rtreeCodeP t) (rtreeCodeP g))) (fun j => closedWith (t.run j) (g.run j))
    fun j => by simp [closedWith, RTree.code, RForest.code, RForest.length]

@[simp] theorem closedWithP_run {J : Type} {eJ : BitEncoding J} (t g : Program J RTree eJ rtreeBits) (j : J) :
    (closedWithP t g).run j = closedWith (t.run j) (g.run j) := rfl

/-- The tree of the left end before its normal form. -/
def slTxP : Program I RTree eI rtreeBits :=
  let tx : Program I RTree eI rtreeBits := (projectSecond NB rtreeBits).comp ((projectFirst vtreeBits LNB).comp
    (sbVxP r d))
  ifProgram (slOrP (notP (slSideP r d)) (slFinalP r d)) (closedWithP tx (sbXgP r d))
    (substCornerP.comp ((tx.fanout (sbCnameP r (sbPP r d))).fanout (sbXgP r d)))

/-- The tree of the right end before its normal form. -/
def slTyP : Program I RTree eI rtreeBits :=
  let ty : Program I RTree eI rtreeBits := (projectSecond NB rtreeBits).comp ((projectFirst vtreeBits LNB).comp
    (sbVyP r d))
  ifProgram (slOrP (slSideP r d) (slFinalP r d)) (closedWithP ty (sbYgP r d))
    (substCornerP.comp ((ty.fanout (sbCnameP r (sbQP r d))).fanout (sbYgP r d)))

/-- The normal form of the tree of the left end. -/
def slNxP : Program I (RTree × NormS × List NormStep) eI normOutBits :=
  normTreeP.comp ((slTxP r d).fanout ((sbSLL2P r d).fanout (addP (addP (sb2bP r) (natProgram 1)) (lengthProgram (sbSL1P r d)))))

/-- The normal form of the tree of the right end. -/
def slNyP : Program I (RTree × NormS × List NormStep) eI normOutBits :=
  normTreeP.comp ((slTyP r d).fanout ((projectFirst normSBits _).comp ((projectSecond rtreeBits _).comp (slNxP r d))))

variable (i : I) (hs : (r.run i).graph.count ≤ (r.run i).graph.left.length + 1)
include hs

theorem slTxP_run : (slTxP r d).run i =
    (if (r.run i).graph.slClosedX (d.run i) then closedWith ((r.run i).sbParts (d.run i)).vx.1.2
      ((r.run i).sbParts (d.run i)).xg
    else RTree.sbSubstCorner ((r.run i).graph.sbCname ((r.run i).graph.sbP (d.run i)))
      ((r.run i).sbParts (d.run i)).xg ((r.run i).sbParts (d.run i)).vx.1.2) := by
  simp only [slTxP, ifProgram_run, slOrP_run, notP_run, slSideP_run, slFinalP_run, closedWithP_run, Program.comp_run,
    Function.comp_apply, projectSecond_run, projectFirst_run, sbVxP_run r d i hs, sbXgP_run, Program.fanout_run,
    sbCnameP_run, sbPP_run, substCornerP_run, DartCode.slClosedX]
  split_ifs <;> simp_all

theorem slTyP_run : (slTyP r d).run i =
    (if (r.run i).graph.slClosedY (d.run i) then closedWith ((r.run i).sbParts (d.run i)).vy.1.2
      ((r.run i).sbParts (d.run i)).yg
    else RTree.sbSubstCorner ((r.run i).graph.sbCname ((r.run i).graph.sbQ (d.run i)))
      ((r.run i).sbParts (d.run i)).yg ((r.run i).sbParts (d.run i)).vy.1.2) := by
  simp only [slTyP, ifProgram_run, slOrP_run, slSideP_run, slFinalP_run, closedWithP_run, Program.comp_run,
    Function.comp_apply, projectSecond_run, projectFirst_run, sbVyP_run r d i hs, sbYgP_run, Program.fanout_run,
    sbCnameP_run, sbQP_run, substCornerP_run, DartCode.slClosedY]
  split_ifs <;> simp_all

theorem slNxP_run : (slNxP r d).run i = ((r.run i).slParts (d.run i)).nx := by
  have e : ((r.run i).slParts (d.run i)).nx =
      (if (r.run i).graph.slClosedX (d.run i) then closedWith ((r.run i).sbParts (d.run i)).vx.1.2
        ((r.run i).sbParts (d.run i)).xg
      else RTree.sbSubstCorner ((r.run i).graph.sbCname ((r.run i).graph.sbP (d.run i)))
        ((r.run i).sbParts (d.run i)).xg ((r.run i).sbParts (d.run i)).vx.1.2).norm
        (((r.run i).sbParts (d.run i)).sLL.2,
          2 * (r.run i).sbKeyBound + 1 + ((r.run i).sbParts (d.run i)).sL.1.length) := rfl
  rw [e, ← slTxP_run r d i hs, ← sbSLL_run, ← sbSL_run]
  simp only [slNxP, Program.comp_run, Function.comp_apply, Program.fanout_run, normTreeP_run, addP_run, sb2bP,
    keyBoundP_run, natProgram_run, lengthProgram_run, sbKeyBound_eq_keyBound]
  congr 3
  omega

theorem slNyP_run : (slNyP r d).run i = ((r.run i).slParts (d.run i)).ny := by
  have e : ((r.run i).slParts (d.run i)).ny =
      (if (r.run i).graph.slClosedY (d.run i) then closedWith ((r.run i).sbParts (d.run i)).vy.1.2
        ((r.run i).sbParts (d.run i)).yg
      else RTree.sbSubstCorner ((r.run i).graph.sbCname ((r.run i).graph.sbQ (d.run i)))
        ((r.run i).sbParts (d.run i)).yg ((r.run i).sbParts (d.run i)).vy.1.2).norm
        ((r.run i).slParts (d.run i)).nx.2.1 := rfl
  rw [e, ← slTyP_run r d i hs, ← slNxP_run r d i hs]
  simp only [slNyP, Program.comp_run, Function.comp_apply, Program.fanout_run, normTreeP_run, projectFirst_run,
    projectSecond_run]

end Parts

end SymPlGH.Paper.Section14Record
