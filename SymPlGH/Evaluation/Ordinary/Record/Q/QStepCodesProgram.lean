module

public import SymPlGH.Evaluation.Ordinary.Record.Q.QStepCodes

/-!
# The coded layers of the steps as programs

See Lemmas 17.26 and 17.27. The coded
layers of the copies, rotations and reflections (`qCopyCodesProgram`, `qRotCodesProgram`, `qFlipCodesProgram`), of the comparison
(`qCmpCodesProgram`), of the test (`qTestCodesProgram`) and of the last comparison and test (`qLastCmpCodesProgram`, `qLastTestCodesProgram`)
are computed from the slots and labelled atoms of a prefix state and the legs of its word by costed programs, built
from maps over lists; the rotation reads every leg with the legs after it (`qRotCapsProgram_run`, `tailsMap_eq_mapIdx`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

open SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Evaluation.Odd.Record Strand LabelProp

section Runs

/-- The first projection program computes the first projection. -/
theorem projectFirst_run_fun {X Y : Type} (xb : BitEncoding X) (yb : BitEncoding Y) :
    (projectFirst xb yb).run = Prod.fst := funext fun _ => projectFirst_run xb yb _

/-- The second projection program computes the second projection. -/
theorem projectSecond_run_fun {X Y : Type} (xb : BitEncoding X) (yb : BitEncoding Y) :
    (projectSecond xb yb).run = Prod.snd := funext fun _ => projectSecond_run xb yb _

/-- A composed program computes the composite function. -/
theorem comp_run_fun {X Y Z : Type} {xb : BitEncoding X} {yb : BitEncoding Y} {zb : BitEncoding Z}
    (f : Program Y Z yb zb) (g : Program X Y xb yb) : (f.comp g).run = fun x => f.run (g.run x) :=
  funext fun _ => Program.comp_run f g _

/-- A fanout program computes the pair of functions. -/
theorem fanout_run_fun {X Y Z : Type} {xb : BitEncoding X} {yb : BitEncoding Y} {zb : BitEncoding Z}
    (f : Program X Y xb yb) (g : Program X Z xb zb) : (f.fanout g).run = fun x => (f.run x, g.run x) :=
  funext fun _ => Program.fanout_run f g _

end Runs

section Generic

variable {nA nL nC : ℕ}

/-- Bits of a code. -/
abbrev qCodeEnc (nA nL nC : ℕ) : BitEncoding (QCode nA nL nC) :=
  prodBitEncoding boolBitEncoding (refAtomLBits (nA + nL) nC)

/-- Bits of a leg. -/
abbrev qLegBits (nL nC : ℕ) : BitEncoding (QLeg nL nC) :=
  prodBitEncoding natBitEncoding (prodBitEncoding (finBitEncoding nL) (labRefBits nC))

/-- Bits of a coded layer. -/
abbrev qCodedBits (nA nL nC : ℕ) : BitEncoding (ℕ × QCode nA nL nC) :=
  prodBitEncoding natBitEncoding (qCodeEnc nA nL nC)

/-- Bits of a slot with a labelled atom. -/
abbrev qSlotBits (nA nC : ℕ) : BitEncoding (ℕ × (Fin nA × TagRefsL nC)) :=
  prodBitEncoding natBitEncoding (refAtomLBits nA nC)

/-- A map over slotted entries with a retained value. -/
def qSlotMapProgram {X Y Z : Type} {xb : BitEncoding X} {yb : BitEncoding Y} {zb : BitEncoding Z}
    (f : Program (X × Y) Z (prodBitEncoding xb yb) zb) :
    Program (X × List (ℕ × Y)) (List (ℕ × Z)) (prodBitEncoding xb (listBitEncoding (prodBitEncoding natBitEncoding yb)))
      (listBitEncoding (prodBitEncoding natBitEncoding zb)) :=
  retainedWordRow (((projectFirst natBitEncoding yb).comp (projectSecond xb (prodBitEncoding natBitEncoding yb))).fanout
    (f.comp ((projectFirst xb (prodBitEncoding natBitEncoding yb)).fanout
      ((projectSecond natBitEncoding yb).comp (projectSecond xb (prodBitEncoding natBitEncoding yb))))))

/-- The slot map program maps the slots. -/
theorem qSlotMapProgram_run {X Y Z : Type} {xb : BitEncoding X} {yb : BitEncoding Y} {zb : BitEncoding Z}
    (f : Program (X × Y) Z (prodBitEncoding xb yb) zb) (x : X) (L : List (ℕ × Y)) :
    (qSlotMapProgram f).run (x, L) = L.map fun l => (l.1, f.run (x, l.2)) := by
  simp [qSlotMapProgram, retainedWordRow_run]

/-- Slots moved by a number, as a program. -/
def shiftSlotsProgram {X : Type} (xb : BitEncoding X) :
    Program (ℕ × List (ℕ × X)) (List (ℕ × X)) (prodBitEncoding natBitEncoding
      (listBitEncoding (prodBitEncoding natBitEncoding xb))) (listBitEncoding (prodBitEncoding natBitEncoding xb)) :=
  retainedWordRow ((add.comp ((projectFirst natBitEncoding (prodBitEncoding natBitEncoding xb)).fanout
    ((projectFirst natBitEncoding xb).comp (projectSecond natBitEncoding (prodBitEncoding natBitEncoding xb))))).fanout
    ((projectSecond natBitEncoding xb).comp (projectSecond natBitEncoding (prodBitEncoding natBitEncoding xb))))

/-- The slot shift program shifts the slots. -/
theorem shiftSlotsProgram_run {X : Type} (xb : BitEncoding X) (k : ℕ) (L : List (ℕ × X)) :
    (shiftSlotsProgram xb).run (k, L) = shiftSlots k L := by
  simp [shiftSlotsProgram, retainedWordRow_run, shiftSlots]

/-- The reflection of coded layers as a program. -/
def qFlipCodesProgram {X : Type} (xb : BitEncoding X) :
    Program (List (ℕ × (Bool × X))) (List (ℕ × (Bool × X)))
      (listBitEncoding (prodBitEncoding natBitEncoding (prodBitEncoding boolBitEncoding xb)))
      (listBitEncoding (prodBitEncoding natBitEncoding (prodBitEncoding boolBitEncoding xb))) :=
  let B := prodBitEncoding boolBitEncoding xb
  (mapFramedList ((projectFirst natBitEncoding B).fanout
    (((ofFiniteDomain boolBitEncoding boolBitEncoding not).comp
      ((projectFirst boolBitEncoding xb).comp (projectSecond natBitEncoding B))).fanout
      ((projectSecond boolBitEncoding xb).comp (projectSecond natBitEncoding B))))).comp
    (reverseFramedList (prodBitEncoding natBitEncoding B))

/-- The flip program flips the codes. -/
theorem qFlipCodesProgram_run {X : Type} (xb : BitEncoding X) (L : List (ℕ × (Bool × X))) :
    (qFlipCodesProgram xb).run L = qFlipCodes L := by
  simp [qFlipCodesProgram, qFlipCodes, reverseFramedList_run]

/-- A labelled coupon as a labelled atom of a step, as a program. -/
def qLiftAtomProgram : Program (Fin nA × TagRefsL nC) (QCodeAtom nA nL nC) (refAtomLBits nA nC) (refAtomLBits (nA + nL) nC) :=
  ((ofFiniteDomain (finBitEncoding nA) (finBitEncoding (nA + nL)) (Fin.castAdd nL)).comp
    (projectFirst (finBitEncoding nA) (tagRefsLBits nC))).fanout (projectSecond (finBitEncoding nA) (tagRefsLBits nC))

/-- The lift program lifts an atom. -/
theorem qLiftAtomProgram_run (a : Fin nA × TagRefsL nC) : (qLiftAtomProgram (nL := nL)).run a = qLiftAtom a := by
  simp [qLiftAtomProgram, qLiftAtom]

/-- The copy of a labelled atom reading a tuple, as a program. -/
def qWhichAtomProgram (b : Bool) : Program (Fin nA × TagRefsL nC) (Fin nA × TagRefsL nC) (refAtomLBits nA nC)
    (refAtomLBits nA nC) :=
  (projectFirst (finBitEncoding nA) (tagRefsLBits nC)).fanout
    ((whichRefsLProg b).comp (projectSecond (finBitEncoding nA) (tagRefsLBits nC)))

/-- The selection program selects an atom. -/
theorem qWhichAtomProgram_run (b : Bool) (a : Fin nA × TagRefsL nC) : (qWhichAtomProgram b).run a = qWhichAtom b a := by
  simp [qWhichAtomProgram, qWhichAtom, whichRefsLProg_run]

/-- A labelled atom with label references put before those of the wires to its left, as a program. -/
def qPrependAtomProgram : Program (List (LabRef nC) × (Fin nA × TagRefsL nC)) (Fin nA × TagRefsL nC)
    (prodBitEncoding (listBitEncoding (labRefBits nC)) (refAtomLBits nA nC)) (refAtomLBits nA nC) := by
  let LB := listBitEncoding (labRefBits nC)
  let AB := refAtomLBits nA nC
  let RB := prodBitEncoding LB LB
  let ctx := projectFirst LB AB
  let a := projectSecond LB AB
  let c := (projectFirst (finBitEncoding nA) (tagRefsLBits nC)).comp a
  let refs := (projectSecond (finBitEncoding nA) (tagRefsLBits nC)).comp a
  let tr := (projectFirst tagRefsBits RB).comp refs
  let left := (projectFirst LB LB).comp ((projectSecond tagRefsBits RB).comp refs)
  let inp := (projectSecond LB LB).comp ((projectSecond tagRefsBits RB).comp refs)
  exact c.fanout (tr.fanout (((appendFramedList (labRefBits nC)).comp (ctx.fanout left)).fanout inp))

/-- The prepend program prepends a context to an atom. -/
theorem qPrependAtomProgram_run (ctx : List (LabRef nC)) (a : Fin nA × TagRefsL nC) :
    (qPrependAtomProgram).run (ctx, a) = qPrependAtom ctx a := by
  simp [qPrependAtomProgram, qPrependAtom, appendFramedList_run]

/-- The coded layers of a copy, its atoms changed by a program, as a program. -/
def qCopyCodesProgram (f : Program (Fin nA × TagRefsL nC) (Fin nA × TagRefsL nC) (refAtomLBits nA nC) (refAtomLBits nA nC)) :
    Program (List (ℕ × (Fin nA × TagRefsL nC))) (List (ℕ × QCode nA nL nC))
      (listBitEncoding (qSlotBits nA nC)) (listBitEncoding (qCodedBits nA nL nC)) :=
  mapFramedList ((projectFirst natBitEncoding (refAtomLBits nA nC)).fanout
    ((constant (qSlotBits nA nC) boolBitEncoding false).fanout
      ((qLiftAtomProgram (nL := nL)).comp (f.comp (projectSecond natBitEncoding (refAtomLBits nA nC))))))

/-- The copy codes program maps the atoms of the codes. -/
theorem qCopyCodesProgram_run (f : Program (Fin nA × TagRefsL nC) (Fin nA × TagRefsL nC) (refAtomLBits nA nC)
    (refAtomLBits nA nC)) (P : List (ℕ × (Fin nA × TagRefsL nC))) :
    (qCopyCodesProgram (nL := nL) f).run P = qCopyCodes f.run P := by
  simp [qCopyCodesProgram, qCopyCodes, qLiftAtomProgram_run]

/-- The coded layers of a copy with label references put before those of the wires to the left of its atoms, as a
program. -/
def qCopyCtxCodesProgram (b : Bool) :
    Program (List (LabRef nC) × List (ℕ × (Fin nA × TagRefsL nC))) (List (ℕ × QCode nA nL nC))
      (prodBitEncoding (listBitEncoding (labRefBits nC)) (listBitEncoding (qSlotBits nA nC)))
      (listBitEncoding (qCodedBits nA nL nC)) :=
  let LB := listBitEncoding (labRefBits nC)
  let AB := refAtomLBits nA nC
  qSlotMapProgram ((constant (prodBitEncoding LB AB) boolBitEncoding false).fanout
    ((qLiftAtomProgram (nL := nL)).comp (qPrependAtomProgram.comp ((projectFirst LB AB).fanout
      ((qWhichAtomProgram b).comp (projectSecond LB AB))))))

/-- The copy codes program with context. -/
theorem qCopyCtxCodesProgram_run (b : Bool) (ctx : List (LabRef nC)) (P : List (ℕ × (Fin nA × TagRefsL nC))) :
    (qCopyCtxCodesProgram (nL := nL) b).run (ctx, P) = qCopyCodes (fun a => qPrependAtom ctx (qWhichAtom b a)) P := by
  simp only [qCopyCtxCodesProgram, qSlotMapProgram_run, qCopyCodes]
  refine List.map_congr_left fun p _ => ?_
  simp [qLiftAtomProgram_run, qPrependAtomProgram_run, qWhichAtomProgram_run]

/-- The cup of a letter with labelled references, as a program. -/
def qCupAtomProgram : Program (List (LabRef nC) × (Fin nL × LabRef nC)) (QCodeAtom nA nL nC)
    (prodBitEncoding (listBitEncoding (labRefBits nC)) (prodBitEncoding (finBitEncoding nL) (labRefBits nC)))
    (refAtomLBits (nA + nL) nC) := by
  let LB := listBitEncoding (labRefBits nC)
  let GB := prodBitEncoding (finBitEncoding nL) (labRefBits nC)
  let I := prodBitEncoding LB GB
  let ctx := projectFirst LB GB
  let c := (projectFirst (finBitEncoding nL) (labRefBits nC)).comp (projectSecond LB GB)
  let r := (projectSecond (finBitEncoding nL) (labRefBits nC)).comp (projectSecond LB GB)
  let legs := (consFramedList (labRefBits nC)).comp ((revLabProg.comp r).fanout
    ((singletonFramedList (labRefBits nC)).comp r))
  exact ((ofFiniteDomain (finBitEncoding nL) (finBitEncoding (nA + nL)) (Fin.natAdd nA)).comp c).fanout
    ((constant I tagRefsBits qNoRefs).fanout (ctx.fanout legs))

/-- The cup atom program builds a cup atom. -/
theorem qCupAtomProgram_run (ctx : List (LabRef nC)) (c : Fin nL) (r : LabRef nC) :
    (qCupAtomProgram (nA := nA)).run (ctx, (c, r)) = qCupAtom ctx c r := by
  simp [qCupAtomProgram, qCupAtom, revLabProg_run]

/-- **The caps of a rotation by legs, as a program**: every leg read with the legs after it. -/
def qRotCapsProgram : Program (List (LabRef nC) × List (QLeg nL nC)) (List (ℕ × QCodeAtom nA nL nC))
    (prodBitEncoding (listBitEncoding (labRefBits nC)) (listBitEncoding (qLegBits nL nC)))
    (listBitEncoding (prodBitEncoding natBitEncoding (refAtomLBits (nA + nL) nC))) := by
  let LB := listBitEncoding (labRefBits nC)
  let GB := qLegBits nL nC
  let RB := prodBitEncoding LB (listBitEncoding GB)
  let I := prodBitEncoding RB (prodBitEncoding natBitEncoding GB)
  let ctx := (projectFirst LB (listBitEncoding GB)).comp (projectFirst RB (prodBitEncoding natBitEncoding GB))
  let legs := (projectSecond LB (listBitEncoding GB)).comp (projectFirst RB (prodBitEncoding natBitEncoding GB))
  let k := (projectFirst natBitEncoding GB).comp (projectSecond RB (prodBitEncoding natBitEncoding GB))
  let g := (projectSecond natBitEncoding GB).comp (projectSecond RB (prodBitEncoding natBitEncoding GB))
  let rest := (dropVariableFramedList GB).comp ((add.comp (k.fanout (constant I natBitEncoding 1))).fanout legs)
  let slot := naturalListSum.comp ((mapFramedList (projectFirst natBitEncoding
    (prodBitEncoding (finBitEncoding nL) (labRefBits nC)))).comp rest)
  let refs := (mapFramedList ((projectSecond (finBitEncoding nL) (labRefBits nC)).comp
    (projectSecond natBitEncoding (prodBitEncoding (finBitEncoding nL) (labRefBits nC))))).comp rest
  let ctx' := (appendFramedList (labRefBits nC)).comp (ctx.fanout (bentLabsProg.comp refs))
  let atom := (qCupAtomProgram (nA := nA)).comp (ctx'.fanout
    ((projectSecond natBitEncoding (prodBitEncoding (finBitEncoding nL) (labRefBits nC))).comp g))
  exact (indexedRetainedWordRow (slot.fanout atom)).comp ((Program.identity RB).fanout (projectSecond LB
    (listBitEncoding GB)))

/-- The rotation caps program builds the rotation caps. -/
theorem qRotCapsProgram_run (ctx : List (LabRef nC)) (legs : List (QLeg nL nC)) :
    (qRotCapsProgram (nA := nA)).run (ctx, legs) = qRotCaps ctx legs := by
  rw [qRotCaps, tailsMap_eq_mapIdx]
  simp only [qRotCapsProgram, Program.comp_run, Program.fanout_run, indexedRetainedWordRow_run, Program.identity_run,
    projectSecond_run]
  refine congrArg (List.mapIdx · legs) (funext fun k => funext fun g => ?_)
  simp only [projectFirst_run, naturalListSum_run,
    mapFramedList_run, dropVariableFramedList_run, add_run, constant_run, appendFramedList_run, bentLabsProg_run,
    projectFirst_run_fun, projectSecond_run_fun, comp_run_fun, List.map_drop]
  exact congrArg _ (qCupAtomProgram_run _ _ _)

/-- Coded atoms with a reflection flag. -/
def qFlagProgram (b : Bool) : Program (ℕ × QCodeAtom nA nL nC) (ℕ × QCode nA nL nC)
    (prodBitEncoding natBitEncoding (refAtomLBits (nA + nL) nC)) (qCodedBits nA nL nC) :=
  (projectFirst natBitEncoding (refAtomLBits (nA + nL) nC)).fanout
    ((constant (prodBitEncoding natBitEncoding (refAtomLBits (nA + nL) nC)) boolBitEncoding b).fanout
      (projectSecond natBitEncoding (refAtomLBits (nA + nL) nC)))

/-- **The rotation of coded layers by legs, as a program.** -/
def qRotCodesProgram : Program (List (LabRef nC) × (List (QLeg nL nC) × List (ℕ × QCode nA nL nC)))
    (List (ℕ × QCode nA nL nC))
    (prodBitEncoding (listBitEncoding (labRefBits nC)) (prodBitEncoding (listBitEncoding (qLegBits nL nC))
      (listBitEncoding (qCodedBits nA nL nC)))) (listBitEncoding (qCodedBits nA nL nC)) := by
  let LB := listBitEncoding (labRefBits nC)
  let GLs := listBitEncoding (qLegBits nL nC)
  let CL := listBitEncoding (qCodedBits nA nL nC)
  let ctx := projectFirst LB (prodBitEncoding GLs CL)
  let legs := (projectFirst GLs CL).comp (projectSecond LB (prodBitEncoding GLs CL))
  let Lc := (projectSecond GLs CL).comp (projectSecond LB (prodBitEncoding GLs CL))
  let caps := (qRotCapsProgram (nA := nA)).comp (ctx.fanout legs)
  let cups := (mapFramedList (qFlagProgram false)).comp
    ((reverseFramedList (prodBitEncoding natBitEncoding (refAtomLBits (nA + nL) nC))).comp caps)
  let mid := (shiftSlotsProgram (qCodeEnc nA nL nC)).comp ((naturalListSum.comp ((mapFramedList (projectFirst natBitEncoding
    (prodBitEncoding (finBitEncoding nL) (labRefBits nC)))).comp legs)).fanout Lc)
  let capsF := (mapFramedList (qFlagProgram true)).comp caps
  exact (appendFramedList (qCodedBits nA nL nC)).comp
    (((appendFramedList (qCodedBits nA nL nC)).comp (cups.fanout mid)).fanout capsF)

/-- The rotation codes program builds the rotation codes. -/
theorem qRotCodesProgram_run (ctx : List (LabRef nC)) (legs : List (QLeg nL nC)) (Lc : List (ℕ × QCode nA nL nC)) :
    (qRotCodesProgram).run (ctx, (legs, Lc)) = qRotCodes ctx legs Lc := by
  simp [qRotCodesProgram, qRotCodes, qRotCapsProgram_run, shiftSlotsProgram_run, appendFramedList_run, reverseFramedList_run, qFlagProgram,
    projectFirst_run_fun, fanout_run_fun]

/-- A leg reading a tuple, as a program. -/
def qWhichLegsProgram (b : Bool) : Program (List (QLeg nL nC)) (List (QLeg nL nC)) (listBitEncoding (qLegBits nL nC))
    (listBitEncoding (qLegBits nL nC)) :=
  let GB := prodBitEncoding (finBitEncoding nL) (labRefBits nC)
  mapFramedList ((projectFirst natBitEncoding GB).fanout
    (((projectFirst (finBitEncoding nL) (labRefBits nC)).comp (projectSecond natBitEncoding GB)).fanout
      ((whichLabRefProg b).comp ((projectSecond (finBitEncoding nL) (labRefBits nC)).comp
        (projectSecond natBitEncoding GB)))))

/-- The selection program selects the legs. -/
theorem qWhichLegsProgram_run (b : Bool) (legs : List (QLeg nL nC)) :
    (qWhichLegsProgram b).run legs = legs.map (qWhichLeg b) := by
  simp [qWhichLegsProgram, qWhichLeg, whichLabRefProg_run]

/-- **The coded layers of the comparison, as a program.** -/
def qCmpCodesProgram : Program (List (ℕ × (Fin nA × TagRefsL nC)) × (List (QLeg nL nC) × List (QLeg nL nC)))
    (List (ℕ × QCode nA nL nC))
    (prodBitEncoding (listBitEncoding (qSlotBits nA nC)) (prodBitEncoding (listBitEncoding (qLegBits nL nC))
      (listBitEncoding (qLegBits nL nC)))) (listBitEncoding (qCodedBits nA nL nC)) := by
  let SL := listBitEncoding (qSlotBits nA nC)
  let GLs := listBitEncoding (qLegBits nL nC)
  let LB := labRefBits nC
  let CB := qCodedBits nA nL nC
  let GB := prodBitEncoding (finBitEncoding nL) (labRefBits nC)
  let P := projectFirst SL (prodBitEncoding GLs GLs)
  let legsL := (projectFirst GLs GLs).comp (projectSecond SL (prodBitEncoding GLs GLs))
  let legsU := (projectSecond GLs GLs).comp (projectSecond SL (prodBitEncoding GLs GLs))
  let refsOf : Program (List (QLeg nL nC)) (List (LabRef nC)) GLs (listBitEncoding LB) :=
    mapFramedList ((projectSecond (finBitEncoding nL) LB).comp (projectSecond natBitEncoding GB))
  let sumOf : Program (List (QLeg nL nC)) ℕ GLs natBitEncoding :=
    naturalListSum.comp (mapFramedList (projectFirst natBitEncoding GB))
  let Ls := refsOf.comp legsL
  let Us := refsOf.comp legsU
  let i := sumOf.comp legsL
  let w := sumOf.comp legsU
  let base1 := (whichLabsProg false).comp Ls
  let ctx1 := (appendFramedList LB).comp (base1.fanout (bentLabsProg.comp ((whichLabsProg true).comp Ls)))
  let base2 := (appendFramedList LB).comp (base1.fanout ((whichLabsProg true).comp Us))
  let legsLU := (appendFramedList (qLegBits nL nC)).comp (legsL.fanout legsU)
  let ctx2 := (appendFramedList LB).comp (base2.fanout (bentLabsProg.comp ((whichLabsProg true).comp
    (refsOf.comp legsLU))))
  let c0 := (qCopyCodesProgram (nL := nL) (qWhichAtomProgram false)).comp P
  let c1 := (qCopyCtxCodesProgram (nL := nL) true).comp (ctx1.fanout P)
  let c2 := (qCopyCtxCodesProgram (nL := nL) true).comp (ctx2.fanout P)
  let part2 := (shiftSlotsProgram (qCodeEnc nA nL nC)).comp (i.fanout (qRotCodesProgram.comp (base1.fanout
    (((qWhichLegsProgram true).comp legsL).fanout c1))))
  let part3 := (shiftSlotsProgram (qCodeEnc nA nL nC)).comp ((add.comp (i.fanout w)).fanout
    ((qFlipCodesProgram (refAtomLBits (nA + nL) nC)).comp (qRotCodesProgram.comp (base2.fanout
      (((qWhichLegsProgram true).comp legsLU).fanout c2)))))
  let part4 := (qFlipCodesProgram (refAtomLBits (nA + nL) nC)).comp c0
  exact (appendFramedList CB).comp (((appendFramedList CB).comp (((appendFramedList CB).comp (c0.fanout part2)).fanout
    part3)).fanout part4)

/-- The comparison code program computes the comparison codes. -/
theorem qCmpCodesProgram_run (P : List (ℕ × (Fin nA × TagRefsL nC))) (legsL legsU : List (QLeg nL nC)) :
    (qCmpCodesProgram).run (P, (legsL, legsU)) = qCmpCodes P legsL legsU := by
  simp only [qCmpCodesProgram, Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run,
    appendFramedList_run, qCopyCodesProgram_run, qCopyCtxCodesProgram_run, shiftSlotsProgram_run, qRotCodesProgram_run, qFlipCodesProgram_run,
    qWhichLegsProgram_run, mapFramedList_run, naturalListSum_run, add_run, whichLabsProg_run, bentLabsProg_run,
    List.map_append, List.map_map, Function.comp_def, qCmpCodes, projectFirst_run_fun, comp_run_fun]
  have hw : (qWhichAtomProgram (nA := nA) (nC := nC) false).run = qWhichAtom false := funext (qWhichAtomProgram_run false)
  simp [hw]

/-- The coded layers of the test, as a program. -/
def qTestCodesProgram : Program (List (ℕ × (Fin nA × TagRefsL nC))) (List (ℕ × QCode nA nL nC))
    (listBitEncoding (qSlotBits nA nC)) (listBitEncoding (qCodedBits nA nL nC)) :=
  let c := qCopyCodesProgram (nL := nL) (Program.identity (refAtomLBits nA nC))
  (appendFramedList (qCodedBits nA nL nC)).comp (c.fanout ((qFlipCodesProgram (refAtomLBits (nA + nL) nC)).comp c))

/-- The test code program computes the test codes. -/
theorem qTestCodesProgram_run (P : List (ℕ × (Fin nA × TagRefsL nC))) :
    (qTestCodesProgram (nL := nL)).run P = qTestCodes P := by
  simp [qTestCodesProgram, qTestCodes, qCopyCodesProgram_run, qFlipCodesProgram_run, appendFramedList_run]
  rfl

/-- The coded layers of the last comparison, as a program. -/
def qLastCmpCodesProgram : Program (List (ℕ × (Fin nA × TagRefsL nC))) (List (ℕ × QCode nA nL nC))
    (listBitEncoding (qSlotBits nA nC)) (listBitEncoding (qCodedBits nA nL nC)) :=
  (appendFramedList (qCodedBits nA nL nC)).comp ((qCopyCodesProgram (nL := nL) (qWhichAtomProgram true)).fanout
    ((qFlipCodesProgram (refAtomLBits (nA + nL) nC)).comp (qCopyCodesProgram (nL := nL) (qWhichAtomProgram false))))

/-- The last comparison code program computes the last comparison codes. -/
theorem qLastCmpCodesProgram_run (P : List (ℕ × (Fin nA × TagRefsL nC))) :
    (qLastCmpCodesProgram (nL := nL)).run P = qLastCmpCodes P := by
  have h1 : (qWhichAtomProgram (nA := nA) (nC := nC) true).run = qWhichAtom true := funext (qWhichAtomProgram_run true)
  have h0 : (qWhichAtomProgram (nA := nA) (nC := nC) false).run = qWhichAtom false := funext (qWhichAtomProgram_run false)
  simp [qLastCmpCodesProgram, qLastCmpCodes, qCopyCodesProgram_run, qFlipCodesProgram_run, appendFramedList_run, h1, h0]

/-- The coded layers of the last test, as a program. -/
def qLastTestCodesProgram : Program (List (ℕ × (Fin nA × TagRefsL nC))) (List (ℕ × QCode nA nL nC))
    (listBitEncoding (qSlotBits nA nC)) (listBitEncoding (qCodedBits nA nL nC)) :=
  qCopyCodesProgram (nL := nL) (Program.identity (refAtomLBits nA nC))

/-- The last test code program computes the last test codes. -/
theorem qLastTestCodesProgram_run (P : List (ℕ × (Fin nA × TagRefsL nC))) :
    (qLastTestCodesProgram (nL := nL)).run P = qLastTestCodes P := by
  simp only [qLastTestCodesProgram, qCopyCodesProgram_run, qLastTestCodes]
  rfl

end Generic

end SymPlGH.Evaluation.Ordinary.TypedRecord
