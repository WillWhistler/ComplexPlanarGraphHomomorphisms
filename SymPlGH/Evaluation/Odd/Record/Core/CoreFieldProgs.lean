module

public import SymPlGH.Evaluation.Odd.Record.Core.CoreLeafShift
public import SymPlGH.Evaluation.Odd.Record.Core.CoreSegLabels
public import SymPlGH.Even.Direct.RouteCore.RouteCoreBlockAt
public import SymPlGH.Even.Direct.RouteCore.RouteCoreHeadReads

/-!
# The programs of the data of the blocks of an island core

Lemma 14.36, Lemma 14.37, Lemma 14.36 (the data of the blocks are computed in
polynomial time).

The data of the blocks of an island core read at a reading of the second segment (the supports, directions and output
classes of the leaves, `coreLSup`, `coreLDir`, `coreLOut`, and the pairs of the local composites, `coreLocSup`,
`coreLocDir`) are, at a reading listed with the values of its shape, the pieces at the codes of the values moved by the
offset of the reading, and empty otherwise (`CoreLeafShift`). So each is a program from three programs: the test that
the reading is listed (`readListedProgram`), the offset of its fibres (`readOffProgram` at `descPosProgram`) and a table of the pieces at
the codes (`shiftLLP`, `shiftPairsProgram`; `lSupFP_run`, `lDirFP_run`, `lOutFP_run`, `locSupFP_run`, `locDirFP_run`). The
shape of a reading is the input letter at the root token of the core and a program of the shapes elsewhere
(`headShapeProgram`). The label of the directions of a word subdivision is read off three programs of the labels
(`sLabFP_run`), and the pairs of directions of a tensor product are a function on the lifts of the permutations of the
words of its arms read at their root tokens (`tensTwProgram_run`, `tensPairsFP_run`, `tensDirFP_run`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured
open SymPlGH.Record.Direct (CExpr liftBits liftPairBits finTypeBits)
open SymPlGH.Record.Direct.CompileProg (NB BB ifProgram ifProgram_run eqP eqP_run)
open SymPlGH.Record.Direct.CoreProg (mapWithProgram mapWithProgram_run lengthProgram lengthProgram_run)
open EvenProg (SubAt rootAt addP addP_run subP subP_run ltP ltP_run getDP getDP_run)

/-! ## The test that a reading is listed -/

section Listed

variable {I : Type} {eI : BitEncoding I} {r : ℕ}

/-- The numbers of the values of the readings, as a program. -/
def readLensProgram (rdsProgram : Program I (List (ℕ × List (Fin r))) eI (readingsBits r)) :
    Program I (List ℕ) eI (listBitEncoding NB) :=
  (mapFramedList ((lengthFramedList _).comp (projectSecond _ _))).comp rdsProgram

/-- The reading lengths program computes the lengths. -/
@[simp] theorem readLensProgram_run (rdsProgram : Program I (List (ℕ × List (Fin r))) eI (readingsBits r)) (i : I) :
    (readLensProgram rdsProgram).run i = (rdsProgram.run i).map fun lv => lv.2.length := by
  simp [readLensProgram, mapFramedList_run, lengthFramedList_run]

/-- **The test that the reading at a place is listed with a number of values**, as a program. -/
def readListedProgram (rdsProgram : Program I (List (ℕ × List (Fin r))) eI (readingsBits r)) (posProgram cntProgram : Program I ℕ eI NB) :
    Program I Bool eI BB :=
  ifProgram (ltP posProgram (lengthProgram rdsProgram)) (eqP (getDP posProgram (readLensProgram rdsProgram) 0) cntProgram) (constant _ BB false)

variable {n : ℕ} (readers : Fin n → ℕ) (d : ℕ) {Kmax Omax : ℕ}

/-- **A reading is listed** when its place is among the readings and its number of values is that of its shape. -/
theorem coreReadListed_iff (rdsK : List (ℕ × List (Fin r))) (posR : ℕ → ℕ) (ξ : ℕ → CoreShape Kmax Omax) (t : ℕ) :
    CoreReadListed readers d rdsK posR ξ t ↔
      posR t < rdsK.length ∧ (rdsK.map fun lv => lv.2.length).getD (posR t) 0 = shapeCount readers d (ξ t) := by
  unfold CoreReadListed
  by_cases hp : posR t < rdsK.length
  · rw [List.getElem?_eq_getElem hp, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hp]
    simp [hp]
  · rw [List.getElem?_eq_none (by omega)]
    simp [hp]

/-- The number of values of a shape, as a program. -/
def shapeCountProgram (ξP : Program I (CoreShape Kmax Omax) eI (finTypeBits (CoreShape Kmax Omax))) :
    Program I ℕ eI NB :=
  (ofFiniteDomain (finTypeBits (CoreShape Kmax Omax)) NB (shapeCount readers d)).comp ξP

/-- The shape count program computes the count. -/
@[simp] theorem shapeCountProgram_run (ξP : Program I (CoreShape Kmax Omax) eI (finTypeBits (CoreShape Kmax Omax)))
    (i : I) : (shapeCountProgram readers d ξP).run i = shapeCount readers d (ξP.run i) := rfl

/-- **The program tests that the reading is listed.** -/
theorem readListedProgram_run (rdsProgram : Program I (List (ℕ × List (Fin r))) eI (readingsBits r)) (posProgram : Program I ℕ eI NB)
    (ξP : Program I (CoreShape Kmax Omax) eI (finTypeBits (CoreShape Kmax Omax))) (i : I)
    (rdsK : List (ℕ × List (Fin r))) (posR : ℕ → ℕ) (ξ : ℕ → CoreShape Kmax Omax) (t : ℕ)
    (hrds : rdsProgram.run i = rdsK) (hpos : posProgram.run i = posR t) (hξ : ξP.run i = ξ t) :
    (readListedProgram rdsProgram posProgram (shapeCountProgram readers d ξP)).run i = true ↔ CoreReadListed readers d rdsK posR ξ t := by
  rw [coreReadListed_iff]
  simp only [readListedProgram, ifProgram_run, ltP_run, lengthProgram_run, eqP_run, getDP_run, readLensProgram_run, shapeCountProgram_run,
    constant_run, hrds, hpos, hξ]
  by_cases hp : posR t < rdsK.length
  · simp [hp]
  · simp [hp]

end Listed

/-! ## The pieces moved by the offset of a reading -/

section Shift

variable {I : Type} {eI : BitEncoding I}

/-- **The pieces of a table moved by an offset, at a listed reading**, as a program; empty otherwise. -/
def shiftLLP (okProgram : Program I Bool eI BB) (offP : Program I ℕ eI NB)
    (tabP : Program I (List (List ℕ)) eI (listBitEncoding (listBitEncoding NB))) :
    Program I (List (List ℕ)) eI (listBitEncoding (listBitEncoding NB)) :=
  ifProgram okProgram (mapWithProgram tabP (mapWithProgram (projectFirst _ _)
      (addP (offP.comp ((projectSecond _ _).comp (projectSecond _ _))) (projectFirst _ _))))
    (constant _ _ [])

/-- The shifted list program computes the shift. -/
theorem shiftLLP_run (okProgram : Program I Bool eI BB) (offP : Program I ℕ eI NB)
    (tabP : Program I (List (List ℕ)) eI (listBitEncoding (listBitEncoding NB))) (i : I) :
    (shiftLLP okProgram offP tabP).run i =
      if okProgram.run i = true then (tabP.run i).map (fun js => js.map (offP.run i + ·)) else [] := by
  simp only [shiftLLP, ifProgram_run, mapWithProgram_run, constant_run]
  split <;> simp [Program.comp_run]

variable {nP : ℕ}

/-- **The pairs of a table with their fibres moved by an offset, at a listed reading**, as a program; empty
otherwise. -/
def shiftPairsProgram (okProgram : Program I Bool eI BB) (offP : Program I ℕ eI NB)
    (tabP : Program I (List (ℕ × Fin nP)) eI (listBitEncoding (prodBitEncoding NB (finBitEncoding nP)))) :
    Program I (List (ℕ × Fin nP)) eI (listBitEncoding (prodBitEncoding NB (finBitEncoding nP))) :=
  ifProgram okProgram (mapWithProgram tabP ((addP (offP.comp (projectSecond _ _)) ((projectFirst _ _).comp (projectFirst _ _))).fanout
      ((projectSecond _ _).comp (projectFirst _ _))))
    (constant _ _ [])

/-- The shifted pairs program computes the shift. -/
theorem shiftPairsProgram_run (okProgram : Program I Bool eI BB) (offP : Program I ℕ eI NB)
    (tabP : Program I (List (ℕ × Fin nP)) eI (listBitEncoding (prodBitEncoding NB (finBitEncoding nP)))) (i : I) :
    (shiftPairsProgram okProgram offP tabP).run i =
      if okProgram.run i = true then (tabP.run i).map (fun x => (offP.run i + x.1, x.2)) else [] := by
  simp only [shiftPairsProgram, ifProgram_run, mapWithProgram_run, constant_run]
  split <;> simp [Program.comp_run]

end Shift

/-! ## The shape of a reading -/

section Shape

variable {I : Type} {eI : BitEncoding I} {Kmax Omax : ℕ}

/-- **The shape of the reading at a token**: the input letter at the root token of the core, the shape read by
`shP` elsewhere. -/
def headShapeProgram (tP pcP : Program I ℕ eI NB)
    (shP : Program I (CoreShape Kmax Omax) eI (finTypeBits (CoreShape Kmax Omax))) :
    Program I (CoreShape Kmax Omax) eI (finTypeBits (CoreShape Kmax Omax)) :=
  ifProgram (eqP tP pcP) (constant _ _ CoreShape.inLetter) shP

/-- The head shape program computes the shape. -/
theorem headShapeProgram_run (tP pcP : Program I ℕ eI NB)
    (shP : Program I (CoreShape Kmax Omax) eI (finTypeBits (CoreShape Kmax Omax))) (i : I) (pc t : ℕ)
    (sh : ℕ → CoreShape Kmax Omax) (ht : tP.run i = t) (hpc : pcP.run i = pc) (hsh : shP.run i = sh t) :
    (headShapeProgram tP pcP shP).run i = coreHeadShape CoreShape.inLetter pc sh t := by
  simp only [headShapeProgram, ifProgram_run, eqP_run, constant_run, ht, hpc, hsh, coreHeadShape]
  by_cases h : t = pc <;> simp [h]

end Shape

/-! ## The data of the leaves and of the local composites as programs -/

section Fields

variable {L : PlanarCounting.Statement.ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}
  {M : MoritaLines R laws} {hsize : ∀ b, 0 < M.size b} {Λ : Type} [CommGroup Λ] {val : Λ →* L.Kˣ}
  {n : ℕ} {S : CouponSignature n} {H : Type} [Group H] (readers : Fin n → ℕ) (d : ℕ)
  {mv : R.Perms → H → List (Σ a : Fin n, Fin (readers a)) → List (Σ a : Fin n, Fin (readers a))} {N q : ℕ}
  (Wk : CoreWalk R S H d mv (Fin N → Fin q)) (Ev : CoreEval Wk M hsize Λ val) {r Kmax Omax : ℕ}
  {I : Type} {eI : BitEncoding I} {Ξ : Type} {eΞ : BitEncoding Ξ}
  (BaseP : Program I ℕ eI NB) (rdsProgram : Program I (List (ℕ × List (Fin r))) eI (readingsBits r))
  (readP : Program I (List (ℕ × ℕ × Ξ)) eI (listBitEncoding (prodBitEncoding NB (prodBitEncoding NB eΞ))))
  (pcP tP : Program I ℕ eI NB) (ξP : Program I (CoreShape Kmax Omax) eI (finTypeBits (CoreShape Kmax Omax)))

/-- The test that the reading at the token read by `tP` is listed, its descriptor placed by the root token read by
`pcP`. -/
def fieldOkProgram : Program I Bool eI BB := readListedProgram rdsProgram (descPosProgram readP pcP tP) (shapeCountProgram readers d ξP)

/-- The offset of the fibres of the reading at the token read by `tP`. -/
def fieldOffProgram : Program I ℕ eI NB := readOffProgram BaseP rdsProgram (descPosProgram readP pcP tP)

variable {i : I} {base : ℕ} {rdsK : List (ℕ × List (Fin r))} {rdl : List (ℕ × ℕ × Ξ)} {pc t : ℕ}
  {ξ : ℕ → CoreShape Kmax Omax}

/-- The field check program computes the check. -/
theorem fieldOkProgram_run (hrds : rdsProgram.run i = rdsK) (hread : readP.run i = rdl) (hpc : pcP.run i = pc)
    (ht : tP.run i = t) (hξ : ξP.run i = ξ t) :
    (fieldOkProgram readers d rdsProgram readP pcP tP ξP).run i = true ↔ CoreReadListed readers d rdsK (descPos rdl pc) ξ t :=
  readListedProgram_run readers d rdsProgram _ ξP i rdsK (descPos rdl pc) ξ t hrds
    (by rw [descPosProgram_run, hread, hpc, ht]) hξ

/-- The field offset program computes the offset. -/
theorem fieldOffProgram_run (hbase : BaseP.run i = base) (hrds : rdsProgram.run i = rdsK) (hread : readP.run i = rdl)
    (hpc : pcP.run i = pc) (ht : tP.run i = t) :
    (fieldOffProgram BaseP rdsProgram readP pcP tP).run i = base + valueCount (rdsK.take (descPos rdl pc t)) := by
  rw [fieldOffProgram, readOffProgram_run, descPosProgram_run, hbase, hrds, hread, hpc, ht]

variable (tabLL : Program I (List (List ℕ)) eI (listBitEncoding (listBitEncoding NB)))

/-- **The program of the pieces of a leaf at a reading** (supports, directions or output classes): the table of the
pieces at the codes moved by the offset of the reading, at a listed reading. -/
def coreLeafFP : Program I (List (List ℕ)) eI (listBitEncoding (listBitEncoding NB)) :=
  shiftLLP (fieldOkProgram readers d rdsProgram readP pcP tP ξP) (fieldOffProgram BaseP rdsProgram readP pcP tP) tabLL

/-- **The program of the pairs of a local composite at a reading**: the table of the pairs at the codes with their
fibres moved by the offset of the reading, at a listed reading. -/
def coreLocalFP {nP : ℕ}
    (tabPr : Program I (List (ℕ × Fin nP)) eI (listBitEncoding (prodBitEncoding NB (finBitEncoding nP)))) :
    Program I (List (ℕ × Fin nP)) eI (listBitEncoding (prodBitEncoding NB (finBitEncoding nP))) :=
  shiftPairsProgram (fieldOkProgram readers d rdsProgram readP pcP tP ξP) (fieldOffProgram BaseP rdsProgram readP pcP tP) tabPr

variable (hbase : BaseP.run i = base) (hrds : rdsProgram.run i = rdsK) (hread : readP.run i = rdl) (hpc : pcP.run i = pc)
  (ht : tP.run i = t) (hξ : ξP.run i = ξ t)
include hbase hrds hread hpc ht hξ

omit [Group H] in
/-- **The program runs the supports of the leaves** (Lemma 14.36) when the table reads the pieces at the codes
of the values of the shape of the reading. -/
theorem lSupFP_run (ok : H → Fin M.blocks → Prop)
    (phT : CExpr S → ℕ → H → H → CoreValue readers d → Fin M.blocks → Ev.P.Entry) (c : CExpr S) (off : ℕ) (ρ s : H)
    (col : Fin M.blocks)
    (htab : tabLL.run i = leafSupOf Wk Ev (ok ρ col) (shapeValues readers d (ξ t)) (valueCode readers d (ξ t))
      fun a => phT c off ρ s a col) :
    (coreLeafFP readers d BaseP rdsProgram readP pcP tP ξP tabLL).run i =
      coreLSup readers d Wk Ev base rdsK (descPos rdl pc) ξ ok phT c t off ρ s col := by
  rw [coreLeafFP, shiftLLP_run,
    fieldOffProgram_run BaseP rdsProgram readP pcP tP hbase hrds hread hpc ht, htab]
  unfold coreLSup
  have hk := fieldOkProgram_run readers d rdsProgram readP pcP tP ξP hrds hread hpc ht hξ
  by_cases h : CoreReadListed readers d rdsK (descPos rdl pc) ξ t
  · rw [ite_eq_left (hk.mpr h), ite_eq_left h]
    exact (leafSupOf_shift Wk Ev _ _ _ _ _).symm
  · rw [ite_eq_right (fun h' => h (hk.mp h')), ite_eq_right h]

/-- **The program runs the directions of the leaves** (Lemma 14.36). -/
theorem lDirFP_run (ok : H → Fin M.blocks → Prop)
    (phT : CExpr S → ℕ → H → H → CoreValue readers d → Fin M.blocks → Ev.P.Entry) (c : CExpr S) (off : ℕ) (ρ s : H)
    (col : Fin M.blocks) (k : Fin (coreDirN Ev.P))
    (htab : tabLL.run i = leafDirOf Wk Ev (ok ρ col) (shapeValues readers d (ξ t)) (valueCode readers d (ξ t))
      (fun a => phT c off ρ s a col) (coreLeafTop readers d Wk c ρ) (fun a => coreTwistOf Wk.code a.2.1) k) :
    (coreLeafFP readers d BaseP rdsProgram readP pcP tP ξP tabLL).run i =
      coreLDir readers d Wk Ev base rdsK (descPos rdl pc) ξ ok phT c t off ρ s col k := by
  rw [coreLeafFP, shiftLLP_run,
    fieldOffProgram_run BaseP rdsProgram readP pcP tP hbase hrds hread hpc ht, htab]
  unfold coreLDir
  have hk := fieldOkProgram_run readers d rdsProgram readP pcP tP ξP hrds hread hpc ht hξ
  by_cases h : CoreReadListed readers d rdsK (descPos rdl pc) ξ t
  · rw [ite_eq_left (hk.mpr h), ite_eq_left h]
    exact (leafDirOf_shift Wk Ev _ _ _ _ _ _ _ _).symm
  · rw [ite_eq_right (fun h' => h (hk.mp h')), ite_eq_right h]

omit [Group H] in
/-- **The program runs the output classes of the leaves** (Lemma 14.36). -/
theorem lOutFP_run {nC : ℕ} (ok : H → Fin M.blocks → Prop)
    (outT : CExpr S → ℕ → H → CoreValue readers d → Fin M.blocks → Option (Fin nC)) (c : CExpr S) (off : ℕ)
    (ρ s : H) (col : Fin M.blocks) (K : Fin nC)
    (htab : tabLL.run i = coreLeafOutOf (ok ρ col) (shapeValues readers d (ξ t)) (valueCode readers d (ξ t))
      (fun a => outT c off ρ a col) K) :
    (coreLeafFP readers d BaseP rdsProgram readP pcP tP ξP tabLL).run i =
      coreLOut readers d base rdsK (descPos rdl pc) ξ ok outT c t off ρ s col K := by
  rw [coreLeafFP, shiftLLP_run,
    fieldOffProgram_run BaseP rdsProgram readP pcP tP hbase hrds hread hpc ht, htab]
  unfold coreLOut
  have hk := fieldOkProgram_run readers d rdsProgram readP pcP tP ξP hrds hread hpc ht hξ
  by_cases h : CoreReadListed readers d rdsK (descPos rdl pc) ξ t
  · rw [ite_eq_left (hk.mpr h), ite_eq_left h]
    exact (coreLeafOutOf_shift _ _ _ _ _ _).symm
  · rw [ite_eq_right (fun h' => h (hk.mp h')), ite_eq_right h]

/-- **The program runs the supports of the local composites** (Lemma 14.36), the reading at the token `t` of
the block `bf`. -/
theorem locSupFP_run
    (tabPr : Program I (List (ℕ × Fin (coreDirN Ev.P))) eI
      (listBitEncoding (prodBitEncoding NB (finBitEncoding (coreDirN Ev.P))))) (tokOfBlock : ℕ → ℕ)
    (lhT : CExpr S → ℕ → H → H → CoreValue readers d → Ev.P.LEntry)
    (c : CExpr S) (off : ℕ) (ρ s : H) (bf : ℕ) (col : Fin M.blocks) (hbf : tokOfBlock bf = t)
    (htab : tabPr.run i = localPairs Ev.P (shapeValues readers d (ξ t)) (valueCode readers d (ξ t))
      (lhT (coreFirstArm c) off ρ s) (coreLocTop readers d Wk c ρ) fun a => coreTwistOf Wk.code a.2.1) :
    (coreLocalFP readers d BaseP rdsProgram readP pcP tP ξP tabPr).run i =
      coreLocSup readers d Wk Ev base rdsK (descPos rdl pc) ξ tokOfBlock lhT c off ρ s bf col := by
  rw [coreLocalFP, shiftPairsProgram_run,
    fieldOffProgram_run BaseP rdsProgram readP pcP tP hbase hrds hread hpc ht, htab]
  unfold coreLocSup
  rw [hbf]
  have hk := fieldOkProgram_run readers d rdsProgram readP pcP tP ξP hrds hread hpc ht hξ
  by_cases h : CoreReadListed readers d rdsK (descPos rdl pc) ξ t
  · rw [ite_eq_left (hk.mpr h), ite_eq_left h]
    exact (localPairs_shift Ev.P _ _ _ _ _ _).symm
  · rw [ite_eq_right (fun h' => h (hk.mp h')), ite_eq_right h]

/-- **The program runs the directions of the local composites** (Lemma 14.36). -/
theorem locDirFP_run
    (tabPr : Program I (List (ℕ × Fin (coreDirN Ev.P))) eI
      (listBitEncoding (prodBitEncoding NB (finBitEncoding (coreDirN Ev.P))))) (tokOfBlock : ℕ → ℕ)
    (lhT : CExpr S → ℕ → H → H → CoreValue readers d → Ev.P.LEntry)
    (c : CExpr S) (off : ℕ) (ρ s : H) (bf : ℕ) (col : Fin M.blocks) (k : Fin (coreDirN Ev.P))
    (hbf : tokOfBlock bf = t)
    (htab : tabPr.run i = localDirPairs Ev.P (shapeValues readers d (ξ t)) (valueCode readers d (ξ t))
      (lhT (coreFirstArm c) off ρ s) (coreLocTop readers d Wk c ρ) (fun a => coreTwistOf Wk.code a.2.1) k) :
    (coreLocalFP readers d BaseP rdsProgram readP pcP tP ξP tabPr).run i =
      coreLocDir readers d Wk Ev base rdsK (descPos rdl pc) ξ tokOfBlock lhT c off ρ s bf col k := by
  rw [coreLocalFP, shiftPairsProgram_run,
    fieldOffProgram_run BaseP rdsProgram readP pcP tP hbase hrds hread hpc ht, htab]
  unfold coreLocDir
  rw [hbf]
  have hk := fieldOkProgram_run readers d rdsProgram readP pcP tP ξP hrds hread hpc ht hξ
  by_cases h : CoreReadListed readers d rdsK (descPos rdl pc) ξ t
  · rw [ite_eq_left (hk.mpr h), ite_eq_left h]
    exact (localDirPairs_shift Ev.P _ _ _ _ _ _ _).symm
  · rw [ite_eq_right (fun h' => h (hk.mp h')), ite_eq_right h]

end Fields

/-! ## The labels of the directions of a word subdivision -/

section Labels

variable {I : Type} {eI : BitEncoding I} {nb : ℕ}

/-- **The position of a direction descriptor, as a program.** -/
def dirDescPosProgram (lProgram : Program I (List (ℕ × ℕ × Fin nb)) eI (listBitEncoding (dirDescBits nb)))
    (tcP tP : Program I ℕ eI NB) (colP : Program I (Fin nb) eI (finBitEncoding nb)) : Program I ℕ eI NB :=
  (firstIndexFramedList (dirDescBits nb)).comp ((tcP.fanout (tP.fanout colP)).fanout lProgram)

/-- The position of a direct descriptor is its index. -/
theorem dirDescPos_eq_idxOf (l : List (ℕ × ℕ × Fin nb)) (tc t : ℕ) (col : Fin nb) :
    dirDescPos l tc t col = l.idxOf (tc, t, col) := by
  unfold dirDescPos
  induction l with
  | nil => rfl
  | cons a l ih =>
      rw [List.findIdx_cons, List.idxOf_cons, ih]
      by_cases h : a = (tc, t, col) <;> simp [h]

/-- The direct descriptor position program computes the position. -/
theorem dirDescPosProgram_run (lProgram : Program I (List (ℕ × ℕ × Fin nb)) eI (listBitEncoding (dirDescBits nb)))
    (tcP tP : Program I ℕ eI NB) (colP : Program I (Fin nb) eI (finBitEncoding nb)) (i : I) :
    (dirDescPosProgram lProgram tcP tP colP).run i = dirDescPos (lProgram.run i) (tcP.run i) (tP.run i) (colP.run i) := by
  rw [dirDescPos_eq_idxOf]
  rfl

/-- **The label of the directions of a word subdivision, as a program** (Lemma 14.36): after the labels of the first
segment and of the read descriptors, the position of the direction descriptor of the root token of the core, the token
of the subdivision and the column. -/
def sLabFP {α : Type} {eα : BitEncoding α} (lenP : Program I ℕ eI NB)
    (readP : Program I (List α) eI (listBitEncoding eα))
    (dirP : Program I (List (ℕ × ℕ × Fin nb)) eI (listBitEncoding (dirDescBits nb)))
    (pcP τP : Program I ℕ eI NB) (colP : Program I (Fin nb) eI (finBitEncoding nb)) : Program I ℕ eI NB :=
  addP lenP (addP (lengthProgram readP) (dirDescPosProgram dirP pcP τP colP))

/-- The segment label program computes the labels. -/
theorem sLabFP_run {α : Type} {eα : BitEncoding α} (lenP : Program I ℕ eI NB)
    (readP : Program I (List α) eI (listBitEncoding eα))
    (dirP : Program I (List (ℕ × ℕ × Fin nb)) eI (listBitEncoding (dirDescBits nb)))
    (pcP τP : Program I ℕ eI NB) (colP : Program I (Fin nb) eI (finBitEncoding nb)) (i : I) :
    (sLabFP lenP readP dirP pcP τP colP).run i =
      lenP.run i + ((readP.run i).length + dirDescPos (dirP.run i) (pcP.run i) (τP.run i) (colP.run i)) := by
  simp only [sLabFP, addP_run, lengthProgram_run, dirDescPosProgram_run]

end Labels

/-! ## The pairs of directions of a tensor product -/

section Tensor

variable {H : Type} [Group H] [Fintype H] {E : Type} (eE : BitEncoding E)
  (startP : Program (E × ℕ) ℕ (prodBitEncoding eE NB) NB)
  (inPtP outPtP : Program (E × ℕ) H (prodBitEncoding eE NB) (liftBits H))

/-- The root token of the right arm of a tensor product at a site: the token before its root. -/
def tensGTokProgram : Program (E × (ℕ × ℕ × H × H)) ℕ (prodBitEncoding eE (EvenProg.siteDBits H)) NB :=
  subP (siteRootProgram eE) (constant _ NB 1)

/-- The root token of the left arm of a tensor product at a site: the token before the first token of its right arm. -/
def tensFTokProgram : Program (E × (ℕ × ℕ × H × H)) ℕ (prodBitEncoding eE (EvenProg.siteDBits H)) NB :=
  subP (startP.comp ((projectFirst _ _).fanout (tensGTokProgram eE))) (constant _ NB 1)

/-- **The twist of the left arm of a tensor product at a site, as a program**: at the permutations of the input and
output words of the left arm and of the output word of the right arm read at their root tokens, and the right lift of
the site. -/
def tensTwProgram : Program (E × (ℕ × ℕ × H × H)) H (prodBitEncoding eE (EvenProg.siteDBits H)) (liftBits H) :=
  (ofFiniteDomain (prodBitEncoding (liftBits H) (prodBitEncoding (liftBits H) (liftPairBits H))) (liftBits H)
      fun p : H × H × H × H => permTwist p.1 p.2.1 (permLift p.2.2.1 p.2.2.2)).comp
    ((inPtP.comp ((projectFirst _ _).fanout (tensFTokProgram eE startP))).fanout
      ((outPtP.comp ((projectFirst _ _).fanout (tensFTokProgram eE startP))).fanout
        ((outPtP.comp ((projectFirst _ _).fanout (tensGTokProgram eE))).fanout (siteLiftProgram eE))))

/-- **The program reads the twist of the left arm of a tensor product** at its root token, when the first tokens and
the permutations of the words of the subterms are those read by `startP`, `inPtP` and `outPtP`. -/
theorem tensTwProgram_run {n : ℕ} {S : CouponSignature n} {readers : Fin n → ℕ} {d : ℕ}
    {L : PlanarCounting.Statement.ExactFieldPresentation} {R : RecordDatum L}
    {mv : R.Perms → H → List (Σ a : Fin n, Fin (readers a)) → List (Σ a : Fin n, Fin (readers a))} {N₀ q₀ : ℕ}
    (Wk : CoreWalk R S H d mv (Fin N₀ → Fin q₀)) (tagP offP : Program (E × ℕ) ℕ (prodBitEncoding eE NB) NB)
    (islP : Program (E × ℕ) Bool (prodBitEncoding eE NB) BB) (carries : Fin S.coupons → Bool)
    (island : CExpr S → Bool) (e : E) (c : CExpr S)
    (Ht : SegTokens tagP startP offP islP inPtP outPtP Wk.inProgram Wk.outP carries island e c 0 0) {f g : CExpr S}
    {q v : ℕ} (hs : SubAt c 0 0 (.tensor f g) q v) (off : ℕ) (ρ σ : H) :
    (tensTwProgram eE startP inPtP outPtP).run (e, (rootAt q (.tensor f g), off, ρ, σ)) =
      coreTensTwist readers d Wk (.tensor f g) ρ := by
  have hg : rootAt q (.tensor f g) - 1 = rootAt (q + f.tokens.length) g := (EvenProg.rootAt_tensor_g q f g).symm
  have hgR := SubAt.tens_r hs
  have hst : startP.run (e, rootAt q (.tensor f g) - 1) = q + f.tokens.length := by
    rw [hg]; exact Ht.start g _ _ hgR
  have hf : q + f.tokens.length - 1 = rootAt q f := rfl
  simp only [tensTwProgram, tensFTokProgram, tensGTokProgram, Program.comp_run, Program.fanout_run, projectFirst_run, subP_run,
    siteRootProgram_run, siteLiftProgram_run, constant_run, ofFiniteDomain_run, hst, hf]
  rw [Ht.inPt f q v (SubAt.tens_l hs), Ht.outPt f q v (SubAt.tens_l hs), hg, Ht.outPt g _ _ hgR]
  rfl

variable {L : PlanarCounting.Statement.ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}
  {M : MoritaLines R laws} {hsize : ∀ b, 0 < M.size b} {Λ : Type} [CommGroup Λ] {val : Λ →* L.Kˣ}
  (P : ProbeTables M hsize Λ val) (act : H → R.Perms → R.Perms)

/-- **The pairs of directions of a tensor product at a site, as a program** (Lemma 14.36): the pairs of the tensor table
at the twist of the left arm acting on the labels. -/
def tensPairsFP : Program (E × (ℕ × ℕ × H × H)) (List (Fin (coreDirN P) × Fin (coreDirN P)))
    (prodBitEncoding eE (EvenProg.siteDBits H))
    (listBitEncoding (prodBitEncoding (finBitEncoding (coreDirN P)) (finBitEncoding (coreDirN P)))) :=
  (ofFiniteDomain (liftBits H) _ fun tw => tensPairsOf P (act tw)).comp (tensTwProgram eE startP inPtP outPtP)

/-- **The pairs of directions with a label of a tensor product at a site, as a program.** -/
def tensDirFP : Program (E × ((ℕ × ℕ × H × H) × Fin (coreDirN P))) (List (Fin (coreDirN P) × Fin (coreDirN P)))
    (prodBitEncoding eE (prodBitEncoding (EvenProg.siteDBits H) (finBitEncoding (coreDirN P))))
    (listBitEncoding (prodBitEncoding (finBitEncoding (coreDirN P)) (finBitEncoding (coreDirN P)))) :=
  (ofFiniteDomain (prodBitEncoding (liftBits H) (finBitEncoding (coreDirN P))) _
      fun p : H × Fin (coreDirN P) => tensDirOf P (act p.1) p.2).comp
    (((tensTwProgram eE startP inPtP outPtP).comp ((projectFirst _ _).fanout ((projectFirst _ _).comp
      (projectSecond _ _)))).fanout ((projectSecond _ _).comp (projectSecond _ _)))

/-- A node of the kind of a tensor product is a tensor product. -/
theorem exists_tensor_of_coreKind {n : ℕ} {S : CouponSignature n} {localL stripL leafL : ℕ → Bool} {c : CExpr S}
    (h : coreKind localL stripL leafL c = .tensor) : ∃ f g, c = .tensor f g := by
  cases c with
  | tensor f g => exact ⟨f, g, rfl⟩
  | table l s t =>
      simp only [coreKind] at h
      split_ifs at h
  | comp f g =>
      cases f <;> simp only [coreKind] at h <;> split_ifs at h
  | _ => simp [coreKind] at h

variable (tagP offP : Program (E × ℕ) ℕ (prodBitEncoding eE NB) NB)
  (islP : Program (E × ℕ) Bool (prodBitEncoding eE NB) BB)

/-- **The program runs the pairs of directions of the tensor products** at the root token of every subterm of the kind
of a tensor product (the field `tensP` of `CoreBlockProgs.Spec`). -/
theorem tensPairsFP_run {n : ℕ} {S : CouponSignature n} {readers : Fin n → ℕ} {d : ℕ}
    {mv : R.Perms → H → List (Σ a : Fin n, Fin (readers a)) → List (Σ a : Fin n, Fin (readers a))} {N₀ q₀ : ℕ}
    (Wk : CoreWalk R S H d mv (Fin N₀ → Fin q₀)) (carries : Fin S.coupons → Bool) (island : CExpr S → Bool)
    (localL stripL leafL : ℕ → Bool) (e : E) (c : CExpr S)
    (Ht : SegTokens tagP startP offP islP inPtP outPtP Wk.inProgram Wk.outP carries island e c 0 0) {s : CExpr S}
    {q v : ℕ} (hs : SubAt c 0 0 s q v) (hk : coreKind localL stripL leafL s = .tensor) (off : ℕ) (ρ σ : H) :
    (tensPairsFP eE startP inPtP outPtP P Wk.act).run (e, (rootAt q s, off, ρ, σ)) =
      tensPairsOf P (Wk.act (coreTensTwist readers d Wk s ρ)) := by
  obtain ⟨f, g, rfl⟩ := exists_tensor_of_coreKind hk
  rw [tensPairsFP, Program.comp_run,
    tensTwProgram_run eE startP inPtP outPtP Wk tagP offP islP carries island e c Ht hs off ρ σ]
  rfl

/-- **The program runs the pairs of directions with a label of the tensor products** (the field `tensD` of
`CoreBlockProgs.Spec`). -/
theorem tensDirFP_run {n : ℕ} {S : CouponSignature n} {readers : Fin n → ℕ} {d : ℕ}
    {mv : R.Perms → H → List (Σ a : Fin n, Fin (readers a)) → List (Σ a : Fin n, Fin (readers a))} {N₀ q₀ : ℕ}
    (Wk : CoreWalk R S H d mv (Fin N₀ → Fin q₀)) (carries : Fin S.coupons → Bool) (island : CExpr S → Bool)
    (localL stripL leafL : ℕ → Bool) (e : E) (c : CExpr S)
    (Ht : SegTokens tagP startP offP islP inPtP outPtP Wk.inProgram Wk.outP carries island e c 0 0) {s : CExpr S}
    {q v : ℕ} (hs : SubAt c 0 0 s q v) (hk : coreKind localL stripL leafL s = .tensor) (off : ℕ) (ρ σ : H)
    (k : Fin (coreDirN P)) :
    (tensDirFP eE startP inPtP outPtP P Wk.act).run (e, ((rootAt q s, off, ρ, σ), k)) =
      tensDirOf P (Wk.act (coreTensTwist readers d Wk s ρ)) k := by
  obtain ⟨f, g, rfl⟩ := exists_tensor_of_coreKind hk
  simp only [tensDirFP, Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run]
  rw [tensTwProgram_run eE startP inPtP outPtP Wk tagP offP islP carries island e c Ht hs off ρ σ]
  rfl

end Tensor

end SymPlGH.Evaluation.Odd.Record
