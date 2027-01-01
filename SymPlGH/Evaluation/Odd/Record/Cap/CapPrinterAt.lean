module

public import SymPlGH.Evaluation.Odd.Record.Cap.CapLabelEntriesAt
public import SymPlGH.Evaluation.Odd.Record.Cap.CapFoldCapAt
public import SymPlGH.Evaluation.Odd.Record.Cap.CapSystemOfFoldAt
public import SymPlGH.Evaluation.Odd.Record.JoinTreePrintAt
public import SymPlGH.Evaluation.Odd.Record.Cap.CapPrinter

@[expose] public section

attribute [local simp] Function.swap

/-!
# The printer of the tables of the cap system at the members of a family

Lemmas 15.17 and 15.24.

At a member `C` of the phase calculation over an abstract action, the selecting readers of a tree state read on every
letter fix every vector fixed by the projection onto its pieces at `C` (`PhaseComp.posReader_fix_of_readAt`), so the
vector tables of a family fixed by that projection at the compressed cup tree `v′` are those at `Π c^*`
(`PhaseComp.vBlk_vPrime_costateVecsAt`); and the readout of a self-adjoint corner family at `v` followed by the ambient
vectors of the labels returns the vector table of the family of the labels at `v`
(`PhaseComp.readoutProgram_labelFamilyAt`).

From the tree input of a shaped input, two basis tuples and a list of labels, `PhaseWire.capPrinterAt` reads the word
of pieces and the colour codes, the entries of the tree of the fold of `v′` at the members of a family token by token,
and from them the entries of the fold of the ambient vector of every label (`PhaseWire.relabelProgramAt`); it runs the
capped fold on each. When the member code reached from `i₀` along the word is the code of a member, it prints on a
nonempty word the readout of the tables of the fold of `v′`, of its first vector table and of the first vector table of
the fold of every label, and on the empty word the block of the first member of the family of the fold at `v′` once for
each label; when the word reaches no member, it prints a zero block for each label (`PhaseWire.capOutAt`,
`PhaseWire.capPrinterAt_run`).
-/

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Statement
open SymPlGH.Evaluation.Odd.Phase (PTree PhysTreeInput physTreeInputBits)
open SymPlGH.Complexity.TM2ThreadedListFold
open RecordDatum JoinCore JoinProg KeyProg CombProg
open Bend
open scoped BigOperators Kronecker

local notation "NB" => natBitEncoding
local notation "NL" => listBitEncoding natBitEncoding

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}

/-! ## The readers and the readout at a member -/

namespace PhaseComp

open VerificationData (submatrix_cast_rfl)

variable {V : VerShared R laws} {A : PhaseAction V} (C : PhaseComp A)

/-- **The reader at a position, at the slot of its piece, fixes every vector fixed by the projection onto the
pieces at the member** (Lemma 15.17): the projection is the cut by the member times the product of the selecting
readers. -/
theorem posReader_fix_of_pieceProjAt (U : List (Fin V.pieces)) {Y : Type}
    (X : Matrix (R.Reg × WordIdx R.letterDim (U.map V.base)) Y L.K)
    (hX : atUnit (R.regAlgebra laws) (pieceProj laws V.reader C.comp U) * X = X) (q : ℕ) (hq : q < U.length) :
    R.posReader laws (U.map V.base) q (V.slotOf U[q]) * X = X := by
  have hP : atUnit (R.regAlgebra laws) (pieceProj laws V.reader C.comp U) =
      (R.leftMul C.comp ⊗ₖ (1 : Matrix (WordIdx R.letterDim (U.map V.base)) (WordIdx R.letterDim (U.map V.base)) L.K))
        * R.selL laws (U.map V.base) (V.pieceSlots U) := by
    show atUnit (R.regAlgebra laws) (ocut R C.comp (readerWord laws V.reader U)) = _
    rw [atUnit_ocut, V.atUnit_readerWord U]
  rw [hP] at hX
  have huniq : ∀ p ∈ V.pieceSlots U, p.1 = q → p.2 = V.slotOf U[q] := by
    intro p hp hpq
    obtain ⟨q', hq', rfl⟩ := V.mem_pieceSlots hp
    simp only at hpq
    subst hpq
    rfl
  have hcomm : (R.leftMul C.comp ⊗ₖ
      (1 : Matrix (WordIdx R.letterDim (U.map V.base)) (WordIdx R.letterDim (U.map V.base)) L.K)) *
        R.posReader laws (U.map V.base) q (V.slotOf U[q]) =
      R.posReader laws (U.map V.base) q (V.slotOf U[q]) * (R.leftMul C.comp ⊗ₖ
        (1 : Matrix (WordIdx R.letterDim (U.map V.base)) (WordIdx R.letterDim (U.map V.base)) L.K)) := by
    have h := R.twisted_posReader laws (U.map V.base) q (V.slotOf U[q]) C.comp
    rw [laws.slotAction_one, Matrix.one_mulVec] at h
    exact h.symm
  rw [← hX, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← hcomm, Matrix.mul_assoc (R.leftMul C.comp ⊗ₖ _),
    R.posReader_mul_selL laws _ q _ _ (V.mem_pieceSlots_of_lt U q hq) huniq]

/-- **The selecting readers of a tree state read on every letter fix every vector fixed by the projection onto its
pieces at the member** (Lemmas 15.17 and 15.24). -/
theorem posReader_fix_of_readAt {w : List (Fin R.letters)} (U : List (Fin V.pieces)) (h : U.map V.base = w)
    {t₀ : Expr R.signature [] w} (ht₀ : IsFlatTreeState t₀) (t : Expr R.signature [] w) (he : t = readAll t₀)
    (ℓ : Expr.Labels R.Perms R.readerCount t) {pa : (a : Fin R.letters) → Option (Fin (R.readerCount a)) → Fin V.pieces}
    (hpa : ∀ a ∈ Set.range V.base, ∀ i, (V.slotOf (pa a (some i)) : ℕ) = i.val)
    (hU : U = treeSel R.slotAct (R.pieceOfTable pa) t ℓ)
    {Y : Type}
    (X : Matrix (R.Reg × WordIdx R.letterDim (U.map V.base)) Y L.K)
    (hX : atUnit (R.regAlgebra laws) (pieceProj laws V.reader C.comp U) * X = X) (q : ℕ) (hq : q < U.length) (i : ℕ)
    (hi : R.readSlot (treeVertices R.slotAct t ℓ) q = some i) :
    R.posReader laws (U.map V.base) q i * X = X := by
  subst h he
  obtain ⟨sl, hsl, hsel⟩ := R.treeSel_readAll pa ht₀ ℓ
  have hqw : q < (U.map V.base).length := by simpa using hq
  have hUq : U[q] = pa (U.map V.base)[q] (some (sl ⟨q, hqw⟩)) := by
    rw [List.getElem_of_eq (hU.trans hsel) hq, List.getElem_ofFn]
    rfl
  have hslot : V.slotOf U[q] = i := by
    rw [hUq, hpa ((U.map V.base)[q]) (by simp)]
    have hs := hsl ⟨q, hqw⟩
    rw [hi] at hs
    exact (Option.some_injective _ hs).symm
  rw [← hslot]
  exact C.posReader_fix_of_pieceProjAt U X hX q hq

/-- **The vector tables of a family fixed by the projection onto the pieces at the member at a projected vector** are
those at the vector: the projection is self-adjoint. -/
theorem vBlk_pieceProj_mulAt (U : List (Fin V.pieces)) {k : ℕ}
    (f : Fin k → Matrix (R.Reg × WordIdx R.letterDim (U.map V.base)) (R.Reg × Unit) L.K)
    (hf : ∀ j, atUnit (R.regAlgebra laws) (pieceProj laws V.reader C.comp U) * f j = f j)
    (v : Matrix (R.Reg × WordIdx R.letterDim (U.map V.base)) (R.Reg × Unit) L.K) :
    vBlk R f (atUnit (R.regAlgebra laws) (pieceProj laws V.reader C.comp U) * v) = vBlk R f v := by
  have key : ∀ j, R.adj (f j) * (atUnit (R.regAlgebra laws) (pieceProj laws V.reader C.comp U) * v) =
      R.adj (f j) * v := by
    intro j
    rw [← Matrix.mul_assoc, ← adj_pieceProj_atUnit C U, ← R.adj_mul, hf j]
  unfold vBlk
  congr 1
  funext j
  rw [key j]

/-- **The vector tables of a family fixed by the projection onto the pieces at the member at the compressed cup tree
are those at `Π c^*`** (Lemma 15.24), at the word of pieces selected from a shaped input read at every
position. -/
theorem vBlk_vPrime_costateVecsAt (x : ShapedInput R) (hx : x.IsRead) (U : List (Fin V.pieces))
    (hU : U.map V.base = x.word) {pa : (a : Fin R.letters) → Option (Fin (R.readerCount a)) → Fin V.pieces}
    (hpa : ∀ a ∈ Set.range V.base, ∀ i, (V.slotOf (pa a (some i)) : ℕ) = i.val)
    (hsel : U = treeSel R.slotAct (R.pieceOfTable pa) x.tree x.treeLabels)
    {B : DTree (DNode R) × List (Option (Fin R.letters))} (hB : R.cupTreeOf laws x.caps x.capLabels = some B)
    {V' : Matrix (R.Reg × WordIdx R.letterDim x.word) (R.Reg × Unit) L.K}
    (hV' : R.TreeRep laws V' (some (R.vPrimeTree laws (w := x.word) (treeVertices R.slotAct x.tree x.treeLabels)
      (List.finRange x.word.length) B)))
    {k : ℕ} (f : Fin k → Matrix (R.Reg × WordIdx R.letterDim (U.map V.base)) (R.Reg × Unit) L.K)
    (hf : ∀ j, atUnit (R.regAlgebra laws) (pieceProj laws V.reader C.comp U) * f j = f j) :
    vBlk R f (V'.submatrix (Equiv.prodCongr (Equiv.refl R.Reg)
        (Equiv.cast (congrArg (WordIdx R.letterDim) hU))) id) =
      vBlk R f (atUnit (R.regAlgebra laws) (pieceProj laws V.reader C.comp U) *
        VerShared.costateVec (V := V) x U hU) := by
  obtain ⟨word, tree, caps, isTree, isCaps, rootLabel, treeLabels, capLabels⟩ := x
  unfold ShapedInput.IsRead at hx
  dsimp only at hx hU hsel hB hV' ⊢
  obtain ⟨t₀, ht₀, he⟩ := hx
  subst hU
  rw [submatrix_cast_rfl, C.vBlk_pieceProj_mulAt U f hf]
  have hc : VerShared.costateVec (V := V)
      ⟨U.map V.base, tree, caps, isTree, isCaps, rootLabel, treeLabels, capLabels⟩ U rfl =
      R.adj (R.termX laws caps capLabels) := by
    unfold VerShared.costateVec
    rw [atUnit_oadj]
    rfl
  rw [hc]
  refine R.vBlk_vPrime laws isCaps capLabels hB _ hV' f fun j q i hi => ?_
  have hq : q.val < U.length := by simpa using q.isLt
  exact C.posReader_fix_of_readAt U rfl ht₀ tree he treeLabels hpa hsel (f j) (hf j) q.val hq i hi

variable {C}

include laws in
/-- **The readout in the family of a list of labels at a member** (the family of `CapSystemTables`, Lemma 15.24):
from the tables and the vector tables of a corner family of a self-adjoint corner projection `𝔇 = stateMat U D` at
`v` followed by the ambient vectors of the labels, the program returns the vector table of the family of the labels
at `v`. -/
theorem readoutProgram_labelFamilyAt (U : List (Fin V.pieces)) (D : C.NMor [] U)
    (hD : R.adj (stateMat U D) = stateMat U D) {k : ℕ}
    (g : Fin k → Matrix (R.Reg × WordIdx R.letterDim (U.map V.base)) (R.Reg × Unit) L.K)
    (hg : IsCornerFamily laws (stateMat U D) g)
    (v : Matrix (R.Reg × WordIdx R.letterDim (U.map V.base)) (R.Reg × Unit) L.K)
    (hv : R.RightLinVec laws v) (labs : List (List (ℕ × ℕ)))
    (ops : List (Matrix (R.Reg × WordIdx R.letterDim (U.map V.base)) (R.Reg × WordIdx R.letterDim (U.map V.base)) L.K))
    (gram : Fin ops.length) (hgram : ops.get gram = 1) :
    (CapRead.readoutProgram (recPres L) R.conj (Fintype.card R.Reg)).run
        ((semTab R g ops, gram.val), vTab R g (v :: labs.map (ambVec laws (U.map V.base)))) =
      vTab R (labelFamily U D labs) [v] := by
  rw [readoutProgram_correct laws (stateMat U D) hD g hg v hv _ ops gram hgram]
  simp only [vTab, List.map_cons, List.map_nil, vBlk]
  rw [List.ofFn_congr (List.length_map _)]
  refine congrArg (fun l => [l]) (congrArg List.ofFn (funext fun j => ?_))
  simp [labelFamily]

end PhaseComp

/-! ## The program -/

namespace PhaseWire

open VerificationData (EntryU entryUBits rootLines capTokU capTokU_run zeroBlk)

variable {V : VerShared R laws} {A : PhaseAction V}

section Printer

variable (Wa : PhaseWire A) (F : PhaseFamily A) {M : ℕ} (eι : F.ι ≃ Fin M) (P : PhaseRecipe R laws) {dc : ℕ}
  (pc : R.Perms → Fin dc) (hpc : Function.Injective pc)
  (pa : (a : Fin R.letters) → Option (Fin (R.readerCount a)) → Fin V.pieces)

variable (A) in
/-- **The value of the root of the capped fold of a list of entries** with the key extension of the action. -/
def capFoldRootAt (Cf ef : ℕ) (es : List (EntryU L.K)) : NodeVal (recPres L).K × A.keyExtAt.E :=
  ((EvenProg.boundedFold (stackXBits (recPres L) A.keyExtAt) (entryXBits (recPres L) A.keyExtAt)
      (joinStepXr (recPres L) R.conj (Fintype.card R.Reg) A.keyExtAt) [] Cf ef).run ([], es.reverse))[0]?.getD
    (valX₀ A.keyExtAt)

variable (A) in
/-- **The value of the root of the capped fold of a program of entries.** -/
def capFoldRootAtProgram {X : Type} {eX : BitEncoding X} (Cf ef : ℕ)
    (ent : Program X (List (EntryU (recPres L).K)) eX (listBitEncoding (entryUBits L))) :
    Program X (NodeVal (recPres L).K × A.keyExtAt.E) eX (valXBits (recPres L) A.keyExtAt) :=
  (getAt (valXBits (recPres L) A.keyExtAt) (valX₀ A.keyExtAt)).comp ((constant eX NB 0).fanout
    ((EvenProg.boundedFold (stackXBits (recPres L) A.keyExtAt) (entryXBits (recPres L) A.keyExtAt)
      (joinStepXr (recPres L) R.conj (Fintype.card R.Reg) A.keyExtAt) [] Cf ef).comp
      ((constant eX (stackXBits (recPres L) A.keyExtAt) []).fanout (A.revEntriesAt ent))))

/-- The program of the root of the cap fold, at the members of a family, computes it. -/
theorem capFoldRootAtProgram_run {X : Type} {eX : BitEncoding X} (Cf ef : ℕ)
    (ent : Program X (List (EntryU (recPres L).K)) eX (listBitEncoding (entryUBits L))) (x : X) :
    (capFoldRootAtProgram A Cf ef ent).run x = capFoldRootAt A Cf ef (ent.run x) := by
  simp only [capFoldRootAtProgram, capFoldRootAt, Program.comp_run, Program.fanout_run, constant_run,
    PhaseAction.revEntriesAt_run, selectFramedListGetD_run]

variable (A) in
/-- The vector tables of a value of the fold. -/
def vtabsAtProgram {X : Type} {eX : BitEncoding X}
    (r : Program X (NodeVal (recPres L).K × A.keyExtAt.E) eX (valXBits (recPres L) A.keyExtAt)) :
    Program X (VTab L.K) eX (vtabBits L) :=
  (projectFirst (vtabBits L) labelsBits).comp
    ((projectSecond (tabBitsL L) (prodBitEncoding (vtabBits L) labelsBits)).comp
      ((projectFirst (nodeValBits (recPres L)) A.keyExtAt.bits).comp r))

variable (A) in
/-- The tables of a value of the fold. -/
def tabsAtProgram {X : Type} {eX : BitEncoding X}
    (r : Program X (NodeVal (recPres L).K × A.keyExtAt.E) eX (valXBits (recPres L) A.keyExtAt)) :
    Program X (Tab L.K) eX (tabBitsL L) :=
  (projectFirst (tabBitsL L) (prodBitEncoding (vtabBits L) labelsBits)).comp
    ((projectFirst (nodeValBits (recPres L)) A.keyExtAt.bits).comp r)

/-- **The value of the root of the fold of the compressed cup tree** at the member `i₀`, from the node codes of the
compressed cup tree and the pairs of the pieces and the colour codes. -/
def capRootAt (i₀ : F.ι) (Cf ef : ℕ) (toks : List (PNode R)) (prs : List (ℕ × ℕ)) :
    NodeVal (recPres L).K × A.keyExtAt.E :=
  capFoldRootAt A Cf ef (progEntriesAt Wa F eι [1] (eι i₀).val toks prs)

/-- **The value of the root of the fold of the ambient vector of a label** at the member `i₀`. -/
def capRootLAt (i₀ : F.ι) (Cf ef : ℕ) (toks : List (PNode R)) (prs : List (ℕ × ℕ)) (ℓ : List (ℕ × ℕ)) :
    NodeVal (recPres L).K × A.keyExtAt.E :=
  capFoldRootAt A Cf ef ((relabelProgramAt Wa F eι [1]).run (ℓ, progEntriesAt Wa F eι [1] (eι i₀).val toks prs))

/-- **The vector tables printed for the cap system** at the member `i₀`, from the node codes of the compressed cup
tree, the pairs of the pieces and the colour codes, the labels, the number `n` of pieces and the member code `m`
reached along them: when `m` is not the code of a member, a zero block for each label; on the empty word the block of
the first member of the family at the compressed cup tree, once for each label; otherwise the readout of the tables of
the fold of the compressed cup tree, of its first vector table and of the first vector table of the fold of every
label. -/
def capOutAt (i₀ : F.ι) (Cf ef : ℕ) (toks : List (PNode R)) (prs : List (ℕ × ℕ)) (labs : List (List (ℕ × ℕ)))
    (n m : ℕ) : VTab L.K :=
  if m < M then
    if n = 0 then
      [labs.map fun _ => (((Wa.capRootAt F eι i₀ Cf ef toks prs).1.2.1[0]?.getD [])[0]?.getD (zeroBlk R))]
    else (CapRead.readoutProgram (recPres L) R.conj (Fintype.card R.Reg)).run
      (((Wa.capRootAt F eι i₀ Cf ef toks prs).1.1, 0),
        (Wa.capRootAt F eι i₀ Cf ef toks prs).1.2.1.take 1 ++
          (labs.map fun ℓ => (Wa.capRootLAt F eι i₀ Cf ef toks prs ℓ).1.2.1.take 1).flatten)
  else [labs.map fun _ => zeroBlk R]

/-- **The pieces of the tree input read through a table of pieces**, as a program on the input of the tables. -/
def capPcsAtProgram : Program (MemberProg.TabIn P pc hpc) (List ℕ) (MemberProg.tabInBits P pc hpc) NL :=
  (R.rawPiecesInputProgram laws P pc hpc R.slotAct pa).comp
    ((projectFirst (MemberProg.rawBits P pc hpc) (prodBitEncoding NL NL)).comp
      (projectFirst (prodBitEncoding (MemberProg.rawBits P pc hpc) (prodBitEncoding NL NL)) labelsBits))

/-- The program of the cap pieces, at the members of a family, computes them. -/
theorem capPcsAtProgram_run (raw : MemberProg.RawIn P pc hpc) (zs : List ℕ × List ℕ) (labs : List (List (ℕ × ℕ))) :
    (capPcsAtProgram P pc hpc pa).run ((raw, zs), labs) = R.rawPieces (R.physCodes pc hpc) pa raw.2.1 := by
  simp only [capPcsAtProgram, Program.comp_run, projectFirst_run, rawPiecesInputProgram_run]

/-- **The entries of the fold of the compressed cup tree** at the member `i₀`, as a program on the input of the
tables: the entries of the tree of the fold read token by token, at the node codes of the second tree and the pairs of
the pieces and the colour codes. -/
def capEntAtProgram (i₀ : F.ι) :
    Program (MemberProg.TabIn P pc hpc) (List (EntryU (recPres L).K)) (MemberProg.tabInBits P pc hpc)
      (listBitEncoding (entryUBits L)) :=
  let ri : Program (MemberProg.TabIn P pc hpc) (MemberProg.RawIn P pc hpc × (List ℕ × List ℕ))
      (MemberProg.tabInBits P pc hpc) (prodBitEncoding (MemberProg.rawBits P pc hpc) (prodBitEncoding NL NL)) :=
    projectFirst _ labelsBits
  let idx := (projectSecond (MemberProg.rawBits P pc hpc) (prodBitEncoding NL NL)).comp ri
  Wa.entriesProgramAt F eι [1] (R.physCodes pc hpc) (eι i₀).val ((capTokU P pc hpc).comp ri)
    (colourPairsProgram.comp ((capPcsAtProgram P pc hpc pa).fanout idx))

/-- The program of the cap entries, at the members of a family, computes them. -/
theorem capEntAtProgram_run (i₀ : F.ι) (raw : MemberProg.RawIn P pc hpc) (xs ys : List ℕ)
    (labs : List (List (ℕ × ℕ))) :
    (Wa.capEntAtProgram F eι P pc hpc pa i₀).run ((raw, (xs, ys)), labs) =
      progEntriesAt Wa F eι [1] (eι i₀).val (raw.2.1.map (R.physCodes pc hpc).dec)
        (colourPairsProgram.run (R.rawPieces (R.physCodes pc hpc) pa raw.2.1, (xs, ys))) := by
  simp only [capEntAtProgram, entriesProgramAt_run Wa F eι _ _ (eι i₀).isLt.le, Program.comp_run, Program.fanout_run,
    projectFirst_run, projectSecond_run, capTokU_run, capPcsAtProgram_run]

/-- **The printer of the tables of the cap system at the member `i₀`** (Lemma 15.24): from the tree input of a shaped
input, two basis tuples and a list of labels, the vector tables of `capOutAt` at the node codes of the compressed cup
tree, the pairs of the pieces read from it with the colour codes, the labels, the number of pieces and the member code
reached along them. -/
def capPrinterAt (i₀ : F.ι) (Cf ef : ℕ) :
    Program (MemberProg.TabIn P pc hpc) (VTab L.K) (MemberProg.tabInBits P pc hpc) (vtabBits L) :=
  let RB := MemberProg.rawBits P pc hpc
  let IB := MemberProg.tabInBits P pc hpc
  let K3 := listBitEncoding (listBitEncoding (listBitEncoding (recPres L).bitEncoding))
  let labs : Program (MemberProg.TabIn P pc hpc) (List (List (ℕ × ℕ))) IB labelsBits :=
    projectSecond (prodBitEncoding RB (prodBitEncoding NL NL)) labelsBits
  let ent := Wa.capEntAtProgram F eι P pc hpc pa i₀
  let root₀ := capFoldRootAtProgram A Cf ef ent
  let vt₀ := vtabsAtProgram A root₀
  let entL : Program (List (ℕ × ℕ) × MemberProg.TabIn P pc hpc) (List (EntryU (recPres L).K))
      (prodBitEncoding PL IB) (listBitEncoding (entryUBits L)) :=
    (relabelProgramAt Wa F eι [1]).comp ((projectFirst PL IB).fanout (ent.comp (projectSecond PL IB)))
  let vtL := (takeFramedList K3).comp ((constant (prodBitEncoding PL IB) NB 1).fanout
    (vtabsAtProgram A (capFoldRootAtProgram A Cf ef entL)))
  let full := (CapRead.readoutProgram (recPres L) R.conj (Fintype.card R.Reg)).comp
    (((tabsAtProgram A root₀).fanout (constant IB NB 0)).fanout ((appendFramedList K3).comp
      (((takeFramedList K3).comp ((constant IB NB 1).fanout vt₀)).fanout
        ((flattenFramedList K3).comp (mapOver labs vtL)))))
  let blk : Program (List (ℕ × ℕ) × MemberProg.TabIn P pc hpc) (List (List L.K)) (prodBitEncoding PL IB)
      (listBitEncoding (listBitEncoding (recPres L).bitEncoding)) :=
    (getAt (listBitEncoding (listBitEncoding (recPres L).bitEncoding)) (zeroBlk R)).comp
      ((constant (prodBitEncoding PL IB) NB 0).fanout ((getAt K3 []).comp
        ((constant (prodBitEncoding PL IB) NB 0).fanout (vt₀.comp (projectSecond PL IB)))))
  let empty := (singletonFramedList K3).comp (mapOver labs blk)
  let zeros : Program (List (ℕ × ℕ) × MemberProg.TabIn P pc hpc) (List (List L.K)) (prodBitEncoding PL IB)
      (listBitEncoding (listBitEncoding (recPres L).bitEncoding)) :=
    constant (prodBitEncoding PL IB) (listBitEncoding (listBitEncoding (recPres L).bitEncoding)) (zeroBlk R)
  let dead := (singletonFramedList K3).comp (mapOver labs zeros)
  let alive := kLt ((F.memFoldProgram eι (eι i₀).val).comp (capPcsAtProgram P pc hpc pa)) (kConst M)
  kIf (vtabBits L) alive (kIf (vtabBits L) (kEq ((lengthFramedList NB).comp (capPcsAtProgram P pc hpc pa)) (kConst 0)) empty
    full) dead

/-- **The printer of the tables of the cap system computes `capOutAt`.** -/
theorem capPrinterAt_run (i₀ : F.ι) (Cf ef : ℕ) (raw : MemberProg.RawIn P pc hpc) (xs ys : List ℕ)
    (labs : List (List (ℕ × ℕ))) :
    (Wa.capPrinterAt F eι P pc hpc pa i₀ Cf ef).run ((raw, (xs, ys)), labs) =
      Wa.capOutAt F eι i₀ Cf ef (raw.2.1.map (R.physCodes pc hpc).dec)
        (colourPairsProgram.run (R.rawPieces (R.physCodes pc hpc) pa raw.2.1, (xs, ys))) labs
        (R.rawPieces (R.physCodes pc hpc) pa raw.2.1).length
        (F.memFold eι (eι i₀).val (R.rawPieces (R.physCodes pc hpc) pa raw.2.1)) := by
  have hi₀ : (eι i₀).val ≤ M := (eι i₀).isLt.le
  simp only [capPrinterAt, capOutAt, capRootAt, capRootLAt, kIf_run, kEq_run, kLt_run, Nat.beq_eq, Nat.blt_eq,
    Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run, constant_run, lengthFramedList_run,
    capPcsAtProgram_run, capEntAtProgram_run, capFoldRootAtProgram_run, vtabsAtProgram, tabsAtProgram, mapOver_run, takeFramedList_run,
    flattenFramedList_run, appendFramedList_run, singletonFramedList_run, selectFramedListGetD_run,
    PhaseFamily.memFoldProgram_run F eι hi₀]

end Printer

end PhaseWire

end SymPlGH.Evaluation.Odd.Record
