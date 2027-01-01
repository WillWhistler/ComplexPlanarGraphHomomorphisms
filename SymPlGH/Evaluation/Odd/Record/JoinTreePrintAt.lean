module

public import SymPlGH.Evaluation.Odd.Record.JoinTreeFoldAt
public import SymPlGH.Evaluation.Odd.Record.EntriesProgramAt
public import SymPlGH.Evaluation.Odd.Record.JoinTreePrint
public import SymPlGH.Evaluation.Odd.Record.JoinLabelsAt

@[expose] public section

attribute [local simp] Function.swap

/-!
# The printer of the tree of intervals of the tree state at the members of a family

See Section 15.

From the tree input of a shaped input and two basis tuples of its word of pieces, `PhaseWire.treePrinterAt` reads the
word of pieces from the compressed cup tree, the pairs of the pieces and the colour codes, the entries of the tree of
the fold at the members of a family token by token (`PhaseWire.entriesProgramAt`, the member codes read along the
pieces), runs the capped fold over the reversed entries, and prints the labels and the first `a' + 2` vector tables of
the root, the codes of the pieces and the colour codes, when the member code reached from `i₀` along the whole word is
the code of a member; otherwise it prints no labels (`PhaseWire.treePrinterAt_run`).

When the word reaches a member, the family at the root is the family of the corner of the class map at `i₀`
(`PhaseWire.foldU_eval`), its first vectors the tree state and its left multiples by the block idempotents, the corner
absorbing the projection onto the selected pieces (`PhaseComp.pieceProj_mul_stateMat_corner`,
`PhaseWire.vTab_rootLinesAt`). When it reaches none, the member cuts the readers of the word to zero
(`PhaseFamily.Laws.trm_none`), so the corner acts as zero and the empty family is a corner family in columns. So the
printer prints the labels and the vector tables of a corner family in columns (`PhaseWire.treePrinterAt_correct`,
`PhaseWire.joinTreePrinter_of_family`).
-/

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Statement
open SymPlGH.Complexity.TM2ThreadedListFold
open SymPlGH.Evaluation.Odd.Phase (PTree PhysTreeInput physTreeInputBits)
open RecordDatum JoinCore JoinProg KeyProg
open scoped BigOperators

local notation "NB" => natBitEncoding
local notation "NL" => listBitEncoding natBitEncoding

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}

namespace PhaseComp

open VerShared (opCoords classAverageOp)

variable {V : VerShared R laws} {A : PhaseAction V} {C : PhaseComp A}

/-- **The corner absorbs the projection onto the selected pieces** at the member: the action of the corner is fixed by
the readers of the word on its input (`ActionLaws.act_readerWord`); it is self-adjoint, so it is fixed by the readers
on its output; and it is cut by the member. -/
theorem pieceProj_mul_stateMat_corner (hA : A.Laws) (hAL : C.ActionLaws) {U : List (Fin V.pieces)} {Cl : Type}
    [Fintype Cl] [DecidableEq Cl] (cls : Fin U.length → Cl) (hcls : ∀ a b, cls a = cls b → U.get a = U.get b)
    (D : C.NMor [] U) (hD : D.ω = opCoords U (V.classAverageOp U cls)) :
    atUnit (R.regAlgebra laws) (pieceProj laws V.reader C.comp U) * stateMat U D = stateMat U D := by
  have hadj := stateMat_corner_adj hAL cls hcls D hD
  have h1 : stateMat U D * atUnit (R.regAlgebra laws) (readerWord laws V.reader U) = stateMat U D := by
    have h := congrArg (atUnit (R.regAlgebra laws)) (hAL.act_readerWord U D)
    rw [PhaseMember.atU_ocomp] at h
    exact h
  have h2 : atUnit (R.regAlgebra laws) (readerWord laws V.reader U) * stateMat U D = stateMat U D := by
    have h := congrArg R.adj h1
    rw [R.adj_mul, hadj, ← atUnit_oadj, V.oadj_readerWord U] at h
    exact h
  show atUnit (R.regAlgebra laws) (ocut R C.comp (readerWord laws V.reader U)) * stateMat U D = stateMat U D
  rw [PhaseMember.atU_ocut, Matrix.mul_assoc, h2, lc_comp_stateMat hA]

/-- The state vectors of an input at a member have `a' + 2` entries, two corners and one for each block idempotent. -/
theorem length_stateVecs (x : ShapedInput R) (U : List (Fin V.pieces)) (hU : U.map V.base = x.word) {a' : ℕ}
    (blockIdem : Fin (a' + 1) → R.Reg → L.K) : (C.stateVecs x U hU blockIdem).length = a' + 2 := by
  simp [stateVecs]

end PhaseComp

namespace PhaseAction

open VerificationData (EntryU entryUBits)

variable {V : VerShared R laws} (A : PhaseAction V)

/-- **The reversed entries of a program of entries**, in the encoding of the entries of the fold with the key
extension of the action. -/
def revEntriesAt {X : Type} {eX : BitEncoding X}
    (ent : Program X (List (EntryU (recPres L).K)) eX (listBitEncoding (entryUBits L))) :
    Program X (List ((Bool × (NodeVal (recPres L).K × A.keyExtAt.E)) × JoinData (recPres L).K)) eX
      (listBitEncoding (entryXBits (recPres L) A.keyExtAt)) :=
  (reverseFramedList (entryXBits (recPres L) A.keyExtAt)).comp ent

/-- Running `revEntriesAt` reverses the entries computed by `ent`. -/
theorem revEntriesAt_run {X : Type} {eX : BitEncoding X}
    (ent : Program X (List (EntryU (recPres L).K)) eX (listBitEncoding (entryUBits L))) (x : X) :
    (A.revEntriesAt ent).run x = (ent.run x).reverse :=
  rfl

end PhaseAction

namespace PhaseWire

open VerificationData (rootLines lineInsert_lc vTab_take_rootLines treeTokU treeTokU_run recordRaw_tokens
  atUnit_ocast_submatrix codesAt pTemplateU)
open VerShared (vops_of_dim_one trackU_root classLetters_of_eq colourPairsProgram_run colourCodesProgram_run dim_trackU)
open VerShared (opCoords classAverageOp)

variable {V : VerShared R laws} {A : PhaseAction V}

/-! ## The vector tables of the root -/

/-- **The vector tables of a family without members** list no block for each vector. -/
theorem vTab_of_length_zero {m : Type} [Fintype m] {n : ℕ} (hn : n = 0) (f : Fin n → Matrix m (R.Reg × Unit) L.K)
    (vs : List (Matrix m (R.Reg × Unit) L.K)) : vTab R f vs = List.replicate vs.length [] := by
  subst hn
  apply List.ext_getElem (by simp [vTab])
  intro k h₁ h₂
  simp [vTab, vBlk]

/-- **The first vector tables of the root at a member** are those of the tree state and of its left multiples by the
block idempotents, when the family is fixed by a corner that absorbs the projection onto the selected pieces. -/
theorem vTab_rootLinesAt {C : PhaseComp A} (x : ShapedInput R) (U : List (Fin V.pieces))
    (hU : U.map V.base = x.word) {n : ℕ}
    (f : Fin n → Matrix (R.Reg × WordIdx R.letterDim (U.map V.base)) (R.Reg × Unit) L.K) (D : C.NMor [] U)
    (hfix : ∀ j, PhaseComp.stateMat U D * f j = f j)
    (hP : atUnit (R.regAlgebra laws) (pieceProj laws V.reader C.comp U) * PhaseComp.stateMat U D =
      PhaseComp.stateMat U D)
    {a' : ℕ} (blockIdem : Fin (a' + 1) → R.Reg → L.K) :
    vTab R f ((rootLines R blockIdem).map fun G =>
        R.lineInsert (W := WordIdx R.letterDim (U.map V.base)) G * VerShared.stateVec (V := V) x U hU) =
      vTab R f (C.stateVecs x U hU blockIdem) := by
  have hadj : ∀ j, R.adj (f j) * atUnit (R.regAlgebra laws) (pieceProj laws V.reader C.comp U) = R.adj (f j) := by
    intro j
    rw [← PhaseComp.adj_pieceProj_atUnit C U, ← R.adj_mul, ← hfix j, ← Matrix.mul_assoc, hP]
  have hv : vBlk R f (atUnit (R.regAlgebra laws) (pieceProj laws V.reader C.comp U) *
      VerShared.stateVec (V := V) x U hU) = vBlk R f (VerShared.stateVec (V := V) x U hU) := by
    unfold vBlk
    simp only [← Matrix.mul_assoc, hadj]
  simp only [rootLines, List.map_cons, List.map_ofFn, PhaseComp.stateVecs, vTab, lineInsert_one, Matrix.one_mul,
    Function.comp_def, lineInsert_lc, hv]

/-! ## The program -/

section Printer

variable (Wa : PhaseWire A) (F : PhaseFamily A) {M : ℕ} (eι : F.ι ≃ Fin M)

/-- **The entries of a word of tokens with a root token first** are those of the word after it. -/
theorem progEntriesAt_root (Γ₀ : List (Matrix (R.Reg × Unit) (R.Reg × Unit) L.K)) (m : ℕ) (s : Bool)
    (toks : List (PNode R)) (prs : List (ℕ × ℕ)) :
    progEntriesAt Wa F eι Γ₀ m (PNode.root s :: toks) prs = progEntriesAt Wa F eι Γ₀ m toks prs := by
  simp [progEntriesAt, pTemplateU, pLetters, PhaseFamily.memFold_nil]

/-- **The value of the root of the capped fold of the entries of a word of tokens** at the member `i₀`. -/
def foldRootAt (i₀ : F.ι) {a' : ℕ} (blockIdem : Fin (a' + 1) → R.Reg → L.K) (Cf ef : ℕ) (toks : List (PNode R))
    (prs : List (ℕ × ℕ)) : NodeVal (recPres L).K × A.keyExtAt.E :=
  ((EvenProg.boundedFold (stackXBits (recPres L) A.keyExtAt) (entryXBits (recPres L) A.keyExtAt)
      (joinStepXr (recPres L) R.conj (Fintype.card R.Reg) A.keyExtAt) [] Cf ef).run
    ([], (progEntriesAt Wa F eι (rootLines R blockIdem) (eι i₀).val toks prs).reverse))[0]?.getD
      (valX₀ A.keyExtAt)

variable (P : PhaseRecipe R laws) {dc : ℕ} (pc : R.Perms → Fin dc) (hpc : Function.Injective pc)
  (pa : (a : Fin R.letters) → Option (Fin (R.readerCount a)) → Fin V.pieces)

/-- **The printer of the tree of intervals of the tree state at the members of a family**
(Section 15): from the tree input of a shaped input and two basis tuples, when the member code reached from `i₀` along
the word of pieces is the code of a member, the labels and the first `a' + 2` vector tables of the root of the capped
fold of the entries of the tree state, and otherwise no labels; then the codes of the pieces read from the compressed
cup tree and the colour codes. -/
def treePrinterAt (i₀ : F.ι) {a' : ℕ} (blockIdem : Fin (a' + 1) → R.Reg → L.K) (Cf ef : ℕ) :
    Program (PhysTreeInput (F := (R.recordTreeEncodingV laws P pc hpc R.slotAct).frame)
        (R.recordTreeEncodingV laws P pc hpc R.slotAct).T P.spinors.size × (List ℕ × List ℕ))
      ((List (List (ℕ × ℕ)) × VTab L.K) × (List ℕ × List ℕ))
      (prodBitEncoding (physTreeInputBits (F := (R.recordTreeEncodingV laws P pc hpc R.slotAct).frame)
        (R.recordTreeEncodingV laws P pc hpc R.slotAct).T P.spinors.size) (prodBitEncoding NL NL))
      (prodBitEncoding (prodBitEncoding labelsBits (vtabBits L)) (prodBitEncoding NL NL)) :=
  let RB := physTreeInputBits (F := (R.recordTreeEncodingV laws P pc hpc R.slotAct).frame)
    (R.recordTreeEncodingV laws P pc hpc R.slotAct).T P.spinors.size
  let IB := prodBitEncoding RB (prodBitEncoding NL NL)
  let raw := projectFirst RB (prodBitEncoding NL NL)
  let idx := projectSecond RB (prodBitEncoding NL NL)
  let tok := treeTokU P pc hpc
  let pcs := (R.rawPiecesInputProgram laws P pc hpc R.slotAct pa).comp raw
  let ent := Wa.entriesProgramAt F eι (rootLines R blockIdem) (R.physCodes pc hpc) (eι i₀).val tok
    (colourPairsProgram.comp (pcs.fanout idx))
  let st := (EvenProg.boundedFold (stackXBits (recPres L) A.keyExtAt) (entryXBits (recPres L) A.keyExtAt)
      (joinStepXr (recPres L) R.conj (Fintype.card R.Reg) A.keyExtAt) [] Cf ef).comp
    ((constant IB (stackXBits (recPres L) A.keyExtAt) []).fanout
      (A.revEntriesAt ent))
  let nv := (projectFirst (nodeValBits (recPres L)) A.keyExtAt.bits).comp
    ((getAt (valXBits (recPres L) A.keyExtAt) (valX₀ A.keyExtAt)).comp ((constant IB NB 0).fanout st))
  let rest := (projectSecond _ (prodBitEncoding (vtabBits L) labelsBits)).comp nv
  let full := ((projectSecond (vtabBits L) labelsBits).comp rest).fanout ((takeFramedList _).comp
      ((constant IB NB (a' + 2)).fanout ((projectFirst (vtabBits L) labelsBits).comp rest)))
  let alive := kLt ((F.memFoldProgram eι (eι i₀).val).comp pcs) (kConst M)
  (kIf (prodBitEncoding labelsBits (vtabBits L)) alive full
      (constant IB (prodBitEncoding labelsBits (vtabBits L)) ([], List.replicate (a' + 2) []))).fanout
    (pcs.fanout (colourCodesProgram.comp (pcs.fanout idx)))

/-- The tree printer at member `i₀` outputs the folded root tables of the tree when the member index is in range and
the empty tables otherwise, together with the colour codes of the pieces. -/
theorem treePrinterAt_run (i₀ : F.ι) {a' : ℕ} (blockIdem : Fin (a' + 1) → R.Reg → L.K) (Cf ef : ℕ)
    (raw : PhysTreeInput (F := (R.recordTreeEncodingV laws P pc hpc R.slotAct).frame)
      (R.recordTreeEncodingV laws P pc hpc R.slotAct).T P.spinors.size) (xs ys : List ℕ) :
    (Wa.treePrinterAt F eι P pc hpc pa i₀ blockIdem Cf ef).run (raw, (xs, ys)) =
      ((if F.memFold eι (eι i₀).val (R.rawPieces (R.physCodes pc hpc) pa raw.2.1) < M then
          ((Wa.foldRootAt F eι i₀ blockIdem Cf ef (raw.1.map (R.physCodes pc hpc).dec)
              (colourPairsProgram.run (R.rawPieces (R.physCodes pc hpc) pa raw.2.1, (xs, ys)))).1.2.2,
            ((Wa.foldRootAt F eι i₀ blockIdem Cf ef (raw.1.map (R.physCodes pc hpc).dec)
              (colourPairsProgram.run (R.rawPieces (R.physCodes pc hpc) pa raw.2.1, (xs, ys)))).1.2.1).take
                (a' + 2))
        else ([], List.replicate (a' + 2) [])),
        (R.rawPieces (R.physCodes pc hpc) pa raw.2.1,
          colourCodesProgram.run (R.rawPieces (R.physCodes pc hpc) pa raw.2.1, (xs, ys)))) := by
  have hi₀ : (eι i₀).val ≤ M := (eι i₀).isLt.le
  simp only [treePrinterAt, foldRootAt, Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run,
    constant_run, PhaseAction.revEntriesAt_run, takeFramedList_run, selectFramedListGetD_run,
    rawPiecesInputProgram_run, entriesProgramAt_run Wa F eι _ _ hi₀, treeTokU_run, kIf_run, kLt_run,
    PhaseFamily.memFoldProgram_run F eι hi₀, Nat.blt_eq]

end Printer

/-! ## The correctness of the printer -/

section Correct

variable {Wa : PhaseWire A} {F : PhaseFamily A} {M : ℕ} {eι : F.ι ≃ Fin M} (P : PhaseRecipe R laws) {dc : ℕ}
  (pc : R.Perms → Fin dc) (hpc : Function.Injective pc)
  (pa : (a : Fin R.letters) → Option (Fin (R.readerCount a)) → Fin V.pieces)

/-- **The printer prints the labels and the vector tables of a corner family in columns**
(Section 15): on a shaped input whose tree and cup tree are actual, with the word of pieces `ps` read from the cup
tree, read at the member `i₀`, the word `W` of the tree of intervals and a class map `G` refining the pieces with
codes `code ∘ G`, for every corner `D` of the class map at `i₀`. -/
theorem treePrinterAt_correct (hA : A.Laws) (hF : F.Laws) (hW : Wa.Laws) (hC : Wa.CutLaws F)
    (hAL : ∀ i, (F.F i).ActionLaws) (hlive : F.LivePropagates) (i₀ : F.ι) (hlive₀ : ∀ p, (F.F i₀).Live p)
    {a' : ℕ} (blockIdem : Fin (a' + 1) → R.Reg → L.K) {Cl : Type} [Fintype Cl] [DecidableEq Cl] {dmax cg K : ℕ}
    (hK : ∀ Cf ef : ℕ, 2 * K + 2 ≤ Cf → K + 1 ≤ ef →
      ∀ (gc : ℕ → ℕ) (G : ℕ → Cl) (code : Cl → ℕ), Function.Injective code →
      ∀ (letterOf : Cl → Option (Fin V.pieces)), gc = code ∘ G → (∀ k, gc k ≤ cg) →
      ∀ (i : F.ι) (d : ℕ) (T : DTree (DNode R)) (ts : List (Option (Fin R.letters))) (ps : List (Fin V.pieces)),
      ts.length = T.leaves → ps.length = countSome ts →
      (∀ q (hq : q < ps.length), letterOf (G q) = some ps[q]) → (F.trm i ps).isSome → (F.F i).LiveWord ps →
      d ≤ (R.dimMax dmax + 1) ^ R.lenMax →
      (EvenProg.boundedFold (stackXBits (recPres L) A.keyExtAt) (entryXBits (recPres L) A.keyExtAt)
          (joinStepXr (recPres L) R.conj (Fintype.card R.Reg) A.keyExtAt) [] Cf ef).run
        ([], ((Wa.jvU F eι (rootLines R blockIdem) gc i 0 d T ts ps).preEntries (valX₀ A.keyExtAt)).reverse) =
        [(Wa.jvU F eι (rootLines R blockIdem) gc i 0 d T ts ps).eval (P := recPres L) R.conj (Fintype.card R.Reg)
          A.keyExtAt])
    {Cf ef : ℕ} (hCf : 2 * K + 2 ≤ Cf) (hef : K + 1 ≤ ef) (x : ShapedInput R) (T : DTree (DNode R))
    (ts : List (Option (Fin R.letters))) (hTA : R.treeOf laws x.tree x.treeLabels = some (T, ts))
    (B : DTree (DNode R) × List (Option (Fin R.letters))) (hTB : R.cupTreeOf laws x.caps x.capLabels = some B)
    (ps : List (Fin V.pieces)) (hpsb : ps.map V.base = x.word)
    (hpcs : R.rawPieces (R.physCodes pc hpc) pa ((R.recordTreeEncodingV laws P pc hpc R.slotAct).raw x).2.1 =
      ps.map Fin.val)
    (W : List (Fin V.pieces)) (hW : (DTree.nestU T ts ps).word = W) (hWb : W.map V.base = x.word)
    (sx sy : WordIdx V.spin W) (G : ℕ → Cl) (code : Cl → ℕ) (hcode : Function.Injective code)
    (letterOf : Cl → Option (Fin V.pieces)) (hgcb : ∀ k, code (G k) ≤ cg)
    (hlet : ∀ q (hq : q < ps.length), letterOf (G q) = some ps[q])
    (hcodes : ∀ (k : ℕ) (hk : k < W.length), V.colourCode (V.colourOf W sx sy ⟨k, hk⟩) = code (G k))
    (D : (F.F i₀).NMor [] W) (hD : D.ω = opCoords W (V.classAverageOp W fun q => G q.val)) :
    ∃ labs : List (List (ℕ × ℕ)),
      (Wa.treePrinterAt F eι P pc hpc pa i₀ blockIdem Cf ef).run
          ((R.recordTreeEncodingV laws P pc hpc R.slotAct).raw x, (wordIdxNats sx, wordIdxNats sy)) =
        ((labs, vTab R (PhaseComp.labelFamily W D labs) ((F.F i₀).stateVecs x W hWb blockIdem)),
          (W.map Fin.val, List.ofFn fun i => V.colourCode (V.colourOf W sx sy i))) ∧
      IsCornerCols laws (PhaseComp.stateMat W D) (PhaseComp.labelFamily W D labs) := by
  classical
  subst hW
  have hrep := (R.treeOf_rep_flat laws x.isTree x.treeLabels).1
  rw [hTA] at hrep
  obtain ⟨s, hts, hwf, hlv, -, htyped, hlt', -⟩ := id hrep
  have hl : ts.length = T.leaves := hlv.symm
  have hps : ps.length = countSome ts := by
    rw [hts, countSome_slotTypes, ← hpsb, List.length_map]
  have hword : (DTree.nestU T ts ps).word = ps := DTree.word_nestU T ts ps hl hps
  obtain ⟨gc, hgc⟩ : ∃ gc : ℕ → ℕ, gc = code ∘ G := ⟨_, rfl⟩
  have hd1 : R.dEdgeDim none ≤ (R.dimMax dmax + 1) ^ R.lenMax := Nat.one_le_pow _ _ (Nat.succ_pos _)
  have e1 : ps.map Fin.val = (DTree.nestU T ts ps).word.map Fin.val := by rw [hword]
  have hpairs : colourPairsProgram.run (ps.map Fin.val, (wordIdxNats sx, wordIdxNats sy)) =
      (ps.map Fin.val).zip (codesAt gc 0 ps.length) := by
    have hcl : List.ofFn (fun i => V.colourCode (V.colourOf (DTree.nestU T ts ps).word sx sy i)) =
        codesAt gc 0 ps.length := by
      apply List.ext_getElem (by simp [codesAt, hword])
      intro k h₁ h₂
      simp only [List.getElem_ofFn, codesAt, List.getElem_map, List.getElem_range, Nat.zero_add, hgc,
        Function.comp_apply]
      exact hcodes k (by simpa using h₁)
    rw [e1, colourPairsProgram_run, hcl]
  have htok := recordRaw_tokens P pc hpc x T ts hTA B hTB
  have hlw : (F.F i₀).LiveWord ps := fun p _ => hlive₀ p
  have hcls : ∀ a b : Fin (DTree.nestU T ts ps).word.length, G a.val = G b.val →
      (DTree.nestU T ts ps).word.get a = (DTree.nestU T ts ps).word.get b := by
    have hl' := classLetters_of_eq G letterOf 0 hword (fun q hq => by rw [Nat.zero_add]; exact hlet q hq)
    intro a b hab
    have ha := hl' a.val a.isLt
    have hb := hl' b.val b.isLt
    rw [Nat.zero_add] at ha hb
    refine Option.some_injective _ ?_
    rw [List.get_eq_getElem, List.get_eq_getElem, ← ha, ← hb, hab]
  rw [treePrinterAt_run Wa F eι P pc hpc pa i₀ blockIdem Cf ef ((R.recordTreeEncodingV laws P pc hpc R.slotAct).raw x)
    (wordIdxNats sx) (wordIdxNats sy), hpcs]
  by_cases hsome : (F.trm i₀ ps).isSome
  · have hcode₀ : F.memFold eι (eι i₀).val (ps.map Fin.val) < M := by
      rw [PhaseFamily.memFold_code eι hF i₀ ps hsome]
      exact (eι _).isLt
    obtain ⟨labs, heval, hlen, hfam, hli⟩ := foldU_eval (Wa := Wa) (F := F) (Γ₀ := rootLines R blockIdem)
      (gc := gc) hA hF hW hC hAL hlive G code hcode letterOf hgc i₀ (R.dEdgeDim none) T ts ps hl hps hlet hsome hlw
      D hD
    have hroot : Wa.foldRootAt F eι i₀ blockIdem Cf ef
        (PNode.root false :: (DTree.flatOf T ts).map (R.physTok false))
        ((ps.map Fin.val).zip (codesAt gc 0 ps.length)) =
        ((Wa.foldU F (rootLines R blockIdem) gc i₀ 0 (R.dEdgeDim none) T ts ps).toJV.eval (recPres L) R.conj
          (Fintype.card R.Reg), extAt F eι gc i₀ 0 (DTree.nestU T ts ps).word) := by
      unfold foldRootAt
      rw [progEntriesAt_root, progEntriesAt_eq hF false i₀ 0 (DTree.flatOf T ts) ps
        (by rw [DTree.letters_flatOf T ts hl]; exact hps) hsome,
        ← preEntries_jvU hF i₀ 0 none T ts ps hwf htyped hlt' hl hps hsome]
      exact (congrArg (fun st => st[0]?.getD (valX₀ A.keyExtAt))
        (hK Cf ef hCf hef gc G code hcode letterOf hgc (fun k => by rw [hgc]; exact hgcb k) i₀ (R.dEdgeDim none) T ts
          ps hl hps hlet hsome hlw hd1)).trans
        (jvU_eval (Wa := Wa) (F := F) (eι := eι) (Γ₀ := rootLines R blockIdem) (gc := gc) R.conj
          (Fintype.card R.Reg) i₀ 0 (R.dEdgeDim none) T ts ps hl hps)
    have hP := PhaseComp.pieceProj_mul_stateMat_corner hA (hAL i₀) (fun q => G q.val) hcls D hD
    have hvec : (V.trackU (R.dEdgeDim none) T ts ps).vec 0 = VerShared.stateVec (V := V) x _ hWb := by
      rw [show (V.trackU (R.dEdgeDim none) T ts ps).vec 0 = (V.trackU 1 T ts ps).vec 0 from rfl,
        trackU_root (M := R.termX laws x.tree x.treeLabels) T ts hrep ps hpsb hWb]
      unfold VerShared.stateVec
      rw [atUnit_ocast_submatrix]
      rfl
    refine ⟨labs, ?_, hfam.cornerCols⟩
    rw [ite_eq_left hcode₀, hpairs, htok, hroot, heval]
    simp only
    rw [vops_of_dim_one (V.trackU (R.dEdgeDim none) T ts ps) (dim_trackU _ _ _ _), vTab_take_rootLines, hvec,
      vTab_rootLinesAt x _ hWb _ D (fun j => (hfam.1 j).2) hP blockIdem, e1, colourCodesProgram_run]
  · have hnone : F.trm i₀ ps = none := Option.not_isSome_iff_eq_none.mp hsome
    have hcode₀ : ¬ F.memFold eι (eι i₀).val (ps.map Fin.val) < M := by
      rw [PhaseFamily.memFold_none eι hF i₀ ps hnone]
      exact lt_irrefl M
    have h0 : PhaseComp.stateMat (DTree.nestU T ts ps).word D = 0 :=
      PhaseComp.stateMat_eq_zero_of_readers hA D (by rw [hword]; exact hF.trm_none i₀ ps hnone)
    refine ⟨[], ?_, ⟨fun j => absurd j.isLt (by simp), fun y => ?_⟩⟩
    · rw [ite_eq_right hcode₀, vTab_of_length_zero (n := ([] : List (List (ℕ × ℕ))).length) rfl,
        PhaseComp.length_stateVecs, e1, colourCodesProgram_run]
    · rw [h0]
      exact Submodule.zero_mem _

end Correct

/-! ## The printer of the tree of intervals -/

/-- **The printer of the tree of intervals of the tree state at a member of a family** (Section 15):
for a family of members of the phase calculation over an abstract action with its opened action, whose
pieces read at a member are read at the members reached from it, and a member `i₀` reading every piece, the printer of
`treePrinterAt` proves `JoinTreePrinter` at `i₀` for the tree format with the compressed cup tree. -/
theorem joinTreePrinter_of_family (Wa : PhaseWire A) (F : PhaseFamily A) {M : ℕ} (eι : F.ι ≃ Fin M) (i₀ : F.ι)
    (hA : A.Laws) (hF : F.Laws) (hW : Wa.Laws) (hC : Wa.CutLaws F) (hAL : ∀ i, (F.F i).ActionLaws)
    (hlive : F.LivePropagates) (hlive₀ : ∀ p, (F.F i₀).Live p) (P : PhaseRecipe R laws) {dc : ℕ}
    (pc : R.Perms → Fin dc) (hpc : Function.Injective pc)
    (Rl : (F.F i₀).Realizes P (R.recordTreeEncodingV laws P pc hpc R.slotAct)) {a' : ℕ}
    (blockIdem : Fin (a' + 1) → R.Reg → L.K) :
    PhaseComp.JoinTreePrinter Rl blockIdem := by
  classical
  have hdmax : ∀ a, R.letterDim a ≤ ∑ b, R.letterDim b := fun a =>
    Finset.single_le_sum (f := R.letterDim) (fun _ _ => Nat.zero_le _) (Finset.mem_univ a)
  have hd : ∀ a, V.spin a ≤ ∑ b, V.spin b := fun a =>
    Finset.single_le_sum (f := V.spin) (fun _ _ => Nat.zero_le _) (Finset.mem_univ a)
  obtain ⟨K₁, hK₁⟩ := exists_boundedFold_jvU Wa F eι (rootLines R blockIdem) hA hF hW hC hAL hlive hd V.Colour
    (cg := ∑ c : V.Colour, V.colourCode c) hdmax
  obtain ⟨K₂, hK₂⟩ := exists_boundedFold_jvU Wa F eι (rootLines R blockIdem) hA hF hW hC hAL hlive hd Unit
    (cg := 0) hdmax
  refine ⟨Wa.treePrinterAt F eι P pc hpc Rl.selAt i₀ blockIdem (2 * (K₁ + K₂) + 2) (K₁ + K₂ + 1),
    fun x _ hx hdx ht sx sy D hD => ?_⟩
  obtain ⟨⟨T, ts⟩, hTA⟩ := Option.isSome_iff_exists.mp ht.1
  obtain ⟨B, hTB⟩ := Option.isSome_iff_exists.mp ht.2
  have hpcs := R.rawPieces_raw laws P pc hpc x hx ht Rl.selAt
  rw [← Rl.pieceWord_sel x hdx] at hpcs
  have hrep := (R.treeOf_rep_flat laws x.isTree x.treeLabels).1
  rw [hTA] at hrep
  obtain ⟨s, hts, -, hlv, -⟩ := hrep
  have hps : (Rl.pieceWord x).length = countSome ts := by
    rw [hts, countSome_slotTypes, ← Rl.pieceWord_base x hdx, List.length_map]
  have hword := DTree.word_nestU T ts (Rl.pieceWord x) hlv.symm hps
  by_cases hn : (Rl.pieceWord x).length = 0
  · have hU1 : (Rl.pieceWord x).length ≤ 1 := by omega
    have hD' : D.ω = VerShared.opCoords _ (V.classAverageOp _ fun _ => ()) := by
      rw [hD, VerShared.classAverageOp_of_length_le_one hU1,
        VerShared.classAverageOp_of_length_le_one hU1]
    exact treePrinterAt_correct P pc hpc Rl.selAt hA hF hW hC hAL hlive i₀ hlive₀ blockIdem (Cl := Unit) (cg := 0)
      (K := K₂)
      (fun Cf ef h₁ h₂ => hK₂ Cf ef h₁ h₂) (by omega) (by omega) x T ts hTA B hTB (Rl.pieceWord x)
      (Rl.pieceWord_base x hdx) hpcs (Rl.pieceWord x) hword (Rl.pieceWord_base x hdx) sx sy (fun _ => ())
      (fun _ => 0) (fun a b _ => Subsingleton.elim a b) (fun _ => none) (fun _ => le_rfl)
      (fun q hq => absurd hq (by omega)) (fun k hk => absurd hk (by omega)) D hD'
  · have hpos : 0 < (Rl.pieceWord x).length := Nat.pos_of_ne_zero hn
    let G : ℕ → V.Colour := fun k =>
      if h : k < (Rl.pieceWord x).length then V.colourOf _ sx sy ⟨k, h⟩ else V.colourOf _ sx sy ⟨0, hpos⟩
    have hG : ∀ (k : ℕ) (hk : k < (Rl.pieceWord x).length), G k = V.colourOf _ sx sy ⟨k, hk⟩ :=
      fun k hk => by simp [G, hk]
    have hD' : D.ω = VerShared.opCoords _ (V.classAverageOp _ fun q => G q.val) := by
      rw [hD]
      congr 2
      funext q
      exact (hG q.val q.isLt).symm
    exact treePrinterAt_correct P pc hpc Rl.selAt hA hF hW hC hAL hlive i₀ hlive₀ blockIdem (K := K₁)
      (fun Cf ef h₁ h₂ => hK₁ Cf ef h₁ h₂) (by omega) (by omega) x T ts hTA B hTB (Rl.pieceWord x)
      (Rl.pieceWord_base x hdx) hpcs (Rl.pieceWord x) hword (Rl.pieceWord_base x hdx) sx sy G V.colourCode
      V.colourCode_injective (fun c => some (V.colourLetter c))
      (fun k => Finset.single_le_sum (f := V.colourCode) (fun _ _ => Nat.zero_le _) (Finset.mem_univ _))
      (fun q hq => by rw [hG q hq]; rfl) (fun k hk => by rw [hG k hk]) D hD'

/-- **The printer at a member of a family whose members read every piece** (the members of the whole lifts at the
atoms read every piece): the liveness hypotheses of `joinTreePrinter_of_family` hold. -/
theorem joinTreePrinter_of_family_read (Wa : PhaseWire A) (F : PhaseFamily A) {M : ℕ} (eι : F.ι ≃ Fin M) (i₀ : F.ι)
    (hA : A.Laws) (hF : F.Laws) (hW : Wa.Laws) (hC : Wa.CutLaws F) (hAL : ∀ i, (F.F i).ActionLaws)
    (hread : ∀ i p, (F.F i).Live p) (P : PhaseRecipe R laws) {dc : ℕ} (pc : R.Perms → Fin dc)
    (hpc : Function.Injective pc) (Rl : (F.F i₀).Realizes P (R.recordTreeEncodingV laws P pc hpc R.slotAct))
    {a' : ℕ} (blockIdem : Fin (a' + 1) → R.Reg → L.K) : PhaseComp.JoinTreePrinter Rl blockIdem :=
  joinTreePrinter_of_family Wa F eι i₀ hA hF hW hC hAL (fun _ _ j _ p _ => hread j p) (hread i₀) P pc hpc Rl
    blockIdem

end PhaseWire

end SymPlGH.Evaluation.Odd.Record
