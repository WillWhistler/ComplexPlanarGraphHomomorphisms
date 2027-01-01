module

public import SymPlGH.Evaluation.Odd.Record.JoinTreeFold
public import SymPlGH.Evaluation.Odd.Record.ColourCodes
public import SymPlGH.Evaluation.Odd.Record.RawTreePieces

@[expose] public section

attribute [local simp] Function.swap

/-!
# The printer of the tree of intervals of the tree state

See Section 15.

From the tree input of a shaped input and two basis tuples of its word of pieces, `treePrinterU` reads the word of
pieces from the compressed cup tree (`rawPiecesInputProgram`), the pairs of the pieces and the colour codes
(`colourPairsProgram`), the entries of the tree of the fold of the tree state token by token (`entriesProgramU`), runs
the capped fold over the reversed entries (`EvenProg.boundedFold`), and prints the labels and the first `a' + 2` vector
tables of the root, the codes of the pieces and the colour codes (`treePrinterU_run`). At the root the family is the
family of the corner of the class map (`foldU_eval`), its first vectors the tree state and its left multiples by the
block idempotents (`vTab_rootLines`, the corner absorbing the projection onto the selected pieces): the printer
prints the labels and the vector tables of a corner family in columns (`treePrinterU_correct`).
-/

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Statement
open SymPlGH.Evaluation.Odd.Phase (PTree PhysTreeInput physTreeInputBits)
open RecordDatum JoinCore JoinProg
open scoped BigOperators

local notation "NB" => natBitEncoding
local notation "NL" => listBitEncoding natBitEncoding

namespace VerificationData
open VerShared (classAverageOp opCoords stateVec)

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {V : VerificationData R laws}

/-! ## The root of the track -/

variable (R) in
/-- **The `R`-line matrices of the root**: the unit and the left multiplications by the block idempotents. -/
def rootLines {a' : ℕ} (blockIdem : Fin (a' + 1) → R.Reg → L.K) : List (Matrix (R.Reg × Unit) (R.Reg × Unit) L.K) :=
  1 :: List.ofFn fun α => PhaseMember.lc Unit (blockIdem α)

/-- The root lines have `a' + 2` entries, two corners and one for each block idempotent. -/
theorem length_rootLines {a' : ℕ} (blockIdem : Fin (a' + 1) → R.Reg → L.K) :
    (rootLines R blockIdem).length = a' + 2 := by
  simp [rootLines]

/-- **An `R`-line left multiplication inserted on a word is the left multiplication on the word.** -/
theorem lineInsert_lc {W : Type} [DecidableEq W] (z : R.Reg → L.K) :
    R.lineInsert (W := W) (PhaseMember.lc Unit z) = PhaseMember.lc W z := by
  ext ⟨a, x⟩ ⟨b, y⟩
  by_cases hxy : x = y <;> simp [lineInsert, PhaseMember.lc, Matrix.kroneckerMap_apply, hxy]

/-- A list built from a function on `Fin n` with `n = 1` is the singleton of its value at `0`. -/
theorem ofFn_of_eq_one {α : Type} : ∀ (n : ℕ) (hn : n = 1) (f : Fin n → α), List.ofFn f = [f ⟨0, by omega⟩]
  | _, rfl, _ => rfl

end VerificationData

namespace VerShared

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {V : VerShared R laws}
open VerificationData (ofFn_of_eq_one)

/-- **The vectors carried by a node of one vector** are the inserted matrices applied to its vector. -/
theorem vops_of_dim_one {t : ITree V.pieces} (S : V.VTrack t) (hS : S.dim = 1)
    (Γ : List (Matrix (R.Reg × Unit) (R.Reg × Unit) L.K)) :
    S.vops Γ = Γ.map fun G => R.lineInsert (W := WordIdx R.letterDim (t.word.map V.base)) G * S.vec 0 := by
  unfold VTrack.vops
  induction Γ with
  | nil => rfl
  | cons G Γ ih =>
    rw [List.flatMap_cons, ih, List.map_cons, ofFn_of_eq_one _ hS]
    rfl

end VerShared

namespace VerificationData
open VerShared (classAverageOp_of_length_le_one classLetters_of_eq colourCodesProgram_run colourPairsProgram_run
  dim_trackU trackU_root vops_of_dim_one)

open VerShared (classAverageOp opCoords stateVec)
variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {V : VerificationData R laws}

/-- **The first vector tables of the root** are those of the tree state and of its left multiples by the block
idempotents, when the family is fixed by a corner that absorbs the projection onto the selected pieces. -/
theorem vTab_rootLines (x : ShapedInput R) (U : List (Fin V.pieces)) (hU : U.map V.base = x.word) {n : ℕ}
    (f : Fin n → Matrix (R.Reg × WordIdx R.letterDim (U.map V.base)) (R.Reg × Unit) L.K) (D : V.NMor [] U)
    (hfix : ∀ j, V.stateMat U D * f j = f j)
    (hP : atUnit (R.regAlgebra laws) (pieceProj laws V.reader V.comp U) * V.stateMat U D = V.stateMat U D)
    {a' : ℕ} (blockIdem : Fin (a' + 1) → R.Reg → L.K) :
    vTab R f ((rootLines R blockIdem).map fun G =>
        R.lineInsert (W := WordIdx R.letterDim (U.map V.base)) G * V.stateVec x U hU) =
      vTab R f (V.stateVecs x U hU blockIdem) := by
  have hadj : ∀ j, R.adj (f j) * atUnit (R.regAlgebra laws) (pieceProj laws V.reader V.comp U) = R.adj (f j) := by
    intro j
    rw [← V.adj_pieceProj_atUnit U, ← R.adj_mul, ← hfix j, ← Matrix.mul_assoc, hP]
  have hv : vBlk R f (atUnit (R.regAlgebra laws) (pieceProj laws V.reader V.comp U) * V.stateVec x U hU) =
      vBlk R f (V.stateVec x U hU) := by
    unfold vBlk
    simp only [← Matrix.mul_assoc, hadj]
  simp only [rootLines, List.map_cons, List.map_ofFn, stateVecs, vTab, lineInsert_one, Matrix.one_mul,
    Function.comp_def, lineInsert_lc, hv]

/-! ## The program -/

variable (V) in
/-- **The reversed entries of a program of entries**, in the encoding of the entries of the fold. -/
def revEntriesU (M : ℕ) {X : Type} {eX : BitEncoding X}
    (ent : Program X (List (EntryU (recPres L).K)) eX (listBitEncoding (entryUBits L))) :
    Program X (List ((Bool × (NodeVal (recPres L).K × (V.keyExt M).E)) × JoinData (recPres L).K)) eX
      (listBitEncoding (entryXBits (recPres L) (V.keyExt M))) :=
  (reverseFramedList (entryXBits (recPres L) (V.keyExt M))).comp ent

/-- Running `revEntriesU` reverses the entries computed by `ent`. -/
theorem revEntriesU_run (M : ℕ) {X : Type} {eX : BitEncoding X}
    (ent : Program X (List (EntryU (recPres L).K)) eX (listBitEncoding (entryUBits L))) (x : X) :
    (V.revEntriesU M ent).run x = (ent.run x).reverse :=
  rfl

section Printer

variable (Fam : VerFamily V.toLetters) {M : ℕ} (eι : Fam.ι ≃ Fin M) (P : PhaseRecipe R laws) {dc : ℕ}
  (pc : R.Perms → Fin dc) (hpc : Function.Injective pc)

/-- **The node codes of the first tree of a tree input**, beside two basis tuples. -/
def treeTokU : Program (PhysTreeInput (F := (R.recordTreeEncodingV laws P pc hpc R.slotAct).frame)
      (R.recordTreeEncodingV laws P pc hpc R.slotAct).T P.spinors.size × (List ℕ × List ℕ))
    (List (Fin (R.physCodes pc hpc).nodes))
    (prodBitEncoding (physTreeInputBits (F := (R.recordTreeEncodingV laws P pc hpc R.slotAct).frame)
      (R.recordTreeEncodingV laws P pc hpc R.slotAct).T P.spinors.size) (prodBitEncoding NL NL))
    (listBitEncoding (finBitEncoding (R.physCodes pc hpc).nodes)) :=
  (projectFirst _ _).comp (projectFirst _ _)

/-- The tree token program returns the token list of the raw tree input. -/
theorem treeTokU_run (raw : PhysTreeInput (F := (R.recordTreeEncodingV laws P pc hpc R.slotAct).frame)
      (R.recordTreeEncodingV laws P pc hpc R.slotAct).T P.spinors.size) (zs : List ℕ × List ℕ) :
    (treeTokU P pc hpc).run (raw, zs) = raw.1 :=
  rfl

variable (V) in
/-- **The value of the root of the capped fold of the entries of a word of tokens.** -/
def foldRootU (i₀ : Fam.ι) {a' : ℕ} (blockIdem : Fin (a' + 1) → R.Reg → L.K) (Cf ef : ℕ) (toks : List (PNode R))
    (prs : List (ℕ × ℕ)) : NodeVal (recPres L).K × (V.keyExt M).E :=
  ((EvenProg.boundedFold (stackXBits (recPres L) (V.keyExt M)) (entryXBits (recPres L) (V.keyExt M))
      (joinStepXr (recPres L) R.conj (Fintype.card R.Reg) (V.keyExt M)) [] Cf ef).run
    ([], (V.progEntriesU Fam eι (rootLines R blockIdem) (eι i₀).val toks prs).reverse))[0]?.getD
      (valX₀ (V.keyExt M))

variable (V) in
/-- **The printer of the tree of intervals of the tree state** (Section 15): from the tree input
of a shaped input and two basis tuples, the labels and the first `a' + 2` vector tables of the root of the capped fold
of the entries of the tree state, the codes of the pieces read from the compressed cup tree and the colour codes. -/
def treePrinterU (i₀ : Fam.ι) {a' : ℕ} (blockIdem : Fin (a' + 1) → R.Reg → L.K) (Cf ef : ℕ) :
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
  let pcs := (R.rawPiecesInputProgram laws P pc hpc R.slotAct V.pieceAt).comp raw
  let ent := V.entriesProgramU Fam eι (rootLines R blockIdem) (R.physCodes pc hpc) (eι i₀).val tok
    (colourPairsProgram.comp (pcs.fanout idx))
  let st := (EvenProg.boundedFold (stackXBits (recPres L) (V.keyExt M)) (entryXBits (recPres L) (V.keyExt M))
      (joinStepXr (recPres L) R.conj (Fintype.card R.Reg) (V.keyExt M)) [] Cf ef).comp
    ((constant IB (stackXBits (recPres L) (V.keyExt M)) []).fanout
      (V.revEntriesU M ent))
  let nv := (projectFirst (nodeValBits (recPres L)) (V.keyExt M).bits).comp
    ((getAt (valXBits (recPres L) (V.keyExt M)) (valX₀ (V.keyExt M))).comp ((constant IB NB 0).fanout st))
  let rest := (projectSecond _ (prodBitEncoding (vtabBits L) labelsBits)).comp nv
  (((projectSecond (vtabBits L) labelsBits).comp rest).fanout ((takeFramedList _).comp
      ((constant IB NB (a' + 2)).fanout ((projectFirst (vtabBits L) labelsBits).comp rest)))).fanout
    (pcs.fanout (colourCodesProgram.comp (pcs.fanout idx)))

/-- For a member index in range, the tree printer outputs the folded root tables of the tree of the raw input together
with the colour codes of its pieces. -/
theorem treePrinterU_run (i₀ : Fam.ι) (hi₀ : (eι i₀).val ≤ M) {a' : ℕ} (blockIdem : Fin (a' + 1) → R.Reg → L.K)
    (Cf ef : ℕ) (raw : PhysTreeInput (F := (R.recordTreeEncodingV laws P pc hpc R.slotAct).frame)
      (R.recordTreeEncodingV laws P pc hpc R.slotAct).T P.spinors.size) (xs ys : List ℕ) :
    (V.treePrinterU Fam eι P pc hpc i₀ blockIdem Cf ef).run (raw, (xs, ys)) =
      (((V.foldRootU Fam eι i₀ blockIdem Cf ef (raw.1.map (R.physCodes pc hpc).dec)
          (colourPairsProgram.run (R.rawPieces (R.physCodes pc hpc) V.pieceAt raw.2.1, (xs, ys)))).1.2.2,
        ((V.foldRootU Fam eι i₀ blockIdem Cf ef (raw.1.map (R.physCodes pc hpc).dec)
          (colourPairsProgram.run (R.rawPieces (R.physCodes pc hpc) V.pieceAt raw.2.1, (xs, ys)))).1.2.1).take
            (a' + 2)),
        (R.rawPieces (R.physCodes pc hpc) V.pieceAt raw.2.1,
          colourCodesProgram.run (R.rawPieces (R.physCodes pc hpc) V.pieceAt raw.2.1, (xs, ys)))) := by
  simp only [treePrinterU, foldRootU, Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run,
    constant_run, revEntriesU_run, takeFramedList_run, selectFramedListGetD_run,
    rawPiecesInputProgram_run, entriesProgramU_run Fam eι _ _ hi₀, treeTokU_run]

end Printer

/-! ## The correctness of the printer -/

section Correct

variable (Fam : VerFamily V.toLetters) {M : ℕ} (eι : Fam.ι ≃ Fin M) (P : PhaseRecipe R laws) {dc : ℕ}
  (pc : R.Perms → Fin dc) (hpc : Function.Injective pc)

/-- **The unit of a recast map from the empty word** is the unit of the map with its rows reindexed. -/
theorem atUnit_ocast_submatrix {w w' : List (Fin R.letters)} (h : w = w') (f : R.OMap [] w) :
    atUnit (R.regAlgebra laws) (ocast R rfl h f) =
      (atUnit (R.regAlgebra laws) f).submatrix
        (Equiv.prodCongr (Equiv.refl R.Reg) (Equiv.cast (congrArg (WordIdx R.letterDim) h.symm))) id := by
  subst h
  rfl

/-- **The entries of a word of tokens with a root token first** are those of the word after it. -/
theorem progEntriesU_root (Γ₀ : List (Matrix (R.Reg × Unit) (R.Reg × Unit) L.K)) (m : ℕ) (s : Bool)
    (F : List (PNode R)) (prs : List (ℕ × ℕ)) :
    V.progEntriesU Fam eι Γ₀ m (PNode.root s :: F) prs = V.progEntriesU Fam eι Γ₀ m F prs := by
  simp [progEntriesU, pTemplateU, pLetters, memFold_nil]

/-- **The tokens of the first tree of the tree input** of a shaped input whose tree is actual: the root and the flat
preorder of its distributed tree. -/
theorem recordRaw_tokens (x : ShapedInput R) (T : DTree (DNode R)) (ts : List (Option (Fin R.letters)))
    (hTA : R.treeOf laws x.tree x.treeLabels = some (T, ts))
    (B : DTree (DNode R) × List (Option (Fin R.letters))) (hTB : R.cupTreeOf laws x.caps x.capLabels = some B) :
    ((R.recordTreeEncodingV laws P pc hpc R.slotAct).raw x).1.map (R.physCodes pc hpc).dec =
      PNode.root false :: (DTree.flatOf T ts).map (R.physTok false) := by
  simp only [recordTreeEncodingV, rawTreesV, hTA, hTB]
  rw [PTree.preorder_map, List.map_map, preorder_physRootOf_flat]
  simp only [Function.comp_def, (R.physCodes pc hpc).dec_enc, List.map_id']

end Correct

section Correct2

variable (Fam : VerFamily V.toLetters) {M : ℕ} (eι : Fam.ι ≃ Fin M) (P : PhaseRecipe R laws) {dc : ℕ}
  (pc : R.Perms → Fin dc) (hpc : Function.Injective pc)

/-- **The first vector tables of a list of vectors carried by the root lines.** -/
theorem vTab_take_rootLines {w : List (Fin R.letters)} {n : ℕ}
    (f : Fin n → Matrix (R.Reg × WordIdx R.letterDim w) (R.Reg × Unit) L.K)
    (g : Matrix (R.Reg × Unit) (R.Reg × Unit) L.K → Matrix (R.Reg × WordIdx R.letterDim w) (R.Reg × Unit) L.K)
    {a' : ℕ} (blockIdem : Fin (a' + 1) → R.Reg → L.K) :
    (vTab R f ((rootLines R blockIdem ++ lineUnits R).map g)).take (a' + 2) =
      vTab R f ((rootLines R blockIdem).map g) := by
  unfold vTab
  rw [← List.map_take, ← List.map_take, ← length_rootLines blockIdem, List.take_left]

/-- **The printer prints the labels and the vector tables of a corner family in columns**
(Section 15): on a shaped input whose tree and cup tree are actual, with the word of pieces `ps` read from the cup
tree, the word `W` of the tree of intervals and a class map `G` refining the pieces with codes `code ∘ G`, for every
corner `D` of the class map at the member `i₀`. -/
theorem treePrinterU_correct (hcp : Fam.ClassParity) (hstep : Fam.Stepwise) (hM : ∀ i, (V.memberOf Fam i).ActMul)
    (hA : ∀ i, (V.memberOf Fam i).ActAdj)
    (hJ : ∀ (i : Fam.ι) (A : List (Fin V.pieces)) (C : Type) [DecidableEq C] (cls : Fin A.length → C)
      (D : (V.memberOf Fam i).NMor [] A),
      D.ω = opCoords (V := (V.memberOf Fam i).toShared) A ((V.memberOf Fam i).classAverageOp A cls) →
        ocomp laws (pieceProj laws V.reader (Fam.F i).comp A) (act laws V.pass A D.1) = act laws V.pass A D.1)
    (hM0 : 0 < M) (hlt : Fam.LiveTransports) (i₀ : Fam.ι)
    {a' : ℕ} (blockIdem : Fin (a' + 1) → R.Reg → L.K) {C : Type} [Fintype C] [DecidableEq C] {dmax cg K : ℕ}
    (hK : ∀ Cf ef : ℕ, 2 * K + 2 ≤ Cf → K + 1 ≤ ef →
      ∀ (gc : ℕ → ℕ) (G : ℕ → C) (code : C → ℕ), Function.Injective code →
      ∀ (letterOf : C → Option (Fin V.pieces)), gc = code ∘ G → (∀ k, gc k ≤ cg) →
      ∀ (i : Fam.ι) (d : ℕ) (T : DTree (DNode R)) (ts : List (Option (Fin R.letters))) (ps : List (Fin V.pieces)),
      ts.length = T.leaves → ps.length = countSome ts →
      (∀ q (hq : q < ps.length), letterOf (G q) = some ps[q]) → (Fam.F i).LiveWord ps →
      d ≤ (R.dimMax dmax + 1) ^ R.lenMax →
      (EvenProg.boundedFold (stackXBits (recPres L) (V.keyExt M)) (entryXBits (recPres L) (V.keyExt M))
          (joinStepXr (recPres L) R.conj (Fintype.card R.Reg) (V.keyExt M)) [] Cf ef).run
        ([], ((V.jvU Fam eι (rootLines R blockIdem) gc i 0 d T ts ps).preEntries (valX₀ (V.keyExt M))).reverse) =
        [(V.jvU Fam eι (rootLines R blockIdem) gc i 0 d T ts ps).eval (P := recPres L) R.conj (Fintype.card R.Reg)
          (V.keyExt M)])
    {Cf ef : ℕ} (hCf : 2 * K + 2 ≤ Cf) (hef : K + 1 ≤ ef) (x : ShapedInput R) (T : DTree (DNode R))
    (ts : List (Option (Fin R.letters))) (hTA : R.treeOf laws x.tree x.treeLabels = some (T, ts))
    (B : DTree (DNode R) × List (Option (Fin R.letters))) (hTB : R.cupTreeOf laws x.caps x.capLabels = some B)
    (ps : List (Fin V.pieces)) (hpsb : ps.map V.base = x.word)
    (hpcs : R.rawPieces (R.physCodes pc hpc) V.pieceAt ((R.recordTreeEncodingV laws P pc hpc R.slotAct).raw x).2.1 =
      ps.map Fin.val)
    (W : List (Fin V.pieces)) (hW : (DTree.nestU T ts ps).word = W) (hWb : W.map V.base = x.word)
    (sx sy : WordIdx V.spin W) (G : ℕ → C) (code : C → ℕ) (hcode : Function.Injective code)
    (letterOf : C → Option (Fin V.pieces)) (hgcb : ∀ k, code (G k) ≤ cg)
    (hlet : ∀ q (hq : q < ps.length), letterOf (G q) = some ps[q])
    (hcodes : ∀ (k : ℕ) (hk : k < W.length), V.colourCode (V.colourOf W sx sy ⟨k, hk⟩) = code (G k))
    (D : (V.memberOf Fam i₀).NMor [] W)
    (hD : D.ω = opCoords (V := (V.memberOf Fam i₀).toShared) W ((V.memberOf Fam i₀).classAverageOp W fun q => G
        q.val)) :
    ∃ labs : List (List (ℕ × ℕ)),
      (V.treePrinterU Fam eι P pc hpc i₀ blockIdem Cf ef).run
          ((R.recordTreeEncodingV laws P pc hpc R.slotAct).raw x, (wordIdxNats sx, wordIdxNats sy)) =
        ((labs, vTab R ((V.memberOf Fam i₀).labelFamily W D labs) ((V.memberOf Fam i₀).stateVecs x W hWb blockIdem)),
          (W.map Fin.val, List.ofFn fun i => V.colourCode (V.colourOf W sx sy i))) ∧
      IsCornerCols laws ((V.memberOf Fam i₀).stateMat W D) ((V.memberOf Fam i₀).labelFamily W D labs) := by
  classical
  subst hW
  have hrep := (R.treeOf_rep_flat laws x.isTree x.treeLabels).1
  rw [hTA] at hrep
  obtain ⟨s, hts, hwf, hlv, -, htyped, hlt', -⟩ := id hrep
  have hl : ts.length = T.leaves := hlv.symm
  have hps : ps.length = countSome ts := by
    rw [hts, countSome_slotTypes, ← hpsb, List.length_map]
  have hword : (DTree.nestU T ts ps).word = ps := DTree.word_nestU T ts ps hl hps
  have hi₀ : (eι i₀).val ≤ M := (eι i₀).isLt.le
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
  have hlive : (Fam.F i₀).LiveWord ps := by
    have hl' := classLetters_of_eq G letterOf 0 hword (fun q hq => by rw [Nat.zero_add]; exact hlet q hq)
    have hcls : ∀ a b : Fin (DTree.nestU T ts ps).word.length, G a.val = G b.val →
        (DTree.nestU T ts ps).word.get a = (DTree.nestU T ts ps).word.get b := by
      intro a b hab
      have ha := hl' a.val a.isLt
      have hb := hl' b.val b.isLt
      rw [Nat.zero_add] at ha hb
      refine Option.some_injective _ ?_
      rw [List.get_eq_getElem, List.get_eq_getElem, ← ha, ← hb, hab]
    have h := liveWord_of_corner (V := V.memberOf Fam i₀) hcls hD
    rw [hword] at h
    exact h
  obtain ⟨labs, heval, hlen, hfam, hli⟩ := foldU_eval (hcp := hcp) Fam eι (rootLines R blockIdem) gc hlt hstep hM hA
      hJ hM0 G
    code hcode letterOf hgc i₀ (R.dEdgeDim none) T ts ps hl hps hlet D hD
  have hroot : V.foldRootU Fam eι i₀ blockIdem Cf ef (PNode.root false :: (DTree.flatOf T ts).map (R.physTok false))
      ((ps.map Fin.val).zip (codesAt gc 0 ps.length)) =
      ((V.foldU Fam eι (rootLines R blockIdem) gc i₀ 0 (R.dEdgeDim none) T ts ps).toJV.eval (recPres L) R.conj
        (Fintype.card R.Reg), V.extU Fam eι gc i₀ 0 (DTree.nestU T ts ps).word) := by
    unfold foldRootU
    rw [progEntriesU_root, progEntriesU_eq Fam eι (rootLines R blockIdem) gc hstep false i₀ 0 (DTree.flatOf T ts) ps
      (by rw [DTree.letters_flatOf T ts hl]; exact hps) (hlt.isSome _ _ hlive),
      ← preEntries_jvU Fam eι (rootLines R blockIdem) gc hstep i₀ 0 none T ts ps hwf htyped hlt' hl hps
        (hlt.isSome _ _ hlive)]
    exact (congrArg (fun st => st[0]?.getD (valX₀ (V.keyExt M)))
      (hK Cf ef hCf hef gc G code hcode letterOf hgc (fun k => by rw [hgc]; exact hgcb k) i₀ (R.dEdgeDim none) T ts
        ps hl hps hlet hlive hd1)).trans
      (jvU_eval Fam eι (rootLines R blockIdem) gc R.conj (Fintype.card R.Reg) i₀ 0 (R.dEdgeDim none) T ts ps hl hps)
  have hP : atUnit (R.regAlgebra laws) (pieceProj laws V.reader (Fam.F i₀).comp (DTree.nestU T ts ps).word) *
      (V.memberOf Fam i₀).stateMat _ D = (V.memberOf Fam i₀).stateMat _ D := by
    have h := congrArg (atUnit (R.regAlgebra laws)) (hJ i₀ _ C (fun q => G q.val) D hD)
    rw [ocomp, atUnit_compNode] at h
    exact h
  have hvec : (V.trackU (R.dEdgeDim none) T ts ps).vec 0 = (V.memberOf Fam i₀).stateVec x _ hWb := by
    rw [show (V.trackU (R.dEdgeDim none) T ts ps).vec 0 = (V.trackU 1 T ts ps).vec 0 from rfl,
      trackU_root (M := R.termX laws x.tree x.treeLabels) T ts hrep ps hpsb hWb]
    unfold stateVec
    rw [atUnit_ocast_submatrix]
    rfl
  refine ⟨labs, ?_, hfam.cornerCols⟩
  rw [treePrinterU_run Fam eι P pc hpc i₀ hi₀ blockIdem Cf ef ((R.recordTreeEncodingV laws P pc hpc R.slotAct).raw x)
    (wordIdxNats sx) (wordIdxNats sy), hpcs, hpairs, htok, hroot, heval]
  simp only
  rw [vops_of_dim_one (V.trackU (R.dEdgeDim none) T ts ps) (dim_trackU _ _ _ _), vTab_take_rootLines, hvec,
    vTab_rootLines (V := V.memberOf Fam i₀) x _ hWb _ D (fun j => (hfam.1 j).2) hP blockIdem, e1,
    colourCodesProgram_run]

end Correct2

/-! ## The printer of the tree of intervals -/

/-- The colours of a word with two basis tuples at a member are those of the shared data. -/
theorem colourOf_memberOf (Fam : VerFamily V.toLetters) (i : Fam.ι) (U : List (Fin V.pieces))
    (sx sy : WordIdx V.spin U) : (V.memberOf Fam i).colourOf U sx sy = V.colourOf U sx sy := by
  funext k
  show (⟨U.get k, ((V.memberOf Fam i).wordFunTo U sx k, (V.memberOf Fam i).wordFunTo U sy k)⟩ : V.Colour) =
    ⟨U.get k, (V.wordFunTo U sx k, V.wordFunTo U sy k)⟩
  rw [wordFunTo_memberOf, wordFunTo_memberOf]

/-- **The printer of the tree of intervals of the tree state** (Section 15): for a family of
members of `V`, at its member `i₀`, with its transports on words of live pieces
(`VerFamily.LiveTransports`), with the corners at the
members acting on the selected pieces, the printer of `treePrinterU` proves `JoinTreePrinter` for the tree format with
the compressed cup tree. The actions at the members are multiplicative and adjoint by the snake and the standard bends
(`actMul`, `actAdj`). -/
theorem joinTreePrinter_of_family (Fam : VerFamily V.toLetters) (hcp : Fam.ClassParity) {M : ℕ} (eι : Fam.ι ≃ Fin M)
    (i₀ : Fam.ι)
    (hstep : Fam.Stepwise)
    (hJ : ∀ (i : Fam.ι) (A : List (Fin V.pieces)) (C : Type) [DecidableEq C] (cls : Fin A.length → C)
      (D : (V.memberOf Fam i).NMor [] A),
      D.ω = opCoords (V := (V.memberOf Fam i).toShared) A ((V.memberOf Fam i).classAverageOp A cls) →
        ocomp laws (pieceProj laws V.reader (Fam.F i).comp A) (act laws V.pass A D.1) = act laws V.pass A D.1)
    (hlt : Fam.LiveTransports) (snake : R.Snake)
    (hb : R.StandardBends) (P : PhaseRecipe R laws) {dc : ℕ} (pc : R.Perms → Fin dc) (hpc : Function.Injective pc)
    (Rl : P.Realizes (V.memberOf Fam i₀) (R.recordTreeEncodingV laws P pc hpc R.slotAct)) {a' : ℕ}
    (blockIdem : Fin (a' + 1) → R.Reg → L.K) :
    JoinTreePrinter Rl blockIdem := by
  classical
  have hM : ∀ i, (V.memberOf Fam i).ActMul := fun i => (V.memberOf Fam i).actMul snake
  have hA : ∀ i, (V.memberOf Fam i).ActAdj := fun i => (V.memberOf Fam i).actAdj snake hb
  have hM0 : 0 < M := Nat.lt_of_le_of_lt (Nat.zero_le _) (eι i₀).isLt
  have hdmax : ∀ a, R.letterDim a ≤ ∑ b, R.letterDim b := fun a =>
    Finset.single_le_sum (f := R.letterDim) (fun _ _ => Nat.zero_le _) (Finset.mem_univ a)
  have hd : ∀ a, V.spin a ≤ ∑ b, V.spin b := fun a =>
    Finset.single_le_sum (f := V.spin) (fun _ _ => Nat.zero_le _) (Finset.mem_univ a)
  obtain ⟨K₁, hK₁⟩ := exists_boundedFold_jvU (hcp := hcp) (V := V) Fam eι (rootLines R blockIdem) snake hlt hb hd
      hstep hM hA hJ
    hM0
    V.Colour (cg := ∑ c : V.Colour, V.colourCode c) hdmax
  obtain ⟨K₂, hK₂⟩ := exists_boundedFold_jvU (hcp := hcp) (V := V) Fam eι (rootLines R blockIdem) snake hlt hb hd
      hstep hM hA hJ
    hM0
    Unit (cg := 0) hdmax
  refine ⟨V.treePrinterU Fam eι P pc hpc i₀ blockIdem (2 * (K₁ + K₂) + 2) (K₁ + K₂ + 1),
    fun x _ hx ht sx sy D hD => ?_⟩
  have hcol := colourOf_memberOf Fam i₀ (Rl.pieceWord x) sx sy
  erw [hcol] at hD ⊢
  obtain ⟨⟨T, ts⟩, hTA⟩ := Option.isSome_iff_exists.mp ht.1
  obtain ⟨B, hTB⟩ := Option.isSome_iff_exists.mp ht.2
  have hpcs := R.rawPieces_raw laws P pc hpc x hx ht V.pieceAt
  rw [← Rl.pieceWord_sel x] at hpcs
  have hrep := (R.treeOf_rep_flat laws x.isTree x.treeLabels).1
  rw [hTA] at hrep
  obtain ⟨s, hts, -, hlv, -⟩ := hrep
  have hps : (Rl.pieceWord x).length = countSome ts := by
    rw [hts, countSome_slotTypes, ← Rl.pieceWord_base x, List.length_map]
  have hword := DTree.word_nestU T ts (Rl.pieceWord x) hlv.symm hps
  by_cases hn : (Rl.pieceWord x).length = 0
  · have hU1 : (Rl.pieceWord x).length ≤ 1 := by omega
    have hD' : D.ω = opCoords (V := (V.memberOf Fam i₀).toShared) _
        ((V.memberOf Fam i₀).classAverageOp _ fun _ => ()) := by
      rw [hD, classAverageOp_of_length_le_one hU1, classAverageOp_of_length_le_one hU1]
    exact treePrinterU_correct (hcp := hcp) Fam eι P pc hpc hstep hM hA hJ hM0 hlt i₀ blockIdem
      (C := Unit) (cg := 0) (K := K₂) (fun Cf ef h₁ h₂ => hK₂ Cf ef h₁ h₂) (by omega) (by omega) x T ts hTA B hTB
      (Rl.pieceWord x) (Rl.pieceWord_base x) hpcs (Rl.pieceWord x) hword (Rl.pieceWord_base x) sx sy (fun _ => ())
      (fun _ => 0) (fun a b _ => Subsingleton.elim a b) (fun _ => none) (fun _ => le_rfl)
      (fun q hq => absurd hq (by omega)) (fun k hk => absurd hk (by omega)) D hD'
  · have hpos : 0 < (Rl.pieceWord x).length := Nat.pos_of_ne_zero hn
    let G : ℕ → V.Colour := fun k =>
      if h : k < (Rl.pieceWord x).length then V.colourOf _ sx sy ⟨k, h⟩ else V.colourOf _ sx sy ⟨0, hpos⟩
    have hG : ∀ (k : ℕ) (hk : k < (Rl.pieceWord x).length), G k = V.colourOf _ sx sy ⟨k, hk⟩ :=
      fun k hk => by simp [G, hk]
    have hD' : D.ω = opCoords (V := (V.memberOf Fam i₀).toShared) _
        ((V.memberOf Fam i₀).classAverageOp _ fun q => G q.val) := by
      rw [hD]
      congr 2
      funext q
      exact (hG q.val q.isLt).symm
    exact treePrinterU_correct (hcp := hcp) Fam eι P pc hpc hstep hM hA hJ hM0 hlt i₀ blockIdem (K := K₁)
      (fun Cf ef h₁ h₂ => hK₁ Cf ef h₁ h₂) (by omega) (by omega) x T ts hTA B hTB (Rl.pieceWord x)
      (Rl.pieceWord_base x) hpcs (Rl.pieceWord x) hword (Rl.pieceWord_base x) sx sy G V.colourCode
      V.colourCode_injective (fun c => some (V.colourLetter c))
      (fun k => Finset.single_le_sum (f := V.colourCode) (fun _ _ => Nat.zero_le _) (Finset.mem_univ _))
      (fun q hq => by rw [hG q hq]; rfl) (fun k hk => by rw [hG k hk]) D hD'

end VerificationData

end SymPlGH.Evaluation.Odd.Record
