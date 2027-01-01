module

public import SymPlGH.Evaluation.Odd.Record.Corner.CornerColumns

/-!
# The compression of Steps 1–3 from the tree state, the cut members and the cap system

See Section 15.

The tables of the compression are read in the pairing chart of one family: the ambient vectors of a list of labels cut
by the corner projection `D` (`labelFamily`, Lemma 15.24). Three statements supply the tables, at
the gated read shaped inputs whose tree and cup tree are
both actual (at the others the tree input carries the zero trees and the entry is `0`):

* `JoinTreePrinter`: one program prints, from the tree input of a gated read shaped input and the two checking tuples,
  the labels of a corner family of `D` in columns (`IsCornerCols`), its vector tables at `Π u` and at `z_α u` for the
  block idempotents (Step 2, "Compute D u … along the trees of the tree condition"), the word of
pieces and the colour codes;
* `CutMemberTables`: a program printing, for every list of labels, the tables of its family at the actions of the
  cut members (Lemma 15.24: generator joins, adjacent exchanges with rebracketing, restricted actions);
* `CapSystemTables`: a program printing, for every list of labels, the vector table of its family at `Π c^*`,
  `c` the cap system (Lemma 15.24, last paragraph: the cap system along its own tree, read in the labels by
  `⟨P e_i, g_j⟩ = ⟨e_i, g_j⟩`).

From the three the compression program exists at the inputs of the realization
(`cornerTablesFromTuples_of_printer`): the cut densities have the
blocks of `(Π u)(Π u)^*` and `(Π c^*)(Π c^*)^*`, the block components those of `(z_α u)(Π c^*)^*`
(`blocksOf_cutTree`, `blocksOf_cutCap`, `blocksOf_blockComponent`), computed from the vector tables by
`sqVecProgram`, and all rows are read in the pairing chart of the family (`cornerTablesAtL_of_cols`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Statement
open SymPlGH.Evaluation.Odd.Phase (PhysTreeInput physTreeInputBits)
open RecordDatum JoinCore JoinProg
open scoped BigOperators Kronecker

local notation "NL" => listBitEncoding natBitEncoding

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}
  {V : VerificationData R laws} {P : PhaseRecipe R laws} {E : TreeEncoding P}

/-- **The keys of the root**: the two cut densities, the block components, the cut members. -/
def rootOps (x : ShapedInput R) (U : List (Fin V.pieces)) (hU : U.map V.base = x.word) {C : Type} [Fintype C]
    [DecidableEq C] {letterOf : C → Fin V.pieces} (gens : List (V.ColouredGen C letterOf)) (bs : List (C → Bool))
    (cls : Fin U.length → C) (D : V.NMor [] U) (Pst Qst : R.OMap (R.jflat V.base []) (R.jflat V.base U)) {a' : ℕ}
    (blockIdem : Fin (a' + 1) → R.Reg → L.K) :
    List (Matrix (R.Reg × WordIdx R.letterDim (U.map V.base)) (R.Reg × WordIdx R.letterDim (U.map V.base)) L.K) :=
  [atUnit (R.regAlgebra laws) (act laws V.pass U Pst), atUnit (R.regAlgebra laws) (act laws V.pass U Qst)] ++
    List.ofFn (fun α => atUnit (R.regAlgebra laws) (cornerBlockComponent x U hU D (blockIdem α))) ++
    (cutMembers V gens bs U cls D).map fun (m : R.OMap (R.jflat V.base []) (R.jflat V.base U)) =>
      atUnit (R.regAlgebra laws) (act laws V.pass U m)

/-- The encoding of tables. -/
abbrev tabBitsL (L : ExactFieldPresentation) : BitEncoding (Tab L.K) :=
  listBitEncoding (listBitEncoding (listBitEncoding (listBitEncoding (listBitEncoding (recPres L).bitEncoding))))

/-- **The printer of the tree of intervals of the tree state** (Lemma 15.24 and Theorem 15.20): one program from the
tree input of a gated read shaped input, whose tree and cup tree are both actual, and two basis tuples of its word of
pieces to a list of labels, the vector tables of their family at the vectors of the tree state, the word of pieces and
the colour codes; for every corner projection `D` of the colour class map the family of the labels is a corner family
of `D` in columns. -/
def JoinTreePrinter (Rl : P.Realizes V E) {a' : ℕ} (blockIdem : Fin (a' + 1) → R.Reg → L.K) : Prop :=
  ∃ pr : Program (PhysTreeInput (F := E.frame) E.T P.spinors.size × (List ℕ × List ℕ))
      ((List (List (ℕ × ℕ)) × VTab L.K) × (List ℕ × List ℕ))
      (prodBitEncoding (physTreeInputBits (F := E.frame) E.T P.spinors.size) (prodBitEncoding NL NL))
      (prodBitEncoding (prodBitEncoding labelsBits (vtabBits L)) (prodBitEncoding NL NL)),
    ∀ x : ShapedInput R, x.gate → x.IsRead →
      (R.treeOf laws x.tree x.treeLabels).isSome ∧ (R.cupTreeOf laws x.caps x.capLabels).isSome →
      ∀ sx sy : WordIdx V.spin (Rl.pieceWord x),
      ∀ D : V.NMor [] (Rl.pieceWord x), D.ω = V.opCoords _ (V.classAverageOp _ (V.colourOf (Rl.pieceWord x) sx sy)) →
      ∃ labs : List (List (ℕ × ℕ)),
        pr.run (E.raw x, (wordIdxNats sx, wordIdxNats sy)) =
          ((labs, vTab R (V.labelFamily (Rl.pieceWord x) D labs)
              (V.stateVecs x (Rl.pieceWord x) (Rl.pieceWord_base x) blockIdem)),
            ((Rl.pieceWord x).map Fin.val,
              List.ofFn fun i => V.colourCode (V.colourOf (Rl.pieceWord x) sx sy i))) ∧
        IsCornerCols laws (V.stateMat _ D) (V.labelFamily (Rl.pieceWord x) D labs)

/-- **The tables of the cut members in the family of a list of labels** (Lemma 15.24): one program from the tree input
of a gated read shaped input, whose tree and cup tree are both actual, two basis tuples and a list of labels to the
tables of the family of the labels at the actions of the cut members of the canonical family, for every corner
projection `D` of the colour class map. -/
def CutMemberTables (Rl : P.Realizes V E) (gens : List (V.ColouredGen V.Colour V.colourLetter))
    (bs : List (V.Colour → Bool)) : Prop :=
  ∃ prog : Program ((PhysTreeInput (F := E.frame) E.T P.spinors.size × (List ℕ × List ℕ)) × List (List (ℕ × ℕ)))
      (Tab L.K)
      (prodBitEncoding (prodBitEncoding (physTreeInputBits (F := E.frame) E.T P.spinors.size) (prodBitEncoding NL NL))
        labelsBits) (tabBitsL L),
    ∀ x : ShapedInput R, x.gate → x.IsRead →
      (R.treeOf laws x.tree x.treeLabels).isSome ∧ (R.cupTreeOf laws x.caps x.capLabels).isSome →
      ∀ sx sy : WordIdx V.spin (Rl.pieceWord x),
      ∀ D : V.NMor [] (Rl.pieceWord x), D.ω = V.opCoords _ (V.classAverageOp _ (V.colourOf (Rl.pieceWord x) sx sy)) →
      ∀ labs : List (List (ℕ × ℕ)),
        prog.run ((E.raw x, (wordIdxNats sx, wordIdxNats sy)), labs) =
          semTab R (V.labelFamily (Rl.pieceWord x) D labs)
            ((cutMembers V gens bs (Rl.pieceWord x) (V.colourOf _ sx sy) D).map
              fun m => atUnit (R.regAlgebra laws) (act laws V.pass _ m))

/-- **The vector table of the cap system in the family of a list of labels** (Lemma 15.24): one program from the tree
input of a gated read shaped input, whose tree and cup tree are both actual, two basis tuples and a list of labels to
the vector table of the family of the labels at `Π c^*`, for every corner projection `D` of the colour class map. -/
def CapSystemTables (Rl : P.Realizes V E) : Prop :=
  ∃ prog : Program ((PhysTreeInput (F := E.frame) E.T P.spinors.size × (List ℕ × List ℕ)) × List (List (ℕ × ℕ)))
      (VTab L.K)
      (prodBitEncoding (prodBitEncoding (physTreeInputBits (F := E.frame) E.T P.spinors.size) (prodBitEncoding NL NL))
        labelsBits) (vtabBits L),
    ∀ x : ShapedInput R, x.gate → x.IsRead →
      (R.treeOf laws x.tree x.treeLabels).isSome ∧ (R.cupTreeOf laws x.caps x.capLabels).isSome →
      ∀ sx sy : WordIdx V.spin (Rl.pieceWord x),
      ∀ D : V.NMor [] (Rl.pieceWord x), D.ω = V.opCoords _ (V.classAverageOp _ (V.colourOf (Rl.pieceWord x) sx sy)) →
      ∀ labs : List (List (ℕ × ℕ)),
        prog.run ((E.raw x, (wordIdxNats sx, wordIdxNats sy)), labs) =
          vTab R (V.labelFamily (Rl.pieceWord x) D labs) (V.costateVecs x (Rl.pieceWord x) (Rl.pieceWord_base x))

/-- **The chart vector of the tables at an operator is the pairing chart of the family.** -/
theorem chartVec_blocksOf {w : List (Fin R.letters)} {n : ℕ}
    (f : Fin n → Matrix (R.Reg × WordIdx R.letterDim w) (R.Reg × Unit) L.K)
    (X : Matrix (R.Reg × WordIdx R.letterDim w) (R.Reg × WordIdx R.letterDim w) L.K) :
    chartVec (encBlk (blocksOf R f X)) = List.ofFn fun e => Phase.pairingChart (famRows f) (famCols f) X e := by
  rw [chartVec_encBlk]
  refine congrArg List.ofFn (funext fun e => ?_)
  have he : e = finProdFinEquiv (famIdx n R ((famIdx n R).symm (finProdFinEquiv.symm e).1),
      famIdx n R ((famIdx n R).symm (finProdFinEquiv.symm e).2)) := by
    rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply, Prod.mk.eta, Equiv.apply_symm_apply]
  rw [he, pairingChart_family_apply]
  simp [blocksOf, famIdx]

/-- Transposing the rows of a mapped list of vectors and mapping by `ι` gives the matrix with entries `ι (w (g (l.get
j)) e)`. -/
theorem rowsTranspose_map₂ {K K' β γ : Type} [Zero K] {E : ℕ} (l : List γ) (g : γ → β) (w : β → Fin E → K)
    (ι : K → K') :
    ((List.range E).map fun e => ((l.map g).map fun b => List.ofFn (w b)).map fun row => row[e]?.getD 0).map
        (List.map ι) =
      List.ofFn fun e => List.ofFn fun j : Fin l.length => ι (w (g (l.get j)) e) := by
  rw [map_range_eq_ofFn, List.map_ofFn]
  refine congrArg List.ofFn (funext fun e => ?_)
  simp only [List.map_map, Function.comp_def]
  rw [map_eq_ofFn l]
  simp

/-- Transposing the rows of a list of vectors given by `v` and mapping by `g` gives the matrix with entries `g (v j
e)`. -/
theorem rowsTranspose_ofFn {K K' : Type} [Zero K] {E J : ℕ} (v : Fin J → Fin E → K) (g : K → K') :
    ((List.range E).map fun e => (List.ofFn fun j => List.ofFn (v j)).map fun row => row[e]?.getD 0).map (List.map g) =
      List.ofFn fun e => List.ofFn fun j => g (v j e) := by
  rw [map_range_eq_ofFn, List.map_ofFn]
  refine congrArg List.ofFn (funext fun e => ?_)
  simp [List.map_ofFn, Function.comp_def]

/-- The corner tables at the members of the realization are unchanged when the table is replaced by an equal one. -/
theorem cornerTablesAtL_congr (Rz : PhaseRealization V P) {C : Type} [Fintype C] [DecidableEq C]
    {letterOf : C → Fin V.pieces} (gens : List (V.ColouredGen C letterOf)) (bs : List (C → Bool))
    (U : List (Fin V.pieces)) (cls : Fin U.length → C) (D : V.NMor [] U)
    (Pst Qst : R.OMap (R.jflat V.base []) (R.jflat V.base U)) {a' : ℕ}
    (Ms : Fin (a' + 1) → R.OMap (U.map V.base) (U.map V.base))
    {tab tab' : (List (List P.L'.K) × List (List P.L'.K)) × (List P.L'.K × List P.L'.K)} (h : tab = tab')
    (ht : CornerTablesAtL Rz gens bs U cls D Pst Qst Ms tab') : CornerTablesAtL Rz gens bs U cls D Pst Qst Ms tab :=
  h ▸ ht

/-- **The squares of the vector tables are the tables of the root at all keys** (Section 15): at an input of the
realization, on a family of right-linear maps fixed by the corner, the squares of the vector tables of the tree state
and of the cap system, followed by the tables of the cut members, are the tables at `rootOps`. -/
theorem squares_rootOps (hM : V.ActMul) (hA : V.ActAdj) (Rl : P.Realizes V E) (x : ShapedInput R)
    (hin : Rl.inputs x) {C : Type} [Fintype C] [DecidableEq C] {letterOf : C → Fin V.pieces}
    (gens : List (V.ColouredGen C letterOf))
    (bs : List (C → Bool)) (cls : Fin (Rl.pieceWord x).length → C)
    (hcls : ∀ i j, cls i = cls j → (Rl.pieceWord x).get i = (Rl.pieceWord x).get j)
    (D : V.NMor [] (Rl.pieceWord x)) (hD : D.ω = V.opCoords (Rl.pieceWord x) (V.classAverageOp (Rl.pieceWord x) cls))
    {a' : ℕ} (blockIdem : Fin (a' + 1) → R.Reg → L.K) {n : ℕ}
    (f : Fin n → Matrix (R.Reg × WordIdx R.letterDim ((Rl.pieceWord x).map V.base)) (R.Reg × Unit) L.K)
    (hf : ∀ j, R.RightLinVec laws (f j) ∧ V.stateMat (Rl.pieceWord x) D * f j = f j) :
    (sqVecProgram (recPres L) R.conj).run
        ((vTab R f (V.stateVecs x (Rl.pieceWord x) (Rl.pieceWord_base x) blockIdem))[0]?.getD [],
          (vTab R f (V.stateVecs x (Rl.pieceWord x) (Rl.pieceWord_base x) blockIdem))[0]?.getD []) ::
      (sqVecProgram (recPres L) R.conj).run
          ((vTab R f (V.costateVecs x (Rl.pieceWord x) (Rl.pieceWord_base x)))[0]?.getD [],
            (vTab R f (V.costateVecs x (Rl.pieceWord x) (Rl.pieceWord_base x)))[0]?.getD []) ::
        (((vTab R f (V.stateVecs x (Rl.pieceWord x) (Rl.pieceWord_base x) blockIdem)).drop 1).map
            (fun A => (sqVecProgram (recPres L) R.conj).run
              (A, (vTab R f (V.costateVecs x (Rl.pieceWord x) (Rl.pieceWord_base x)))[0]?.getD [])) ++
          semTab R f ((cutMembers V gens bs (Rl.pieceWord x) cls D).map
            fun m => atUnit (R.regAlgebra laws) (act laws V.pass (Rl.pieceWord x) m))) =
      semTab R f (rootOps x (Rl.pieceWord x) (Rl.pieceWord_base x) gens bs cls D
        (V.cornerCut D (Rl.treeState x)).1 (V.cornerCut D (Rl.capState x)).1 blockIdem) := by
  simp only [vTab, VerificationData.stateVecs, VerificationData.costateVecs, List.map_cons, List.map_nil,
    List.getElem?_cons_zero, Option.getD_some, List.drop_succ_cons, List.drop_zero,
    List.map_map, rootOps, semTab, List.map_append, List.map_ofFn, List.cons_append, List.nil_append]
  rw [sqVec_vBlk laws, sqVec_vBlk laws, VerificationData.blocksOf_cutTree hM hA Rl x hin cls hcls D hD f hf,
    VerificationData.blocksOf_cutCap hM hA Rl x hin cls hcls D hD f hf]
  congr 2
  congr 1
  refine congrArg List.ofFn (funext fun α => ?_)
  simp only [Function.comp_apply]
  rw [sqVec_vBlk laws, VerificationData.blocksOf_blockComponent hA Rl x cls hcls D hD f hf]
  exact List.map_map

/-- **The compression of Steps 1–3 given the checking tuples from the tree state, the cut members and the cap system**
(Section 15): the printer of the labels and of the vector tables of the tree state, the tables of the cut members and
the vector tables of the cap system in the family of the labels; with the product law, the adjoint law, faithfulness,
the realization from an embedding, the generators in its domain and central block idempotents. -/
theorem cornerTablesFromTuples_of_printer (Rl : P.Realizes V E) (Dr : RealizationData V P)
    (hRl : Rl.realization = Dr.toPhaseRealization) (hM : V.ActMul) (hA : V.ActAdj) (hF : V.ActFaithful)
    (gens : List (V.ColouredGen V.Colour V.colourLetter)) (hgens : ∀ g ∈ gens, g.state.1 ∈ Dr.dom [] g.word)
    (bs : List (V.Colour → Bool)) {a' : ℕ} (blockIdem : Fin (a' + 1) → R.Reg → L.K)
    (hcent : ∀ α, R.IsCentral (blockIdem α)) (hp : JoinTreePrinter Rl blockIdem)
    (hm : CutMemberTables Rl gens bs) (hc : CapSystemTables Rl) :
    CornerTablesFromTuples Rl gens bs blockIdem := by
  obtain ⟨pr, hpr⟩ := hp
  obtain ⟨memP, hmem⟩ := hm
  obtain ⟨capP, hcap⟩ := hc
  let Kp := recPres L
  let K3 := listBitEncoding (listBitEncoding (listBitEncoding Kp.bitEncoding))
  let K4 := listBitEncoding K3
  let IB := prodBitEncoding (physTreeInputBits (F := E.frame) E.T P.spinors.size) (prodBitEncoding NL NL)
  let outP : Program _ (List (List (ℕ × ℕ)) × VTab L.K) IB (prodBitEncoding labelsBits (vtabBits L)) :=
    (projectFirst _ (prodBitEncoding NL NL)).comp pr
  let labsP : Program _ (List (List (ℕ × ℕ))) IB labelsBits := (projectFirst labelsBits (vtabBits L)).comp outP
  let FP : Program _ (VTab L.K) IB K4 := (projectSecond labelsBits (vtabBits L)).comp outP
  let inL : Program _ _ IB (prodBitEncoding IB labelsBits) := (Program.identity IB).fanout labsP
  let GP : Program _ (VTab L.K) IB K4 := capP.comp inL
  let MP : Program _ (Tab L.K) IB (listBitEncoding K4) := memP.comp inL
  let sq := sqVecProgram Kp R.conj
  let F0 : Program _ _ IB K3 := (getAt K3 []).comp ((constant IB natBitEncoding 0).fanout FP)
  let G0 : Program _ _ IB K3 := (getAt K3 []).comp ((constant IB natBitEncoding 0).fanout GP)
  let Fz : Program _ (List (List (List (List L.K)))) IB K4 := (dropPrefixFramedList K3 1).comp FP
  let Bt : Program _ (Tab L.K) IB (listBitEncoding K4) :=
    (mapFramedList sq).comp ((attachRetainedToFramedList K3 K3).comp (Fz.fanout G0))
  let Tall : Program _ (Tab L.K) IB (listBitEncoding K4) :=
    (consFramedList K4).comp ((sq.comp (F0.fanout F0)).fanout ((consFramedList K4).comp
      ((sq.comp (G0.fanout G0)).fanout ((appendFramedList K4).comp (Bt.fanout MP)))))
  let JP : Program _ ℕ IB natBitEncoding := (lengthFramedList K4).comp MP
  let ιl : Kp.K →ₗ[ℚ] P.L'.toValueCodecPresentation.K := P.ι.toRatAlgHom.toLinearMap
  let tabsProgram := (assembleProgram Kp P.L'.toValueCodecPresentation ιl (a' + 1)).comp (Tall.fanout JP)
  let codesP : Program _ (List ℕ × List ℕ) IB (prodBitEncoding NL NL) :=
    (projectSecond _ (prodBitEncoding NL NL)).comp pr
  refine ⟨tabsProgram.fanout codesP, fun x hx hr hxin hl hact sx sy => ?_⟩
  have hcls : ∀ i j, V.colourOf (Rl.pieceWord x) sx sy i = V.colourOf (Rl.pieceWord x) sx sy j →
      (Rl.pieceWord x).get i = (Rl.pieceWord x).get j := fun i j h => by
    have := congrArg V.colourLetter h
    simpa only [VerShared.colourLetter_colourOf] using this
  obtain ⟨D, hD⟩ := VerificationData.cornerFacts V (Rl.pieceWord x) V.Colour (V.colourOf (Rl.pieceWord x) sx sy) hcls
    hl
  obtain ⟨labs, hrun, hfam⟩ := hpr x hx hr hact sx sy D hD
  have hmemr := hmem x hx hr hact sx sy D hD labs
  have hcapr := hcap x hx hr hact sx sy D hD labs
  refine ⟨D, ?_, hD, ?_⟩
  · simp [codesP, hrun]
  · have hin : inL.run (E.raw x, (wordIdxNats sx, wordIdxNats sy)) =
        ((E.raw x, (wordIdxNats sx, wordIdxNats sy)), labs) := by
      simp only [inL, labsP, outP, Program.fanout_run, Program.comp_run, Program.identity_run, projectFirst_run, hrun]
      rfl
    have hFv : FP.run (E.raw x, (wordIdxNats sx, wordIdxNats sy)) =
        vTab R (V.labelFamily (Rl.pieceWord x) D labs) (V.stateVecs x (Rl.pieceWord x) (Rl.pieceWord_base x) blockIdem) := by
      simp [FP, outP, hrun]
    have hG : GP.run (E.raw x, (wordIdxNats sx, wordIdxNats sy)) =
        vTab R (V.labelFamily (Rl.pieceWord x) D labs) (V.costateVecs x (Rl.pieceWord x) (Rl.pieceWord_base x)) := by
      simp only [GP, Program.comp_run]
      rw [hin]
      exact hcapr
    have hMr : MP.run (E.raw x, (wordIdxNats sx, wordIdxNats sy)) =
        semTab R (V.labelFamily (Rl.pieceWord x) D labs)
          ((cutMembers V gens bs (Rl.pieceWord x) (V.colourOf _ sx sy) D).map
            fun m => atUnit (R.regAlgebra laws) (act laws V.pass _ m)) := by
      simp only [MP, Program.comp_run]
      rw [hin]
      exact hmemr
    have hall : Tall.run (E.raw x, (wordIdxNats sx, wordIdxNats sy)) =
        semTab R (V.labelFamily (Rl.pieceWord x) D labs) (rootOps x (Rl.pieceWord x) (Rl.pieceWord_base x) gens bs
          (V.colourOf _ sx sy) D (V.cornerCut D (Rl.treeState x)).1 (V.cornerCut D (Rl.capState x)).1 blockIdem) := by
      rw [← squares_rootOps hM hA Rl x hxin gens bs _ hcls D hD blockIdem _ hfam.1]
      simp only [Tall, Bt, Fz, F0, G0, Program.comp_run, Program.fanout_run, consFramedList_run,
        appendFramedList_run, mapFramedList_run, attachRetainedToFramedList_run, dropPrefixFramedList_run,
        selectFramedListGetD_run, constant_run, hFv, hG, hMr, List.map_map, Function.comp_def]
      rfl
    have hJ : JP.run (E.raw x, (wordIdxNats sx, wordIdxNats sy)) =
        (cutMembers V gens bs (Rl.pieceWord x) (V.colourOf _ sx sy) D).length := by
      simp only [JP, Program.comp_run, lengthFramedList_run, hMr, semTab, List.length_map]
      exact List.length_map _
    have hrun' : ((tabsProgram.fanout codesP).run (E.raw x, (wordIdxNats sx, wordIdxNats sy))).1 =
        (assembleProgram Kp P.L'.toValueCodecPresentation ιl (a' + 1)).run
          (semTab R (V.labelFamily (Rl.pieceWord x) D labs) (rootOps x (Rl.pieceWord x) (Rl.pieceWord_base x) gens bs
            (V.colourOf _ sx sy) D (V.cornerCut D (Rl.treeState x)).1 (V.cornerCut D (Rl.capState x)).1 blockIdem),
            (cutMembers V gens bs (Rl.pieceWord x) (V.colourOf _ sx sy) D).length) := by
      simp only [Program.fanout_run, tabsProgram, Program.comp_run, hall, hJ]
    rw [hrun', assembleProgram_run, hRl]
    have hMs : ∀ α, R.LeftLinear (cornerBlockComponent x (Rl.pieceWord x) (Rl.pieceWord_base x) D (blockIdem α)) ∧
        atUnitLin laws _ (act laws V.pass (Rl.pieceWord x) D.1) *
            atUnitLin laws _ (cornerBlockComponent x (Rl.pieceWord x) (Rl.pieceWord_base x) D (blockIdem α)) *
          atUnitLin laws _ (act laws V.pass (Rl.pieceWord x) D.1) =
        atUnitLin laws _ (cornerBlockComponent x (Rl.pieceWord x) (Rl.pieceWord_base x) D (blockIdem α)) := fun α =>
      cornerBlockComponent_pairing x (Rl.pieceWord x) (Rl.pieceWord_base x) (hM (Rl.pieceWord x))
        (fun _ hy => V.obimod_act (Rl.pieceWord x) hy) (V.colourOf (Rl.pieceWord x) sx sy) hcls D hD (hcent α)
    have hct := VerificationData.cornerTablesAtL_of_cols hM hA hF Dr gens hgens bs (Rl.pieceWord x)
      (V.colourOf (Rl.pieceWord x) sx sy) hcls D hD (V.cornerCut D (Rl.treeState x)).1
      (V.cornerCut D (Rl.capState x)).1
      (fun α => cornerBlockComponent x (Rl.pieceWord x) (Rl.pieceWord_base x) D (blockIdem α)) hMs
      (V.labelFamily (Rl.pieceWord x) D labs) hfam.2
    refine cornerTablesAtL_congr _ gens bs _ _ D _ _ _ ?_ hct
    have hvecs : ∀ ops' : List (Matrix (R.Reg × WordIdx R.letterDim ((Rl.pieceWord x).map V.base))
        (R.Reg × WordIdx R.letterDim ((Rl.pieceWord x).map V.base)) L.K),
        (semTab R (V.labelFamily (Rl.pieceWord x) D labs) ops').map chartVec = ops'.map fun X => List.ofFn fun e =>
          Phase.pairingChart (famRows (V.labelFamily (Rl.pieceWord x) D labs))
            (famCols (V.labelFamily (Rl.pieceWord x) D labs)) X e := by
      intro ops'
      simp only [semTab, List.map_map]
      exact List.map_congr_left fun X _ => chartVec_blocksOf (V.labelFamily (Rl.pieceWord x) D labs) X
    dsimp only
    rw [hvecs]
    simp only [rootOps, List.map_append, List.map_cons, List.map_ofFn, List.cons_append,
      List.nil_append, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, List.length_ofFn,
      List.drop_succ_cons, List.drop_zero]
    rw [List.drop_left', List.take_left', List.take_of_length_le (by simp)]
    · refine Prod.ext (Prod.ext ?_ ?_) (Prod.ext ?_ ?_)
      · refine (rowsTranspose_map₂ _ _ (fun X (e : Fin (labs.length * Fintype.card R.Reg *
            (labs.length * Fintype.card R.Reg))) =>
          Phase.pairingChart (famRows (V.labelFamily (Rl.pieceWord x) D labs))
            (famCols (V.labelFamily (Rl.pieceWord x) D labs)) X e) _).trans ?_
        rfl
      · refine (rowsTranspose_ofFn (fun (α : Fin (a' + 1)) (e : Fin (labs.length * Fintype.card R.Reg *
            (labs.length * Fintype.card R.Reg))) =>
          Phase.pairingChart (famRows (V.labelFamily (Rl.pieceWord x) D labs))
            (famCols (V.labelFamily (Rl.pieceWord x) D labs))
            (atUnit (R.regAlgebra laws) (cornerBlockComponent x (Rl.pieceWord x) (Rl.pieceWord_base x) D
              (blockIdem α))) e) _).trans ?_
        rfl
      · rfl
      · rfl
    all_goals simp

end SymPlGH.Evaluation.Odd.Record
