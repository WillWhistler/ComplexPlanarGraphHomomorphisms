module

public import SymPlGH.Paper.Section14PlusDiscFamilyRowGuard
public import SymPlGH.Paper.Section14PlusWrapPieces

/-!
# The entries of the fold from the keys of the list of the discs (proof of Lemma 14.36)

Every key of the list of the discs (a disc of the pruned family, its position and a station; with its entry of the
family, `plusRunEntry`) gives an entry of the fold by a program of the key (`convP`): its shape, the start of the
members of its choices, its rows and its pieces. The entries of the fold at an input are these, in the order of the
list (`plusEntsP`, `plusEntsP_run`); with the zero entries without an outcome (`plusRunFoldP`), their number is that
of the keys (`plusEntsFoldP_length`) and at an outcome the entry at `t` is the conversion of the key at `t`
(`plusEntsFoldP_get`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Paper.Section14Composite
open SymPlGH SymPlGH.Core SymPlGH.Record.Direct SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Odd.Record SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle SymPlGH.NativeOwner
  SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Paper.Decorations SymPlGH.Paper.WireSystemRoute
  SymPlGH.Paper.Section14RecordKit
open SymPlGH.Record.Direct.CompileProg (NB BB PB TB windowsProgram windowsProgram_run)
open SymPlGH.Record.Direct.CoreProg (wordLens wordLensProgram wordLensProgram_run)

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]
  {period' : ℕ} {Cp : FramedCyclicPresentation D period'}

set_option quotPrecheck false
set_option hygiene false
local notation "𝐑" => routeTyping X
local notation "𝐞𝐱" => concExtra X
local notation "𝐂" => (concreteCat X : PlusCatalogue (plusDataAt X (routeTyping X) (concExtra X)))
local notation "𝐊" => recordKit X Cp.tagPeriod
local notation "𝐂𝐏" => concreteCataloguePrograms X
local notation "𝐊𝐏" => datumKitPrograms X Cp.tagPeriod



open SymPlGH.Paper.StepsDiscs

local notation "𝐓𝐋𝐔" => routeLiftedU (plusTD X 𝐑 𝐞𝐱) (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routePerm X) (plusCore X 𝐑 𝐞𝐱)
local notation "𝐌" => plusML X 𝐑 𝐞𝐱
local notation "𝐕" => ClassVariant D DL DR C
variable {W : RouteWireSystem X} (H : Section14ConcreteParts X Cp W)

variable (S : Section14Concrete X Cp)

local notation "𝐏" => plusDataAt X 𝐑 𝐞𝐱
local notation "𝐃𝐱" => Disc Letter (SymPlGH.Paper.Section14Composite.Piece 𝐏)
local notation "𝐎" => Equiv.Perm 𝐕 × Fin (𝐌).blocks

open SymPlGH.Record.Direct.CompileProg (ifProgram ifProgram_run)
open SymPlGH.Evaluation.Summation
variable {c : ℕ} (s₀ : Fin c)
  (ep : Program (Input D) (List (DiscEntry 𝐏 × (𝐎))) (InputBits D)
    (listBitEncoding (prodBitEncoding (discEntryBits _) (finTypeBits _))))
  (convP : Program ((ℕ × (DiscEntry 𝐏 × (𝐎))) × Input D) (FoldDiscEntry c)
    (prodBitEncoding (prodBitEncoding NB (prodBitEncoding (discEntryBits _) (finTypeBits _))) (InputBits D))
    (foldDiscEntryBits c))

/-- **The entries of the fold at an input**: the conversion of every key of the list of the discs, with its position
in the list and the input. -/
def plusEntsP : Program (Input D) (List (FoldDiscEntry c)) (InputBits D) (listBitEncoding (foldDiscEntryBits c)) :=
  (mapFramedList convP).comp ((attachRetainedToFramedList _ _).comp
    (((enumerateFramedList _).comp ep).fanout (Program.identity _)))

theorem plusEntsP_run (x : Input D) :
    (plusEntsP X ep convP).run x = (ep.run x).mapIdx fun t e => convP.run ((t, e), x) := by
  simp only [plusEntsP, Program.comp_run, Program.fanout_run, mapFramedList_run, attachRetainedToFramedList_run,
    enumerateFramedList_run, Program.identity_run, List.map_map]
  apply List.ext_getElem (by simp)
  intro i h1 h2
  simp

/-- **The entries of the fold**, with the zero entries without an outcome. -/
abbrev plusEntsFoldP := plusRunFoldP X S s₀ (plusEntsP X ep convP)

variable {X S s₀ ep convP} in
/-- **The number of the entries is the number of the keys** of the list of the discs, when the program of the keys
prints the keys at the outcomes. -/
theorem plusEntsFoldP_length (he : ∀ x r root, (S.pieces.run x).outcome = some (r, root) →
      ep.run x = (plusRunList X S x).map (plusRunEntry X S x)) (x : Input D) :
    ((plusEntsFoldP X S s₀ ep convP).run x).length = (plusRunList X S x).length :=
  plusRunFoldP_length X S s₀ _ (fun x r root h => by
    rw [plusEntsP_run, List.length_mapIdx, he x r root h, List.length_map]) x

variable {X S s₀ ep convP} in
/-- **At an outcome the entry at `t` is the conversion of the key at `t`.** -/
theorem plusEntsFoldP_get (he : ∀ x r root, (S.pieces.run x).outcome = some (r, root) →
      ep.run x = (plusRunList X S x).map (plusRunEntry X S x)) {x : Input D} {r : Record} {root : ℕ}
    (h : (S.pieces.run x).outcome = some (r, root)) {t : ℕ} (ht : t < ((plusEntsFoldP X S s₀ ep convP).run x).length) :
    ((plusEntsFoldP X S s₀ ep convP).run x)[t] =
      convP.run ((t, plusRunEntry X S x ((plusRunList X S x)[t]'(by
        rwa [plusEntsFoldP_length he] at ht))), x) := by
  simp only [plusEntsFoldP, plusRunFoldP_some X S s₀ _ h, plusEntsP_run, List.getElem_mapIdx, he x r root h,
    List.getElem_map]


/-! ## The conversion by the kind of the disc -/

section Conv

/-- The input of the conversion: the position, the entry of the family with its station, and the input. -/
local notation "𝐈𝐧" => (ℕ × (DiscEntry 𝐏 × (𝐎))) × Input D
/-- The encoding of the input of the conversion. -/
local notation "𝐈𝐧𝐁" => prodBitEncoding (prodBitEncoding NB (prodBitEncoding (discEntryBits 𝐏) (finTypeBits (𝐎))))
  (InputBits D)

variable {c : ℕ}

/-- **An entry of the fold from programs of its fields**: the shape, the start of the members of the choices, the rows
and the pieces. -/
def plusConvP (shapeP : Program 𝐈𝐧 (Fin c) 𝐈𝐧𝐁 (finBitEncoding c)) (locP : Program 𝐈𝐧 ℕ 𝐈𝐧𝐁 NB)
    (rowsP : Program 𝐈𝐧 (List (List ℕ)) 𝐈𝐧𝐁 (listBitEncoding (listBitEncoding NB)))
    (pcP : Program 𝐈𝐧 (Option (List FramePiece)) 𝐈𝐧𝐁 (optionBitEncoding frameDefBits)) :
    Program 𝐈𝐧 (FoldDiscEntry c) 𝐈𝐧𝐁 (foldDiscEntryBits c) :=
  shapeP.fanout (locP.fanout (rowsP.fanout pcP))

theorem plusConvP_run (shapeP : Program 𝐈𝐧 (Fin c) 𝐈𝐧𝐁 (finBitEncoding c)) (locP : Program 𝐈𝐧 ℕ 𝐈𝐧𝐁 NB)
    (rowsP : Program 𝐈𝐧 (List (List ℕ)) 𝐈𝐧𝐁 (listBitEncoding (listBitEncoding NB)))
    (pcP : Program 𝐈𝐧 (Option (List FramePiece)) 𝐈𝐧𝐁 (optionBitEncoding frameDefBits)) (i : 𝐈𝐧) :
    (plusConvP X shapeP locP rowsP pcP).run i = (shapeP.run i, locP.run i, rowsP.run i, pcP.run i) := by
  simp [plusConvP, Program.fanout_run]

/-- **A choice among three programs by the kind of the disc**: the first where `isA`, the second where `isB` (and not
`isA`), the third elsewhere. -/
def plusKindSelP {α : Type} {eα : BitEncoding α} (isA isB : Program 𝐈𝐧 Bool 𝐈𝐧𝐁 BB)
    (pA pB pC : Program 𝐈𝐧 α 𝐈𝐧𝐁 eα) : Program 𝐈𝐧 α 𝐈𝐧𝐁 eα :=
  (selectByBool eα).comp (isA.fanout (pA.fanout ((selectByBool eα).comp (isB.fanout (pB.fanout pC)))))

theorem plusKindSelP_run {α : Type} {eα : BitEncoding α} (isA isB : Program 𝐈𝐧 Bool 𝐈𝐧𝐁 BB)
    (pA pB pC : Program 𝐈𝐧 α 𝐈𝐧𝐁 eα) (i : 𝐈𝐧) :
    (plusKindSelP X isA isB pA pB pC).run i =
      if isA.run i then pA.run i else if isB.run i then pB.run i else pC.run i := by
  simp [plusKindSelP, Program.comp_run, Program.fanout_run, selectByBool_run]

end Conv


/-! ## The shapes and the code table of the entries -/

section Shapes

/-- **The shapes of the fold with given entries only**: `c` shapes of no disc inside, the zero map (the entries are given
by their pieces; the shapes index only the code table). -/
def plusTrivShapes (K V : Type) [Field K] [AddCommGroup V] [Module K V] (r c : ℕ) : DiscShapes K V r where
  count := c
  holes _ _ := 0
  map _ _ := 0

variable (C1Code WrapCode C3Code : Type) [Fintype C1Code] [Fintype WrapCode] [Fintype C3Code]

/-- **The codes of the shapes**: those of the discs of Rule 1, of the wraps, of Rule 3, and the gate. -/
abbrev PlusShapeCode := C1Code ⊕ WrapCode ⊕ C3Code ⊕ Unit

variable {C1Code WrapCode C3Code} {r : ℕ} [NeZero r]

/-- **The code table of the entries** by the code of the shape: that of the discs of Rule 1, of the wraps, of Rule 3,
and at the gate the code of its one row. -/
def plusOutTable (outC1 : C1Code → Fin r → List (Fin r) → Fin r) (outW : WrapCode → Fin r → List (Fin r) → Fin r)
    (outC3 : C3Code → Fin r → List (Fin r) → Fin r)
    (s : Fin (Fintype.card (PlusShapeCode C1Code WrapCode C3Code))) (v : Fin r) (cs : List (Fin r)) : Fin r :=
  match (Fintype.equivFin (PlusShapeCode C1Code WrapCode C3Code)).symm s with
  | .inl a => outC1 a v cs
  | .inr (.inl b) => outW b v cs
  | .inr (.inr (.inl c)) => outC3 c v cs
  | .inr (.inr (.inr _)) => if cs.length ≤ 1 then cs.getD 0 0 else 0

/-- The code table at the code of a shape. -/
theorem plusOutTable_code (outC1 : C1Code → Fin r → List (Fin r) → Fin r)
    (outW : WrapCode → Fin r → List (Fin r) → Fin r) (outC3 : C3Code → Fin r → List (Fin r) → Fin r)
    (s : PlusShapeCode C1Code WrapCode C3Code) (v : Fin r) (cs : List (Fin r)) :
    plusOutTable outC1 outW outC3 (Fintype.equivFin _ s) v cs =
      match s with
      | .inl a => outC1 a v cs
      | .inr (.inl b) => outW b v cs
      | .inr (.inr (.inl c)) => outC3 c v cs
      | .inr (.inr (.inr _)) => if cs.length ≤ 1 then cs.getD 0 0 else 0 := by
  unfold plusOutTable
  rw [Equiv.symm_apply_apply]

/-- **The code table vanishes at the long lists** when its parts do. -/
theorem plusOutTable_long (outC1 : C1Code → Fin r → List (Fin r) → Fin r)
    (outW : WrapCode → Fin r → List (Fin r) → Fin r) (outC3 : C3Code → Fin r → List (Fin r) → Fin r) (H : ℕ)
    (h1 : ∀ a v cs, H < cs.length → outC1 a v cs = 0) (h2 : ∀ b v cs, H < cs.length → outW b v cs = 0)
    (h3 : ∀ c v cs, H < cs.length → outC3 c v cs = 0) :
    ∀ s v cs, H + 1 < cs.length → plusOutTable outC1 outW outC3 s v cs = 0 := by
  intro s v cs hl
  unfold plusOutTable
  split
  · exact h1 _ _ _ (by omega)
  · exact h2 _ _ _ (by omega)
  · exact h3 _ _ _ (by omega)
  · simp only [show ¬ cs.length ≤ 1 by omega, ↓reduceIte]

end Shapes


/-! ## The pieces of Rule 2 as a program -/

section Rule2Prog

variable {In : Type} {eIn : BitEncoding In} {Bij Cls : Type} [Fintype Bij] [Fintype Cls]
  (aoIdxP : Program (In × Bij) ℕ (prodBitEncoding eIn (finTypeBits Bij)) NB)
  (rIdxP : Program (In × Cls) ℕ (prodBitEncoding eIn (finTypeBits Cls)) NB)
  (sIdxP : Program (In × (Bij × Cls)) ℕ (prodBitEncoding eIn (finTypeBits (Bij × Cls))) NB)

/-- The piece of the option `(a, 𝓗)`: the members `{a_o = a}`, `R` inside at `𝓗`, and `S` at `(a, 𝓗)`. -/
def rule2PieceP : Program ((Bij × Cls) × In) FramePiece (prodBitEncoding (finTypeBits (Bij × Cls)) eIn)
    framePieceBits :=
  (constant _ (listBitEncoding NB) []).fanout
    (SymPlGH.Evaluation.Odd.Record.EvenProg.consP (aoIdxP.comp ((projectSecond _ _).fanout
      ((ofFiniteDomain (finTypeBits (Bij × Cls)) (finTypeBits Bij) Prod.fst).comp (projectFirst _ _))))
      (SymPlGH.Evaluation.Odd.Record.EvenProg.consP (rIdxP.comp ((projectSecond _ _).fanout
        ((ofFiniteDomain (finTypeBits (Bij × Cls)) (finTypeBits Cls) Prod.snd).comp (projectFirst _ _))))
        (SymPlGH.Evaluation.Odd.Record.EvenProg.singleProgram (sIdxP.comp ((projectSecond _ _).fanout (projectFirst _ _))))))

/-- **The pieces of Rule 2 as a program** of the entry: `some` of the pieces of all the options, the indices read by
the programs of the members. -/
def rule2PiecesP : Program In (Option (List FramePiece)) eIn (optionBitEncoding frameDefBits) :=
  (optionSome frameDefBits).comp ((mapFramedList (rule2PieceP aoIdxP rIdxP sIdxP)).comp
    ((attachRetainedToFramedList _ _).comp
      ((constant _ (listBitEncoding (finTypeBits (Bij × Cls))) (Finset.univ : Finset (Bij × Cls)).toList).fanout
        (Program.identity _))))

theorem rule2PiecesP_run (i : In) :
    (rule2PiecesP aoIdxP rIdxP sIdxP).run i =
      some (rule2Pieces (fun a => aoIdxP.run (i, a)) (fun H => rIdxP.run (i, H))
        (fun a H => sIdxP.run (i, (a, H)))) := by
  simp only [rule2PiecesP, Program.comp_run, Program.fanout_run, optionSome_run, mapFramedList_run,
    attachRetainedToFramedList_run, constant_run, Program.identity_run, List.map_map, rule2Pieces, unionPieces]
  congr 1
  rw [List.filter_eq_self.mpr (fun _ _ => by simp)]
  refine List.map_congr_left fun p _ => ?_
  obtain ⟨a, H⟩ := p
  simp [rule2PieceP, Program.comp_run, Program.fanout_run, constant_run, projectFirst_run, projectSecond_run,
    ofFiniteDomain_run, SymPlGH.Evaluation.Odd.Record.EvenProg.consP_run,
    SymPlGH.Evaluation.Odd.Record.EvenProg.singleProgram_run]

end Rule2Prog

end SymPlGH.Paper.Section14Record
