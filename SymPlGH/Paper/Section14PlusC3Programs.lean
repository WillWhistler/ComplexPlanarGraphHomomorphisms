module

public import SymPlGH.Paper.Section14PlusDiscFamilyRowConcrete
public import SymPlGH.Paper.Section14PlusC3Pieces
public import SymPlGH.Paper.Section14PlusC3Codes
public import SymPlGH.Paper.Section14PlusC3Family

/-!
# The programs of the entries of Rule 3 of the fold (proof of Lemma 14.36)

At a key of the list of the discs (its position `t` in the list, its entry and its station, with the input) the
programs of this file print the pieces and the rows of the given entry of Rule 3 (Lemma 14.52) by the construction of
the disc (the tag of its entry):

* the disc of a bend (tag `3`): the one piece naming no member, no rows;
* a pairing (tag `4`): the one piece naming the set `R` of the disc inside (at the position followed by the step
  `compL`, at the same station), found in the list of the keys; its row at every choice is that disc;
* a bend into the front (tag `5`): for every name `a` of the bent letter, given with the index of the member
  `{name = a}` and the station `ω''(a)` by a program, the member `{name = a}` and the set `R` of the disc inside (at
  the position followed by `compR`, `tens_l`, at the station `ω''(a)`); its row at the code of `a` is that disc.

`plusC3PiecesP_bend`, `plusC3PiecesP_pair`, `plusC3PiecesP_front` and `plusC3RowsP_bend`, `plusC3RowsP_pair`,
`plusC3RowsP_front` give the outputs at a layout whose third part starts at the index printed by `baseP`; the disc
inside a pairing that is not capped, and inside a bend into the front, is an earlier key of the list
(`plusC3_pair_inner_lt`, `plusC3_front_inner_lt`).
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

open SymPlGH.Evaluation.Summation
open SymPlGH.Record.Direct.CompileProg (ifProgram ifProgram_run)
open SymPlGH.Record.Direct.CoreProg (natProgram natProgram_run mapWithProgram mapWithProgram_run)
open SymPlGH.Evaluation.Odd.Record.EvenProg (isNatProgram isNatProgram_run appP appP_run singleProgram
  singleProgram_run consP consP_run)

/-- The inputs of the programs of an entry: the position of the key in the list, its entry and its station, and the
input. -/
local notation "𝐈𝐧" => (ℕ × (DiscEntry 𝐏 × 𝐎)) × Input D
/-- The encoding of the inputs of the programs of an entry. -/
local notation "𝐞𝐈𝐧" => prodBitEncoding (prodBitEncoding NB (prodBitEncoding (discEntryBits 𝐏) (finTypeBits 𝐎)))
  (InputBits D)

/-- The tag of the construction of the entry. -/
def plusC3TagP : Program 𝐈𝐧 ℕ 𝐞𝐈𝐧 NB :=
  (projectFirst _ _).comp ((projectFirst _ _).comp ((projectSecond _ _).comp (projectFirst _ _)))

/-- The position of the entry. -/
def plusC3PosP : Program 𝐈𝐧 (List Step) 𝐞𝐈𝐧 stepsBits :=
  (projectFirst _ _).comp ((projectSecond _ _).comp ((projectSecond _ _).comp
    ((projectFirst _ _).comp ((projectSecond _ _).comp (projectFirst _ _)))))

/-- The station of the entry. -/
def plusC3StP : Program 𝐈𝐧 (𝐎) 𝐞𝐈𝐧 (finTypeBits _) :=
  (projectSecond _ _).comp ((projectSecond _ _).comp (projectFirst _ _))

theorem plusC3TagP_run (t : ℕ) (e : DiscEntry 𝐏) (ω : 𝐎) (x : Input D) :
    (plusC3TagP X).run ((t, (e, ω)), x) = e.1 := rfl

theorem plusC3PosP_run (t : ℕ) (e : DiscEntry 𝐏) (ω : 𝐎) (x : Input D) :
    (plusC3PosP X).run ((t, (e, ω)), x) = e.2.2.1 := rfl

theorem plusC3StP_run (t : ℕ) (e : DiscEntry 𝐏) (ω : 𝐎) (x : Input D) :
    (plusC3StP X).run ((t, (e, ω)), x) = ω := rfl

variable (ep : Program (Input D) (List (DiscEntry 𝐏 × (𝐎))) (InputBits D)
    (listBitEncoding (prodBitEncoding (discEntryBits _) (finTypeBits _))))
  (baseP : Program (Input D) ℕ (InputBits D) NB) (r' : ℕ)
  (frontP : Program 𝐈𝐧 (List (ℕ × (𝐎))) 𝐞𝐈𝐧 (listBitEncoding (prodBitEncoding NB (finTypeBits _))))

/-- The position in the list of the key at the position of the entry followed by `q`, at the station printed by `op`. -/
def plusC3RowP {J : Type} {eJ : BitEncoding J} (inP : Program J 𝐈𝐧 eJ 𝐞𝐈𝐧) (q : List Step)
    (op : Program J (𝐎) eJ (finTypeBits _)) : Program J ℕ eJ NB :=
  rowFindP (ep.comp ((projectSecond _ _).comp inP)) (appP ((plusC3PosP X).comp inP) (constant _ stepsBits q)) op

/-- The index of the set `R` of the key at the position of the entry followed by `q`, at the station printed by `op`. -/
def plusC3IdxP {J : Type} {eJ : BitEncoding J} (inP : Program J 𝐈𝐧 eJ 𝐞𝐈𝐧) (q : List Step)
    (op : Program J (𝐎) eJ (finTypeBits _)) : Program J ℕ eJ NB :=
  natAddP (baseP.comp ((projectSecond _ _).comp inP)) (natMulP (plusC3RowP X ep inP q op) (constant _ NB (r' + 1)))

/-- The piece of a name of the bent letter: the member `{name = a}` and the set `R` of the disc inside at `ω''(a)`. -/
def plusC3FrontPieceP : Program ((ℕ × (𝐎)) × 𝐈𝐧) FramePiece (prodBitEncoding (prodBitEncoding NB (finTypeBits _)) 𝐞𝐈𝐧)
    framePieceBits :=
  (constant _ (listBitEncoding NB) []).fanout (SymPlGH.Evaluation.Odd.Record.EvenProg.consP ((projectFirst _ _).comp (projectFirst _ _))
    (singleProgram (plusC3IdxP X ep baseP r' (projectSecond _ _) [Step.compR, Step.tens_l]
      ((projectSecond _ _).comp (projectFirst _ _)))))

/-- **The pieces of an entry of Rule 3**, by the tag of its construction; none at the other constructions. -/
def plusC3PiecesP : Program 𝐈𝐧 (Option (List FramePiece)) 𝐞𝐈𝐧 (optionBitEncoding frameDefBits) :=
  ifProgram (isNatProgram (plusC3TagP X) 3) (constant _ _ (some [([], [])]))
    (ifProgram (isNatProgram (plusC3TagP X) 4)
      ((optionSome frameDefBits).comp (singleProgram ((constant _ (listBitEncoding NB) []).fanout
        (singleProgram (plusC3IdxP X ep baseP r' (Program.identity _) [Step.compL] (plusC3StP X))))))
      (ifProgram (isNatProgram (plusC3TagP X) 5)
        ((optionSome frameDefBits).comp (mapWithProgram frontP (plusC3FrontPieceP X ep baseP r')))
        (constant _ _ none)))

/-- **The rows of an entry of Rule 3**: at a pairing the disc inside at every choice `v < r'`, at a bend into the front
the disc inside at `ω''(a)` at the place of the name `a`, none at the other constructions. -/
def plusC3RowsP : Program 𝐈𝐧 (List (List ℕ)) 𝐞𝐈𝐧 (listBitEncoding (listBitEncoding NB)) :=
  ifProgram (isNatProgram (plusC3TagP X) 4)
    (mapWithProgram (constant _ (listBitEncoding NB) (List.range r'))
      (singleProgram (plusC3RowP X ep (projectSecond _ _) [Step.compL] ((plusC3StP X).comp (projectSecond _ _)))))
    (ifProgram (isNatProgram (plusC3TagP X) 5)
      (mapWithProgram frontP (singleProgram (plusC3RowP X ep (projectSecond _ _) [Step.compR, Step.tens_l]
        ((projectSecond _ _).comp (projectFirst _ _)))))
      (constant _ _ []))

/-- **The shape code of an entry of Rule 3**: the bend at the disc of a bend, the head (the code of the one disc of
the row) at the other entries. -/
def plusC3CodeP : Program 𝐈𝐧 PlusC3Code 𝐞𝐈𝐧 (finTypeBits _) :=
  ifProgram (isNatProgram (plusC3TagP X) 3) (constant _ _ .bend) (constant _ _ .head)

/-- The start of the members of the choices of an entry of Rule 3: none, the entry being given. -/
def plusC3LocBaseP : Program 𝐈𝐧 ℕ 𝐞𝐈𝐧 NB := constant _ NB 0

theorem plusC3LocBaseP_run (y : 𝐈𝐧) : (plusC3LocBaseP X).run y = 0 := rfl

theorem plusC3CodeP_run (t : ℕ) (e : DiscEntry 𝐏) (ω : 𝐎) (x : Input D) :
    (plusC3CodeP X).run ((t, (e, ω)), x) = if e.1 = 3 then .bend else .head := by
  by_cases h : e.1 = 3 <;> simp [plusC3CodeP, plusC3TagP_run, h]

variable {X} in
theorem plusC3RowP_run (S : Section14Concrete X Cp) {J : Type} {eJ : BitEncoding J} (inP : Program J 𝐈𝐧 eJ 𝐞𝐈𝐧)
    (q : List Step) (op : Program J (𝐎) eJ (finTypeBits _)) (y : J)
    (he : ep.run (inP.run y).2 = (plusRunList X S (inP.run y).2).map (plusRunEntry X S (inP.run y).2)) :
    (plusC3RowP X ep inP q op).run y =
      plusRunIndex X S (inP.run y).2 ((inP.run y).1.2.1.2.2.1 ++ q) (op.run y) := by
  rw [plusC3RowP, plusRunIndex_run X S _ _ _ y (inP.run y).2 (by simpa using he)]
  simp only [appP_run, Program.comp_run, constant_run]
  rfl

section Layout

variable {X} (S : Section14Concrete X Cp) (Ly : PlusFoldLayout (Input D)) (hdir : Ly.nDir = r')
  (hbase : ∀ x, baseP.run x = Ly.discBase r' x)
  (he : ∀ x, ep.run x = (plusRunList X S x).map (plusRunEntry X S x))

include hdir hbase he in
theorem plusC3IdxP_run {J : Type} {eJ : BitEncoding J} (inP : Program J 𝐈𝐧 eJ 𝐞𝐈𝐧) (q : List Step)
    (op : Program J (𝐎) eJ (finTypeBits _)) (y : J) :
    (plusC3IdxP X ep baseP r' inP q op).run y =
      Ly.discIdx r' (inP.run y).2 (plusRunIndex X S (inP.run y).2 ((inP.run y).1.2.1.2.2.1 ++ q) (op.run y)) := by
  rw [plusC3IdxP, natAddP_run, natMulP_run, plusC3RowP_run ep S inP q op y (he _)]
  simp [PlusFoldLayout.discIdx, hdir, hbase]

theorem plusC3PiecesP_bend (t : ℕ) (e : DiscEntry 𝐏) (ω : 𝐎) (x : Input D) (h : e.1 = 3) :
    (plusC3PiecesP X ep baseP r' frontP).run ((t, (e, ω)), x) = some plusC3BendPieces := by
  simp [plusC3PiecesP, plusC3TagP_run, h, plusC3BendPieces]

include hdir hbase he in
/-- **The pieces of a pairing** name the set `R` of the disc inside at the same station. -/
theorem plusC3PiecesP_pair (t : ℕ) (e : DiscEntry 𝐏) (ω : 𝐎) (x : Input D) (h : e.1 = 4) :
    (plusC3PiecesP X ep baseP r' frontP).run ((t, (e, ω)), x) =
      some (plusC3PairPieces Ly (r := r') x (plusRunIndex X S x (e.2.2.1 ++ [Step.compL]) ω)) := by
  have hi := plusC3IdxP_run ep baseP r' S Ly hdir hbase he (Program.identity _) [Step.compL] (plusC3StP X)
    ((t, (e, ω)), x)
  simp only [Program.identity_run, plusC3StP_run] at hi
  simp [plusC3PiecesP, plusC3TagP_run, h, plusC3PairPieces, hi]

include hdir hbase he in
/-- **The pieces of a bend into the front** are those of `plusC3FrontPieces` when the program of the names prints, for
every name `a` in the order of the names, the index of `{name = a}` (the label key number `iN` at the code
`codeN a`) and the station `mat a`. -/
theorem plusC3PiecesP_front {Nm : Type} [Fintype Nm] (t : ℕ) (e : DiscEntry 𝐏) (ω : 𝐎) (x : Input D) (h : e.1 = 5)
    (iN : ℕ) (codeN : Nm → Fin r') (mat : Nm → 𝐎)
    (hf : frontP.run ((t, (e, ω)), x) =
      (Finset.univ : Finset Nm).toList.map fun a => (Ly.labIdx r' x iN (codeN a), mat a)) :
    (plusC3PiecesP X ep baseP r' frontP).run ((t, (e, ω)), x) =
      some (plusC3FrontPieces Ly x iN codeN fun a => plusRunIndex X S x (e.2.2.1 ++ [Step.compR, Step.tens_l]) (mat a)) := by
  have h3 : (isNatProgram (plusC3TagP X) 3).run ((t, (e, ω)), x) = false := by simp [plusC3TagP_run, h]
  have h4 : (isNatProgram (plusC3TagP X) 4).run ((t, (e, ω)), x) = false := by simp [plusC3TagP_run, h]
  have h5 : (isNatProgram (plusC3TagP X) 5).run ((t, (e, ω)), x) = true := by simp [plusC3TagP_run, h]
  rw [plusC3PiecesP, ifProgram_run, h3, ifProgram_run, h4, ifProgram_run, h5]
  simp only [Bool.false_eq_true, ite_false, ite_true, Program.comp_run, optionSome_run, mapWithProgram_run, hf,
    List.map_map, plusC3FrontPieces, rule3BendFrontPieces, unionPieces, decide_true, List.filter_true,
    Option.some.injEq]
  refine List.map_congr_left fun a _ => ?_
  have hi := plusC3IdxP_run ep baseP r' S Ly hdir hbase he (projectSecond (prodBitEncoding NB (finTypeBits _)) _)
    [Step.compR, Step.tens_l] ((projectSecond NB _).comp (projectFirst _ _)) ((Ly.labIdx r' x iN (codeN a), mat a), ((t, (e, ω)), x))
  simp only [projectSecond_run, Program.comp_run, projectFirst_run] at hi
  simp [plusC3FrontPieceP, hi]

theorem plusC3RowsP_bend (t : ℕ) (e : DiscEntry 𝐏) (ω : 𝐎) (x : Input D) (h : e.1 = 3) :
    (plusC3RowsP X ep r' frontP).run ((t, (e, ω)), x) = [] := by
  simp [plusC3RowsP, plusC3TagP_run, h]

include he in
/-- **The rows of a pairing**: the disc inside at the same station, at every choice `v < r'`. -/
theorem plusC3RowsP_pair (t : ℕ) (e : DiscEntry 𝐏) (ω : 𝐎) (x : Input D) (h : e.1 = 4) :
    (plusC3RowsP X ep r' frontP).run ((t, (e, ω)), x) =
      List.replicate r' [plusRunIndex X S x (e.2.2.1 ++ [Step.compL]) ω] := by
  have hr : ∀ v : ℕ, (plusC3RowP X ep (projectSecond NB 𝐞𝐈𝐧) [Step.compL] ((plusC3StP X).comp (projectSecond _ _))).run
      (v, ((t, (e, ω)), x)) = plusRunIndex X S x (e.2.2.1 ++ [Step.compL]) ω := by
    intro v
    rw [plusC3RowP_run ep S _ _ _ _ (he x)]
    rfl
  simp only [plusC3RowsP, ifProgram_run, isNatProgram_run, plusC3TagP_run, h, decide_true, ite_true,
    mapWithProgram_run, constant_run, singleProgram_run, hr]
  rw [List.map_const', List.length_range]

include he in
/-- **The rows of a bend into the front**: the disc inside at `ω''(a)` at the place of the name `a`. -/
theorem plusC3RowsP_front {Nm : Type} [Fintype Nm] (t : ℕ) (e : DiscEntry 𝐏) (ω : 𝐎) (x : Input D) (h : e.1 = 5)
    (lab : Nm → ℕ) (mat : Nm → 𝐎)
    (hf : frontP.run ((t, (e, ω)), x) = (Finset.univ : Finset Nm).toList.map fun a => (lab a, mat a)) :
    (plusC3RowsP X ep r' frontP).run ((t, (e, ω)), x) =
      (Finset.univ : Finset Nm).toList.map fun a => [plusRunIndex X S x (e.2.2.1 ++ [Step.compR, Step.tens_l]) (mat a)] := by
  have h4 : (isNatProgram (plusC3TagP X) 4).run ((t, (e, ω)), x) = false := by simp [plusC3TagP_run, h]
  have h5 : (isNatProgram (plusC3TagP X) 5).run ((t, (e, ω)), x) = true := by simp [plusC3TagP_run, h]
  rw [plusC3RowsP, ifProgram_run, h4, ifProgram_run, h5]
  simp only [Bool.false_eq_true, ite_false, ite_true, mapWithProgram_run, hf, List.map_map]
  refine List.map_congr_left fun a _ => ?_
  simp only [Function.comp_apply, singleProgram_run, List.cons.injEq, and_true]
  rw [plusC3RowP_run ep S _ _ _ _ (he x)]
  rfl

/-- **The stations do not change along the step `compL`**: the step into the left factor of a composite lifts by
nothing. -/
theorem plusRunStations_compL (x : Input D) (d d' : 𝐃𝐱) (p : List Step) :
    plusRunStations X S x d (p ++ [Step.compL]) = plusRunStations X S x d' p := by
  unfold plusRunStations plusStations
  rw [pathOffset_append]
  have h1 : plusRunStepLift X S x (p ++ [Step.compL]) = 1 := by
    unfold plusRunStepLift
    rcases (S.pieces.run x).outcome with _ | ⟨r, root⟩
    · rfl
    · simp [termStepLift]
  rw [h1, one_mul]

/-- **The disc inside a pairing that is not capped is an earlier key**: at the key `t` of the list, a pairing at its
position and station, the disc it pairs at the position followed by `compL` and the same station is in the list
before it. -/
theorem plusC3_pair_inner_lt (x : Input D) {t : ℕ} (ht : t < (plusRunList X S x).length) {d : 𝐃𝐱}
    {L Y R : List Letter} {pp : SymPlGH.Paper.Section14Composite.Piece 𝐏}
    (hk : ((plusRunList X S x)[t]).1 = .pairing d L Y R pp) (hl : plusRunLeaf X (.pairing d L Y R pp) = false) :
    plusRunIndex X S x (((plusRunList X S x)[t]).2.1 ++ [Step.compL]) ((plusRunList X S x)[t]).2.2 < t := by
  refine plusRunIndex_child_lt X S ht (d := d) (by simp) ?_
  have hm : (plusRunList X S x)[t] ∈ plusDiscList (plusRunDisc X S x) (plusRunLeaf X) (plusRunStations X S x) :=
    List.getElem_mem ht
  rw [mem_plusDiscList] at hm
  show (d, _, _) ∈ plusDiscList (plusRunDisc X S x) (plusRunLeaf X) (plusRunStations X S x)
  rw [mem_plusDiscList, plusRunStations_compL S x d _ _]
  refine ⟨discPrunedFamily_pairing_inner _ _ ?_ hl, hm.2⟩
  rw [← hk]
  exact hm.1

/-- **The disc of a bend into the front is an earlier key**: at the key `t` of the list, a bend into the front, the
disc inside at the position followed by `compR`, `tens_l` and a station of it is in the list before it. -/
theorem plusC3_front_inner_lt (x : Input D) {t : ℕ} (ht : t < (plusRunList X S x).length) {d : 𝐃𝐱}
    {q xs : List Letter} (hk : ((plusRunList X S x)[t]).1 = .bendFront q d xs) {ω' : 𝐎}
    (hst : ω' ∈ plusRunStations X S x d (((plusRunList X S x)[t]).2.1 ++ [Step.compR, Step.tens_l])) :
    plusRunIndex X S x (((plusRunList X S x)[t]).2.1 ++ [Step.compR, Step.tens_l]) ω' < t := by
  refine plusRunIndex_child_lt X S ht (d := d) (by simp) ?_
  have hm : (plusRunList X S x)[t] ∈ plusDiscList (plusRunDisc X S x) (plusRunLeaf X) (plusRunStations X S x) :=
    List.getElem_mem ht
  rw [mem_plusDiscList] at hm
  show (d, _, _) ∈ plusDiscList (plusRunDisc X S x) (plusRunLeaf X) (plusRunStations X S x)
  rw [mem_plusDiscList]
  refine ⟨discPrunedFamily_bendFront_inner (q := q) (x := xs) _ _ ?_, hst⟩
  rw [← hk]
  exact hm.1

end Layout

end SymPlGH.Paper.Section14Record
