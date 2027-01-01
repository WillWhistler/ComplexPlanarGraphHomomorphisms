module

public import SymPlGH.Paper.Section14PlusC3Programs
public import SymPlGH.Paper.Section14PlusDiscRunRoots

/-!
# The programs of the entries of Rule 3 of the fold at any root and at the root with seams (proof of Lemma 14.36)

The facts of the programs of the entries of Rule 3 (Lemma 14.52) hold for the list of the disc segment of the fold at any
root `dsc`, with any wrap keys `wk` (the lemmas with the suffix `G`), and so at the disc with seams of the root and its
wrap keys (the lemmas with a prime): the pieces and the rows of a pairing and of a bend into the front name the rows of
the list at the root with seams, and the disc inside a pairing that is not capped and the disc of a bend into the front
are earlier keys of that list.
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

variable (ep : Program (Input D) (List (DiscEntry 𝐏 × (𝐎))) (InputBits D)
    (listBitEncoding (prodBitEncoding (discEntryBits _) (finTypeBits _))))
  (baseP : Program (Input D) ℕ (InputBits D) NB) (r' : ℕ)
  (frontP : Program 𝐈𝐧 (List (ℕ × (𝐎))) 𝐞𝐈𝐧 (listBitEncoding (prodBitEncoding NB (finTypeBits _))))

variable {X} in
theorem plusC3RowP_runG (S : Section14Concrete X Cp) (dsc : Input D → 𝐃𝐱)
    (wk : Input D → List (List Step × WrapKey)) {J : Type} {eJ : BitEncoding J} (inP : Program J 𝐈𝐧 eJ 𝐞𝐈𝐧)
    (q : List Step) (op : Program J (𝐎) eJ (finTypeBits _)) (y : J)
    (he : ep.run (inP.run y).2 = (plusRunListG X S dsc (inP.run y).2).map (plusRunEntryG X wk (inP.run y).2)) :
    (plusC3RowP X ep inP q op).run y =
      plusRunIndexG X S dsc (inP.run y).2 ((inP.run y).1.2.1.2.2.1 ++ q) (op.run y) := by
  rw [plusC3RowP, plusRunIndexG_run X S dsc wk _ _ _ y (inP.run y).2 (by simpa using he)]
  simp only [appP_run, Program.comp_run, constant_run]
  rfl

section LayoutG

variable {X} (S : Section14Concrete X Cp) (dsc : Input D → 𝐃𝐱) (wk : Input D → List (List Step × WrapKey))
  (Ly : PlusFoldLayout (Input D)) (hdir : Ly.nDir = r')
  (hbase : ∀ x, baseP.run x = Ly.discBase r' x)
  (he : ∀ x, ep.run x = (plusRunListG X S dsc x).map (plusRunEntryG X wk x))

include hdir hbase he in
theorem plusC3IdxP_runG {J : Type} {eJ : BitEncoding J} (inP : Program J 𝐈𝐧 eJ 𝐞𝐈𝐧) (q : List Step)
    (op : Program J (𝐎) eJ (finTypeBits _)) (y : J) :
    (plusC3IdxP X ep baseP r' inP q op).run y =
      Ly.discIdx r' (inP.run y).2 (plusRunIndexG X S dsc (inP.run y).2 ((inP.run y).1.2.1.2.2.1 ++ q) (op.run y)) := by
  rw [plusC3IdxP, natAddP_run, natMulP_run, plusC3RowP_runG ep S dsc wk inP q op y (he _)]
  simp [PlusFoldLayout.discIdx, hdir, hbase]

include hdir hbase he in
/-- **The pieces of a pairing** name the set `R` of the disc inside at the same station. -/
theorem plusC3PiecesP_pairG (t : ℕ) (e : DiscEntry 𝐏) (ω : 𝐎) (x : Input D) (h : e.1 = 4) :
    (plusC3PiecesP X ep baseP r' frontP).run ((t, (e, ω)), x) =
      some (plusC3PairPieces Ly (r := r') x (plusRunIndexG X S dsc x (e.2.2.1 ++ [Step.compL]) ω)) := by
  have hi := plusC3IdxP_runG ep baseP r' S dsc wk Ly hdir hbase he (Program.identity _) [Step.compL] (plusC3StP X)
    ((t, (e, ω)), x)
  simp only [Program.identity_run, plusC3StP_run] at hi
  simp [plusC3PiecesP, plusC3TagP_run, h, plusC3PairPieces, hi]

include hdir hbase he in
/-- **The pieces of a bend into the front** are those of `plusC3FrontPieces` when the program of the names prints, for
every name `a` in the order of the names, the index of `{name = a}` (the label key number `iN` at the code
`codeN a`) and the station `mat a`. -/
theorem plusC3PiecesP_frontG {Nm : Type} [Fintype Nm] (t : ℕ) (e : DiscEntry 𝐏) (ω : 𝐎) (x : Input D) (h : e.1 = 5)
    (iN : ℕ) (codeN : Nm → Fin r') (mat : Nm → 𝐎)
    (hf : frontP.run ((t, (e, ω)), x) =
      (Finset.univ : Finset Nm).toList.map fun a => (Ly.labIdx r' x iN (codeN a), mat a)) :
    (plusC3PiecesP X ep baseP r' frontP).run ((t, (e, ω)), x) =
      some (plusC3FrontPieces Ly x iN codeN fun a => plusRunIndexG X S dsc x (e.2.2.1 ++ [Step.compR, Step.tens_l]) (mat a)) := by
  have h3 : (isNatProgram (plusC3TagP X) 3).run ((t, (e, ω)), x) = false := by simp [plusC3TagP_run, h]
  have h4 : (isNatProgram (plusC3TagP X) 4).run ((t, (e, ω)), x) = false := by simp [plusC3TagP_run, h]
  have h5 : (isNatProgram (plusC3TagP X) 5).run ((t, (e, ω)), x) = true := by simp [plusC3TagP_run, h]
  rw [plusC3PiecesP, ifProgram_run, h3, ifProgram_run, h4, ifProgram_run, h5]
  simp only [Bool.false_eq_true, ite_false, ite_true, Program.comp_run, optionSome_run, mapWithProgram_run, hf,
    List.map_map, plusC3FrontPieces, rule3BendFrontPieces, unionPieces, decide_true, List.filter_true,
    Option.some.injEq]
  refine List.map_congr_left fun a _ => ?_
  have hi := plusC3IdxP_runG ep baseP r' S dsc wk Ly hdir hbase he (projectSecond (prodBitEncoding NB (finTypeBits _)) _)
    [Step.compR, Step.tens_l] ((projectSecond NB _).comp (projectFirst _ _)) ((Ly.labIdx r' x iN (codeN a), mat a), ((t, (e, ω)), x))
  simp only [projectSecond_run, Program.comp_run, projectFirst_run] at hi
  simp [plusC3FrontPieceP, hi]

include he in
/-- **The rows of a pairing**: the disc inside at the same station, at every choice `v < r'`. -/
theorem plusC3RowsP_pairG (t : ℕ) (e : DiscEntry 𝐏) (ω : 𝐎) (x : Input D) (h : e.1 = 4) :
    (plusC3RowsP X ep r' frontP).run ((t, (e, ω)), x) =
      List.replicate r' [plusRunIndexG X S dsc x (e.2.2.1 ++ [Step.compL]) ω] := by
  have hr : ∀ v : ℕ, (plusC3RowP X ep (projectSecond NB 𝐞𝐈𝐧) [Step.compL] ((plusC3StP X).comp (projectSecond _ _))).run
      (v, ((t, (e, ω)), x)) = plusRunIndexG X S dsc x (e.2.2.1 ++ [Step.compL]) ω := by
    intro v
    rw [plusC3RowP_runG ep S dsc wk _ _ _ _ (he x)]
    rfl
  simp only [plusC3RowsP, ifProgram_run, isNatProgram_run, plusC3TagP_run, h, decide_true, ite_true,
    mapWithProgram_run, constant_run, singleProgram_run, hr]
  rw [List.map_const', List.length_range]

include he in
/-- **The rows of a bend into the front**: the disc inside at `ω''(a)` at the place of the name `a`. -/
theorem plusC3RowsP_frontG {Nm : Type} [Fintype Nm] (t : ℕ) (e : DiscEntry 𝐏) (ω : 𝐎) (x : Input D) (h : e.1 = 5)
    (lab : Nm → ℕ) (mat : Nm → 𝐎)
    (hf : frontP.run ((t, (e, ω)), x) = (Finset.univ : Finset Nm).toList.map fun a => (lab a, mat a)) :
    (plusC3RowsP X ep r' frontP).run ((t, (e, ω)), x) =
      (Finset.univ : Finset Nm).toList.map fun a => [plusRunIndexG X S dsc x (e.2.2.1 ++ [Step.compR, Step.tens_l]) (mat a)] := by
  have h4 : (isNatProgram (plusC3TagP X) 4).run ((t, (e, ω)), x) = false := by simp [plusC3TagP_run, h]
  have h5 : (isNatProgram (plusC3TagP X) 5).run ((t, (e, ω)), x) = true := by simp [plusC3TagP_run, h]
  rw [plusC3RowsP, ifProgram_run, h4, ifProgram_run, h5]
  simp only [Bool.false_eq_true, ite_false, ite_true, mapWithProgram_run, hf, List.map_map]
  refine List.map_congr_left fun a _ => ?_
  simp only [Function.comp_apply, singleProgram_run, List.cons.injEq, and_true]
  rw [plusC3RowP_runG ep S dsc wk _ _ _ _ (he x)]
  rfl

/-- **The disc inside a pairing that is not capped is an earlier key**: at the key `t` of the list, a pairing at its
position and station, the disc it pairs at the position followed by `compL` and the same station is in the list
before it. -/
theorem plusC3_pair_inner_ltG (x : Input D) {t : ℕ} (ht : t < (plusRunListG X S dsc x).length) {d : 𝐃𝐱}
    {L Y R : List Letter} {pp : SymPlGH.Paper.Section14Composite.Piece 𝐏}
    (hk : ((plusRunListG X S dsc x)[t]).1 = .pairing d L Y R pp) (hl : plusRunLeaf X (.pairing d L Y R pp) = false) :
    plusRunIndexG X S dsc x (((plusRunListG X S dsc x)[t]).2.1 ++ [Step.compL]) ((plusRunListG X S dsc x)[t]).2.2 < t := by
  refine plusRunIndexG_child_lt X S dsc ht (d := d) (by simp) ?_
  have hm : (plusRunListG X S dsc x)[t] ∈ plusDiscList (dsc x) (plusRunLeaf X) (plusRunStationsG X S dsc x) :=
    List.getElem_mem ht
  rw [mem_plusDiscList] at hm
  show (d, _, _) ∈ plusDiscList (dsc x) (plusRunLeaf X) (plusRunStationsG X S dsc x)
  rw [mem_plusDiscList, plusRunStationsG_compL X S dsc x d _ _]
  refine ⟨discPrunedFamily_pairing_inner _ _ ?_ hl, hm.2⟩
  rw [← hk]
  exact hm.1

/-- **The disc of a bend into the front is an earlier key**: at the key `t` of the list, a bend into the front, the
disc inside at the position followed by `compR`, `tens_l` and a station of it is in the list before it. -/
theorem plusC3_front_inner_ltG (x : Input D) {t : ℕ} (ht : t < (plusRunListG X S dsc x).length) {d : 𝐃𝐱}
    {q xs : List Letter} (hk : ((plusRunListG X S dsc x)[t]).1 = .bendFront q d xs) {ω' : 𝐎}
    (hst : ω' ∈ plusRunStationsG X S dsc x d (((plusRunListG X S dsc x)[t]).2.1 ++ [Step.compR, Step.tens_l])) :
    plusRunIndexG X S dsc x (((plusRunListG X S dsc x)[t]).2.1 ++ [Step.compR, Step.tens_l]) ω' < t := by
  refine plusRunIndexG_child_lt X S dsc ht (d := d) (by simp) ?_
  have hm : (plusRunListG X S dsc x)[t] ∈ plusDiscList (dsc x) (plusRunLeaf X) (plusRunStationsG X S dsc x) :=
    List.getElem_mem ht
  rw [mem_plusDiscList] at hm
  show (d, _, _) ∈ plusDiscList (dsc x) (plusRunLeaf X) (plusRunStationsG X S dsc x)
  rw [mem_plusDiscList]
  refine ⟨discPrunedFamily_bendFront_inner (q := q) (x := xs) _ _ ?_, hst⟩
  rw [← hk]
  exact hm.1


end LayoutG

/-! The facts at the root with seams. -/

variable {X} in
/-- The row lookup of an entry of Rule 3 in the list at the root with seams. -/
theorem plusC3RowP_run' (S : Section14Concrete X Cp) (cands : Bool → List Letter) {J : Type} {eJ : BitEncoding J}
    (inP : Program J 𝐈𝐧 eJ 𝐞𝐈𝐧) (q : List Step) (op : Program J (𝐎) eJ (finTypeBits _)) (y : J)
    (he : ep.run (inP.run y).2 =
      (plusRunList' X S cands (inP.run y).2).map (plusRunEntry' X S cands (inP.run y).2)) :
    (plusC3RowP X ep inP q op).run y =
      plusRunIndex' X S cands (inP.run y).2 ((inP.run y).1.2.1.2.2.1 ++ q) (op.run y) :=
  plusC3RowP_runG ep S (plusRunDisc' X S cands) (plusRunWrapKeys' X S cands) inP q op y he

section LayoutSeam

variable {X} (S : Section14Concrete X Cp) (cands : Bool → List Letter) (Ly : PlusFoldLayout (Input D))
  (hdir : Ly.nDir = r') (hbase : ∀ x, baseP.run x = Ly.discBase r' x)
  (he : ∀ x, ep.run x = (plusRunList' X S cands x).map (plusRunEntry' X S cands x))

include hdir hbase he in
/-- The index of the set `R` of a key of the list at the root with seams. -/
theorem plusC3IdxP_run' {J : Type} {eJ : BitEncoding J} (inP : Program J 𝐈𝐧 eJ 𝐞𝐈𝐧) (q : List Step)
    (op : Program J (𝐎) eJ (finTypeBits _)) (y : J) :
    (plusC3IdxP X ep baseP r' inP q op).run y =
      Ly.discIdx r' (inP.run y).2
        (plusRunIndex' X S cands (inP.run y).2 ((inP.run y).1.2.1.2.2.1 ++ q) (op.run y)) :=
  plusC3IdxP_runG ep baseP r' S (plusRunDisc' X S cands) (plusRunWrapKeys' X S cands) Ly hdir hbase he inP q op y

include hdir hbase he in
/-- **The pieces of a pairing** at the root with seams name the set `R` of the disc inside at the same station. -/
theorem plusC3PiecesP_pair' (t : ℕ) (e : DiscEntry 𝐏) (ω : 𝐎) (x : Input D) (h : e.1 = 4) :
    (plusC3PiecesP X ep baseP r' frontP).run ((t, (e, ω)), x) =
      some (plusC3PairPieces Ly (r := r') x (plusRunIndex' X S cands x (e.2.2.1 ++ [Step.compL]) ω)) :=
  plusC3PiecesP_pairG ep baseP r' frontP S (plusRunDisc' X S cands) (plusRunWrapKeys' X S cands) Ly hdir hbase he
    t e ω x h

include hdir hbase he in
/-- **The pieces of a bend into the front** at the root with seams. -/
theorem plusC3PiecesP_front' {Nm : Type} [Fintype Nm] (t : ℕ) (e : DiscEntry 𝐏) (ω : 𝐎) (x : Input D)
    (h : e.1 = 5) (iN : ℕ) (codeN : Nm → Fin r') (mat : Nm → 𝐎)
    (hf : frontP.run ((t, (e, ω)), x) =
      (Finset.univ : Finset Nm).toList.map fun a => (Ly.labIdx r' x iN (codeN a), mat a)) :
    (plusC3PiecesP X ep baseP r' frontP).run ((t, (e, ω)), x) =
      some (plusC3FrontPieces Ly x iN codeN fun a =>
        plusRunIndex' X S cands x (e.2.2.1 ++ [Step.compR, Step.tens_l]) (mat a)) :=
  plusC3PiecesP_frontG ep baseP r' frontP S (plusRunDisc' X S cands) (plusRunWrapKeys' X S cands) Ly hdir hbase he
    t e ω x h iN codeN mat hf

include he in
/-- **The rows of a pairing** at the root with seams: the disc inside at the same station, at every choice `v < r'`. -/
theorem plusC3RowsP_pair' (t : ℕ) (e : DiscEntry 𝐏) (ω : 𝐎) (x : Input D) (h : e.1 = 4) :
    (plusC3RowsP X ep r' frontP).run ((t, (e, ω)), x) =
      List.replicate r' [plusRunIndex' X S cands x (e.2.2.1 ++ [Step.compL]) ω] :=
  plusC3RowsP_pairG ep r' frontP S (plusRunDisc' X S cands) (plusRunWrapKeys' X S cands) he t e ω x h

include he in
/-- **The rows of a bend into the front** at the root with seams: the disc inside at `ω''(a)` at the place of the
name `a`. -/
theorem plusC3RowsP_front' {Nm : Type} [Fintype Nm] (t : ℕ) (e : DiscEntry 𝐏) (ω : 𝐎) (x : Input D)
    (h : e.1 = 5) (lab : Nm → ℕ) (mat : Nm → 𝐎)
    (hf : frontP.run ((t, (e, ω)), x) = (Finset.univ : Finset Nm).toList.map fun a => (lab a, mat a)) :
    (plusC3RowsP X ep r' frontP).run ((t, (e, ω)), x) =
      (Finset.univ : Finset Nm).toList.map fun a =>
        [plusRunIndex' X S cands x (e.2.2.1 ++ [Step.compR, Step.tens_l]) (mat a)] :=
  plusC3RowsP_frontG ep r' frontP S (plusRunDisc' X S cands) (plusRunWrapKeys' X S cands) he t e ω x h lab mat hf

/-- **The stations at the root with seams do not change along the step `compL`.** -/
theorem plusRunStations'_compL (x : Input D) (d d' : 𝐃𝐱) (p : List Step) :
    plusRunStations' X S cands x d (p ++ [Step.compL]) = plusRunStations' X S cands x d' p :=
  plusRunStationsG_compL X S (plusRunDisc' X S cands) x d d' p

/-- **The disc inside a pairing that is not capped is an earlier key** of the list at the root with seams. -/
theorem plusC3_pair_inner_lt' (x : Input D) {t : ℕ} (ht : t < (plusRunList' X S cands x).length) {d : 𝐃𝐱}
    {L Y R : List Letter} {pp : SymPlGH.Paper.Section14Composite.Piece 𝐏}
    (hk : ((plusRunList' X S cands x)[t]).1 = .pairing d L Y R pp)
    (hl : plusRunLeaf X (.pairing d L Y R pp) = false) :
    plusRunIndex' X S cands x (((plusRunList' X S cands x)[t]).2.1 ++ [Step.compL])
      ((plusRunList' X S cands x)[t]).2.2 < t :=
  plusC3_pair_inner_ltG S (plusRunDisc' X S cands) x ht hk hl

/-- **The disc of a bend into the front is an earlier key** of the list at the root with seams. -/
theorem plusC3_front_inner_lt' (x : Input D) {t : ℕ} (ht : t < (plusRunList' X S cands x).length) {d : 𝐃𝐱}
    {q xs : List Letter} (hk : ((plusRunList' X S cands x)[t]).1 = .bendFront q d xs) {ω' : 𝐎}
    (hst : ω' ∈ plusRunStations' X S cands x d (((plusRunList' X S cands x)[t]).2.1 ++ [Step.compR, Step.tens_l])) :
    plusRunIndex' X S cands x (((plusRunList' X S cands x)[t]).2.1 ++ [Step.compR, Step.tens_l]) ω' < t :=
  plusC3_front_inner_ltG S (plusRunDisc' X S cands) x ht hk hst

end LayoutSeam

end SymPlGH.Paper.Section14Record
