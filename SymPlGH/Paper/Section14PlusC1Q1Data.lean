module

public import SymPlGH.Paper.Section14PlusC1Q1Root
public import SymPlGH.Paper.Section14PlusC1KeyP

/-!
# The hidden readers, the keys of the hidden turns and the colour mask of an entry of Rule 1, as programs (proof of
Lemma 14.36)

From the turns of the written-out local tensor (`c1LocTurnsP`: coordinate and carrier of every turn) and a test of the
colour bit of a carrier, the local coordinates of the hidden readers kept (`c1HidLP`, the turns off the colour), the
keys of the hidden turns in the same order (`c1Q1LP`), and the colour mask on the coordinates of the local tensor
(`c1QsL`, `c1QsLP`) are programs; so are the numbers of the key with names read by the decoder (`c1NAP`, `c1P0P`,
`c1P1P`, `c1NNP`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section14Record

open SymPlGH SymPlGH.Core SymPlGH.Record.Direct SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Odd.Record SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle SymPlGH.NativeOwner
  SymPlGH.Paper.Decorations SymPlGH.Paper.WireSystemRoute SymPlGH.Paper.Section14RecordKit SymPlGH.Paper.MovingNames
open SymPlGH.Paper.Section14Composite SymPlGH.Paper.StepsDiscs
open SymPlGH.Complexity SymPlGH.Complexity.Structured
open SymPlGH.Record.Direct.CompileProg (NB BB ifProgram ifProgram_run)
open SymPlGH.Record.Direct.CoreProg (entProgram entProgram_run natProgram natProgram_run mapWithProgram
  mapWithProgram_run flatMapWithProgram flatMapWithProgram_run enumProgram enumProgram_run lengthProgram
  lengthProgram_run idxOfProgram idxOfProgram_run filterWithProgram filterWithProgram_run inProgram inProgram_run)
open SymPlGH.Evaluation.Odd.Record.EvenProg (ltP ltP_run addP addP_run notP notP_run isNatProgram isNatProgram_run)

/-! ## The colour mask -/

/-- **The colour mask on the first `len` local coordinates**: at a coordinate, whether it is the coordinate of a turn
whose carrier has the colour bit. -/
def c1QsL (col : ℕ × ℕ → Bool) (LT : List (ℕ × (ℕ × ℕ))) (len : ℕ) : List Bool :=
  (List.range len).map fun k => decide (k ∈ (LT.filter fun e => col e.2).map Prod.fst)

theorem c1QsL_getD (col : ℕ × ℕ → Bool) (LT : List (ℕ × (ℕ × ℕ))) {len j : ℕ} (hj : j < len) :
    (c1QsL col LT len).getD j false = decide (∃ e ∈ LT, e.1 = j ∧ col e.2 = true) := by
  unfold c1QsL
  rw [List.getD_eq_getElem _ _ (by simpa using hj), List.getElem_map, List.getElem_range]
  apply decide_eq_decide.mpr
  rw [List.mem_map]
  simp only [List.mem_filter]
  constructor
  · rintro ⟨e, ⟨he, hc⟩, rfl⟩; exact ⟨e, he, rfl, hc⟩
  · rintro ⟨e, he, rfl, hc⟩; exact ⟨e, ⟨he, hc⟩, rfl⟩

section Program

variable {I : Type} {eI : BitEncoding I} (LTP : Program I (List (ℕ × (ℕ × ℕ))) eI (listBitEncoding c1TurnB))
  (colP : Program ((ℕ × ℕ) × I) Bool (prodBitEncoding (prodBitEncoding NB NB) eI) BB)

/-- The carrier of a turn with the input, for a program on the turns. -/
abbrev c1CarIn : Program ((ℕ × (ℕ × ℕ)) × I) ((ℕ × ℕ) × I) (prodBitEncoding c1TurnB eI)
    (prodBitEncoding (prodBitEncoding NB NB) eI) :=
  ((projectSecond NB (prodBitEncoding NB NB)).comp (projectFirst c1TurnB eI)).fanout (projectSecond c1TurnB eI)

/-- The turns off the colour, as a program. -/
def c1OffColP : Program I (List (ℕ × (ℕ × ℕ))) eI (listBitEncoding c1TurnB) :=
  filterWithProgram LTP (notP (colP.comp c1CarIn))

theorem c1OffColP_run (y : I) :
    (c1OffColP LTP colP).run y = c1OffCol (fun z => colP.run (z, y)) (LTP.run y) := by
  simp [c1OffColP, c1OffCol, filterWithProgram_run, notP_run, Program.comp_run, c1CarIn]

/-- **The local coordinates of the hidden readers kept**, as a program. -/
def c1HidLP : Program I (List ℕ) eI (listBitEncoding NB) :=
  mapWithProgram (c1OffColP LTP colP) ((projectFirst NB (prodBitEncoding NB NB)).comp (entProgram c1TurnB))

theorem c1HidLP_run (y : I) :
    (c1HidLP LTP colP).run y = c1HidL (fun z => colP.run (z, y)) (LTP.run y) := by
  simp only [c1HidLP, mapWithProgram_run, c1OffColP_run, c1HidL, Program.comp_run, entProgram_run, projectFirst_run]

variable {Q : Type} {eQ : BitEncoding Q} (keyP : Program ((ℕ × ℕ) × I) Q (prodBitEncoding (prodBitEncoding NB NB) eI) eQ)

/-- **The keys of the hidden turns**, as a program, in the order of the hidden readers kept. -/
def c1Q1LP : Program I (List Q) eI (listBitEncoding eQ) :=
  mapWithProgram (c1OffColP LTP colP) (keyP.comp c1CarIn)

theorem c1Q1LP_run (y : I) :
    (c1Q1LP LTP colP keyP).run y = c1Q1L (fun z => colP.run (z, y)) (fun z => keyP.run (z, y)) (LTP.run y) := by
  simp only [c1Q1LP, mapWithProgram_run, c1OffColP_run, c1Q1L, Program.comp_run, c1CarIn, Program.fanout_run,
    projectFirst_run, projectSecond_run]

/-- The coordinates of the colour turns, as a program. -/
def c1ColCoordsP : Program I (List ℕ) eI (listBitEncoding NB) :=
  mapWithProgram (filterWithProgram LTP (colP.comp c1CarIn))
    ((projectFirst NB (prodBitEncoding NB NB)).comp (entProgram c1TurnB))

variable (lenP : Program I (List ℕ) eI (listBitEncoding NB))

/-- **The colour mask on the local coordinates**, as a program, on a list printed by `lenP` of the length of the
local tensor. -/
def c1QsLP : Program I (List Bool) eI (listBitEncoding BB) :=
  mapWithProgram (enumProgram lenP)
    (ltP (idxOfProgram ((projectFirst NB NB).comp (entProgram _))
      (inProgram (c1ColCoordsP LTP colP))) (lengthProgram (inProgram (c1ColCoordsP LTP colP))))

theorem c1ColCoordsP_run (y : I) :
    (c1ColCoordsP LTP colP).run y = ((LTP.run y).filter fun e => colP.run (e.2, y)).map Prod.fst := by
  simp only [c1ColCoordsP, mapWithProgram_run, filterWithProgram_run, Program.comp_run, c1CarIn, Program.fanout_run,
    projectFirst_run, projectSecond_run, entProgram_run]

theorem c1QsLP_run (y : I) :
    (c1QsLP LTP colP lenP).run y = c1QsL (fun z => colP.run (z, y)) (LTP.run y) (lenP.run y).length := by
  simp only [c1QsLP, mapWithProgram_run, enumProgram_run, ltP_run, idxOfProgram_run, lengthProgram_run,
    inProgram_run, Program.comp_run, projectFirst_run, entProgram_run, c1ColCoordsP_run, c1QsL]
  apply List.ext_getElem (by simp)
  intro k h1 h2
  simp only [List.getElem_map, List.getElem_mapIdx, List.getElem_range]
  exact decide_eq_decide.mpr List.idxOf_lt_length_iff

end Program

/-! ## A list of the length of the local tensor -/

section ArList

variable {I : Type} {eI : BitEncoding I} (annP : Program I (List (CToken × ℕ)) eI (listBitEncoding ecEntB))
  (lensP : Program I (List ℕ) eI (listBitEncoding NB)) (N : ℕ)

/-- The list of the labels of the annotated tokens, a token of weight at most `12 N + 8` contributing its weight. -/
def c1ArListB (lens : List ℕ) (ann : List (CToken × ℕ)) : List ℕ :=
  ann.flatMap fun e => (List.range (12 * N + 8)).filter fun k => decide (k < ecW (coLW lens) e.1)

theorem c1ArListB_length (lens : List ℕ) (ann : List (CToken × ℕ))
    (hb : ∀ e ∈ ann, ecW (coLW lens) e.1 ≤ 12 * N + 8) :
    (c1ArListB N lens ann).length = ecArT (coLW lens) (ann.map Prod.fst) := by
  unfold c1ArListB ecArT
  induction ann with
  | nil => rfl
  | cons e ann ih =>
    simp only [List.flatMap_cons, List.length_append, List.map_cons, List.sum_cons]
    rw [c1_range_filter (hb e List.mem_cons_self), List.length_range,
      ih fun e' he' => hb e' (List.mem_cons_of_mem _ he')]

/-- The list of the labels of the annotated tokens, as a program. -/
def c1ArListP : Program I (List ℕ) eI (listBitEncoding NB) :=
  flatMapWithProgram annP (filterWithProgram (constant _ (listBitEncoding NB) (List.range (12 * N + 8)))
    (ltP (entProgram NB) ((ecWP (coLWProgram lensP)).comp
      ((((projectFirst ctokenBits NB).comp (projectFirst ecEntB eI)).comp (projectSecond NB _)).fanout
        ((projectSecond ecEntB eI).comp (projectSecond NB _))))))

theorem c1ArListP_run (y : I) : (c1ArListP annP lensP N).run y = c1ArListB N (lensP.run y) (annP.run y) := by
  simp only [c1ArListP, c1ArListB, flatMapWithProgram_run, filterWithProgram_run, constant_run, ltP_run,
    entProgram_run, Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run, ecWP_run,
    coLWProgram_run]

end ArList

/-! ## The colour mask at an entry of the disc with seams of the root -/

section Root

open SymPlGH.Paper.Section14RecordKit SymPlGH.Paper.WireSystemRoute SymPlGH.Paper.Decorations

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]

  {period' : ℕ} {Cp : FramedCyclicPresentation D period'}
  {W : RouteWireSystem X} (H : Section14ConcreteParts X Cp W)

set_option quotPrecheck false
set_option hygiene false
set_option maxHeartbeats 4800000

local notation "𝐑" => routeTyping X
local notation "𝐞𝐱" => concExtra X
local notation "𝐂" => (concreteCat X : PlusCatalogue (plusDataAt X (routeTyping X) (concExtra X)))
local notation "𝐀" => Section14Composite.Piece (plusDataAt X 𝐑 𝐞𝐱)
local notation "𝐗" => plusX X 𝐑 𝐞𝐱
local notation "𝐒" => (plusRD X 𝐑 𝐞𝐱).signature
local notation "𝐜𝐮" => letterCupOf (R := plusRD X 𝐑 𝐞𝐱) (plusLo X 𝐑 𝐞𝐱)
  ((plusCore X 𝐑 𝐞𝐱).lo_dual_datum (f := rangeSection (routeLetters X).K) (conj := starRingEnd (routeLetters X).K.K))
local notation "𝐖" => runWs X Cp r
local notation "𝐊" => plusKinds 𝐂 r.program
local notation "𝐟𝐥" => flatten 𝐂 r.program
local notation "𝐜" => 𝐟𝐥 (Disc.term 𝐊 tD.Δ)
local notation "𝐖𝐜" => wordCoords 𝐖 𝐗 (plusWp X 𝐑 𝐞𝐱 𝐖) 𝐜
local notation "𝐂𝐪" => plusColourCoords X 𝐑 𝐞𝐱 𝐂 r.program 𝐖 𝐜
local notation "𝐓" => turnLetters 𝐗 𝐖 𝐜𝐮 plusTabTurns 𝐜 0 0
local notation "𝐛" => compressedBase 𝐜 (p ++ [.compL]) 0

local notation "𝐳" => compressedTurnBase (nTurns 𝐗 𝐖 𝐜𝐮) 𝐜 (p ++ [.compL])
local notation "𝐰𝐜𝐋" => wordCoords 𝐖 𝐗 (plusWp X 𝐑 𝐞𝐱 𝐖) (𝐟𝐥 l)
local notation "𝐡𝐜𝐋" => hidCarriers X 𝐑 𝐞𝐱 𝐖 (𝐟𝐥 l) 0


open Classical in
/-- **The colour mask of an entry of Rule 1 is the mask of the colour turns in its window**: at every local coordinate
`j` of the local tensor, the colour mask read off its turns is the colour of the coordinate `j + 1 + offAt E p` of
the text. -/
theorem c1Qs_root {x : Input D} {r : Record} {root : ℕ}
    (h : (H.concrete.pieces.run x).outcome = some (r, root))
    (tD : PlusDiscText X Cp r) (hΔ : tD.IsRoot' (plusSeamCands X) root)
    {u : Word} {l : Term Letter 𝐀} {b : Body Letter 𝐀} {p : List Step}
    (hfam : (Disc.local u (some l) b, p) ∈ tD.Δ.family)
    {a b' : List (Fin (plusRD X 𝐑 𝐞𝐱).letters)} {el : Expr 𝐒 a b'} {qs : List ℕ}
    (hl : CExpr.expandVars 𝐗 𝐖 (𝐟𝐥 l) = some (⟨a, b', el⟩, qs)) {j : ℕ} (hj : j < Expr.arity el) :
    (c1QsL (colAt 𝐂 r.program (leavesFrom (𝐟𝐥 l) 0)) ((𝐰𝐜𝐋).zip 𝐡𝐜𝐋) (Expr.arity el)).getD j false =
      𝐂𝐪 (j + 1 + offAt tD.E p) := by
  obtain ⟨hfwd, hback, hcol⟩ := c1HidWin_root X H h tD hΔ hfam hl
  rw [c1QsL_getD _ _ hj]
  unfold plusColourCoords
  apply decide_eq_decide.mpr
  have he : CExpr.expandVars 𝐗 𝐖 𝐜 = some (⟨[], [], tD.E⟩, tD.ps) := tD.hE
  constructor
  · rintro ⟨e, he', rfl, hc⟩
    obtain ⟨i, hi, hie⟩ := List.mem_iff_getElem.mp he'
    have hi1 : i < (𝐰𝐜𝐋).length := by simp at hi; omega
    obtain ⟨y, z, hy, hz, hw, ht⟩ := hfwd i hi1
    have hiz : e = (y, z) := by
      rw [← hie]; simp only [List.getElem_zip]
      rw [List.getElem?_eq_some_iff] at hy hz
      obtain ⟨_, hy⟩ := hy; obtain ⟨_, hz⟩ := hz
      rw [hy, hz]
    subst hiz
    refine ⟨(compressedBase 𝐜 (p ++ [Step.compL]) 0 + z.1, z.2), 𝐳 + i, ht, ?_, hw⟩
    show colAt 𝐂 r.program (leavesFrom 𝐜 0) _ = true
    rw [hcol z (List.mem_of_getElem? hz)]
    exact hc
  · rintro ⟨x₁, m, hxm, hx₁, hm⟩
    obtain ⟨i, y, hy, hjy, hmi⟩ := hback m _ hm (by omega) (by omega)
    have hi1 : i < (𝐰𝐜𝐋).length := (List.getElem?_eq_some_iff.mp hy).1
    obtain ⟨y', z, hy', hz, -, ht⟩ := hfwd i hi1
    rw [hy] at hy'
    obtain rfl := Option.some.inj hy'
    have hcar := (turnLetters_carriers (X := X) (R := 𝐑) (ex := 𝐞𝐱) (ws := 𝐖) 𝐜 0 0 he).1
    rw [hcar] at hxm ht
    rw [hmi] at hxm
    have hx := cupPos_carrier_unique ht hxm
    subst hx
    refine ⟨(y, z), List.mem_iff_getElem?.mpr ⟨i, by rw [List.getElem?_zip_eq_some]; exact ⟨hy, hz⟩⟩, by omega, ?_⟩
    rw [← hcol z (List.mem_of_getElem? hz)]
    exact hx₁

end Root

end SymPlGH.Paper.Section14Record
