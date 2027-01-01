module

public import SymPlGH.Paper.Section14PlusWrapKindDispatch
public import SymPlGH.Paper.Section14PlusWrapFoldCrossP
public import SymPlGH.Paper.Section14PlusWrapFoldCrossLayout
public import SymPlGH.Paper.Section14PlusWrapChooseSizes
public import SymPlGH.Complexity.Structured.FramedListEqual

/-!
# Lemma 14.36 at the table of `D⁺`: the choices at the crossing wraps

The premise `hW` of the wraps in Lemma 14.36 asks, at an entry of a wrap and a tuple with a nonzero value, for the choice
`(H, f)` printed by the fold, the table of the shape of the wraps and the row at the choice, and the two value clauses:
the value of the wrap is a nonzero multiple of a linear map `Ω` at the value of the wrapped disc, and `f` sends the
codes of its directions to those of their images. The last two are `WrapCodeAct` (`plusWrap_hW_of_codeAct`).

The crossings of a crossing wrap are read off the port of its entry (`PlusCrossShp`, `plusCrossShpOf`,
`plusCrossShpP`): the port of a detached branch of the side `s`, or the colour wires of one or two sides of a rotation.

At a crossing wrap by the empty string the choice is the class of the station of the entry with the identity map of
the codes (`plusWrapNilChooseP`): Lemma 14.51 with no letter, the gate fixing the value of the wrapped disc
(`plusWrapNil_codeAct`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section14Record

open SymPlGH SymPlGH.Core SymPlGH.Record.Direct SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Odd.Record SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle SymPlGH.NativeOwner
  SymPlGH.Paper.Decorations SymPlGH.Paper.WireSystemRoute SymPlGH.Paper.Section14RecordKit SymPlGH.Paper.MovingNames
  SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Evaluation.Summation SymPlGH.Problem.CaiChen
open SymPlGH.Record.Direct.CompileProg (NB BB ifProgram ifProgram_run)
open SymPlGH.Paper.Section14Composite

/-! ## The two value clauses of the choice -/

section Generic

variable {K V P : Type} [Field K] [AddCommGroup V] [Module K V] {nD r' : ℕ} [NeZero r'] (hn : nD ≤ r') (π : Fin r' → Fin nD)
  (dir : Fin r' → V) (top : Fin r' → P) {Cls : Type} [Fintype Cls] (hrC : Fintype.card Cls * nD ^ nD ≤ r')

/-- **The premise `hW` at one entry and one tuple from the choice and `WrapCodeAct`**: when the choice `c` is
`(ω, f)`, the table of the shape at `c` is `plusWrapOutOf` at the map read off `c`, the row at `c` is the entry `i` of
an earlier index with a nonzero value, and `f` acts on the codes as a map `Ω` of the values (`WrapCodeAct`), the
conjunction of the premise `hW` of `plusWrap_hWC_of_choice` holds there. -/
theorem plusWrap_hW_of_codeAct (c : Fin r') (outc : List (Fin r') → Fin r') (rowc : List ℕ) (ω : Cls)
    (f : Fin nD → Fin nD) (i t : ℕ) (vw vi : V) (kw ki : P) (hc : c = plusWrapChoiceOf hrC ω f)
    (hout : ∀ cs, outc cs = plusWrapOutOf hn π (plusWrapChoiceMap nD c) cs) (hrow : rowc = [i]) (hit : i < t)
    (hvi : vi ≠ 0) (hact : WrapCodeAct hn dir top K f vw vi kw ki) :
    ∃ (ω : Cls) (f : Fin nD → Fin nD) (i : ℕ) (Ω : V →ₗ[K] V),
      c = plusWrapChoiceOf hrC ω f ∧ (∀ cs, outc cs = plusWrapOutOf hn π (plusWrapChoiceMap nD c) cs) ∧
      rowc = [i] ∧ i < t ∧ vi ≠ 0 ∧ (∃ a : K, a ≠ 0 ∧ vw = a • Ω vi) ∧
      ∀ e : Fin nD, (∃ a : K, a ≠ 0 ∧ vi = a • dir (Fin.castLE hn e)) → top (Fin.castLE hn e) = ki →
        dir (Fin.castLE hn (f e)) = lineDir K (Ω (dir (Fin.castLE hn e))) ∧ top (Fin.castLE hn (f e)) = kw := by
  obtain ⟨Ω, hΩ, hf⟩ := hact
  exact ⟨ω, f, i, Ω, hc, hout, hrow, hit, hvi, hΩ, hf⟩

/-- **The table and the row at a choice read off the choice** (`plusWrapOut`, `plusWrapRowOf`): the second and third
clauses at the choice `(ω, f)` with the row of the entry `idx ω`. -/
theorem plusWrap_hW_of_codeAct_rows (ω₀ : Cls) (idx : Cls → ℕ) (c : Fin r')
    (out : Fin r' → List (Fin r') → Fin r') (rows : Fin r' → List ℕ)
    (hout : ∀ c cs, out c cs = plusWrapOut hn π c cs) (hrows : ∀ c, rows c = plusWrapRowOf (nD := nD) ω₀ idx c)
    (ω : Cls) (f : Fin nD → Fin nD) (t : ℕ) (vw vi : V) (kw ki : P) (hc : c = plusWrapChoiceOf hrC ω f)
    (hit : idx ω < t) (hvi : vi ≠ 0) (hact : WrapCodeAct hn dir top K f vw vi kw ki) :
    ∃ (ω : Cls) (f : Fin nD → Fin nD) (i : ℕ) (Ω : V →ₗ[K] V),
      c = plusWrapChoiceOf hrC ω f ∧ (∀ cs, out c cs = plusWrapOutOf hn π (plusWrapChoiceMap nD c) cs) ∧
      rows c = [i] ∧ i < t ∧ vi ≠ 0 ∧ (∃ a : K, a ≠ 0 ∧ vw = a • Ω vi) ∧
      ∀ e : Fin nD, (∃ a : K, a ≠ 0 ∧ vi = a • dir (Fin.castLE hn e)) → top (Fin.castLE hn e) = ki →
        dir (Fin.castLE hn (f e)) = lineDir K (Ω (dir (Fin.castLE hn e))) ∧ top (Fin.castLE hn (f e)) = kw := by
  obtain ⟨ho, hr⟩ := plusWrap_out_row_of_choice hn π hrC ω₀ ω idx f out rows c hout hrows hc
  exact plusWrap_hW_of_codeAct (hn := hn) (π := π) (dir := dir) (top := top) (hrC := hrC) c (out c) (rows c) ω f (idx ω) t
    vw vi kw ki hc ho hr hit hvi hact

end Generic

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]

set_option quotPrecheck false
set_option hygiene false

local notation "𝐝" => (plusTDatum X (routeTyping X) (concExtra X)).slotWidth
local notation "𝐐𝐁" => prodBitEncoding (prodBitEncoding (InputBits D) natBitEncoding)
  (listBitEncoding (finBitEncoding (plusTDatum X (routeTyping X) (concExtra X)).slotWidth))
local notation "𝐎" => Equiv.Perm (ClassVariant D DL DR C) × Fin (plusML X (routeTyping X) (concExtra X)).blocks
local notation "𝐄𝐭" => DiscEntry (plusDataAt X (routeTyping X) (concExtra X)) × 𝐎
local notation "𝐈𝐧" => (ℕ × 𝐄𝐭) × Input D
local notation "𝐈𝐁" => prodBitEncoding (prodBitEncoding NB (prodBitEncoding (discEntryBits _) (finTypeBits _)))
  (InputBits D)

/-! ## The crossings read off the port -/

/-- **The crossings of a crossing wrap**: the colour wires of the side `s` crossing the string of a detached branch
(`det s`), or those of one side (`one s`) or of two sides (`two sR sL`) of a rotation. -/
inductive PlusCrossShp : Type
  | det (s : Bool)
  | one (s : Bool)
  | two (sR sL : Bool)
  deriving DecidableEq, Fintype

/-- **The crossings read off the port of a crossing wrap** (`det false` off the ports of the crossing wraps). -/
def plusCrossShpOf (p : Word) : PlusCrossShp :=
  if p = detPort (concreteCat X) true then .det true
  else if p = detPort (concreteCat X) false then .det false
  else if p = colourPair (concreteCat X) true then .one true
  else if p = colourPair (concreteCat X) false then .one false
  else if p = colourPair (concreteCat X) true ++ colourPair (concreteCat X) true then .two true true
  else if p = colourPair (concreteCat X) true ++ colourPair (concreteCat X) false then .two true false
  else if p = colourPair (concreteCat X) false ++ colourPair (concreteCat X) true then .two false true
  else if p = colourPair (concreteCat X) false ++ colourPair (concreteCat X) false then .two false false
  else .det false

/-- Whether the port of the entry is the word `w`. -/
def plusWrapPortIsP (w : Word) : Program 𝐈𝐧 Bool 𝐈𝐁 BB :=
  (equalFramedLists cportBits).comp ((plusWrapPortP X).fanout (constant 𝐈𝐁 WB w))

theorem plusWrapPortIsP_run (w : Word) (y : 𝐈𝐧) :
    (plusWrapPortIsP X w).run y = decide ((plusWrapPortP X).run y = w) := by
  simp only [plusWrapPortIsP, Program.comp_run, Program.fanout_run, constant_run, equalFramedLists_run]
  by_cases h : (plusWrapPortP X).run y = w <;> simp [h]

/-- One case of the reading of the crossings. -/
abbrev plusCrossShpCase (w : Word) (s : PlusCrossShp) (e : Program 𝐈𝐧 PlusCrossShp 𝐈𝐁 (finTypeBits PlusCrossShp)) :
    Program 𝐈𝐧 PlusCrossShp 𝐈𝐁 (finTypeBits PlusCrossShp) :=
  ifProgram (plusWrapPortIsP X w) (constant 𝐈𝐁 (finTypeBits PlusCrossShp) s) e

/-- **The program of the crossings of the entry**, read off its port. -/
def plusCrossShpP : Program 𝐈𝐧 PlusCrossShp 𝐈𝐁 (finTypeBits PlusCrossShp) :=
  plusCrossShpCase X (detPort (concreteCat X) true) (.det true) <|
  plusCrossShpCase X (detPort (concreteCat X) false) (.det false) <|
  plusCrossShpCase X (colourPair (concreteCat X) true) (.one true) <|
  plusCrossShpCase X (colourPair (concreteCat X) false) (.one false) <|
  plusCrossShpCase X (colourPair (concreteCat X) true ++ colourPair (concreteCat X) true) (.two true true) <|
  plusCrossShpCase X (colourPair (concreteCat X) true ++ colourPair (concreteCat X) false) (.two true false) <|
  plusCrossShpCase X (colourPair (concreteCat X) false ++ colourPair (concreteCat X) true) (.two false true) <|
  plusCrossShpCase X (colourPair (concreteCat X) false ++ colourPair (concreteCat X) false) (.two false false) <|
  constant 𝐈𝐁 (finTypeBits PlusCrossShp) (.det false)

/-- **The program of the crossings reads them off the port of the entry.** -/
theorem plusCrossShpP_run (y : 𝐈𝐧) : (plusCrossShpP X).run y = plusCrossShpOf X ((plusWrapPortP X).run y) := by
  simp only [plusCrossShpP, plusCrossShpCase, ifProgram_run, plusWrapPortIsP_run, constant_run, plusCrossShpOf,
    decide_eq_true_eq]

/-! ## The choice at a crossing wrap by the empty string -/

section Nil

variable (ep : Program (Input D) (List 𝐄𝐭) (InputBits D)
    (listBitEncoding (prodBitEncoding (discEntryBits _) (finTypeBits _))))
  (e₀ : 𝐄𝐭) {nD r' : ℕ} {Cls : Type} [Fintype Cls] (hrC : Fintype.card Cls * nD ^ nD ≤ r') (clOf : 𝐎 → Cls)

/-- **The choice at a crossing wrap by the empty string**: the class of the station of the entry with the identity map
of the codes of the directions. -/
def plusWrapNilChooseP : Program ((Input D × ℕ) × List (Fin 𝐝)) (Fin r') 𝐐𝐁 (finBitEncoding r') :=
  (ofFiniteDomain (finTypeBits 𝐎) (finBitEncoding r') (fun s => plusWrapChoiceOf hrC (clOf s) id)).comp
    (plusWrapStationP X ep e₀)

theorem plusWrapNilChooseP_run (x : Input D) (t : ℕ) (zs : List (Fin 𝐝)) :
    (plusWrapNilChooseP X ep e₀ hrC clOf).run ((x, t), zs) =
      plusWrapChoiceOf hrC (clOf ((ep.run x).getD t e₀).2) id := by
  simp only [plusWrapNilChooseP, Program.comp_run, ofFiniteDomain_run, plusWrapStationP_run]

end Nil

/-- **The identity of the codes acts as the map of a crossing wrap by the empty string** (Lemma 14.51 with no letter):
when the value of the wrap is a nonzero multiple of the value of the wrapped disc with the same top, the identity map
of the codes of the canonical directions has `WrapCodeAct`. -/
theorem plusWrapNil_codeAct {K V P : Type} [Field K] [AddCommGroup V] [Module K V] {nR nP r' : ℕ} (hD : nR * nP ≤ r')
    (hP : 0 < nP) (hR : 0 < nR) (dirs : Fin nR → V) (tops : Fin nP → P) (hline : ∀ j, lineDir K (dirs j) = dirs j)
    {vw vi : V} {kw ki : P} (hk : kw = ki) (hrow : ∃ a : K, a ≠ 0 ∧ vw = a • vi) :
    WrapCodeAct hD (plusCodeDir hP hR dirs) (plusCodeTop hP tops) K id vw vi kw ki :=
  wrapCross_id_act_layout hD hP hR dirs tops hline hk hrow

end SymPlGH.Paper.Section14Record
