module

public import SymPlGH.Paper.Section14PlusHidProgram
public import SymPlGH.Paper.Section14PlusOneStartHolds
public import SymPlGH.Complexity.Structured.NaturalDivision

/-!
# The names of the runs and the codes of the variables for the query of the fold (Lemma 14.36, Lemma 14.55 (b))

Every run has one start (`plusOneStart_holds`), so the name from the search is the name of the run at every read turn
index (`plusHidR_eq_of_outcome`) and the codes of the names at the read turn indices of the keys are read
(`plusHidLQ_read_of_turns`). The query of the fold through the component `H` reads, at the index `2 m`, the name at the
turn index `m` and, at `2 j + 1`, the code of the variable `j` of the tuple (`plusHidRR`); one program prints both on
the domain (`plusHidRP`, `plusHidRP_hhid`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH SymPlGH.Core SymPlGH.Record.Direct SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Odd.Record SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle SymPlGH.NativeOwner
  SymPlGH.Paper.Decorations SymPlGH.Paper.WireSystemRoute SymPlGH.Paper.Section14RecordKit SymPlGH.Paper.MovingNames
  SymPlGH.Complexity SymPlGH.Complexity.Structured
open SymPlGH.Evaluation.Odd.Record.EvenProg (inPC outPC getDP getDP_run isNatProgram isNatProgram_run addP addP_run
  subP subP_run ltP ltP_run leP leP_run optCaseE optCaseE_run)
open SymPlGH.Record.Direct.CompileProg (NB BB ifProgram ifProgram_run andP andP_run)
open SymPlGH.Record.Direct.CoreProg (wordLens mapWithProgram mapWithProgram_run entProgram entProgram_run inProgram
  inProgram_run natProgram natProgram_run takeP takeP_run enumProgram enumProgram_run)

section Route

attribute [local instance] Classical.propDecidable

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]
  {period' : ℕ} {Cp : FramedCyclicPresentation D period'} (S : Section14Concrete X Cp)

set_option quotPrecheck false
set_option hygiene false

/-- The catalogue of the expansion. -/
local notation "𝐂" => concreteCat X
/-- The kit of the records. -/
local notation "𝐊" => recordKit X Cp.tagPeriod
/-- The typed datum of the expansion. -/
local notation "𝐓𝐃" => plusTDatum X (routeTyping X) (concExtra X)
/-- The number of the labels of the text. -/
local notation "𝐝" => textLabelCount (plusTDatum X (routeTyping X) (concExtra X))
/-- The slot width of the expansion. -/
local notation "𝐬𝐰" => (plusTDatum X (routeTyping X) (concExtra X)).slotWidth
/-- The twisted product of the slot permutations of the expansion by its lifts. -/
local notation "𝔊" => (𝐓𝐃).Perms ⋊[actHom (concHτ X).act (concHτ X).mul] Equiv.Perm (ClassVariant D DL DR C)
/-- The lifted letters of the expansion on the letters of its untyped datum. -/
local notation "𝐓𝐋𝐔" => routeLiftedU (plusTD X (routeTyping X) (concExtra X)) (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routePerm X) (plusCore X (routeTyping X) (concExtra X))
/-- The code of the labels of the text. -/
local notation "𝐜𝐨𝐝𝐞" => textLabelCode (plusTDatum X (routeTyping X) (concExtra X))
/-- The fixed slots of the expansion. -/
local notation "𝐒𝐥" => ((𝐓𝐃).sortFrame (le_refl _) Finset.univ).Slot
/-- The global slots of the expansion. -/
local notation "𝐆𝐒" => Σ s, Fin ((𝐓𝐃).slots s)
/-- The expansion. -/
local notation "𝐗" => plusX X (routeTyping X) (concExtra X)
/-- The code legs of the typed datum of the expansion on its slots. -/
local notation "𝐂𝐋" => RecordCodeLegs.ofSlots (𝐓𝐃) (le_refl _) (plusTD_laws X (routeTyping X) (concExtra X))
/-- The input of the program: an input, a turn index and a tuple. -/
local notation "𝐉𝐁" => prodBitEncoding (prodBitEncoding (InputBits D) NB) (listBitEncoding (finBitEncoding 𝐬𝐰))

variable (KDP : Program (Input D) (List (Fin ((𝐓𝐃).letters + 1))) (InputBits D) (kindListBits (𝐓𝐃).letters))
  (x₀ : 𝐒𝐥)

/-! ## The names with every run having one start -/

/-- **The name from the search at a read turn index is the name of the run** (Lemma 14.55 (b)), at a closed text of an
outcome, on `Inv`: every run has one start (`plusOneStart_holds`). -/
theorem plusHidR_eq_of_outcome {x : Input D} {r : Record} {root : ℕ} (h : (S.pieces.run x).outcome = some (r, root))
    (t : PlusClosedText X Cp r) (words : List GroupWordNode)
    {z : Fin (∑ j, (𝐓𝐋𝐔).textWidth (plusTD_laws X (routeTyping X) (concExtra X)) (le_refl _) t.E
      (CExpr.selectOf 𝐗 (runWs X Cp r) t.hE) j) → Fin 𝐬𝐰}
    (hz : plusInv (le_refl _) 𝐗 (runWs X Cp r) t.hE words z) {m : ℕ} (hok : PlusHidTurnOK X Cp r m) :
    plusHidR X x₀ r t z m = plusHidM X r t z m :=
  plusHidR_eq X S x₀ h t (plusOneStart_holds X S h ⟨_, _, t.hE⟩) words hz hok

variable {M r₂ : ℕ} (hM : 𝐝 ^ M ≤ r₂)
  (jsP : Program (Input D) (List (List ℕ)) (InputBits D) (listBitEncoding (listBitEncoding NB)))
  (hasTextP : Program (Input D) Bool (InputBits D) BB)

/-- **The program reads the codes of the names at the read turn indices of the keys with names** (Lemma 14.36, the
fact `hhid` of the query of the fold), every run having one start (`plusOneStart_holds`). -/
theorem plusHidLQ_read_of_turns (nk : Input D → List (PlusPairKey X)) (hjs : ∀ x, jsP.run x = (nk x).map Prod.snd)
    (hhas : ∀ x, hasTextP.run x = (plusFoldText X S x).isSome)
    (hKD : ∀ x r root, (S.pieces.run x).outcome = some (r, root) →
      ∀ {E : Expr (plusRD X (routeTyping X) (concExtra X)).signature [] []} {ps : List ℕ}
        (hE : CExpr.expandVars 𝐗 (runWs X Cp r) (runText X Cp r) = some (⟨[], [], E⟩, ps)),
        KDP.run x = List.ofFn fun j : Fin ps.length =>
          ((𝐓𝐋𝐔).liftKindAt 1 E (CExpr.selectOf 𝐗 (runWs X Cp r) hE j)).kindIndex)
    (words : List GroupWordNode) (x : Input D) (i : ℕ) (z : Fin (plusFoldArity X S x) → Fin 𝐬𝐰)
    (hz : plusFoldDom X S words x z)
    (hok : ∀ r t, plusFoldText X S x = some ⟨r, t⟩ → ∀ j ∈ ((nk x).getD i ([], [])).2, PlusHidTurnOK X Cp r j) :
    (plusHidLQ X S KDP x₀ hM jsP hasTextP).run ((x, i), List.ofFn z) =
      plusTextHidLab X hM (plusHidM X) (nk x) (plusFoldText X S x) i z :=
  plusHidLQ_read X S KDP x₀ hM jsP hasTextP nk hjs hhas hKD words x i z hz fun r t ho => by
    obtain ⟨root, hout⟩ := plusFoldText_outcome X S ho
    exact ⟨plusOneStart_holds X S hout ⟨_, _, t.hE⟩, hok r t ho⟩

/-! ## The names and the codes of the variables, reindexed -/

/-- **The names of the runs and the codes of the variables, reindexed** (the query of the fold through the component
`H`): at `2 m` the name from the search at the turn index `m`, at `2 j + 1` the code of the variable `j` of the tuple,
the code of `1` past the variables. -/
def plusHidRR (r₀ : Record) (t : PlusClosedText X Cp r₀)
    (z : Fin (∑ j, (𝐓𝐋𝐔).textWidth (plusTD_laws X (routeTyping X) (concExtra X)) (le_refl _) t.E
      (CExpr.selectOf 𝐗 (runWs X Cp r₀) t.hE) j) → Fin 𝐬𝐰) (n : ℕ) : Fin 𝐝 :=
  if n % 2 = 0 then plusHidR X x₀ r₀ t z (n / 2)
  else (List.ofFn (plusCodes (runWs X Cp r₀) t.hE z)).getD (n / 2) (𝐜𝐨𝐝𝐞 1)

/-- Half of a number, as a program. -/
def hidHalfP {I : Type} {eI : BitEncoding I} (n : Program I ℕ eI NB) : Program I ℕ eI NB :=
  (projectFirst NB NB).comp (naturalDivMod.comp (n.fanout (natProgram 2)))

/-- The parity of a number, as a program. -/
def hidParP {I : Type} {eI : BitEncoding I} (n : Program I ℕ eI NB) : Program I ℕ eI NB :=
  (projectSecond NB NB).comp (naturalDivMod.comp (n.fanout (natProgram 2)))

@[simp] theorem hidHalfP_run {I : Type} {eI : BitEncoding I} (n : Program I ℕ eI NB) (i : I) :
    (hidHalfP n).run i = n.run i / 2 := by
  simp [hidHalfP]

@[simp] theorem hidParP_run {I : Type} {eI : BitEncoding I} (n : Program I ℕ eI NB) (i : I) :
    (hidParP n).run i = n.run i % 2 := by
  simp [hidParP]

/-- **The reindexed names and codes, as a program**: the program of the names at the even indices, the codes of the
tuple at the odd indices. -/
def plusHidRP : Program ((Input D × ℕ) × List (Fin 𝐬𝐰)) (Fin 𝐝) 𝐉𝐁 (finBitEncoding 𝐝) :=
  ifProgram (isNatProgram (hidParP (hmP X)) 0)
    ((plusHidP X S KDP x₀).comp (((hxP X).fanout (hidHalfP (hmP X))).fanout (hzP X)))
    (getDP (hidHalfP (hmP X)) (plusHidYP X KDP) (𝐜𝐨𝐝𝐞 1))

set_option maxHeartbeats 8000000 in
/-- **The program prints the reindexed names and codes at every index** (the fact `hhid` of the query of the fold
through the component `H`), on the domain of every closed text of an outcome. -/
theorem plusHidRP_hhid
    (hKD : ∀ x r root, (S.pieces.run x).outcome = some (r, root) →
      ∀ {E : Expr (plusRD X (routeTyping X) (concExtra X)).signature [] []} {ps : List ℕ}
        (hE : CExpr.expandVars 𝐗 (runWs X Cp r) (runText X Cp r) = some (⟨[], [], E⟩, ps)),
        KDP.run x = List.ofFn fun j : Fin ps.length =>
          ((𝐓𝐋𝐔).liftKindAt 1 E (CExpr.selectOf 𝐗 (runWs X Cp r) hE j)).kindIndex)
    (words : List GroupWordNode) :
    ∀ x r t, plusFoldText X S x = some ⟨r, t⟩ →
      ∀ z, plusInv (le_refl _) 𝐗 (runWs X Cp r) t.hE words z →
        ∀ n, (plusHidRP X S KDP x₀).run ((x, n), List.ofFn z) = plusHidRR X x₀ r t z n := by
  intro x r t ho z hz n
  obtain ⟨root, hout⟩ := plusFoldText_outcome X S ho
  unfold plusHidRP plusHidRR
  rw [ifProgram_run, isNatProgram_run, hidParP_run]
  by_cases hn : n % 2 = 0
  · have e1 : ((hmP X).run ((x, n), List.ofFn z)) = n := rfl
    rw [e1, if_pos (by simp [hn]), if_pos hn, Program.comp_run, Program.fanout_run, Program.fanout_run, hidHalfP_run, e1]
    exact plusHidP_hhid X S KDP x₀ hKD words x r t ho z hz (n / 2)
  · have e1 : ((hmP X).run ((x, n), List.ofFn z)) = n := rfl
    rw [e1, if_neg (by simp [hn]), if_neg hn, getDP_run, hidHalfP_run, e1,
      plusHidYP_run t.hE (hKD x r root hout t.hE) words hz]

end Route

end SymPlGH.Paper.Section14Record
