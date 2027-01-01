module

public import SymPlGH.Paper.Section14PlusTableRead
public import SymPlGH.Paper.Section14PlusDiscNameKey

/-!
# The query of the labels with the keys with names (proof of Lemma 14.36)

The query of the labels of the fold with the keys with names after the catalogue: at a label within the catalogue the
query of the catalogue (`plusLabQP`); beyond it the code of the pair of the map of the label key (the program of a key,
`plusKeyP`, at the key read by a program) and of the code of the names (a program of the names at the coordinates)
(`plusPairQP`, `plusPairQP_read`); the two joined by the place (`plusLabQHP`, `plusLabQHP_read`), and with the query of
the codes at the odd labels (`plusQueryH_read`, the fact `hread` of `plusTable_14_36_at_plusH`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH SymPlGH.Core SymPlGH.Record.Direct SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Odd.Record SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle SymPlGH.NativeOwner
  SymPlGH.Paper.Decorations SymPlGH.Paper.WireSystemRoute SymPlGH.Paper.Section14RecordKit SymPlGH.Paper.MovingNames
  SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Evaluation.Summation SymPlGH.Problem.CaiChen
open SymPlGH.Record.Direct.CompileProg (NB BB ifProgram ifProgram_run)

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

local notation "𝐓𝐃" => plusTDatum X (routeTyping X) (concExtra X)
local notation "𝐝" => (plusTDatum X (routeTyping X) (concExtra X)).slotWidth
local notation "𝐭𝐥" => textLabelCount (plusTDatum X (routeTyping X) (concExtra X))

/-! ## The maps of the label keys of the keys with names -/

section Key

variable {r₁ K : ℕ} (hK : 𝐝 ^ K ≤ r₁) (words : List GroupWordNode)
  (keysP : Program (Input D) (List (LKey X)) (InputBits D) (listBitEncoding (lKeyB X)))

/-- **The query of the maps of a list of label keys at `D⁺`** (the label keys of the keys with names, printed by
`keysP`): `plusLabQ` at the programs of the outcome. -/
def plusKeyQP : Program ((Input D × ℕ) × List (Fin 𝐝)) (Fin r₁)
    (prodBitEncoding (prodBitEncoding (InputBits D) NB) (listBitEncoding (finBitEncoding 𝐝))) (finBitEncoding r₁) :=
  plusLabQ X (plusKDP X S) (plusRibbonCodeP X S) (plusLeafValP X S) plusOccCodeP (plusBandP X S) (plusValidP X S) hK
    keysP (plusHasTextP X S)

/-- **The query reads the maps of the listed label keys on the domain of the fold.** -/
theorem plusKeyQP_read (x : Input D) (ℓ : ℕ) (z : Fin (plusFoldArity X S x) → Fin 𝐝)
    (hz : plusFoldDom X S words x z) :
    (plusKeyQP X S hK keysP).run ((x, ℓ), List.ofFn z) = plusLabMap X hK S words (fun x => keysP.run x) x ℓ z :=
  plusLabQ_read X (plusKDP X S) (plusRibbonCodeP X S) (plusLeafValP X S) plusOccCodeP (plusBandP X S) (plusValidP X S)
    hK keysP (plusHasTextP X S) S words (fun x => keysP.run x) (plusKDP_run X S)
    (fun _ _ _ h => plusRibbonCodeP_run X S h) (fun _ _ _ h y j => plusLeafValP_run X S h y j)
    (fun Dg Y s o => plusOccCodeP_run Dg Y s o) (fun _ _ _ h i k y => plusBandP_run X S h i k y)
    (fun _ _ _ h w => plusValidP_run X S h w) (fun _ => rfl) (plusHasTextP_run X S) x ℓ z hz

end Key

/-! ## The query of the labels with the keys with names -/

section Split

variable (x₀ : ((plusTDatum X (routeTyping X) (concExtra X)).sortFrame (le_refl _) Finset.univ).Slot)
  (restP : Program (Input D) (List (LKey X)) (InputBits D) (listBitEncoding (lKeyB X)))
  {r' K' : ℕ} (hK' : 𝐝 ^ K' ≤ r') {r₁ r₂ Kp M : ℕ} (hKp : 𝐝 ^ Kp ≤ r₁) (hM : 𝐭𝐥 ^ M ≤ r₂) (h12 : r₁ * r₂ ≤ r')
  (hid : (r₀ : Record) → (t : PlusClosedText X Cp r₀) → PlusTextTuple X r₀ t → ℕ → Fin 𝐭𝐥)
  (words : List GroupWordNode) (nk : Input D → List (PlusPairKey X))
  (keysP : Program (Input D) (List (LKey X)) (InputBits D) (listBitEncoding (lKeyB X)))
  (hidLQ : Program ((Input D × ℕ) × List (Fin 𝐝)) (Fin r₂)
    (prodBitEncoding (prodBitEncoding (InputBits D) NB) (listBitEncoding (finBitEncoding 𝐝))) (finBitEncoding r₂))

/-- The input of the query. -/
local notation "𝐈" => (Input D × ℕ) × List (Fin 𝐝)
/-- The encoding of the input of the query. -/
local notation "𝐈𝐁" => prodBitEncoding (prodBitEncoding (InputBits D) NB) (listBitEncoding (finBitEncoding 𝐝))

/-- The number of the label keys of the catalogue at the input of the query. -/
def plusCatLenQP : Program 𝐈 ℕ 𝐈𝐁 NB :=
  (lengthFramedList (lKeyB X)).comp ((plusCatP X S x₀ restP).comp ((projectFirst _ _).comp (projectFirst _ _)))

/-- The input of the query at the place `ℓ - |cat x|` of the keys with names. -/
def plusShiftQP : Program 𝐈 𝐈 𝐈𝐁 𝐈𝐁 :=
  ((((projectFirst _ _).comp (projectFirst _ _)).fanout
    (subtract.comp (((projectSecond _ _).comp (projectFirst _ _)).fanout (plusCatLenQP X S x₀ restP)))).fanout
    (projectSecond _ _))

/-- The code of a pair of labels. -/
def plusPairCode (p : Fin r₁ × Fin r₂) : Fin r' := Fin.castLE h12 (finProdFinEquiv p)

/-- **The query of the maps of the keys with names**: the code of the pair of the map of the label key (`plusKeyQP`
at the label keys `keysP`) and of the code of the names (`hidLQ`), at the place `ℓ - |cat x|`. -/
def plusPairQP : Program 𝐈 (Fin r') 𝐈𝐁 (finBitEncoding r') :=
  (ofFiniteDomain (prodBitEncoding (finBitEncoding r₁) (finBitEncoding r₂)) (finBitEncoding r') (plusPairCode h12)).comp
    (((plusKeyQP X S hKp keysP).comp (plusShiftQP X S x₀ restP)).fanout (hidLQ.comp (plusShiftQP X S x₀ restP)))

/-- **The query of the maps of the fold with the keys with names**: the query of the catalogue within it, the query
of the keys with names beyond it. -/
def plusLabQHP : Program 𝐈 (Fin r') 𝐈𝐁 (finBitEncoding r') :=
  (selectByBool (finBitEncoding r')).comp
    ((lessThan.comp (((projectSecond _ _).comp (projectFirst _ _)).fanout (plusCatLenQP X S x₀ restP))).fanout
      ((plusLabQP X S x₀ restP hK').fanout (plusPairQP X S x₀ restP hKp h12 keysP hidLQ)))

/-- **The query reads the maps of the fold with the keys with names on the domain**, when `keysP` prints the label
keys of the keys with names and `hidLQ` reads the codes of their names. -/
theorem plusLabQHP_read (hkeys : ∀ x, keysP.run x = (nk x).map Prod.fst)
    (hhid : ∀ x i (z : Fin (plusFoldArity X S x) → Fin 𝐝), plusFoldDom X S words x z →
      hidLQ.run ((x, i), List.ofFn z) = plusTextHidLab X hM hid (nk x) (plusFoldText X S x) i z)
    (x : Input D) (ℓ : ℕ) (z : Fin (plusFoldArity X S x) → Fin 𝐝) (hz : plusFoldDom X S words x z) :
    (plusLabQHP X S x₀ restP hK' hKp h12 keysP hidLQ).run ((x, ℓ), List.ofFn z) =
      plusLabMapH X hKp hM h12 hid words S hK' (fun x => (plusCatP X S x₀ restP).run x) nk x ℓ z := by
  simp only [plusLabQHP, plusPairQP, plusShiftQP, plusCatLenQP, Program.comp_run, Program.fanout_run,
    projectFirst_run, projectSecond_run, lengthFramedList_run, subtract_run, lessThan_run, selectByBool_run,
    ofFiniteDomain_run]
  unfold plusLabMapH
  by_cases h : ℓ < ((plusCatP X S x₀ restP).run x).length
  · simp only [h, decide_true, ↓reduceIte]
    exact plusLabQP_read X S x₀ restP hK' words x ℓ z hz
  · simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte]
    rw [plusKeyQP_read X S hKp words keysP x _ z hz, hhid x _ z hz]
    have e : (fun x => keysP.run x) = fun x => (nk x).map Prod.fst := funext hkeys
    rw [e]
    rfl

end Split


section Query

variable (x₀ : ((plusTDatum X (routeTyping X) (concExtra X)).sortFrame (le_refl _) Finset.univ).Slot)
  (restP : Program (Input D) (List (LKey X)) (InputBits D) (listBitEncoding (lKeyB X)))
  {r' K' : ℕ} (hK' : 𝐝 ^ K' ≤ r') {r₁ r₂ Kp M : ℕ} (hKp : 𝐝 ^ Kp ≤ r₁) (hM : 𝐭𝐥 ^ M ≤ r₂) (h12 : r₁ * r₂ ≤ r')
  (hid : (r₀ : Record) → (t : PlusClosedText X Cp r₀) → PlusTextTuple X r₀ t → ℕ → Fin 𝐭𝐥)
  (words : List GroupWordNode) (nk : Input D → List (PlusPairKey X))
  (keysP : Program (Input D) (List (LKey X)) (InputBits D) (listBitEncoding (lKeyB X)))
  (hidLQ : Program ((Input D × ℕ) × List (Fin 𝐝)) (Fin r₂)
    (prodBitEncoding (prodBitEncoding (InputBits D) NB) (listBitEncoding (finBitEncoding 𝐝))) (finBitEncoding r₂))
  {Kf Vf : Type} [Field Kf] [AddCommGroup Vf] [Module Kf Vf] [NeZero r'] (Sh : DiscShapes Kf Vf r')
  (entsP : Program (Input D) (List (FoldDiscEntry Sh.count)) (InputBits D) (listBitEncoding (foldDiscEntryBits Sh.count)))
  (chooseP : Program ((Input D × ℕ) × List (Fin 𝐝)) (Fin r')
    (prodBitEncoding (prodBitEncoding (InputBits D) NB) (listBitEncoding (finBitEncoding 𝐝))) (finBitEncoding r'))
  (out : Fin Sh.count → Fin r' → List (Fin r') → Fin r')

/-- **The query of the labels of the fold with the keys with names** (the fact `hread` of `plusTable_14_36_at_plusH`):
one program reads, on the domain of the fold, at the even labels `2 ℓ` the maps `plusLabMapH` and at the odd labels
`2 t + 1` the codes of the entries of the discs (`plusDirCodes`). -/
theorem plusQueryH_read (hkeys : ∀ x, keysP.run x = (nk x).map Prod.fst)
    (hhid : ∀ x i (z : Fin (plusFoldArity X S x) → Fin 𝐝), plusFoldDom X S words x z →
      hidLQ.run ((x, i), List.ofFn z) = plusTextHidLab X hM hid (nk x) (plusFoldText X S x) i z)
    (H : ℕ) (hout : ∀ s v cs, H < cs.length → out s v cs = 0) :
    ∃ query : Program ((Input D × ℕ) × List (Fin 𝐝)) (Fin r')
        (prodBitEncoding (prodBitEncoding (InputBits D) natBitEncoding) (listBitEncoding (finBitEncoding 𝐝)))
        (finBitEncoding r'),
      ∀ x i a, plusFoldDom X S words x a →
        query.run ((x, i), List.ofFn a) =
          PlusFoldLayout.layoutLab r' (plusLabMapH X hKp hM h12 hid words S hK' (fun x => (plusCatP X S x₀ restP).run x) nk)
            (plusDirCodes X S Sh entsP chooseP out) x i a := by
  obtain ⟨dirQ, hdirQ⟩ := exists_codeQueryP Sh entsP chooseP out H hout
  obtain ⟨P, hP⟩ := exists_layoutQueryP (plusLabQHP X S x₀ restP hK' hKp h12 keysP hidLQ) dirQ
  exact ⟨P, layoutQuery_read (plusFoldDom X S words)
    (plusLabMapH X hKp hM h12 hid words S hK' (fun x => (plusCatP X S x₀ restP).run x) nk)
    (plusDirCodes X S Sh entsP chooseP out) (plusLabQHP X S x₀ restP hK' hKp h12 keysP hidLQ) dirQ P hP
    (fun x i a ha => plusLabQHP_read X S x₀ restP hK' hKp hM h12 hid words nk keysP hidLQ hkeys hhid x i a ha)
    (fun x i a _ => hdirQ x i (List.ofFn a))⟩

end Query

end SymPlGH.Paper.Section14Record
