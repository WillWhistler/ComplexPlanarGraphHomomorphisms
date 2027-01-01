module

public import SymPlGH.Paper.Section14PlusFoldDomain

/-!
# The sets of the discs and their directions on the tuples of the fold (proof of Lemma 14.36)

A tuple of positions of the table `F` of an input names the labels of the variables of its closed text (the map
`z ↦ lab z` of Lemma 14.55, `plusLab`; at the inputs `plusFoldNames`). At a key of the list of the discs (a disc, its
position and a station), the value of the disc at the station is a function of these labels (`discVal`). The set
`R_{Δ,ω}` of a key is the set of the tuples of `Inv` naming labels at which the value is nonzero (`plusDiscSet`); the
direction classes are the fibres of the code of the direction of the value (`plusDiscDirCode`).

The table vanishes at a tuple naming no labels (`plusFoldNames_of_table_ne_zero`); so when the value of the root disc
at the base point vanishes exactly where the table does, the support of `F` is the set of the root
(`plusDiscSet_root_supp`, the field `hsupp` of the facts of the fold).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Record
  SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle SymPlGH.NativeOwner SymPlGH.Paper.MovingNames
open SymPlGH.Problem.CaiChen SymPlGH.Evaluation.Summation SymPlGH.Complexity.Structured
open SymPlGH.Paper.Decorations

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

/-- The slot width of the expansion of the run. -/
local notation "𝐝" => (plusTDatum X (routeTyping X) (concExtra X)).slotWidth

/-! ## The labels named by a tuple -/

/-- **The labels of the variables of a closed text**: a label code for every variable; nothing without a text. -/
def PlusTextLabels : Option (Σ r : Record, PlusClosedText X Cp r) → Type
  | some ⟨_, t⟩ => Fin t.ps.length → Fin (textLabelCount (plusTDatum X (routeTyping X) (concExtra X)))
  | none => PUnit

/-- **The labels named by a tuple of positions of the table of a closed text** (Lemma 14.55). -/
def plusTextNames : (o : Option (Σ r : Record, PlusClosedText X Cp r)) → (Fin (plusTextArity X o) → Fin 𝐝) →
    Option (PlusTextLabels X o)
  | some ⟨r, t⟩, z => plusLab (runWs X Cp r) t.hE z
  | none, _ => none

/-- **The labels named by a tuple of positions of the table of an input** (Lemma 14.55, the map `z ↦ lab z`). -/
def plusFoldNames (x : Input D) (z : Fin (plusFoldArity X S x) → Fin 𝐝) :
    Option (PlusTextLabels X (plusFoldText X S x)) :=
  plusTextNames X (plusFoldText X S x) z

/-- **A tuple at which the table of a closed text does not vanish names labels.** -/
theorem plusTextNames_of_table_ne_zero :
    ∀ (o : Option (Σ r : Record, PlusClosedText X Cp r)) (z : Fin (plusTextArity X o) → Fin 𝐝),
      plusTextTable X o z ≠ 0 → ∃ ℓ, plusTextNames X o z = some ℓ
  | none, _, h => absurd rfl h
  | some ⟨r, t⟩, z, h => by
      change blockRecord _ _ _ z ≠ 0 at h
      unfold blockRecord at h
      split_ifs at h with hd
      · obtain ⟨cz, hcz⟩ := hd
        exact ⟨cz, (plusLab_eq_some_iff (runWs X Cp r) t.hE z cz).mpr hcz⟩
      · exact absurd rfl h

/-- **A tuple at which the table of an input does not vanish names labels.** -/
theorem plusFoldNames_of_table_ne_zero (x : Input D) (z : Fin (plusFoldArity X S x) → Fin 𝐝)
    (h : plusFoldTable X S x z ≠ 0) : ∃ ℓ, plusFoldNames X S x z = some ℓ :=
  plusTextNames_of_table_ne_zero X (plusFoldText X S x) z h

/-! ## The sets of the discs and the directions -/

variable (words : List GroupWordNode) {DiscKey : Type} {Val : Type} [Zero Val]
  (discVal : (x : Input D) → DiscKey → PlusTextLabels X (plusFoldText X S x) → Val)

/-- **The set `R_{Δ,ω}` of a key of the list of the discs** (Lemma 14.36): the tuples of `Inv` naming labels at
which the value of the disc at the station does not vanish. -/
def plusDiscSet (x : Input D) (key : DiscKey) (z : Fin (plusFoldArity X S x) → Fin 𝐝) : Prop :=
  plusFoldDom X S words x z ∧ ∃ ℓ, plusFoldNames X S x z = some ℓ ∧ discVal x key ℓ ≠ 0

variable {r : ℕ} (dirCodeC : (x : Input D) → DiscKey → PlusTextLabels X (plusFoldText X S x) → Val → Fin r) (discKeys : Input D → List DiscKey) (dflt : DiscKey)

/-- **The direction of the value of the disc of the key at position `i`** (Lemma 14.56): its code at the labels named
by the tuple (the code may read the labels, as the top label of the disc), `0` at a tuple naming no labels. -/
def plusDiscDirCode [NeZero r] (x : Input D) (i : ℕ) (z : Fin (plusFoldArity X S x) → Fin 𝐝) : Fin r :=
  match plusFoldNames X S x z with
  | some ℓ => dirCodeC x ((discKeys x).getD i dflt) ℓ (discVal x ((discKeys x).getD i dflt) ℓ)
  | none => 0

omit [Zero Val] in
/-- **At a tuple naming labels, the direction is the code of the value.** -/
theorem plusDiscDirCode_of_names [NeZero r] {x : Input D} {z : Fin (plusFoldArity X S x) → Fin 𝐝}
    {ℓ : PlusTextLabels X (plusFoldText X S x)} (h : plusFoldNames X S x z = some ℓ) (i : ℕ) :
    plusDiscDirCode X S discVal dirCodeC discKeys dflt x i z =
      dirCodeC x ((discKeys x).getD i dflt) ℓ (discVal x ((discKeys x).getD i dflt) ℓ) := by
  unfold plusDiscDirCode
  rw [h]

/-- **The support of the table is the set of the root** (the field `hsupp`), when the value of the root disc at the
base point vanishes exactly where the table does, at every tuple naming labels. -/
theorem plusDiscSet_root_supp (rootKey : Input D → DiscKey)
    (hroot : ∀ x (z : Fin (plusFoldArity X S x) → Fin 𝐝) ℓ, plusFoldNames X S x z = some ℓ →
      (plusFoldTable X S x z ≠ 0 ↔ discVal x (rootKey x) ℓ ≠ 0))
    (x : Input D) (z : Fin (plusFoldArity X S x) → Fin 𝐝) :
    plusFoldTable X S x z ≠ 0 ↔ plusDiscSet X S words discVal x (rootKey x) z := by
  constructor
  · intro h
    obtain ⟨ℓ, hℓ⟩ := plusFoldNames_of_table_ne_zero X S x z h
    exact ⟨plusFoldDom_supp X S words x z h, ℓ, hℓ, (hroot x z ℓ hℓ).mp h⟩
  · rintro ⟨-, ℓ, hℓ, hv⟩
    exact (hroot x z ℓ hℓ).mpr hv

end SymPlGH.Paper.Section14Record
