module

public import SymPlGH.Paper.Section14FamilyExpansion

/-!
# A tuple is determined by the labels it names (Lemma 14.55, the map `z ↦ lab z`)

A tuple of positions at the lifts names the labels of the variables of the text whose blocks are its blocks
(`PlusNames`). The blocks of a tuple make up the tuple, so two tuples naming the same labels are equal
(`plusNames_tuple_unique`, `plusLab_injective`). Hence every function of the tuples depends, on the tuples naming
labels, only on the labels they name (`eq_of_plusLab_eq`): in particular the free labels of fixed words at the lists of
the leaves (`plusFreeLabel_eq_of_lab`), and so the names `hid` of the runs at the hidden readers may be taken as
functions of `plusLab z`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Summation

variable {d D m : ℕ} {s : Fin m → ℕ} {β : ∀ j, Fin D → Option (Fin (s j) → Fin d)}

/-- **The blocks of a tuple determine it.** -/
theorem blocksOf_injective {t t' : Fin (∑ j, s j) → Fin d} (h : ∀ j, blocksOf s t j = blocksOf s t' j) : t = t' := by
  funext n
  have := congrFun (h (finSigmaFinEquiv.symm n).1) (finSigmaFinEquiv.symm n).2
  simp only [blocksOf, Sigma.eta, Equiv.apply_symm_apply] at this
  exact this

/-- **Two tuples whose blocks stand for the same codes are equal.** -/
theorem Decodes.tuple_unique {z : Fin m → Fin D} {t t' : Fin (∑ j, s j) → Fin d} (h : Decodes s β z t)
    (h' : Decodes s β z t') : t = t' :=
  blocksOf_injective fun j => Option.some.inj ((h j).symm.trans (h' j))

end SymPlGH.Evaluation.Summation

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Record
  SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle SymPlGH.NativeOwner SymPlGH.Evaluation.Summation
  SymPlGH.Paper.MovingNames

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  {X : RouteEntrance D DL DR C} [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]
  {R : RouteTyping} {ex : List PlusKey}

set_option quotPrecheck false
set_option hygiene false

local notation "𝐓𝐋𝐔" => routeLiftedU (plusTD X R ex) (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routePerm X) (plusCore X R ex)

variable (ws : WordProgram) {c : CExpr (plusRD X R ex).signature} {E : Expr (plusRD X R ex).signature [] []}
  {ps : List ℕ} (hE : CExpr.expandVars (plusX X R ex) ws c = some (⟨[], [], E⟩, ps))

/-- The tuples of positions at the lifts of a closed text. -/
local notation "𝒵" => Fin (∑ j, (𝐓𝐋𝐔).textWidth (plusTD_laws X R ex) (le_refl _) E
  (CExpr.selectOf (plusX X R ex) ws hE) j) → Fin (plusTDatum X R ex).slotWidth

/-- **Two tuples naming the same labels are equal.** -/
theorem plusNames_tuple_unique {z z' : 𝒵} {cz : Fin ps.length → Fin (textLabelCount (plusTDatum X R ex))}
    (h : PlusNames ws hE z cz) (h' : PlusNames ws hE z' cz) : z = z' :=
  Decodes.tuple_unique h h'

/-- **The map `z ↦ lab z` is injective where it is defined** (Lemma 14.55). -/
theorem plusLab_injective {z z' : 𝒵} {ℓ : Fin ps.length → Fin (textLabelCount (plusTDatum X R ex))}
    (h : plusLab ws hE z = some ℓ) (h' : plusLab ws hE z' = some ℓ) : z = z' :=
  plusNames_tuple_unique ws hE ((plusLab_eq_some_iff ws hE z ℓ).mp h) ((plusLab_eq_some_iff ws hE z' ℓ).mp h')

/-- **Every function of the tuples depends, on the tuples naming labels, only on the labels they name.** -/
theorem eq_of_plusLab_eq {α : Type} (F : 𝒵 → α) {z z' : 𝒵}
    {ℓ : Fin ps.length → Fin (textLabelCount (plusTDatum X R ex))}
    (h : plusLab ws hE z = some ℓ) (h' : plusLab ws hE z' = some ℓ) : F z = F z' := by
  rw [plusLab_injective ws hE h h']

/-- **A function of the labels named by the tuples that agrees with a given function of the tuples** on the tuples
naming labels: the value at the tuple naming them, a default elsewhere. -/
def ofPlusLab {α : Type} (F : 𝒵 → α) (dflt : α) (ℓ : Fin ps.length → Fin (textLabelCount (plusTDatum X R ex))) : α :=
  if h : ∃ z, plusLab ws hE z = some ℓ then F h.choose else dflt

theorem ofPlusLab_spec {α : Type} (F : 𝒵 → α) (dflt : α) {z : 𝒵}
    {ℓ : Fin ps.length → Fin (textLabelCount (plusTDatum X R ex))} (h : plusLab ws hE z = some ℓ) :
    ofPlusLab ws hE F dflt ℓ = F z := by
  have hex : ∃ z, plusLab ws hE z = some ℓ := ⟨z, h⟩
  unfold ofPlusLab
  rw [dite_eq_left_of_eq_true (eq_true hex)]
  exact eq_of_plusLab_eq ws hE F hex.choose_spec h

/-- **The free labels of fixed words depend on the tuple only through the labels it names** (Lemma 14.55 (ML3)): two
tuples naming the same labels have the same free label of every word at every start or slot. -/
theorem plusFreeLabel_eq_of_lab (words : List GroupWordNode) (W : FreeGroup ℕ)
    (st : Fin (plusLayout (le_refl _) (plusX X R ex) ws hE words).starts ⊕
      ((plusTDatum X R ex).sortFrame (le_refl _) Finset.univ).Slot)
    (dflt : (s : Fin (plusLayout (le_refl _) (plusX X R ex) ws hE words).starts) →
      Fin (((plusTDatum X R ex).sortFrame (le_refl _) Finset.univ).size
        ((plusLayout (le_refl _) (plusX X R ex) ws hE words).code s)))
    {z z' : 𝒵} {ℓ : Fin ps.length → Fin (textLabelCount (plusTDatum X R ex))}
    (h : plusLab ws hE z = some ℓ) (h' : plusLab ws hE z' = some ℓ) :
    (plusLayout (le_refl _) (plusX X R ex) ws hE words).freeLabel W st dflt z =
      (plusLayout (le_refl _) (plusX X R ex) ws hE words).freeLabel W st dflt z' :=
  eq_of_plusLab_eq ws hE _ h h'

end SymPlGH.Paper.Section14Record
