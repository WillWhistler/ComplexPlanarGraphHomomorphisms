module

public import SymPlGH.Paper.Section14RecordPlusDatumData
public import SymPlGH.Paper.Section14RecordTableInterface

/-!
# The data of the expansion fixed with `W`

`plusDataAt X R ex` is the data of the expansion of the closed diagram at the entrance `X` of the route and the typing
`R`
(Section 14.10, 'The expansion of the closed diagram', 'Lifts and names', 'The table'):

* the field of the letters of the route with its complex embedding, the datum of the expansion with its laws
  (`plusRD_laws`) and the expansion of its letters (`plusX`);
* the lists: the slot permutations of the datum of the typed names, with their code among the labels of the text;
* the record of a closed expression: its lifted record over the typed datum at the root lift `1`, with the twisted
  resolutions (Section 14.10, 'Lifts and names'), which sums to its value (`routeLiftRecord_sum`);
* the numbers of the family: the slots of all sorts of the typed datum, in their global numbering; a label at a leaf
  is decoded as the slot images of its list, a bijection of the numbers; a label at the start of a run on a letter as
  the global slot of the principal slot of its reader, read on the typed letter at the lift `1`.

`plusEntrance C` is the entrance of the route at an even datum of finite raw type with a conjugation with roots.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Record
  SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle SymPlGH.NativeOwner

attribute [local instance] PlanarCounting.Statement.ExactFieldPresentation.numberField

/-! ## The slot images of a list -/

theorem slotBlock_bijective {L : PlanarCounting.Statement.ExactFieldPresentation} (RD : RecordDatum L)
    (g : RD.Perms) : Function.Bijective (RD.slotBlock (le_refl RD.slotWidth) g) := by
  have h : RD.slotBlock (le_refl RD.slotWidth) g = ((Fintype.equivFin (Σ s, Fin (RD.slots s))).symm.trans
      ((Equiv.sigmaCongrRight fun s => g s).trans (Fintype.equivFin (Σ s, Fin (RD.slots s))))) := by
    funext p
    exact Fin.ext rfl
  rw [h]
  exact Equiv.bijective _

section Route

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]
  (R : RouteTyping) (ex : List PlusKey)

/-- **The typed letter of a letter of the datum at the lift `1`.** -/
abbrev plusLift (b : Fin (plusRD X R ex).letters) : Fin (plusTDatum X R ex).letters :=
  (routeLifted (plusTD X R ex) (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K) (routePerm X)).lo 1
      b

/-- **The typed datum of the expansion has a slot**: the slots of the sort of a typed letter are the points of a code
of the frame. -/
theorem plusTD_slotWidth_pos : 0 < (plusTDatum X R ex).slotWidth := by
  have ha : 0 < 2 * (routeKeyData X R).names.length := by
    have := routeNames_pos X R
    omega
  let b := plusLift X R ex ⟨0, ha⟩
  have hs : 0 < (plusTDatum X R ex).slots ((plusTDatum X R ex).letterSort b) := by
    show 0 < (plusTD X R ex).family.slotCount (plusTD X R ex).sort ((plusTD X R ex).letterSort (nameOf b) (orientOf b))
    rw [(plusTD X R ex).full]
    refine Fintype.card_pos_iff.mpr ?_
    change Nonempty ((routeCodes X).X (LocalCode.forget _))
    exact routeX_nonempty X _
  exact lt_of_lt_of_le hs ((plusTDatum X R ex).slots_le_slotWidth _)

/-- **The readers of a letter of the datum have room among the labels.** -/
theorem plusReaders_le (a : Fin (plusRD X R ex).letters) :
    (plusRD X R ex).readerCount a ≤ textLabelCount (plusTDatum X R ex) := by
  have h := readerCount_le_textLabelCount (plusTDatum X R ex) (plusLift X R ex a)
  rwa [plusTD_readerCount_lifted X R ex (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K)
    (routePerm X) 1 a] at h

/-- **The decoder of a label at a leaf**: the slot images of the list it codes, a bijection of the numbers. -/
def plusDecodeLeaf (a : Fin (textLabelCount (plusTDatum X R ex))) :
    Option (Fin (plusTDatum X R ex).slotWidth → Fin (plusTDatum X R ex).slotWidth) :=
  if h : ∃ g, textLabelCode (plusTDatum X R ex) g = a then
    some ((plusTDatum X R ex).slotBlock (le_refl _) (Classical.choose h))
  else none

theorem plusDecodeLeaf_eq {a : Fin (textLabelCount (plusTDatum X R ex))} {t : Fin (plusTDatum X R ex).slotWidth →
    Fin (plusTDatum X R ex).slotWidth} (h : plusDecodeLeaf X R ex a = some t) :
    ∃ g, textLabelCode (plusTDatum X R ex) g = a ∧ (plusTDatum X R ex).slotBlock (le_refl _) g = t := by
  unfold plusDecodeLeaf at h
  split_ifs at h with hg
  exact ⟨_, Classical.choose_spec hg, Option.some.inj h⟩

theorem plusDecodeLeaf_bijective (a : Fin (textLabelCount (plusTDatum X R ex)))
    (t : Fin (plusTDatum X R ex).slotWidth → Fin (plusTDatum X R ex).slotWidth) (h : plusDecodeLeaf X R ex a = some t) :
    Function.Bijective t := by
  obtain ⟨g, -, rfl⟩ := plusDecodeLeaf_eq X R ex h
  exact slotBlock_bijective _ g

theorem plusDecodeLeaf_injective (a a' : Fin (textLabelCount (plusTDatum X R ex)))
    (t : Fin (plusTDatum X R ex).slotWidth → Fin (plusTDatum X R ex).slotWidth) (h : plusDecodeLeaf X R ex a = some t)
    (h' : plusDecodeLeaf X R ex a' = some t) : a = a' := by
  obtain ⟨g, rfl, hg⟩ := plusDecodeLeaf_eq X R ex h
  obtain ⟨g', rfl, hg'⟩ := plusDecodeLeaf_eq X R ex h'
  rw [(plusTDatum X R ex).slotBlock_injective (le_refl _) (hg.trans hg'.symm)]

/-- **The decoder of a label at the start of a run on a letter**: the global slot of the principal slot of its reader,
read on the typed letter at the lift `1`. -/
def plusDecodeStart (b : Fin (plusRD X R ex).letters) (i : Fin (textLabelCount (plusTDatum X R ex))) :
    Option (Fin (plusTDatum X R ex).slotWidth) :=
  if h : i.val < (plusTDatum X R ex).readerCount (plusLift X R ex b) then
    some ((plusTDatum X R ex).globalSlot ⟨(plusTDatum X R ex).letterSort (plusLift X R ex b),
      (plusTDatum X R ex).readerSlot (plusLift X R ex b) ⟨i.val, h⟩⟩)
  else none

theorem plusDecodeStart_injective (b : Fin (plusRD X R ex).letters) (i i' : Fin (textLabelCount (plusTDatum X R ex)))
    (t : Fin (plusTDatum X R ex).slotWidth) (h : plusDecodeStart X R ex b i = some t)
    (h' : plusDecodeStart X R ex b i' = some t) : i = i' := by
  unfold plusDecodeStart at h h'
  split_ifs at h h' with hi hi'
  have e := (plusTDatum X R ex).globalSlot_injective ((Option.some.inj h).trans (Option.some.inj h').symm)
  have e2 := eq_of_heq (Sigma.mk.inj_iff.mp e).2
  have hv : ∀ (j : Fin ((plusTDatum X R ex).readerCount (plusLift X R ex b))),
      ((plusTDatum X R ex).readerSlot (plusLift X R ex b) j).val = j.val := fun _ => rfl
  have := congrArg Fin.val e2
  rw [hv, hv] at this
  exact Fin.ext this

/-- **The record of a closed expression of the expansion**: its lifted record over the typed datum at the root lift
`1`, with the twisted resolutions (Section 14.10, 'Lifts and names'). -/
def plusRecord (E : SymPlGH.Evaluation.Odd.Record.Expr (plusRD X R ex).signature [] [])
    (ℓ : SymPlGH.Evaluation.Odd.Record.Expr.Labels (plusTDatum X R ex).Perms (fun a => (plusRD X R ex).readerCount a)
        E) :
    (routeLetters X).K.K :=
  routeLiftRecord (plusTD X R ex) (routePerm X) (plusTD_laws X R ex) (plusCore X R ex)
    (twistedResolution (plusTDatum X R ex) (plusTwist X R ex)) (fun a => (plusRD X R ex).readerCount a)
    (fun l a => plusTD_readerCount_lifted X R ex _ _ _ l a) 1 E ℓ

/-- **The record of a closed expression sums to its value** (Section 14.10, 'Lifts and names'). -/
theorem plusRecord_sum (E : SymPlGH.Evaluation.Odd.Record.Expr (plusRD X R ex).signature [] []) :
    ∑ ℓ, plusRecord X R ex E ℓ =
      SymPlGH.Evaluation.Odd.Record.Expr.value (plusRD X R ex).letterDim (plusRD X R ex).signatureMat E () () :=
  routeLiftRecord_sum (plusTD X R ex) (routePerm X) (plusTD_laws X R ex) (plusCore X R ex)
    (twistedResolution (plusTDatum X R ex) (plusTwist X R ex))
    (twistedResolution_complete (plusTD_laws X R ex) (plusTwist_laws X R ex)) _ _ 1 E

/-- **The data of the expansion at the entrance of the route** (Section 14.10). -/
def plusDataAt : PlusData where
  L := (routeLetters X).K
  numberField := inferInstance
  ι := (routeLetters X).K.complexEmbedding
  R := plusRD X R ex
  laws := plusRD_laws X R ex
  X := plusX X R ex
  lists := (plusTDatum X R ex).Perms
  labels := textLabelCount (plusTDatum X R ex)
  code := textLabelCode (plusTDatum X R ex)
  readers a := (plusRD X R ex).readerCount a
  readers_le := plusReaders_le X R ex
  recOf := plusRecord X R ex
  recOf_sum := plusRecord_sum X R ex
  numbers := (plusTDatum X R ex).slotWidth
  numbers_pos := plusTD_slotWidth_pos X R ex
  decodeLeaf := plusDecodeLeaf X R ex
  decodeLeaf_bijective := plusDecodeLeaf_bijective X R ex
  decodeLeaf_injective := plusDecodeLeaf_injective X R ex
  decodeStart := plusDecodeStart X R ex
  decodeStart_injective := plusDecodeStart_injective X R ex

end Route

/-! ## The data at an even datum -/

/-- **The entrance of the route at an even datum**, chosen (`exists_evenRouteEntrance`). -/
def plusEntrance {n : ℕ} {P : Presentation n n} {R : ResiduePalette P} {D : FramedProductData P R} {period : ℕ}
    (C : FramedCyclicPresentation D period) (even : FramedCyclicPresentation.IsEvenDatum D period)
    (raw : C.HasFiniteRawType) (roots : D.ConjugationRoots) : EvenRouteEntrance D C :=
  Classical.choice (exists_evenRouteEntrance C even raw roots).2

end SymPlGH.Paper.Section14Record
