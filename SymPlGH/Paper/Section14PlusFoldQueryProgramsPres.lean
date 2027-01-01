module

public import SymPlGH.Paper.Section14PlusFoldQueryProgramsLeafG
public import SymPlGH.Paper.Section14PlusFoldQueryProgramsSelMap
public import SymPlGH.Paper.Section14PlusFoldQueryProgramsReach
public import SymPlGH.Paper.Section14PlusStringPlus

/-!
# The data of the strings of `D⁺` at a closed text, and their sets preserved (proof of Lemma 14.36)

At a closed record of the run the data of the strings (`plusStrF`) are those of `plusStringReach` with the lists of
the leaves read in the group of the bijections of the strings (`plusLvG`) and the names `plusNu`. Their sets are
preserved by the operation `φ` of the datum (`plusStrF_pres`): for the class `none` they are empty
(`StringReach.stringSet_none_preserved`), for a class at a station by `plusStringSet_preserved`, the code of the
selected word commuting with `φ` on `Inv` (`plusSelCode_names_combine`, read along the inclusion of the group,
`selOf_hom`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH SymPlGH.Core SymPlGH.Record.Direct SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Odd.Record SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle SymPlGH.NativeOwner
  SymPlGH.Paper.Decorations SymPlGH.Paper.WireSystemRoute SymPlGH.Paper.Section14RecordKit SymPlGH.Paper.MovingNames

attribute [local instance] Classical.propDecidable

theorem selPosOf_congr {L : PlanarCounting.Statement.ExactFieldPresentation} {R : RecordDatum L} {sw sw' : SelWord R}
    {w : List (Fin R.letters)} (e : sw = sw') (h : sw.map Sigma.fst = w) (h' : sw'.map Sigma.fst = w) :
    selPosOf sw h = selPosOf sw' h' := by
  subst e
  rfl

/-- **The selected words give the codes**: two data with the same selected words of a node give the same code. -/
theorem plusSelCode_congr {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q}
    {R₀ : ResiduePalette P₀} {D : FramedProductData P₀ R₀}
    {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
      (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
    {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
      (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
    {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
    (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]
    (R : RouteTyping) (ex : List PlusKey) (Dg : RibbonDiagram) {m : ℕ} {G G' Nm : Type*} [Group G] [SMul G Nm]
    [Group G'] [SMul G' Nm] (lv : (Fin m → Fin (plusTDatum X R ex).slotWidth) → ℕ → G)
    (lv' : (Fin m → Fin (plusTDatum X R ex).slotWidth) → ℕ → G') (nu : ℕ → (Fin m → Fin (plusTDatum X R ex).slotWidth) → Nm)
    (letterOf : ℕ → Fin (2 * (routeKeyData X R).names.length))
    (slotOf : ∀ Y, Nm → ∀ l, Fin ((plusTDatum X R ex).readerCount ((routeLifted (plusTD X R ex)
      (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K) (routePerm X)).lo l (letterOf Y))))
    (Y : ℕ) (a : G) (a' : G') (ς : Equiv.Perm (ClassVariant D DL DR C)) (z : Fin m → Fin (plusTDatum X R ex).slotWidth)
    (e : stringSelOf Dg lv nu letterOf slotOf (plusStr_readerCount_dual X R ex) Y a z ς =
      stringSelOf Dg lv' nu letterOf slotOf (plusStr_readerCount_dual X R ex) Y a' z ς) :
    plusSelCode X R ex Dg lv nu letterOf slotOf Y a ς z = plusSelCode X R ex Dg lv' nu letterOf slotOf Y a' ς z := by
  funext j
  rw [plusSelCode_apply, plusSelCode_apply, selPosOf_congr e]

section Concrete

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]
  {period' : ℕ} {Cp : FramedCyclicPresentation D period'} (S : Section14Concrete X Cp)
  (Cp₀ : FramedCyclicPresentation D period) (finite : Cp₀.HasFiniteRawType)
  (hcoupon : PlusTDCouponsMemT X (routeTyping X) (concExtra X))

set_option quotPrecheck false
set_option hygiene false

/-- The typed datum of the expansion. -/
local notation "𝐓𝐃" => plusTDatum X (routeTyping X) (concExtra X)
/-- The twisted product of the slot permutations of the expansion by its lifts. -/
local notation "𝔊" => (𝐓𝐃).Perms ⋊[actHom (concHτ X).act (concHτ X).mul] Equiv.Perm (ClassVariant D DL DR C)
/-- The lifted letters of the expansion on the letters of its untyped datum. -/
local notation "𝐓𝐋𝐔" => routeLiftedU (plusTD X (routeTyping X) (concExtra X)) (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routePerm X) (plusCore X (routeTyping X) (concExtra X))
/-- The lifted letters of the expansion on the letters of its names. -/
local notation "𝐓𝐋" => routeLifted (plusTD X (routeTyping X) (concExtra X)) (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routePerm X)
/-- The global slots of the expansion. -/
local notation "𝐆𝐒" => Σ s, Fin ((𝐓𝐃).slots s)
/-- The operation of the datum. -/
local notation "𝛗" => plusDI_op X (routeTyping X) (concExtra X) Cp₀ finite hcoupon
/-- The group of the bijections of the strings. -/
local notation "𝐆" => plusG X (plusDI_hmal X (routeTyping X) (concExtra X) Cp₀ finite hcoupon)
  (plusDI_hfam X (routeTyping X) (concExtra X) Cp₀ finite hcoupon)
/-- The diagram of the record. -/
local notation "𝐃𝐠" => Record.ribbonDiagram (concreteCat X) (recordKit X Cp.tagPeriod) r

attribute [local instance] plusNameSMul

/-- **The action of the bijections of the strings on the names**: by their lists. -/
instance plusGAction : MulAction 𝐆 𝐆𝐒 :=
  MulAction.compHom 𝐆𝐒 ((listHom (concHτ X).act (concHτ X).mul).comp (𝐆).subtype)

variable (r : Record) {E : OExpr (plusRD X (routeTyping X) (concExtra X)).signature [] []} {ps : List ℕ}
  (hE : CExpr.expandVars (plusX X (routeTyping X) (concExtra X)) (runWs X Cp r) (runText X Cp r) =
    some (⟨[], [], E⟩, ps)) (words : List GroupWordNode)

/-- The layout of the text. -/
local notation "𝐋𝐚𝐲" => plusLayout (le_refl _) (plusX X (routeTyping X) (concExtra X)) (runWs X Cp r) hE words
/-- The starts and the fixed slots of the layout of the text. -/
local notation "𝒮" => Fin (𝐋𝐚𝐲).starts ⊕ ((𝐓𝐃).sortFrame (le_refl _) Finset.univ).Slot

variable (dflt : (s : Fin (𝐋𝐚𝐲).starts) → Fin (((𝐓𝐃).sortFrame (le_refl _) Finset.univ).size ((𝐋𝐚𝐲).code s)))
  (stS : ℕ → 𝒮) (c₀ : Fin (plusML X (routeTyping X) (concExtra X)).blocks)
  (letterOf : ℕ → Fin (2 * (routeKeyData X (routeTyping X)).names.length))
  (hx : ∀ Y l, (plusML X (routeTyping X) (concExtra X)).isLine ((𝐓𝐋).lo l (letterOf Y)))

/-- **The data of the strings of `D⁺` at a closed text**: the lists of the leaves in the group of the bijections of
the strings, the names `plusNu`. -/
abbrev plusStrF :=
  plusStringReach X (routeTyping X) (concExtra X) (𝐃𝐠) c₀
    (plusLvG X (plusDI_hmal X (routeTyping X) (concExtra X) Cp₀ finite hcoupon)
      (plusDI_hfam X (routeTyping X) (concExtra X) Cp₀ finite hcoupon) r hE)
    (plusNu X r hE words dflt stS) letterOf hx (plusSlotOfName X letterOf)

/-- The set `Inv` of the text. -/
local notation "𝐈𝐧𝐯" => plusInv (le_refl _) (plusX X (routeTyping X) (concExtra X)) (runWs X Cp r) hE words

include S in
/-- **The sets of the strings of `D⁺` at a closed text are preserved by the operation of the datum**, at every
station and every class. -/
theorem plusStrF_pres {x : Input D} {root : ℕ} (h : (S.pieces.run x).outcome = some (r, root)) (Y : ℕ) (a : 𝐆)
    (ς : Equiv.Perm (ClassVariant D DL DR C)) (ω : Equiv.Perm (ClassVariant D DL DR C) ×
      Fin (plusML X (routeTyping X) (concExtra X)).blocks)
    (hst : (plusStrF X Cp₀ finite hcoupon r hE words dflt stS c₀ letterOf hx).station ς ω)
    (H : Option (Fin (plusVisibleClasses X (routeTyping X) (concExtra X)).classes)) :
    PreservesRelation 𝛗 ((plusStrF X Cp₀ finite hcoupon r hE words dflt stS c₀ letterOf hx).stringSet 𝐈𝐧𝐯 Y a ς ω H) := by
  have hmal := plusDI_hmal X (routeTyping X) (concExtra X) Cp₀ finite hcoupon
  have hop := plusDI_hfam X (routeTyping X) (concExtra X) Cp₀ finite hcoupon
  cases H with
  | none => exact StringReach.stringSet_none_preserved _ (fun _ => rfl) 𝛗 _ Y a ς ω
  | some cl =>
    obtain ⟨ω₁, cc⟩ := ω
    obtain ⟨rfl, hω⟩ := hst
    have hInv : PreservesRelation 𝛗 𝐈𝐧𝐯 := plusInv_preserved (le_refl _) _ _ hE hmal hop words
    have key : ∀ z, 𝐈𝐧𝐯 z →
        plusSelCode X (routeTyping X) (concExtra X) (𝐃𝐠) (plusLvG X hmal hop r hE) (plusNu X r hE words dflt stS)
          letterOf (plusSlotOfName X letterOf) Y a ω₁ z =
        plusSelCode X (routeTyping X) (concExtra X) (𝐃𝐠) (plusLv X r hE) (plusNu X r hE words dflt stS)
          letterOf (plusSlotOfName X letterOf) Y (a : 𝔊) ω₁ z := fun z hz =>
      plusSelCode_congr X (routeTyping X) (concExtra X) (𝐃𝐠) _ _ _ letterOf _ Y a (a : 𝔊) ω₁ z
        (selOf_hom (T := 𝐓𝐋) (𝐃𝐠) (plusLvG X hmal hop r hE) (plusLv X r hE) (plusNu X r hE words dflt stS) letterOf
          (plusSlotOfName X letterOf) (plusStr_readerCount_dual X (routeTyping X) (concExtra X)) (𝐆).subtype
          (fun _ _ => rfl) z (fun Y c ch => (plusLvG_bSlot X S hmal hop r hE words h hz Y c ch).symm) Y a ω₁).symm
    refine plusStringSet_preserved (Dg := 𝐃𝐠) (c₀ := c₀) (lv := plusLvG X hmal hop r hE)
      (nu := plusNu X r hE words dflt stS) (letterOf := letterOf) (hx := hx) (slotOf := plusSlotOfName X letterOf)
      Cp₀ finite hcoupon 𝐈𝐧𝐯 hInv Y a ω₁ cc hω cl
      (plusSelCode X (routeTyping X) (concExtra X) (𝐃𝐠) (plusLvG X hmal hop r hE) (plusNu X r hE words dflt stS)
        letterOf (plusSlotOfName X letterOf) Y a ω₁) (fun z₁ z₂ z₃ h₁ h₂ h₃ => ?_)
      (fun z _ => plusSelCode_def X (routeTyping X) (concExtra X) (𝐃𝐠) _ _ letterOf _ Y a ω₁ z)
    rw [key _ (hInv _ _ _ h₁ h₂ h₃), key _ h₁, key _ h₂, key _ h₃]
    obtain ⟨aS, haS, hca⟩ := a.2
    exact plusSelCode_names_combine X r hE words dflt letterOf stS (lemma_14_54_ML3_words X S h) hmal hop Y (a : 𝔊)
      ω₁ ⟨aS, haS, hca⟩ z₁ z₂ z₃ h₁ h₂ h₃

end Concrete

end SymPlGH.Paper.Section14Record
