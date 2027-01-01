module

public import SymPlGH.Paper.Section14PlusKeyDiscZCongOn
public import SymPlGH.Paper.Section14PlusKeyDiscZPres

/-!
# The ring argument with the block identity as its hypothesis

The ring only needs the compatibility of the encoded labels with the operation.
This is enough both to preserve the support and to show that the direction code
is a congruence on that support.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Paper.StepsDiscs
open Matrix SymPlGH.Record.Direct SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Odd.Record SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle SymPlGH.NativeOwner
  SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Odd.Typed SymPlGH.Paper.StepsDirections SymPlGH.Paper.MovingNames
open SymPlGH.Problem.CaiChen SymPlGH.Evaluation.Summation SymPlGH.Complexity.Structured
open SymPlGH.Paper.Decorations SymPlGH.Paper.Section14RecordKit
open SymPlGH.Core (LabelCongruence)

attribute [local instance] Classical.propDecidable


open SymPlGH.Paper.StepsRing SymPlGH.Statement
open scoped BigOperators ComplexOrder
attribute [local instance] SymPlGH.Evaluation.Odd.Record.Expr.labelsFintype

section Ring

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

/-- The section of the field of the letters. -/
local notation "𝐟" => rangeSection (routeLetters X).K
/-- The conjugation of the field of the letters. -/
local notation "𝐜" => starRingEnd (routeLetters X).K.K
/-- The lifted letters of the expansion on the letters of its untyped datum. -/
local notation "𝐓𝐋𝐔" => routeLiftedU (plusTD X R ex) (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routePerm X) (plusCore X R ex)
/-- The readers of the typed letters at the lifts. -/
local notation "𝐡𝐫" => fun l a => plusTD_readerCount_lifted X R ex (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routePerm X) l a
/-- The readers of the untyped letters. -/
local notation "𝐫𝐝" => fun a => (plusRD X R ex).readerCount a
/-- The code legs of the typed datum of the expansion on its slots. -/
local notation "𝐂𝐋" => RecordCodeLegs.ofSlots (plusTDatum X R ex) (le_refl _) (plusTD_laws X R ex)


set_option maxHeartbeats 4000000 in
/-- Lemma 14.55 with the block condition directly at the encoded labels. -/
theorem lemma_14_55_expansion_comm (Cp : FramedCyclicPresentation D period) (finite : Cp.HasFiniteRawType)
    (hcoupon : PlusTDCouponsMemT X R ex)
    {op : Fin (plusTDatum X R ex).slotWidth → Fin (plusTDatum X R ex).slotWidth → Fin (plusTDatum X R ex).slotWidth →
      Fin (plusTDatum X R ex).slotWidth}
    (hmal : IsMalTsev op)
    (ws : WordProgram) {c : CExpr (plusRD X R ex).signature} {E : Expr (plusRD X R ex).signature [] []} {ps : List ℕ}
    (hE : CExpr.expandVars (plusX X R ex) ws c = some (⟨[], [], E⟩, ps)) (words : List GroupWordNode)
    (r : Equiv.Perm (ClassVariant D DL DR C)) {ω : Fin (plusML X R ex).blocks}
    (hreach : (𝐓𝐋𝐔).Reached (plusML X R ex) r ω)
    {u v : List (Fin (plusRD X R ex).letters)} (Dd : Expr (routeSignatureM (plusCore X R ex) 𝐟 𝐜) u v)
    (lab : (Fin (∑ j, (𝐓𝐋𝐔).textWidth (plusTD_laws X R ex) (le_refl _) E (CExpr.selectOf (plusX X R ex) ws hE) j) →
      Fin (plusTDatum X R ex).slotWidth) → Expr.Labels (plusTDatum X R ex).Perms (𝐫𝐝) Dd)

    (hcomm : Comm3 (BlockRel (code := textLabelCode (plusTDatum X R ex)) (𝐂𝐋) op)
      (fun z => kenc (𝐓𝐋𝐔) (textLabelCode (plusTDatum X R ex)) (plusReaders_le X R ex) r Dd (lab z))
      (combineTuple op) (plusInv (le_refl _) (plusX X R ex) ws hE words)) :
    ∃ (m : ℕ) (Υ : (Fin m → Fin (plusTDatum X R ex).slotWidth) → (routeLetters X).K.K)
      (ρ : (Fin (∑ j, (𝐓𝐋𝐔).textWidth (plusTD_laws X R ex) (le_refl _) E (CExpr.selectOf (plusX X R ex) ws hE) j) →
          Fin (plusTDatum X R ex).slotWidth) →
        (Fin (∑ j, (𝐓𝐋𝐔).textWidth (plusTD_laws X R ex) (le_refl _) E (CExpr.selectOf (plusX X R ex) ws hE) j) →
          Fin (plusTDatum X R ex).slotWidth) → Fin m → Fin (plusTDatum X R ex).slotWidth),
      (Υ = 0 ∨ Υ ∈ (twPlanarFamily (𝐂𝐋) (plusTwist X R ex) (plusAct X R ex)).scaled.functions m) ∧
      (∀ t, 0 ≤ (routeLetters X).K.complexEmbedding (Υ t)) ∧
      (∀ z₁ z₂ z₃ z₁' z₂' z₃', plusInv (le_refl _) (plusX X R ex) ws hE words z₁ →
        plusInv (le_refl _) (plusX X R ex) ws hE words z₂ → plusInv (le_refl _) (plusX X R ex) ws hE words z₃ →
        plusInv (le_refl _) (plusX X R ex) ws hE words z₁' → plusInv (le_refl _) (plusX X R ex) ws hE words z₂' →
        plusInv (le_refl _) (plusX X R ex) ws hE words z₃' →
        ρ (combineTuple op z₁ z₂ z₃) (combineTuple op z₁' z₂' z₃') =
          combineTuple op (ρ z₁ z₁') (ρ z₂ z₂') (ρ z₃ z₃')) ∧
      ∀ z z', plusInv (le_refl _) (plusX X R ex) ws hE words z → plusInv (le_refl _) (plusX X R ex) ws hE words z' →
        (discP (𝐓𝐋𝐔) (plusTD_laws X R ex) (routeMatM (plusCore X R ex) 𝐟 𝐜) (plusTwist X R ex) (𝐫𝐝) (𝐡𝐫)
            (plusML X R ex) r ω Dd (lab z) *
          discP (𝐓𝐋𝐔) (plusTD_laws X R ex) (routeMatM (plusCore X R ex) 𝐟 𝐜) (plusTwist X R ex) (𝐫𝐝) (𝐡𝐫)
            (plusML X R ex) r ω Dd (lab z')).trace =
          (routeLetters X).K.complexEmbedding (Υ (ρ z z')) := by
  obtain ⟨W, pos, hlift, hline, hω⟩ := hreach
  subst hlift
  obtain ⟨Υ, ρ, h₁, h₂, h₃, h₄⟩ := lemma_14_55_route (plusTD X R ex) 𝐟 𝐜 (routePerm X) (plusTD_laws X R ex) (𝐂𝐋) (plusCore X R ex) (plusRD_laws X R ex)
    (plusTwist X R ex) (plusAct X R ex) (𝐫𝐝) (𝐡𝐫) (textLabelCode (plusTDatum X R ex)) (plusReaders_le X R ex)
    (plusLoopCaps X R ex) (plusTwist_lawsAct X R ex)
    (plusTD_twistsLetters X R ex (routePerm X) (fun _ => rfl) (tablePerm_dual D DL DR C X.fixed X.finite))
    (tablePerm_dual D DL DR C X.fixed X.finite) (plusCore_rangeSection X R ex) (plusTD_rangeSection X R ex)
    (RingHom.id _) (fun _ => rfl) (plusTypedCouponsOf X R ex) (readerCount_le_textLabelCount (plusTDatum X R ex))
    (plusFamily_rays_finite Cp finite hcoupon _) (plusML X R ex) W pos hline hω Dd (malTsev_idem hmal)
    (plusInv (le_refl _) (plusX X R ex) ws hE words) lab hcomm
  exact ⟨_, Υ, ρ, h₁, h₂, h₃, h₄⟩

end Ring

section Keys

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

/-- The section of the field of the letters. -/
local notation "𝐟" => rangeSection (routeLetters X).K
/-- The conjugation of the field of the letters. -/
local notation "𝐜" => starRingEnd (routeLetters X).K.K
/-- The lifted letters of the expansion of the run on the letters of its untyped datum. -/
local notation "𝐓𝐋𝐔" => routeLiftedU (plusTD X (routeTyping X) (concExtra X)) (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routePerm X) (plusCore X (routeTyping X) (concExtra X))
/-- The readers of the letters of the untyped datum. -/
local notation "𝐫𝐝" => fun a => (plusRD X (routeTyping X) (concExtra X)).readerCount a
/-- The readers of the typed letters at the lifts. -/
local notation "𝐡𝐫" => fun l a => plusTD_readerCount_lifted X (routeTyping X) (concExtra X)
  (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K) (routePerm X) l a
local notation "𝐦𝐌" => routeMatM (plusCore X (routeTyping X) (concExtra X)) 𝐟 𝐜
local notation "𝐥𝐰" => plusTD_laws X (routeTyping X) (concExtra X)
local notation "𝐀" => plusTwist X (routeTyping X) (concExtra X)
local notation "𝐌" => plusML X (routeTyping X) (concExtra X)
local notation "𝐌𝐋" => plusMLs X (routeTyping X) (concExtra X)
local notation "𝐕" => ClassVariant D DL DR C
local notation "𝐔" => plusRD X (routeTyping X) (concExtra X)
local notation "𝐏" => (plusTDatum X (routeTyping X) (concExtra X)).Perms
/-- The slot width of the expansion of the run. -/
local notation "𝐝" => (plusTDatum X (routeTyping X) (concExtra X)).slotWidth

local notation "𝐓𝐃" => plusTDatum X (routeTyping X) (concExtra X)
local notation "𝐂𝐋" => RecordCodeLegs.ofSlots (𝐓𝐃) (le_refl _) (𝐥𝐰)

variable {X} in
/-- Compatibility of the labels of a key with the slot operation. -/
def PlusKeyComm {ws : WordProgram} {c : CExpr (𝐔).signature} {r₀ : Record}
    {t : ClosedTextOn X ws c} {words : List GroupWordNode}
    (φ : Fin 𝐝 → Fin 𝐝 → Fin 𝐝 → Fin 𝐝) (K : PlusKeyDiscZOn X r₀ t words) : Prop :=
  Comm3 (BlockRel (code := textLabelCode 𝐓𝐃) (𝐂𝐋) φ)
    (fun z => kenc (𝐓𝐋𝐔) (textLabelCode 𝐓𝐃) (plusReaders_le X (routeTyping X) (concExtra X))
      K.lift ((𝐔).toMirrors K.expr) ((𝐔).labelsToMirrors K.expr (K.labZ z)))
    (combineTuple φ) (plusInv (le_refl _) (plusX X (routeTyping X) (concExtra X)) ws t.hE words)

variable {X} in
/-- The geometry, selection and label agreement of a key. -/
structure PlusKeyGeom {ws : WordProgram}
    {c : CExpr (plusRD X (routeTyping X) (concExtra X)).signature} {r₀ : Record}
    {t : ClosedTextOn X ws c} {words : List GroupWordNode}
    (K : PlusKeyDiscZOn X r₀ t words) (N : ℕ) : Prop where
  reach : (𝐓𝐋𝐔).Reached (𝐌) K.lift K.station
  port_le : K.u.length ≤ N
  lines : ∀ tw : TSel (𝐫𝐝), tw.letters = K.v →
    ∀ y ∈ (𝐓𝐋𝐔).selWord (𝐫𝐝) (𝐡𝐫) tw (leftLift (𝐓𝐋𝐔).σ K.v K.lift), (𝐌).isLine y.1
  names : ∀ z ℓ, plusLab ws t.hE z = some ℓ → K.labZ z = K.labK ℓ ∧ K.frontZ z = K.frontK ℓ
  selected : ∀ z, plusInv (le_refl _) (plusX X (routeTyping X) (concExtra X)) ws t.hE words z →
    SelectedIn (𝐥𝐰) ((𝐓𝐋𝐔).typedVal (𝐥𝐰) (𝐦𝐌) (𝐀) (𝐫𝐝) (𝐡𝐫) (leftLift (𝐓𝐋𝐔).σ K.u K.lift) K.lift
        ((𝐔).toMirrors K.expr) ((𝐔).labelsToMirrors K.expr (K.labZ z)) 1 1)
      ((𝐓𝐋𝐔).selWord (𝐫𝐝) (𝐡𝐫) (K.frontZ z) (leftLift (𝐓𝐋𝐔).σ K.v K.lift))


set_option maxHeartbeats 5000000 in
/-- The support and direction conclusions follow from the same ring of four discs. -/
theorem plusKeyZOn_text_pres_congr_comm {words : List GroupWordNode} (Cf : FramedCyclicPresentation D period)
    (finite : Cf.HasFiniteRawType) (N : ℕ) {φ : Fin 𝐝 → Fin 𝐝 → Fin 𝐝 → Fin 𝐝} (hmal : IsMalTsev φ)
    (hfam : PlusFamilyOp X (routeTyping X) (concExtra X) (le_refl _) φ) {r₀ : Record} {ws : WordProgram}
    {c : CExpr (𝐔).signature} {t : ClosedTextOn X ws c} (K : PlusKeyDiscZOn X r₀ t words)
    (F : PlusKeyGeom K N) (hcomm : PlusKeyComm φ K) :
    PreservesRelation φ (fun z => plusInv (le_refl _) (plusX X (routeTyping X) (concExtra X)) ws t.hE words z ∧
        ∃ ℓ, plusLab ws t.hE z = some ℓ ∧ K.val ℓ ≠ 0) ∧
    LabelCongruence φ (fun z => plusInv (le_refl _) (plusX X (routeTyping X) (concExtra X)) ws t.hE words z ∧
        ∃ ℓ, plusLab ws t.hE z = some ℓ ∧ K.val ℓ ≠ 0)
      (fun z => (plusLab ws t.hE z).elim 0
        fun ℓ => dirCodeSucc (plusDir X Cf finite N)
          (Expr.top ((𝐔).toMirrors K.expr) ((𝐔).labelsToMirrors K.expr (K.labK ℓ))) (K.val ℓ)) := by
  set Kk := K with hKk
  set Inv := plusInv (le_refl _) (plusX X (routeTyping X) (concExtra X)) ws t.hE words with hInvDef
  set labM : t.Tuple → Expr.Labels 𝐏 (𝐫𝐝) ((𝐔).toMirrors Kk.expr) :=
    fun z => (𝐔).labelsToMirrors Kk.expr (Kk.labZ z) with hlabM
  set 𝔓 := fun z => discP (𝐓𝐋𝐔) (𝐥𝐰) (𝐦𝐌) (𝐀) (𝐫𝐝) (𝐡𝐫) (𝐌) Kk.lift Kk.station ((𝐔).toMirrors Kk.expr) (labM z)
    with h𝔓
  set val := fun z => stationRow (𝐌𝐋) (𝐓𝐋𝐔) (𝐦𝐌) (𝐀) (𝐫𝐝) (𝐡𝐫) Kk.lift ((𝐔).toMirrors Kk.expr) (labM z)
    (Kk.frontZ z) (Kk.frontZ_letters z) Kk.station with hval
  set top := fun z => Expr.top ((𝐔).toMirrors Kk.expr) (labM z) with htop
  obtain ⟨m, Υ, ρ, h₁, h₂, h₃, h₄⟩ := lemma_14_55_expansion_comm Cf finite
    (plusTD_couponsMem X (routeBlocks X) (routeBanks X)) hmal ws t.hE words Kk.lift
    F.reach ((𝐔).toMirrors Kk.expr) labM hcomm
  let Rg : RingData (twPlanarFamily (RecordCodeLegs.ofSlots (plusTDatum X (routeTyping X) (concExtra X)) (le_refl _)
      (𝐥𝐰)) (𝐀) (plusAct X (routeTyping X) (concExtra X))) (op := φ) Inv 𝔓
      (routeLetters X).K.complexEmbedding m := ⟨Υ, ρ, h₁, h₂, h₃, h₄⟩
  have finite' := plusFamily_rays_finite Cf finite (plusTD_couponsMem X (routeBlocks X) (routeBanks X)) (𝐝 * 𝐝)
  have hInv : PreservesRelation φ Inv := plusInv_preserved (le_refl _) _ _ t.hE hmal hfam words
  have pos : ∀ z, Inv z → SymPlGH.Evaluation.Odd.Overlap.IsGram (𝔓 z) := fun z _ =>
    discP_isGram (𝐓𝐋𝐔) (𝐥𝐰) (𝐦𝐌) (𝐀) (𝐫𝐝) (𝐡𝐫) (𝐌) Kk.lift Kk.station _ (labM z)
  have hL : ∀ g, ValOpLink (K := (routeLetters X).K.K) (fun z => Inv z ∧ top z = g) val 𝔓 := fun g =>
    stationRow_valOpLink₂ (𝐓𝐋𝐔) (𝐦𝐌) (𝐀) (𝐫𝐝) (𝐡𝐫) (𝐌𝐋) (plusTwist_laws X (routeTyping X) (concExtra X))
      Kk.lift Kk.station ((𝐔).toMirrors Kk.expr) (fun z => Inv z ∧ top z = g) labM g
      (fun z hz => hz.2) Kk.frontZ Kk.frontZ_letters (fun z => F.lines (Kk.frontZ z) (Kk.frontZ_letters z))
      (fun z hz => F.selected z hz.1)
  have hpres := discSupport_preserved finite' hfam hInv pos Rg
  have hvalK : ∀ z ℓ, plusLab ws t.hE z = some ℓ → val z = Kk.val ℓ := by
    intro z ℓ hn
    obtain ⟨h1, h2⟩ := F.names z ℓ hn
    simp only [hval, hlabM, PlusKeyDiscZOn.val]
    rw [h1]
    exact stationRow_front_congr X _ _ h2 _ _ _
  have hiff : ∀ z, (Inv z ∧ ∃ ℓ, plusLab ws t.hE z = some ℓ ∧ Kk.val ℓ ≠ 0) ↔
      discSupport Inv 𝔓 z := by
    intro z
    constructor
    · rintro ⟨hz, ℓ, hn, hv⟩
      refine ⟨hz, ((hL (top z)).ne z ⟨hz, rfl⟩).mp ?_⟩
      rw [hvalK z ℓ hn]
      exact hv
    · rintro ⟨hz, hp⟩
      obtain ⟨ℓ, hℓ⟩ := plusLab_isSome ws t.hE words hz
      refine ⟨hz, ℓ, hℓ, ?_⟩
      rw [← hvalK z ℓ hℓ]
      exact ((hL (top z)).ne z ⟨hz, rfl⟩).mpr hp

  refine ⟨?_, ?_⟩
  · intro z₁ z₂ z₃ h₁' h₂' h₃'
    exact (hiff _).mpr (hpres _ _ _ ((hiff z₁).mp h₁') ((hiff z₂).mp h₂') ((hiff z₃).mp h₃'))
  have hlink := link_of_valOpLink finite' pos Rg val top hL
  have hx : ∀ z, lineDir (routeLetters X).K.K (val z) ∈ Set.range (plusDir X Cf finite N) := fun z =>
    plusDir_spec X Cf finite N Kk.lift Kk.expr (Kk.labZ z) F.port_le (Kk.frontZ z) (Kk.frontZ_letters z)
      (F.lines (Kk.frontZ z) (Kk.frontZ_letters z)) Kk.station
  have hcode : ∀ z z', discSupport Inv 𝔓 z → discSupport Inv 𝔓 z' →
      (dirCodeSucc (plusDir X Cf finite N) (top z) (val z) = dirCodeSucc (plusDir X Cf finite N) (top z') (val z') ↔
        top z = top z' ∧ lineDir (routeLetters X).K.K (val z) = lineDir (routeLetters X).K.K (val z')) :=
    fun z z' _ _ => dirCodeSucc_eq_iff (plusDir_injective X Cf finite N) (hx z) (hx z')
  have hTop : LabelCongruence φ (discSupport Inv 𝔓) top :=
    top_labelCongruence_of_comm3 (𝐓𝐋𝐔) (textLabelCode 𝐓𝐃) (plusReaders_le X (routeTyping X) (concExtra X))
      (𝐂𝐋) φ Kk.lift ((𝐔).toMirrors Kk.expr) labM Inv hcomm (discSupport Inv 𝔓) (fun _ hz => hz.1)
  have main := code_congruence finite' hfam hInv pos Rg val top (dirCodeSucc (plusDir X Cf finite N)) hcode hlink
    hTop
  refine labelCongruence_transport main (fun z hz => (hiff z).mp hz) (fun z hz => hz.1) hInv ?_
  intro z hz
  obtain ⟨ℓ, hℓ⟩ := plusLab_isSome ws t.hE words hz
  rw [hℓ]
  change dirCodeSucc (plusDir X Cf finite N) (Expr.top ((𝐔).toMirrors Kk.expr)
    ((𝐔).labelsToMirrors Kk.expr (Kk.labK ℓ))) (Kk.val ℓ) = _
  rw [← hvalK z ℓ hℓ]
  simp only [htop, hlabM]
  rw [(F.names z ℓ hℓ).1]
  rfl

/-- The set of a key is preserved under the slot operation. -/
theorem plusKeyZOn_text_preserved_comm {words : List GroupWordNode} (Cf : FramedCyclicPresentation D period)
    (finite : Cf.HasFiniteRawType) (N : ℕ) {φ : Fin 𝐝 → Fin 𝐝 → Fin 𝐝 → Fin 𝐝} (hmal : IsMalTsev φ)
    (hfam : PlusFamilyOp X (routeTyping X) (concExtra X) (le_refl _) φ) {r₀ : Record} {ws : WordProgram}
    {c : CExpr (𝐔).signature} {t : ClosedTextOn X ws c} (K : PlusKeyDiscZOn X r₀ t words)
    (F : PlusKeyGeom K N) (hcomm : PlusKeyComm φ K) :
    PreservesRelation φ (fun z => plusInv (le_refl _) (plusX X (routeTyping X) (concExtra X)) ws t.hE words z ∧
        ∃ ℓ, plusLab ws t.hE z = some ℓ ∧ K.val ℓ ≠ 0) :=
  (plusKeyZOn_text_pres_congr_comm X Cf finite N hmal hfam K F hcomm).1

/-- The code of the direction on that set is a label congruence. -/
theorem plusKeyZOn_text_congruence_comm {words : List GroupWordNode} (Cf : FramedCyclicPresentation D period)
    (finite : Cf.HasFiniteRawType) (N : ℕ) {φ : Fin 𝐝 → Fin 𝐝 → Fin 𝐝 → Fin 𝐝} (hmal : IsMalTsev φ)
    (hfam : PlusFamilyOp X (routeTyping X) (concExtra X) (le_refl _) φ) {r₀ : Record} {ws : WordProgram}
    {c : CExpr (𝐔).signature} {t : ClosedTextOn X ws c} (K : PlusKeyDiscZOn X r₀ t words)
    (F : PlusKeyGeom K N) (hcomm : PlusKeyComm φ K) :
    LabelCongruence φ (fun z => plusInv (le_refl _) (plusX X (routeTyping X) (concExtra X)) ws t.hE words z ∧
        ∃ ℓ, plusLab ws t.hE z = some ℓ ∧ K.val ℓ ≠ 0)
      (fun z => (plusLab ws t.hE z).elim 0
        fun ℓ => dirCodeSucc (plusDir X Cf finite N)
          (Expr.top ((𝐔).toMirrors K.expr) ((𝐔).labelsToMirrors K.expr (K.labK ℓ))) (K.val ℓ)) :=
  (plusKeyZOn_text_pres_congr_comm X Cf finite N hmal hfam K F hcomm).2


end Keys

end SymPlGH.Paper.Section14Record
