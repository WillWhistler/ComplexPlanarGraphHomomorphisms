module

public import SymPlGH.Paper.Section14PlusKeyDiscZCong

/-!
# The sets of the discs of `D⁺` at the front numbers of the tuples are preserved (proof of Lemma 14.36)

The set `R_{Δ,ω}` of a key, the tuples of `Inv` naming labels at which the value of its disc does not vanish, is the
support `discSupport` of the operators of the disc on `Inv` (the link of values and operators, `stationRow_valOpLink₂`),
and this support is preserved by the operation (the ring of four discs, Lemma 14.55; `discSupport_preserved`). So the set
of every key with the facts of Lemma 14.36 is preserved (`plusKeyZ_text_preserved`, `plusDiscSetZ_preserved`, the
input `hpresD` of the fold).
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


/-! ## The sets of the keys are preserved -/

variable {DiscKey : Type} {words : List GroupWordNode}
  (Kd : (r₀ : Record) → (t : PlusClosedText X Cp r₀) → DiscKey → PlusKeyDiscZ X r₀ t words)

set_option maxHeartbeats 4000000 in
/-- **At a closed text, the set of a key with the facts of Lemma 14.36 is preserved** (Lemma 14.55, Lemma 12.7 (b)):
on `Inv` it is the support of the operators of its disc. -/
theorem plusKeyZ_text_preserved (Cf : FramedCyclicPresentation D period) (finite : Cf.HasFiniteRawType)
    (N : ℕ) {φ : Fin 𝐝 → Fin 𝐝 → Fin 𝐝 → Fin 𝐝} (hmal : IsMalTsev φ)
    (hfam : PlusFamilyOp X (routeTyping X) (concExtra X) (le_refl _) φ) (k : DiscKey) :
    ∀ (o : Option (Σ r : Record, PlusClosedText X Cp r)),
      (∀ r₀ t, o = some ⟨r₀, t⟩ → (Kd r₀ t k).Facts N) →
      PreservesRelation φ (fun z => plusTextDom X words o z ∧
          ∃ ℓ, plusTextNames X o z = some ℓ ∧ plusKeyValZ X Kd o k ℓ ≠ 0)
  | none, _ => by
      rintro _ _ _ ⟨-, ℓ, hℓ, -⟩
      exact absurd hℓ (by simp [plusTextNames])
  | some ⟨r₀, t⟩, hK => by
      have F := hK r₀ t rfl
      set Kk := Kd r₀ t k with hKk
      set Inv := plusInv (le_refl _) (plusX X (routeTyping X) (concExtra X)) (runWs X Cp r₀) t.hE words with hInvDef
      set labM : PlusTextTuple X r₀ t → Expr.Labels 𝐏 (𝐫𝐝) ((𝐔).toMirrors Kk.expr) :=
        fun z => (𝐔).labelsToMirrors Kk.expr (Kk.labZ z) with hlabM
      set 𝔓 := fun z => discP (𝐓𝐋𝐔) (𝐥𝐰) (𝐦𝐌) (𝐀) (𝐫𝐝) (𝐡𝐫) (𝐌) Kk.lift Kk.station ((𝐔).toMirrors Kk.expr) (labM z)
        with h𝔓
      set val := fun z => stationRow (𝐌𝐋) (𝐓𝐋𝐔) (𝐦𝐌) (𝐀) (𝐫𝐝) (𝐡𝐫) Kk.lift ((𝐔).toMirrors Kk.expr) (labM z)
        (Kk.frontZ z) (Kk.frontZ_letters z) Kk.station with hval
      set top := fun z => Expr.top ((𝐔).toMirrors Kk.expr) (labM z) with htop
      obtain ⟨m, Υ, ρ, h₁, h₂, h₃, h₄⟩ := lemma_14_55_expansion Cf finite
        (plusTD_couponsMem X (routeBlocks X) (routeBanks X)) hmal hfam (runWs X Cp r₀) t.hE words Kk.dflt Kk.lift
        F.reach ((𝐔).toMirrors Kk.expr) labM F.decorated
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
      have hvalK : ∀ z ℓ, plusLab (runWs X Cp r₀) t.hE z = some ℓ → val z = Kk.val ℓ := by
        intro z ℓ hn
        obtain ⟨h1, h2⟩ := F.names z ℓ hn
        simp only [hval, hlabM, PlusKeyDiscZ.val]
        rw [h1]
        exact stationRow_front_congr X _ _ h2 _ _ _
      have hiff : ∀ z, (Inv z ∧ ∃ ℓ, plusLab (runWs X Cp r₀) t.hE z = some ℓ ∧ Kk.val ℓ ≠ 0) ↔
          discSupport Inv 𝔓 z := by
        intro z
        constructor
        · rintro ⟨hz, ℓ, hn, hv⟩
          refine ⟨hz, ((hL (top z)).ne z ⟨hz, rfl⟩).mp ?_⟩
          rw [hvalK z ℓ hn]
          exact hv
        · rintro ⟨hz, hp⟩
          obtain ⟨ℓ, hℓ⟩ := plusLab_isSome (runWs X Cp r₀) t.hE words hz
          refine ⟨hz, ℓ, hℓ, ?_⟩
          rw [← hvalK z ℓ hℓ]
          exact ((hL (top z)).ne z ⟨hz, rfl⟩).mpr hp
      intro z₁ z₂ z₃ h₁' h₂' h₃'
      exact (hiff _).mpr (hpres _ _ _ ((hiff z₁).mp h₁') ((hiff z₂).mp h₂') ((hiff z₃).mp h₃'))

variable (S : Section14Concrete X Cp)

set_option maxHeartbeats 4000000 in
/-- **The set of the disc of a key at an input is preserved** (the input `hpresD` of the fold, Lemma 14.36), when the
disc of the key has the facts of Lemma 14.36 at the closed text of the input. -/
theorem plusDiscSetZ_preserved (Cf : FramedCyclicPresentation D period) (finite : Cf.HasFiniteRawType)
    (N : ℕ) {φ : Fin 𝐝 → Fin 𝐝 → Fin 𝐝 → Fin 𝐝} (hmal : IsMalTsev φ)
    (hfam : PlusFamilyOp X (routeTyping X) (concExtra X) (le_refl _) φ) (x : Input D) (k : DiscKey)
    (hK : ∀ r₀ t, plusFoldText X S x = some ⟨r₀, t⟩ → (Kd r₀ t k).Facts N) :
    PreservesRelation φ (plusDiscSet X S words (plusDiscValZ X Kd S) x k) :=
  plusKeyZ_text_preserved X Kd Cf finite N hmal hfam k (plusFoldText X S x) hK

end SymPlGH.Paper.Section14Record
