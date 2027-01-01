module

public import SymPlGH.Paper.Section14PlusDiscFamilyWrapMatch
public import SymPlGH.Paper.Section14PlusStringPlus
public import SymPlGH.Paper.Section14DecorationsDatum
public import SymPlGH.Paper.Section14RecordPlusEntryTablesLines

/-!
# The matching at a one-letter wrap of the expansion (Lemma 14.36)
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Paper.Decorations SymPlGH.Evaluation.Odd.Record SymPlGH.Paper.StepsDiscs

open SymPlGH.Record.Direct SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Even.Record
  SymPlGH.TwoSorted FieldReaderCycle SymPlGH.NativeOwner SymPlGH.Paper.MovingNames
open SymPlGH.Paper.Section14RecordKit SymPlGH.Paper.WireSystemRoute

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

attribute [local instance] Classical.propDecidable

/-- The typed datum of the expansion. -/
local notation "𝐓𝐃" => plusTDatum X (routeTyping X) (concExtra X)
/-- The lifted letters of the expansion on the letters of its untyped datum. -/
local notation "𝐓𝐋𝐔" => routeLiftedU (plusTD X (routeTyping X) (concExtra X)) (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routePerm X) (plusCore X (routeTyping X) (concExtra X))
/-- The lifted letters of the expansion on the letters of its names. -/
local notation "𝐓𝐋" => routeLifted (plusTD X (routeTyping X) (concExtra X)) (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routePerm X)
/-- The twisted product of the slot permutations of the expansion by its lifts. -/
local notation "𝔊" => (𝐓𝐃).Perms ⋊[actHom (concHτ X).act (concHτ X).mul] Equiv.Perm (ClassVariant D DL DR C)
/-- The global slots of the expansion. -/
local notation "𝐆𝐒" => Σ s, Fin ((𝐓𝐃).slots s)
local notation "𝐎𝐟" => Equiv.Perm (ClassVariant D DL DR C)
local notation "𝐌" => plusML X (routeTyping X) (concExtra X)
local notation "𝐥" => plusLo X (routeTyping X) (concExtra X)
local notation "𝐡𝐫" => fun l a => plusTD_readerCount_lifted X (routeTyping X) (concExtra X)
  (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K) (routePerm X) l a
local notation "𝐫𝐝" => fun a => (plusRD X (routeTyping X) (concExtra X)).readerCount a
local notation "𝐨" => leftLift (𝐓𝐋𝐔).σ [(𝐥) (dualLetter x)] ρ
local notation "𝐧" => Fin (2 * (routeKeyData X (routeTyping X)).names.length)

variable {m : ℕ} {G : Type*} [Group G] [SMul G (𝐆𝐒)] {Dg : RibbonDiagram} {c₀ : Fin (𝐌).blocks}
  {lv : (Fin m → Fin (𝐓𝐃).slotWidth) → ℕ → G}
  {nu : ℕ → (Fin m → Fin (𝐓𝐃).slotWidth) → 𝐆𝐒} {letterOf : ℕ → 𝐧}
  {hx : ∀ Y l, (𝐌).isLine ((𝐓𝐋).lo l (letterOf Y))}
local notation "𝐅" => plusStringReach X (routeTyping X) (concExtra X) Dg c₀ lv nu letterOf hx
  (plusSlotOfName X letterOf)

set_option maxHeartbeats 4000000 in
/-- The inverse of the matching at a leaf equals the lift and block selected by the dual letter.
The two name conditions specify the sort of its lifted reader and the slot of that reader. -/
theorem plusWrapMatch_symm (S : (𝐅).StringMatch) {Y : ℕ} (hY : Dg.progNode Y = .leaf)
    (g : G) (z : Fin m → Fin (𝐓𝐃).slotWidth) (ς : 𝐎𝐟) (x : Letter) (hxY : letterOf Y = (𝐥) x)
    (ρ : 𝐎𝐟) (c : Fin (𝐌).blocks) (j : Fin ((𝐫𝐝) ((𝐥) (dualLetter x))))
    (hs : (g • nu Y z).1 = (𝐓𝐃).letterSort ((𝐓𝐋𝐔).lo (𝐨) ((𝐥) (dualLetter x))))
    (hj : (g • nu Y z).2.val = j.val) :
    ∃ c₂, (𝐌).leftOf [wrapSlot (𝐓𝐋𝐔) (𝐫𝐝) (𝐡𝐫) (𝐨) ((𝐥) (dualLetter x)) j] c = some c₂ ∧
      (S.m Y g z ς).symm (ρ, c) = ((𝐨), c₂) := by
  have he : (𝐨) = (𝐓𝐋).σ (letterOf Y) * ρ := by
    rw [hxY]
    simp only [leftLift, wordPerm, one_mul, plusWord_hmate X (routeTyping X) (concExtra X), inv_inv]
  have hd : (𝐓𝐋𝐔).lo (𝐨) ((𝐥) (dualLetter x)) = (𝐓𝐃).dual ((𝐓𝐋).lo ρ (letterOf Y)) := by
    rw [he, hxY]
    exact plusLifts_dual X (routeTyping X) (concExtra X) ρ x
  have hs' : (g • nu Y z).1 = (𝐓𝐃).letterSort ((𝐓𝐋).lo ρ (letterOf Y)) :=
    hs.trans ((congrArg (𝐓𝐃).letterSort hd).trans (plusTDatum_sort_dual X (routeTyping X) (concExtra X) _))
  have hslot : (plusSlotOfName X letterOf Y (g • nu Y z) ρ).val = j.val := by
    unfold plusSlotOfName
    simp only [hs', ↓reduceDIte]
    exact hj
  let p := letterPerm (𝐌) (plusDI_hL X (routeTyping X) (concExtra X)) (letterOf Y) (hx Y)
    (plusSlotOfName X letterOf Y (g • nu Y z))
  rw [StringReach.stringMatch_symm_leaf S hY g z ς p (fun _ => rfl)]
  have hl : (𝐌).isLine ((𝐓𝐋𝐔).lo (𝐨) ((𝐥) (dualLetter x))) := by
    rw [hd]
    exact plusML_isLine_dual X (routeTyping X) (concExtra X) _ (hx Y ρ)
  obtain ⟨c₂, hC, hp⟩ := letterPerm_symm_dual (𝐌) (plusDI_hL X (routeTyping X) (concExtra X))
    (plusML_dualLines X (routeTyping X) (concExtra X)) (letterOf Y) (hx Y)
    (plusSlotOfName X letterOf Y (g • nu Y z)) ρ c (wrapSlot (𝐓𝐋𝐔) (𝐫𝐝) (𝐡𝐫) (𝐨) ((𝐥) (dualLetter x)) j)
    hd hl hslot
  exact ⟨c₂, hC, hp.trans (congrArg (fun b => (b, c₂)) he.symm)⟩


end SymPlGH.Paper.Section14Record
