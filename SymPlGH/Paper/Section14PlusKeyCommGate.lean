module

public import SymPlGH.Paper.Section14PlusKeyCommFold
public import SymPlGH.Paper.Section14PlusDiscFamilyRowAll
public import SymPlGH.Paper.Section14PlusFoldEnvRoot

/-!
# The root gate at the same top and direction classes as the root
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Paper.StepsDiscs SymPlGH.Paper.Section14Composite
open Matrix SymPlGH.Record.Direct SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Odd.Record SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle SymPlGH.NativeOwner
  SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Odd.Typed SymPlGH.Paper.StepsDirections SymPlGH.Paper.MovingNames
open SymPlGH.Paper.Decorations SymPlGH.Paper.Section14RecordKit SymPlGH.Paper.WireSystemRoute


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
local notation "𝐀" => plusTwist X (routeTyping X) (concExtra X)
local notation "𝐚𝐜𝐭" => plusAct X (routeTyping X) (concExtra X)
local notation "𝐌" => plusML X (routeTyping X) (concExtra X)
local notation "𝐌𝐋" => plusMLs X (routeTyping X) (concExtra X)
local notation "𝐕" => ClassVariant D DL DR C
local notation "𝐔" => plusRD X (routeTyping X) (concExtra X)
local notation "𝐓𝐃" => plusTDatum X (routeTyping X) (concExtra X)
local notation "𝐏" => (plusTDatum X (routeTyping X) (concExtra X)).Perms
local notation "𝐥𝐰" => plusTD_laws X (routeTyping X) (concExtra X)
variable {W : RouteWireSystem X} (H : Section14ConcreteParts X Cp W)

/-- The list of the discs of the root with seams. -/
local notation "𝐋'" x => plusRunList' X H.concrete (plusSeamCands X) x

variable {words : List GroupWordNode}
  (dfl : (r₀ : Record) → {ws : WordProgram} → {c : CExpr (plusRD X (routeTyping X) (concExtra X)).signature} →
      (t : ClosedTextOn X ws c) →
    (s : Fin (plusLayout (le_refl _) (plusX X (routeTyping X) (concExtra X)) ws t.hE words).starts) →
      Fin (((plusTDatum X (routeTyping X) (concExtra X)).sortFrame (le_refl _) Finset.univ).size
        ((plusLayout (le_refl _) (plusX X (routeTyping X) (concExtra X)) ws t.hE words).code s)))

attribute [local instance] Classical.propDecidable

local notation "𝐰" => runWs X Cp r
local notation "𝐊" => plusKinds (concreteCat X) r.program
local notation "𝚫" => plusRunDisc' X H.concrete (plusSeamCands X) x


open SymPlGH.Core (LabelCongruence)
open SymPlGH.Evaluation.Summation SymPlGH.Problem.CaiChen
attribute [local instance] SymPlGH.Evaluation.Odd.Record.Expr.labelsFintype

local notation "𝐝" => (plusTDatum X (routeTyping X) (concExtra X)).slotWidth
local notation "𝐈" => plusInv (le_refl _) (plusX X (routeTyping X) (concExtra X)) 𝐰 t.hE words
local notation "𝐅" => plusSeamFrZ X (Cp := Cp)
local notation "𝐡𝐢𝐝" => plusHidOn X r ρ.tD

variable {φ : Fin 𝐝 → Fin 𝐝 → Fin 𝐝 → Fin 𝐝}


variable (Cf : FramedCyclicPresentation D period) (finite : Cf.HasFiniteRawType)
  (rd : Input D → (r : Record) → (t : PlusClosedText X Cp r) → PlusRootRead X r t)



local notation "𝐒" => H.concrete
local notation "𝐨" x => plusFoldText X 𝐒 x
local notation "𝐕𝐥" x => plusRootReadVal X 𝐅 dfl rd x (words := words)
local notation "𝐓𝐩" x => fun r t k ℓ => plusRootTopOn X 𝐅 dfl r (rd x r t).tD k
  ((rd x r t).relabel ℓ) (words := words)
local notation "𝐝𝐕" => fun (x : Input D) (k : PlusDiscKey X) => plusTextValOf X (𝐕𝐥 x) (𝐨 x) k
local notation "𝐓𝐨𝐩" => plusKeyTopAt X 𝐅 dfl 𝐒 rd (words := words)
local notation "𝐃𝐢𝐫" => lineDir (routeLetters X).K.K


local notation "𝛚₀" => (((1 : Equiv.Perm 𝐕), (𝐌).readingBlock) : Equiv.Perm 𝐕 × Fin (𝐌).blocks)
local notation "𝐃" => plusRunDisc' X 𝐒 (plusSeamCands X)
local notation "𝐛" => plusRunLeaf X
local notation "𝐬" => plusRunStations' X 𝐒 (plusSeamCands X)
local notation "𝐤𝐲" => fun x : Input D => ((𝐃 x, [], 𝛚₀) : PlusDiscKey X)
local notation "𝐭𝐎" => fun x : Input D =>
  plusTextTopOf X (plusRootReadTop X 𝐅 dfl rd 𝐤𝐲 x (words := words)) (𝐨 x)
local notation "𝐆" => plusGateKeys 𝐃 𝐛 𝐬
local notation "𝐆𝐕" => plusGateVal X 𝐒 𝐃 𝐛 𝐬 𝛚₀ 𝐝𝐕 𝐭𝐎
local notation "𝐃𝐒" => plusDiscSet X 𝐒 words (plusGateDiscVal X 𝐒 𝐃 𝛚₀ 𝐝𝐕 𝐭𝐎)

set_option maxHeartbeats 2000000 in
/-- At the last key, the root must have nonzero value and top label one. -/
theorem plusKeySumOnT_gate_iff (x : Input D) (z : Fin (plusFoldArity X 𝐒 x) → Fin 𝐝) :
    𝐃𝐒 x none z ↔ plusDiscSet X 𝐒 words 𝐝𝐕 x (𝐤𝐲 x) z ∧ 𝐓𝐨𝐩 x (𝐤𝐲 x) z = 1 := by
  have htop : ∀ (o : Option (Σ r : Record, PlusClosedText X Cp r)) (u : Fin (plusTextArity X o) → Fin 𝐝)
      (ℓ : PlusTextLabels X o), plusTextNames X o u = some ℓ →
      (plusTextTopOf X (plusRootReadTop X 𝐅 dfl rd 𝐤𝐲 x (words := words)) o ℓ ↔
        plusTextPermOf X (𝐓𝐩 x) o (𝐤𝐲 x) ℓ = 1) := by
    rintro (_ | ⟨r,t⟩) u ℓ h
    · cases h
    · rfl
  have he : ∀ ℓ, plusFoldNames X 𝐒 x z = some ℓ → (𝐭𝐎 x ℓ ↔ 𝐓𝐨𝐩 x (𝐤𝐲 x) z = 1) := by
    intro ℓ h
    rw [plusKeyTopAt_of_names X 𝐅 dfl 𝐒 rd x _ z h]
    exact htop _ _ ℓ h
  constructor
  · rintro ⟨hz, ℓ, hℓ, hv⟩
    simp only [plusGateDiscVal] at hv
    split at hv
    · rename_i ht
      exact ⟨⟨hz, ℓ, hℓ, hv⟩, (he ℓ hℓ).mp ht⟩
    · exact (hv rfl).elim
  · rintro ⟨⟨hz, ℓ, hℓ, hv⟩, ht⟩
    refine ⟨hz, ℓ, hℓ, ?_⟩
    rw [plusGateDiscVal, ite_eq_left ((he ℓ hℓ).mpr ht)]
    exact hv

set_option maxHeartbeats 2000000 in
/-- A nonzero value at any key with a gate is the value at the corresponding original key. -/
theorem plusKeySumOnT_gate_val (x : Input D) (i : ℕ) (hi : i < (𝐆 x).length)
    (z : Fin (plusFoldArity X 𝐒 x) → Fin 𝐝) (hz : 𝐃𝐒 x (𝐆 x)[i] z) :
    𝐆𝐕 x i z = (plusFoldNames X 𝐒 x z).elim 0 (𝐝𝐕 x ((𝐆 x)[i].getD (𝐤𝐲 x))) := by
  obtain ⟨-, ℓ, hℓ, hv⟩ := hz
  unfold plusGateVal
  rw [List.getD_eq_getElem _ _ hi, hℓ]
  cases hkey : (𝐆 x)[i] with
  | some k => rfl
  | none =>
    rw [hkey, plusGateDiscVal] at hv
    change (if 𝐭𝐎 x ℓ then 𝐝𝐕 x (𝐤𝐲 x) ℓ else 0) = 𝐝𝐕 x (𝐤𝐲 x) ℓ
    split at hv
    · rename_i ht
      rw [ite_eq_left ht]
    · exact (hv rfl).elim

include Cf finite

set_option maxHeartbeats 4000000 in
/-- The full support preservation and the two label congruences, including the last key. -/
theorem plusKeySumOnT_gate_laws (hmal : IsMalTsev φ)
    (hfam : PlusFamilyOp X (routeTyping X) (concExtra X) (le_refl _) φ)
    (hp : ∀ x r t, (𝐨 x) = some ⟨r, t⟩ → PlusKeyRootPass X H words φ x (rd x r t))
    (x : Input D) (i : ℕ) (hi : i < (𝐆 x).length) :
    PlusKeyGateLaws φ (𝐃𝐒 x (𝐆 x)[i]) (𝐓𝐨𝐩 x ((𝐆 x)[i].getD (𝐤𝐲 x)))
      (fun z => 𝐃𝐢𝐫 (𝐆𝐕 x i z)) := by
  have h0 : 𝛚₀ ∈ 𝐬 x (𝐃 x) [] := by
    rw [plusRunStations'_root]
    exact plusRunStations_base X
  have hroot : 𝐤𝐲 x ∈ 𝐋' x := by
    change (𝐃 x, [], 𝛚₀) ∈ plusDiscList (𝐃 x) 𝐛 (𝐬 x)
    rw [← plusDiscList_rootPos _ _ _ h0]
    exact List.getElem_mem _
  have hall : ∀ j ∈ 𝐆 x, PlusKeyGateLaws φ (𝐃𝐒 x j) (𝐓𝐨𝐩 x (j.getD (𝐤𝐲 x)))
      (fun z => 𝐃𝐢𝐫 ((plusFoldNames X 𝐒 x z).elim 0 (𝐝𝐕 x (j.getD (𝐤𝐲 x))))) := by
    intro j hj
    rw [plusGateKeys, List.mem_append, List.mem_map, List.mem_singleton] at hj
    rcases hj with ⟨k, hk, rfl⟩ | rfl
    · exact plusKeySumOnT_fold_laws X H dfl Cf finite rd hmal hfam hp x hk
    · exact (plusKeySumOnT_fold_laws X H dfl Cf finite rd hmal hfam hp x hroot).gate hmal 1
        (plusKeySumOnT_gate_iff X H dfl rd x)
  have laws := hall (𝐆 x)[i] (List.getElem_mem _)
  refine ⟨laws.pres, laws.topCongr, keyLabelCongruence_iff laws.pres laws.pairCongr ?_⟩
  intro a b ha hb
  rw [plusKeySumOnT_gate_val X H dfl rd x i hi a ha, plusKeySumOnT_gate_val X H dfl rd x i hi b hb]


end SymPlGH.Paper.Section14Record
