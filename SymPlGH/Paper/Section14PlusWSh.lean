module

public import SymPlGH.Paper.Section14PlusFoldShapes
public import SymPlGH.Paper.Section14PlusC1TopF
public import SymPlGH.Paper.Section14PlusTableFoldDirP

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section14Record

open SymPlGH SymPlGH.Core SymPlGH.Record.Direct SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Odd.Record SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle SymPlGH.NativeOwner
  SymPlGH.Paper.Decorations SymPlGH.Paper.WireSystemRoute SymPlGH.Paper.Section14RecordKit SymPlGH.Paper.MovingNames
  SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Evaluation.Summation SymPlGH.Problem.CaiChen
open SymPlGH.Paper.Section14Composite
open SymPlGH.Paper.StepsDiscs

attribute [local instance] Classical.propDecidable


open SymPlGH.Record.Direct.CompileProg (NB)
variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]
  (Cp₀ : FramedCyclicPresentation D period) (finite : Cp₀.HasFiniteRawType)
  [Nonempty (Fin (plusML X (routeTyping X) (concExtra X)).blocks)]

set_option quotPrecheck false
set_option hygiene false

/-- The top labels. -/
local notation "𝐏" => (plusTDatum X (routeTyping X) (concExtra X)).Perms
/-- The readers. -/
local notation "𝐫𝐝" => fun a => (plusRD X (routeTyping X) (concExtra X)).readerCount a
variable {N Dn r' nb : ℕ} [NeZero r'] {Ex : Type} [Fintype Ex] [DecidableEq Ex]
  (hD : (plusDirR X Cp₀ finite (plusPortBound X + 1) + 1) * Fintype.card 𝐏 ≤ r')
  (brep : Fin nb → (plusML X (routeTyping X) (concExtra X)).LMat)
  (itemsF : ArrCode (plusRD X (routeTyping X) (concExtra X)).letters → Ex → Equiv.Perm (ClassVariant D DL DR C) →
    Fin r' → List (C1RItem (plusRD X (routeTyping X) (concExtra X)).withMirrors.signature 𝐏 (𝐫𝐝)
      (Equiv.Perm (ClassVariant D DL DR C)) (plusML X (routeTyping X) (concExtra X)).blocks))
  (tailF : ArrCode (plusRD X (routeTyping X) (concExtra X)).letters → Ex → Equiv.Perm (ClassVariant D DL DR C) →
    Fin r' → C1RTail (plusRD X (routeTyping X) (concExtra X)).withMirrors.signature 𝐏 (𝐫𝐝))
  (HbA : ℕ)
  (lamTop : Fin nb → 𝐏)

/-- The shapes of the entries of Rule 1. -/
local notation "𝐀" => PlusC1Code X (routeTyping X) (concExtra X) (N := N) (Dn := Dn) (r := r') (nb := nb) (Ex := Ex)
/-- The shapes of the discs of the fold. -/
local notation "𝐒𝐡" => plusFoldShapes (routeLetters X).K.K (plusML X (routeTyping X) (concExtra X)).PRow r' 𝐀


local notation "𝐊𝐅" => (routeLetters X).K.K
local notation "𝐕" => (plusML X (routeTyping X) (concExtra X)).PRow
local notation "𝐎" => Equiv.Perm (ClassVariant D DL DR C) × Fin (plusML X (routeTyping X) (concExtra X)).blocks
local notation "𝐈𝐁" => prodBitEncoding (prodBitEncoding NB (prodBitEncoding (discEntryBits _) (finTypeBits 𝐎)))
  (InputBits D)
local notation "𝐢𝐧" => (ℕ × (DiscEntry (plusDataAt X (routeTyping X) (concExtra X)) × 𝐎)) × Input D
local notation "𝐝𝐢𝐫" => plusFoldDirP X Cp₀ finite (r' := r')
local notation "𝐭𝐨𝐩" => plusFoldTop X (r' := r')
local notation "𝐭𝐅" => plusC1TopF X (routeTyping X) (concExtra X) 𝐝𝐢𝐫 𝐭𝐨𝐩 lamTop itemsF tailF

/-- The shape program for a wrap entry always selects the wrap constructor. -/
def plusFoldShWP : Program 𝐢𝐧 (Fin 𝐒𝐡.count) (𝐈𝐁) (finBitEncoding 𝐒𝐡.count) :=
  constant _ (finBitEncoding 𝐒𝐡.count) (plusFoldShW 𝐊𝐅 𝐕 r' 𝐀)

local notation "𝐰𝐏" => plusFoldShWP X (r' := r') (N := N) (Dn := Dn) (nb := nb) (Ex := Ex)

theorem plusFoldShWP_run (i : 𝐢𝐧) :
    (𝐰𝐏).run i = plusFoldShW 𝐊𝐅 𝐕 r' 𝐀 := by
  rw [plusFoldShWP, constant_run]

/-- No rule, gate or zero shape has the wrap code. -/
theorem plusFoldShWP_separate (i : 𝐢𝐧) :
    (∀ a : 𝐀, (𝐰𝐏).run i ≠ plusFoldShA 𝐊𝐅 𝐕 r' 𝐀 a) ∧
    (∀ c, (𝐰𝐏).run i ≠ plusFoldShC 𝐊𝐅 𝐕 r' 𝐀 c) ∧
    (𝐰𝐏).run i ≠ plusFoldSh₀ 𝐊𝐅 𝐕 r' 𝐀 ∧
    (𝐰𝐏).run i ≠ plusFoldSh₀z 𝐊𝐅 𝐕 r' 𝐀 := by
  rw [plusFoldShWP_run]
  simp [plusFoldShW, plusFoldShA, plusFoldShC, plusFoldSh₀, plusFoldSh₀z]

/-- The wrap output clause of the root table at the actual fold shape and code. -/
theorem plusFoldOut_shWP (i : 𝐢𝐧) (v : Fin r') (cs : List (Fin r')) :
    plusFoldOut X Cp₀ finite (N := N) (Dn := Dn) hD 𝐝𝐢𝐫 𝐭𝐨𝐩 brep itemsF tailF HbA 𝐭𝐅
        ((𝐰𝐏).run i) v cs =
      plusWrapOutOf hD (plusCodeProj (plusPerms_card_pos X) (Nat.succ_pos _))
        (plusWrapChoiceMap ((plusDirR X Cp₀ finite (plusPortBound X + 1) + 1) * Fintype.card 𝐏) v) cs := by
  rw [plusFoldShWP_run]
  exact plusFoldOut_shW X Cp₀ finite (N := N) (Dn := Dn) hD 𝐝𝐢𝐫 𝐭𝐨𝐩 brep itemsF tailF HbA 𝐭𝐅 v cs


end SymPlGH.Paper.Section14Record
