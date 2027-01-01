module

public import SymPlGH.Paper.Section14PlusTableRootCore
public import SymPlGH.Paper.Section14PlusRootTopQ
public import SymPlGH.Paper.Section14PlusDiscFamilyRowZero

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section14Record

open SymPlGH SymPlGH.Core SymPlGH.Record.Direct SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Odd.Record SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle SymPlGH.NativeOwner
  SymPlGH.Paper.Decorations SymPlGH.Paper.WireSystemRoute SymPlGH.Paper.Section14RecordKit SymPlGH.Paper.MovingNames
  SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Evaluation.Summation SymPlGH.Problem.CaiChen
open SymPlGH.Record.Direct.CompileProg (NB BB ifProgram ifProgram_run)
open SymPlGH.Paper.Section14Composite
open SymPlGH.Evaluation.Summation SymPlGH.Paper.StepsDiscs

attribute [local instance] Classical.propDecidable

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]
  {period' : ℕ} {Cp : FramedCyclicPresentation D period'} {W : RouteWireSystem X} (H : Section14ConcreteParts X Cp W)
  [Nonempty (Fin (plusML X (routeTyping X) (concExtra X)).blocks)]

set_option quotPrecheck false
set_option hygiene false

local notation "𝐝" => (plusTDatum X (routeTyping X) (concExtra X)).slotWidth
local notation "𝛚₀" => (((1 : Equiv.Perm (ClassVariant D DL DR C)),
  (plusML X (routeTyping X) (concExtra X)).readingBlock) :
    Equiv.Perm (ClassVariant D DL DR C) × Fin (plusML X (routeTyping X) (concExtra X)).blocks)

variable (words : List GroupWordNode)
  (dfl : (r₀ : Record) → {ws : WordProgram} → {c : CExpr (plusRD X (routeTyping X) (concExtra X)).signature} →
    (t : ClosedTextOn X ws c) →
    (s : Fin (plusLayout (le_refl _) (plusX X (routeTyping X) (concExtra X)) ws t.hE words).starts) →
      Fin (((plusTDatum X (routeTyping X) (concExtra X)).sortFrame (le_refl _) Finset.univ).size
        ((plusLayout (le_refl _) (plusX X (routeTyping X) (concExtra X)) ws t.hE words).code s)))

variable (s₁ : Fin 𝐝)


/-- The data of the root. -/
local notation "rd" => plusRootRunOf X H.concrete (rotT := (fun r => rotTextKeys (concreteCat X) r.program (r.exprLegs (recordKit X Cp.tagPeriod)))) (rotD := (fun r => rotDiscKeysS (concreteCat X) r.program (Record.discLeg (concreteCat X) (recordKit X Cp.tagPeriod) r) (recordKit X Cp.tagPeriod) (r.exprLegs (recordKit X Cp.tagPeriod)) seamCtrA seamCtrI)) (s₁ := s₁) (hS := (fun _ _ _ h => plusDiscText_starts H h))

/-- The key of the root at an input. -/
local notation "𝐤𝐲" => fun x : Input D => (((plusRunDisc' X H.concrete (plusSeamCands X)) x, [], 𝛚₀) : PlusDiscKey X)

/-- The values of the keys, read at the data of the root. -/
local notation "𝐝𝐕" => fun (x : Input D) (k : PlusDiscKey X) =>
  plusTextValOf X (plusRootReadVal X (plusSeamFrZ X (Cp := Cp)) dfl rd x (words := words)) (plusFoldText X H.concrete x) k

/-- The top label of the root is `1`, read at the data of the root. -/
local notation "𝐭𝐎" => fun x : Input D =>
  plusTextTopOf X (plusRootReadTop X (plusSeamFrZ X (Cp := Cp)) dfl rd 𝐤𝐲 x (words := words)) (plusFoldText X H.concrete x)


local notation "𝐏𝐨" x => plusRootPos (plusRunDisc' X H.concrete (plusSeamCands X) x)
  (plusRunLeaf X) (plusRunStations' X H.concrete (plusSeamCands X) x) 𝛚₀
local notation "𝐊𝐭" x:max t:max z:max =>
  plusKeyTopAt X (plusSeamFrZ X (Cp := Cp)) dfl H.concrete rd x
    ((plusRunList' X H.concrete (plusSeamCands X) x).getD t ((.bend [], [], 𝛚₀) : PlusDiscKey X)) z (words := words)

set_option maxHeartbeats 4000000 in
/-- At a named label the run succeeded, so the top equality on successful outcomes
can be applied at the root with its actual seam station. -/
theorem plusRoot_htop_run {r' : ℕ}
    (code : (x : Input D) → ℕ → (Fin (plusFoldArity X H.concrete x) → Fin 𝐝) → Fin r') :
    ∀ x (z : Fin (plusFoldArity X H.concrete x) → Fin 𝐝) ℓ, plusFoldDom X H.concrete words x z →
      plusFoldNames X H.concrete x z = some ℓ → 𝐝𝐕 x ((plusRunDisc' X H.concrete (plusSeamCands X)) x, [], 𝛚₀) ℓ ≠ 0 →
      (∀ r root, (H.concrete.pieces.run x).outcome = some (r, root) →
        plusFoldTop X (code x (𝐏𝐨 x) z) = 𝐊𝐭 x (𝐏𝐨 x) z) →
      (𝐭𝐎 x ℓ ↔ plusFoldTop X (code x (𝐏𝐨 x) z) = 1) := by
  intro x z ℓ _ hn _ hQ
  cases h : (H.concrete.pieces.run x).outcome with
  | none =>
    rw [plusFoldNames_none X H.concrete (plusFoldText_none X H.concrete h) z] at hn
    cases hn
  | some u =>
    obtain ⟨r, root⟩ := u
    exact plusRoot_htop_of_keyTop X (plusSeamFrZ X (Cp := Cp)) dfl H.concrete (plusSeamCands X)
      rd x z hn ((.bend [], [], 𝛚₀) : PlusDiscKey X) _ (hQ r root h)


end SymPlGH.Paper.Section14Record
