module

public import SymPlGH.Paper.Section14PlusDiscFamilyStartUnique
public import SymPlGH.Paper.Section14PlusOneStartLabel
public import SymPlGH.Paper.Section14DiscP2Run
public import SymPlGH.Paper.Section14CompositeRotationDiscSeamFacts

/-!
# The one-start condition from the orientation of the coupon ports (Lemma 14.36)

The legs and the blocks of a flattened text have positively oriented coupon ports (`BlockLegsOK.positive`,
`StartBlocks.positive`, `atomShapes_positive`), and from this both clauses of the one-start condition hold on a closed
flattened text with its reader discipline (`plusOneStart_of_positive`), without the indexing or the table cuts of the
ribbon expansion of the record.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Composite

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Paper.Section14Record SymPlGH.Evaluation.Odd.Record

variable {P : PlusData} {Cat : PlusCatalogue P} {ws : WordProgram}

theorem BlockLegsOK.positive {lg : ℕ → Letter → CExpr P.R.signature} {u v : Word}
    (h : BlockLegsOK Cat ws lg u v) : DiscPositiveLegs Cat ws lg u v := by
  constructor
  · intro i a ha hc hn
    by_contra e
    obtain ⟨p, hlg⟩ := h.1.incomingSrc i a ha (Bool.eq_false_iff.mpr e) hc
    rcases h.2.1 i a with h' | h' | h'
    · rw [h'] at hlg; cases hlg
    · rw [h'] at hlg; cases hlg
    · exact hn h'
  · intro i a ha hc hn
    by_contra e
    obtain ⟨p, hlg⟩ := h.1.incomingTgt i a ha (by revert e; cases a.2 <;> simp) hc
    rcases h.2.1 (u.length + i) a with h' | h' | h'
    · rw [h'] at hlg; cases hlg
    · rw [h'] at hlg; cases hlg
    · exact hn h'

theorem StartBlocks.positive {c : CExpr P.R.signature} (h : StartBlocks Cat ws c) :
    DiscPositive Cat ws c := by
  induction h with
  | identity p => exact .identity p
  | cup p => exact .cup p
  | cap p => exact .cap p
  | cross s c p _ => exact .table _ _ _
  | block lg k u v h => exact .block ⟨lg, k, u, v, h, h.positive, rfl⟩
  | comp _ _ ihf ihg => exact .comp ihf ihg
  | tensor _ _ ihf ihg => exact .tensor ihf ihg

theorem atomShapes_positive {t : Term Letter (Piece P)} (h : AtomShapes Cat ws t) :
    TermGood (fun a => DiscPositive Cat ws a.expr) (fun _ => True) t := by
  refine ⟨fun a ha => ?_, fun _ _ => trivial⟩
  have hs := ((atomShapes_iff Cat ws t).mp h).1 a ha
  by_cases e : a.kind = .local
  · exact (hs.1 e).1.positive
  · have hb := hs.2.1 e
    suffices hh : ∀ {d : CExpr P.R.signature}, BlocksOf (P := P) (fun _ => False) d → DiscPositive Cat ws d from hh hb
    intro d hd
    induction hd with
    | identity p => exact .identity p
    | cup p => exact .cup p
    | cap p => exact .cap p
    | table l s t => exact .table l s t
    | block h => exact False.elim h
    | comp _ _ ihf ihg => exact .comp ihf ihg
    | tensor _ _ ihf ihg => exact .tensor ihf ihg

section Route

open SymPlGH.Paper.WalkTransport
open SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle
  SymPlGH.Paper.MovingNames SymPlGH.Paper.Decorations SymPlGH.Paper.WireSystemRoute
open SymPlGH.Evaluation.Odd.Record.EvenProg (inPC outPC)

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]

open SymPlGH.Paper.Section14RecordKit

set_option quotPrecheck false
set_option hygiene false


local notation "𝐂" => concreteCat X
local notation "𝐑" => routeTyping X
local notation "𝐞𝐱" => concExtra X
local notation "𝐔" => plusRD X (𝐑) (𝐞𝐱)
local notation "𝐖" => (𝐂).plusProgram r.program
local notation "𝐗" => plusX X (𝐑) (𝐞𝐱)
local notation "𝐬𝐦" => plusSm X (𝐑) (𝐞𝐱)

theorem disc_noColour_reader {c : CExpr (𝐔).signature}
    (hr : ∀ o a, (o, CExpr.read a) ∈ leavesFrom c 0 → 𝐬𝐦 a = false)
    (hs : ∀ o ls, (o, CExpr.select ls) ∈ leavesFrom c 0 → ∀ a ∈ ls, 𝐬𝐦 a = false) :
    ∀ (o : ℕ) a, ((o, CExpr.read ((𝐗).letterOf a)) ∈ leavesFrom c 0 ∨
      (o, CExpr.select [(𝐗).letterOf a]) ∈ leavesFrom c 0) → a ∈ (𝐂).letters → (𝐂).isColour a = false := by
  intro o a h _
  have he : 𝐬𝐦 ((𝐗).letterOf a) = false := h.elim (hr o _) (fun h' => hs o _ h' _ (by simp))
  by_contra e
  have he' : 𝐬𝐦 ((𝐗).letterOf a) = true := by
    apply decide_eq_true
    simp only [PlusCatalogue.isColour, Bool.or_eq_false_iff, beq_eq_false_iff_ne, not_and, not_not] at e
    by_cases ha : a.1 = ((𝐂).colour false).1
    · exact ⟨false, a.2, congrArg (𝐗).letterOf (Prod.ext ha rfl)⟩
    · exact ⟨true, a.2, congrArg (𝐗).letterOf (Prod.ext (e ha) rfl)⟩
  rw [he] at he'
  cases he'

set_option maxHeartbeats 3000000 in
/-- Both clauses of the one-start condition on a closed, flattened text with
its reader discipline. In particular the proof does not use the indexing or
the table cuts of the ribbon expansion of the record. -/
theorem plusOneStart_of_positive (r : Record) {c : CExpr (𝐔).signature}
    (hp : DiscPositive (𝐂) r.program c) (hc : ColTables (𝐂) r.program c)
    (hr : ∀ o a, (o, CExpr.read a) ∈ leavesFrom c 0 → 𝐬𝐦 a = false)
    (hs : ∀ o ls, (o, CExpr.select ls) ∈ leavesFrom c 0 → ∀ a ∈ ls, 𝐬𝐦 a = false)
    {E : Expr (𝐔).signature [] []} {ps : List ℕ}
    (hE : CExpr.expandVars (𝐗) 𝐖 c = some (⟨[], [], E⟩, ps)) :
    PlusOneStart X 𝐖 c := by
  have ht : CExpr.Typed (𝐗) 𝐖 c [] [] := ⟨E, ps, hE⟩
  have hinj := plusCatalogue_lettersApart X (routeBlocks X) (routeBanks X)
  have hn := disc_noColour_reader X hr hs
  constructor
  · intro x x' z z' i i' m s s' hx hx' h h' hz hz'
    obtain rfl := plusOneStart_carrier X hE hz hz'
    exact disc_start_unique (r := r) hinj (plusCatalogue_wordsListed X (routeBlocks X) (routeBanks X) r.program)
      hc hp ht hn hx hx' h h'
  · intro x i hx
    obtain ⟨he, y, ⟨k, hk, -⟩, hb⟩ := disc_var_port (r := r) hinj hp ht hn hx
    exact readerNear_arc hx ⟨he, y, k, hk, hb⟩


end Route
end SymPlGH.Paper.Section14Composite
