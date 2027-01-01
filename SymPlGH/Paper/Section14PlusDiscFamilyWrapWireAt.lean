module

public import SymPlGH.Paper.Section14PlusDiscFamilyWrapTopInner
public import SymPlGH.Paper.Section14PlusDiscFamilyWrapLift
public import SymPlGH.Paper.Section14PlusDiscFamilyWrapTopTyped

/-!
# The outer front numbers of a wrap by one letter, carried from its cup (Lemma 14.51, proof of Lemma 14.36)

At a wrap by one letter in any compressed root the outer front numbers are carried from the cup, on the left by the
inside top and on the right unchanged (`plusWrap1_wireEnds`).
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH SymPlGH.NativeOwner SymPlGH.Record.Direct SymPlGH.Evaluation.Odd.Record
open SymPlGH.Paper.Section14Composite

open SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle
  SymPlGH.Paper.MovingNames SymPlGH.Paper.StepsDiscs SymPlGH.Paper.Decorations SymPlGH.Paper.Section14RecordKit
  SymPlGH.Problem.CaiChen SymPlGH.Evaluation.Summation SymPlGH.Complexity.Structured SymPlGH.Paper.StepsDirections
open PlanarCounting.Statement (ExactFieldPresentation)

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]

set_option quotPrecheck false
set_option hygiene false

/-- The lifted letters of the expansion of the run on the letters of its untyped datum. -/
local notation "𝐓𝐋𝐔" => routeLiftedU (plusTD X (routeTyping X) (concExtra X)) (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routePerm X) (plusCore X (routeTyping X) (concExtra X))
local notation "𝐕" => ClassVariant D DL DR C
open EvenProg (inPC outPC)
local notation "𝐔" => plusRD X (routeTyping X) (concExtra X)
local notation "𝐓𝐃" => plusTDatum X (routeTyping X) (concExtra X)
local notation "𝐏" => (𝐓𝐃).Perms
local notation "𝐗" => plusX X (routeTyping X) (concExtra X)
local notation "𝐫𝐝" => fun a => (𝐔).readerCount a
local notation "𝐢𝐧" => inPC (𝐓𝐋𝐔) (𝐗) ws
local notation "𝐨𝐮𝐭" => outPC (𝐓𝐋𝐔) (𝐗) ws
local notation "𝐲" => List.ofFn (plusCodes ws hE z)
local notation "𝐓𝐩" => topCL (textLabelCode (𝐓𝐃)) (plusAct X (routeTyping X) (concExtra X)) (𝐢𝐧) (𝐨𝐮𝐭)
local notation "𝐖" => plusWrap1E X (routeTyping X) (concExtra X)
local notation "𝒵" => Fin (∑ j, (𝐓𝐋𝐔).textWidth (plusTD_laws X (routeTyping X) (concExtra X)) (le_refl _) E
  (CExpr.selectOf (𝐗) ws hE) j) → Fin (𝐓𝐃).slotWidth

variable {ws : WordProgram} {c : CExpr (𝐔).signature} {E : Expr (𝐔).signature [] []}
  {ps : List ℕ} {hE : CExpr.expandVars (𝐗) ws c = some (⟨[], [], E⟩, ps)}

set_option maxHeartbeats 4000000

local notation "𝐢" => CExpr.identity (S := (𝐔).signature) u
local notation "𝐣" => CExpr.identity (S := (𝐔).signature) v
local notation "𝐂𝐩" => CExpr.tensor (CExpr.identity (S := (𝐔).signature) e₀) (.cup u)
local notation "𝐈" => CExpr.tensor (𝐢) (𝐣)
local notation "𝐖𝐜" => CExpr.comp (𝐂𝐩) (.comp (𝐈) (.tensor (𝐢) (.tensor b (𝐣))))
local notation "𝐚𝐜" => plusAct X (routeTyping X) (concExtra X)
local notation "𝐜𝐝" => textLabelCode (𝐓𝐃)
local notation "𝐌𝐨" => WireMove (𝐓𝐋𝐔) (𝐜𝐝) (𝐚𝐜) (𝐢𝐧) (𝐨𝐮𝐭) (𝐗) ws (plusPasses ws) 1 c (𝐲)
local notation "𝐅" => FeedsTurn (𝐓𝐋𝐔) (𝐜𝐝) (𝐚𝐜) (𝐢𝐧) (𝐨𝐮𝐭) (𝐗) ws (plusPasses ws) 1 c (𝐲)
local notation "𝐢𝐧𝐝" => (compressedBase c p 0 + 1, 0)
local notation "𝐥" => plusLo X (routeTyping X) (concExtra X)
local notation "𝐋" => leftLift (𝐓𝐋𝐔).σ [𝐥 x] (leftLift (𝐓𝐋𝐔).σ (vd ++ [𝐥 (dualLetter x)]) ρ)

/-- At a one-letter wrap in any compressed root the outer front numbers are
carried from the cup, on the left by the inside top and on the right unchanged. -/
theorem plusWrap1_wireEnds {p : List Step} {b : CExpr (𝐔).signature} {e₀ u v : ℕ × Bool}
    (hp : compressedSub c p = some (𝐖𝐜))
    {x : Letter} (h₀ : (portWordAt ws e₀).length = 0)
    (hu : portWordAt ws u = [x]) (hv : portWordAt ws v = [dualLetter x])
    {vd : List (Fin (𝐔).letters)} {ed : Expr (𝐔).signature [] vd}
    {lab : 𝒵 → Expr.Labels 𝐏 (𝐫𝐝) (𝐖 x ed)} {W : List (Fin (𝐔).letters)} {o : ℕ}
    {ρ : Equiv.Perm 𝐕} {hid : 𝒵 → ℕ → Fin (textLabelCount (𝐓𝐃))}
    (ha : DiscAt (𝐓𝐋𝐔).σ (𝐖 x ed) lab 1 E (plusRootLab ws hE hid) p W o ρ) (z : 𝒵)
    {turn : ℕ × ℕ → ℕ → Prop} {fr : List ℕ}
    (hfr : FrontFeeds ws (𝐅 turn) (𝐖𝐜) (compressedBase c p 0) fr) :
    (∃ w, 𝐌𝐨 (𝐢𝐧𝐝) w (moveAtEquiv (Expr.top ed (lab z).2.2.2.2.2.2.2.1) ((𝐓𝐋𝐔).lo (𝐋) (𝐥 x))) ∧
          turn w (fr.getD 0 0)) ∧
    (∃ w, 𝐌𝐨 (𝐢𝐧𝐝) w 1 ∧ turn w (fr.getD (1 + vd.length) 0)) := by
  have h := (WireBands.root (𝐓𝐋𝐔) (𝐜𝐝) (𝐚𝐜) (𝐢𝐧) (𝐨𝐮𝐭) (𝐗) ws (plusPasses ws) 1 c (𝐲)).subAt hp
  obtain ⟨hl, ht⟩ := plusWrap1_topCL X hp ha z
  rw [hl] at h
  have h₁ : nVars (𝐂𝐩) = 0 := rfl
  have h₂ : nVars (𝐈) = 0 := rfl
  rw [h₁, h₂, Nat.add_zero] at ht
  exact h.cup_ends_lift (plusAct_unit X (routeTyping X) (concExtra X)) h₀ hu hv (plusWrap1_topCL_typed X hp ha) hfr ht

end SymPlGH.Paper.Section14Record
