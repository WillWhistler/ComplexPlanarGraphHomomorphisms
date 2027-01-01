module

public import SymPlGH.Paper.Section14PlusDiscFamilyWrapTop
public import SymPlGH.Paper.Section14PlusDiscFamilyWrapInnerAt

/-! The inner top in the move across a one-letter wrap, at the variable offset of the band. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH SymPlGH.NativeOwner SymPlGH.Record.Direct SymPlGH.Evaluation.Odd.Record
open SymPlGH.Paper.Section14Composite

section Paths
variable {n : ℕ} {S : CouponSignature n} {H : Type} [Group H]

/-- At a concatenation of paths the variable offset accumulates along the two paths. -/
theorem wireBaseV_append {c f : CExpr S} {p : List Step} (q : List Step)
    (hp : compressedSub c p = some f) (vb : ℕ) :
    wireBaseV c (p ++ q) vb = wireBaseV f q (wireBaseV c p vb) := by
  induction p generalizing c vb with
  | nil =>
    simp only [compressedSub, Option.some.injEq] at hp
    subst f
    simp only [List.nil_append, wireBaseV]
  | cons s p ih =>
    cases c <;> cases s <;> simp only [compressedSub, reduceCtorEq] at hp
    all_goals simp only [List.cons_append, wireBaseV]; exact ih hp _

/-- At a concatenation of paths the right lift accumulates along the two paths. -/
theorem wireLift_append (outP : CExpr S → H) {c f : CExpr S} {p : List Step} (q : List Step)
    (hp : compressedSub c p = some f) (l : H) :
    wireLift outP c (p ++ q) l = wireLift outP f q (wireLift outP c p l) := by
  induction p generalizing c l with
  | nil =>
    simp only [compressedSub, Option.some.injEq] at hp
    subst f
    simp only [List.nil_append, wireLift]
  | cons s p ih =>
    cases c <;> cases s <;> simp only [compressedSub, reduceCtorEq] at hp
    all_goals simp only [List.cons_append, wireLift]; exact ih hp _

end Paths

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

/-- The top in the band over the inner disc, with the same offset and lift as in `WireBands.leftArm`. -/
theorem plusWrap1_topCL {p : List Step} {g₁ g₂ b : CExpr (𝐔).signature} {u v : ℕ × Bool}
    (hp : compressedSub c p = some (.comp g₁ (.comp g₂ (.tensor (.identity u) (.tensor b (.identity v))))))
    {x : Letter} {vd : List (Fin (𝐔).letters)} {ed : Expr (𝐔).signature [] vd}
    {lab : 𝒵 → Expr.Labels 𝐏 (𝐫𝐝) (𝐖 x ed)} {W : List (Fin (𝐔).letters)} {o : ℕ}
    {ρ : Equiv.Perm 𝐕} {hid : 𝒵 → ℕ → Fin (textLabelCount (𝐓𝐃))}
    (ha : DiscAt (𝐓𝐋𝐔).σ (𝐖 x ed) lab 1 E (plusRootLab ws hE hid) p W o ρ) (z : 𝒵) :
    wireLift (𝐨𝐮𝐭) c p 1 = ρ ∧
    (𝐓𝐩) b (((𝐲).drop (wireBaseV c p 0 + nVars g₁ + nVars g₂)).take (nVars b))
        (permLift ((𝐨𝐮𝐭) (.identity v)) ρ) =
      Expr.top ed (lab z).2.2.2.2.2.2.2.1 := by
  have hρ := (plusRootLab_topCL hp ha z).1
  have hp' : compressedSub c (p ++ wrapSteps) = some b := by
    refine (compressedSub_append (P := plusDataKit X (routeBlocks X) (routeBanks X)) wrapSteps hp).trans ?_
    simp only [wrapSteps, compressedSub]
    cases b <;> rfl
  have hi := (plusWrap1_inner_at X x ed lab ρ).trans ha
  obtain ⟨hl, ht⟩ := plusRootLab_topCL hp' hi z
  rw [wireLift_append _ _ hp, hρ] at hl
  rw [wireBaseV_append _ hp] at ht
  simp only [wireLift, wrapSteps] at hl
  rw [← hl] at ht
  refine ⟨hρ, ?_⟩
  simpa only [wireBaseV, wrapSteps, nVars, CExpr.varKinds, List.length_nil, Nat.add_zero] using ht


end SymPlGH.Paper.Section14Record
