module

public import SymPlGH.Paper.Section14PlusDiscFamilyWrapTopInner
public import SymPlGH.Paper.Section14RecordPlusTyping
public import SymPlGH.Evaluation.Odd.Record.Even.EvenStripHandle

/-! Expansion of the compressed subexpression on the inner band of a one-letter wrap. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH SymPlGH.NativeOwner SymPlGH.Record.Direct SymPlGH.Evaluation.Odd.Record
open SymPlGH.Paper.Section14Composite

section Typed
variable {n : ℕ} {S : CouponSignature n} {X : CompressedExpansion S} {ws : WordProgram}
  {c g : CExpr S} {p : List Step} {E : Σ u v, OExpr S u v} {ps : List ℕ}
  {G Z : Type} {readers : Fin n → ℕ} {lab : Z → Expr.Labels G readers E.2.2}
  {u' v' : List (Fin n)} {e' : Expr S u' v'} {lab' : Z → Expr.Labels G readers e'}

/-- Restriction along a compressed path gives the expansion at the same labelled position. -/
theorem compressedSub_expandVars_subAt (hE : CExpr.expandVars X ws c = some (E, ps))
    (hp : compressedSub c p = some g) (ha : subAt E.2.2 lab p = some ⟨u', v', e', lab'⟩) :
    ∃ ps', CExpr.expandVars X ws g = some (⟨u', v', e'⟩, ps') := by
  induction p generalizing c E ps with
  | nil =>
    simp only [compressedSub, Option.some.injEq] at hp
    subst g
    obtain ⟨u, v, e⟩ := E
    rw [subAt_nil] at ha
    cases ha
    exact ⟨ps, hE⟩
  | cons s p ih =>
    cases c <;> cases s <;> simp only [compressedSub, reduceCtorEq] at hp
    · obtain ⟨_, _, _, _, _, _, _, hf, -, rfl, -⟩ := expandVars_comp_inv hE
      simp only [subAt] at ha
      exact ih hf hp ha
    · obtain ⟨_, _, _, _, _, _, _, -, hk, rfl, -⟩ := expandVars_comp_inv hE
      simp only [subAt] at ha
      exact ih hk hp ha
    · obtain ⟨_, _, _, _, _, _, _, _, hf, -, rfl, -⟩ := expandVars_tensor_inv hE
      simp only [subAt] at ha
      exact ih hf hp ha
    · obtain ⟨_, _, _, _, _, _, _, _, -, hk, rfl, -⟩ := expandVars_tensor_inv hE
      simp only [subAt] at ha
      exact ih hk hp ha

/-- A designated occurrence determines the expansion of its compressed subexpression. -/
theorem compressedSub_expandVars_discAt {H : Type} [Group H] {σ : Fin n → H} {ρ l : H}
    {W : List (Fin n)} {o : ℕ} (hE : CExpr.expandVars X ws c = some (E, ps))
    (hp : compressedSub c p = some g) (ha : DiscAt σ e' lab' ρ E.2.2 lab p W o l) :
    ∃ ps', CExpr.expandVars X ws g = some (⟨u', v', e'⟩, ps') :=
  compressedSub_expandVars_subAt hE hp ha.subAt_eq

end Typed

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
local notation "𝐔" => plusRD X (routeTyping X) (concExtra X)
local notation "𝐓𝐃" => plusTDatum X (routeTyping X) (concExtra X)
local notation "𝐏" => (𝐓𝐃).Perms
local notation "𝐗" => plusX X (routeTyping X) (concExtra X)
local notation "𝐫𝐝" => fun a => (𝐔).readerCount a
local notation "𝐖" => plusWrap1E X (routeTyping X) (concExtra X)
local notation "𝒵" => Fin (∑ j, (𝐓𝐋𝐔).textWidth (plusTD_laws X (routeTyping X) (concExtra X)) (le_refl _) E
  (CExpr.selectOf (𝐗) ws hE) j) → Fin (𝐓𝐃).slotWidth

variable {ws : WordProgram} {c : CExpr (𝐔).signature} {E : Expr (𝐔).signature [] []}
  {ps : List ℕ} {hE : CExpr.expandVars (𝐗) ws c = some (⟨[], [], E⟩, ps)}

set_option maxHeartbeats 4000000

/-- The inner band has exactly the type of the inner disc in the labelled wrap. -/
theorem plusWrap1_topCL_typed {p : List Step} {g₁ g₂ b : CExpr (𝐔).signature} {u v : ℕ × Bool}
    (hp : compressedSub c p = some (.comp g₁ (.comp g₂ (.tensor (.identity u) (.tensor b (.identity v))))))
    {x : Letter} {vd : List (Fin (𝐔).letters)} {ed : Expr (𝐔).signature [] vd}
    {lab : 𝒵 → Expr.Labels 𝐏 (𝐫𝐝) (𝐖 x ed)} {W : List (Fin (𝐔).letters)} {o : ℕ}
    {ρ : Equiv.Perm 𝐕} {hid : 𝒵 → ℕ → Fin (textLabelCount (𝐓𝐃))}
    (ha : DiscAt (𝐓𝐋𝐔).σ (𝐖 x ed) lab 1 E (plusRootLab ws hE hid) p W o ρ) :
    CExpr.Typed (𝐗) ws b [] vd := by
  have hp' : compressedSub c (p ++ wrapSteps) = some b := by
    refine (compressedSub_append (P := plusDataKit X (routeBlocks X) (routeBanks X)) wrapSteps hp).trans ?_
    simp only [wrapSteps, compressedSub]
    cases b <;> rfl
  have hi := (plusWrap1_inner_at X x ed lab ρ).trans ha
  obtain ⟨ps', h'⟩ := compressedSub_expandVars_discAt hE hp' hi
  exact ⟨ed, ps', h'⟩


end SymPlGH.Paper.Section14Record
