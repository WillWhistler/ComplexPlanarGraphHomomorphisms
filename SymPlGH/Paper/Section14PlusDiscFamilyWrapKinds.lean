module

public import SymPlGH.Paper.Section14PlusDiscFamilyWrapMatchKind
public import SymPlGH.Paper.Section14PlusDiscFamilyWrapTopInner

/-! Both reader coordinates of the cup in a one-letter wrap inside an expanded root. -/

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

/-- The left reader lies two slots inside the pair of readers. -/
private theorem wrapMatch_left_kind {L : ExactFieldPresentation} {RD : RecordDatum L} {n : ℕ}
    {H : Type} [Group H] (TL : LiftedLetters RD n H) {S : CouponSignature n} (ρ : H)
    {a b : Fin n} {v : List (Fin n)} (f : Expr S [] [a,b]) (g : Expr S [a,b] v)
    (hf : Expr.arity f = 7) :
    let e := Expr.comp (Expr.tensor (Expr.id []) (Expr.comp f (readsOn [a,b]))) g
    13 < Expr.arity e ∧ TL.kindAt ρ e 13 = .reader (TL.lo (leftLift TL.σ [a] (leftLift TL.σ [b] ρ)) a) := by
  intro e
  have h1 := kindShift_comp_left (TL := TL) ρ (Expr.tensor (Expr.id []) (Expr.comp f (readsOn [a,b]))) g
  have h2 := kindShift_tensor_right (TL := TL) ρ (Expr.id []) (Expr.comp f (readsOn [a,b]))
  have h3 := kindShift_comp_right (TL := TL) ρ f (readsOn [a,b])
  have h : KindShift TL ρ e 11 ρ (readsOn [a,b]) := by
    have h := (h1.trans h2).trans h3
    rw [hf] at h
    exact h
  refine ⟨?_, (h.2 2 (by change 2 < 7; decide)).trans ?_⟩
  · exact lt_of_lt_of_le (by change 13 < 11 + 7; decide) h.1
  · rfl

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

local notation "𝐥" => plusLo X (routeTyping X) (concExtra X)
local notation "𝐚" => (𝐥) (dualLetter x)
local notation "𝐞" => (𝐖) x ed

/-- The lifted reader of the left leg in the wrap expression. -/
theorem plusWrapMatch_kind13 (ρ : Equiv.Perm (ClassVariant D DL DR C))
    (x : Letter) {vd : List (Fin (𝐔).letters)} (ed : OExpr (𝐔).signature [] vd) :
    13 < Expr.arity (𝐞) ∧ (𝐓𝐋𝐔).kindAt ρ (𝐞) 13 =
      .reader ((𝐓𝐋𝐔).lo (leftLift (𝐓𝐋𝐔).σ [(𝐥) x] (leftLift (𝐓𝐋𝐔).σ [(𝐚)] ρ)) ((𝐥) x)) := by
  let f := wordCup (𝐥) (letterCupOf (𝐥) ((plusCore X (routeTyping X) (concExtra X)).lo_dual_datum
    (f := rangeSection (routeLetters X).K) (conj := starRingEnd (routeLetters X).K.K))) [x]
  let g := Expr.comp (Expr.tensor (Expr.id [(𝐥) x]) (Expr.id [(𝐚)]))
    (Expr.tensor (Expr.id [(𝐥) x]) (Expr.tensor ed (Expr.id [(𝐚)])))
  have hf : Expr.arity f = 7 := by simp [f, wordCup, letterCupOf, Expr.arity]
  exact wrapMatch_left_kind (𝐓𝐋𝐔) ρ (a := (𝐥) x) (b := (𝐚)) f g hf

/-- Both coordinates are below the root arity, with the displayed local lifts. -/
theorem plusWrap1_root_kinds_at {p : List Step}
    {x : Letter} {vd : List (Fin (𝐔).letters)} {ed : Expr (𝐔).signature [] vd}
    {lab : 𝒵 → Expr.Labels 𝐏 (𝐫𝐝) (𝐖 x ed)} {W : List (Fin (𝐔).letters)} {o : ℕ}
    {ρ : Equiv.Perm 𝐕} {hid : 𝒵 → ℕ → Fin (textLabelCount (𝐓𝐃))}
    (ha : DiscAt (𝐓𝐋𝐔).σ (𝐖 x ed) lab 1 E (plusRootLab ws hE hid) p W o ρ) :
    offAt E p + 13 < Expr.arity E ∧ offAt E p + 16 < Expr.arity E ∧
    (𝐓𝐋𝐔).kindAt 1 E (offAt E p + 13) =
      .reader ((𝐓𝐋𝐔).lo (leftLift (𝐓𝐋𝐔).σ [𝐥 x] (leftLift (𝐓𝐋𝐔).σ [(𝐚)] ρ)) (𝐥 x)) ∧
    (𝐓𝐋𝐔).kindAt 1 E (offAt E p + 16) =
      .reader ((𝐓𝐋𝐔).lo (leftLift (𝐓𝐋𝐔).σ [(𝐚)] ρ) (𝐚)) := by
  have ho : offAt E p = o := by
    simpa only [List.append_nil, offAt_nil, Nat.add_zero] using (ha.offAt_append []).1
  have h₁ := plusWrapMatch_kind13 X ρ x ed
  have h₂ := plusWrapMatch_kind16 X ρ x ed
  rw [ho]
  refine ⟨lt_of_lt_of_le (Nat.add_lt_add_left h₁.1 o) ha.arity_le,
    lt_of_lt_of_le (Nat.add_lt_add_left h₂.1 o) ha.arity_le, ?_, ?_⟩
  · rw [Nat.add_comm o 13, DiscAt.kindAt (𝐓𝐋𝐔) ha 13 h₁.1]
    exact h₁.2
  · rw [Nat.add_comm o 16, DiscAt.kindAt (𝐓𝐋𝐔) ha 16 h₂.1]
    exact h₂.2

/-- The wrap cup has a reader on the letter and one on its dual. -/
theorem plusWrap1_root_kinds {p : List Step}
    {x : Letter} {vd : List (Fin (𝐔).letters)} {ed : Expr (𝐔).signature [] vd}
    {lab : 𝒵 → Expr.Labels 𝐏 (𝐫𝐝) (𝐖 x ed)} {W : List (Fin (𝐔).letters)} {o : ℕ}
    {ρ : Equiv.Perm 𝐕} {hid : 𝒵 → ℕ → Fin (textLabelCount (𝐓𝐃))}
    (ha : DiscAt (𝐓𝐋𝐔).σ (𝐖 x ed) lab 1 E (plusRootLab ws hE hid) p W o ρ) :
    (∃ l₁, (𝐓𝐋𝐔).kindAt 1 E (offAt E p + 13) = .reader ((𝐓𝐋𝐔).lo l₁ (𝐥 x))) ∧
    ∃ l₂, (𝐓𝐋𝐔).kindAt 1 E (offAt E p + 16) = .reader ((𝐓𝐋𝐔).lo l₂ (𝐥 (dualLetter x))) := by
  obtain ⟨-, -, h₁, h₂⟩ := plusWrap1_root_kinds_at X ha
  exact ⟨⟨_, h₁⟩, ⟨_, h₂⟩⟩


end SymPlGH.Paper.Section14Record
