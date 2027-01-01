module

public import SymPlGH.Paper.Section14PlusTableRootRun
public import SymPlGH.Paper.Section14PlusRootOccKey

/-! # The occurrences of the seam disc at the actual root data -/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section14Record

open SymPlGH SymPlGH.Core SymPlGH.Record.Direct SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Odd.Record SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle SymPlGH.NativeOwner
  SymPlGH.Paper.Decorations SymPlGH.Paper.WireSystemRoute SymPlGH.Paper.Section14RecordKit SymPlGH.Paper.MovingNames
  SymPlGH.Evaluation.Summation SymPlGH.Problem.CaiChen
open SymPlGH.Paper.Section14Composite

attribute [local instance] Classical.propDecidable

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]
  {period' : ℕ} {Cp : FramedCyclicPresentation D period'} (S : Section14Concrete X Cp)

set_option quotPrecheck false
set_option hygiene false

local notation "𝐓𝐃" => plusTDatum X (routeTyping X) (concExtra X)
/-- The lifted letters of the expansion on the letters of its untyped datum. -/
local notation "𝐓𝐋𝐔" => routeLiftedU (plusTD X (routeTyping X) (concExtra X)) (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routePerm X) (plusCore X (routeTyping X) (concExtra X))
/-- The keys of the expansion. -/
local notation "𝐤𝐓" => Record.textKeys (concreteCat X) (recordKit X Cp.tagPeriod) (rotT r) r
/-- The keys of the disc of the root with seams. -/
local notation "𝐤𝐃" => Record.discKeys' (concreteCat X) (recordKit X Cp.tagPeriod) (plusSeamCands X) r (rotD r) root

variable (rotT : Record → ℕ → ℕ → ℕ → ℕ → ℕ → (ℕ → List PlusVarKey) → List PlusVarKey)
  (rotD : Record → ℕ → ℕ → ℕ → ℕ → ℕ → List PlusVarKey → List PlusVarKey) (s₁ : Fin 𝐓𝐃.slotWidth)
  (hS : PlusRootStarts X S)

set_option maxHeartbeats 4000000 in
/-- At the root every occurrence is fixed to the identity on the text domain or
copies a text occurrence at the same twist. Only the coupon part of the lift laws
is required. -/
theorem plusRootRunOf_rootOccFrom (words : List GroupWordNode)
    (hcoupon : ∀ x r t, plusFoldText X S x = some ⟨r, t⟩ → ∀ root, (S.pieces.run x).outcome = some (r, root) →
      ∀ tD : PlusDiscText X Cp r, tD.IsRoot' (plusSeamCands X) root →
      PlusOneStart X (runWs X Cp r)
        (flatten (concreteCat X) r.program (tD.Δ.term (plusKinds (concreteCat X) r.program))) →
        ∀ v v' k, keyVarMap (psT := t.ps) 𝐤𝐓 𝐤𝐃 v = some v' → Expr.coordCoupon tD.E (tD.ps.get v) = some k →
          Expr.coordCoupon t.E (t.ps.get v') = some k ∧
            (coordLift (𝐓𝐋𝐔).σ 1 tD.E (tD.ps.get v) = coordLift (𝐓𝐋𝐔).σ 1 t.E (t.ps.get v') ∨
              ∀ ρ, (𝐓𝐃).LiftNatural (plusTD_laws X (routeTyping X) (concExtra X)) (𝐓𝐋𝐔).dim (𝐓𝐋𝐔).σ
                ((𝐓𝐋𝐔).passage (plusTD_laws X (routeTyping X) (concExtra X)))
                (routeMat (plusCore X (routeTyping X) (concExtra X)) (rangeSection (routeLetters X).K)
                  (starRingEnd (routeLetters X).K.K)) (plusTwist X (routeTyping X) (concExtra X)) ρ k)) :
    ∀ x r t, plusFoldText X S x = some ⟨r, t⟩ →
      RootOccFrom t.hE
        (plusRootRunOf X S (rotT := rotT) (rotD := rotD) (s₁ := s₁) (hS := hS) x r t).tD.hE
        (plusRootRunOf X S (rotT := rotT) (rotD := rotD) (s₁ := s₁) (hS := hS) x r t).relabel words := by
  intro x r t hx
  have h : ∃ root, (S.pieces.run x).outcome = some (r, root) := plusFoldText_outcome X S hx
  obtain ⟨hroot, hstart, -, -⟩ := (hS x r h.choose h.choose_spec).choose_spec
  have he : plusRootRunOf X S (rotT := rotT) (rotD := rotD) (s₁ := s₁) (hS := hS) x r t =
      plusRootReadRun X (plusSeamCands X) (rotT r) (rotD r) h.choose t (hS x r h.choose h.choose_spec).choose
        (fun _ => plusFillTuple (hS x r h.choose h.choose_spec).choose.hE (fun _ => some (textLabelCode 𝐓𝐃 1)) s₁)
        (fun _ => True) (fun _ _ => textLabelCode 𝐓𝐃 1) := by
    unfold plusRootRunOf
    rw [dite_eq_left h]
  rw [he]
  exact rootOccFrom_keyRelabel _ _ (hcoupon x r t hx _ h.choose_spec _ hroot hstart) words


end SymPlGH.Paper.Section14Record
