module

public import SymPlGH.Paper.Section14PlusWrapCrossLetterMap
public import SymPlGH.Paper.Section14PlusKeyGateCupsOn
public import SymPlGH.Paper.Section14PlusColourRule3Key
public import SymPlGH.Paper.Section14PlusCrossWrapChiDrop

/-! # Agreement of the one-letter reader with a prescribed valid reader slot -/
@[expose] public section
noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.StepsDiscs.GateValue
open SymPlGH SymPlGH.Record.Direct SymPlGH.Evaluation.Odd.Record SymPlGH.Paper.Section14Record
open PlanarCounting.Statement (ExactFieldPresentation)

variable {L : ExactFieldPresentation} {R : RecordDatum L} {n : ℕ} {H : Type} [Group H]
  {T : LiftedLetters R n H} {S S₀ : CouponSignature n} (C : GateData T S)

/-- The fallback of the reader function at numbers outside the allowed range is unused. -/
theorem labF_eq_of_crossAllReads (j : ℕ) : ∀ (F : ℕ → ∀ a, Fin (C.readers a)),
    (∀ k a, j < C.readers a → (F k a).val = j) →
    ∀ {u v : List (Fin n)} (e : Expr S u v) (ℓ : Expr.Labels R.Perms C.readers e),
    LabOne e ℓ → CrossAllReads j e ℓ → labF C F e = ℓ
  | _, _, _, _, .coupon _, ℓ, h, _ => (show ℓ = 1 from h).symm
  | _, _, _, _, .id _, ℓ, h, _ => (show ℓ = 1 from h).symm
  | F, hF, _, _, .read a, ℓ, h, hj => by
      have hi : ℓ.2.val = j := hj 1 (List.mem_singleton_self _)
      have hlt : j < C.readers a := hi ▸ ℓ.2.isLt
      exact Prod.ext (show ℓ.1 = 1 from h).symm (Fin.ext ((hF 0 a hlt).trans hi.symm))
  | F, hF, _, _, .comp f g, ℓ, h, hj => by
      obtain ⟨hf,hg⟩ := crossAllReads_comp hj
      exact Prod.ext h.1.symm (Prod.ext (labF_eq_of_crossAllReads j F hF f _ h.2.1 hf)
        (labF_eq_of_crossAllReads j (fun k => F (k+nReads f)) (fun k => hF _) g _ h.2.2 hg))
  | F, hF, _, _, .tensor f g, ℓ, h, hj => by
      obtain ⟨hf,hg⟩ := crossAllReads_tensor hj
      exact Prod.ext h.1.symm (Prod.ext (labF_eq_of_crossAllReads j F hF f _ h.2.1 hf)
        (labF_eq_of_crossAllReads j (fun k => F (k+nReads f)) (fun k => hF _) g _ h.2.2 hg))

theorem eval_labF_readAt (f : Fin S₀.coupons → Fin S.coupons)
    (hi : ∀ k, S.input (f k) = S₀.input k) (ho : ∀ k, S.output (f k) = S₀.output k)
    {u v : List (Fin n)} (e : Expr S₀ u v) (hp : wordPerm T.σ u = wordPerm T.σ v) (j : ℕ)
    (F : ℕ → ∀ a, Fin (C.readers a)) (hF : ∀ k a, j < C.readers a → (F k a).val = j)
    (h : ∃ ℓ : Expr.Labels R.Perms C.readers e, LabOne _ ℓ ∧ CrossAllReads j e ℓ) :
    eval C (Expr.mapSig f hi ho e) (labF C F _) (labOne_labF C F _) hp = readAt C f hi ho e hp j := by
  obtain ⟨ℓ,hℓ,hj⟩ := h
  have hl := labF_eq_of_crossAllReads C j F hF _ _ (labOne_labelsMap f hi ho e ℓ hℓ)
    ((crossAllReads_labelsMap f hi ho e ℓ).mpr hj)
  rw [← mapped_eq_readAt C f hi ho e ℓ hℓ hp hj]
  exact eval_congr C rfl rfl (HEq.refl _) (heq_of_eq hl)


end SymPlGH.Paper.StepsDiscs.GateValue

namespace SymPlGH.Paper.Section14Record


open SymPlGH.Record.Direct SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Record
  SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle SymPlGH.NativeOwner SymPlGH.Paper.StepsDiscs
open SymPlGH.Paper.Section14Composite SymPlGH.Core SymPlGH.Paper.Decorations SymPlGH.Paper.WireSystemRoute
open SymPlGH.Paper.Section14RecordKit SymPlGH.Paper.StepsDiscs.GateValue

attribute [local instance] Classical.propDecidable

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

local notation "𝐓𝐋𝐔" => routeLiftedU (plusTD X (routeTyping X) (concExtra X)) (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routePerm X) (plusCore X (routeTyping X) (concExtra X))
local notation "𝐔" => plusRD X (routeTyping X) (concExtra X)
local notation "𝐏" => (plusTDatum X (routeTyping X) (concExtra X)).Perms
local notation "𝐂" => plusKeyGD X

theorem plusEvalJ_readAt {u v : List (Fin (𝐔).letters)} (e : Expr (𝐔).signature u v)
    (hp : wordPerm (𝐓𝐋𝐔).σ u = wordPerm (𝐓𝐋𝐔).σ v) (j : ℕ)
    (h : ∃ ℓ : Expr.Labels (𝐏) (𝐂).readers e, LabOne _ ℓ ∧ CrossAllReads j e ℓ) :
    plusEvalJ X ((𝐔).toMirrors e) j =
      some (readAt (𝐂) (𝐔).embedIdx (𝐔).input_embedIdx (𝐔).output_embedIdx e hp j) := by
  have hF : ∀ k a, j < (𝐂).readers a → (plusNumJ X j k a).val = j := by
    intro k a hj
    change j < (𝐔).readerCount a at hj
    simp only [plusNumJ, dite_eq_left hj]
  rw [plusEvalJ, dite_eq_left hp]
  exact congrArg some (eval_labF_readAt (𝐂) (𝐔).embedIdx (𝐔).input_embedIdx (𝐔).output_embedIdx
    e hp j (plusNumJ X j) hF h)

theorem plusCrossRC1_eq_readAt (x : Letter) (j : ℕ) (hx : x.1 ∈ (concreteCat X).oldNames)
    (hrc : ∃ ℓ : Expr.Labels (𝐏) (𝐂).readers (plusRC X (routeTyping X) (concExtra X) x),
      LabOne _ ℓ ∧ CrossAllReads j (plusRC X (routeTyping X) (concExtra X) x) ℓ) :
    plusCrossRC1 X x j =
    some (readAt (𝐂) (𝐔).embedIdx (𝐔).input_embedIdx (𝐔).output_embedIdx
      (plusRC X (routeTyping X) (concExtra X) x)
      (wordPerm_eq_of_untwisted _ (untwisted_plusRC X (routeTyping X) (concExtra X) x)) j) := by
  have h₁ : x ∈ (concreteCat X).letters := mem_nameLetters.mpr (routeNames_old X (routeTyping X) _ hx)
  have h₂ : dualLetter x ∈ (concreteCat X).letters := mem_nameLetters.mpr (routeNames_old X (routeTyping X) _ hx)
  rw [plusCrossRC1, plusMirDrop, readDropK_plusRC X (routeTyping X) (concExtra X) (plusColP X) x
    (plus_colF_old X h₁ hx) (plus_colF_old X h₂ hx)]
  exact plusEvalJ_readAt X _ _ _ hrc


end SymPlGH.Paper.Section14Record
