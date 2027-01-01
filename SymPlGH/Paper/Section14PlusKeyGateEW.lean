module
public import SymPlGH.Paper.Section14PlusKeyGateEWCore

@[expose] public section

noncomputable section
set_option autoImplicit false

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

local notation "𝐑" => routeTyping X
local notation "𝐞" => concExtra X
local notation "𝐓𝐋𝐔" => routeLiftedU (plusTD X 𝐑 𝐞) (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routePerm X) (plusCore X 𝐑 𝐞)
local notation "𝐀" s:arg => colourAt X 𝐑 s false
local notation "𝐥𝐨" => plusLo X 𝐑 𝐞
local notation "𝐔" => plusRD X 𝐑 𝐞
local notation "𝐆" => plusKeyGD X
local notation "𝐒" => (𝐔).withMirrors.signature
local notation "𝐈" => (𝐔).embedIdx
local notation "𝐄𝐖" => ewVal (𝐆) (𝐈) (𝐔).input_embedIdx (𝐔).output_embedIdx (plusNumJ X 0 0)
set_option maxHeartbeats 2000000

section Split

open PlanarCounting.Statement (ExactFieldPresentation)

/-- The appended-word identity after changing the coupon signature. -/
theorem ewVal_append {L' : ExactFieldPresentation} {RD : RecordDatum L'} {H : Type} [Group H]
    {TL : LiftedLetters RD (𝐔).letters H} {S : CouponSignature (𝐔).letters}
    (Cg : GateData TL S) (f : Fin (𝐔).signature.coupons → Fin S.coupons)
    (hi : ∀ k, S.input (f k) = (𝐔).signature.input k)
    (ho : ∀ k, S.output (f k) = (𝐔).signature.output k) (v₀ : ∀ a, Fin (Cg.readers a)) (s : Bool) :
    ∀ (P Q : Word) {e : OExpr (𝐔).signature _ _} {eP : OExpr (𝐔).signature _ _} {eQ : OExpr (𝐔).signature _ _},
      crossWordR X 𝐑 𝐞 s false false (P ++ Q) = some e → crossWordR X 𝐑 𝐞 s false false P = some eP →
      crossWordR X 𝐑 𝐞 s false false Q = some eQ →
      (∀ y ∈ P ++ Q, ∀ e₁, crossOneR X 𝐑 𝐞 s false false y = some e₁ → Expr.Untwisted TL.σ e₁) →
      ∀ (hp : wordPerm TL.σ (((P ++ Q) ++ [𝐀 s]).map (𝐥𝐨)) =
          wordPerm TL.σ ((𝐀 s :: (P ++ Q)).map (𝐥𝐨)))
        (hpP : wordPerm TL.σ ((P ++ [𝐀 s]).map (𝐥𝐨)) = wordPerm TL.σ ((𝐀 s :: P).map (𝐥𝐨)))
        (hpQ : wordPerm TL.σ ((Q ++ [𝐀 s]).map (𝐥𝐨)) = wordPerm TL.σ ((𝐀 s :: Q).map (𝐥𝐨))),
      ewVal Cg f hi ho v₀ e hp =
        (ids Cg (P.map (𝐥𝐨)) ⊠ₗ ewVal Cg f hi ho v₀ eQ hpQ) ≫ₗ (ewVal Cg f hi ho v₀ eP hpP ⊠ₗ ids Cg (Q.map (𝐥𝐨)))
  | [], Q, e, eP, eQ, he, hP', hQ', _, hp, hpP, hpQ => by
      have he' : crossWordR X 𝐑 𝐞 s false false Q = some e := he
      obtain rfl := Option.some.inj (he'.symm.trans hQ')
      obtain rfl := (Option.some.inj hP').symm
      rw [show ids Cg (([] : Word).map (𝐥𝐨)) = ids Cg [] from rfl, ids_nil_tensor, ewVal_castSource,
        ewVal_id, ids_tensor_ids]
      exact (comp_ids_of Cg rfl).symm
  | y :: P', Q, e, eP, eQ, he, hP', hQ', hU, hp, hpP, hpQ => by
      obtain ⟨e₁, e₂, h₁, h₂, rfl⟩ := crossWordR_cons X 𝐑 𝐞 s false false y (P' ++ Q) he
      obtain ⟨e₁', eP', h₁', hP'', rfl⟩ := crossWordR_cons X 𝐑 𝐞 s false false y P' hP'
      obtain rfl := Option.some.inj (h₁.symm.trans h₁')
      have hU' : ∀ z ∈ P' ++ Q, ∀ e', crossOneR X 𝐑 𝐞 s false false z = some e' → Expr.Untwisted TL.σ e' :=
        fun z hz => hU z (List.mem_cons_of_mem _ hz)
      have p₁ := wordPerm_eq_of_untwisted e₁ (hU y (List.mem_cons_self ..) e₁ h₁)
      have p₂ := wordPerm_eq_of_untwisted e₂ ((untwisted_crossWordR_iff X 𝐑 𝐞 TL.σ s false false (P' ++ Q) h₂).mpr hU')
      have pP := wordPerm_eq_of_untwisted eP' ((untwisted_crossWordR_iff X 𝐑 𝐞 TL.σ s false false P' hP'').mpr
        (fun z hz => hU' z (List.mem_append_left _ hz)))
      rw [ewVal_crossStep Cg f hi ho v₀ e₂ e₁ _ _ _ hp p₁ p₂,
        ewVal_crossStep Cg f hi ho v₀ eP' e₁ _ _ _ hpP p₁ pP,
        ewVal_append Cg f hi ho v₀ s P' Q h₂ hP'' hQ' hU' p₂ pP hpQ]
      exact crossAppend_layers Cg _ _ _ _ _ _ _ _ rfl (by simp [ewVal]) rfl rfl (by simp)

end Split

/-- A colour crossing an appended word first passes the suffix, then the prefix. -/
theorem plusCrossEW_append (s : Bool) (P Q : Word) (hold : ∀ a ∈ P ++ Q, a.1 ∈ (concreteCat X).oldNames)
    {E : GateValue (𝐆)} (h : plusCrossEW X s (P ++ Q) = some E) :
    ∃ F G, plusCrossEW X s P = some F ∧ plusCrossEW X s Q = some G ∧
      E = (ids (𝐆) (P.map (𝐥𝐨)) ⊠ₗ G) ≫ₗ (F ⊠ₗ ids (𝐆) (Q.map (𝐥𝐨))) := by
  obtain ⟨e,he⟩ := Option.isSome_iff_exists.mp
    (crossWordR_isSome X 𝐑 𝐞 s false false (P ++ Q) (fun a ha => routeNames_old X 𝐑 _ (hold a ha)))
  obtain ⟨eP,eQ,hP,hQ,-⟩ := crossWordR_append X 𝐑 𝐞 s false false P Q he
  have hL : ∀ a ∈ P, a.1 ∈ (concreteCat X).oldNames := fun a ha => hold a (List.mem_append_left _ ha)
  have hR : ∀ a ∈ Q, a.1 ∈ (concreteCat X).oldNames := fun a ha => hold a (List.mem_append_right _ ha)
  have hU := (untwisted_crossWordR_iff X 𝐑 𝐞 (𝐓𝐋𝐔).σ s false false (P ++ Q) he).mp
    (plusCrossEW_untwisted X s (P ++ Q) hold he)
  refine ⟨_, _, plusCrossEW_eval X s P hL hP, plusCrossEW_eval X s Q hR hQ, ?_⟩
  refine (Option.some.inj (h.symm.trans (plusCrossEW_eval X s (P ++ Q) hold he))).trans ?_
  exact ewVal_append X (𝐆) (𝐈) (𝐔).input_embedIdx (𝐔).output_embedIdx (plusNumJ X 0 0)
    s P Q he hP hQ hU _ _ _

/-- For the dual of a nonempty word the final letter is the dual of its first letter. -/
theorem plusCrossEW_dual_cons (s : Bool) (x : Letter) (xs : Word)
    (hold : ∀ a ∈ x :: xs, a.1 ∈ (concreteCat X).oldNames)
    {E : GateValue (𝐆)} (h : plusCrossEW X s (WordNode.dualWord (x :: xs)) = some E) :
    ∃ F G, plusCrossEW X s (WordNode.dualWord xs) = some F ∧
      plusCrossEW X s (WordNode.dualWord [x]) = some G ∧
      E = (ids (𝐆) ((WordNode.dualWord xs).map (𝐥𝐨)) ⊠ₗ G) ≫ₗ
        (F ⊠ₗ ids (𝐆) ((WordNode.dualWord [x]).map (𝐥𝐨))) := by
  have hd : WordNode.dualWord (x :: xs) = WordNode.dualWord xs ++ WordNode.dualWord [x] := by
    simp [WordNode.dualWord]
  have hD : ∀ y ∈ WordNode.dualWord (x :: xs), y.1 ∈ (concreteCat X).oldNames := by
    intro y hy
    simp only [WordNode.dualWord, List.mem_reverse, List.mem_map] at hy
    obtain ⟨z,hz,rfl⟩ := hy
    exact hold z hz
  rw [hd] at h hD
  exact plusCrossEW_append X s _ _ hD h

end SymPlGH.Paper.Section14Record
