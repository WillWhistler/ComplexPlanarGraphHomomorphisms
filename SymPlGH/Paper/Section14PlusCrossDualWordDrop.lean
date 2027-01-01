module

public import SymPlGH.Paper.Section14PlusCrossDualWordRight

/-! # Replacing all readers in the bent crossing, and its right inverse -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Record
  SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle SymPlGH.NativeOwner SymPlGH.Paper.StepsDiscs
open scoped Kronecker


section
variable {n : ℕ} {S : CouponSignature n} {Y : List (Fin n)} {c c₁ c'₀ c'₁ : Fin n}
  (cA : OExpr S [] [c₁, c'₁]) (Lx : OExpr S ([] ++ (Y ++ [c₁])) ([c] ++ Y)) (kA : OExpr S [c'₀, c] [])
local notation "𝐐" => (fun _ : ℕ => true)

private theorem dropAll_castSource {u u' v : List (Fin n)} (h : u = u') (e : OExpr S u v) :
    dropReads 𝐐 (castSource h e) = castSource h (dropReads 𝐐 e) := by
  subst h
  rfl

theorem dropReads_crossDualXW_true :
    dropReads 𝐐 (crossDualXW cA Lx kA) =
      crossDualXW (dropReads 𝐐 cA) (dropReads 𝐐 Lx) (dropReads 𝐐 kA) := by
  simp only [crossDualXW, dropReads, dropAll_castSource]

theorem untwisted_crossDualXW_iff {H : Type} [Group H] {σ : Fin n → H} :
    Expr.Untwisted σ (crossDualXW cA Lx kA) ↔
      Expr.Untwisted σ cA ∧ Expr.Untwisted σ Lx ∧ Expr.Untwisted σ kA := by
  constructor
  · intro h
    have hr := (untwisted_castSource _ _).mp h.2
    exact ⟨h.1.2.2, hr.1.2.1, ((untwisted_castSource _ _).mp hr.2).1⟩
  · rintro ⟨hc, hl, hk⟩
    exact ⟨⟨trivial, trivial, hc⟩, (untwisted_castSource _ _).mpr ⟨⟨trivial, hl, trivial⟩,
      (untwisted_castSource _ _).mpr ⟨hk, trivial, trivial⟩⟩⟩
end

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]
  (R : RouteTyping) (ex : List PlusKey)

set_option quotPrecheck false
set_option hygiene false
/-- The range section of the field of the route. -/
local notation "𝐟" => rangeSection (routeLetters X).K
/-- The conjugation of the field of the route. -/
local notation "𝐜" => starRingEnd (routeLetters X).K.K

local notation "𝐓𝐋𝐔" => routeLiftedU (plusTD X R ex) (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routePerm X) (plusCore X R ex)

/-- The typed letter of a letter at a lift. -/
local notation "𝐭𝐋" => routeTypedLetter (routeKeyData X R).names (routePerm X)


local notation "𝐑" => plusTDatum X R ex
local notation "𝐒" => (plusRD X R ex).signature
local notation "𝐀" => colourAt X R s false
local notation "𝐜₀" => plusLo X R ex 𝐀
local notation "𝐜₁" => plusLo X R ex (dualLetter 𝐀)
local notation "𝐓" => (fun _ : ℕ => true)
local notation "𝐈" => plusTypedImage X R ex
local notation "𝐂" => dropReads 𝐓 (plusRC X R ex 𝐀)
local notation "𝐊" => dropReads 𝐓 (plusRK X R ex 𝐀)

set_option maxHeartbeats 3000000 in
theorem plusCrossDualXW_drop_rightInv_of (s : Bool) {Y : List (Fin (plusRD X R ex).letters)}
    (Lx : OExpr 𝐒 ([] ++ (Y ++ [𝐜₀])) ([𝐜₀] ++ Y))
    (Q : ℕ → Bool)
    (hQ : ∀ i ∈ readSlots (crossDualXW (plusRC X R ex 𝐀) Lx (plusRK X R ex 𝐀)), Q i = true)
    (κ : Equiv.Perm (ClassVariant D DL DR C))
    (h : Expr.Untwisted (𝐓𝐋𝐔).σ (dropReads Q (crossDualXW (plusRC X R ex 𝐀) Lx (plusRK X R ex 𝐀))))
    (hp : ∀ (hL : Expr.Untwisted (𝐓𝐋𝐔).σ (dropReads 𝐓 Lx)) (LS : OExpr (𝐑).signature ([] ++ ((𝐓𝐋𝐔).word Y (leftLift (𝐓𝐋𝐔).σ Y κ) ++ [(𝐓𝐋𝐔).lo κ 𝐜₀]))
      ([(𝐓𝐋𝐔).lo (leftLift (𝐓𝐋𝐔).σ Y κ) 𝐜₀] ++ (𝐓𝐋𝐔).word Y (leftLift (𝐓𝐋𝐔).σ Y κ))),
      (⟨_, _, LS⟩ : Σ u v, OExpr (𝐑).signature u v) = ⟨_, _, LiftedLetters.typedImage 𝐈 κ (dropReads 𝐓 Lx) hL⟩ →
        Expr.PlainPass 𝐑 LS ∧ BentLawW (𝐑).letterDim 𝐜 (Expr.value (𝐑).letterDim (𝐑).signatureMat LS)) :
    RightInvProp 𝐑 (plusTD_laws X R ex) _ _ (LiftedLetters.typedImage 𝐈 κ _ h) := by
  revert h
  rw [(dropReads_eq_true Q _ hQ).trans
    (dropReads_crossDualXW_true (Y := Y) (plusRC X R ex 𝐀) Lx (plusRK X R ex 𝐀))]
  intro h
  obtain ⟨hC, hL, hK⟩ := (untwisted_crossDualXW_iff (Y := Y) 𝐂 (dropReads 𝐓 Lx) 𝐊).mp h
  exact plusCrossDualXW_rightInv_of X R ex s (dropReads 𝐓 Lx) κ hC hL hK (hp hL)
end SymPlGH.Paper.Section14Record
