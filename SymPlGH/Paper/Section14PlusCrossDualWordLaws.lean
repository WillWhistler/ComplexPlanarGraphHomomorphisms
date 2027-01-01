module

public import SymPlGH.Paper.Section14PlusCrossDualWordDrop
public import SymPlGH.Paper.Section14PlusCrossDualSquare

/-!
# The dual colour passing a whole word, its colour readers replaced, at `D⁺` (Lemma 14.51)

In the proof of Lemma 14.51 (Rule 2) a whole string `Y` wraps a disc; the crossings of its letters with the colour
wires of the port are unitary and respect the numbered parts number by number. The dual colour passing `Y` is the
colour passing `Y` from its right bent along the read cup and cap of the colour (`crossDualXW`); every reader in it is
a colour reader and is replaced by an identity. At every right lift its typed image carries the readers of `Y` from
after the dual colour to before it and has a right inverse (`plusCrossDualXW_drop_laws`), once the typed colour
passing `Y` from its right, its readers replaced, is plain, satisfies the bent law and carries the readers of `Y`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Record
  SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle SymPlGH.NativeOwner SymPlGH.Paper.StepsDiscs
open scoped Kronecker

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

/-- The conjugation of the field of the route. -/
local notation "𝐜" => starRingEnd (routeLetters X).K.K
/-- The lifted letters of the expansion on the letters of its untyped datum. -/
local notation "𝐓𝐋𝐔" => routeLiftedU (plusTD X R ex) (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routePerm X) (plusCore X R ex)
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
/-- **The typed dual colour passing a word, its colour readers replaced, carries the readers of the word and has a
right inverse** (Lemma 14.51: the crossings are unitary and respect the numbered parts number by number): for the
dual colour passing a word `Y` from its left at `D⁺`, the read cup of the colour `A` of a side, the colour passing
`Y` from its right `Lx`, and the read cap of the colour, with the readers at every reader slot replaced by
identities, the typed image at every right lift `κ` carries the readers of `Y` at every optional position `p` from
after the dual colour to before it, and has a right inverse at every consistent label, when the typed colour passing
`Y` from its right, its readers replaced, is plain, satisfies the bent law and carries the readers of `Y` at `p`
from before the colour to after it. -/
theorem plusCrossDualXW_drop_laws (s : Bool) {Y : List (Fin (plusRD X R ex).letters)}
    (Lx : OExpr 𝐒 ([] ++ (Y ++ [𝐜₀])) ([𝐜₀] ++ Y)) (Q : ℕ → Bool)
    (hQ : ∀ i ∈ readSlots (crossDualXW (plusRC X R ex 𝐀) Lx (plusRK X R ex 𝐀)), Q i = true)
    (κ : Equiv.Perm (ClassVariant D DL DR C))
    (h : Expr.Untwisted (𝐓𝐋𝐔).σ (dropReads Q (crossDualXW (plusRC X R ex 𝐀) Lx (plusRK X R ex 𝐀))))
    (hp : ∀ (hL : Expr.Untwisted (𝐓𝐋𝐔).σ (dropReads 𝐓 Lx))
      (LS : OExpr (𝐑).signature ([] ++ ((𝐓𝐋𝐔).word Y (leftLift (𝐓𝐋𝐔).σ Y κ) ++ [(𝐓𝐋𝐔).lo κ 𝐜₀]))
        ([(𝐓𝐋𝐔).lo (leftLift (𝐓𝐋𝐔).σ Y κ) 𝐜₀] ++ (𝐓𝐋𝐔).word Y (leftLift (𝐓𝐋𝐔).σ Y κ))),
      (⟨_, _, LS⟩ : Σ u v, OExpr (𝐑).signature u v) = ⟨_, _, LiftedLetters.typedImage 𝐈 κ (dropReads 𝐓 Lx) hL⟩ →
        Expr.PlainPass 𝐑 LS ∧ BentLawW (𝐑).letterDim 𝐜 (Expr.value (𝐑).letterDim (𝐑).signatureMat LS))
    (hsq : ∀ (p : ℕ → Option ℕ) (hL : Expr.Untwisted (𝐓𝐋𝐔).σ (dropReads 𝐓 Lx)),
      SquareProp 𝐑 (plusTD_laws X R ex) (appPos Y.length p fun _ => none) (appPos 1 (fun _ => none) p) _ _
        (LiftedLetters.typedImage 𝐈 κ (dropReads 𝐓 Lx) hL)) :
    (∀ p : ℕ → Option ℕ, SquareProp 𝐑 (plusTD_laws X R ex) (appPos 1 (fun _ => none) (appPos Y.length p fun _ => none))
      (appPos Y.length p fun _ => none) _ _ (LiftedLetters.typedImage 𝐈 κ _ h)) ∧
      RightInvProp 𝐑 (plusTD_laws X R ex) _ _ (LiftedLetters.typedImage 𝐈 κ _ h) := by
  refine ⟨fun p => ?_, plusCrossDualXW_drop_rightInv_of X R ex s Lx Q hQ κ h hp⟩
  revert h
  rw [(dropReads_eq_true Q _ hQ).trans
    (dropReads_crossDualXW_true (Y := Y) (plusRC X R ex 𝐀) Lx (plusRK X R ex 𝐀))]
  intro h
  obtain ⟨hC, hL, hK⟩ := (untwisted_crossDualXW_iff (Y := Y) 𝐂 (dropReads 𝐓 Lx) 𝐊).mp h
  have h0 : (𝐓𝐋𝐔).σ 𝐜₀ = 1 := plusX_σ_strand X R ex s _ rfl
  have h1 : (𝐓𝐋𝐔).σ 𝐜₁ = 1 := plusX_σ_strand X R ex s _ rfl
  obtain ⟨cAS, LS, kAS, hcA, hLS, hkA, hsig⟩ :=
    exists_sigma_typedImage_crossDualXW 𝐈 (Y := Y) 𝐂 (dropReads 𝐓 Lx) 𝐊 κ h0 h0 h1 h1 hC hL hK
  refine transfer_sigma (fun u v E => SquareProp 𝐑 (plusTD_laws X R ex)
    (appPos 1 (fun _ => none) (appPos Y.length p fun _ => none)) (appPos Y.length p fun _ => none) u v E)
    hsig.symm ?_
  obtain ⟨hc, -⟩ := plusTypedDropCup_entry X R ex s κ hC hcA
  obtain ⟨hl, -⟩ := hp hL LS hLS
  have hsqLS := transfer_sigma (fun u v E => SquareProp 𝐑 (plusTD_laws X R ex) (appPos Y.length p fun _ => none)
    (appPos 1 (fun _ => none) p) u v E) hLS.symm (hsq p hL)
  have hlen : ((𝐓𝐋𝐔).word Y (leftLift (𝐓𝐋𝐔).σ Y κ)).length = Y.length := (𝐓𝐋𝐔).length_word _ _
  have key := squareProp_crossDualXW (plusTD_laws X R ex) cAS LS kAS
    (topOne_of_plainPass (plusTD_laws X R ex) _ hc) (topOne_of_plainPass (plusTD_laws X R ex) _ hl) p
    (by
      simp only [appendPosO_eq_appPos, hlen, List.length_singleton]
      exact hsqLS)
  simp only [appendPosO_eq_appPos, hlen, List.length_singleton] at key
  exact key


end SymPlGH.Paper.Section14Record
