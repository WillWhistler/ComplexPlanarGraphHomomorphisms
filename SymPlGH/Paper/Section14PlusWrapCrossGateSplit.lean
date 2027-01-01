module

public import SymPlGH.Paper.Section14PlusWrapCrossGateWord

/-!
# The laws of the typed pieces of the gate of a crossing wrap by a string, cup by cup (Lemma 14.51)

The laws `PlusGatePieces` of the typed pieces of the gate of a crossing wrap of `D⁺` by a string are two: the law of the
typed cups (`PlusGateCupFac`: the readers of the output of the typed cups at the slots of the string and of its dual
factor through them, at every consistent labels with the reader values of the cups) and the law of the typed crossings
(`PlusGateChi`). They give `PlusGatePieces` (`plusGatePieces_of`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.Evaluation.Odd.Record SymPlGH.Paper.StepsDiscs

section Mirrors

open SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle
  SymPlGH.NativeOwner SymPlGH.Paper.Section14Composite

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

local notation "𝐓𝐋𝐔" => routeLiftedU (plusTD X R ex) (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routePerm X) (plusCore X R ex)
local notation "𝐓𝐃" => plusTDatum X R ex
local notation "𝐥𝐰" => plusTD_laws X R ex
local notation "𝐫𝐝" => fun a => (plusRD X R ex).readerCount a

/-- **The law of the typed cups of a crossing wrap by a string**: at every consistent labels of the typed cups `cupE`
with the reader values of the labels `ν`, the readers of their output at the slots `pIn` of the string `Lw` and `pR`
of its dual `Rd` factor through them. -/
def PlusGateCupFac (ρ : Equiv.Perm (ClassVariant D DL DR C)) {Cw : List (Fin (plusRD X R ex).letters)}
    (Lw Rd : List (Fin (plusRD X R ex).letters)) (cupE : OExpr (plusRD X R ex).signature [] Cw)
    (hcu : Expr.Untwisted (𝐓𝐋𝐔).σ cupE) (pIn pR : ℕ → Option ℕ)
    (ν : Expr.Labels (plusTDatum X R ex).Perms (𝐫𝐝) cupE) : Prop :=
  ∀ ℓc, (𝐓𝐃).ConsistentNode (𝐥𝐰) (LiftedLetters.typedImage (plusTypedImage X R ex) ρ cupE hcu) ℓc →
    labelVals (LiftedLetters.typedImage (plusTypedImage X R ex) ρ cupE hcu) ℓc = labelVals cupE ν →
    CrossFac ((𝐓𝐃).selAtO (𝐥𝐰) ((𝐓𝐋𝐔).word Cw (leftLift (𝐓𝐋𝐔).σ Cw ρ))
        ((𝐓𝐃).appendPosO ((𝐓𝐋𝐔).word Lw (leftLift (𝐓𝐋𝐔).σ Lw (leftLift (𝐓𝐋𝐔).σ Rd ρ))) pIn pR))
      ((𝐓𝐃).unitOf (𝐥𝐰) (LiftedLetters.typedImage (plusTypedImage X R ex) ρ cupE hcu) ℓc)

/-- **The law of the typed crossings of a crossing wrap by a string**, at labels `μP` of the gate: the typed crossings
carry the slots `pIn` of the string to `pL` (the port word unread) and factor, at every consistent labels with the
reader values of the crossings of `μP`. -/
def PlusGateChi (ρ : Equiv.Perm (ClassVariant D DL DR C)) {ι : Type}
    {fa fb : ι → Fin (plusRD X R ex).letters} {wP u Cw : List (Fin (plusRD X R ex).letters)}
    (x : ι) (X' : List ι) (eP : OExpr (plusRD X R ex).signature wP wP)
    (cupE : OExpr (plusRD X R ex).signature [] Cw)
    (chiE : OExpr (plusRD X R ex).signature (wP ++ bandLeftW fa (x :: X')) (bandLeftW fa (x :: X') ++ u))
    (h₁ : (wP ++ bandLeftW fa (x :: X')) ++ bandRightW fb (x :: X') = wP ++ Cw)
    (hQ : (bandLeftW fa (x :: X') ++ u) ++ bandRightW fb (x :: X') =
      [fa x] ++ ((bandLeftW fa X' ++ (u ++ bandRightW fb X')) ++ [fb x]))
    (hchi : Expr.Untwisted (𝐓𝐋𝐔).σ chiE) (pL pIn : ℕ → Option ℕ)
    (μP : Expr.Labels (plusTDatum X R ex).Perms (𝐫𝐝)
        (bandCastOut hQ (wrapYGate eP cupE (idsE (bandRightW fb (x :: X'))) chiE h₁))) : Prop :=
  ∀ ℓχ, (𝐓𝐃).ConsistentNode (𝐥𝐰)
        (LiftedLetters.typedImage (plusTypedImage X R ex) (leftLift (𝐓𝐋𝐔).σ (bandRightW fb (x :: X')) ρ) chiE hchi) ℓχ →
      labelVals (LiftedLetters.typedImage (plusTypedImage X R ex)
          (leftLift (𝐓𝐋𝐔).σ (bandRightW fb (x :: X')) ρ) chiE hchi) ℓχ =
        labelVals chiE (castSourceLabInv h₁ _ (bandCastOutLabInv (𝐫𝐝) hQ _ μP).2.2).2.1 →
      ∃ oP : ℕ → Option ℕ,
        (𝐓𝐃).selAtO (𝐥𝐰) ((𝐓𝐋𝐔).word (bandLeftW fa (x :: X') ++ u)
              (leftLift (𝐓𝐋𝐔).σ (bandLeftW fa (x :: X') ++ u) (leftLift (𝐓𝐋𝐔).σ (bandRightW fb (x :: X')) ρ)))
            ((𝐓𝐃).appendPosO ((𝐓𝐋𝐔).word (bandLeftW fa (x :: X'))
              (leftLift (𝐓𝐋𝐔).σ (bandLeftW fa (x :: X')) (leftLift (𝐓𝐋𝐔).σ (bandRightW fb (x :: X')) ρ))) pL
              (fun _ => none)) *
            (𝐓𝐃).unitOf (𝐥𝐰) (LiftedLetters.typedImage (plusTypedImage X R ex)
              (leftLift (𝐓𝐋𝐔).σ (bandRightW fb (x :: X')) ρ) chiE hchi) ℓχ *
            (𝐓𝐃).selAtO (𝐥𝐰) ((𝐓𝐋𝐔).word (wP ++ bandLeftW fa (x :: X'))
                (leftLift (𝐓𝐋𝐔).σ (wP ++ bandLeftW fa (x :: X')) (leftLift (𝐓𝐋𝐔).σ (bandRightW fb (x :: X')) ρ)))
              ((𝐓𝐃).appendPosO ((𝐓𝐋𝐔).word wP (leftLift (𝐓𝐋𝐔).σ wP (leftLift (𝐓𝐋𝐔).σ Cw ρ))) oP pIn) =
          (𝐓𝐃).selAtO (𝐥𝐰) ((𝐓𝐋𝐔).word (bandLeftW fa (x :: X') ++ u)
              (leftLift (𝐓𝐋𝐔).σ (bandLeftW fa (x :: X') ++ u) (leftLift (𝐓𝐋𝐔).σ (bandRightW fb (x :: X')) ρ)))
            ((𝐓𝐃).appendPosO ((𝐓𝐋𝐔).word (bandLeftW fa (x :: X'))
              (leftLift (𝐓𝐋𝐔).σ (bandLeftW fa (x :: X')) (leftLift (𝐓𝐋𝐔).σ (bandRightW fb (x :: X')) ρ))) pL
              (fun _ => none)) *
            (𝐓𝐃).unitOf (𝐥𝐰) (LiftedLetters.typedImage (plusTypedImage X R ex)
              (leftLift (𝐓𝐋𝐔).σ (bandRightW fb (x :: X')) ρ) chiE hchi) ℓχ ∧
        CrossFac ((𝐓𝐃).selAtO (𝐥𝐰) ((𝐓𝐋𝐔).word (bandLeftW fa (x :: X') ++ u)
              (leftLift (𝐓𝐋𝐔).σ (bandLeftW fa (x :: X') ++ u) (leftLift (𝐓𝐋𝐔).σ (bandRightW fb (x :: X')) ρ)))
            ((𝐓𝐃).appendPosO ((𝐓𝐋𝐔).word (bandLeftW fa (x :: X'))
              (leftLift (𝐓𝐋𝐔).σ (bandLeftW fa (x :: X')) (leftLift (𝐓𝐋𝐔).σ (bandRightW fb (x :: X')) ρ))) pL
              (fun _ => none)))
          ((𝐓𝐃).unitOf (𝐥𝐰) (LiftedLetters.typedImage (plusTypedImage X R ex)
            (leftLift (𝐓𝐋𝐔).σ (bandRightW fb (x :: X')) ρ) chiE hchi) ℓχ)

/-- **The laws of the typed pieces of the gate from the law of the typed cups and that of the typed crossings.** -/
theorem plusGatePieces_of (ρ : Equiv.Perm (ClassVariant D DL DR C)) {ι : Type}
    {fa fb : ι → Fin (plusRD X R ex).letters} {wP u Cw : List (Fin (plusRD X R ex).letters)}
    (x : ι) (X' : List ι) (eP : OExpr (plusRD X R ex).signature wP wP)
    (cupE : OExpr (plusRD X R ex).signature [] Cw)
    (chiE : OExpr (plusRD X R ex).signature (wP ++ bandLeftW fa (x :: X')) (bandLeftW fa (x :: X') ++ u))
    (h₁ : (wP ++ bandLeftW fa (x :: X')) ++ bandRightW fb (x :: X') = wP ++ Cw)
    (hQ : (bandLeftW fa (x :: X') ++ u) ++ bandRightW fb (x :: X') =
      [fa x] ++ ((bandLeftW fa X' ++ (u ++ bandRightW fb X')) ++ [fb x]))
    (hcu : Expr.Untwisted (𝐓𝐋𝐔).σ cupE) (hchi : Expr.Untwisted (𝐓𝐋𝐔).σ chiE) (pL pIn pR : ℕ → Option ℕ)
    (μP : Expr.Labels (plusTDatum X R ex).Perms (𝐫𝐝)
        (bandCastOut hQ (wrapYGate eP cupE (idsE (bandRightW fb (x :: X'))) chiE h₁)))
    (hcup : PlusGateCupFac X R ex ρ (bandLeftW fa (x :: X')) (bandRightW fb (x :: X')) cupE hcu pIn pR
      (bandCastOutLabInv (𝐫𝐝) hQ _ μP).2.1.2.2)
    (hχ : PlusGateChi X R ex ρ x X' eP cupE chiE h₁ hQ hchi pL pIn μP) :
    PlusGatePieces X R ex ρ x X' eP cupE chiE h₁ hQ hcu hchi pL pIn pR μP :=
  ⟨hcup, hχ⟩

end Mirrors

end SymPlGH.Paper.Section14Record
