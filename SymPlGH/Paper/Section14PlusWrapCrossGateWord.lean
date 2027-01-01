module

public import SymPlGH.Paper.Section14WrapCrossChiWord
public import SymPlGH.Paper.Section14WrapCrossDualWordDef
public import SymPlGH.Paper.Section14PlusWrapCrossBandKeyOn
public import SymPlGH.Paper.Section14WrapCrossGateWordIds

/-!
# The gate premise at a crossing wrap of `D⁺` by a string, read with mirrors (Lemma 14.51)

The gate of a crossing wrap of `D⁺` by a string stands in the key with its parts read with mirrors. Its value at the
lifts is that of the gate of the parts without mirrors at labels read back (`typedVal_toMirrors`), so the range
condition of the gate read with mirrors follows from that of the gate without mirrors (`plus_gateRange_toMirrors`).

* `mapSig_bandCastOut`, `mapSig_wrapYGate`: the gate in another signature is the gate of its parts;
* `plus_gateRange_toMirrors`: **the range condition read with mirrors from the one without mirrors**.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.Evaluation.Odd.Record SymPlGH.Paper.StepsDiscs

section Shape

variable {n : ℕ} {S S' : CouponSignature n} (f : Fin S.coupons → Fin S'.coupons)
  (hin : ∀ k, S'.input (f k) = S.input k) (hout : ∀ k, S'.output (f k) = S.output k)

/-- A change of signature commutes with reading the target along an equality. -/
theorem mapSig_bandCastOut {u v v' : List (Fin n)} (h : v = v') (e : Expr S u v) :
    Expr.mapSig f hin hout (bandCastOut h e) = bandCastOut h (Expr.mapSig f hin hout e) := by
  subst h
  rfl

/-- **The gate of a crossing wrap by a string in another signature is the gate of its parts.** -/
theorem mapSig_wrapYGate {wP wP' up Lw Rd Cw : List (Fin n)} (eP : Expr S wP wP') (cupE : Expr S [] Cw)
    (chiE : Expr S (wP' ++ Lw) (Lw ++ up)) (h₁ : (wP' ++ Lw) ++ Rd = wP' ++ Cw) :
    Expr.mapSig f hin hout (wrapYGate eP cupE (idsE Rd) chiE h₁) =
      wrapYGate (Expr.mapSig f hin hout eP) (Expr.mapSig f hin hout cupE) (idsE Rd) (Expr.mapSig f hin hout chiE)
        h₁ := by
  unfold wrapYGate
  simp only [Expr.mapSig, mapSig_castSource', mapSig_idsE]

/-- Replacing readers keeps an expression untwisted. -/
theorem untwisted_dropReads {H : Type} [Group H] (σ : Fin n → H) :
    ∀ (P : ℕ → Bool) {u v : List (Fin n)} (e : Expr S u v), Expr.Untwisted σ e → Expr.Untwisted σ (dropReads P e)
  | _, _, _, .coupon _, h => h
  | _, _, _, .id _, _ => trivial
  | P, _, _, .read _, _ => by
      show Expr.Untwisted σ (readOrId (P 1) _)
      cases P 1 <;> trivial
  | _, _, _, .comp f g, h => ⟨untwisted_dropReads σ _ f h.1, untwisted_dropReads σ _ g h.2⟩
  | _, _, _, .tensor f g, h => ⟨untwisted_dropReads σ _ f h.1, untwisted_dropReads σ _ g h.2⟩

end Shape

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
local notation "𝐡𝐫" => fun l a => plusTD_readerCount_lifted X R ex (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routePerm X) l a
local notation "𝐫𝐝" => fun a => (plusRD X R ex).readerCount a
local notation "𝐦𝐌" => routeMatM (plusCore X R ex) (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K)
local notation "𝐦" => routeMat (plusCore X R ex) (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K)

set_option maxHeartbeats 4000000 in
/-- **The range condition of an expression read with mirrors from the one without mirrors** (Lemma 14.51): at
lift-consistent labels `μM` of `toMirrors G`, when at every labels of `G` read to `μM`, lift-consistent, the summed
readers of the selected words `P` of the output factor through the value of `G` at the lifts, they factor through the
value of `toMirrors G`. -/
theorem plus_gateRange_toMirrors (ρ lin : Equiv.Perm (ClassVariant D DL DR C)) {u v : List (Fin (plusRD X R ex).letters)}
    (G : OExpr (plusRD X R ex).signature u v)
    (μM : Expr.Labels (plusTDatum X R ex).Perms (𝐫𝐝) ((plusRD X R ex).toMirrors G))
    (hc : (𝐓𝐃).LiftConsistentNode (𝐥𝐰) (𝐓𝐋𝐔).dim (𝐓𝐋𝐔).σ ((𝐓𝐋𝐔).passage (𝐥𝐰)) (𝐦𝐌) (plusTwist X R ex)
      (plusAct X R ex) (𝐫𝐝) ρ ((plusRD X R ex).toMirrors G) μM)
    (P : SelOver (plusTDatum X R ex) ((𝐓𝐋𝐔).word v (leftLift (𝐓𝐋𝐔).σ v ρ)) → Prop)
    (hP : ∀ μP : Expr.Labels (plusTDatum X R ex).Perms (𝐫𝐝) G,
      Expr.labelsMap (plusTDatum X R ex).Perms (𝐫𝐝) (plusRD X R ex).embedIdx (plusRD X R ex).input_embedIdx
        (plusRD X R ex).output_embedIdx G μP = μM →
      (𝐓𝐃).LiftConsistentNode (𝐥𝐰) (𝐓𝐋𝐔).dim (𝐓𝐋𝐔).σ ((𝐓𝐋𝐔).passage (𝐥𝐰)) (𝐦) (plusTwist X R ex)
        (plusAct X R ex) (𝐫𝐝) ρ G μP →
      ∃ Z, (plusTDatum X R ex).selOn (𝐥𝐰) _ P * ((𝐓𝐋𝐔).typedVal (𝐥𝐰) (𝐦) (plusTwist X R ex) (𝐫𝐝) (𝐡𝐫)
        lin ρ G μP 1 1 * Z) = (plusTDatum X R ex).selOn (𝐥𝐰) _ P) :
    ∃ Z, (plusTDatum X R ex).selOn (𝐥𝐰) _ P * ((𝐓𝐋𝐔).typedVal (𝐥𝐰) (𝐦𝐌) (plusTwist X R ex) (𝐫𝐝) (𝐡𝐫)
        lin ρ ((plusRD X R ex).toMirrors G) μM 1 1 * Z) = (plusTDatum X R ex).selOn (𝐥𝐰) _ P := by
  obtain ⟨μP, hμ⟩ := SymPlGH.Evaluation.Odd.Record.Expr.exists_labelsMap (plusRD X R ex).embedIdx
    (plusRD X R ex).input_embedIdx (plusRD X R ex).output_embedIdx G μM
  have hcP := ((𝐓𝐋𝐔).cons_mapSig (plusRD X R ex).embedIdx (plusRD X R ex).input_embedIdx
    (plusRD X R ex).output_embedIdx (mat := 𝐦) (mat' := 𝐦𝐌) (plusRD X R ex).signatureMat_embedIdx (plusTwist X R ex) ρ
    G μP).mp (by rw [hμ]; exact hc)
  have hval := typedVal_toMirrors (plusTD X R ex) (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K)
    (routePerm X) (𝐥𝐰) (plusCore X R ex) (plusTwist X R ex) (𝐫𝐝) (𝐡𝐫) lin ρ G μP 1 1
  erw [hμ] at hval
  obtain ⟨Z, hZ⟩ := hP μP hμ hcP
  refine ⟨Z, ?_⟩
  erw [hval]
  exact hZ

/-- **The laws of the typed pieces of the gate of a crossing wrap by a string**, at labels `μP` of the gate without
mirrors: the typed cups factor at the slots `pIn` of the string and `pR` of its dual, and the typed crossings carry the
slots `pIn` of the string to `pL` (the port word unread) and factor, at every consistent labels with the reader values of
the pieces of `μP`. -/
def PlusGatePieces (ρ : Equiv.Perm (ClassVariant D DL DR C)) {ι : Type}
    {fa fb : ι → Fin (plusRD X R ex).letters} {wP u Cw : List (Fin (plusRD X R ex).letters)}
    (x : ι) (X' : List ι) (eP : OExpr (plusRD X R ex).signature wP wP)
    (cupE : OExpr (plusRD X R ex).signature [] Cw)
    (chiE : OExpr (plusRD X R ex).signature (wP ++ bandLeftW fa (x :: X')) (bandLeftW fa (x :: X') ++ u))
    (h₁ : (wP ++ bandLeftW fa (x :: X')) ++ bandRightW fb (x :: X') = wP ++ Cw)
    (hQ : (bandLeftW fa (x :: X') ++ u) ++ bandRightW fb (x :: X') =
      [fa x] ++ ((bandLeftW fa X' ++ (u ++ bandRightW fb X')) ++ [fb x]))
    (hcu : Expr.Untwisted (𝐓𝐋𝐔).σ cupE) (hchi : Expr.Untwisted (𝐓𝐋𝐔).σ chiE) (pL pIn pR : ℕ → Option ℕ)
    (μP : Expr.Labels (plusTDatum X R ex).Perms (𝐫𝐝)
        (bandCastOut hQ (wrapYGate eP cupE (idsE (bandRightW fb (x :: X'))) chiE h₁))) : Prop :=
      (∀ ℓc, (𝐓𝐃).ConsistentNode (𝐥𝐰) (LiftedLetters.typedImage (plusTypedImage X R ex) ρ cupE hcu) ℓc →
        labelVals (LiftedLetters.typedImage (plusTypedImage X R ex) ρ cupE hcu) ℓc =
          labelVals cupE (bandCastOutLabInv (𝐫𝐝) hQ _ μP).2.1.2.2 →
        CrossFac ((𝐓𝐃).selAtO (𝐥𝐰) ((𝐓𝐋𝐔).word Cw (leftLift (𝐓𝐋𝐔).σ Cw ρ))
            ((𝐓𝐃).appendPosO ((𝐓𝐋𝐔).word (bandLeftW fa (x :: X'))
              (leftLift (𝐓𝐋𝐔).σ (bandLeftW fa (x :: X')) (leftLift (𝐓𝐋𝐔).σ (bandRightW fb (x :: X')) ρ))) pIn pR))
          ((𝐓𝐃).unitOf (𝐥𝐰) (LiftedLetters.typedImage (plusTypedImage X R ex) ρ cupE hcu) ℓc)) ∧
    (∀ ℓχ, (𝐓𝐃).ConsistentNode (𝐥𝐰)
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
              (leftLift (𝐓𝐋𝐔).σ (bandRightW fb (x :: X')) ρ) chiE hchi) ℓχ))

set_option maxHeartbeats 16000000 in
/-- **The gate premise at a crossing wrap of `D⁺` by a string, read with mirrors** (Lemma 14.51, the form
`WrapSelQ … (CrossMidQ mid o)`): for the gate of the parts `eP` (identities), `cupE`, `chiE` read with mirrors, at
lift-consistent labels `μG`, when at every labels of the gate without mirrors read to `μG` the typed cups factor at the
slots `pIn`, `pR` and the typed crossings carry the slots `pIn` to `pL` and factor (at every consistent labels with the
reader values of the pieces), and the slots are those of `wrapYGate_hgate`, the summed readers of the selected words
factor through the value of the gate at the lifts. -/
theorem plus_wrapYGate_hgate (ρ : Equiv.Perm (ClassVariant D DL DR C)) {ι : Type}
    {fa fb : ι → Fin (plusRD X R ex).letters} {wP u Cw wX : List (Fin (plusRD X R ex).letters)}
    (x : ι) (X' : List ι) (eP : OExpr (plusRD X R ex).signature wP wP) (heP : Expr.IdOnly eP)
    (cupE : OExpr (plusRD X R ex).signature [] Cw)
    (chiE : OExpr (plusRD X R ex).signature (wP ++ bandLeftW fa (x :: X')) (bandLeftW fa (x :: X') ++ u))
    (h₁ : (wP ++ bandLeftW fa (x :: X')) ++ bandRightW fb (x :: X') = wP ++ Cw)
    (hQ : (bandLeftW fa (x :: X') ++ u) ++ bandRightW fb (x :: X') =
      [fa x] ++ ((bandLeftW fa X' ++ (u ++ bandRightW fb X')) ++ [fb x]))
    (hU : wordPerm (𝐓𝐋𝐔).σ u = 1) (hcu : Expr.Untwisted (𝐓𝐋𝐔).σ cupE) (hchi : Expr.Untwisted (𝐓𝐋𝐔).σ chiE)
    (μG : Expr.Labels (plusTDatum X R ex).Perms (𝐫𝐝) (bandCastOut hQ (wrapYGate ((plusRD X R ex).toMirrors eP)
      ((plusRD X R ex).toMirrors cupE) (idsE (bandRightW fb (x :: X'))) ((plusRD X R ex).toMirrors chiE) h₁)))
    (hc : (𝐓𝐃).LiftConsistentNode (𝐥𝐰) (𝐓𝐋𝐔).dim (𝐓𝐋𝐔).σ ((𝐓𝐋𝐔).passage (𝐥𝐰)) (𝐦𝐌) (plusTwist X R ex)
      (plusAct X R ex) (𝐫𝐝) ρ (bandCastOut hQ (wrapYGate ((plusRD X R ex).toMirrors eP)
        ((plusRD X R ex).toMirrors cupE) (idsE (bandRightW fb (x :: X'))) ((plusRD X R ex).toMirrors chiE) h₁)) μG)
    (pL pIn pR : ℕ → Option ℕ)
    (hpieces : ∀ μP : Expr.Labels (plusTDatum X R ex).Perms (𝐫𝐝)
        (bandCastOut hQ (wrapYGate eP cupE (idsE (bandRightW fb (x :: X'))) chiE h₁)),
      HEq (Expr.labelsMap (plusTDatum X R ex).Perms (𝐫𝐝) (plusRD X R ex).embedIdx (plusRD X R ex).input_embedIdx
        (plusRD X R ex).output_embedIdx _ μP) μG →
      PlusGatePieces X R ex ρ x X' eP cupE chiE h₁ hQ hcu hchi pL pIn pR μP)
    (i : Fin ((𝐫𝐝) (fa x))) (j : Fin ((𝐫𝐝) (fb x))) (g : (plusTDatum X R ex).Perms)
    (mid Lt Ut : List (Fin (plusTDatum X R ex).letters)) (hmid : mid.length = X'.length + (u.length + X'.length))
    (hLt : Lt.length = X'.length) (hUt : Ut.length = u.length) (oL oR : ℕ → Option ℕ)
    (hpL : ∀ k < X'.length + 1, pL k = if k = 0 then some (((𝐓𝐋𝐔).moveSel (𝐫𝐝) (𝐡𝐫) g⁻¹
      (leftLift (𝐓𝐋𝐔).σ [fa x] (leftLift (𝐓𝐋𝐔).σ (wX ++ [fb x]) ρ)) [⟨fa x, i⟩]).pos 0) else oL (k - 1))
    (hpR : ∀ k < X'.length + 1, pR k = if k < X'.length then oR k else some j.val) :
    ∃ Z, (plusTDatum X R ex).selOn (𝐥𝐰) _ (WrapSelQ (𝐓𝐋𝐔) (𝐫𝐝) (𝐡𝐫) ρ (bandLeftW fa X' ++ (u ++ bandRightW fb X'))
          wX (fa x) (fb x) i j g (CrossMidQ mid ((plusTDatum X R ex).appendPosO Lt oL
            ((plusTDatum X R ex).appendPosO Ut (fun _ => none) oR)))) *
        ((𝐓𝐋𝐔).typedVal (𝐥𝐰) (𝐦𝐌) (plusTwist X R ex) (𝐫𝐝) (𝐡𝐫) (leftLift (𝐓𝐋𝐔).σ (wP ++ []) ρ * 1) ρ
          (bandCastOut hQ (wrapYGate ((plusRD X R ex).toMirrors eP) ((plusRD X R ex).toMirrors cupE)
            (idsE (bandRightW fb (x :: X'))) ((plusRD X R ex).toMirrors chiE) h₁)) μG 1 1 * Z) =
      (plusTDatum X R ex).selOn (𝐥𝐰) _ (WrapSelQ (𝐓𝐋𝐔) (𝐫𝐝) (𝐡𝐫) ρ (bandLeftW fa X' ++ (u ++ bandRightW fb X'))
          wX (fa x) (fb x) i j g (CrossMidQ mid ((plusTDatum X R ex).appendPosO Lt oL
            ((plusTDatum X R ex).appendPosO Ut (fun _ => none) oR)))) := by
  have hE : (plusRD X R ex).toMirrors (bandCastOut hQ (wrapYGate eP cupE (idsE (bandRightW fb (x :: X'))) chiE h₁)) =
      bandCastOut hQ (wrapYGate ((plusRD X R ex).toMirrors eP) ((plusRD X R ex).toMirrors cupE)
        (idsE (bandRightW fb (x :: X'))) ((plusRD X R ex).toMirrors chiE) h₁) :=
    (mapSig_bandCastOut _ _ _ hQ _).trans (congrArg (bandCastOut hQ) (mapSig_wrapYGate _ _ _ eP cupE chiE h₁))
  suffices key : ∀ (E : OExpr (plusRD X R ex).withMirrors.signature (wP ++ [])
      ([fa x] ++ ((bandLeftW fa X' ++ (u ++ bandRightW fb X')) ++ [fb x])))
      (_ : (plusRD X R ex).toMirrors (bandCastOut hQ (wrapYGate eP cupE (idsE (bandRightW fb (x :: X'))) chiE h₁)) = E)
      (μ : Expr.Labels (plusTDatum X R ex).Perms (𝐫𝐝) E), HEq μ μG →
      (𝐓𝐃).LiftConsistentNode (𝐥𝐰) (𝐓𝐋𝐔).dim (𝐓𝐋𝐔).σ ((𝐓𝐋𝐔).passage (𝐥𝐰)) (𝐦𝐌) (plusTwist X R ex)
        (plusAct X R ex) (𝐫𝐝) ρ E μ →
      ∃ Z, (plusTDatum X R ex).selOn (𝐥𝐰) _ (WrapSelQ (𝐓𝐋𝐔) (𝐫𝐝) (𝐡𝐫) ρ (bandLeftW fa X' ++ (u ++ bandRightW fb X'))
          wX (fa x) (fb x) i j g (CrossMidQ mid ((plusTDatum X R ex).appendPosO Lt oL
            ((plusTDatum X R ex).appendPosO Ut (fun _ => none) oR)))) *
        ((𝐓𝐋𝐔).typedVal (𝐥𝐰) (𝐦𝐌) (plusTwist X R ex) (𝐫𝐝) (𝐡𝐫) (leftLift (𝐓𝐋𝐔).σ (wP ++ []) ρ * 1) ρ E μ 1 1 * Z) =
      (plusTDatum X R ex).selOn (𝐥𝐰) _ (WrapSelQ (𝐓𝐋𝐔) (𝐫𝐝) (𝐡𝐫) ρ (bandLeftW fa X' ++ (u ++ bandRightW fb X'))
          wX (fa x) (fb x) i j g (CrossMidQ mid ((plusTDatum X R ex).appendPosO Lt oL
            ((plusTDatum X R ex).appendPosO Ut (fun _ => none) oR)))) from key _ hE μG HEq.rfl hc
  intro E hE' μ hμ hcμ
  subst hE'
  refine plus_gateRange_toMirrors X R ex ρ _ _ μ hcμ _ (fun μP hP hcP => ?_)
  have heP' := untwisted_idOnly (𝐓𝐋𝐔).σ eP heP
  have hIR := untwisted_idOnly (S := (plusRD X R ex).signature) (𝐓𝐋𝐔).σ _ (idOnly_idsE (bandRightW fb (x :: X')))
  obtain ⟨hcupT, hχT⟩ := hpieces μP (by rw [hP]; exact hμ)
  exact wrapYGate_hgate (plusTypedImage X R ex) (𝐥𝐰) (𝐫𝐝) (𝐡𝐫) (plusTwist_lawsAct X R ex) ρ x X' eP cupE _ chiE h₁ hQ
    hU heP' hcu hIR hchi μP hcP
    (fun ℓP hcP' => unitOf_typedImage_idOnly (plusTypedImage X R ex) (𝐥𝐰) _ eP heP' heP ℓP hcP')
    (fun ℓI hcI => unitOf_typedImage_idOnly (plusTypedImage X R ex) (𝐥𝐰) _ _ hIR
      (idOnly_idsE (bandRightW fb (x :: X'))) ℓI hcI)
    pL pIn pR hcupT hχT i j g mid Lt Ut hmid hLt hUt oL oR hpL hpR

set_option maxHeartbeats 16000000 in
/-- **The gate premise `WrapYGateRange` at a crossing wrap of `D⁺` by a string** (Lemma 14.51, the form consumed by
`plusKeyDiscSumOn_crossBand_ne_zero_iff`): for the parts of the expansion with their readers at `Qd` replaced and read
with mirrors (`cbPartP`, `cbPartC`, `cbPartX`, `cbPartD`), the port identity being an expression of identities, at
labels `μ` of the expansion whose regrouped gate labels are lift-consistent, under the laws of the typed pieces
(`PlusGatePieces`) and the slots of `wrapYGate_hgate`, the gate covers the selected words reading the outer letter at
`i` moved back by the top label of the wrapped disc, the inner letters at `CrossMidQ` and the dual letter at `j`. -/
theorem plus_wrapYGateRange (ρ : Equiv.Perm (ClassVariant D DL DR C)) {ι : Type}
    {fa fb : ι → Fin (plusRD X R ex).letters} {wP up Cw vd : List (Fin (plusRD X R ex).letters)}
    (x : ι) (X' : List ι) (Qd : ℕ → Bool) (eP : OExpr (plusRD X R ex).signature wP wP) (heP : Expr.IdOnly eP)
    (cupE : OExpr (plusRD X R ex).signature [] Cw)
    (chiE : OExpr (plusRD X R ex).signature (wP ++ bandLeftW fa (x :: X')) (bandLeftW fa (x :: X') ++ up))
    (ed : OExpr (plusRD X R ex).signature up vd)
    (h₁ : (wP ++ bandLeftW fa (x :: X')) ++ bandRightW fb (x :: X') = wP ++ Cw)
    (hQ : (bandLeftW fa (x :: X') ++ up) ++ bandRightW fb (x :: X') =
      [fa x] ++ ((bandLeftW fa X' ++ (up ++ bandRightW fb X')) ++ [fb x]))
    (hU : wordPerm (𝐓𝐋𝐔).σ up = 1) (hcu : Expr.Untwisted (𝐓𝐋𝐔).σ cupE) (hchi : Expr.Untwisted (𝐓𝐋𝐔).σ chiE)
    (μ : Expr.Labels (plusTDatum X R ex).Perms (𝐫𝐝)
      (wrapYE ((plusRD X R ex).toMirrors (dropReads (fun i => Qd (i + 2)) eP))
        ((plusRD X R ex).toMirrors (dropReads (fun i => Qd (i + (2 + Expr.arity eP))) cupE))
        (idsE (bandLeftW fa (x :: X'))) (idsE (bandRightW fb (x :: X')))
        ((plusRD X R ex).toMirrors (dropReads (fun i => Qd (i + (4 + Expr.arity eP + Expr.arity cupE))) chiE))
        ((plusRD X R ex).toMirrors (dropReads (fun i => Qd (i + (6 + Expr.arity eP + Expr.arity cupE +
          Expr.arity chiE + Expr.arity (idsE (S := (plusRD X R ex).signature) (bandRightW fb (x :: X'))) +
          Expr.arity (idsE (S := (plusRD X R ex).signature) (bandLeftW fa (x :: X')))))) ed)) h₁))
    (hc : (𝐓𝐃).LiftConsistentNode (𝐥𝐰) (𝐓𝐋𝐔).dim (𝐓𝐋𝐔).σ ((𝐓𝐋𝐔).passage (𝐥𝐰)) (𝐦𝐌) (plusTwist X R ex)
      (plusAct X R ex) (𝐫𝐝) ρ
      (bandCastOut hQ (wrapYGate ((plusRD X R ex).toMirrors (dropReads (fun i => Qd (i + 2)) eP))
        ((plusRD X R ex).toMirrors (dropReads (fun i => Qd (i + (2 + Expr.arity eP))) cupE))
        (idsE (bandRightW fb (x :: X')))
        ((plusRD X R ex).toMirrors (dropReads (fun i => Qd (i + (4 + Expr.arity eP + Expr.arity cupE))) chiE)) h₁))
      (wrapYLab (𝐓𝐋𝐔) (plusAct X R ex) ρ x X' _ _ _ _ h₁ hQ μ).2.1)
    (pL pIn pR : ℕ → Option ℕ)
    (hpieces : ∀ μP, HEq (Expr.labelsMap (plusTDatum X R ex).Perms (𝐫𝐝) (plusRD X R ex).embedIdx
        (plusRD X R ex).input_embedIdx (plusRD X R ex).output_embedIdx _ μP)
        (wrapYLab (𝐓𝐋𝐔) (plusAct X R ex) ρ x X' _ _ _ _ h₁ hQ μ).2.1 →
      PlusGatePieces X R ex ρ x X' (dropReads (fun i => Qd (i + 2)) eP)
        (dropReads (fun i => Qd (i + (2 + Expr.arity eP))) cupE)
        (dropReads (fun i => Qd (i + (4 + Expr.arity eP + Expr.arity cupE))) chiE) h₁ hQ
        (untwisted_dropReads _ _ cupE hcu) (untwisted_dropReads _ _ chiE hchi) pL pIn pR μP)
    (i : Fin ((𝐫𝐝) (fa x))) (j : Fin ((𝐫𝐝) (fb x)))
    (mid Lt Ut : List (Fin (plusTDatum X R ex).letters)) (hmid : mid.length = X'.length + (up.length + X'.length))
    (hLt : Lt.length = X'.length) (hUt : Ut.length = up.length) (oL oR : ℕ → Option ℕ)
    (hpL : ∀ k < X'.length + 1, pL k = if k = 0 then some (((𝐓𝐋𝐔).moveSel (𝐫𝐝) (𝐡𝐫)
      (Expr.top _ (wrapYInner μ))⁻¹ (leftLift (𝐓𝐋𝐔).σ [fa x]
        (leftLift (𝐓𝐋𝐔).σ ((bandLeftW fa X' ++ (vd ++ bandRightW fb X')) ++ [fb x]) ρ)) [⟨fa x, i⟩]).pos 0)
      else oL (k - 1))
    (hpR : ∀ k < X'.length + 1, pR k = if k < X'.length then oR k else some j.val) :
    WrapYGateRange (𝐥𝐰) (𝐓𝐋𝐔) (𝐦𝐌) (plusTwist X R ex) (plusAct X R ex) (𝐫𝐝) (𝐡𝐫) ρ x X'
      ((plusRD X R ex).toMirrors (dropReads (fun i => Qd (i + 2)) eP))
      ((plusRD X R ex).toMirrors (dropReads (fun i => Qd (i + (2 + Expr.arity eP))) cupE))
      ((plusRD X R ex).toMirrors (dropReads (fun i => Qd (i + (4 + Expr.arity eP + Expr.arity cupE))) chiE))
      ((plusRD X R ex).toMirrors (dropReads (fun i => Qd (i + (6 + Expr.arity eP + Expr.arity cupE +
          Expr.arity chiE + Expr.arity (idsE (S := (plusRD X R ex).signature) (bandRightW fb (x :: X'))) +
          Expr.arity (idsE (S := (plusRD X R ex).signature) (bandLeftW fa (x :: X')))))) ed))
      h₁ hQ μ i j (CrossMidQ mid ((plusTDatum X R ex).appendPosO Lt oL
        ((plusTDatum X R ex).appendPosO Ut (fun _ => none) oR))) :=
  plus_wrapYGate_hgate X R ex ρ x X' (dropReads _ eP) (idOnly_dropReads _ eP heP) (dropReads _ cupE)
    (dropReads _ chiE) h₁ hQ hU (untwisted_dropReads _ _ cupE hcu) (untwisted_dropReads _ _ chiE hchi) _ hc
    pL pIn pR hpieces i j _ mid Lt Ut hmid hLt hUt oL oR hpL hpR

end Mirrors

end SymPlGH.Paper.Section14Record
