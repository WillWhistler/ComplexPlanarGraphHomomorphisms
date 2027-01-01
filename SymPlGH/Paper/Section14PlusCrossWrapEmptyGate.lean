module

public import SymPlGH.Paper.Section14PlusWrapCrossGateWord
public import SymPlGH.Paper.Section14PlusCrossDualBent
public import SymPlGH.Paper.Section14PlusDiscRuleShapesC2CrossLeavesReadCross

/-!
# The gate of a crossing wrap of `D⁺` by the empty string covers every row (Lemma 14.51)

At a wrap of a rotation by the port of the empty string (Rule 2 of the proof of Lemma 14.36, with no letter) the gate
of the expansion is the identity of the port beside the cup of the empty string, then the crossings of the colour
wires with the empty string. With the colour readers replaced, the identity of the port and the cup of the empty string
are expressions of identities, and when the typed crossings have a right inverse at every consistent label, so has the
typed gate: it covers every row (`WrapYGateRange0`, the premise of (14.wrap) at the empty string).

* `rightInvProp_comp_of`, `rightInvProp_tensor_of`, `rightInvProp_of_idOnly`, `rightInvProp_castSource_of`: right
  inverses of composites, tensor products, expressions of identities and casts;
* `plus_wrapYGateRange0`: **the gate of a crossing wrap by the empty string covers every row**.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.StepsDiscs

open Matrix SymPlGH.Evaluation.Odd.Record RecordDatum SymPlGH.Record.Direct
open PlanarCounting.Statement (ExactFieldPresentation)

section RightInv

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}

/-- **A composite of maps with right inverses has a right inverse.** -/
theorem rightInvProp_comp_of {u v w : List (Fin R.letters)} {f : OExpr R.signature u v} {g : OExpr R.signature v w}
    (hf : RightInvProp R laws _ _ f) (hg : RightInvProp R laws _ _ g) :
    RightInvProp R laws _ _ (Expr.comp f g) := fun ℓ hc => by
  obtain ⟨Wf, hWf⟩ := hf _ hc.1
  obtain ⟨Wg, hWg⟩ := hg _ hc.2.1
  refine ⟨Wf * Wg, ?_⟩
  rw [R.unitOf_comp laws f g ℓ hc, Matrix.mul_assoc, ← Matrix.mul_assoc (R.unitOf laws f ℓ.2.1), hWf,
    Matrix.one_mul, hWg]

/-- **A tensor product of maps with right inverses has a right inverse.** -/
theorem rightInvProp_tensor_of {u v u' v' : List (Fin R.letters)} {f : OExpr R.signature u v}
    {g : OExpr R.signature u' v'} (hf : RightInvProp R laws _ _ f) (hg : RightInvProp R laws _ _ g) :
    RightInvProp R laws _ _ (Expr.tensor f g) := fun ℓ hc => by
  obtain ⟨Wf, hWf⟩ := hf _ hc.1
  obtain ⟨Wg, hWg⟩ := hg _ hc.2.1
  exact R.unitOf_tensor_rightInv laws f g ℓ hc Wf Wg hWf hWg

/-- **An expression of identities has a right inverse.** -/
theorem rightInvProp_of_idOnly {u v : List (Fin R.letters)} (e : OExpr R.signature u v) (he : Expr.IdOnly e) :
    RightInvProp R laws _ _ e := by
  obtain rfl := Expr.IdOnly.eq e he
  intro ℓ hc
  exact ⟨1, by rw [eq_of_heq (unitOf_idOnly laws e he ℓ hc), Matrix.one_mul]⟩

/-- **A cast of the source keeps a right inverse.** -/
theorem rightInvProp_castSource_of {u u' v : List (Fin R.letters)} (h : u = u') {e : OExpr R.signature u v}
    (he : RightInvProp R laws _ _ e) : RightInvProp R laws _ _ (castSource h e) := by
  subst h; exact he

end RightInv

end SymPlGH.Paper.StepsDiscs

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Record
  SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle SymPlGH.NativeOwner SymPlGH.Paper.StepsDiscs

section Empty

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

set_option maxHeartbeats 16000000 in
/-- **The gate of a crossing wrap of `D⁺` by the empty string covers every row** (Lemma 14.51 with no letter, the
premise `WrapYGateRange0` of (14.wrap) at the empty string): for the parts read with mirrors, the identity `eP` of the
port and the cup `cupE` of the empty string being expressions of identities, at labels `μ` of the expansion whose
regrouped gate labels are lift-consistent, when the typed crossings `chiE` have a right inverse at every consistent
label, the value of the gate at the lifts has a right inverse on all rows. -/
theorem plus_wrapYGateRange0 (ρ : Equiv.Perm (ClassVariant D DL DR C)) {wP up Cw vd : List (Fin (plusRD X R ex).letters)}
    (eP : OExpr (plusRD X R ex).signature wP wP) (heP : Expr.IdOnly eP)
    (cupE : OExpr (plusRD X R ex).signature [] Cw) (hcup : Expr.IdOnly cupE)
    (chiE : OExpr (plusRD X R ex).signature (wP ++ []) ([] ++ up)) (ed : OExpr (plusRD X R ex).signature up vd)
    (h₁ : (wP ++ []) ++ [] = wP ++ Cw) (hchi : Expr.Untwisted (𝐓𝐋𝐔).σ chiE)
    (hχR : RightInvProp (𝐓𝐃) (𝐥𝐰) _ _
      (LiftedLetters.typedImage (plusTypedImage X R ex) (leftLift (𝐓𝐋𝐔).σ [] ρ) chiE hchi))
    (μ : Expr.Labels (plusTDatum X R ex).Perms (𝐫𝐝)
      (wrapYE ((plusRD X R ex).toMirrors eP) ((plusRD X R ex).toMirrors cupE) (idsE []) (idsE [])
        ((plusRD X R ex).toMirrors chiE) ((plusRD X R ex).toMirrors ed) h₁))
    (hc : (𝐓𝐃).LiftConsistentNode (𝐥𝐰) (𝐓𝐋𝐔).dim (𝐓𝐋𝐔).σ ((𝐓𝐋𝐔).passage (𝐥𝐰)) (𝐦𝐌) (plusTwist X R ex)
      (plusAct X R ex) (𝐫𝐝) ρ
      (wrapYGate ((plusRD X R ex).toMirrors eP) ((plusRD X R ex).toMirrors cupE) (idsE [])
        ((plusRD X R ex).toMirrors chiE) h₁)
      (assocLabels (𝐓𝐋𝐔) (𝐫𝐝) (plusAct X R ex) ρ
        (Expr.tensor ((plusRD X R ex).toMirrors eP) ((plusRD X R ex).toMirrors cupE))
        (SymPlGH.Record.Direct.castSource h₁ (Expr.tensor ((plusRD X R ex).toMirrors chiE)
          (idsE (S := (plusRD X R ex).withMirrors.signature) [])))
        (SymPlGH.Record.Direct.castSource (List.append_assoc ([] : List (Fin (plusRD X R ex).letters)) up []).symm
          (Expr.tensor (idsE []) (Expr.tensor ((plusRD X R ex).toMirrors ed) (idsE [])) :
            Expr (plusRD X R ex).withMirrors.signature ([] ++ (up ++ [])) ([] ++ (vd ++ []))))
        (μ.1, μ.2.1, castCompLab h₁ _ _ μ.2.2)).2.1) :
    WrapYGateRange0 (𝐥𝐰) (𝐓𝐋𝐔) (𝐦𝐌) (plusTwist X R ex) (plusAct X R ex) (𝐫𝐝) (𝐡𝐫) ρ
      ((plusRD X R ex).toMirrors eP) ((plusRD X R ex).toMirrors cupE) ((plusRD X R ex).toMirrors chiE)
      ((plusRD X R ex).toMirrors ed) h₁ μ := by
  unfold WrapYGateRange0
  have hE : (plusRD X R ex).toMirrors (wrapYGate eP cupE (idsE []) chiE h₁) =
      wrapYGate ((plusRD X R ex).toMirrors eP) ((plusRD X R ex).toMirrors cupE) (idsE [])
        ((plusRD X R ex).toMirrors chiE) h₁ :=
    mapSig_wrapYGate _ _ _ eP cupE chiE h₁
  suffices key : ∀ (E : OExpr (plusRD X R ex).withMirrors.signature (wP ++ []) (([] ++ up) ++ []))
      (_ : (plusRD X R ex).toMirrors (wrapYGate eP cupE (idsE []) chiE h₁) = E)
      (μG : Expr.Labels (plusTDatum X R ex).Perms (𝐫𝐝) E),
      (𝐓𝐃).LiftConsistentNode (𝐥𝐰) (𝐓𝐋𝐔).dim (𝐓𝐋𝐔).σ ((𝐓𝐋𝐔).passage (𝐥𝐰)) (𝐦𝐌) (plusTwist X R ex)
        (plusAct X R ex) (𝐫𝐝) ρ E μG →
      ∃ Z : Matrix ((𝐓𝐃).Reg × WordIdx (𝐓𝐃).letterDim ((𝐓𝐋𝐔).word (wP ++ []) (leftLift (𝐓𝐋𝐔).σ (wP ++ []) ρ * 1)))
          ((𝐓𝐃).Reg × WordIdx (𝐓𝐃).letterDim ((𝐓𝐋𝐔).word (([] ++ up) ++ [])
            (leftLift (𝐓𝐋𝐔).σ (([] ++ up) ++ []) ρ))) (routeLetters X).K.K,
        (plusTDatum X R ex).selOn (𝐥𝐰) ((𝐓𝐋𝐔).word (([] ++ up) ++ []) (leftLift (𝐓𝐋𝐔).σ (([] ++ up) ++ []) ρ))
          (fun _ => True) *
        ((𝐓𝐋𝐔).typedVal (𝐥𝐰) (𝐦𝐌) (plusTwist X R ex) (𝐫𝐝) (𝐡𝐫) (leftLift (𝐓𝐋𝐔).σ (wP ++ []) ρ * 1) ρ E μG 1 1 * Z) =
      (plusTDatum X R ex).selOn (𝐥𝐰) ((𝐓𝐋𝐔).word (([] ++ up) ++ []) (leftLift (𝐓𝐋𝐔).σ (([] ++ up) ++ []) ρ))
        (fun _ => True) from key _ hE _ hc
  intro E hE' μG hcG
  subst hE'
  refine plus_gateRange_toMirrors X R ex ρ _ _ μG hcG _ (fun μP _ hcP => ?_)
  have heP' := untwisted_idOnly (𝐓𝐋𝐔).σ eP heP
  have hcu' := untwisted_idOnly (𝐓𝐋𝐔).σ cupE hcup
  have hI := untwisted_idOnly (S := (plusRD X R ex).signature) (𝐓𝐋𝐔).σ _ (idOnly_idsE [])
  have hG : Expr.Untwisted (𝐓𝐋𝐔).σ (wrapYGate eP cupE (idsE []) chiE h₁) :=
    ⟨⟨heP', hcu'⟩, (untwisted_castSource h₁ _).mpr ⟨hchi, hI⟩⟩
  have hcT := (LiftedLetters.liftConsistentNode_iff_typed (plusTypedImage X R ex) (𝐥𝐰) (𝐫𝐝) (𝐡𝐫) (plusTwist X R ex)
    (plusTwist_lawsAct X R ex).one (plusAct X R ex) (RecordDatum.one_act (𝐥𝐰) (plusTwist_lawsAct X R ex)) ρ _ hG
    μP).mp hcP
  have hT1 : RightInvProp (𝐓𝐃) (𝐥𝐰) _ _
      (LiftedLetters.typedImage (plusTypedImage X R ex) ρ (Expr.tensor eP cupE) hG.1) :=
    rightInvProp_of_idOnly _ (typedImage_idOnly (plusTypedImage X R ex) ρ _ hG.1 ⟨heP, hcup⟩)
  have hT2a : RightInvProp (𝐓𝐃) (𝐥𝐰) _ _ (Expr.tensor
      (LiftedLetters.typedImage (plusTypedImage X R ex) (leftLift (𝐓𝐋𝐔).σ [] ρ) chiE hchi)
      (LiftedLetters.typedImage (plusTypedImage X R ex) ρ (idsE []) hI)) :=
    rightInvProp_tensor_of hχR (rightInvProp_of_idOnly _
      (typedImage_idOnly (plusTypedImage X R ex) ρ _ hI (idOnly_idsE [])))
  have hT2b := transfer_sigma (fun u v e => RightInvProp (𝐓𝐃) (𝐥𝐰) u v e)
    (sigma_typedImage_tensor (plusTypedImage X R ex) ρ chiE (idsE []) ⟨hchi, hI⟩).symm hT2a
  have hT2 := transfer_sigma (fun u v e => RightInvProp (𝐓𝐃) (𝐥𝐰) u v e)
    (sigma_typedImage_castSrc (plusTypedImage X R ex) ρ h₁ _ hG.2).symm hT2b
  obtain ⟨W, hW⟩ := rightInvProp_comp_of hT1 hT2 _ hcT
  refine (𝐓𝐋𝐔).typedVal_range_of_typed (plusTypedImage X R ex) (plusTwist_lawsAct X R ex) ρ _ hG μP _
    ⟨W, ?_⟩ _ 1 1
  erw [hW, Matrix.mul_one]

end Empty

end SymPlGH.Paper.Section14Record
