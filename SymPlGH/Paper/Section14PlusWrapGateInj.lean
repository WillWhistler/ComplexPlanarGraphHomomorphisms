module

public import SymPlGH.Paper.Section14PlusDiscFamilyWrapLive

/-!
# `Ω` of the gate of one letter, injective at matching slots (Lemma 14.51, a letter of a band)

The map `Ω` of a wrap by one letter depends on the labels of its gate only (the read cup of the letter beside the
empty identity, then the identities of the letter and its dual). At consistent labels of the gate whose two reader
numbers are the number `j` of the right end, the number `i` of the left end moved back by the list `g` of the
disc inside being `j` too, `Ω` is injective on the space `𝓜` of the station of the disc inside (`plusGate1_injOn`).
This is the form used at every letter of a band, where the disc inside is the wrap by the rest of the band.

* `plusGate1Om`: the map `Ω` of the gate of one letter at its labels;
* `plusGate1_injOn`: **`Ω` of the gate of one letter is injective at matching slots**.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Record
  SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle SymPlGH.NativeOwner SymPlGH.Paper.StepsDiscs
open SymPlGH.Paper.Section14Composite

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

/-- The lifted letters of the expansion on the letters of its untyped datum. -/
local notation "𝐓𝐋𝐔" => routeLiftedU (plusTD X R ex) (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routePerm X) (plusCore X R ex)
/-- The readers of the typed letters at the lifts. -/
local notation "𝐡𝐫" => fun l a => plusTD_readerCount_lifted X R ex (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routePerm X) l a
/-- The readers of the untyped letters. -/
local notation "𝐫𝐝" => fun a => (plusRD X R ex).readerCount a
/-- The coupon matrices of the expansion with mirrors. -/
local notation "𝐦" => routeMatM (plusCore X R ex) (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K)


/-- **The map `Ω` of the gate of one letter** at the labels `gl` of the gate, the front `vd` of the disc inside with its
list `g`, the numbers `i`, `j` of the two ends of the letter and the stations `c`, `c₂`. -/
abbrev plusGate1Om (x : Letter) (vd : List (Fin (plusRD X R ex).letters)) (ρ : Equiv.Perm (ClassVariant D DL DR C))
    (gl : Expr.Labels (plusTDatum X R ex).Perms (𝐫𝐝) (Expr.comp (plusWrap1G₁ X R ex x) (plusWrap1G₂ X R ex x)))
    (g : (plusTDatum X R ex).Perms)
    (i : Fin ((𝐫𝐝) (plusLo X R ex x))) (j : Fin ((𝐫𝐝) (plusLo X R ex (dualLetter x))))
    (c c₂ : Fin (plusML X R ex).blocks) : (plusML X R ex).PRow →ₗ[(routeLetters X).K.K] (plusML X R ex).PRow :=
  wrapMap (plusMLs X R ex) (𝐓𝐋𝐔) (𝐦) (plusTwist X R ex) (𝐫𝐝) (𝐡𝐫)
    ((plusMLs X R ex).lmatM ((𝐓𝐋𝐔).typedVal (plusTD_laws X R ex) (𝐦) (plusTwist X R ex) (𝐫𝐝) (𝐡𝐫)
      (leftLift (𝐓𝐋𝐔).σ [] ρ * 1) ρ (Expr.comp (plusWrap1G₁ X R ex x) (plusWrap1G₂ X R ex x)) gl 1 1))
    ρ (leftLift (𝐓𝐋𝐔).σ (vd ++ [plusLo X R ex (dualLetter x)]) ρ) g (plusLo X R ex x)
    (plusLo X R ex (dualLetter x)) [] i j c c₂

set_option maxHeartbeats 5000000 in
/-- **`Ω` of the gate of one letter is injective on the space `𝓜` at matching slots** (Lemma 14.51): at consistent
labels of the gate whose two reader numbers are the number `j` of the right end, the number `i` of the left end moved
back by the list `g` being `j`, the letters being lines. -/
theorem plusGate1_injOn (x : Letter) {vd : List (Fin (plusRD X R ex).letters)}
    (ρ : Equiv.Perm (ClassVariant D DL DR C))
    (gl : Expr.Labels (plusTDatum X R ex).Perms (𝐫𝐝) (Expr.comp (plusWrap1G₁ X R ex x) (plusWrap1G₂ X R ex x)))
    (hgl : (plusTDatum X R ex).LiftConsistentNode (plusTD_laws X R ex) (𝐓𝐋𝐔).dim (𝐓𝐋𝐔).σ
      ((𝐓𝐋𝐔).passage (plusTD_laws X R ex)) (𝐦) (plusTwist X R ex) (plusAct X R ex) (𝐫𝐝) ρ
      (Expr.comp (plusWrap1G₁ X R ex x) (plusWrap1G₂ X R ex x)) gl)
    (i : Fin ((𝐫𝐝) (plusLo X R ex x))) (j : Fin ((𝐫𝐝) (plusLo X R ex (dualLetter x)))) (tX : TSel (𝐫𝐝))
    (htX : tX.letters = vd) (g : (plusTDatum X R ex).Perms)
    (hx : ∀ l, (plusML X R ex).isLine ((𝐓𝐋𝐔).lo l (plusLo X R ex x)))
    (hx' : ∀ l, (plusML X R ex).isLine ((𝐓𝐋𝐔).lo l (plusLo X R ex (dualLetter x))))
    (hl : ∀ y ∈ (𝐓𝐋𝐔).selWord (𝐫𝐝) (𝐡𝐫) ([⟨plusLo X R ex x, i⟩] ++ (tX ++ [⟨plusLo X R ex (dualLetter x), j⟩]))
      (leftLift (𝐓𝐋𝐔).σ ([plusLo X R ex x] ++ (vd ++ [plusLo X R ex (dualLetter x)])) ρ), (plusML X R ex).isLine y.1)
    (c c₂ : Fin (plusML X R ex).blocks)
    (hc₂ : (plusML X R ex).leftOf [wrapSlot (𝐓𝐋𝐔) (𝐫𝐝) (𝐡𝐫)
      (leftLift (𝐓𝐋𝐔).σ [plusLo X R ex (dualLetter x)] ρ) (plusLo X R ex (dualLetter x)) j] c = some c₂)
    (hdiag : ((plusTDatum X R ex).readerAct g⁻¹ ((𝐓𝐋𝐔).lo (leftLift (𝐓𝐋𝐔).σ [plusLo X R ex x]
      (leftLift (𝐓𝐋𝐔).σ (vd ++ [plusLo X R ex (dualLetter x)]) ρ)) (plusLo X R ex x))
      (finCongr ((𝐡𝐫) (leftLift (𝐓𝐋𝐔).σ [plusLo X R ex x]
        (leftLift (𝐓𝐋𝐔).σ (vd ++ [plusLo X R ex (dualLetter x)]) ρ)) (plusLo X R ex x)).symm i)).val = j.val)
    (h13 : valsAt (Expr.comp (plusWrap1G₁ X R ex x) (plusWrap1G₂ X R ex x)) gl 13 = j.val)
    (h16 : valsAt (Expr.comp (plusWrap1G₁ X R ex x) (plusWrap1G₂ X R ex x)) gl 16 = j.val) :
    Set.InjOn (plusGate1Om X R ex x vd ρ gl g i j c c₂) (plusWrap1Sp X R ex x ρ tX htX g c₂) := by
  -- the gate read untyped, with untyped labels
  obtain ⟨ℓU, hℓU⟩ := SymPlGH.Evaluation.Odd.Record.Expr.exists_labelsMap (plusRD X R ex).embedIdx
    (plusRD X R ex).input_embedIdx (plusRD X R ex).output_embedIdx (plusWrap1GateU X R ex x)
    gl
  have hcM := hgl
  have hcU := ((𝐓𝐋𝐔).cons_mapSig (plusRD X R ex).embedIdx (plusRD X R ex).input_embedIdx
    (plusRD X R ex).output_embedIdx (mat := routeMat (plusCore X R ex) (rangeSection (routeLetters X).K)
      (starRingEnd (routeLetters X).K.K)) (mat' := 𝐦) (plusRD X R ex).signatureMat_embedIdx (plusTwist X R ex) ρ
    (plusWrap1GateU X R ex x) ℓU).mp (by rw [hℓU]; exact hcM)
  have hval : (𝐓𝐋𝐔).typedVal (plusTD_laws X R ex) (𝐦) (plusTwist X R ex) (𝐫𝐝) (𝐡𝐫)
      (leftLift (𝐓𝐋𝐔).σ [] ρ * 1) ρ (Expr.comp (plusWrap1G₁ X R ex x) (plusWrap1G₂ X R ex x))
      gl 1 1 =
    (𝐓𝐋𝐔).typedVal (plusTD_laws X R ex) (routeMat (plusCore X R ex) (rangeSection (routeLetters X).K)
      (starRingEnd (routeLetters X).K.K)) (plusTwist X R ex) (𝐫𝐝) (𝐡𝐫)
      (leftLift (𝐓𝐋𝐔).σ [] ρ * 1) ρ (plusWrap1GateU X R ex x) ℓU 1 1 := by
    have h := typedVal_toMirrors (plusTD X R ex) (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K)
      (routePerm X) (plusTD_laws X R ex) (plusCore X R ex) (plusTwist X R ex) (𝐫𝐝) (𝐡𝐫) (leftLift (𝐓𝐋𝐔).σ [] ρ * 1) ρ
      (plusWrap1GateU X R ex x) ℓU 1 1
    erw [hℓU] at h
    exact h
  have hU := untwisted_plusWrap1GateU X R ex x
  have hcn := (LiftedLetters.liftConsistentNode_iff_typed (plusTypedImage X R ex) (plusTD_laws X R ex) (𝐫𝐝) (𝐡𝐫)
    (plusTwist X R ex) (plusTwist_lawsAct X R ex).one (plusAct X R ex)
    (RecordDatum.one_act (plusTD_laws X R ex) (plusTwist_lawsAct X R ex)) ρ _ hU ℓU).mp hcU
  -- the letters of the typed gate
  have hlo : ∀ y l, (plusTD X R ex).lo (routeTypedLetter (routeKeyData X R).names (routePerm X) y l) =
      (𝐓𝐋𝐔).lo l (plusLo X R ex y) := fun y l =>
    lo_routeTypedLetter (plusTD X R ex) (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K)
      (routePerm X) (plusCore X R ex) y l
  have hdual : ∀ y l, routeTypedLetter (routeKeyData X R).names (routePerm X) (dualLetter y)
      ((𝐓𝐋𝐔).σ (plusLo X R ex y) * l) = dualLetter (routeTypedLetter (routeKeyData X R).names (routePerm X) y l) :=
    fun y l => routeTypedLetter_dual (plusTD X R ex) (rangeSection (routeLetters X).K)
      (starRingEnd (routeLetters X).K.K) (routePerm X) (plusCore X R ex) (tablePerm_dual D DL DR C X.fixed X.finite) y l
  have hρ : leftLift (𝐓𝐋𝐔).σ [plusLo X R ex (dualLetter x)] ρ = (𝐓𝐋𝐔).σ (plusLo X R ex x) * ρ := by
    rw [leftLift, wordPerm_cons, wordPerm_nil, one_mul, plus_σ_dual, inv_inv]
  have hL : leftLift (𝐓𝐋𝐔).σ ([plusLo X R ex x] ++ ([] ++ [plusLo X R ex (dualLetter x)])) ρ = ρ := by
    rw [leftLift, List.nil_append, List.singleton_append, wordPerm_cons, wordPerm_cons, wordPerm_nil, one_mul,
      plus_σ_dual, inv_mul_cancel, inv_one, one_mul]
  have hyF : (𝐓𝐋𝐔).lo (leftLift (𝐓𝐋𝐔).σ ([plusLo X R ex x] ++ ([] ++ [plusLo X R ex (dualLetter x)])) ρ)
      (plusLo X R ex x) = (plusTD X R ex).lo (routeTypedLetter (routeKeyData X R).names (routePerm X) x ρ) := by
    rw [hL, hlo]
  have hyD : (𝐓𝐋𝐔).lo (leftLift (𝐓𝐋𝐔).σ [plusLo X R ex (dualLetter x)] ρ) (plusLo X R ex (dualLetter x)) =
      (plusTD X R ex).lo (dualLetter (routeTypedLetter (routeKeyData X R).names (routePerm X) x ρ)) := by
    rw [hρ, ← hdual, hlo]
  obtain ⟨sf, sd, hsf, hsd, hsel⟩ := endSelP_of_eq hyF hyD
    (finCongr (plusTD_readerCount_lifted X R ex (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K)
      (routePerm X) (leftLift (𝐓𝐋𝐔).σ ([plusLo X R ex x] ++ ([] ++ [plusLo X R ex (dualLetter x)])) ρ)
      (plusLo X R ex x)).symm
      (finCongr ((𝐡𝐫) (leftLift (𝐓𝐋𝐔).σ [plusLo X R ex x]
        (leftLift (𝐓𝐋𝐔).σ (vd ++ [plusLo X R ex (dualLetter x)]) ρ)) (plusLo X R ex x))
        ((plusTDatum X R ex).readerAct g⁻¹ ((𝐓𝐋𝐔).lo (leftLift (𝐓𝐋𝐔).σ [plusLo X R ex x]
          (leftLift (𝐓𝐋𝐔).σ (vd ++ [plusLo X R ex (dualLetter x)]) ρ)) (plusLo X R ex x))
          (finCongr ((𝐡𝐫) (leftLift (𝐓𝐋𝐔).σ [plusLo X R ex x]
            (leftLift (𝐓𝐋𝐔).σ (vd ++ [plusLo X R ex (dualLetter x)]) ρ)) (plusLo X R ex x)).symm i))))
    (finCongr (plusTD_readerCount_lifted X R ex (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K)
      (routePerm X) (leftLift (𝐓𝐋𝐔).σ [plusLo X R ex (dualLetter x)] ρ) (plusLo X R ex (dualLetter x))).symm j)
  have hsj : sd.val = j.val := hsd
  have heq : sd.val = sf.val := hsj.trans (hdiag.symm.trans hsf.symm)
  have hbl : (plusML X R ex).isLine
      ((plusTD X R ex).lo (routeTypedLetter (routeKeyData X R).names (routePerm X) x ρ)) := by
    rw [hlo]; exact hx ρ
  have hbl' : (plusML X R ex).isLine ((plusTDatum X R ex).dual
      ((plusTD X R ex).lo (routeTypedLetter (routeKeyData X R).names (routePerm X) x ρ))) := by
    rw [← (plusTD X R ex).lo_dual_datum (f := rangeSection (routeLetters X).K)
          (conj := starRingEnd (routeLetters X).K.K),
      ← hdual, hlo]
    exact hx' _
  have hF : sd.val = sf.val → FactorProp (plusTDatum X R ex) (plusTD_laws X R ex) (optPos [some sf.val, some sd.val])
      _ _ (wordCup (plusTD X R ex).lo (letterCupOf (R := plusTDatum X R ex) (plusTD X R ex).lo
        ((plusTD X R ex).lo_dual_datum (f := rangeSection (routeLetters X).K)
          (conj := starRingEnd (routeLetters X).K.K)))
        [routeTypedLetter (routeKeyData X R).names (routePerm X) x ρ]) := fun hsd =>
    factorProp_wordCup_single (plusTD_laws X R ex) _ _ _ _ (by
      rw [hsd]
      exact factorProp_datumCupE (plusTD X R ex) (plusTD_rangeSection X R ex) (routeLetters X).conj_emb
        (plusTD_laws X R ex) (plusMLs X R ex) _ hbl hbl' (plusML_row X R ex _ hbl) sf.val)
  have hΦ := transfer_sigma (fun u v e => ∀ ℓ' : Expr.Labels (plusTDatum X R ex).Perms
      (plusTDatum X R ex).readerCount e, (plusTDatum X R ex).ConsistentNode (plusTD_laws X R ex) e ℓ' →
      valsAt e ℓ' 13 = sd.val → valsAt e ℓ' 16 = sd.val →
      (∃ Z : Matrix ((plusTDatum X R ex).Reg × WordIdx (plusTDatum X R ex).letterDim u)
          ((plusTDatum X R ex).Reg × WordIdx (plusTDatum X R ex).letterDim v) (routeLetters X).K.K,
        (plusTDatum X R ex).selOn (plusTD_laws X R ex) v (EndSelP _ _ sf sd v) *
            ((plusTDatum X R ex).unitOf (plusTD_laws X R ex) e ℓ' * Z) =
          (plusTDatum X R ex).selOn (plusTD_laws X R ex) v (EndSelP _ _ sf sd v)))
    (sigma_typedImage_plusWrap1GateU X R ex x ρ).symm
    (fun ℓ' hc' => readCupGateT_range (plusTD_laws X R ex) _ sf sd hF heq ℓ' hc'
      (arity_wordCup_single (R := plusTDatum X R ex) (plusTD X R ex).lo
        ((plusTD X R ex).lo_dual_datum (f := rangeSection (routeLetters X).K)
          (conj := starRingEnd (routeLetters X).K.K)) _))
  have hv₁ := labelVals_typedLabel (plusTypedImage X R ex) (𝐫𝐝) (𝐡𝐫) ρ _ hU ℓU
  have hv₂ := labelVals_labelsMap (G := (plusTDatum X R ex).Perms) (readers := 𝐫𝐝)
    (plusRD X R ex).embedIdx (plusRD X R ex).input_embedIdx (plusRD X R ex).output_embedIdx
    (plusWrap1GateU X R ex x) ℓU
  erw [hℓU] at hv₂
  have hv := fun k => congrArg (fun vs : List ℕ => vs.getD (k + 1) 0) (hv₁.trans hv₂.symm)
  have hZ := hΦ _ hcn
    ((hv 12).trans (h13.trans hsj.symm))
    ((hv 15).trans (h16.trans hsj.symm))
  have hR := plusTD_twistsReaders X R ex (routePerm X) (𝐫𝐝) (𝐡𝐫)
  refine wrapMap_injOn (plusTwist_lawsAct X R ex) (plus_twistsLettersU X R ex) hR ρ _ _ i j tX htX g _
    (fun G hG h0 => ?_) hl (plusML_row X R ex) c c₂ hc₂
  rw [hval] at h0
  exact (𝐓𝐋𝐔).compProgram_typedVal_eq_zero_of_range (plusMLs X R ex) (plusTypedImage X R ex)
    (plusTwist_lawsAct X R ex) ρ _ hU ℓU _ hZ _ 1 1 G (fun r o q hne => hsel _ r.1 (hG r o q hne)) h0

end SymPlGH.Paper.Section14Record
