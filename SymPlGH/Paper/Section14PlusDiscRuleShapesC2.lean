module

public import SymPlGH.Paper.Section14PlusDiscRuleShapesC2Base

/-!
# Rule 2 at the wraps of the discs of `D⁺`: `Ω` injective or zero (Lemma 14.51, in the proof of Lemma 14.36)

The map `Ω` of a wrap by one letter with the empty port (`plusWrap1Om`) is injective or zero on the space `𝓜` of the
station of the wrapped disc (`plusWrap1_injOn_or_zero`): the gate, a read cup beside the empty identity, covers the
summed readers at the two ends of the letter or is killed by them (`readCupGateT_range_or_kill`). Hence the value of
the wrap at a station does not vanish exactly when `Ω` does not vanish on `𝓜` and the value of the wrapped disc at the
image of the station does not vanish (`plusWrap1_ne_zero_iff`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

open SymPlGH.Paper.StepsDiscs

namespace SymPlGH.Paper.StepsDiscs

open SymPlGH.Evaluation.Odd.Record SymPlGH.Record.Direct SymPlGH.NativeOwner
open PlanarCounting.Statement (ExactFieldPresentation)

section CupOne

variable {L : ExactFieldPresentation} {R : RecordDatum L} (laws : R.Laws) (lo : Letter → Fin R.letters)
  (hd : ∀ a, lo (dualLetter a) = R.dual (lo a))

/-- The identities `(1_b ⊗ 1_[]) ⊗ 1_b'` have the identity value at consistent labels. -/
theorem unitOf_idTriple (b b' : Fin R.letters)
    (ℓ : Expr.Labels R.Perms R.readerCount (Expr.tensor (Expr.tensor (Expr.id (S := R.signature) [b]) (Expr.id []))
      (Expr.id [b'])))
    (hc : R.ConsistentNode laws (Expr.tensor (Expr.tensor (Expr.id (S := R.signature) [b]) (Expr.id []))
      (Expr.id [b'])) ℓ) :
    R.unitOf laws (Expr.tensor (Expr.tensor (Expr.id (S := R.signature) [b]) (Expr.id [])) (Expr.id [b'])) ℓ = 1 := by
  rw [R.unitOf_tensor_id_right laws _ [b'] ℓ hc, R.unitOf_tensor_id_left laws [b] _ ℓ.2.1 hc.1,
    R.unitOf_id laws [] _ hc.1.2.1, passOnR_one, Matrix.submatrix_one_equiv, firstOnR_one]
  exact Matrix.submatrix_one_equiv _

/-- The genuine cup of a letter is the cup coupon of its datum letter, with its words. -/
theorem sigma_letterCupOf (y : Letter) :
    (⟨_, _, letterCupOf lo hd y⟩ : Σ u v, OExpr R.signature u v) = ⟨_, _, datumCupE R (lo y)⟩ :=
  ((sigma_castTarget _ _).trans (sigma_castSource _ _)).trans
    ((sigma_castTarget _ _).trans (sigma_castSource _ _)).symm

/-- The genuine cup of a word of one letter is the genuine cup of the letter followed by identities. -/
theorem sigma_wordCup_single (y : Letter) :
    (⟨[], ([y] ++ WordNode.dualWord [y]).map lo, wordCup lo (letterCupOf lo hd) [y]⟩ : Σ u v, OExpr R.signature u v) =
      ⟨[], ([lo y] ++ []) ++ [lo (dualLetter y)], Expr.comp (letterCupOf lo hd y)
        (Expr.tensor (Expr.tensor (Expr.id (S := R.signature) [lo y]) (Expr.id []))
          (Expr.id [lo (dualLetter y)]))⟩ := by
  rw [wordCup.eq_2]
  exact sigma_castTarget _ _

/-- **A factorization of the readers through the genuine cup of a letter passes to its word cup.** -/
theorem factorProp_wordCup_single (p : ℕ → Option ℕ) (y : Letter)
    (h : FactorProp R laws p _ _ (datumCupE R (lo y))) :
    FactorProp R laws p _ _ (wordCup lo (letterCupOf lo hd) [y]) := by
  refine transfer_sigma (FactorProp R laws p) (sigma_wordCup_single lo hd y).symm ?_
  intro ℓ hcℓ
  have hlc := transfer_sigma (FactorProp R laws p) (sigma_letterCupOf lo hd y).symm h ℓ.2.1 hcℓ.1
  rw [R.unitOf_comp laws _ _ ℓ hcℓ, unitOf_idTriple laws _ _ ℓ.2.2 hcℓ.2.1, Matrix.one_mul]
  exact hlc

/-- **A vanishing of the readers at the genuine cup of a letter passes to its word cup.** -/
theorem killProp_wordCup_single (p : ℕ → Option ℕ) (y : Letter)
    (h : KillProp R laws p _ _ (datumCupE R (lo y))) :
    KillProp R laws p _ _ (wordCup lo (letterCupOf lo hd) [y]) := by
  refine transfer_sigma (KillProp R laws p) (sigma_wordCup_single lo hd y).symm ?_
  intro ℓ hcℓ
  have hlc := transfer_sigma (KillProp R laws p) (sigma_letterCupOf lo hd y).symm h ℓ.2.1 hcℓ.1
  rw [R.unitOf_comp laws _ _ ℓ hcℓ, unitOf_idTriple laws _ _ ℓ.2.2 hcℓ.2.1, Matrix.one_mul]
  exact hlc

end CupOne

end SymPlGH.Paper.StepsDiscs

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

/-- **The map `Ω` of a wrap by one letter with the empty port** at the labels `μ` of its expansion, the numbers `i`, `j`
of the two ends of the letter, the list `g` of the wrapped disc and the stations `c`, `c₂`. -/
abbrev plusWrap1Om (x : Letter) {vd : List (Fin (plusRD X R ex).letters)}
    (ed : OExpr (plusRD X R ex).signature [] vd) (ρ : Equiv.Perm (ClassVariant D DL DR C))
    (μ : Expr.Labels (plusTDatum X R ex).Perms (𝐫𝐝) (plusWrap1EM X R ex x ed)) (g : (plusTDatum X R ex).Perms)
    (i : Fin ((𝐫𝐝) (plusLo X R ex x))) (j : Fin ((𝐫𝐝) (plusLo X R ex (dualLetter x))))
    (c c₂ : Fin (plusML X R ex).blocks) : (plusML X R ex).PRow →ₗ[(routeLetters X).K.K] (plusML X R ex).PRow :=
  wrapMap (plusMLs X R ex) (𝐓𝐋𝐔) (𝐦) (plusTwist X R ex) (𝐫𝐝) (𝐡𝐫)
    ((plusMLs X R ex).lmatM ((𝐓𝐋𝐔).typedVal (plusTD_laws X R ex) (𝐦) (plusTwist X R ex) (𝐫𝐝) (𝐡𝐫)
      (leftLift (𝐓𝐋𝐔).σ [] ρ * 1) ρ (Expr.comp (plusWrap1G₁ X R ex x) (plusWrap1G₂ X R ex x))
      (assocGateLabels (𝐓𝐋𝐔) (𝐫𝐝) (plusAct X R ex) ρ _ _ _ μ) 1 1))
    ρ (leftLift (𝐓𝐋𝐔).σ (vd ++ [plusLo X R ex (dualLetter x)]) ρ) g (plusLo X R ex x)
    (plusLo X R ex (dualLetter x)) [] i j c c₂

/-- **The space `𝓜` of the station of the wrapped disc** of a wrap by one letter: at the image `c₂` of the station,
the right offset of the wrapped disc, its empty port, its front `vd` with the numbers `tX`, and the list `g`. -/
abbrev plusWrap1Sp (x : Letter) {vd : List (Fin (plusRD X R ex).letters)} (ρ : Equiv.Perm (ClassVariant D DL DR C))
    (tX : TSel (𝐫𝐝)) (htX : tX.letters = vd) (g : (plusTDatum X R ex).Perms) (c₂ : Fin (plusML X R ex).blocks) :
    Submodule (routeLetters X).K.K (plusML X R ex).PRow :=
  stationSpace (plusMLs X R ex) (𝐓𝐋𝐔) (plusTwist X R ex) (𝐫𝐝) (𝐡𝐫)
    (leftLift (𝐓𝐋𝐔).σ [plusLo X R ex (dualLetter x)] ρ) [] vd tX htX g c₂

/-- **The gate of a wrap by one letter, untyped**: the read cup of the letter beside the empty identity, then the
identities of the letter and its dual; read in the signature with mirrors it is `plusWrap1G₁ x ; plusWrap1G₂ x`. -/
abbrev plusWrap1GateU (x : Letter) :
    OExpr (plusRD X R ex).signature [] ([plusLo X R ex x] ++ ([] ++ [plusLo X R ex (dualLetter x)])) :=
  Expr.comp (Expr.tensor (Expr.id []) (plusRC X R ex x))
    (Expr.tensor (Expr.id [plusLo X R ex x]) (Expr.id [plusLo X R ex (dualLetter x)]) :
      OExpr (plusRD X R ex).signature [plusLo X R ex x, plusLo X R ex (dualLetter x)]
        ([plusLo X R ex x] ++ ([] ++ [plusLo X R ex (dualLetter x)])))

theorem toMirrors_plusWrap1GateU (x : Letter) :
    (plusRD X R ex).toMirrors (plusWrap1GateU X R ex x) = Expr.comp (plusWrap1G₁ X R ex x) (plusWrap1G₂ X R ex x) :=
  rfl

/-- The permutation of the dual of a letter of the expansion is the inverse one. -/
theorem plus_σ_dual (x : Letter) :
    (𝐓𝐋𝐔).σ (plusLo X R ex (dualLetter x)) = ((𝐓𝐋𝐔).σ (plusLo X R ex x))⁻¹ :=
  routeLifted_σ_lo_dual (plusTD X R ex) (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K)
    (routePerm X) (plusCore X R ex) (tablePerm_dual D DL DR C X.fixed X.finite) x

/-- The gate of a wrap by one letter is untwisted. -/
theorem untwisted_plusWrap1GateU (x : Letter) : Expr.Untwisted (𝐓𝐋𝐔).σ (plusWrap1GateU X R ex x) :=
  ⟨⟨trivial, untwisted_readCup (𝐓𝐋𝐔).σ (plusLo X R ex) _ (fun a => plus_σ_dual X R ex a) [x]⟩, trivial, trivial⟩

set_option maxHeartbeats 4000000 in
/-- **The typed image of the gate of a wrap by one letter** at the right lift `ρ`: the read cup of the typed letter
beside the empty identity, then the identities of the typed letter and its dual. -/
theorem sigma_typedImage_plusWrap1GateU (x : Letter) (ρ : Equiv.Perm (ClassVariant D DL DR C)) :
    (⟨_, _, LiftedLetters.typedImage (plusTypedImage X R ex) ρ (plusWrap1GateU X R ex x)
        (untwisted_plusWrap1GateU X R ex x)⟩ : Σ u v, OExpr (plusTDatum X R ex).signature u v) =
      ⟨[], _, readCupGateT (wordCup (plusTD X R ex).lo (letterCupOf (R := plusTDatum X R ex) (plusTD X R ex).lo
        ((plusTD X R ex).lo_dual_datum (f := rangeSection (routeLetters X).K)
          (conj := starRingEnd (routeLetters X).K.K)))
        [routeTypedLetter (routeKeyData X R).names (routePerm X) x ρ])⟩ := by
  have hlo : ∀ y l, (plusTD X R ex).lo (routeTypedLetter (routeKeyData X R).names (routePerm X) y l) =
      (𝐓𝐋𝐔).lo l (plusLo X R ex y) := fun y l =>
    lo_routeTypedLetter (plusTD X R ex) (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K)
      (routePerm X) (plusCore X R ex) y l
  have hdual : ∀ y l, routeTypedLetter (routeKeyData X R).names (routePerm X) (dualLetter y)
      ((𝐓𝐋𝐔).σ (plusLo X R ex y) * l) = dualLetter (routeTypedLetter (routeKeyData X R).names (routePerm X) y l) :=
    fun y l => routeTypedLetter_dual (plusTD X R ex) (rangeSection (routeLetters X).K)
      (starRingEnd (routeLetters X).K.K) (routePerm X) (plusCore X R ex) (tablePerm_dual D DL DR C X.fixed X.finite) y l
  have hcup : ∀ ρ a, (plusTypedImage X R ex).coupon ρ (datumCup (plusRD X R ex) (plusLo X R ex a)) =
      datumCup (plusTDatum X R ex) ((plusTD X R ex).lo (routeTypedLetter (routeKeyData X R).names (routePerm X) a ρ)) :=
    fun ρ a => routeTypedCoupon_cup_lo (plusTypedCouponsOf X R ex) (tablePerm_dual D DL DR C X.fixed X.finite) ρ a
  have hρ : leftLift (𝐓𝐋𝐔).σ [plusLo X R ex (dualLetter x)] ρ = (𝐓𝐋𝐔).σ (plusLo X R ex x) * ρ := by
    rw [leftLift, wordPerm_cons, wordPerm_nil, one_mul, plus_σ_dual, inv_inv]
  have hρ' : leftLift (𝐓𝐋𝐔).σ [plusLo X R ex x] ((𝐓𝐋𝐔).σ (plusLo X R ex x) * ρ) = ρ := by
    rw [leftLift, wordPerm_cons, wordPerm_nil, one_mul, inv_mul_cancel_left]
  have h1 := (sigma_typedImage_tensor (plusTypedImage X R ex) ρ (Expr.id (S := (plusRD X R ex).signature) [])
      (plusRC X R ex x) (untwisted_plusWrap1GateU X R ex x).1).trans (sigma_tensor (sigma_id rfl)
    (typedImage_readCup hlo (fun a => plus_σ_dual X R ex a) hdual (plusTypedImage X R ex)
      ((plusCore X R ex).lo_dual_datum (f := rangeSection (routeLetters X).K)
        (conj := starRingEnd (routeLetters X).K.K))
      ((plusTD X R ex).lo_dual_datum (f := rangeSection (routeLetters X).K)
          (conj := starRingEnd (routeLetters X).K.K))
      hcup [x] ρ _))
  have e1 : (𝐓𝐋𝐔).word [plusLo X R ex x] (leftLift (𝐓𝐋𝐔).σ [plusLo X R ex x]
      (leftLift (𝐓𝐋𝐔).σ [plusLo X R ex (dualLetter x)] ρ)) =
      [(plusTD X R ex).lo (routeTypedLetter (routeKeyData X R).names (routePerm X) x ρ)] := by
    show [(𝐓𝐋𝐔).lo (leftLift (𝐓𝐋𝐔).σ [plusLo X R ex x] (leftLift (𝐓𝐋𝐔).σ [plusLo X R ex (dualLetter x)] ρ))
      (plusLo X R ex x)] = _
    rw [hρ, hρ', ← hlo]
    rfl
  have e2 : (𝐓𝐋𝐔).word [plusLo X R ex (dualLetter x)] (leftLift (𝐓𝐋𝐔).σ [plusLo X R ex (dualLetter x)] ρ) =
      [(plusTD X R ex).lo (dualLetter (routeTypedLetter (routeKeyData X R).names (routePerm X) x ρ))] := by
    show [(𝐓𝐋𝐔).lo (leftLift (𝐓𝐋𝐔).σ [plusLo X R ex (dualLetter x)] ρ) (plusLo X R ex (dualLetter x))] = _
    rw [hρ, ← hlo, hdual]
    rfl
  have h2 := (sigma_typedImage_tensor (plusTypedImage X R ex) ρ (Expr.id (S := (plusRD X R ex).signature)
      [plusLo X R ex x]) (Expr.id [plusLo X R ex (dualLetter x)]) (untwisted_plusWrap1GateU X R ex x).2).trans
    (sigma_tensor (sigma_id e1) (sigma_id e2))
  exact sigma_comp h1 h2

/-- **`Ω` of a wrap by one letter is injective or zero on the space `𝓜` of the station** (Lemma 14.51): at
consistent labels, the letters of the front being lines, `Ω` at the list `g` of the wrapped disc is injective on `𝓜`
when the slots read by the cup are the numbers of the two ends of the letter and the number of the far end moved back
by `g` is that of the dual end, and zero on `𝓜` otherwise. -/
theorem plusWrap1_injOn_or_zero (x : Letter) {vd : List (Fin (plusRD X R ex).letters)}
    (ed : OExpr (plusRD X R ex).signature [] vd) (ρ : Equiv.Perm (ClassVariant D DL DR C))
    (μ : Expr.Labels (plusTDatum X R ex).Perms (𝐫𝐝) (plusWrap1EM X R ex x ed))
    (hc : (plusTDatum X R ex).LiftConsistentNode (plusTD_laws X R ex) (𝐓𝐋𝐔).dim (𝐓𝐋𝐔).σ
      ((𝐓𝐋𝐔).passage (plusTD_laws X R ex)) (𝐦) (plusTwist X R ex) (plusAct X R ex) (𝐫𝐝) ρ
      (plusWrap1EM X R ex x ed) μ)
    (i : Fin ((𝐫𝐝) (plusLo X R ex x))) (j : Fin ((𝐫𝐝) (plusLo X R ex (dualLetter x)))) (tX : TSel (𝐫𝐝))
    (htX : tX.letters = vd) (g : (plusTDatum X R ex).Perms)
    (hx : ∀ l, (plusML X R ex).isLine ((𝐓𝐋𝐔).lo l (plusLo X R ex x)))
    (hx' : ∀ l, (plusML X R ex).isLine ((𝐓𝐋𝐔).lo l (plusLo X R ex (dualLetter x))))
    (hl : ∀ y ∈ (𝐓𝐋𝐔).selWord (𝐫𝐝) (𝐡𝐫) ([⟨plusLo X R ex x, i⟩] ++ (tX ++ [⟨plusLo X R ex (dualLetter x), j⟩]))
      (leftLift (𝐓𝐋𝐔).σ ([plusLo X R ex x] ++ (vd ++ [plusLo X R ex (dualLetter x)])) ρ), (plusML X R ex).isLine y.1)
    (c c₂ : Fin (plusML X R ex).blocks)
    (hc₂ : (plusML X R ex).leftOf [wrapSlot (𝐓𝐋𝐔) (𝐫𝐝) (𝐡𝐫)
      (leftLift (𝐓𝐋𝐔).σ [plusLo X R ex (dualLetter x)] ρ) (plusLo X R ex (dualLetter x)) j] c = some c₂) :
    Set.InjOn (plusWrap1Om X R ex x ed ρ μ g i j c c₂) (plusWrap1Sp X R ex x ρ tX htX g c₂) ∨
      ∀ y ∈ plusWrap1Sp X R ex x ρ tX htX g c₂, plusWrap1Om X R ex x ed ρ μ g i j c c₂ y = 0 := by
  -- the gate read untyped, with untyped labels
  obtain ⟨ℓU, hℓU⟩ := SymPlGH.Evaluation.Odd.Record.Expr.exists_labelsMap (plusRD X R ex).embedIdx
    (plusRD X R ex).input_embedIdx (plusRD X R ex).output_embedIdx (plusWrap1GateU X R ex x)
    (assocGateLabels (𝐓𝐋𝐔) (𝐫𝐝) (plusAct X R ex) ρ _ _ _ μ)
  have hcM := assocGateLabels_consistent ρ _ _ _ μ hc
  have hcU := ((𝐓𝐋𝐔).cons_mapSig (plusRD X R ex).embedIdx (plusRD X R ex).input_embedIdx
    (plusRD X R ex).output_embedIdx (mat := routeMat (plusCore X R ex) (rangeSection (routeLetters X).K)
      (starRingEnd (routeLetters X).K.K)) (mat' := 𝐦) (plusRD X R ex).signatureMat_embedIdx (plusTwist X R ex) ρ
    (plusWrap1GateU X R ex x) ℓU).mp (by rw [hℓU]; exact hcM)
  have hval : (𝐓𝐋𝐔).typedVal (plusTD_laws X R ex) (𝐦) (plusTwist X R ex) (𝐫𝐝) (𝐡𝐫)
      (leftLift (𝐓𝐋𝐔).σ [] ρ * 1) ρ (Expr.comp (plusWrap1G₁ X R ex x) (plusWrap1G₂ X R ex x))
      (assocGateLabels (𝐓𝐋𝐔) (𝐫𝐝) (plusAct X R ex) ρ _ _ _ μ) 1 1 =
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
  obtain ⟨sf, sd, -, -, hsel⟩ := endSelP_of_eq hyF hyD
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
  -- the typed gate covers or kills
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
  have hK : sd.val ≠ sf.val → KillProp (plusTDatum X R ex) (plusTD_laws X R ex) (optPos [some sf.val, some sd.val])
      _ _ (wordCup (plusTD X R ex).lo (letterCupOf (R := plusTDatum X R ex) (plusTD X R ex).lo
        ((plusTD X R ex).lo_dual_datum (f := rangeSection (routeLetters X).K)
          (conj := starRingEnd (routeLetters X).K.K)))
        [routeTypedLetter (routeKeyData X R).names (routePerm X) x ρ]) := fun hsd =>
    killProp_wordCup_single (plusTD_laws X R ex) _ _ _ _
      (killProp_datumCupE (plusTD X R ex) (plusTD_rangeSection X R ex) (routeLetters X).conj_emb
        (plusTD_laws X R ex) _ sf.val sd.val (fun h => hsd h.symm))
  have hΦ := transfer_sigma (fun u v e => ∀ ℓ' : Expr.Labels (plusTDatum X R ex).Perms
      (plusTDatum X R ex).readerCount e, (plusTDatum X R ex).ConsistentNode (plusTD_laws X R ex) e ℓ' →
      (∃ Z : Matrix ((plusTDatum X R ex).Reg × WordIdx (plusTDatum X R ex).letterDim u)
          ((plusTDatum X R ex).Reg × WordIdx (plusTDatum X R ex).letterDim v) (routeLetters X).K.K,
        (plusTDatum X R ex).selOn (plusTD_laws X R ex) v (EndSelP _ _ sf sd v) *
            ((plusTDatum X R ex).unitOf (plusTD_laws X R ex) e ℓ' * Z) =
          (plusTDatum X R ex).selOn (plusTD_laws X R ex) v (EndSelP _ _ sf sd v)) ∨
        (plusTDatum X R ex).selOn (plusTD_laws X R ex) v (EndSelP _ _ sf sd v) *
          (plusTDatum X R ex).unitOf (plusTD_laws X R ex) e ℓ' = 0)
    (sigma_typedImage_plusWrap1GateU X R ex x ρ).symm
    (fun ℓ' hc' => readCupGateT_range_or_kill (plusTD_laws X R ex) _ sf sd hF hK ℓ' hc')
  have hR := plusTD_twistsReaders X R ex (routePerm X) (𝐫𝐝) (𝐡𝐫)
  rcases hΦ _ hcn with hZ | hZ
  · left
    refine wrapMap_injOn (plusTwist_lawsAct X R ex) (plus_twistsLettersU X R ex) hR ρ _ _ i j tX htX g _
      (fun G hG h0 => ?_) hl (plusML_row X R ex) c c₂ hc₂
    rw [hval] at h0
    exact (𝐓𝐋𝐔).compProgram_typedVal_eq_zero_of_range (plusMLs X R ex) (plusTypedImage X R ex)
      (plusTwist_lawsAct X R ex) ρ _ hU ℓU _ hZ _ 1 1 G (fun r o q hne => hsel _ r.1 (hG r o q hne)) h0
  · right
    intro y _
    have hk := (𝐓𝐋𝐔).compProgram_typedVal_eq_zero_of_kill (plusMLs X R ex) (plusTypedImage X R ex)
      (plusTwist_lawsAct X R ex) ρ _ hU ℓU _ hZ (leftLift (𝐓𝐋𝐔).σ [] ρ * 1) 1 1
      (wrapOuter (plusMLs X R ex) (𝐓𝐋𝐔) (𝐦) (plusTwist X R ex) (𝐫𝐝) (𝐡𝐫) ρ
        (leftLift (𝐓𝐋𝐔).σ (vd ++ [plusLo X R ex (dualLetter x)]) ρ) g (plusLo X R ex x)
        (plusLo X R ex (dualLetter x)) [] i j c c₂ y) (fun r o q hne => hsel _ r.1
        (wrapOuter_support (plusTwist_lawsAct X R ex) (plus_twistsLettersU X R ex) hR ρ _ g _ _ [] i j c c₂ y _ o q
          hne))
    rw [← hval] at hk
    exact hk

/-- **Rule 2 as a nonvanishing identity at a wrap by one letter** (Lemma 14.51 and the identity (14.wrap) of the proof
of Lemma 14.36): at consistent labels, the letters of the front being lines, the value of the wrap at the station `c`
does not vanish exactly when `Ω` (at the list `g` of the wrapped disc, its top label) does not vanish on the space `𝓜`
of the station, a condition on the labels of the gate, the numbers, the list and the stations only, and the value of
the wrapped disc at the image `c₂` of `c` under the matching of the dual letter does not vanish. -/
theorem plusWrap1_ne_zero_iff (x : Letter) {vd : List (Fin (plusRD X R ex).letters)}
    (ed : OExpr (plusRD X R ex).signature [] vd) (ρ : Equiv.Perm (ClassVariant D DL DR C))
    (μ : Expr.Labels (plusTDatum X R ex).Perms (𝐫𝐝) (plusWrap1EM X R ex x ed))
    (hc : (plusTDatum X R ex).LiftConsistentNode (plusTD_laws X R ex) (𝐓𝐋𝐔).dim (𝐓𝐋𝐔).σ
      ((𝐓𝐋𝐔).passage (plusTD_laws X R ex)) (𝐦) (plusTwist X R ex) (plusAct X R ex) (𝐫𝐝) ρ
      (plusWrap1EM X R ex x ed) μ)
    (i : Fin ((𝐫𝐝) (plusLo X R ex x))) (j : Fin ((𝐫𝐝) (plusLo X R ex (dualLetter x)))) (tX : TSel (𝐫𝐝))
    (htX : tX.letters = vd)
    (hx : ∀ l, (plusML X R ex).isLine ((𝐓𝐋𝐔).lo l (plusLo X R ex x)))
    (hx' : ∀ l, (plusML X R ex).isLine ((𝐓𝐋𝐔).lo l (plusLo X R ex (dualLetter x))))
    (hl : ∀ y ∈ (𝐓𝐋𝐔).selWord (𝐫𝐝) (𝐡𝐫) ([⟨plusLo X R ex x, i⟩] ++ (tX ++ [⟨plusLo X R ex (dualLetter x), j⟩]))
      (leftLift (𝐓𝐋𝐔).σ ([plusLo X R ex x] ++ (vd ++ [plusLo X R ex (dualLetter x)])) ρ), (plusML X R ex).isLine y.1)
    (c c₂ : Fin (plusML X R ex).blocks)
    (hc₂ : (plusML X R ex).leftOf [wrapSlot (𝐓𝐋𝐔) (𝐫𝐝) (𝐡𝐫)
      (leftLift (𝐓𝐋𝐔).σ [plusLo X R ex (dualLetter x)] ρ) (plusLo X R ex (dualLetter x)) j] c = some c₂) :
    stationRow (plusMLs X R ex) (𝐓𝐋𝐔) (𝐦) (plusTwist X R ex) (𝐫𝐝) (𝐡𝐫) ρ (plusWrap1EM X R ex x ed) μ
        ([⟨plusLo X R ex x, i⟩] ++ (tX ++ [⟨plusLo X R ex (dualLetter x), j⟩]))
        (wrapFront_letters (𝐫𝐝) _ _ i j tX htX) c ≠ 0 ↔
      (∃ y ∈ plusWrap1Sp X R ex x ρ tX htX (Expr.top ((plusRD X R ex).toMirrors ed) μ.2.2.2.2.2.2.2.1) c₂,
        plusWrap1Om X R ex x ed ρ μ (Expr.top ((plusRD X R ex).toMirrors ed) μ.2.2.2.2.2.2.2.1) i j c c₂ y ≠ 0) ∧
      stationRow (plusMLs X R ex) (𝐓𝐋𝐔) (𝐦) (plusTwist X R ex) (𝐫𝐝) (𝐡𝐫)
        (leftLift (𝐓𝐋𝐔).σ [plusLo X R ex (dualLetter x)] ρ) ((plusRD X R ex).toMirrors ed) μ.2.2.2.2.2.2.2.1 tX htX
        c₂ ≠ 0 := by
  rw [plusWrap1_rule2 X R ex x ed ρ μ hc i j tX htX hl c c₂ hc₂]
  exact map_ne_zero_iff_of_injOn_or_zero _ _
    (stationRow_mem_stationSpace (plusTwist_lawsAct X R ex) _ _ _ tX htX c₂)
    (plusWrap1_injOn_or_zero X R ex x ed ρ μ hc i j tX htX _ hx hx' hl c c₂ hc₂)
end SymPlGH.Paper.Section14Record
