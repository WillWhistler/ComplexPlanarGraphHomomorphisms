module

public import SymPlGH.Even.Direct.RouteStrip.RouteStripSelL
public import SymPlGH.Evaluation.Odd.Record.Even.EvenStripVal

/-!
# The selections at the ends of a strip node at the strip values of the typed oracle

See Lemma 14.37, at the lifts of the letters (Lemmas 13.19, 13.25 and 14.37).

The selections at the two ends of a strip node at the lifts depend on the oracle value only through its selected word:
when that word is the far run of a node `(j, b)` under `g` followed by the run of its genuine dual under `g'`, the
output selected word carries at its ends the far selections of the node under the moved member and the dual
selections under `g'` (`stripSel_of_oracleL_den`). The strip value of the typed oracle (`stripVal`: the two runs, each
followed by the empty word, at an empty node the empty word first) has this selected word when its second reference
is the genuine dual of its first, and at an empty node both ends are empty; so the hypothesis `hsel` of
`ProbeHypsL.toDecoSplit` holds when every strip value of a nonempty node allowed by the oracle condition reads the
genuine dual in its second reference (`stripSel_of_oracleLSplit`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Record.Direct (CExpr CompressedExpansion OExpr portWordAt castTarget readsOn readsSlots length_readsSlots
  WordProgram Word DecoProgram DecoLetter stripVal)

section Ends

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {R₀ : RecordDatum L} {H : Type} [Group H]
  (T : LiftedLetters R R₀.letters H) (readers : Fin R₀.letters → ℕ)
  (hreaders : ∀ l a, R.readerCount (T.lo l a) = readers a)
  (mat : ∀ k, Matrix (WordIdx T.dim (R₀.signature.output k)) (WordIdx T.dim (R₀.signature.input k)) L.K)
  (A : H → Matrix R.Reg R.Reg L.K) (act : H → R.Perms → R.Perms)
  (couponOutL : H → Fin R₀.signature.coupons → R.Perms → TSel readers → TSel readers)
  (PD : DecoProgram) (D : DecoReading R)
  (sF : (Σ a : Fin R.letters, Fin (R.readerCount a)) → (Σ b : Fin R₀.letters, Fin (readers b)))
  (refL : ℕ → Bool → H)

/-- **The selections at the two ends of a strip node at the lifts, from the selected word of the oracle value**
(Lemmas 13.19, 13.25 and 14.37): as `stripSel_of_oracleL`, when the selected word of
the oracle value is the far run of the node `(j, b)` under `g` followed by the run of its genuine dual under `g'`. -/
theorem stripSel_of_oracleL_den {d : ℕ} (code : R.Perms ↪ Fin d) (hr : ∀ a, R.readerCount a ≤ d)
    (hrL : ∀ a, readers a ≤ d) (ws : WordProgram) (X : CompressedExpansion R₀.signature)
    (wp : CExpr R₀.signature → List ℕ) (O : ℕ → (decoAlg PD D).Sel)
    (Q : CExpr R₀.signature → (decoAlg PD D).Sel → Prop) (inProgram outP : CExpr R₀.signature → H)
    (couponLetters : ∀ ρ k g (tu : TSel readers), tu.letters = R₀.signature.input k →
      (couponOutL ρ k g tu).letters = R₀.signature.output k)
    (far dualL : Fin R₀.letters → Fin R₀.letters)
    (nextPort : Fin R₀.letters → List (Fin R₀.letters) → List (Fin R₀.letters))
    (gate : ∀ (a : Fin R₀.letters) (Q' : List (Fin R₀.letters)),
      Expr R₀.signature Q' ([far a] ++ (nextPort a Q' ++ [dualL a])))
    (stripOf : ℕ → Word → Word → Option (List (Fin R₀.letters))) (stripL : ℕ → Bool)
    (portOK : List (Fin R₀.letters) → List (Fin R₀.letters) → Prop)
    (hport : ∀ a W Q', portOK (a :: W) Q' → portOK W (nextPort a Q') ∧ (nextPort a Q').length = Q'.length)
    (hX : ∀ l us vs e, stripL l = true → X.table l us vs = some e → ∃ W, stripOf l us vs = some W ∧
      ∃ hv : W.map far ++ (innerPort nextPort W (us.map X.letterOf) ++ (W.map dualL).reverse) = vs.map X.letterOf,
        e = castTarget hv (readFold far dualL nextPort gate W (us.map X.letterOf)))
    (hportX : ∀ l us vs e W, stripL l = true → X.table l us vs = some e → stripOf l us vs = some W →
      portOK W (us.map X.letterOf))
    (hwb : ∀ c : CExpr R₀.signature, IsWordNode c → ∀ {E : Σ u v, OExpr R₀.signature u v} {ps : List ℕ},
      CExpr.expandVars X ws c = some (E, ps) → ∀ p ∈ wp c, p < Expr.arity E.2.2)
    (hwp : ∀ l s t e, X.table l (portWordAt ws s) (portWordAt ws t) = some e → wp (.table l s t) = readSlots e)
    (hgR : ∀ a Q', readSlots (gate a Q') = [])
    (hsF : ∀ x, (sF x).2.val = x.2.val)
    (hQl : ∀ l s t W σ e, stripL l = true → X.table l (portWordAt ws s) (portWordAt ws t) = some e →
      stripOf l (portWordAt ws s) (portWordAt ws t) = some W →
      Q (.table l s t) σ → TSel.letters (((decoAlg PD D).den σ).map sF) = W.map far ++ (W.map dualL).reverse)
    (hmv : ∀ (h : R.Perms) (l : H) (j : ℕ) (b : Bool) (g : R.Perms),
      T.moveSel readers hreaders h l ((decoWordAt PD j b).map fun t => sF (D.selOf g t)) =
        (decoWordAt PD j b).map fun t => sF (D.selOf (act ((refL j b)⁻¹ * l) h * g) t))
    (hinP : ∀ (c : CExpr R₀.signature) {E : Σ u v, OExpr R₀.signature u v} {ps : List ℕ},
      CExpr.expandVars X ws c = some (E, ps) → inProgram c = wordPerm T.σ E.1)
    (houtP : ∀ (c : CExpr R₀.signature) {E : Σ u v, OExpr R₀.signature u v} {ps : List ℕ},
      CExpr.expandVars X ws c = some (E, ps) → outP c = wordPerm T.σ E.2.1)
    (htop : ∀ c : CExpr R₀.signature, IsLeafC c → (∀ k, c ≠ .occ k) → ∀ {E : Σ u v, OExpr R₀.signature u v}
      {ps : List ℕ}, CExpr.expandVars X ws c = some (E, ps) → ∀ (ρ : H) (ℓ : Expr.Labels R.Perms readers E.2.2),
        R.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat A act readers ρ E.2.2 ℓ → Expr.top E.2.2 ℓ = 1)
    (hact1 : ∀ t, act t 1 = 1) :
    ∀ (l : ℕ) (s₀ t a₁ a₂ : ℕ × Bool) (C : CExpr R₀.signature), stripL l = true →
      StripWords ws (.comp (.table l s₀ t) (.tensor (.identity a₁) (.tensor C (.identity a₂)))) →
      ∀ {E : Σ u v, OExpr R₀.signature u v} {ps : List ℕ},
      CExpr.expandVars X ws (.comp (.table l s₀ t) (.tensor (.identity a₁) (.tensor C (.identity a₂)))) =
        some (E, ps) →
      ∀ (ρ : H) (ℓ : Expr.Labels R.Perms readers E.2.2) (y : List (Fin d)) (off : ℕ),
      R.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat A act readers ρ E.2.2 ℓ →
      Agrees code hrL E.2.2 ℓ ps y →
      OracleFits wp (decoAlg PD D) O Q (.comp (.table l s₀ t) (.tensor (.identity a₁) (.tensor C (.identity a₂))))
        off →
      Agrees code hrL E.2.2 ℓ (wordCoords ws X wp (.comp (.table l s₀ t) (.tensor (.identity a₁)
        (.tensor C (.identity a₂)))))
        (oracleTurns hr (decoAlg PD D) O (.comp (.table l s₀ t) (.tensor (.identity a₁) (.tensor C (.identity a₂))))
          off) →
      ∀ (h : R.Perms) (su : List (Σ a : Fin R₀.letters, Fin (readers a))), su.map Sigma.fst = E.1 →
      ∀ (j : ℕ) (b : Bool) (g g' : R.Perms),
      (decoAlg PD D).den (O off) = (decoWordAt PD j b).map (D.selOf g) ++ (decoWordAt PD j (!b)).map (D.selOf g') →
      (T.outSelL readers hreaders couponOutL ρ E.2.2 ℓ
          (T.moveSel readers hreaders h (leftLift T.σ E.1 ρ) su)).take (PD.len j) =
        stripFar PD D sF j b
          (act ((refL j b)⁻¹ * permLift (outP (.comp (.table l s₀ t) (.tensor (.identity a₁)
            (.tensor C (.identity a₂))))) ρ)
            (topCL code act inProgram outP C (((y.drop (nVars (S := R₀.signature) (.table l s₀ t))).drop
              (nVars (S := R₀.signature) (.identity a₁))).take (nVars C)) (permLift (outP (.identity a₂)) ρ)) * g) ∧
      ((T.outSelL readers hreaders couponOutL ρ E.2.2 ℓ (T.moveSel readers hreaders h (leftLift T.σ E.1 ρ) su)).drop
        ((T.outSelL readers hreaders couponOutL ρ E.2.2 ℓ
          (T.moveSel readers hreaders h (leftLift T.σ E.1 ρ) su)).length - PD.len j)).reverse =
        stripDual PD D sF j b g' := by
  intro l s₀ t a₁ a₂ C hl₀ hsw E ps hE ρ ℓ y off hc hy hfit hw h su hsu j b g g' hden
  have SL := liftedSelLaws_lift (laws := laws) (A := A) (act := act) T readers hreaders mat couponOutL
    couponLetters
  have hoN := houtP _ hE
  -- the expansions of the arms
  obtain ⟨u, v, w, eF, eG, pf, pg, hf, hg, rfl, rfl⟩ := expandVars_comp_inv hE
  have hw' := hw
  simp only [wordCoords, arityC_eq ws hf, oracleTurns] at hw'
  obtain ⟨hwF, -⟩ := agrees_wordCoords_arms code hrL hwb hf (.tensor (.identity a₁) (.tensor C (.identity a₂)))
    off hfit.1 _ hw'
  obtain ⟨hyG, hwG⟩ := arms_comp_facts hwb hf ℓ y off hy hfit hw
  obtain ⟨u₁, v₁, u₂, v₂, eI₁, eR, pi₁, pR, hi₁, hRx, hG, rfl⟩ := expandVars_tensor_inv hg
  cases hG
  obtain ⟨-, hyR, -, hwR⟩ := arms_tensor_facts hwb hi₁ ℓ.2.2 _ _ hyG hfit.2 hwG
  obtain ⟨uC, vC, u₄, v₄, eC, eI₂, pC, pi₂, hC, hi₂, hRx', rfl⟩ := expandVars_tensor_inv hRx
  cases hRx'
  obtain ⟨hyC, -, -, -⟩ := arms_tensor_facts hwb hC ℓ.2.2.2.2 _ _ hyR hfit.2.2 hwR
  have hoi₂ := houtP (.identity a₂) hi₂
  simp only [CExpr.expandVars, Option.some.injEq, Prod.mk.injEq] at hi₁ hi₂
  obtain ⟨hI₁, rfl⟩ := hi₁
  cases hI₁
  obtain ⟨hI₂, rfl⟩ := hi₂
  cases hI₂
  dsimp only at hoi₂ hoN
  -- the strip coupon
  simp only [CExpr.expandVars, Option.map_eq_some_iff, Prod.mk.injEq] at hf
  obtain ⟨e, hXe, hTE, rfl⟩ := hf
  obtain ⟨hu, hTE'⟩ := Sigma.mk.inj_iff.mp hTE
  subst hu
  obtain ⟨hvs, heF⟩ := Sigma.mk.inj_iff.mp (eq_of_heq hTE')
  have hwpe := hwp l s₀ t e hXe
  obtain ⟨W, hSW, hv, rfl⟩ := hX l _ _ e hl₀ hXe
  -- the outer words are the far and dual words
  have hok := hportX l _ _ _ W hl₀ hXe hSW
  have hin := (innerPort_portOK nextPort portOK hport W _ hok).2
  obtain ⟨ht, hlen12⟩ := hsw
  have hv' : W.map far ++ (innerPort nextPort W ((portWordAt ws s₀).map X.letterOf) ++ (W.map dualL).reverse) =
      (portWordAt ws a₁).map X.letterOf ++
        ((portWordAt ws s₀).map X.letterOf ++ (portWordAt ws a₂).map X.letterOf) := by
    rw [hv, ht]
    simp only [List.map_append]
  have hlv := congrArg List.length hv'
  simp only [List.length_append, List.length_map, List.length_reverse] at hlv hin
  obtain ⟨hw₁, hrest⟩ := List.append_inj hv'.symm (by simp only [List.length_map]; omega)
  obtain ⟨-, hw₂⟩ := List.append_inj hrest (by simp only [List.length_map]; omega)
  generalize hA₁ : (portWordAt ws a₁).map X.letterOf = W₁ at *
  generalize hA₂ : (portWordAt ws a₂).map X.letterOf = W₂ at *
  subst hw₁ hw₂
  -- the inner port and the read gate
  have huC : uC = innerPort nextPort W (List.map X.letterOf (portWordAt ws s₀)) := by
    have e1 := hv.trans hvs
    exact (List.append_cancel_right (List.append_cancel_left e1)).symm
  subst huC
  have heF' : eF = readFold far dualL nextPort gate W (List.map X.letterOf (portWordAt ws s₀)) :=
    eq_of_heq (heF.symm.trans (heq_castTarget_self hv _))
  subst heF'
  -- the reader slots are the slots of the oracle value
  have hgR' : readSlots (castTarget (stripOut_eq far dualL nextPort W (List.map X.letterOf (portWordAt ws s₀))
      (innerPort nextPort W (List.map X.letterOf (portWordAt ws s₀))))
      (gateFold far dualL nextPort gate W (List.map X.letterOf (portWordAt ws s₀)))) = [] := by
    rw [readSlots_castTarget, readSlots_gateFold far dualL nextPort gate hgR]
  have hwF' : Agrees code hrL (readFold far dualL nextPort gate W (List.map X.letterOf (portWordAt ws s₀))) ℓ.2.1
      (readSlots (readFold far dualL nextPort gate W (List.map X.letterOf (portWordAt ws s₀))))
      (selTurns hr ((decoAlg PD D).den (O off))) := by
    have h0 : wordCoords ws X wp (.table l s₀ t) =
        readSlots (readFold far dualL nextPort gate W (List.map X.letterOf (portWordAt ws s₀))) := by
      change wp (.table l s₀ t) = _
      rw [hwpe, readSlots_castTarget]
    rw [← h0]
    exact hwF
  -- the two runs of the oracle value
  have hOl := hQl l s₀ t W (O off) _ hl₀ hXe hSW hfit.1.2
  rw [hden] at hOl hwF'
  rw [List.map_append, TSel.letters_append] at hOl
  have hWj : W.length = PD.len j := by
    have := congrArg List.length hOl
    simp only [TSel.letters, List.length_append, List.length_map, length_decoWordAt, List.length_reverse] at this
    omega
  obtain ⟨hlF, hlD⟩ := List.append_inj hOl (by simp [TSel.letters, hWj])
  -- the output of the read gate
  have hxl : TSel.letters (T.moveSel readers hreaders h (leftLift T.σ (List.map X.letterOf (portWordAt ws s₀)) ρ)
      su) = List.map X.letterOf (portWordAt ws s₀) :=
    (T.letters_moveSel readers hreaders h _ su).trans hsu
  generalize T.moveSel readers hreaders h (leftLift T.σ (List.map X.letterOf (portWordAt ws s₀)) ρ) su = x
    at hxl ⊢
  obtain ⟨Mid, hMl, hZ⟩ := outSelL_readComp_endsL T hreaders sF couponOutL hsF code hr hrL couponLetters ρ _ hgR'
    ℓ.2.1 _ _ hlF hlD hwF' x hxl
  have hZ' : T.outSelL readers hreaders couponOutL ρ (readFold far dualL nextPort gate W
      (List.map X.letterOf (portWordAt ws s₀))) ℓ.2.1 x =
      ((decoWordAt PD j b).map (D.selOf g)).map sF ++ (Mid ++ ((decoWordAt PD j (!b)).map (D.selOf g')).map sF) :=
    hZ
  -- the output of the strip node
  set Z := T.outSelL readers hreaders couponOutL ρ (readFold far dualL nextPort gate W
    (List.map X.letterOf (portWordAt ws s₀))) ℓ.2.1 x with hZdef
  have hout : T.outSelL readers hreaders couponOutL ρ (Expr.comp (readFold far dualL nextPort gate W
      (List.map X.letterOf (portWordAt ws s₀)))
      (Expr.tensor (Expr.id (W.map far)) (Expr.tensor eC (Expr.id (W.map dualL).reverse)))) ℓ x =
      T.moveSel readers hreaders (Expr.top (Expr.tensor eC (Expr.id (S := R₀.signature) (W.map dualL).reverse))
          ℓ.2.2.2.2) (leftLift T.σ (W.map far) (leftLift T.σ (vC ++ (W.map dualL).reverse) ρ))
          (Z.take (W.map far).length) ++
        (T.outSelL readers hreaders couponOutL (leftLift T.σ (W.map dualL).reverse ρ) eC ℓ.2.2.2.2.2.1
          (T.moveSel readers hreaders ℓ.2.2.2.2.2.2 (leftLift T.σ (innerPort nextPort W
            (List.map X.letterOf (portWordAt ws s₀)))
            (leftLift T.σ (W.map dualL).reverse ρ)) ((Z.drop (W.map far).length).take
              (innerPort nextPort W (List.map X.letterOf (portWordAt ws s₀))).length)) ++
          (Z.drop (W.map far).length).drop
            (innerPort nextPort W (List.map X.letterOf (portWordAt ws s₀))).length) := rfl
  have hFl : (((decoWordAt PD j b).map (D.selOf g)).map sF).length = (W.map far).length := by simp [hWj]
  have hZ'' : Z = ((decoWordAt PD j b).map (D.selOf g)).map sF ++
      (Mid ++ ((decoWordAt PD j (!b)).map (D.selOf g')).map sF) := hZ'
  rw [hZ''] at hout
  rw [List.take_left' hFl, List.drop_left' hFl, List.drop_left' hMl] at hout
  rw [hout]
  generalize hCo : T.outSelL readers hreaders couponOutL _ eC ℓ.2.2.2.2.2.1 _ = Co
  have hT₁ : (T.moveSel readers hreaders (Expr.top (Expr.tensor eC (Expr.id (S := R₀.signature)
      (W.map dualL).reverse)) ℓ.2.2.2.2) (leftLift T.σ (W.map far) (leftLift T.σ (vC ++ (W.map dualL).reverse) ρ))
      (((decoWordAt PD j b).map (D.selOf g)).map sF)).length = PD.len j := by
    have := congrArg List.length (T.letters_moveSel readers hreaders (Expr.top (Expr.tensor eC
      (Expr.id (S := R₀.signature) (W.map dualL).reverse)) ℓ.2.2.2.2) (leftLift T.σ (W.map far)
        (leftLift T.σ (vC ++ (W.map dualL).reverse) ρ)) (((decoWordAt PD j b).map (D.selOf g)).map sF))
    simp only [TSel.letters, List.length_map] at this
    rw [this]
    simp
  have hT₃ : (((decoWordAt PD j (!b)).map (D.selOf g')).map sF).length = PD.len j := by simp
  obtain ⟨hfst, hlst⟩ := ends_of_append _ Co _ (PD.len j) hT₁ hT₃
  rw [hfst, hlst]
  refine ⟨?_, ?_⟩
  · -- the far run moved by the top label of the child
    have hcC := hc.2.1.2.1.1
    have htC := topCL_spec code act inProgram outP ws hrL SL hinP houtP htop C hC _ ℓ.2.2.2.2.2.1 _ hcC hyC
    have htT : Expr.top (Expr.tensor eC (Expr.id (S := R₀.signature) (W.map dualL).reverse)) ℓ.2.2.2.2 =
        Expr.top eC ℓ.2.2.2.2.2.1 := by
      change ℓ.2.2.2.2.1 = _
      rw [hc.2.1.2.1.2.2, show Expr.top (Expr.id (S := R₀.signature) (W.map dualL).reverse) ℓ.2.2.2.2.2.2 = 1 from
        hc.2.1.2.1.2.1, hact1, mul_one]
    have hρC : permLift (outP (.identity a₂)) ρ = leftLift T.σ (W.map dualL).reverse ρ := by
      rw [hoi₂]
      rfl
    have hρN : permLift (outP (.comp (.table l s₀ t) (.tensor (.identity a₁) (.tensor C (.identity a₂))))) ρ =
        leftLift T.σ (W.map far) (leftLift T.σ (vC ++ (W.map dualL).reverse) ρ) := by
      rw [hoN, ← leftLift_append]
      rfl
    rw [htT, ← htC, ← hρC, ← hρN, List.map_map]
    exact hmv _ _ j b g
  · rw [List.map_map]
    exact map_decoWordAt_not_reverse PD j b _


/-- **The selections at the two ends of a strip node at the strip values of the typed oracle**
(Lemmas 13.19, 13.25 and 14.37): as `stripSel_of_oracleL`, when the oracle value is the strip value
(`stripVal`) of a node `(j, b)` under `g` and
a second reference under `g'`, the second reference being the genuine dual of the node whenever the node is nonempty and
the value is allowed by the oracle condition (`hQd`). At an empty
node both ends are empty. -/
theorem stripSel_of_oracleLSplit {d : ℕ} (code : R.Perms ↪ Fin d) (hr : ∀ a, R.readerCount a ≤ d)
    (hrL : ∀ a, readers a ≤ d) (ws : WordProgram) (X : CompressedExpansion R₀.signature)
    (wp : CExpr R₀.signature → List ℕ) (O : ℕ → (decoAlg PD D).Sel)
    (Q : CExpr R₀.signature → (decoAlg PD D).Sel → Prop) (inProgram outP : CExpr R₀.signature → H)
    (couponLetters : ∀ ρ k g (tu : TSel readers), tu.letters = R₀.signature.input k →
      (couponOutL ρ k g tu).letters = R₀.signature.output k)
    (far dualL : Fin R₀.letters → Fin R₀.letters)
    (nextPort : Fin R₀.letters → List (Fin R₀.letters) → List (Fin R₀.letters))
    (gate : ∀ (a : Fin R₀.letters) (Q' : List (Fin R₀.letters)),
      Expr R₀.signature Q' ([far a] ++ (nextPort a Q' ++ [dualL a])))
    (stripOf : ℕ → Word → Word → Option (List (Fin R₀.letters))) (stripL : ℕ → Bool)
    (portOK : List (Fin R₀.letters) → List (Fin R₀.letters) → Prop)
    (hport : ∀ a W Q', portOK (a :: W) Q' → portOK W (nextPort a Q') ∧ (nextPort a Q').length = Q'.length)
    (hX : ∀ l us vs e, stripL l = true → X.table l us vs = some e → ∃ W, stripOf l us vs = some W ∧
      ∃ hv : W.map far ++ (innerPort nextPort W (us.map X.letterOf) ++ (W.map dualL).reverse) = vs.map X.letterOf,
        e = castTarget hv (readFold far dualL nextPort gate W (us.map X.letterOf)))
    (hportX : ∀ l us vs e W, stripL l = true → X.table l us vs = some e → stripOf l us vs = some W →
      portOK W (us.map X.letterOf))
    (hwb : ∀ c : CExpr R₀.signature, IsWordNode c → ∀ {E : Σ u v, OExpr R₀.signature u v} {ps : List ℕ},
      CExpr.expandVars X ws c = some (E, ps) → ∀ p ∈ wp c, p < Expr.arity E.2.2)
    (hwp : ∀ l s t e, X.table l (portWordAt ws s) (portWordAt ws t) = some e → wp (.table l s t) = readSlots e)
    (hgR : ∀ a Q', readSlots (gate a Q') = [])
    (hsF : ∀ x, (sF x).2.val = x.2.val)
    (hQl : ∀ l s t W σ e, stripL l = true → X.table l (portWordAt ws s) (portWordAt ws t) = some e →
      stripOf l (portWordAt ws s) (portWordAt ws t) = some W →
      Q (.table l s t) σ → TSel.letters (((decoAlg PD D).den σ).map sF) = W.map far ++ (W.map dualL).reverse)
    (hQd : ∀ l s t σ, stripL l = true → Q (.table l s t) σ → ∀ (j j' : ℕ) (b b' : Bool) (g g' : R.Perms),
      σ = stripVal (PD.len j) j g b j' g' b' → PD.len j ≠ 0 → j' = j ∧ b' = !b)
    (hmv : ∀ (h : R.Perms) (l : H) (j : ℕ) (b : Bool) (g : R.Perms),
      T.moveSel readers hreaders h l ((decoWordAt PD j b).map fun t => sF (D.selOf g t)) =
        (decoWordAt PD j b).map fun t => sF (D.selOf (act ((refL j b)⁻¹ * l) h * g) t))
    (hinP : ∀ (c : CExpr R₀.signature) {E : Σ u v, OExpr R₀.signature u v} {ps : List ℕ},
      CExpr.expandVars X ws c = some (E, ps) → inProgram c = wordPerm T.σ E.1)
    (houtP : ∀ (c : CExpr R₀.signature) {E : Σ u v, OExpr R₀.signature u v} {ps : List ℕ},
      CExpr.expandVars X ws c = some (E, ps) → outP c = wordPerm T.σ E.2.1)
    (htop : ∀ c : CExpr R₀.signature, IsLeafC c → (∀ k, c ≠ .occ k) → ∀ {E : Σ u v, OExpr R₀.signature u v}
      {ps : List ℕ}, CExpr.expandVars X ws c = some (E, ps) → ∀ (ρ : H) (ℓ : Expr.Labels R.Perms readers E.2.2),
        R.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat A act readers ρ E.2.2 ℓ → Expr.top E.2.2 ℓ = 1)
    (hact1 : ∀ t, act t 1 = 1) :
    ∀ (l : ℕ) (s₀ t a₁ a₂ : ℕ × Bool) (C : CExpr R₀.signature), stripL l = true →
      StripWords ws (.comp (.table l s₀ t) (.tensor (.identity a₁) (.tensor C (.identity a₂)))) →
      ∀ {E : Σ u v, OExpr R₀.signature u v} {ps : List ℕ},
      CExpr.expandVars X ws (.comp (.table l s₀ t) (.tensor (.identity a₁) (.tensor C (.identity a₂)))) =
        some (E, ps) →
      ∀ (ρ : H) (ℓ : Expr.Labels R.Perms readers E.2.2) (y : List (Fin d)) (off : ℕ),
      R.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat A act readers ρ E.2.2 ℓ →
      Agrees code hrL E.2.2 ℓ ps y →
      OracleFits wp (decoAlg PD D) O Q (.comp (.table l s₀ t) (.tensor (.identity a₁) (.tensor C (.identity a₂))))
        off →
      Agrees code hrL E.2.2 ℓ (wordCoords ws X wp (.comp (.table l s₀ t) (.tensor (.identity a₁)
        (.tensor C (.identity a₂)))))
        (oracleTurns hr (decoAlg PD D) O (.comp (.table l s₀ t) (.tensor (.identity a₁) (.tensor C (.identity a₂))))
          off) →
      ∀ (h : R.Perms) (su : List (Σ a : Fin R₀.letters, Fin (readers a))), su.map Sigma.fst = E.1 →
      ∀ (j j' : ℕ) (b b' : Bool) (g g' : R.Perms), O off = stripVal (PD.len j) j g b j' g' b' →
      (T.outSelL readers hreaders couponOutL ρ E.2.2 ℓ
          (T.moveSel readers hreaders h (leftLift T.σ E.1 ρ) su)).take (PD.len j) =
        stripFar PD D sF j b
          (act ((refL j b)⁻¹ * permLift (outP (.comp (.table l s₀ t) (.tensor (.identity a₁)
            (.tensor C (.identity a₂))))) ρ)
            (topCL code act inProgram outP C (((y.drop (nVars (S := R₀.signature) (.table l s₀ t))).drop
              (nVars (S := R₀.signature) (.identity a₁))).take (nVars C)) (permLift (outP (.identity a₂)) ρ)) * g) ∧
      ((T.outSelL readers hreaders couponOutL ρ E.2.2 ℓ (T.moveSel readers hreaders h (leftLift T.σ E.1 ρ) su)).drop
        ((T.outSelL readers hreaders couponOutL ρ E.2.2 ℓ
          (T.moveSel readers hreaders h (leftLift T.σ E.1 ρ) su)).length - PD.len j)).reverse =
        stripDual PD D sF j b g' := by
  intro l s₀ t a₁ a₂ C hl₀ hsw E ps hE ρ ℓ y off hc hy hfit hw h su hsu j j' b b' g g' hO
  by_cases hj : PD.len j = 0
  · have hF : ∀ g₀ : R.Perms, stripFar PD D sF j b g₀ = [] := fun g₀ =>
      List.eq_nil_of_length_eq_zero (by simp [stripFar, hj])
    have hD : stripDual PD D sF j b g' = [] := List.eq_nil_of_length_eq_zero (by simp [stripDual, hj])
    rw [hF, hD, hj, List.take_zero, Nat.sub_zero, List.drop_length, List.reverse_nil]
    exact ⟨rfl, rfl⟩
  obtain ⟨hj', hb'⟩ := hQd l s₀ t (O off) hl₀ hfit.1.2 j j' b b' g g' hO hj
  rw [hj', hb'] at hO
  refine stripSel_of_oracleL_den T readers hreaders mat A act couponOutL PD D sF refL code hr hrL ws X wp O Q inProgram outP
    couponLetters far dualL nextPort gate stripOf stripL portOK hport hX hportX hwb hwp hgR hsF hQl hmv hinP houtP htop
    hact1 l s₀ t a₁ a₂ C hl₀ hsw hE ρ ℓ y off hc hy hfit hw h su hsu j b g g' ?_
  rw [hO, stripVal, ite_eq_right hj]
  change (decoWordAt PD j b).map (D.selOf g) ++ [] ++ ((decoWordAt PD j (!b)).map (D.selOf g') ++ []) = _
  simp only [List.append_nil]

end Ends

end SymPlGH.Evaluation.Odd.Record
