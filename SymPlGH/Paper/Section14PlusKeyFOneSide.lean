module

public import SymPlGH.Paper.Section14WrapCrossMirrorDrop

/-! # A side of the rotation crossing at the induced labels -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.StepsDiscs.GateValue

open SymPlGH SymPlGH.Record.Direct SymPlGH.Evaluation.Odd.Record SymPlGH.Paper.Section14Record
open PlanarCounting.Statement (ExactFieldPresentation)

variable {L : ExactFieldPresentation} {R : RecordDatum L}
  {n : ℕ} {H : Type} [Group H] {T : LiftedLetters R n H} {S : CouponSignature n}
  (C : GateData T S)

variable {Y Yd : List (Fin n)} {c₀ c₁ cm cc c'₀ c'₁ : Fin n}
  (rc : OExpr S [] (Y ++ Yd)) (E₁ : OExpr S (Yd ++ [c₀]) ([c₁] ++ Yd)) (rk : OExpr S (Yd ++ Y) [])
  (cA : OExpr S [] [cm, c'₁]) (E₂ : OExpr S (Y ++ [cm]) ([cc] ++ Y)) (kA : OExpr S [c'₀, cc] [])


/-- The two layers of readers of the string lie in the first crossing of the side. -/
theorem layerReads_sideChiGXW_XR {f : ℕ → ℕ}
    (XR : OExpr S (([] ++ ([c₀] ++ Y)) ++ []) (Y ++ [c₁]))
    (XD : OExpr S ([c'₀] ++ (Y ++ [])) ([] ++ (Y ++ [c'₁])))
    (e : ([c'₀] ++ (Y ++ [])) ++ [c₁] = [c'₀] ++ (Y ++ [c₁]))
    (ℓ : Expr.Labels R.Perms C.readers (sideChiGXW XR XD e)) (hr : LayerReads f _ ℓ) :
    LayerReads f XR ℓ.2.1.2.2 := by
  unfold sideChiGXW at ℓ hr
  have hA := ((layerReads_tensor _ _ _).mp ((layerReads_comp _ _ ℓ).mp hr).1).2
  exact layerReads_congr (fun m _ => by simp [readSlots]) hA

/-- One active side contributes one period of the reader pattern. -/
theorem length_readSlots_sideChiGXW_word (m : ℕ) (hrc : (readSlots rc).length = 2 * m)
    (hE₁ : readSlots E₁ = []) (hrk : (readSlots rk).length = 2 * m) (hcA : readSlots cA = [])
    (hE₂ : readSlots E₂ = []) (hkA : readSlots kA = [])
    (e : ([c'₀] ++ (Y ++ [])) ++ [c₁] = [c'₀] ++ (Y ++ [c₁])) :
    (readSlots (sideChiGXW (crossRightXW (crossPinvXW rc E₁ rk))
      (crossDualXW cA (crossLeftXW E₂) kA) e)).length = 4 * m := by
  simp only [sideChiGXW, crossRightXW, crossPinvXW, crossDualXW, crossLeftXW, readSlots, readSlots_castSource,
    List.length_append, List.length_map, hrc, hE₁, hrk, hcA, hE₂, hkA, List.length_nil]
  omega

set_option maxHeartbeats 1600000 in
/-- Read off all six pieces of the crossing of an active side. The two layers read
the numbers of the string in the same order as in a detached branch. -/
theorem exists_eval_sideChiGXW_word (m : ℕ) (ns : ℕ → ℕ) (hrc : (readSlots rc).length = 2 * m)
    (hE₁ : readSlots E₁ = [])
    (e : ([c'₀] ++ (Y ++ [])) ++ [c₁] = [c'₀] ++ (Y ++ [c₁]))
    (ℓ : Expr.Labels R.Perms C.readers
      (sideChiGXW (crossRightXW (crossPinvXW rc E₁ rk)) (crossDualXW cA (crossLeftXW E₂) kA) e))
    (h : LabOne _ ℓ)
    (hP : wordPerm T.σ ([c'₀] ++ (([] ++ ([c₀] ++ Y)) ++ [])) =
      wordPerm T.σ (([] ++ (Y ++ [c'₁])) ++ [c₁]))
    (hr : CrossLayerReads m ns _ ℓ)
    (pc : wordPerm T.σ [] = wordPerm T.σ (Y ++ Yd)) (pe : wordPerm T.σ (Yd ++ [c₀]) = wordPerm T.σ ([c₁] ++ Yd))
    (pk : wordPerm T.σ (Yd ++ Y) = wordPerm T.σ []) (pcA : wordPerm T.σ [] = wordPerm T.σ [cm, c'₁])
    (pE₂ : wordPerm T.σ (Y ++ [cm]) = wordPerm T.σ ([cc] ++ Y))
    (pkA : wordPerm T.σ [c'₀, cc] = wordPerm T.σ []) :
    ∃ (ℓrc : Expr.Labels R.Perms C.readers rc) (hlrc : LabOne rc ℓrc)
      (ℓE₁ : Expr.Labels R.Perms C.readers E₁) (hlE₁ : LabOne E₁ ℓE₁)
      (ℓrk : Expr.Labels R.Perms C.readers rk) (hlrk : LabOne rk ℓrk)
      (ℓcA : Expr.Labels R.Perms C.readers cA) (hlcA : LabOne cA ℓcA)
      (ℓE₂ : Expr.Labels R.Perms C.readers E₂) (hlE₂ : LabOne E₂ ℓE₂)
      (ℓkA : Expr.Labels R.Perms C.readers kA) (hlkA : LabOne kA ℓkA),
      LayerReads (crossReadsPat m ns) rc ℓrc ∧ LayerReads (fun i => crossReadsPat m ns (i + 2 * m)) rk ℓrk ∧
      eval C _ ℓ h hP = stackSteps
        (dualCross Y [c'₀] [c'₁] (eval C cA ℓcA hlcA pcA) (eval C E₂ ℓE₂ hlE₂ pE₂) (eval C kA ℓkA hlkA pkA))
        (pinv Y c₀ c₁ (eval C rc ℓrc hlrc pc) (eval C E₁ ℓE₁ hlE₁ pe) (eval C rk ℓrk hlrk pk)) [c'₀] [c₁] := by
  have hXR := layerReads_sideChiGXW_XR C _ _ e ℓ hr
  obtain ⟨hR1, hR2⟩ := layerReads_crossRightXW_pinv C rc E₁ rk _ hXR
  have e₀ := eval_sideChiGXW C _ _ e ℓ h (crossRightPerm (pinvPerm pc pe pk)) (dualCrossPerm pcA pE₂ pkA)
  rw [eval_crossRightXW C _ _ _ (pinvPerm pc pe pk), eval_crossPinvXW C rc E₁ rk _ _ pc pe pk] at e₀
  rw [eval_crossDualXW C cA (crossLeftXW E₂) kA _ _ pcA pE₂ pkA] at e₀
  rw [eval_crossLeftXW C E₂ _ _ pE₂] at e₀
  exact ⟨_, _, _, _, _, _, _, _, _, _, _, _, hR1,
    layerReads_congr (fun i _ => by rw [hrc, hE₁]; rfl) hR2, e₀⟩


end SymPlGH.Paper.StepsDiscs.GateValue
