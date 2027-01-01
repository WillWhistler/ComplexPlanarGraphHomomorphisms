module

public import SymPlGH.Paper.Section14WrapCrossMirrorDrop
public import SymPlGH.Paper.Section14PlusKeyGateEWMap

/-! # Reading the two sides of the crossing of a rotation -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.StepsDiscs.GateValue

open SymPlGH SymPlGH.Record.Direct SymPlGH.Evaluation.Odd.Record SymPlGH.Paper.Section14Record
open PlanarCounting.Statement (ExactFieldPresentation)

variable {L : ExactFieldPresentation} {R : RecordDatum L}
  {n : ℕ} {H : Type} [Group H] {T : LiftedLetters R n H} {S : CouponSignature n}
  (C : GateData T S)


/-- The left side uses either no readers or one period. The right side
therefore reads the same pattern from its beginning. -/
theorem eval_rotShape_layers {wR wL uL vL uR vR : List (Fin n)}
    (eIR : Expr S wR wR) (SL : Expr S uL vL) (SR : Expr S uR vR) (eIL : Expr S wL wL)
    (hIR : Expr.IdOnly eIR) (hIL : Expr.IdOnly eIL)
    (e : uR ++ wL = wR ++ vL)
    (m : ℕ) (ns : ℕ → ℕ) (hl : (readSlots SL).length = 0 ∨ (readSlots SL).length = 4 * m)
    (ℓ : Expr.Labels R.Perms C.readers (Expr.comp (Expr.tensor eIR SL) (castSource e (Expr.tensor SR eIL))))
    (h : LabOne _ ℓ) (hr : CrossLayerReads m ns _ ℓ)
    (hp : wordPerm T.σ uL = wordPerm T.σ vL) (hq : wordPerm T.σ uR = wordPerm T.σ vR) :
    ∃ (ℓL : Expr.Labels R.Perms C.readers SL) (hL : LabOne SL ℓL)
      (ℓR : Expr.Labels R.Perms C.readers SR) (hR : LabOne SR ℓR),
      CrossLayerReads m ns SL ℓL ∧ CrossLayerReads m ns SR ℓR ∧
      eval C _ ℓ h (stackPerm e hp hq) = stackSteps (eval C SR ℓR hR hq) (eval C SL ℓL hL hp) wR wL := by
  have hm : readSlots eIR = [] := ew_readSlots_nil eIR (readLettersOf_of_idOnly eIR hIR)
  obtain ⟨hA, hB⟩ := (layerReads_comp _ _ ℓ).mp hr
  have hℓL := ((layerReads_tensor _ _ _).mp hA).2
  have hC := (layerReads_castSource e _ ℓ.2.2 (castSourceLabInv e _ ℓ.2.2)
    (SymPlGH.Paper.StepsDiscs.castSourceLabInv_heq e _ ℓ.2.2).symm).mp hB
  have hℓR := ((layerReads_tensor _ _ _).mp hC).1
  refine ⟨ℓ.2.1.2.2, h.2.1.2.2, (castSourceLabInv e _ ℓ.2.2).2.1,
    (one_castSource C e _ _ h.2.2).2.1, layerReads_congr (fun i _ => by simp [hm]) hℓL,
    layerReads_congr (fun i _ => ?_) hℓR, ?_⟩
  · simp only [readSlots, hm, List.length_append, List.length_map, List.length_nil, Nat.zero_add]
    rcases hl with hl | hl
    · rw [hl, Nat.add_zero]
    · rw [hl, crossReadsPat_add_period]
  · have h₁ : wordPerm T.σ (wR ++ uL) = wordPerm T.σ (wR ++ vL) := by
      rw [wordPerm_append, wordPerm_append, hp]
    rw [eval_comp C _ _ ℓ h h₁ (h₁.symm.trans (stackPerm e hp hq)), eval_castSource,
      eval_tensor C _ _ _ _ rfl hp, eval_tensor C _ _ _ _ hq rfl, eval_of_idOnly C eIR hIR, eval_of_idOnly C eIL hIL]
    rfl


end SymPlGH.Paper.StepsDiscs.GateValue
