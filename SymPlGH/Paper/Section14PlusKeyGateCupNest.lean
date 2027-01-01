module

public import SymPlGH.Paper.Section14PlusKeyGateCapNest

/-! # Reading a cup at the two outside slots and at the remaining slots -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.StepsDiscs.GateValue
open SymPlGH SymPlGH.Record.Direct SymPlGH.Evaluation.Odd.Record SymPlGH.Paper.Section14Record
open SymPlGH.NativeOwner
open PlanarCounting.Statement (ExactFieldPresentation)

variable {L : ExactFieldPresentation} {R : RecordDatum L} {n : ℕ} {H : Type} [Group H]
  {T : LiftedLetters R n H} {S : CouponSignature n} (C : GateData T S)
  (lo : Letter → Fin n) (lc : ∀ a : Letter, OExpr S [] [lo a,lo (dualLetter a)])

theorem eval_wordCup_single (hlc : ∀ a, nReads (lc a) = 0) (F : ℕ → ∀ b, Fin (C.readers b)) (a : Letter)
    (hp : wordPerm T.σ [] = wordPerm T.σ (([a] ++ WordNode.dualWord [a]).map lo)) :
    eval C (wordCup lo lc [a]) (labF C F _) (labOne_labF C F _) hp =
      eval C (lc a) (labF C F _) (labOne_labF C F _) hp := by
  rw [eval_wordCup_cons C lo lc hlc F a [] hp hp rfl]
  change eval C (lc a) (labF C F _) (labOne_labF C F _) hp ≫ₗ
    (ids C [lo a] ⊠ₗ eval C (.id []) (labF C F _) (labOne_labF C F _) rfl) ⊠ₗ
      ids C [lo (dualLetter a)] = _
  erw [eval_id,tensor_ids_nil,ids_tensor_ids]
  exact comp_ids (eval C (lc a) (labF C F _) (labOne_labF C F _) hp)

theorem eval_readCup_layers (hlc : ∀ a, nReads (lc a) = 0) (F : ℕ → ∀ b, Fin (C.readers b)) (w : Word)
    (hp : wordPerm T.σ [] = wordPerm T.σ ((w ++ WordNode.dualWord w).map lo)) :
    eval C (readCup lo lc w) (labF C F _) (labOne_labF C F _) hp =
      eval C (wordCup lo lc w) (labF C F _) (labOne_labF C F _) hp ≫ₗ
        eval C (readsOn (S := S) ((w ++ WordNode.dualWord w).map lo)) (labF C F _) (labOne_labF C F _) rfl := by
  rw [readCup,eval_comp_labF _ _ F hp rfl,nReads_wordCup lo lc hlc w]
  rfl

theorem eval_readsOn_cup_split (L₀ I R₀ : List (Fin n)) (F Fa Fw : ℕ → ∀ b, Fin (C.readers b))
    (hL : ∀ k < L₀.length, F k = Fa k)
    (hI : ∀ k < I.length, F (k + L₀.length) = Fw k)
    (hR : ∀ k < R₀.length, F (k + I.length + L₀.length) = Fa (k + L₀.length)) :
    eval C (readsOn (S := S) (L₀ ++ (I ++ R₀))) (labF C F _) (labOne_labF C F _) rfl =
    eval C (readsOn (S := S) L₀) (labF C Fa _) (labOne_labF C Fa _) rfl ⊠ₗ
      eval C (readsOn (S := S) I) (labF C Fw _) (labOne_labF C Fw _) rfl ⊠ₗ
      eval C (readsOn (S := S) R₀) (labF C (fun k => Fa (k + L₀.length)) _) (labOne_labF C _ _) rfl :=
  eval_readsOn_cap_split C L₀ I R₀ F Fw Fa hL hI hR

set_option maxHeartbeats 350000 in
/-- The two outside slots of the cup belong to the first letter. -/
theorem eval_readCup_cons_slots (hlc : ∀ a, nReads (lc a) = 0) (F : ℕ → ∀ b, Fin (C.readers b)) (a : Letter) (w : Word)
    (hp : wordPerm T.σ [] = wordPerm T.σ (((a :: w) ++ WordNode.dualWord (a :: w)).map lo))
    (hpa : wordPerm T.σ [] = wordPerm T.σ (([a] ++ WordNode.dualWord [a]).map lo))
    (hpw : wordPerm T.σ [] = wordPerm T.σ ((w ++ WordNode.dualWord w).map lo))
    (Fa Fw : ℕ → ∀ b, Fin (C.readers b))
    (hL : F 0 = Fa 0)
    (hI : ∀ k < 2 * w.length, F (k + 1) = Fw k)
    (hR : F (2 * w.length + 1) = Fa 1) :
    eval C (readCup lo lc (a :: w)) (labF C F _) (labOne_labF C F _) hp =
      eval C (readCup lo lc [a]) (labF C Fa _) (labOne_labF C Fa _) hpa ≫ₗ
        ids C [lo a] ⊠ₗ eval C (readCup lo lc w) (labF C Fw _) (labOne_labF C Fw _) hpw ⊠ₗ
          ids C [lo (dualLetter a)] := by
  let l := [lo a]
  let r := [lo (dualLetter a)]
  let i := (w ++ WordNode.dualWord w).map lo
  have hi : i.length = 2 * w.length := by
    simp only [i,List.length_map,List.length_append,SymPlGH.Record.Direct.length_dualWord]; omega
  have hfull : ((a :: w) ++ WordNode.dualWord (a :: w)).map lo = l ++ (i ++ r) := by
    rw [← wordCup_eq lo a w,List.append_assoc]
  have hrest : ([a] ++ WordNode.dualWord [a]).map lo = l ++ r := rfl
  have hsplit := eval_readsOn_cup_split C l i r F Fa Fw
    (by simpa [l]) (by rw [hi]; exact hI) (by simpa [l,r,hi])
  have hfull' := eval_labF_congr (C := C) hfull hfull
    (e := readsOn (S := S) _) (e' := readsOn (S := S) _) (by rw [hfull]) F rfl rfl
  have hrest' := eval_labF_congr (C := C) hrest hrest
    (e := readsOn (S := S) _) (e' := readsOn (S := S) _) (by rw [hrest]) Fa rfl rfl
  have hR₁ := hfull'.trans hsplit
  have hR₂ := hrest'.trans (eval_readsOn_append (C := C) Fa l r)
  have hT := eval_labF_noReads (C := C) (lc a) (hlc a) F Fa hpa
  have hT' := eval_labF_noReads (C := C) _ (nReads_wordCup lo lc hlc w) F Fw hpw
  have hW := (eval_wordCup_cons C lo lc hlc F a w hp hpa hpw).trans
    (congrArg₂ GateValue.comp hT ((tensor_assoc _ _ _).trans
      (congrArg (fun z => ids C l ⊠ₗ z ⊠ₗ ids C r) hT')))
  have hc := cup_layer (eval C (lc a) (labF C Fa _) (labOne_labF C Fa _) hpa)
    (eval C (wordCup lo lc w) (labF C Fw _) (labOne_labF C Fw _) hpw)
    (eval C (readsOn l) (labF C Fa _) (labOne_labF C Fa _) rfl)
    (eval C (readsOn i) (labF C Fw _) (labOne_labF C Fw _) rfl)
    (eval C (readsOn r) (labF C (fun k => Fa (k + l.length)) _) (labOne_labF C _ _) rfl)
    rfl rfl rfl
  have ha := (eval_readCup_layers C lo lc hlc Fa [a] hpa).trans
    (congrArg₂ GateValue.comp (eval_wordCup_single C lo lc hlc Fa a hpa) hR₂)
  have hw := eval_readCup_layers C lo lc hlc Fw w hpw
  exact (eval_readCup_layers C lo lc hlc F (a :: w) hp).trans
    ((congrArg₂ GateValue.comp hW hR₁).trans (hc.trans
      (congrArg₂ GateValue.comp ha (congrArg (fun z => ids C l ⊠ₗ z ⊠ₗ ids C r) hw)).symm))

theorem eval_readCup_cons_outer (hlc : ∀ a, nReads (lc a) = 0) (F : ℕ → ∀ b, Fin (C.readers b)) (a : Letter) (w : Word)
    (hp : wordPerm T.σ [] = wordPerm T.σ (((a :: w) ++ WordNode.dualWord (a :: w)).map lo))
    (hpa : wordPerm T.σ [] = wordPerm T.σ (([a] ++ WordNode.dualWord [a]).map lo))
    (hpw : wordPerm T.σ [] = wordPerm T.σ ((w ++ WordNode.dualWord w).map lo)) :
    eval C (readCup lo lc (a :: w)) (labF C F _) (labOne_labF C F _) hp =
      eval C (readCup lo lc [a]) (labF C (fun k => if k = 0 then F 0 else F (2 * w.length + 1)) _)
          (labOne_labF C _ _) hpa ≫ₗ
        (ids C [lo a] ⊠ₗ (eval C (readCup lo lc w) (labF C (fun k => F (k + 1)) _) (labOne_labF C _ _) hpw ⊠ₗ
          ids C [lo (dualLetter a)])) :=
  eval_readCup_cons_slots C lo lc hlc F a w hp hpa hpw _ _ rfl (fun _ _ => rfl) rfl


end SymPlGH.Paper.StepsDiscs.GateValue
