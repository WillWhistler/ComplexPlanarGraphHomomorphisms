module

public import SymPlGH.Paper.Section14WrapCrossReadNest
public import SymPlGH.Paper.Section14PlusKeyGateNestLayer

/-! # Reading a cap at the two middle slots and at the remaining slots -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.StepsDiscs.GateValue
open SymPlGH SymPlGH.Record.Direct SymPlGH.Evaluation.Odd.Record SymPlGH.Paper.Section14Record
open SymPlGH.NativeOwner
open PlanarCounting.Statement (ExactFieldPresentation)

variable {L : ExactFieldPresentation} {R : RecordDatum L} {n : ℕ} {H : Type} [Group H]
  {T : LiftedLetters R n H} {S : CouponSignature n} (C : GateData T S)
  (lo : Letter → Fin n) (lc : ∀ a : Letter, OExpr S [lo (dualLetter a),lo a] [])

theorem nReads_wordCap (hlc : ∀ a, nReads (lc a) = 0) : ∀ w : Word, nReads (wordCap lo lc w) = 0
  | [] => rfl
  | a :: w => by
      change nReads (castSource _ _) = 0
      rw [nReads_castSource]
      simp only [nReads,nReads_castSource,hlc,nReads_wordCap hlc w,Nat.add_zero]

/-- On a reader layer only the labels at the occupied slots matter. -/
theorem eval_readsOn_slots (U : List (Fin n)) (F G : ℕ → ∀ b, Fin (C.readers b))
    (h : ∀ k < U.length, F k = G k) :
    eval C (readsOn (S := S) U) (labF C F _) (labOne_labF C F _) rfl =
    eval C (readsOn (S := S) U) (labF C G _) (labOne_labF C G _) rfl := by
  induction U generalizing F G with
  | nil => rfl
  | cons a U ih =>
    rw [eval_readsOn_cons,eval_readsOn_cons]
    have h₀ : F 0 = G 0 := h 0 (by simp)
    have h₁ := ih (fun k => F (k+1)) (fun k => G (k+1)) (fun k hk => h _ (by simpa))
    rw [h₁]
    have hs : labF C F (Expr.read (S := S) a) = labF C G (Expr.read (S := S) a) := by
      simp only [labF, h₀]
    exact congrArg (fun z => z ⊠ₗ _) (eval_congr C rfl rfl HEq.rfl (heq_of_eq hs))

set_option maxHeartbeats 1200000 in
/-- The first cap acts in the middle, leaving the two outside words for the remaining cap. -/
theorem eval_wordCap_cons (hlc : ∀ a, nReads (lc a) = 0) (F : ℕ → ∀ b, Fin (C.readers b)) (a : Letter) (w : Word)
    (hp : wordPerm T.σ ((WordNode.dualWord (a :: w) ++ (a :: w)).map lo) = wordPerm T.σ [])
    (hpa : wordPerm T.σ [lo (dualLetter a),lo a] = wordPerm T.σ [])
    (hpw : wordPerm T.σ ((WordNode.dualWord w ++ w).map lo) = wordPerm T.σ []) :
    eval C (wordCap lo lc (a :: w)) (labF C F _) (labOne_labF C F _) hp =
      ids C ((WordNode.dualWord w).map lo) ⊠ₗ eval C (lc a) (labF C F _) (labOne_labF C F _) hpa ⊠ₗ
        ids C (w.map lo) ≫ₗ eval C (wordCap lo lc w) (labF C F _) (labOne_labF C F _) hpw := by
  have hp' := (congrArg (wordPerm T.σ) (wordCap_eq lo a w)).trans hp
  have hw' := (congrArg (wordPerm T.σ) (wordCap_mid lo w)).symm.trans hpw
  have hq := hp'.trans hw'.symm
  have hl : wordPerm T.σ ((WordNode.dualWord w).map lo ++ [lo (dualLetter a),lo a]) =
      wordPerm T.σ ((WordNode.dualWord w).map lo ++ []) := by
    rw [wordPerm_append,wordPerm_append,hpa]
  rw [wordCap,eval_castSource_labF _ _ F hp hp',
    eval_comp_labF _ _ F hq hw',
    eval_castSource_labF _ _ _ hw' hpw,
    eval_labF_noReads _ (nReads_wordCap lo lc hlc w) _ F,
    eval_tensor_labF _ _ _ hl rfl hq,
    eval_tensor_labF _ _ _ rfl hpa hl,
    eval_id,eval_id,tensor_assoc]
  rfl

theorem eval_wordCap_single (hlc : ∀ a, nReads (lc a) = 0) (F : ℕ → ∀ b, Fin (C.readers b)) (a : Letter)
    (hp : wordPerm T.σ ((WordNode.dualWord [a] ++ [a]).map lo) = wordPerm T.σ []) :
    eval C (wordCap lo lc [a]) (labF C F _) (labOne_labF C F _) hp =
      eval C (lc a) (labF C F _) (labOne_labF C F _) hp := by
  rw [eval_wordCap_cons C lo lc hlc F a [] hp hp rfl]
  change ids C [] ⊠ₗ eval C (lc a) (labF C F _) (labOne_labF C F _) hp ⊠ₗ ids C [] ≫ₗ
    eval C (.id []) (labF C F _) (labOne_labF C F _) rfl = _
  rw [eval_id,ids_nil_tensor,tensor_ids_nil]
  exact comp_ids (eval C (lc a) (labF C F _) (labOne_labF C F _) hp)

theorem eval_readCap_layers (hlc : ∀ a, nReads (lc a) = 0) (F : ℕ → ∀ b, Fin (C.readers b)) (w : Word)
    (hp : wordPerm T.σ ((WordNode.dualWord w ++ w).map lo) = wordPerm T.σ []) :
    eval C (readCap lo lc w) (labF C F _) (labOne_labF C F _) hp =
      eval C (readsOn (S := S) ((WordNode.dualWord w ++ w).map lo)) (labF C F _) (labOne_labF C F _) rfl ≫ₗ
        eval C (wordCap lo lc w) (labF C F _) (labOne_labF C F _) hp := by
  rw [readCap,eval_comp_labF _ _ F rfl hp,eval_labF_noReads _ (nReads_wordCap lo lc hlc w) _ F]

/-- The middle slots in the full layer are the slots of the first cap.
Removing these slots does not change the labels on the other two words. -/
theorem eval_readsOn_cap_split (L₀ I R₀ : List (Fin n)) (F Fa Fw : ℕ → ∀ b, Fin (C.readers b))
    (hL : ∀ k < L₀.length, F k = Fw k)
    (hI : ∀ k < I.length, F (k + L₀.length) = Fa k)
    (hR : ∀ k < R₀.length, F (k + I.length + L₀.length) = Fw (k + L₀.length)) :
    eval C (readsOn (S := S) (L₀ ++ (I ++ R₀))) (labF C F _) (labOne_labF C F _) rfl =
    eval C (readsOn (S := S) L₀) (labF C Fw _) (labOne_labF C Fw _) rfl ⊠ₗ
      eval C (readsOn (S := S) I) (labF C Fa _) (labOne_labF C Fa _) rfl ⊠ₗ
      eval C (readsOn (S := S) R₀) (labF C (fun k => Fw (k + L₀.length)) _) (labOne_labF C _ _) rfl := by
  rw [eval_readsOn_append,eval_readsOn_append,
    eval_readsOn_slots C L₀ F Fw hL,
    eval_readsOn_slots C I (fun k => F (k + L₀.length)) Fa hI,
    eval_readsOn_slots C R₀ (fun k => F (k + I.length + L₀.length)) (fun k => Fw (k + L₀.length)) hR]

set_option maxHeartbeats 1200000 in
/-- The two middle slots of the input close first. The shifted tail closes last. -/
theorem eval_readCap_cons (hlc : ∀ a, nReads (lc a) = 0) (F : ℕ → ∀ b, Fin (C.readers b)) (a : Letter) (w : Word)
    (hp : wordPerm T.σ ((WordNode.dualWord (a :: w) ++ (a :: w)).map lo) = wordPerm T.σ [])
    (hpa : wordPerm T.σ ((WordNode.dualWord [a] ++ [a]).map lo) = wordPerm T.σ [])
    (hpw : wordPerm T.σ ((WordNode.dualWord w ++ w).map lo) = wordPerm T.σ [])
    (Fa Fw : ℕ → ∀ b, Fin (C.readers b))
    (hL : ∀ k < w.length, F k = Fw k)
    (hI : ∀ k < 2, F (k + w.length) = Fa k)
    (hR : ∀ k < w.length, F (k + 2 + w.length) = Fw (k + w.length)) :
    eval C (readCap lo lc (a :: w)) (labF C F _) (labOne_labF C F _) hp =
      ids C ((WordNode.dualWord w).map lo) ⊠ₗ
        eval C (readCap lo lc [a]) (labF C Fa _) (labOne_labF C Fa _) hpa ⊠ₗ
        ids C (w.map lo) ≫ₗ eval C (readCap lo lc w) (labF C Fw _) (labOne_labF C Fw _) hpw := by
  let l := (WordNode.dualWord w).map lo
  let r := w.map lo
  let i := (WordNode.dualWord [a] ++ [a]).map lo
  have hi : i.length = 2 := rfl
  have hl : l.length = w.length := by simp only [l,List.length_map,SymPlGH.Record.Direct.length_dualWord]
  have hr : r.length = w.length := List.length_map _
  have hfull : (WordNode.dualWord (a :: w) ++ (a :: w)).map lo = l ++ (i ++ r) := by
    rw [← wordCap_eq lo a w,List.append_assoc]
    rfl
  have hrest : (WordNode.dualWord w ++ w).map lo = l ++ r := List.map_append
  have hsplit := eval_readsOn_cap_split C l i r F Fa Fw
    (by rw [hl]; exact hL) (by rw [hl,hi]; exact hI) (by rw [hl,hi,hr]; exact hR)
  erw [eval_readCap_layers C lo lc hlc F,
    eval_readCap_layers C lo lc hlc Fa, eval_readCap_layers C lo lc hlc Fw,
    eval_wordCap_cons C lo lc hlc F a w hp hpa hpw,
    eval_wordCap_single C lo lc hlc Fa a hpa,
    eval_labF_noReads (lc a) (hlc a) F Fa,
    eval_labF_noReads _ (nReads_wordCap lo lc hlc w) F Fw]
  have hfull' := eval_labF_congr (C := C) hfull hfull
    (e := readsOn (S := S) _) (e' := readsOn (S := S) _) (by rw [hfull]) F rfl rfl
  have hrest' := eval_labF_congr (C := C) hrest hrest
    (e := readsOn (S := S) _) (e' := readsOn (S := S) _) (by rw [hrest]) Fw rfl rfl
  erw [hfull',hsplit,hrest',eval_readsOn_append]
  exact cap_layer (eval C (lc a) (labF C Fa _) (labOne_labF C Fa _) hpa)
    (eval C (wordCap lo lc w) (labF C Fw _) (labOne_labF C Fw _) hpw)
    (eval C (readsOn l) (labF C Fw _) (labOne_labF C Fw _) rfl)
    (eval C (readsOn i) (labF C Fa _) (labOne_labF C Fa _) rfl)
    (eval C (readsOn r) (labF C (fun k => Fw (k + l.length)) _) (labOne_labF C _ _) rfl)
    rfl hrest rfl


end SymPlGH.Paper.StepsDiscs.GateValue
