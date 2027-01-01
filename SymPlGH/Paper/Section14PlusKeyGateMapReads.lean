module

public import SymPlGH.Even.Direct.CExprMapSig
public import SymPlGH.Paper.Section14PlusWrapCrossDropKind
public import SymPlGH.Paper.Section14PlusKeyGateEval

/-!
# Reader layers after dropping a kind and mapping coupons

The last empty identity of a reader layer is retained when replacing all
its readers. At the lifts the result acts as the identity of the whole word.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH.Evaluation.Odd.Record SymPlGH.Paper.StepsDiscs

variable {n : ℕ} {S S' : CouponSignature n}

/-- The syntax of the reader layer with every read replaced by an identity. -/
def idsLike : (w : List (Fin n)) → Expr S w w
  | [] => .id []
  | a :: w => .tensor (.id [a]) (idsLike w)

theorem readDropK_readsOn_false (P : Fin n → Bool) : ∀ w : List (Fin n),
    (∀ a ∈ w, P a = false) → readDropK P (readsOn (S := S) w) = readsOn w
  | [], _ => rfl
  | a :: w, h => by
    change Expr.tensor (readOrId (P a) a) (readDropK P (readsOn (S := S) w)) = _
    rw [h a List.mem_cons_self, readDropK_readsOn_false P w (fun b hb => h b (List.mem_cons_of_mem _ hb))]
    rfl

theorem readDropK_readsOn_true (P : Fin n → Bool) : ∀ w : List (Fin n),
    (∀ a ∈ w, P a = true) → readDropK P (readsOn (S := S) w) = idsLike w
  | [], _ => rfl
  | a :: w, h => by
    change Expr.tensor (readOrId (P a) a) (readDropK P (readsOn (S := S) w)) = _
    rw [h a List.mem_cons_self, readDropK_readsOn_true P w (fun b hb => h b (List.mem_cons_of_mem _ hb))]
    rfl

variable (f : Fin S.coupons → Fin S'.coupons)
  (hin : ∀ k, S'.input (f k) = S.input k) (hout : ∀ k, S'.output (f k) = S.output k)

theorem mapSig_idsLike : ∀ w : List (Fin n), Expr.mapSig f hin hout (idsLike w) = idsLike w
  | [] => rfl
  | a :: w => by
    change Expr.tensor (.id [a]) (Expr.mapSig f hin hout (idsLike w)) = _
    rw [mapSig_idsLike w]
    rfl

theorem mapSig_readDropK_readsOn_false (P : Fin n → Bool) (w : List (Fin n)) (h : ∀ a ∈ w, P a = false) :
    Expr.mapSig f hin hout (readDropK P (readsOn w)) = readsOn w := by
  rw [readDropK_readsOn_false P w h, mapSig_readsOn]

theorem mapSig_readDropK_readsOn_true (P : Fin n → Bool) (w : List (Fin n)) (h : ∀ a ∈ w, P a = true) :
    Expr.mapSig f hin hout (readDropK P (readsOn w)) = idsLike w := by
  rw [readDropK_readsOn_true P w h, mapSig_idsLike]

end SymPlGH.Paper.Section14Record

namespace SymPlGH.Paper.StepsDiscs.GateValue
open SymPlGH.Record.Direct SymPlGH.Evaluation.Odd.Record SymPlGH.Paper.Section14Record
open PlanarCounting.Statement (ExactFieldPresentation)

variable {L : ExactFieldPresentation} {R : RecordDatum L}
  {n : ℕ} {H : Type} [Group H] {T : LiftedLetters R n H} {S S₀ : CouponSignature n}
  (C : GateData T S)

theorem eval_idsLike : ∀ (w : List (Fin n))
    (ℓ : Expr.Labels R.Perms C.readers (idsLike (S := S) w)) (h : LabOne _ ℓ),
    eval C (idsLike w) ℓ h rfl = ids C w
  | [], ℓ, h => eval_id C _ ℓ h
  | a :: w, ℓ, h => by
    have he := eval_tensor C (.id [a]) (idsLike w) ℓ h rfl rfl
    rw [eval_id, eval_idsLike w, ids_tensor_ids] at he
    exact he

theorem eval_readDropK_readsOn (P : Fin n → Bool) (w : List (Fin n)) (hp : ∀ a ∈ w, P a = true) :
    ∀ (ℓ : Expr.Labels R.Perms C.readers (readDropK P (readsOn (S := S) w))) (h : LabOne _ ℓ),
      eval C _ ℓ h rfl = ids C w := by
  rw [readDropK_readsOn_true P w hp]
  exact eval_idsLike C w

theorem eval_mapSig_readDropK_readsOn (f : Fin S₀.coupons → Fin S.coupons)
    (hin : ∀ k, S.input (f k) = S₀.input k) (hout : ∀ k, S.output (f k) = S₀.output k)
    (P : Fin n → Bool) (w : List (Fin n)) (hp : ∀ a ∈ w, P a = true) :
    ∀ (ℓ : Expr.Labels R.Perms C.readers (Expr.mapSig f hin hout (readDropK P (readsOn w)))) (h : LabOne _ ℓ),
      eval C _ ℓ h rfl = ids C w := by
  rw [mapSig_readDropK_readsOn_true f hin hout P w hp]
  exact eval_idsLike C w


end SymPlGH.Paper.StepsDiscs.GateValue
