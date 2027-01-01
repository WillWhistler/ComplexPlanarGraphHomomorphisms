module

public import SymPlGH.Evaluation.Odd.Record.Row.RowFold
public import SymPlGH.Evaluation.Odd.Record.Even.EvenWalkWeight

/-!
# The root token of a node reached by a walk lies among the tokens of the root

Lemmas 14.34 and 14.36: a node reached from the root of a walk is a subterm of the root at its first
token (`RowVisitsAt.subAt`), whose tokens lie inside those of the root (`SubAt.bounds`); every expression has a token,
so the token of the root of the node, its last token, is a token of the root (`RowVisitsAt.rootAt_lt`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Record.Direct (CExpr)
open EvenProg (SubAt rootAt)

/-- **Every compressed expression has a token.** -/
theorem cexpr_tokens_length_pos {n : ℕ} {S : CouponSignature n} : ∀ c : CExpr S, 0 < c.tokens.length
  | .comp f g => by
      have := cexpr_tokens_length_pos f
      simp only [CExpr.tokens, List.length_append, List.length_cons]
      omega
  | .tensor f g => by
      have := cexpr_tokens_length_pos f
      simp only [CExpr.tokens, List.length_append, List.length_cons]
      omega
  | .occ _ => by simp [CExpr.tokens]
  | .read _ => by simp [CExpr.tokens]
  | .table _ _ _ => by simp [CExpr.tokens]
  | .identity _ => by simp [CExpr.tokens]
  | .cup _ => by simp [CExpr.tokens]
  | .cap _ => by simp [CExpr.tokens]
  | .select _ => by simp [CExpr.tokens]

section Root

variable {L : ExactFieldPresentation} {R : RecordDatum L} {n : ℕ} {S : CouponSignature n} {H : Type} [Group H]
  {readers : Fin n → ℕ} {d : ℕ} {code : R.Perms ↪ Fin d} {act : H → R.Perms → R.Perms} {inProgram outP : CExpr S → H}
  {ws : SymPlGH.Record.Direct.WordProgram}
  {mv : R.Perms → H → List (Σ a : Fin n, Fin (readers a)) → List (Σ a : Fin n, Fin (readers a))}
  {Z : Type} {AL : Z → LiftSelAlg n readers R.Perms H mv}
  {HoutL : (z : Z) → CExpr S → List (Fin d) → ℕ → H → (AL z).Sel → (AL z).Sel}
  {carries : Fin S.coupons → Bool} {island : CExpr S → Bool}

/-- **The token of the root of a node reached from the root of a walk is a token of the root.** -/
theorem RowVisitsAt.rootAt_lt {v₀ v : RowVisit S H Z (fun z => (AL z).Sel) d} {q : ℕ}
    (h : RowVisitsAt code act inProgram outP ws AL HoutL carries island v₀ v q) :
    rootAt q v.node < v₀.node.tokens.length := by
  obtain ⟨vb, hs⟩ := h.subAt
  have hb := (EvenProg.SubAt.bounds hs).2.1
  have hp := cexpr_tokens_length_pos v.node
  unfold rootAt
  omega

end Root

end SymPlGH.Evaluation.Odd.Record
