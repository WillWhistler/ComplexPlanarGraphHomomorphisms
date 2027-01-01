module

public import SymPlGH.Paper.Section14PlusIdle
public import SymPlGH.Paper.Section14DiscRestrict
public import SymPlGH.Paper.Section14PlusDiscC1Arr

/-! The precise expression of an identity in a flattened composite term. -/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.Evaluation.Odd.Record
  SymPlGH.Even.Record SymPlGH.NativeOwner SymPlGH.Paper.Section14Composite
open LiftedLetters

variable {n : ℕ} (S : CouponSignature n)

/-- The last leaf of the list contributes a single identity with no trailing empty identity. -/
def leafIdent : (w : List (Fin n)) → Expr S w w
  | [] => .id []
  | [a] => .id [a]
  | a :: b :: w => .tensor (.id [a]) (leafIdent (b :: w))

theorem leafIdent_reduction {G : Type} [One G] {r : Fin n → ℕ} :
    ∀ (w : List (Fin n)) (μ : Expr.Labels G r (leafIdent S w)), IdleReduction (leafIdent S w) (.id w) μ 1
  | [], _ => .wire
  | [_], _ => .wire
  | _ :: b :: w, μ => .join .wire (leafIdent_reduction (b :: w) μ.2.2)

variable {P : PlusData} (Cat : PlusCatalogue P) (ws : WordProgram)

/-- The listed identity expands to the actual product of identities, with no variables. -/
theorem expandVars_flatten_ident :
    ∀ (w : Word), Cat.Listed w →
      CExpr.expandVars P.X (Cat.plusProgram ws) (flatten Cat ws (.ident w)) =
        some (⟨w.map P.X.letterOf, w.map P.X.letterOf, leafIdent P.R.signature (w.map P.X.letterOf)⟩, [])
  | [], _ => expandVars_identity_port Cat ws (Cat.emptyAddr ws, false) (v := []) (by simp [portWordAt, Cat.word_emptyAddr ws])
  | [a], hw => expandVars_identity_port Cat ws (Cat.leafAddr ws a, false) (v := [a])
      (by simp [portWordAt, Cat.word_leafAddr ws a (hw a (by simp))])
  | a :: b :: w, hw => by
    have ih := expandVars_flatten_ident (b :: w) (fun x h => hw x (List.mem_cons_of_mem _ h))
    change CExpr.expandVars P.X (Cat.plusProgram ws)
      (.tensor (.identity (Cat.leafAddr ws a, false)) (flatten Cat ws (.ident (b :: w)))) = _
    have hf := expandVars_identity_port Cat ws (Cat.leafAddr ws a, false) (v := [a])
      (by simp [portWordAt, Cat.word_leafAddr ws a (hw a (by simp))])
    rw [CExpr.expandVars, ih, hf]
    rfl

end SymPlGH.Paper.Section14Record
