module

public import SymPlGH.Even.Direct.Compile.CompileRecipes

/-!
# The compilation of a terminal state

Lemma 14.34 (Section 14): the
compressed expression of a replay state is the elimination of its drawing (`compressWith`), over
the word program of the drawing extended by further nodes (`wordsWith`). Its expansion is a closed
plane expression over the datum (`closedOf`, `compileTerminalWith`) whose value is `Z_prog` at every
terminal state (`expand_compressWith`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record

/-- An appended empty node spells the empty word. -/
theorem word_append_empty (ws : WordProgram) : (ws ++ [WordNode.empty]).word ws.length = [] := by
  unfold WordProgram.word WordProgram.reads
  rw [WordProgram.readsFrom_append]
  simp only [WordProgram.readsFrom]
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by rw [WordProgram.length_readsFrom]; simp)]
  simp [WordProgram.length_readsFrom, WordNode.read]

variable {n : ℕ} {S : CouponSignature n}

/-- The closed expression of an expansion (the identity of the empty word if it is not closed). -/
def closedOf : Option ((Σ u v, OExpr S u v) × List ℕ) → OExpr S [] []
  | some (⟨[],[],e⟩,_) => e
  | _ => SymPlGH.Evaluation.Odd.Record.Expr.id []

section Scaled

variable {dim : Fin n → ℕ} {K : Type} [CommRing K]
  {mat : ∀ k, Matrix (WordIdx dim (S.output k)) (WordIdx dim (S.input k)) K}
  {X : CompressedExpansion S} {e0 : ℕ}

end Scaled

variable {dim : Fin n → ℕ} {K : Type} [Field K] [StarRing K]
  {mat : ∀ k, Matrix (WordIdx dim (S.output k)) (WordIdx dim (S.input k)) K}
  {X : CompressedExpansion S}

/-- The island owners of a drawing: recipes containing a physical coupon (Lemma 14.22). -/
def ReplayTable.IsIslandRecipe (T : ReplayTable K) (ws : WordProgram) (recipe : SymPlGH.Record.Direct.Expr) : Bool :=
  (recipeCoupons ws recipe).any fun c => T.physicalLabel c.1

/-- **The scale of a node in the compiled expression** (for Lemma 14.13): `1`, except at an island owner,
whose compiled form (with `Λ_N` unscaled) is `islandScale` times its tensor. -/
def nodeScale (T : ReplayTable K) (islandScale : WordProgram → SymPlGH.Record.Direct.Expr → K) (ws : WordProgram)
    (v : MacroVertex) : K :=
  match v.1 with
  | .inl _ => 1
  | .inr recipe => if T.IsIslandRecipe ws recipe then islandScale ws recipe else 1

end SymPlGH.Record.Direct
