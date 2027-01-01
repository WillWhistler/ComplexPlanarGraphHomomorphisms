module

public import SymPlGH.Paper.Section14PlusDiscFamilyROffFrame
public import SymPlGH.Paper.Section14PlusKeyFacts

/-! ## The front permutation and the offsets at retained positions (Lemma 14.36) -/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section14Record

open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Paper.Section14Composite SymPlGH.Record.Direct
  SymPlGH.NativeOwner SymPlGH.Paper.Decorations SymPlGH.Evaluation.Odd.Record
open SymPlGH.Record.Direct.CompileProg (NB BB PB)

variable {W A H : Type} [Group H] (K : Kinds W A) {n : ℕ} (σ : Fin n → H) (idx : W → Fin n)

def rOffPath (t : Term W A) (p : List Step) : H :=
  pathOffset (termStepLift K σ idx t) p

def rOffWord (w : List W) : H := wordPerm σ (w.map idx)

def rOffDual (w : List W) : H := rOffWord σ idx (dualStr K w)

theorem rOffWord_append (v w : List W) :
    rOffWord σ idx (v ++ w) = rOffWord σ idx w * rOffWord σ idx v := by
  rw [rOffWord, List.map_append, wordPerm_append]
  rfl

theorem rOffPath_nil (t : Term W A) : rOffPath K σ idx t [] = 1 := pathOffset_nil _

theorem rOffPath_compL (f g : Term W A) (p : List Step) :
    rOffPath K σ idx (.comp f g) (.compL :: p) = rOffPath K σ idx f p := by
  rw [rOffPath, pathOffset_termStepLift_cons _ _ _ (t₁ := f) (by simp [Term.sub]),
    termStepLift_single_ne_tens_l _ _ _ _ (by decide), mul_one]
  rfl

theorem rOffPath_compR (f g : Term W A) (p : List Step) :
    rOffPath K σ idx (.comp f g) (.compR :: p) = rOffPath K σ idx g p := by
  rw [rOffPath, pathOffset_termStepLift_cons _ _ _ (t₁ := g) (by simp [Term.sub]),
    termStepLift_single_ne_tens_l _ _ _ _ (by decide), mul_one]
  rfl

theorem rOffPath_tensorR (f g : Term W A) (p : List Step) :
    rOffPath K σ idx (.tensor f g) (.tens_r :: p) = rOffPath K σ idx g p := by
  rw [rOffPath, pathOffset_termStepLift_cons _ _ _ (t₁ := g) (by simp [Term.sub]),
    termStepLift_single_ne_tens_l _ _ _ _ (by decide), mul_one]
  rfl

theorem rOffPath_tensorL (f g : Term W A) (p : List Step) :
    rOffPath K σ idx (.tensor f g) (.tens_l :: p) = rOffPath K σ idx f p * (rOffWord σ idx (g.tgt K))⁻¹ := by
  rw [rOffPath, pathOffset_termStepLift_cons _ _ _ (t₁ := f) (by simp [Term.sub])]
  simp [rOffPath, termStepLift, Term.sub, rOffWord]

end SymPlGH.Paper.Section14Record
