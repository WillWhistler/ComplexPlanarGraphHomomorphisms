module

public import SymPlGH.Evaluation.Ordinary.Record.PhysWords
public import SymPlGH.Evaluation.Ordinary.Record.Compiler.CompilerLayers
public import SymPlGH.Evaluation.Ordinary.Record.Compiler.CompilerValue
public import Mathlib.Tactic.DeriveFintype

/-!
# The tables of single lines

See Section 17. For the code-natural
presentation of the value of an input, every consumed line is created by its own field state: the
collected words are the single lines (`W := LineLetter N`, `words ℓ = [ℓ]`). The compiled letters
and roles over single lines are finite (derived `Fintype`), so they are the letters and coupons of
tables (`lineTables`, `lineRoles`): letter and coupon of `T` are the enumerations of the compiled
letters and roles, with the words of the roles. Only the signature of these tables is used.

The coupons used by a built expression are those of its layers (`uses_buildLayers`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

deriving instance Fintype for CompiledLetter
deriving instance DecidableEq for CompiledRole
deriving instance Fintype for CompiledRole

open SymPlGH.Evaluation.Odd.Record PlanarCounting.Statement

variable (L : ExactFieldPresentation) (N : ℕ)

/-- The single-line words. -/
def singleLine (ℓ : LineLetter N) : List (LineLetter N) := [ℓ]

/-- The enumeration of the compiled letters. -/
def compiledLetterIdx : CompiledLetter N ≃ Fin (Fintype.card (CompiledLetter N)) := Fintype.equivFin _

/-- The enumeration of the compiled roles over single lines. -/
def compiledRoleIdx : CompiledRole N (LineLetter N) ≃ Fin (Fintype.card (CompiledRole N (LineLetter N))) :=
  Fintype.equivFin _

/-- **The tables of single lines**: one letter per compiled letter and one coupon per compiled
role, with the words of the roles; the matrices are not used. -/
def lineTables : TypedRecordTables L where
  letters := Fintype.card (CompiledLetter N)
  dim := fun _ => 1
  signature :=
    { coupons := Fintype.card (CompiledRole N (LineLetter N))
      input := fun c => ((compiledRoleIdx N).symm c).input.map (compiledLetterIdx N)
      output := fun c => (((compiledRoleIdx N).symm c).output (singleLine N)).map (compiledLetterIdx N) }
  mat := fun _ => 0
  readers := fun _ => 1
  tag := fun _ _ => 1
  complete := fun _ => by simp

/-- The roles of the tables of single lines. -/
def lineRoles : CompiledRoles (lineTables L N) N (LineLetter N) where
  words := singleLine N
  letter := compiledLetterIdx N
  coupon := compiledRoleIdx N
  input_eq := fun k => by simp [lineTables]
  output_eq := fun k => by simp [lineTables]
  letter_injective := (compiledLetterIdx N).injective

variable {L N}

section Uses

variable {T : TypedRecordTables L} {W : Type} (ρ : CompiledRoles T N W)

/-- Casting an expression does not change which coupons it uses. -/
theorem uses_castExpr (p : Fin T.signature.coupons → Prop) {u u' v v' : List (Fin T.letters)}
    (hu : u = u') (hv : v = v') (e : Expr T.signature u v) :
    (castExpr hu hv e).Uses p ↔ e.Uses p := by
  subst hu; subst hv; rfl

/-- An operation whose role satisfies `P` (readers always do). -/
def OpOk (P : CompiledRole N W → Prop) : LayerOp N W → Prop
  | .read _ => True
  | .role k => P k

/-- A layer expression uses only coupons of roles satisfying `P` when its operation does. -/
theorem uses_layerExpr (P : CompiledRole N W → Prop) (l r : List (CompiledLetter N))
    (op : LayerOp N W) (h : OpOk P op) :
    (layerExpr ρ l r op).Uses (fun c => ∃ k, P k ∧ ρ.coupon k = c) := by
  unfold layerExpr
  rw [uses_castExpr]
  refine ⟨⟨trivial, ?_⟩, trivial⟩
  cases op with
  | read a => trivial
  | role k =>
    show (castExpr (ρ.input_eq k) (ρ.output_eq k) (Expr.coupon (ρ.coupon k))).Uses _
    rw [uses_castExpr]
    exact ⟨k, h, rfl⟩

/-- **The coupons of a built expression are those of its layers.** -/
theorem uses_buildLayers (P : CompiledRole N W → Prop) (w₀ : List (CompiledLetter N)) :
    ∀ (layers : List (Layer N W)) (w : List (CompiledLetter N))
      (e : Expr T.signature (w₀.map ρ.letter) (w.map ρ.letter)) s,
      e.Uses (fun c => ∃ k, P k ∧ ρ.coupon k = c) → (∀ ℓ ∈ layers, OpOk P ℓ.op) →
      layers.foldl (buildStep ρ w₀) (some ⟨w, e⟩) = some s →
      s.2.Uses (fun c => ∃ k, P k ∧ ρ.coupon k = c)
  | [], w, e, s, he, _, h => by
    simp only [List.foldl_nil, Option.some.injEq] at h
    subst h; exact he
  | ℓ :: rest, w, e, s, he, hl, h => by
    simp only [List.foldl_cons, buildStep] at h
    split_ifs at h with hf
    · refine uses_buildLayers P w₀ rest _ _ s ?_ (fun ℓ' h' => hl ℓ' (List.mem_cons_of_mem _ h')) h
      exact And.intro he ((uses_castExpr _ _ _ _).mpr
        (uses_layerExpr ρ P _ _ _ (hl ℓ List.mem_cons_self)))
    · rw [foldl_buildStep_none] at h; simp at h

end Uses

end SymPlGH.Evaluation.Ordinary.TypedRecord
