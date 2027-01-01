module

public import SymPlGH.Evaluation.Odd.Record.Even.EvenEvalHandles
public import SymPlGH.Even.Direct.Compile.CompileForced

/-!
# Consistent labellings of forced expressions and the word nodes read through their expansion

Lemmas 13.27, 14.34 and 14.37. An expression whose coupons are natural and which has no reader has a consistent
labelling (`exists_consistent_forced`): every coupon and identity carries `1`, every composite and tensor
product the product of the top labels of its arms. Retyping the source or the target of an expression
keeps its labels, output selected words, consistency, top label and lines (`castTarget_labels`,
`castSource_labels`, `lineExpr_castTarget`, `lineExpr_castSource`).

A word node of a compressed expression whose expansion is forced and keeps the selected parts at every node
(`Expr.SelNodes`) is read by the evaluator on its expansion at its consistent labelling
(`wordFallback`, `wordFallback_spec`); this serves the word nodes of bounded expansion (a letter, the
empty word).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Record.Direct (CExpr CompressedExpansion WordProgram Forced OExpr castTarget castSource)

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}

/-- **A forced expression has a consistent labelling** (Lemma 14.34). -/
theorem exists_consistent_forced : ∀ {u v : List (Fin R.letters)} (e : OExpr R.signature u v),
    Forced R laws e → ∃ ℓ : Expr.Labels R.Perms R.readerCount e, R.ConsistentNode laws e ℓ
  | _, _, .coupon _, _ => ⟨(1 : R.Perms), fun _ => rfl⟩
  | _, _, .id _, _ => ⟨(1 : R.Perms), rfl⟩
  | _, _, .read _, hF => hF.elim
  | _, _, .comp f g, hF => by
      obtain ⟨ℓf, hf⟩ := exists_consistent_forced f hF.1
      obtain ⟨ℓg, hg⟩ := exists_consistent_forced g hF.2
      exact ⟨(R.topLabel g ℓg * R.topLabel f ℓf, ℓf, ℓg), hf, hg, rfl⟩
  | _, _, .tensor f g, hF => by
      obtain ⟨ℓf, hf⟩ := exists_consistent_forced f hF.1
      obtain ⟨ℓg, hg⟩ := exists_consistent_forced g hF.2
      exact ⟨(R.topLabel f ℓf * R.topLabel g ℓg, ℓf, ℓg), hf, hg, rfl⟩

/-! ## Retyped expressions -/

section Casts

variable {couponOut : Fin R.signature.coupons → R.Perms → SelWord R → SelWord R}

/-- The labels, output selected words, consistency and top label of a retyped target. -/
theorem castTarget_labels {u v v' : List (Fin R.letters)} (h : v = v') (e : OExpr R.signature u v)
    (ℓ' : Expr.Labels R.Perms R.readerCount (castTarget h e)) :
    ∃ ℓ : Expr.Labels R.Perms R.readerCount e, HEq ℓ' ℓ ∧
      (∀ su, outSel couponOut (castTarget h e) ℓ' su = outSel couponOut e ℓ su) ∧
      (R.ConsistentNode laws (castTarget h e) ℓ' ↔ R.ConsistentNode laws e ℓ) ∧
      R.topLabel (castTarget h e) ℓ' = R.topLabel e ℓ := by
  subst h
  exact ⟨ℓ', HEq.rfl, fun _ => rfl, Iff.rfl, rfl⟩

/-- The labels, output selected words, consistency and top label of a retyped source. -/
theorem castSource_labels {u u' v : List (Fin R.letters)} (h : u = u') (e : OExpr R.signature u v)
    (ℓ' : Expr.Labels R.Perms R.readerCount (castSource h e)) :
    ∃ ℓ : Expr.Labels R.Perms R.readerCount e, HEq ℓ' ℓ ∧
      (∀ su, outSel couponOut (castSource h e) ℓ' su = outSel couponOut e ℓ su) ∧
      (R.ConsistentNode laws (castSource h e) ℓ' ↔ R.ConsistentNode laws e ℓ) ∧
      R.topLabel (castSource h e) ℓ' = R.topLabel e ℓ := by
  subst h
  exact ⟨ℓ', HEq.rfl, fun _ => rfl, Iff.rfl, rfl⟩

/-- The labels of an expression give labels of its retyped target, with the same consistency. -/
theorem castTarget_labels_rev {u v v' : List (Fin R.letters)} (h : v = v') (e : OExpr R.signature u v)
    (ℓ : Expr.Labels R.Perms R.readerCount e) :
    ∃ ℓ' : Expr.Labels R.Perms R.readerCount (castTarget h e), HEq ℓ' ℓ ∧
      (R.ConsistentNode laws (castTarget h e) ℓ' ↔ R.ConsistentNode laws e ℓ) := by
  subst h
  exact ⟨ℓ, HEq.rfl, Iff.rfl⟩

/-- The labels of an expression give labels of its retyped source, with the same consistency. -/
theorem castSource_labels_rev {u u' v : List (Fin R.letters)} (h : u = u') (e : OExpr R.signature u v)
    (ℓ : Expr.Labels R.Perms R.readerCount e) :
    ∃ ℓ' : Expr.Labels R.Perms R.readerCount (castSource h e), HEq ℓ' ℓ ∧
      (R.ConsistentNode laws (castSource h e) ℓ' ↔ R.ConsistentNode laws e ℓ) := by
  subst h
  exact ⟨ℓ, HEq.rfl, Iff.rfl⟩

/-- Line expressions are invariant under casting the target. -/
theorem lineExpr_castTarget {M : MoritaLines R laws} {u v v' : List (Fin R.letters)} (h : v = v')
    (e : OExpr R.signature u v) : LineExpr M (castTarget h e) ↔ LineExpr M e := by
  subst h; rfl

/-- Line expressions are invariant under casting the source. -/
theorem lineExpr_castSource {M : MoritaLines R laws} {u u' v : List (Fin R.letters)} (h : u = u')
    (e : OExpr R.signature u v) : LineExpr M (castSource h e) ↔ LineExpr M e := by
  subst h; rfl

/-- The selected nodes are invariant under casting the target. -/
theorem selNodes_castTarget (carries : Fin R.signature.coupons → Bool) {u v v' : List (Fin R.letters)}
    (h : v = v') (e : OExpr R.signature u v) :
    Expr.SelNodes carries (castTarget h e) ↔ Expr.SelNodes carries e := by
  subst h; rfl

end Casts

/-! ## The handle of a word node by its expansion -/

section Fallback

variable {M : MoritaLines R laws} {hsize : ∀ b, 0 < M.size b} {Λ : Type} [CommGroup Λ] {val : Λ →* L.Kˣ}

variable (laws) in
open Classical in
/-- **The entry of a word node from its expansion**: the evaluator on the expansion at its consistent
labelling. Used for the word nodes of bounded expansion (a letter, the empty word). -/
def wordFallback (X : CompressedExpansion R.signature) (ws : WordProgram) (A : SelAlg R) (T : EvenTables M hsize Λ val)
    (couponOut : Fin R.signature.coupons → R.Perms → SelWord R → SelWord R)
    (carries : Fin R.signature.coupons → Bool)
    (leaf : ∀ {u v : List (Fin R.letters)} (e : Expr R.signature u v), Expr.Labels R.Perms R.readerCount e →
      R.Perms → SelWord R → Fin M.blocks → T.Entry)
    (c : CExpr R.signature) (h : R.Perms) (σ : A.Sel) (col : Fin M.blocks) : T.Entry :=
  match CExpr.expandVars X ws c with
  | some (⟨_, _, E⟩, _) =>
      if hF : Forced R laws E then
        T.evalE couponOut carries leaf E (exists_consistent_forced (laws := laws) E hF).choose h (A.den σ) col
      else none
  | none => none

end Fallback

end SymPlGH.Evaluation.Odd.Record
