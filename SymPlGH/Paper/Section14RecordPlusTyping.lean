module

public import SymPlGH.Paper.Section14RecordPlusExpand

/-!
# The words of the pieces of the expansion

`CExpr.Typed X ws c u v`: the compressed expression `c` has an expansion over the datum from the word `u` to the word
`v`. The constructors are typed by their words (`typed_identity`, `typed_occ`, `typed_read`, `typed_cup`, `typed_cap`,
`typed_table`, `typed_tensor`, `typed_comp`), and so are the identities, cups, caps and crossings of lists of ports.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH.NativeOwner

variable {n : ℕ} {S : SymPlGH.Evaluation.Odd.Record.CouponSignature n} (X : CompressedExpansion S) (ws : WordProgram)

/-- **A typed compressed expression**: it has an expansion from `u` to `v`. -/
def CExpr.Typed (c : CExpr S) (u v : List (Fin n)) : Prop :=
  ∃ (E : OExpr S u v) (ps : List ℕ), CExpr.expandVars X ws c = some (⟨u, v, E⟩, ps)

/-- The word of a port in the letters of the datum. -/
def portW (p : ℕ × Bool) : List (Fin n) := (portWordAt ws p).map X.letterOf

variable {X ws}

theorem typed_identity (p : ℕ × Bool) : CExpr.Typed X ws (.identity p) (portW X ws p) (portW X ws p) :=
  ⟨_, [], rfl⟩

theorem typed_occ (k : Fin S.coupons) : CExpr.Typed X ws (.occ k) (S.input k) (S.output k) :=
  ⟨_, [0], rfl⟩

theorem typed_read (a : Fin n) : CExpr.Typed X ws (.read a) [a] [a] :=
  ⟨_, [1], rfl⟩

theorem typed_cup (p : ℕ × Bool) (h : (X.cup (portWordAt ws p)).isSome) :
    CExpr.Typed X ws (.cup p) [] ((portWordAt ws p ++ WordNode.dualWord (portWordAt ws p)).map X.letterOf) := by
  obtain ⟨e, he⟩ := Option.isSome_iff_exists.mp h
  exact ⟨e, [], by simp [CExpr.expandVars, he]⟩

theorem typed_cap (p : ℕ × Bool) (h : (X.cap (portWordAt ws p)).isSome) :
    CExpr.Typed X ws (.cap p) ((WordNode.dualWord (portWordAt ws p) ++ portWordAt ws p).map X.letterOf) [] := by
  obtain ⟨e, he⟩ := Option.isSome_iff_exists.mp h
  exact ⟨e, [], by simp [CExpr.expandVars, he]⟩

theorem typed_table (l : ℕ) (s t : ℕ × Bool) (h : (X.table l (portWordAt ws s) (portWordAt ws t)).isSome) :
    CExpr.Typed X ws (.table l s t) ((portWordAt ws s).map X.letterOf) ((portWordAt ws t).map X.letterOf) := by
  obtain ⟨e, he⟩ := Option.isSome_iff_exists.mp h
  exact ⟨e, [], by simp [CExpr.expandVars, he]⟩

theorem typed_select (ls : List (Fin n)) : CExpr.Typed X ws (.select ls) ls ls :=
  ⟨_, _, rfl⟩

theorem typed_tensor {f g : CExpr S} {u v u' v' : List (Fin n)} (hf : CExpr.Typed X ws f u v)
    (hg : CExpr.Typed X ws g u' v') : CExpr.Typed X ws (.tensor f g) (u ++ u') (v ++ v') := by
  obtain ⟨e, pf, hf⟩ := hf
  obtain ⟨e', pg, hg⟩ := hg
  exact ⟨_, _, by simp only [CExpr.expandVars, hf, hg]; rfl⟩

theorem typed_comp {f g : CExpr S} {u v w : List (Fin n)} (hf : CExpr.Typed X ws f u v)
    (hg : CExpr.Typed X ws g v w) : CExpr.Typed X ws (.comp f g) u w := by
  obtain ⟨e, pf, hf⟩ := hf
  obtain ⟨e', pg, hg⟩ := hg
  refine ⟨SymPlGH.Evaluation.Odd.Record.Expr.comp e (castSource rfl e'),
    pf.map (· + 1) ++ pg.map (· + (1 + SymPlGH.Evaluation.Odd.Record.Expr.arity e)), ?_⟩
  simp only [CExpr.expandVars, hf, hg]
  rfl

theorem typed_congr {c : CExpr S} {u v u' v' : List (Fin n)} (h : CExpr.Typed X ws c u v) (hu : u = u')
    (hv : v = v') : CExpr.Typed X ws c u' v' := by
  subst hu hv
  exact h

end SymPlGH.Paper.Section14Record
