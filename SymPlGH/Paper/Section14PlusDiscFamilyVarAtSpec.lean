module

public import SymPlGH.Paper.Section14PlusDiscFamilyVarAt
public import SymPlGH.Evaluation.Odd.Record.Even.EvenStripHandle

/-!
# The variables of a subexpression are consecutive in the root (Lemma 14.36)

The expanded coordinates of a compressed subexpression correspond to consecutive indices of the variables of the root,
from the index of its first variable on (`VarsAt.spec`, `VarsAt.spec_lt`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open SymPlGH.Paper.Section14Composite

namespace VarsAt

/-- An interval of expanded coordinates selects precisely the given interval of variable indices. -/
private def Covers (ps : List ℕ) (arity off size first count : ℕ) : Prop :=
  off + size ≤ arity ∧ first + count ≤ ps.length ∧
    ∀ j t, ps[j]? = some t → (off ≤ t ∧ t < off + size ↔ first ≤ j ∧ j < first + count)

section Arms

variable {pf pg : List ℕ} {a b o u i k : ℕ}

private theorem Covers.left (h : Covers pf a o u i k) (pg : List ℕ) (b : ℕ) :
    Covers (pf.map (· + 1) ++ pg.map (· + (1 + a))) (1 + a + b) (1 + o) u i k := by
  obtain ⟨hs, hi, h⟩ := h
  refine ⟨by omega, by simp only [List.length_append, List.length_map]; omega, ?_⟩
  intro j t hj
  by_cases hjl : j < pf.length
  · rw [List.getElem?_append_left (by simpa using hjl), List.getElem?_map, Option.map_eq_some_iff] at hj
    obtain ⟨z, hz, rfl⟩ := hj
    have := h j z hz
    omega
  · rw [List.getElem?_append_right (by rw [List.length_map]; omega), List.getElem?_map,
      Option.map_eq_some_iff] at hj
    obtain ⟨z, _, rfl⟩ := hj
    omega

private theorem Covers.right (h : Covers pg b o u i k) (hf : ∀ t ∈ pf, t < a) :
    Covers (pf.map (· + 1) ++ pg.map (· + (1 + a))) (1 + a + b) (1 + a + o) u (pf.length + i) k := by
  obtain ⟨hs, hi, h⟩ := h
  refine ⟨by omega, by simp only [List.length_append, List.length_map]; omega, ?_⟩
  intro j t hj
  by_cases hjl : j < pf.length
  · rw [List.getElem?_append_left (by simpa using hjl), List.getElem?_map, Option.map_eq_some_iff] at hj
    obtain ⟨z, hz, rfl⟩ := hj
    have := hf z (List.mem_of_getElem? hz)
    omega
  · rw [List.getElem?_append_right (by rw [List.length_map]; omega), List.length_map,
      List.getElem?_map, Option.map_eq_some_iff] at hj
    obtain ⟨z, hz, rfl⟩ := hj
    have := h _ z hz
    omega

end Arms

variable {n : ℕ} {S : CouponSignature n} {X : CompressedExpansion S} {ws : WordProgram}
  {d c : CExpr S} {p : List Step} {i : ℕ} {ps : List ℕ}

private theorem covers (h : VarsAt d c p i) {E : Σ u v, Expr S u v}
    (hE : CExpr.expandVars X ws c = some (E, ps)) :
    Covers ps (Expr.arity E.2.2) (offAt E.2.2 p) (subArity E.2.2 p) i (CExpr.varKinds d).length := by
  induction h generalizing E ps with
  | here =>
    rw [offAt_nil, subArity_nil, CExpr.length_varKinds X ws d hE]
    refine ⟨by omega, by omega, ?_⟩
    intro j t hj
    have ht := (CExpr.expandVars_spec X ws d hE).2 t (List.mem_of_getElem? hj)
    have hj' := (List.getElem?_eq_some_iff.mp hj).1
    omega
  | @compL f g p i _ ih =>
    obtain ⟨u,v,w,e,e',pf,pg,hf,_,rfl,rfl⟩ :=
      SymPlGH.Evaluation.Odd.Record.expandVars_comp_inv hE
    simp only [offAt, subArity, Expr.arity]
    exact (ih hf).left pg (Expr.arity e')
  | @compR f g p i _ ih =>
    obtain ⟨u,v,w,e,e',pf,pg,hf,hg,rfl,rfl⟩ :=
      SymPlGH.Evaluation.Odd.Record.expandVars_comp_inv hE
    simp only [offAt, subArity, Expr.arity, CExpr.length_varKinds X ws f hf]
    exact (ih hg).right (CExpr.expandVars_spec X ws f hf).2
  | @tensorL f g p i _ ih =>
    obtain ⟨u,v,u',v',e,e',pf,pg,hf,_,rfl,rfl⟩ :=
      SymPlGH.Evaluation.Odd.Record.expandVars_tensor_inv hE
    simp only [offAt, subArity, Expr.arity]
    exact (ih hf).left pg (Expr.arity e')
  | @tensorR f g p i _ ih =>
    obtain ⟨u,v,u',v',e,e',pf,pg,hf,hg,rfl,rfl⟩ :=
      SymPlGH.Evaluation.Odd.Record.expandVars_tensor_inv hE
    simp only [offAt, subArity, Expr.arity, CExpr.length_varKinds X ws f hf]
    exact (ih hg).right (CExpr.expandVars_spec X ws f hf).2

variable {u v : List (Fin n)} {E : Expr S u v}

/-- The expanded coordinates in a subexpression correspond to consecutive indices of the root variables. -/
theorem spec_lt (h : VarsAt d c p i) (hE : CExpr.expandVars X ws c = some (⟨u,v,E⟩, ps))
    (j : Fin ps.length) :
    (offAt E p ≤ ps.get j ∧ ps.get j < offAt E p + subArity E p) ↔
      i ≤ j.val ∧ j.val < i + (CExpr.varKinds d).length :=
  (h.covers hE).2.2 j.val (ps.get j) (List.getElem?_eq_getElem j.isLt)

theorem spec (h : VarsAt d c p i) (hE : CExpr.expandVars X ws c = some (⟨u,v,E⟩, ps))
    (j : Fin ps.length) :
    (offAt E p ≤ ps.get j ∧ ps.get j < offAt E p + subArity E p) ↔
      j.val ∈ List.range' i (CExpr.varKinds d).length := by
  rw [List.mem_range'_1]
  exact h.spec_lt hE j

end VarsAt

end SymPlGH.Paper.Section14Record
