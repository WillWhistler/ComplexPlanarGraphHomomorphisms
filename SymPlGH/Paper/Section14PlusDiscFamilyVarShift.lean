module

public import SymPlGH.Paper.Section14PlusDiscFamilyVarAtSpec

/-!
# The expansion of a compressed subexpression inside the root (Lemma 14.36)

The expansion of the root restricts to the expansion of a compressed subexpression, with the path addresses and the
variable coordinates translated by the same arity offset (`VarsAt.expansion`, `VarsAt.shift`, `VarsAt.arity`,
`VarsAt.leftOffset`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open SymPlGH.Paper.Section14Composite

namespace VarsAt

private theorem under_left {pf : List ℕ} {j z o : ℕ} (h : pf[j]? = some (z + o))
    (pg : List ℕ) (a : ℕ) :
    (pf.map (· + 1) ++ pg.map (· + (1 + a)))[j]? = some (z + (1 + o)) := by
  rw [List.getElem?_append_left (by rw [List.length_map]; exact (List.getElem?_eq_some_iff.mp h).1),
    List.getElem?_map, h, Option.map_some]
  congr 1
  omega

private theorem under_right {pg : List ℕ} {i k z o : ℕ} (h : pg[i + k]? = some (z + o))
    (pf : List ℕ) (a : ℕ) :
    (pf.map (· + 1) ++ pg.map (· + (1 + a)))[pf.length + i + k]? = some (z + (1 + a + o)) := by
  rw [List.getElem?_append_right (by rw [List.length_map]; omega), List.length_map, Nat.add_assoc,
    Nat.add_sub_cancel_left, List.getElem?_map, h, Option.map_some]
  congr 1
  omega

variable {n : ℕ} {S : CouponSignature n} {X : CompressedExpansion S} {ws : WordProgram}
  {c d f g : CExpr S} {p : List Step} {i : ℕ} {ps qs : List ℕ}

/-- Restrict an expansion to a compressed subexpression. Path addresses and variable
coordinates in the smaller expansion are translated by the same arity offset. -/
theorem expansion (h : VarsAt d c p i) {E : Σ u v, Expr S u v}
    (hE : CExpr.expandVars X ws c = some (E, ps)) :
    ∃ (el : Σ a b, Expr S a b) (qs : List ℕ),
      CExpr.expandVars X ws d = some (el, qs) ∧
      (∀ q, offAt E.2.2 (p ++ q) = offAt E.2.2 p + offAt el.2.2 q) ∧
      subArity E.2.2 p = Expr.arity el.2.2 ∧
      ∀ k : Fin qs.length, ps[i + k.val]? = some (qs.get k + offAt E.2.2 p) := by
  induction h generalizing E ps with
  | here =>
    refine ⟨E, ps, hE, fun q => ?_, subArity_nil _, fun k => ?_⟩
    · rw [offAt_nil, List.nil_append, Nat.zero_add]
    · rw [offAt_nil, Nat.add_zero, Nat.zero_add]
      exact List.getElem?_eq_getElem k.isLt
  | @compL f g p i _ ih =>
    obtain ⟨u,v,w,e,e',pf,pg,hf,_,rfl,rfl⟩ :=
      SymPlGH.Evaluation.Odd.Record.expandVars_comp_inv hE
    obtain ⟨el,qs,hd,ho,ha,hk⟩ := ih hf
    refine ⟨el,qs,hd,fun q => ?_,ha,fun k => ?_⟩
    · simp only [List.cons_append, offAt, ho, Nat.add_assoc]
    · exact under_left (hk k) pg (Expr.arity e)
  | @compR f g p i _ ih =>
    obtain ⟨u,v,w,e,e',pf,pg,hf,hg,rfl,rfl⟩ :=
      SymPlGH.Evaluation.Odd.Record.expandVars_comp_inv hE
    obtain ⟨el,qs,hd,ho,ha,hk⟩ := ih hg
    refine ⟨el,qs,hd,fun q => ?_,ha,fun k => ?_⟩
    · simp only [List.cons_append, offAt, ho, Nat.add_assoc]
    · rw [CExpr.length_varKinds X ws f hf]
      exact under_right (hk k) pf (Expr.arity e)
  | @tensorL f g p i _ ih =>
    obtain ⟨u,v,u',v',e,e',pf,pg,hf,_,rfl,rfl⟩ :=
      SymPlGH.Evaluation.Odd.Record.expandVars_tensor_inv hE
    obtain ⟨el,qs,hd,ho,ha,hk⟩ := ih hf
    refine ⟨el,qs,hd,fun q => ?_,ha,fun k => ?_⟩
    · simp only [List.cons_append, offAt, ho, Nat.add_assoc]
    · exact under_left (hk k) pg (Expr.arity e)
  | @tensorR f g p i _ ih =>
    obtain ⟨u,v,u',v',e,e',pf,pg,hf,hg,rfl,rfl⟩ :=
      SymPlGH.Evaluation.Odd.Record.expandVars_tensor_inv hE
    obtain ⟨el,qs,hd,ho,ha,hk⟩ := ih hg
    refine ⟨el,qs,hd,fun q => ?_,ha,fun k => ?_⟩
    · simp only [List.cons_append, offAt, ho, Nat.add_assoc]
    · rw [CExpr.length_varKinds X ws f hf]
      exact under_right (hk k) pf (Expr.arity e)

variable {u v a b : List (Fin n)} {E : Expr S u v} {el : Expr S a b}

theorem shift (h : VarsAt d c p i)
    (hE : CExpr.expandVars X ws c = some (⟨u,v,E⟩,ps))
    (hd : CExpr.expandVars X ws d = some (⟨a,b,el⟩,qs)) (k : Fin qs.length) :
    ps[i + k.val]? = some (qs.get k + offAt E p) := by
  obtain ⟨_,qs',hd',_,_,hk⟩ := h.expansion hE
  have hq : qs' = qs := (Prod.mk.inj (Option.some.inj (hd'.symm.trans hd))).2
  subst qs'
  exact hk k

theorem arity (h : VarsAt d c p i)
    (hE : CExpr.expandVars X ws c = some (⟨u,v,E⟩,ps))
    (hd : CExpr.expandVars X ws d = some (⟨a,b,el⟩,qs)) :
    subArity E p = Expr.arity el := by
  obtain ⟨e',_,hd',_,ha,_⟩ := h.expansion hE
  have he : e' = ⟨a,b,el⟩ := (Prod.mk.inj (Option.some.inj (hd'.symm.trans hd))).1
  subst e'
  exact ha

theorem leftOffset (h : VarsAt (.comp f g) c p i)
    (hE : CExpr.expandVars X ws c = some (⟨u,v,E⟩,ps)) :
    offAt E (p ++ [.compL]) = offAt E p + 1 := by
  obtain ⟨e',_,hd',ho,_,_⟩ := h.expansion hE
  obtain ⟨_,_,_,_,_,_,_,_,_,rfl,_⟩ :=
    SymPlGH.Evaluation.Odd.Record.expandVars_comp_inv hd'
  simpa only [offAt, offAt_nil, Nat.add_zero] using ho [.compL]


end VarsAt
end SymPlGH.Paper.Section14Record
