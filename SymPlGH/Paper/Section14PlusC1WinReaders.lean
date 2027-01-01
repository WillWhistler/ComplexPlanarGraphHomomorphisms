module

public import SymPlGH.Paper.Section14PlusDiscFamilyVarShift
public import SymPlGH.Evaluation.Odd.Record.Even.EvenReadSlots

/-!
# The reader slots and the variables of the expansion of a compressed subexpression (proof of Lemma 14.36)

At a compressed subexpression `d` of `c` at the path `p`, the labels of the expansion of `d` sit at the coordinates of
the expansion of `c` from `offAt E p` on: the reader slots of the expansion of `c` there are those of the expansion of
`d`, shifted (`VarsAt.readSlots_win`). With the variables of the text in increasing order and those of `d` at the
indices `i, i + 1, …` (`VarsAt.shift`), the coordinates of the variables of the text in the window are those of `d`,
shifted, and the place of each among the indices `i, i + 1, …` is its place among the variables of `d`
(`c1WinVars_mem`, `c1WinVars_idxOf`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open SymPlGH.Paper.Section14Composite

/-! ## Lists of reader slots of a composite -/

theorem c1WinMem_left {a b : List ℕ} {A x : ℕ} (hx : x < A) :
    x + 1 ∈ a.map (· + 1) ++ b.map (· + (1 + A)) ↔ x ∈ a := by
  simp only [List.mem_append, List.mem_map]
  constructor
  · rintro (⟨s, hs, he⟩ | ⟨s, _, he⟩)
    · rwa [show x = s by omega]
    · omega
  · intro h
    exact Or.inl ⟨x, h, rfl⟩

theorem c1WinMem_right {a b : List ℕ} {A y : ℕ} (ha : ∀ s ∈ a, s < A) :
    y + (1 + A) ∈ a.map (· + 1) ++ b.map (· + (1 + A)) ↔ y ∈ b := by
  simp only [List.mem_append, List.mem_map]
  constructor
  · rintro (⟨s, hs, he⟩ | ⟨s, hs, he⟩)
    · have := ha s hs
      omega
    · rwa [show y = s by omega]
  · intro h
    exact Or.inr ⟨y, h, rfl⟩

namespace VarsAt

variable {n : ℕ} {S : CouponSignature n} {X : CompressedExpansion S} {ws : WordProgram}
  {c d : CExpr S} {p : List Step} {i : ℕ} {ps qs : List ℕ}

/-- **The reader slots of the expansion of a compressed subexpression**: the window of its labels lies in the labels of
the expansion, and a coordinate of the window is a reader slot of the expansion exactly when its place in the window is a
reader slot of the expansion of the subexpression. -/
theorem readSlots_win (h : VarsAt d c p i) {E : Σ u v, Expr S u v}
    (hE : CExpr.expandVars X ws c = some (E, ps)) {el : Σ u v, Expr S u v}
    (hd : CExpr.expandVars X ws d = some (el, qs)) :
    offAt E.2.2 p + Expr.arity el.2.2 ≤ Expr.arity E.2.2 ∧
      ∀ j < Expr.arity el.2.2, (offAt E.2.2 p + j ∈ readSlots E.2.2 ↔ j ∈ readSlots el.2.2) := by
  induction h generalizing E ps with
  | here =>
    have he : E = el := (Prod.mk.inj (Option.some.inj (hE.symm.trans hd))).1
    subst he
    refine ⟨by rw [offAt_nil]; omega, fun j _ => by rw [offAt_nil, Nat.zero_add]⟩
  | compL _ ih =>
    obtain ⟨u, v, w, e, e', pf, pg, hf, _, rfl, rfl⟩ := SymPlGH.Evaluation.Odd.Record.expandVars_comp_inv hE
    obtain ⟨hb, hr⟩ := ih hf
    simp only [offAt, Expr.arity, readSlots] at hb hr ⊢
    refine ⟨by omega, fun j hj => ?_⟩
    rw [show ∀ t, 1 + t + j = (t + j) + 1 from fun t => by omega, c1WinMem_left (by omega)]
    exact hr j hj
  | compR _ ih =>
    obtain ⟨u, v, w, e, e', pf, pg, _, hg, rfl, rfl⟩ := SymPlGH.Evaluation.Odd.Record.expandVars_comp_inv hE
    obtain ⟨hb, hr⟩ := ih hg
    simp only [offAt, Expr.arity, readSlots] at hb hr ⊢
    refine ⟨by omega, fun j hj => ?_⟩
    rw [show ∀ t, 1 + Expr.arity e + t + j = (t + j) + (1 + Expr.arity e) from fun t => by omega,
      c1WinMem_right (readSlots_lt e)]
    exact hr j hj
  | tensorL _ ih =>
    obtain ⟨u, v, u', v', e, e', pf, pg, hf, _, rfl, rfl⟩ := SymPlGH.Evaluation.Odd.Record.expandVars_tensor_inv hE
    obtain ⟨hb, hr⟩ := ih hf
    simp only [offAt, Expr.arity, readSlots] at hb hr ⊢
    refine ⟨by omega, fun j hj => ?_⟩
    rw [show ∀ t, 1 + t + j = (t + j) + 1 from fun t => by omega, c1WinMem_left (by omega)]
    exact hr j hj
  | tensorR _ ih =>
    obtain ⟨u, v, u', v', e, e', pf, pg, _, hg, rfl, rfl⟩ := SymPlGH.Evaluation.Odd.Record.expandVars_tensor_inv hE
    obtain ⟨hb, hr⟩ := ih hg
    simp only [offAt, Expr.arity, readSlots] at hb hr ⊢
    refine ⟨by omega, fun j hj => ?_⟩
    rw [show ∀ t, 1 + Expr.arity e + t + j = (t + j) + (1 + Expr.arity e) from fun t => by omega,
      c1WinMem_right (readSlots_lt e)]
    exact hr j hj

end VarsAt

/-! ## The variables in the window -/

section Vars

variable {ps qs : List ℕ} {base o' A : ℕ}

/-- **A coordinate of the window is the coordinate of a variable of the text exactly when its place is a variable of
the subexpression**, when the variables of the text are increasing, those of the subexpression sit at the indices from
`base` shifted by `o'`, and the variables of the text in the window are those at the indices from `base`. -/
theorem c1WinVars_mem (hshift : ∀ k : Fin qs.length, ps[base + k.val]? = some (qs.get k + o'))
    (hwin : ∀ J : Fin ps.length, (J : ℕ) ∈ List.range' base qs.length ↔ o' ≤ ps.get J ∧ ps.get J < o' + A)
    {k : ℕ} (hk : k < A) :
    k ∈ qs ↔ ∃ J : Fin ps.length, ps.get J = k + o' := by
  constructor
  · intro hm
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hm
    have hs := hshift ⟨i, hi⟩
    obtain ⟨hJ, he⟩ := List.getElem?_eq_some_iff.mp hs
    exact ⟨⟨base + i, hJ⟩, by simpa using he⟩
  · rintro ⟨J, hJ⟩
    have hb : base ≤ (J : ℕ) ∧ (J : ℕ) < base + qs.length := by
      simpa [List.mem_range'_1] using (hwin J).2 (by omega)
    have hi : (J : ℕ) - base < qs.length := by omega
    have hs := hshift ⟨(J : ℕ) - base, hi⟩
    rw [show base + ((J : ℕ) - base) = (J : ℕ) by omega, List.getElem?_eq_getElem J.isLt, Option.some.injEq] at hs
    have : k = qs[(J : ℕ) - base] := by simp only [List.get_eq_getElem] at hJ hs; omega
    rw [this]
    exact List.getElem_mem hi

/-- **The place of a variable of the window among the indices from `base` is the place of its coordinate among the
variables of the subexpression**, when the variables of the subexpression are increasing. -/
theorem c1WinVars_idxOf (hqs : qs.Pairwise (· < ·))
    (hshift : ∀ k : Fin qs.length, ps[base + k.val]? = some (qs.get k + o'))
    (hwin : ∀ J : Fin ps.length, (J : ℕ) ∈ List.range' base qs.length ↔ o' ≤ ps.get J ∧ ps.get J < o' + A)
    {k : ℕ} (hk : k < A) (J : Fin ps.length) (hJ : ps.get J = k + o') :
    (List.range' base qs.length).idxOf (J : ℕ) = qs.idxOf k := by
  have hmem := (hwin J).2 (by omega)
  have hb : base ≤ (J : ℕ) ∧ (J : ℕ) < base + qs.length := by
    simpa [List.mem_range'_1] using hmem
  set i := (J : ℕ) - base with hi
  have hil : i < qs.length := by omega
  have hs := hshift ⟨i, hil⟩
  rw [show base + i = (J : ℕ) by omega, List.getElem?_eq_getElem J.isLt, Option.some.injEq] at hs
  have hkq : k = qs[i] := by simp only [List.get_eq_getElem] at hJ hs; omega
  have h1 : (List.range' base qs.length).idxOf (J : ℕ) = i := by
    have hg : (List.range' base qs.length)[i]'(by simpa using hil) = (J : ℕ) := by
      simp [List.getElem_range']; omega
    rw [← hg]
    exact (List.nodup_range').idxOf_getElem _ _
  rw [h1, hkq]
  exact ((show qs.Nodup from hqs.imp ne_of_lt).idxOf_getElem _ _).symm

end Vars

end SymPlGH.Paper.Section14Record
