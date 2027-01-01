module

public import SymPlGH.Paper.Section14RecordMoveWBTermVisitAdj

/-!
# The unshaded bigon on records: the old entry of a dart (Theorem 14.10, `The diagram`)

Items of the trees are determined by their legs (`visit_items_eq_of_legs`). The old entry of a dart of a white face is the
stretch of its edge, then the far side of `κQ` when the dart is `q`, the old items without `κQ`, and the near side of
`κQ` when the corner two steps back around the vertex is `q` (`VisitCtx.rest_struct`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Source
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item
open SymPlGH.Decision.Even (PlaneMaps)
open SymPlGH.Paper.Section14OpenUnmarked

/-- **Lists of items of a pool with distinct legs are determined by their legs.** -/
theorem visit_items_eq_of_legs (ws : WordProgram) (nm : Naming) {pool : List RItem}
    (hpool : (readingLegs ws nm pool).Nodup) :
    ∀ {L₁ L₂ : List RItem}, (∀ x ∈ L₁, x ∈ pool ∧ x.legs ws nm ≠ []) → (∀ x ∈ L₂, x ∈ pool ∧ x.legs ws nm ≠ []) →
      readingLegs ws nm L₁ = readingLegs ws nm L₂ → L₁ = L₂
  | [], [], _, _, _ => rfl
  | [], b :: L₂, _, h₂, h => by
    exfalso
    have := (h₂ b List.mem_cons_self).2
    simp only [readingLegs, List.flatMap_nil, List.flatMap_cons] at h
    exact this (List.append_eq_nil_iff.mp h.symm).1
  | a :: L₁, [], h₁, _, h => by
    exfalso
    have := (h₁ a List.mem_cons_self).2
    simp only [readingLegs, List.flatMap_nil, List.flatMap_cons] at h
    exact this (List.append_eq_nil_iff.mp h).1
  | a :: L₁, b :: L₂, h₁, h₂, h => by
    obtain ⟨ha, hla⟩ := h₁ a List.mem_cons_self
    obtain ⟨hb, hlb⟩ := h₂ b List.mem_cons_self
    simp only [readingLegs, List.flatMap_cons] at h
    obtain ⟨x, xs, hx⟩ := List.exists_cons_of_ne_nil hla
    obtain ⟨y, ys, hy⟩ := List.exists_cons_of_ne_nil hlb
    have hxy : x = y := by
      rw [hx, hy] at h
      exact (List.cons.inj h).1
    have hab : a = b := eq_of_nodup_flatMap hpool ha hb (x := x) (by rw [hx]; simp) (by rw [hy, hxy]; simp)
    subst hab
    rw [visit_items_eq_of_legs ws nm hpool (fun x hx => h₁ x (List.mem_cons_of_mem _ hx))
      (fun x hx => h₂ x (List.mem_cons_of_mem _ hx)) (List.append_cancel_left h)]

variable {Dt : Type} [Fintype Dt] [DecidableEq Dt]

section Ctx

variable {Kt : OpenKit} {K : RecordKit} {letters : List ℕ} {decs : Bool → List ℕ} {PM : PlaneMaps Kt.dim ℂ}
  {r : Record} {nm : Naming} {e : Dt ≃ Fin r.graph.count}
  {t t' : OState Dt} {pl : VisitPlan Dt} {V : WBVisitKeys} {d : Dt}

namespace VisitCtx

variable (c : VisitCtx Kt K letters decs PM r nm e t t' pl V d)
include c

theorem item_legs_ne {it : RItem} (hit : it ∈ r.rtrees.flatMap RTree.ritems) : it.legs r.program nm ≠ [] := by
  intro h
  have hl := congrArg List.length h
  rw [RItem.legs, length_names, List.length_nil] at hl
  exact c.tree_item_word_ne hit (List.length_eq_zero_iff.mp hl)

/-- **The old items of a white corner**: the far side of `κQ` when the corner follows `q`, the items without `κQ`, the
near side of `κQ` when the corner precedes `q`. -/
theorem rest_struct {f : List ℕ × List (List RItem) × ℕ} (hf : f ∈ r.faces)
    (hold : List.Forall₂ (fun (ww : Dt × Dt) (its : List RItem) =>
      t.deco.entry ww.1 ww.2 = (readingLegs r.program nm its).map Sum.inl)
      ((dartsOf e f.1).zip ((dartsOf e f.1).rotate ((dartsOf e f.1).length - 1))) f.2.1)
    (hcyc : IsCycleList (facePerm t.S) (dartsOf e f.1)) (hwhite : ∀ w ∈ dartsOf e f.1, t.C.faceColour w = false)
    {w : Dt} (hw : w ∈ dartsOf e f.1) :
    (faceOld r e f w).drop (r.stretchItems (e (t.S.right w)).val).length =
      (if w = pl.q then [(⟨V.kQ, some true, V.PQ⟩ : RItem)] else []) ++
        ((faceOld r e f w).drop (r.stretchItems (e (t.S.right w)).val).length).filter (fun it => it.key != V.kQ) ++
        (if t.S.left⁻¹ (t.S.left⁻¹ w) = pl.q then [(⟨V.kQ, some false, V.PQ⟩ : RItem)] else []) := by
  set rest := (faceOld r e f w).drop (r.stretchItems (e (t.S.right w)).val).length with hrestdef
  have hitems : ∀ it ∈ rest, it ∈ r.rtrees.flatMap RTree.ritems :=
    fun it hit => (c.faceOld_spec hf hold hcyc hw).2.2 it (List.mem_of_mem_drop hit)
  have hlegs := c.rest_legs hf hold hcyc hw
  have hlw : t.S.left (t.S.left⁻¹ w) = w := by simp
  have hwu : t.black (t.S.left⁻¹ w) = false := by
    show t.C.faceColour (t.S.left (t.S.left⁻¹ w)) = false
    rw [hlw]; exact hwhite w hw
  have hcore := c.core_legs hwu hlegs hitems
  refine visit_items_eq_of_legs r.program nm c.visit_items_legs_nodup
    (fun x hx => ⟨hitems x hx, c.item_legs_ne (hitems x hx)⟩) ?_ ?_
  · intro x hx
    simp only [List.mem_append] at hx
    rcases hx with (hx | hx) | hx
    · split at hx
      · simp only [List.mem_singleton] at hx; subst hx; exact ⟨c.kQ_far_mem, c.item_legs_ne c.kQ_far_mem⟩
      · simp at hx
    · have := hitems x (List.mem_filter.mp hx).1; exact ⟨this, c.item_legs_ne this⟩
    · split at hx
      · simp only [List.mem_singleton] at hx; subst hx; exact ⟨c.kQ_near_mem, c.item_legs_ne c.kQ_near_mem⟩
      · simp at hx
  · rw [← hlegs, c.vf.segOld _ hwu, visit_itemLegs_append, visit_itemLegs_append, readingLegs_cat,
      readingLegs_cat, hcore]
    congr 1
    congr 1
    · simp only [OState.visX, stackVisit, hlw, visit_itemLegs_inl]
      by_cases hq : w = pl.q
      · simp only [hq, ↓reduceIte, Option.map_some, Option.getD_some]
        simp only [readingLegs, List.flatMap_cons, List.flatMap_nil, List.append_nil]
        rw [c.kQ_far_legs]
      · simp [hq, readingLegs]
    · simp only [OState.visY, stackVisit, visit_itemLegs_inl]
      by_cases hq : t.S.left⁻¹ (t.S.left⁻¹ w) = pl.q
      · simp only [hq, ↓reduceIte, Option.map_some, Option.getD_some]
        simp only [readingLegs, List.flatMap_cons, List.flatMap_nil, List.append_nil]
        rw [c.kQ_near_legs]
      · rw [if_neg hq, if_neg hq]; rfl

end VisitCtx

end Ctx

end SymPlGH.Paper.Section14Record
