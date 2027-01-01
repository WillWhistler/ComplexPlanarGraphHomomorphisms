module

public import SymPlGH.Paper.Section14RecordMoveWBTermVacInvContentItems
public import SymPlGH.Paper.Section14RecordMoveWBClearPassInvBelow

/-!
# The unshaded bigon on records: the nodes below the new contents and maps (Theorem 14.10, `The content`)

With the fuel of all nodes (`BelowOf`), appended nodes leave the nodes below the old ones (`belowOf_old`), and below a
new node lie the node and the nodes below the nodes it refers to (`belowOf_new`). Below the emitted vector and below
`G` lie fresh nodes of the disk step and the nodes below the old map `J` (`vac_disk_below`); through a rotation and the
juxtaposition the nodes below the content and below the map of a form gain fresh nodes of the step only
(`vac_rot_below`, `vac_juxt_below`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item

/-- The nodes below a node, with the fuel of all nodes. -/
def BelowOf (s : Record) (u : ℕ) : List ℕ := s.below (s.exprs.length + 1) u

theorem belowOf_old {s s' : Record} {new : List ENode} (he : s'.exprs = s.exprs ++ new) (hBk : s.ExprsBackward)
    {u : ℕ} (hu : u < s.exprs.length) : BelowOf s' u = BelowOf s u := by
  unfold BelowOf
  rw [below_append_eq he hBk _ u hu]
  have : s.exprs.length ≤ s'.exprs.length := by rw [he, List.length_append]; omega
  exact below_fuel_eq hBk u _ _ (by omega) (by omega)

theorem belowOf_new {s : Record} (hBk : s.ExprsBackward) {u : ℕ} (hu : u < s.exprs.length) :
    BelowOf s u = u :: (s.exprs[u]).refs.flatMap (BelowOf s) := by
  unfold BelowOf
  rw [below_succ', List.getD_eq_getElem _ _ hu]
  congr 1
  refine List.flatMap_congr fun c hc => ?_
  have := hBk u hu c hc
  exact below_fuel_eq hBk c _ _ (by omega) (by omega)

theorem belowOf_lt {s : Record} (hBk : s.ExprsBackward) {u : ℕ} (hu : u < s.exprs.length) :
    ∀ x ∈ BelowOf s u, x < s.exprs.length := below_lt hBk _ u hu

theorem belowOf_le {s : Record} (hBk : s.ExprsBackward) {u : ℕ} (hu : u < s.exprs.length) :
    ∀ x ∈ BelowOf s u, x ≤ u := by
  induction u using Nat.strong_induction_on with
  | _ u ih =>
    intro x hx
    rw [belowOf_new hBk hu] at hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact le_refl _
    · obtain ⟨c, hc, hx⟩ := List.mem_flatMap.mp hx
      have := hBk u hu c hc
      exact le_of_lt (lt_of_le_of_lt (ih c this (by omega) x hx) this)

/-- **A node of an appended list below the nodes**: its index and value. -/
theorem getElem_new {s R : Record} {D : List ENode} (he : R.exprs = s.exprs ++ D) (k : ℕ) (hk : k < D.length) :
    ∃ h : s.exprs.length + k < R.exprs.length, R.exprs[s.exprs.length + k] = D[k] :=
  ⟨by rw [he, List.length_append]; omega, by rw [List.getElem_of_eq he, List.getElem_append_right (by omega)]; simp⟩

theorem belowOf_congr {s s' : Record} (he : s'.exprs = s.exprs) (u : ℕ) : BelowOf s' u = BelowOf s u := by
  have key : ∀ F x, s'.below F x = s.below F x := by
    intro F
    induction F with
    | zero => intro x; rfl
    | succ F ih =>
      intro x
      rw [below_succ', below_succ', he]
      congr 1
      exact List.flatMap_congr fun c _ => ih c
  unfold BelowOf; rw [key, he]

/-- **The nodes below the node and the map of a form after appended nodes**: fresh nodes of the step and the nodes
below the old node and map. -/
def StepBelow (s R : Record) (f f' : BVForm) : Prop :=
  ∃ Fn Fm : List ℕ, Fn.Nodup ∧ Fm.Nodup ∧ (∀ x ∈ Fn ++ Fm, s.exprs.length ≤ x ∧ x < R.exprs.length) ∧
    (BelowOf R f'.node).Perm (Fn ++ BelowOf s f.node) ∧ (BelowOf R f'.map).Perm (Fm ++ BelowOf s f.map)

theorem StepBelow.refl (s : Record) (f : BVForm) : StepBelow s s f f :=
  ⟨[], [], List.nodup_nil, List.nodup_nil, by simp, by simp, by simp⟩

theorem StepBelow.trans {s₁ s₂ s₃ : Record} {f₁ f₂ f₃ : BVForm} (h₁ : StepBelow s₁ s₂ f₁ f₂)
    (h₂ : StepBelow s₂ s₃ f₂ f₃) (l₁₂ : s₁.exprs.length ≤ s₂.exprs.length)
    (l₂₃ : s₂.exprs.length ≤ s₃.exprs.length) : StepBelow s₁ s₃ f₁ f₃ := by
  obtain ⟨A, B, nA, nB, hAB, pA, pB⟩ := h₁
  obtain ⟨C, D, nC, nD, hCD, pC, pD⟩ := h₂
  refine ⟨C ++ A, D ++ B, List.nodup_append.mpr ⟨nC, nA, fun a ha b hb e => ?_⟩,
    List.nodup_append.mpr ⟨nD, nB, fun a ha b hb e => ?_⟩, fun x hx => ?_, ?_, ?_⟩
  · have := (hCD a (List.mem_append_left _ ha)).1; have := (hAB b (List.mem_append_left _ hb)).2; omega
  · have := (hCD a (List.mem_append_right _ ha)).1; have := (hAB b (List.mem_append_right _ hb)).2; omega
  · simp only [List.mem_append] at hx
    rcases hx with (h | h) | (h | h)
    · have := hCD x (List.mem_append_left _ h); omega
    · have := hAB x (List.mem_append_left _ h); omega
    · have := hCD x (List.mem_append_right _ h); omega
    · have := hAB x (List.mem_append_right _ h); omega
  · exact (pC.trans (List.Perm.append_left C pA)).trans (List.Perm.of_eq (List.append_assoc C A _).symm)
  · exact (pD.trans (List.Perm.append_left D pB)).trans (List.Perm.of_eq (List.append_assoc D B _).symm)

end SymPlGH.Paper.Section14Record
