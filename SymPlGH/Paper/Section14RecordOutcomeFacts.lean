module

public import SymPlGH.Paper.Section14RecordPlusRunInv

/-!
# The closed record at the end of the run (Lemma 14.23)

At a closed record that keeps the invariants of the run (`RunInv`) and of the expansion (`PlusInv`), the content of
the plane is a well-typed, covered node of the expressions, a box on the empty string: its address lies on the
expressions, and its value has the empty source and the empty target (`outcome_facts`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner

theorem length_legsFrom (K : RecordKit) (ws : WordProgram) :
    ∀ (acc : List (Option (List Item × List Item))) (es : List ENode),
      (legsFrom K ws acc es).length = acc.length + es.length
  | acc, [] => by simp [legsFrom]
  | acc, e :: rest => by
    simp only [legsFrom]
    rw [length_legsFrom K ws _ rest]
    simp
    omega

/-- A node of the expressions with items lies on the expressions. -/
theorem lt_of_exprLegs_eq_some (K : RecordKit) (r : Record) {i : ℕ} {x : List Item × List Item}
    (h : r.exprLegs K i = some x) : i < r.exprs.length := by
  by_contra hi
  have hlen := length_legsFrom K r.program [] r.exprs
  simp only [List.length_nil, Nat.zero_add] at hlen
  simp only [Record.exprLegs, List.getD_eq_getElem?_getD] at h
  rw [List.getElem?_eq_none (by omega)] at h
  simp at h

variable {Pd : PlusData} (Cat : PlusCatalogue Pd) (K : RecordKit)

/-- **The closed record at the end of the run**: it is well typed and covered by the catalogue, the content of the
plane lies on the expressions, and its value is a box on the empty string. -/
theorem outcome_facts {r : Record} {root : ℕ} (h : RunInv K r) (hp : PlusInv Cat K r) (hcl : r.IsClosed root) :
    r.WellTyped K ∧ r.Covered Cat K ∧ r.rootNode < r.exprs.length ∧
      (nodeValue K r r.rootNode).src = [] ∧ (nodeValue K r r.rootNode).tgt = [] := by
  obtain ⟨-, -, -, hfaces⟩ := hcl
  have hroot : r.rootNode = root := by simp [Record.rootNode, hfaces]
  obtain ⟨its, hlegs, hforall⟩ := h.contentItems ([], [], root) (by rw [hfaces]; exact List.mem_singleton_self _)
  have hits : its = [] := by
    simp only [Record.faceReading, List.reverse_nil, List.flatten_nil] at hforall
    exact List.forall₂_nil_left_iff.1 hforall
  subst hits
  simp only [List.flatten_nil] at hlegs
  have hlt : root < r.exprs.length := lt_of_exprLegs_eq_some K r hlegs
  obtain ⟨src, tgt, hl, hs, ht, -⟩ := h.typed root hlt
  rw [hlegs] at hl
  simp only [Option.some.injEq, Prod.mk.injEq] at hl
  obtain ⟨rfl, rfl⟩ := hl
  refine ⟨h.typed, hp.covered, hroot ▸ hlt, ?_, ?_⟩
  · rw [hroot, ← hs]; simp [itemsWord]
  · rw [hroot, ← ht]; simp [itemsWord]

end SymPlGH.Paper.Section14Record
