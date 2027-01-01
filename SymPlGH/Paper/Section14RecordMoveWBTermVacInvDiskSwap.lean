module

public import SymPlGH.Paper.Section14RecordMoveWBTermVacInvSwap

/-!
# The unshaded bigon on records: the disk step replaces the content by an applied form (Theorem 14.10)

The nodes of the emitted vector refer backwards, to the map `J` of the old form once as an argument and otherwise to
one another, and end in `G` applied to the base vector (`vacDiskNodes_refs`); so the disk step is a replacement by an
applied form (`vacDisk_applySwap`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item

section Nodes

variable {K : RecordKit} {Kt : OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}

theorem vacDiskNodes_refs (ops : KitFormOps K Kt letters bank Gen) (uTag n j pA pAd pB : ℕ) (R : Option ℕ)
    (hj : j < n) :
    (∀ k (hk : k < (vacDiskNodes ops uTag n j pA pAd pB R).length),
        ∀ c ∈ (vacDiskNodes ops uTag n j pA pAd pB R)[k].refs, c < n + k) ∧
      (∃ X : List ℕ, ((vacDiskNodes ops uTag n j pA pAd pB R).flatMap ENode.argRefs).Perm (j :: X) ∧ X.Nodup ∧
        ∀ x ∈ X, n ≤ x ∧ x ≠ vacDiskNode n R ∧ x ≠ vacDiskMap n R) ∧
      (vacDiskNodes ops uTag n j pA pAd pB R).flatMap ENode.mapRefs = [vacDiskMap n R] ∧
      (vacDiskNodes ops uTag n j pA pAd pB R).length = vacDiskNode n R - n + 1 ∧ n ≤ vacDiskMap n R ∧
      vacDiskMap n R < vacDiskNode n R ∧ n ≤ vacDiskNode n R ∧
      (vacDiskNodes ops uTag n j pA pAd pB R)[vacDiskNode n R - n]? =
        some (.apply (vacDiskMap n R) (vacDiskNode n R - 1)) := by
  rcases R with _ | b
  · refine ⟨fun k hk c hc => ?_, ⟨[n + 1, n, n + 2, n + 4], ?_, by simp, by simp [vacDiskNode, vacDiskMap]⟩,
      by simp [vacDiskNodes, ENode.mapRefs, vacDiskMap], by simp [vacDiskNodes, vacDiskNode], by simp [vacDiskMap],
      by simp [vacDiskMap, vacDiskNode], by simp [vacDiskNode], by simp [vacDiskNodes, vacDiskNode, vacDiskMap]⟩
    · simp only [vacDiskNodes, List.length_cons, List.length_nil] at hk
      rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5) with rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp [vacDiskNodes, ENode.refs] at hc <;> omega
    · simp only [vacDiskNodes, List.flatMap_cons, List.flatMap_nil, ENode.argRefs, ENode.refs, List.cons_append,
        List.nil_append, List.append_nil]
      exact List.Perm.refl _
  · refine ⟨fun k hk c hc => ?_, ⟨[n, n + 1, n + 3, n + 2, n + 4, n + 6], ?_, by simp, by simp [vacDiskNode, vacDiskMap]⟩,
      by simp [vacDiskNodes, ENode.mapRefs, vacDiskMap], by simp [vacDiskNodes, vacDiskNode], by simp [vacDiskMap],
      by simp [vacDiskMap, vacDiskNode], by simp [vacDiskNode], by simp [vacDiskNodes, vacDiskNode, vacDiskMap]⟩
    · simp only [vacDiskNodes, List.length_cons, List.length_nil] at hk
      rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7) with
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [vacDiskNodes, ENode.refs] at hc <;> omega
    · simp only [vacDiskNodes, List.flatMap_cons, List.flatMap_nil, ENode.argRefs, ENode.refs, List.cons_append,
        List.nil_append, List.append_nil]
      exact List.perm_middle (l₁ := [n, n + 1])

/-- **The disk step is a replacement by an applied form.** -/
theorem vacDisk_applySwap (ops : KitFormOps K Kt letters bank Gen) (uTag pA fi : ℕ) (fm : BVForm) (s : Record)
    (hfi : fi < s.faces.length) (hc : (s.faces.getD fi ([], [], 0)).2.2 = fm.node) (hmem : fm ∈ s.forms)
    (hj : fm.map < s.exprs.length) :
    s.ApplySwap (vacDiskStep ops uTag pA fi fm s) fi fm
      ⟨vacDiskNode s.exprs.length fm.right, fm.right, none, vacDiskMap s.exprs.length fm.right⟩
      (vacDiskNodes ops uTag s.exprs.length fm.map pA s.program.length (s.program.length + 1) fm.right) := by
  obtain ⟨hp, he, hf⟩ := vacDiskStep_parts ops uTag pA fi fm s
  obtain ⟨-, ⟨X, hX, hXn, hXb⟩, hmr, hlen, hm₁, hm₂, hn₁, happ⟩ :=
    vacDiskNodes_refs ops uTag s.exprs.length fm.map pA s.program.length (s.program.length + 1) fm.right hj
  have hlen' : (vacDiskStep ops uTag pA fi fm s).exprs.length = s.exprs.length +
      (vacDiskNodes ops uTag s.exprs.length fm.map pA s.program.length (s.program.length + 1) fm.right).length := by
    rw [he, List.length_append]
  refine ⟨⟨_, hp⟩, he, ?_, hf, hfi, hc, hmem, ⟨hn₁, ?_⟩, ⟨hm₁, ?_⟩, Nat.ne_of_gt hm₂, ⟨X, hX, hXn, hXb⟩, hmr, ?_⟩
  · simp [vacDiskStep, Record.vacSetForm, Record.vacSetContent, Record.pushExprs_forms, Record.vacPushWords]
  · dsimp only; rw [hlen', hlen]; omega
  · dsimp only; rw [hlen', hlen]; omega
  · refine ⟨vacDiskNode s.exprs.length fm.right - 1, ?_⟩
    rw [he, List.getElem?_append_right hn₁]
    exact happ

end Nodes

end SymPlGH.Paper.Section14Record
