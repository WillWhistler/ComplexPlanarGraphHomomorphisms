module

public import SymPlGH.Paper.Section14RecordNodesShadedLeafPipe
public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeafCoveredOp

/-!
# The duals written by the pipeline of the shaded doubled leaf (Lemma 14.39 (b))

After the strings and the normal forms (`Record.slProgram`), the shaded doubled leaf writes only letters and the duals
of single nodes (`Record.slOp_progAdds`): of the items of the face `W` it rotates past, of the entries of the contours
of the closed trees it retires, of their removed crossings, and of the output list of the leaf
(`Record.slDualNodes`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item

/-- **The nodes whose duals the pipeline of the shaded doubled leaf writes**: those of the items of `W` it rotates
past, of the entries of the contours of the two closed trees, of the removed crossings and of the output list. -/
def Record.slDualNodes (r : Record) (d : ℕ) (a : ℕ) : Prop :=
  (∃ it ∈ r.slY₀ d ++ r.slA d ++ r.slSegR d, it.node = a) ∨
    (∃ x ∈ (r.slTu₀ d).clearStubs.contour ++ (r.slTh₀ d).clearStubs.contour ++ (r.slTh₀ d).contour ++
      r.slCfine d ++ r.slV d, x.1 = a) ∨
    ∃ x ∈ r.slStubs d, x.2.1 = a

theorem slItemFlag_node (r : Record) (it : RItem) : (r.slItemFlag it).1 = it.node := by
  unfold Record.slItemFlag; split <;> rfl

section Prog

variable {K : RecordKit} {Kt : OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}
  (ops : KitFormOps K Kt letters bank Gen) (scale : ℕ → ℕ) (r : Record) (d N : ℕ)

theorem Record.slRf₂_progAdds : ProgAdds (r.slProgram d) (r.slRf₂ ops d).1.program (r.slDualNodes d) := by
  have hm : ∀ (l : List RItem) a, (∃ x ∈ l.map r.slItemFlag, x.1 = a) → ∃ it ∈ l, it.node = a := by
    intro l a ⟨x, hx, h⟩
    obtain ⟨it, hit, rfl⟩ := List.mem_map.mp hx
    exact ⟨it, hit, by rw [← slItemFlag_node]; exact h⟩
  unfold Record.slRf₂
  refine ((slRotItems_progAdds ops _ (r.slRf₀ d)).mono fun a ha => ?_).trans
    ((slRotItems_progAdds ops _ _).mono fun a ha => ?_)
  · obtain ⟨it, hit, h⟩ := hm _ a ha
    exact .inl ⟨it, by simp [hit], h⟩
  · obtain ⟨it, hit, h⟩ := hm _ a ha
    exact .inl ⟨it, by simp [hit], h⟩

theorem Record.slRf₃_progAdds : ProgAdds (r.slProgram d) (r.slRf₃ ops scale d N).1.program (r.slDualNodes d) := by
  refine (Record.slRf₂_progAdds ops r d).trans ((slRetire_progAdds ops scale _ _ _ N _ _ _ _ _).mono fun a ha => ?_)
  rcases ha with ⟨x, hx, h⟩ | ⟨x, hx, h⟩ | ⟨C, hC, x, hx, h⟩ | ⟨x, hx, h⟩
  · exact .inr (.inl ⟨x, by simp [hx], h⟩)
  · exact .inr (.inr ⟨x, hx, h⟩)
  · cases hC; exact .inr (.inl ⟨x, by simp [hx], h⟩)
  · exact .inr (.inl ⟨x, by simp [hx], h⟩)

/-- **Away from the final digon the pipeline writes only letters and duals of the nodes of `slDualNodes`.** -/
theorem Record.slCl_progAdds : ProgAdds (r.slProgram d) (r.slCl ops scale d N).1.program (r.slDualNodes d) := by
  refine (Record.slRf₃_progAdds ops scale r d N).trans (((slRotItems_progAdds ops _ _).mono fun a ha => ?_).trans
    ((slStubCloses_progAdds _ _ _).mono fun a ha => ?_))
  · obtain ⟨x, hx, h⟩ := ha
    obtain ⟨it, hit, rfl⟩ := List.mem_map.mp hx
    exact .inl ⟨it, by simp [hit], by rw [← slItemFlag_node]; exact h⟩
  · obtain ⟨x, hx, h⟩ := ha
    unfold Record.slStubsH at hx
    exact .inr (.inr ⟨x, (List.mem_filter.mp hx).1, h⟩)

/-- **In the final digon the pipeline writes only letters and duals of the nodes of `slDualNodes`.** -/
theorem Record.slFinal_progAdds (N' : ℕ) :
    ProgAdds (r.slProgram d) (slRetire ops scale (!r.graph.slSide d) (r.slHubTree d) (r.slTh₀ d) N' (r.slStubs d)
      (r.slTh₀ d).contour 0 none (r.slRf₃ ops scale d N)).1.program (r.slDualNodes d) := by
  refine (Record.slRf₃_progAdds ops scale r d N).trans ((slRetire_progAdds ops scale _ _ _ _ _ _ _ _ _).mono
    fun a ha => ?_)
  rcases ha with ⟨x, hx, h⟩ | ⟨x, hx, h⟩ | ⟨C, hC, -⟩ | ⟨x, hx, h⟩
  · exact .inr (.inl ⟨x, by simp [hx], h⟩)
  · exact .inr (.inr ⟨x, hx, h⟩)
  · cases hC
  · exact .inr (.inl ⟨x, by simp [hx], h⟩)

end Prog

end SymPlGH.Paper.Section14Record
