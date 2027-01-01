module

public import SymPlGH.Even.Direct.OldSteps
public import SymPlGH.Even.Direct.OwnerForm
public import SymPlGH.Even.Direct.PassageAlgebra

/-!
# The old vacua and the cups of the old owners through a writer with old steps

See Section 14. A writer with old steps renames the non-physical nodes
and adds grouping junctions on old words (`OldSteps`). A renamed node keeps its label, its port flags and its recipe,
and the word program only extends; a grouping junction is no vacuum, and the two factors of its tensor are identities.
So the old vacua keep their form with one port read forward (`OldSteps.vacPorts`), and the cups of the tensor of an old
owner keep reading old words (`OldSteps.cupsOld`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner

namespace ReplayTable

variable {K : Type} [Field K] [StarRing K] {T : ReplayTable K}

/-- **The old vacua keep their form through a writer with old steps** (for Lemma 14.13): every
non-physical vacuum node after
the step is a vacuum label with one port read forward, when this holds before the step. -/
theorem OldSteps.vacPorts {ws : WordProgram} {e₀ : ℕ} {σ : ℕ → ℕ} {m m' : Macro} (h : T.OldSteps ws e₀ σ m m')
    (vac : ∀ v ∈ T.nonPhys m.2.2, T.VacuumNode v → ∃ ω r, v = (.inl ω, [(r, false)])) :
    ∀ v ∈ T.nonPhys m'.2.2, T.VacuumNode v → ∃ ω r, v = (.inl ω, [(r, false)]) := by
  obtain ⟨⟨J,e,hJ⟩,-⟩ := h
  intro v hv hvac
  rw [e] at hv
  rcases List.mem_append.mp hv with hv | hv
  · obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hv
    obtain ⟨s,l,hl,el⟩ := hvac
    obtain ⟨ω,r,rfl⟩ := vac u hu ⟨s,l,hl,by simpa [renameNode] using el⟩
    exact ⟨ω,σ r,by simp [renameNode]⟩
  · obtain ⟨w,ew,-⟩ := hJ v hv
    obtain ⟨s,l,-,el⟩ := hvac
    rw [ew] at el
    cases el

/-- **The cups of the tensor of an old owner keep reading old words through a writer with old
steps** (for Lemma 14.13): a renamed owner keeps its recipe, whose addresses lie in the word program
before the step, which the step only
extends; the tensor of a grouping junction has two identities. -/
theorem OldSteps.cupsOld {ws : WordProgram} {e₀ : ℕ} {σ : ℕ → ℕ} {m m' : Macro} (h : T.OldSteps ws e₀ σ m m')
    (wf : m.WellFormed)
    (cups : ∀ v ∈ T.nonPhys m.2.2, ∀ vb va J₀, v.1 = .inr (.comp (.tensor vb va) J₀) →
      (∀ w, vb = .cup w → MagicBlocks.OnWord T.oldLetters (m.1.word w)) ∧
        ∀ w, va = .cup w → MagicBlocks.OnWord T.oldLetters (m.1.word w)) :
    ∀ v ∈ T.nonPhys m'.2.2, ∀ vb va J₀, v.1 = .inr (.comp (.tensor vb va) J₀) →
      (∀ w, vb = .cup w → MagicBlocks.OnWord T.oldLetters (m'.1.word w)) ∧
        ∀ w, va = .cup w → MagicBlocks.OnWord T.oldLetters (m'.1.word w) := by
  obtain ⟨⟨J,e,hJ⟩,more,ext,-⟩ := h
  intro v hv vb va J₀ hr
  rw [e] at hv
  rcases List.mem_append.mp hv with hv | hv
  · obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hv
    have hr' : u.1 = .inr (.comp (.tensor vb va) J₀) := by simpa [renameNode] using hr
    have within := wf.recipes u (List.mem_filter.mp hu).1 _ hr'
    obtain ⟨c₁,c₂⟩ := cups u hu vb va J₀ hr'
    refine ⟨fun w hw => ?_,fun w hw => ?_⟩
    · subst hw
      have lt : w < m.1.length := within.1.1
      rw [ext,WordProgram.word_append _ _ lt]
      exact c₁ w rfl
    · subst hw
      have lt : w < m.1.length := within.1.2
      rw [ext,WordProgram.word_append _ _ lt]
      exact c₂ w rfl
  · obtain ⟨w,ew,-⟩ := hJ v hv
    rw [ew] at hr
    simp only [junctionRecipe,Sum.inr.injEq,Expr.comp.injEq,Expr.tensor.injEq] at hr
    obtain ⟨⟨rfl,rfl⟩,-⟩ := hr
    exact ⟨fun w h => (by cases h),fun w h => (by cases h)⟩

end ReplayTable

end SymPlGH.Record.Direct
