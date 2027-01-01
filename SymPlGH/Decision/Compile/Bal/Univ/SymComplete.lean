module

public import SymPlGH.Decision.Compile.Bal.Univ.SymModel

/-!
# The checks of the symmetry from identities in a model

Lemma 43.1, completeness direction: if both sides of every identity
of the symmetry (`Shape.symPairs`) are well-typed expressions with the same value in some model of
the shape, the flat matrices pass the checks of the symmetry (`Shape.symChecks_of_model`). This is
the converse of `Model.symPairs_eq`.
-/

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Compile.Bal

open CategoryTheory MonoidalCategory SymPlGH.Decision.Spaces SymPlGH.Decision.Spaces.Words
open SymPlGH.Decision.Compile SymPlGH.Decision.Run SymPlGH.Decision.RealTest Univ

namespace Shape

variable {s : Shape} {A : ℕ → FM}

/-- **Identities of the symmetry in a model give the checks of the symmetry.** -/
theorem symChecks_of_model (M : Model s A) (hS : M.SlotsRead) (hok : s.SymShapeOK)
    (h : ∀ q ∈ s.symPairs, ∃ (U V : Word s.Sym) (f : real M.D U ⟶ real M.D V),
      (decT q.1).bind M.tv = some ⟨U, V, f⟩ ∧ (decT q.2).bind M.tv = some ⟨U, V, f⟩) :
    s.SymChecks A := by
  obtain ⟨y, hM⟩ := s.exists_env_mvar A
  refine (symF_iff hM).1 fun φ hφ => ?_
  unfold symF at hφ
  rw [ite_of_not (by rw [hok.nsym]; decide), ite_of ⟨hok.nsym, hok.two⟩] at hφ
  obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hφ
  obtain ⟨U, V, f, h1, h2⟩ := h q hq
  have key : ∀ t : List ℕ, (decT t).bind M.tv = some ⟨U, V, f⟩ →
      ∃ S, s.stvTok s.mvar t = some ((encW (wN U), s.sl U), (encW (wN V), s.sl V), S) ∧
        SM.eval y S = M.r.read f := by
    intro t ht
    rw [stvTok_eq]
    revert ht
    generalize decT t = o
    rcases o with _ | u
    · intro ht; rw [Option.bind_none] at ht; exact absurd ht (by simp)
    · intro ht
      rw [Option.bind_some] at ht ⊢
      have he := M.eval_stv hM hS u
      rw [ht] at he
      revert he
      generalize s.stv s.mvar u = o'
      intro he
      rcases o' with _ | ⟨U', V', S⟩
      · simp [Model.evS, Model.rdV] at he
      · simp only [Model.evS, Model.rdV, Option.map_some, Option.some.injEq, Prod.mk.injEq] at he
        obtain ⟨rfl, rfl, hS'⟩ := he
        exact ⟨S, rfl, hS'⟩
  obtain ⟨S, hS1, e1⟩ := key q.1 h1
  obtain ⟨T, hT1, e2⟩ := key q.2 h2
  unfold symOne
  rw [hS1, hT1]
  simp only [eqOne, and_self, ite_true]
  rw [holds_eqF, e1, e2]

end Shape

end SymPlGH.Decision.Compile.Bal
