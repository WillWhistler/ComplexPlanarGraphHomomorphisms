module

public import SymPlGH.Decision.Compile.Bal.Univ.Joint

/-!
# The checks of the symmetry in a model

See Lemma 43.1. In a model of a shape whose flat matrices pass the checks
of the symmetry (`Shape.SymChecks`) and the map tests, both sides of every identity of the symmetry
(`Shape.symPairs`) are well-typed diagram expressions with the same value (`Model.symPairs_eq`): the
symbolic values read the model (`Model.eval_stv`) and the reading is injective.
-/

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Compile.Bal

open CategoryTheory MonoidalCategory SymPlGH.Decision.Spaces SymPlGH.Decision.Spaces.Words
open SymPlGH.Decision.Compile SymPlGH.Decision.Run SymPlGH.Decision.RealTest Univ

namespace Shape

/-- Every list of flat matrices is the value of the unknown matrices at some environment. -/
theorem exists_env_mvar (s : Shape) (A : ℕ → FM) : ∃ y : ℕ → ℝ, ∀ k, SM.eval y (s.mvar k) = s.mat A k := by
  obtain ⟨Lu, -, hu⟩ := exists_reals (fun n : Fin s.nU =>
    s.mat A (Nat.unpair n).1 (Nat.unpair (Nat.unpair n).2).1 (Nat.unpair (Nat.unpair n).2).2)
  refine ⟨prepend Lu (fun _ => 0), fun k => ?_⟩
  rw [eval_mvar]
  refine Boxed.ext (boxed_fbox _ _ _) (boxed_fbox _ _ _) fun i hi j hj => ?_
  simp only [fbox, hi, hj, and_self, ite_true]
  rw [hu (fun _ => 0) ⟨_, s.pair_lt_nU hi hj⟩]
  simp [mat, fbox, hi, hj]

end Shape

namespace Model

variable {s : Shape} {A : ℕ → FM} (M : Model s A)

/-- **The identities of the symmetry hold in the model.** -/
theorem symPairs_eq (hS : M.SlotsRead) (hsym : s.SymChecks A) (hok : s.SymShapeOK) :
    ∀ q ∈ s.symPairs, ∃ (U V : Word s.Sym) (f : real M.D U ⟶ real M.D V),
      (decT q.1).bind M.tv = some ⟨U, V, f⟩ ∧ (decT q.2).bind M.tv = some ⟨U, V, f⟩ := by
  intro q hq
  obtain ⟨y, hM⟩ := s.exists_env_mvar A
  have hall := hsym y s.mvar hM
  have hF : (s.symOne s.mvar q).Holds y := by
    apply hall
    unfold Shape.symF
    rw [ite_of_not (by rw [hok.nsym]; decide), ite_of ⟨hok.nsym, hok.two⟩]
    exact List.mem_map.2 ⟨q, hq, rfl⟩
  have key : ∀ t : List ℕ, oevS y (s.stvTok s.mvar t) =
      (M.rdV ((decT t).bind M.tv)).map fun r =>
        ((encW (wN r.1), s.sl r.1), (encW (wN r.2.1), s.sl r.2.1), r.2.2) := by
    intro t
    rw [Shape.stvTok_eq, Shape.oevS_map_encE]
    generalize decT t = o
    rcases o with _ | u
    · rw [Option.bind_none, Option.bind_none]; rfl
    · rw [Option.bind_some, Option.bind_some]
      have h := M.eval_stv hM hS u
      have : oevS y (s.stv s.mvar u) = Model.evS y (s.stv s.mvar u) := rfl
      rw [this, h]
  have k1 := key q.1
  have k2 := key q.2
  unfold Shape.symOne at hF
  revert hF k1 k2
  generalize s.stvTok s.mvar q.1 = o1
  generalize s.stvTok s.mvar q.2 = o2
  generalize (decT q.1).bind M.tv = m1
  generalize (decT q.2).bind M.tv = m2
  intro hF k1 k2
  rcases o1 with _ | ⟨U₁, V₁, S⟩
  · exact absurd hF (by rcases o2 with _ | _ <;> exact id)
  rcases o2 with _ | ⟨U₂, V₂, T⟩
  · exact absurd hF id
  rcases m1 with _ | ⟨U, V, f⟩
  · simp [oevS, rdV] at k1
  rcases m2 with _ | ⟨U', V', g⟩
  · simp [oevS, rdV] at k2
  simp only [oevS, rdV, Option.map_some, Option.some.injEq, Prod.mk.injEq] at k1 k2
  obtain ⟨rfl, rfl, hS1⟩ := k1
  obtain ⟨rfl, rfl, hS2⟩ := k2
  simp only [Shape.eqOne] at hF
  split_ifs at hF with hw
  · obtain ⟨hU, hV⟩ := hw
    have hU' : U = U' := s.encW_wN_inj.1 hU
    have hV' : V = V' := s.encW_wN_inj.1 hV
    subst hU' hV'
    rw [holds_eqF, hS1, hS2] at hF
    have b1 := M.r.boxed f
    have b2 := M.r.boxed g
    simp only [BoxL, M.ol_real, M.szL_r (Shape.inner_sl _)] at b1 b2
    rw [fbox_of_boxed b1, fbox_of_boxed b2] at hF
    have hfg : f = g := M.r.read_injective hF
    subst hfg
    exact ⟨U, V, f, rfl, rfl⟩
  · exact absurd hF id

end Model

end SymPlGH.Decision.Compile.Bal
