module

public import SymPlGH.Problem.Projecting.ProjectingSpiderFullPortPatch
public import SymPlGH.Problem.Projecting.ProjectingSpiderChainGraph

/-!
# Private vertices of the full spider patch

The full local patch uses one private vertex at zero legs and `k - 1`
at positive leg counts. These are exactly the chain graph's private
indices for any ordered leg list of length `k`.
-/

@[expose] public section

namespace SymPlGH.ProjectingSpider

/-- The full patch's private vertices have the chain index type. -/
noncomputable def fullSpiderPrivateEquiv (k : ℕ) :
    FullSpiderPrivate k ≃ Fin (if k = 0 then 1 else k - 1) := by
  classical
  by_cases hk : k = 0
  · subst k
    change (Fin 0 ⊕ Unit) ≃ Fin 1
    refine ⟨(fun x => match x with
      | .inl i => i.elim0
      | .inr _ => 0), (fun _ => .inr ()), ?_, ?_⟩
    · intro x
      cases x with
      | inl i => exact i.elim0
      | inr u => cases u; rfl
    · intro i
      fin_cases i
      rfl
  · haveI : IsEmpty (ZeroExtra k) := by
      unfold ZeroExtra
      rw [ite_eq_right hk]
      infer_instance
    let h : FullSpiderPrivate k ≃ Fin (k - 1) := {
      toFun := fun x => match x with
        | .inl i => i
        | .inr z => isEmptyElim z
      invFun := Sum.inl
      left_inv := by
        intro x
        cases x with
        | inl i => rfl
        | inr z => exact isEmptyElim z
      right_inv := by intro i; rfl
    }
    exact h.trans (finCongr (ite_eq_right hk).symm)

/-- Reindex private patch vertices by an actual right-vertex leg list. -/
noncomputable def fullSpiderPrivateChainEquiv
    {R E : Type} [Fintype R] (legs : R → List E) (u : R) (k : ℕ)
    (hk : (legs u).length = k) :
    FullSpiderPrivate k ≃ Fin (chainInternalCount legs u) := by
  have hcount : (if k = 0 then 1 else k - 1) = chainInternalCount legs u := by
    simp [chainInternalCount, hk]
  exact (fullSpiderPrivateEquiv k).trans (finCongr hcount)


/-- The first private vertices of the full spider are numbered by their index. -/
theorem fullSpiderPrivateEquiv_inl (k : ℕ) (hk : k ≠ 0)
    (i : Fin (k - 1)) :
    (fullSpiderPrivateEquiv k (.inl i)).val = i.val := by
  simp only [fullSpiderPrivateEquiv, dite_eq_right hk]
  change ((finCongr (ite_eq_right hk).symm) i).val = i.val
  rfl


/-- The private chain equivalence keeps the index of a chain vertex. -/
theorem fullSpiderPrivateChainEquiv_inl
    {R E : Type} [Fintype R] (legs : R → List E) (u : R) (k : ℕ)
    (hk : (legs u).length = k) (hne : k ≠ 0)
    (i : Fin (k - 1)) :
    ((fullSpiderPrivateChainEquiv legs u k hk) (.inl i)).val = i.val := by
  unfold fullSpiderPrivateChainEquiv
  exact fullSpiderPrivateEquiv_inl k hne i

end SymPlGH.ProjectingSpider
