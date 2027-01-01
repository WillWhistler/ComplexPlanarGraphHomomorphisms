module

public import SymPlGH.Problem.Entrance.EntranceSeamIncidences
public import Mathlib.Data.List.OfFn

/-!
# Number the retained entrance pieces by original occurrence

The original vertex rows come first. Each printed original edge then
contributes its comparison and two bank source rows in physical order.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.NativeSourceOneRoster

variable {V E : Type} {nv ne : ℕ}

def midpointRoles : Fin 3 ≃ Unit ⊕ Bool :=
  finSumFinEquiv.symm.trans (Equiv.sumCongr finOneEquiv finTwoEquiv)

def edgeRoles : E × (Unit ⊕ Bool) ≃ E ⊕ (E × Bool) :=
  (Equiv.prodSumDistrib E Unit Bool).trans (Equiv.sumCongr (Equiv.prodPUnit _) (Equiv.refl _))

/-- Use the actual printed original vertex and edge enumerations. -/
def entrancePaidSiteNumber (vertex : Fin nv ≃ V) (edge : Fin ne ≃ E) :
    Fin (nv+ne*3) ≃ EntrancePaidSite V E :=
  finSumFinEquiv.symm.trans
    (Equiv.sumCongr vertex (finProdFinEquiv.symm.trans ((Equiv.prodCongr edge midpointRoles).trans edgeRoles)))

private theorem entrancePaidSiteNumber_vertex (vertex : Fin nv ≃ V) (edge : Fin ne ≃ E) (i : Fin nv) :
    entrancePaidSiteNumber vertex edge (Fin.castAdd (ne*3) i) = .inl (vertex i) := by
  unfold entrancePaidSiteNumber
  rw [Equiv.trans_apply,finSumFinEquiv_symm_apply_castAdd]
  rfl

private theorem entrancePaidSiteNumber_edge (vertex : Fin nv ≃ V) (edge : Fin ne ≃ E) (i : Fin ne) (j : Fin 3) :
    entrancePaidSiteNumber vertex edge (Fin.natAdd nv (finProdFinEquiv (i,j))) =
      Sum.inr (edgeRoles (edge i,midpointRoles j)) := by
  unfold entrancePaidSiteNumber
  simp only [Equiv.trans_apply,finSumFinEquiv_symm_apply_natAdd]
  change Sum.inr (edgeRoles (((Equiv.prodCongr edge midpointRoles) (finProdFinEquiv.symm (finProdFinEquiv (i,j)))))) = _
  rw [Equiv.symm_apply_apply]
  rfl

/-- List the same positions as the costed writer's three rows per edge. -/
theorem entrancePaidSiteNumber_rows {A : Type} (vertex : Fin nv ≃ V) (edge : Fin ne ≃ E)
    (read : EntrancePaidSite V E → A) :
    List.ofFn (read ∘ entrancePaidSiteNumber vertex edge) =
      (List.ofFn fun i => read (.inl (vertex i))) ++
        (List.ofFn fun i => [read (.inr (.inl (edge i))),read (.inr (.inr (edge i,false))),
          read (.inr (.inr (edge i,true)))]).flatten := by
  rw [List.ofFn_add]
  change (List.ofFn (fun i => read (entrancePaidSiteNumber vertex edge (Fin.castAdd (ne*3) i)))) ++
    (List.ofFn (fun i => read (entrancePaidSiteNumber vertex edge (Fin.natAdd nv i)))) = _
  have old : (fun i : Fin nv => read (entrancePaidSiteNumber vertex edge (Fin.castAdd (ne*3) i))) =
      fun i => read (.inl (vertex i)) := funext fun i => congrArg read (entrancePaidSiteNumber_vertex vertex edge i)
  rw [old,List.ofFn_mul]
  apply congrArg (fun rows : List (List A) => (List.ofFn fun i => read (.inl (vertex i))) ++ rows.flatten)
  apply congrArg List.ofFn
  funext i
  have writes (j : Fin 3) (bound : i.val*3+j.val < ne*3) :
      read (entrancePaidSiteNumber vertex edge (Fin.natAdd nv ⟨i.val*3+j.val,bound⟩)) =
        read (Sum.inr (edgeRoles (edge i,midpointRoles j))) := by
    have same : (⟨i.val*3+j.val,bound⟩ : Fin (ne*3)) = finProdFinEquiv (i,j) := by
      apply Fin.ext
      change i.val*3+j.val = j.val+3*i.val
      omega
    rw [same,entrancePaidSiteNumber_edge]
  simp only [writes]
  rfl

end SymPlGH.TwoSorted.NativeSourceOneRoster
