module

public import SymPlGH.Problem.Marked.MarkedOrdinaryContractions
public import SymPlGH.Problem.Marked.MarkedTwoSidedReturn

/-!
# Same-shore neutral joins and trace caps

The two original terminal colours are contracted by a native
seam or by the adjacent COPY cap. The uncontracted boundary
intervals retain their order and their neutral currents.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.ResidueBoundaryGadget

open scoped Classical BigOperators

variable {l r a b n : ℕ} {P : Presentation l r} {R : ResiduePalette P}

private theorem snoc_as_append {S : Type} {n : ℕ} (xs : Fin n → S) (x : S) :
    Fin.snoc xs x = Fin.append xs (fun _ : Fin 1 => x) :=
  (Fin.append_right_eq_snoc xs (fun _ : Fin 1 => x)).symm

private theorem reverse_twice {S : Type} (xs : Fin n → S) :
    (xs ∘ Fin.rev) ∘ Fin.rev = xs := by
  funext i
  simp only [Function.comp_apply, Fin.rev_rev]

private theorem wrap_as_append {S : Type} (xs : Fin n → S) (x y : S) :
    Fin.cons x (Fin.snoc xs y) = Fin.append (Fin.cons x xs) (fun _ : Fin 1 => y) :=
  (Fin.cons_snoc_eq_snoc_cons x xs y).trans (snoc_as_append _ _)

private theorem wrap_first_two {S : Type} (xs : Fin n → S) (c : S) :
    Fin.append (fun _ : Fin 1 => c) (Fin.cons c xs) ∘
      Fin.cast (by omega : 2+n = 1+(n+1)) =
      Fin.append (fun _ : Fin 2 => c) xs := by
  calc
    _ = Fin.append (fun _ : Fin 1 => c) (Fin.append (fun _ : Fin 1 => c) xs) ∘
        Fin.cast (Nat.add_assoc 1 1 n) := by
      rw [Fin.cons_eq_append, Fin.append_cast_right]
      have one : Fin.cons c Fin.elim0 = (fun _ : Fin 1 => c) := by
        funext i
        fin_cases i
        rfl
      rw [one]
      funext i
      simp only [Function.comp_apply, Fin.cast_cast]
    _ = Fin.append (Fin.append (fun _ : Fin 1 => c) (fun _ : Fin 1 => c)) xs :=
      (Fin.append_assoc (fun _ : Fin 1 => c) (fun _ : Fin 1 => c) xs).symm
    _ = _ := by
      congr 1
      funext j
      fin_cases j <;> rfl

set_option backward.isDefEq.respectTransparency false in
/-- Close the two data endpoints across the cyclic cut, leaving
the whole middle word exposed. This also permits an empty middle. -/
theorem exists_neutralMarkedWrapTrace
    (side : Bool) {tags : Fin n → Bool}
    (G : ResidueBoundaryGadget R (Fin.cons side (Fin.snoc tags side)))
    (neutral : G.HasNeutralPorts) :
    ∃ T : ResidueBoundaryGadget R tags, T.HasNeutralPorts ∧
      ∀ pins, T.tensor pins = ∑ c : Fin l ⊕ Fin r, G.tensor (Fin.cons c (Fin.snoc pins c)) := by
  let G' : ResidueBoundaryGadget R (Fin.append (Fin.cons side tags) (fun _ : Fin 1 => side)) :=
    (wrap_as_append tags side side) ▸ G
  have gNeutral : G'.HasNeutralPorts := by
    intro i
    rw [castMarkedWord_current, ← congrFun (wrap_as_append tags side side) i]
    exact neutral i
  obtain ⟨H, hNeutral, moved⟩ := G'.exists_neutralMarkedRotateBlocks gNeutral
  let e : 2+n = 1+(n+1) := by omega
  let E : ResidueBoundaryGadget R (Fin.append (fun _ : Fin 2 => side) tags) :=
    (wrap_first_two tags side) ▸ H.castMarkedBoundary e
  have eNeutral : E.HasNeutralPorts := by
    intro i
    rw [castMarkedWord_current, castMarkedBoundary_current, ← congrFun (wrap_first_two tags side) i]
    exact hNeutral (Fin.cast e i)
  obtain ⟨T, tNeutral, closed⟩ := E.exists_neutralMarkedCapInitial side eNeutral
  refine ⟨T,tNeutral,?_⟩
  intro pins
  rw [closed, capInitialTensor]
  apply Finset.sum_congr rfl
  intro c _
  simp only [E, castMarkedWord_tensor, castMarkedBoundary_tensor]
  have split : Fin.append (fun _ : Fin 2 => c) pins ∘ Fin.cast e.symm =
      Fin.append (fun _ : Fin 1 => c) (Fin.cons c pins) := by
    funext i
    have h := congrFun (wrap_first_two pins c) (Fin.cast e.symm i)
    simpa only [Function.comp_apply, Fin.cast_cast, Fin.cast_eq_self] using h.symm
  rw [split,moved]
  dsimp only [G']
  rw [castMarkedWord_tensor, ← wrap_as_append]

end SymPlGH.TwoSorted.ResidueBoundaryGadget
