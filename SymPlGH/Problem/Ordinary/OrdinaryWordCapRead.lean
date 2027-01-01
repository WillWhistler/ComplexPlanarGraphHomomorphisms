module

public import SymPlGH.Problem.Ordinary.OrdinaryWordReadOperations

/-!
# The product chart under a same-code cap

The physical COPY closure pairs two adjacent legs. It reads
the ordinary identity on their supported code. Colours outside
the code contribute zero to the exact contraction.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open Matrix
open scoped Classical BigOperators

variable {b : ℕ} {S C X K : Type} {Code : S → Type}
  (coordinates : ∀ s, Code s ↪ C) (chart : ∀ s, Matrix (Fin 1 → X) (Code s) ℂ)
  [Fintype C] [Fintype X] [Field K] (embed : K →+* ℂ)

/-- Capping the first two pins of a tensor supported on a word with a repeated leading site gives a
    tensor supported on the remaining word. -/
theorem ordinaryWordSupported_capInitial (s : S) (word : Fin b → S)
    (f : (Fin (2+b) → C) → K)
    (support : OrdinaryWordSupported coordinates (Fin.append (fun _ : Fin 2 => s) word) f) :
    OrdinaryWordSupported coordinates word (capInitialTensor f) := by
  intro pins outside
  unfold capInitialTensor
  apply Finset.sum_eq_zero
  intro c _
  exact support _ (fun mem => outside ((mem_range_ordinaryWordCoordinates_append coordinates _ word _ pins).mp mem).2)

/-- Closing a pair of adjacent native ports is the ordinary
same-code cap under the shared product chart. -/
theorem ambientOrdinaryWordRead_capInitial (s : S) (word : Fin b → S)
    (real : ∀ p i, star (chart s p i) = chart s p i) (unit : (chart s)ᴴ * chart s = 1)
    (f : (Fin (2+b) → C) → K)
    (support : OrdinaryWordSupported coordinates (Fin.append (fun _ : Fin 2 => s) word) f) :
    capInitialTensor (ambientOrdinaryWordRead coordinates chart embed (Fin.append (fun _ : Fin 2 => s) word) f) =
      ambientOrdinaryWordRead coordinates chart embed word (capInitialTensor f) := by
  funext pins
  let P := ordinaryAmbientWordChart coordinates chart (fun _ : Fin 2 => s)
  let T := ordinaryAmbientWordChart coordinates chart word
  let M : Matrix (Fin 2 → C) (Fin b → C) ℂ :=
    Matrix.of fun p q => embed (f (Fin.append p q))
  let L := T * Mᵀ
  have read (u : X) :
      ambientOrdinaryWordRead coordinates chart embed (Fin.append (fun _ : Fin 2 => s) word)
        f (Fin.append (fun _ => u) pins) = (L * Pᵀ) pins (fun _ => u) := by
    rw [ambientOrdinaryWordRead_append_matrix]
    change (P * M * Tᵀ) (fun _ => u) pins = (T * Mᵀ * Pᵀ) pins (fun _ => u)
    change (P * M * Tᵀ)ᵀ pins (fun _ => u) = _
    rw [Matrix.transpose_mul,Matrix.transpose_mul,Matrix.transpose_transpose,Matrix.mul_assoc]
  have diag (p : Fin 2 → C) :
      (∑ u : X, P (fun _ => u) p) = if p 0 = p 1 ∧ p 0 ∈ Set.range (coordinates s) then 1 else 0 := by
    simp only [P,ordinaryAmbientWordChart,Matrix.of_apply,Fin.prod_univ_two]
    exact ordinaryAmbientSiteChart_contract (coordinates s) (chart s) real unit (p 0) (p 1)
  have off (c : C) (outside : c ∉ Set.range (coordinates s)) : L pins (fun _ => c) = 0 := by
    change (T * Mᵀ) pins (fun _ => c) = 0
    rw [Matrix.mul_apply]
    apply Finset.sum_eq_zero
    intro y _
    have zero : f (Fin.append (fun _ : Fin 2 => c) y) = 0 := by
      apply support
      intro mem
      have onPair := ((mem_range_ordinaryWordCoordinates_append coordinates _ word _ y).mp mem).1
      exact outside ((mem_range_ordinaryWordCoordinates coordinates _ _).mp onPair 0)
    simp only [M,Matrix.transpose_apply,Matrix.of_apply,zero,map_zero,mul_zero]
  unfold capInitialTensor
  simp_rw [read]
  calc
    _ = ∑ p : Fin 2 → C, L pins p * (if p 0 = p 1 ∧ p 0 ∈ Set.range (coordinates s) then 1 else 0) := by
      simp only [Matrix.mul_apply,Matrix.transpose_apply]
      rw [Finset.sum_comm]
      simp_rw [← Finset.mul_sum,diag]
    _ = ∑ c : C, L pins (fun _ => c) := by
      let term (p : C × C) :=
        L pins (![p.1,p.2]) * (if p.1 = p.2 ∧ p.1 ∈ Set.range (coordinates s) then (1 : ℂ) else 0)
      calc
        _ = ∑ p, term p := by
          apply Fintype.sum_equiv (finTwoArrowEquiv C)
          intro p
          obtain ⟨⟨i,j⟩,rfl⟩ := (finTwoArrowEquiv C).symm.surjective p
          rw [Equiv.apply_symm_apply]
          rfl
        _ = _ := by
          rw [Fintype.sum_prod_type]
          apply Finset.sum_congr rfl
          intro i _
          rw [Finset.sum_eq_single i]
          · have tuple : (![i,i] : Fin 2 → C) = fun _ => i := by
              funext j
              fin_cases j <;> rfl
            by_cases mem : i ∈ Set.range (coordinates s)
            · simp only [term,tuple,mem,and_true,ite_true,mul_one]
            · simp only [term,mem,and_false,ite_false,mul_zero,off i mem]
          · intro j _ unequal
            simp only [term,Ne.symm unequal,false_and,ite_false,mul_zero]
          · simp
    _ = _ := by
      simp only [L,Matrix.mul_apply,Matrix.transpose_apply,M,Matrix.of_apply,ambientOrdinaryWordRead,
        map_sum,Finset.mul_sum]
      exact Finset.sum_comm

end SymPlGH.TwoSorted
