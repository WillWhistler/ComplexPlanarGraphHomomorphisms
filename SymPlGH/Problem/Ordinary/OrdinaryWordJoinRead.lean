module

public import SymPlGH.Problem.Ordinary.OrdinaryWordCapRead

/-!
# The product chart under a one-wire join

On the two coefficient arrays, a join is the cap of the two
final legs. The numerical port order puts those legs first and
retains the right exterior in reverse. Physical placement is
the ordered seam of the original two diagrams.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open scoped Classical BigOperators Matrix

variable {a b n m : ℕ} {S C X K : Type} {Code : S → Type}
  (coordinates : ∀ s, Code s ↪ C) (chart : ∀ s, Matrix (Fin 1 → X) (Code s) ℂ)

variable [Field K]

/-- Word support is preserved by reindexing the word and the tensor along the same equivalence. -/
theorem ordinaryWordSupported_reindex (order : Fin n ≃ Fin m)
    (word : Fin n → S) (f : (Fin n → C) → K)
    (support : OrdinaryWordSupported coordinates word f) :
    OrdinaryWordSupported coordinates (word ∘ order.symm) (fun x => f (x ∘ order)) := by
  intro x outside
  exact support _ (fun on => outside ((mem_range_ordinaryWordCoordinates_reindex coordinates order word x).mpr on))

/-- Juxtaposing tensors supported on two words gives a tensor supported on the concatenated word. -/
theorem ordinaryWordSupported_juxtapose
    (u : Fin a → S) (v : Fin b → S) (f : (Fin a → C) → K) (g : (Fin b → C) → K)
    (left : OrdinaryWordSupported coordinates u f) (right : OrdinaryWordSupported coordinates v g) :
    OrdinaryWordSupported coordinates (Fin.append u v) (juxtaposeBoundaryTensors f g) := by
  intro pins outside
  let x := pins ∘ Fin.castAdd b
  let y := pins ∘ Fin.natAdd a
  have pasted : Fin.append x y = pins := Fin.append_castAdd_natAdd
  change f x * g y = 0
  by_cases on : x ∈ Set.range (ordinaryWordCoordinates coordinates u)
  · have off : y ∉ Set.range (ordinaryWordCoordinates coordinates v) := by
      intro hy
      apply outside
      rw [← pasted]
      exact (mem_range_ordinaryWordCoordinates_append coordinates u v x y).mpr ⟨on,hy⟩
    rw [right _ off,mul_zero]
  · rw [left _ on,zero_mul]

/-- Put the shared final ports first. Only the right exterior
word is reversed. This equivalence is on the numerical arrays. -/
private def oneWireJoinOrder (a b : ℕ) : Fin ((a+1)+(b+1)) ≃ Fin (2+(a+b)) :=
  let split : Fin ((a+1)+(b+1)) ≃ (Fin a ⊕ Fin 1) ⊕ (Fin b ⊕ Fin 1) :=
    finSumFinEquiv.symm.trans (finSumFinEquiv.symm.sumCongr finSumFinEquiv.symm)
  let move : (Fin a ⊕ Fin 1) ⊕ (Fin b ⊕ Fin 1) ≃ (Fin 1 ⊕ Fin 1) ⊕ (Fin a ⊕ Fin b) :=
    (Equiv.sumSumSumComm _ _ _ _).trans (Equiv.sumComm _ _)
  let place : (Fin 1 ⊕ Fin 1) ⊕ (Fin a ⊕ Fin b) ≃ Fin (2+(a+b)) :=
    (finSumFinEquiv.sumCongr
      ((Equiv.sumCongr (Equiv.refl _) Fin.revPerm).trans finSumFinEquiv)).trans finSumFinEquiv
  split.trans (move.trans place)

private theorem oneWireJoinOrder_left (i : Fin a) :
    oneWireJoinOrder a b (Fin.castAdd (b+1) (Fin.castAdd 1 i)) =
      Fin.natAdd 2 (Fin.castAdd b i) := by
  simp only [oneWireJoinOrder,Equiv.trans_apply,finSumFinEquiv_symm_apply_castAdd,
    Equiv.sumCongr_apply,Sum.map_inl]
  rfl

private theorem oneWireJoinOrder_leftPort (j : Fin 1) :
    oneWireJoinOrder a b (Fin.castAdd (b+1) (Fin.natAdd a j)) =
      Fin.castAdd (a+b) (Fin.castAdd 1 j) := by
  simp only [oneWireJoinOrder,Equiv.trans_apply,finSumFinEquiv_symm_apply_castAdd,
    Equiv.sumCongr_apply,Sum.map_inl,finSumFinEquiv_symm_apply_natAdd]
  rfl

private theorem oneWireJoinOrder_right (i : Fin b) :
    oneWireJoinOrder a b (Fin.natAdd (a+1) (Fin.castAdd 1 i)) =
      Fin.natAdd 2 (Fin.natAdd a i.rev) := by
  simp only [oneWireJoinOrder,Equiv.trans_apply,finSumFinEquiv_symm_apply_natAdd,
    Equiv.sumCongr_apply,Sum.map_inr,finSumFinEquiv_symm_apply_castAdd]
  rfl

private theorem oneWireJoinOrder_rightPort (j : Fin 1) :
    oneWireJoinOrder a b (Fin.natAdd (a+1) (Fin.natAdd b j)) =
      Fin.castAdd (a+b) (Fin.natAdd 1 j) := by
  simp only [oneWireJoinOrder,Equiv.trans_apply,finSumFinEquiv_symm_apply_natAdd,
    Equiv.sumCongr_apply,Sum.map_inr]
  rfl

private theorem oneWireJoin_reindexedWord (u : Fin a → S) (v : Fin b → S) (site : S) :
    (Fin.append (Fin.append u (fun _ : Fin 1 => site)) (Fin.append v (fun _ : Fin 1 => site))) ∘
        (oneWireJoinOrder a b).symm =
      Fin.append (fun _ : Fin 2 => site) (Fin.append u (v ∘ Fin.rev)) := by
  let w := Fin.append (Fin.append u (fun _ : Fin 1 => site)) (Fin.append v (fun _ : Fin 1 => site))
  let output := Fin.append (fun _ : Fin 2 => site) (Fin.append u (v ∘ Fin.rev))
  have read (i : Fin ((a+1)+(b+1))) : w i = output (oneWireJoinOrder a b i) := by
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · refine Fin.addCases (fun k => ?_) (fun k => ?_) j
      · simp only [w,output,oneWireJoinOrder_left,Fin.append_left,Fin.append_right]
      · simp only [w,output,oneWireJoinOrder_leftPort,Fin.append_left,Fin.append_right]
    · refine Fin.addCases (fun k => ?_) (fun k => ?_) j
      · simp only [w,output,oneWireJoinOrder_right,Fin.append_left,Fin.append_right,Function.comp_apply,Fin.rev_rev]
      · simp only [w,output,oneWireJoinOrder_rightPort,Fin.append_left,Fin.append_right]
  funext i
  exact (read ((oneWireJoinOrder a b).symm i)).trans (congrArg output ((oneWireJoinOrder a b).apply_symm_apply i))

variable [Fintype C]

private theorem joinFinalTensor_eq_capInitial {T V : Type} [Fintype T] [Field V]
    (f : (Fin (a+1) → T) → V) (g : (Fin (b+1) → T) → V) :
    joinFinalTensor f g =
      capInitialTensor (fun pins => juxtaposeBoundaryTensors f g (pins ∘ oneWireJoinOrder a b)) := by
  funext pins
  unfold joinFinalTensor capInitialTensor juxtaposeBoundaryTensors
  apply Finset.sum_congr rfl
  intro c _
  congr 1
  · congr 1
    funext i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simp only [oneWireJoinOrder_left,Function.comp_apply,Fin.append_left,Fin.append_right]
    · simp only [oneWireJoinOrder_leftPort,Function.comp_apply,Fin.append_left,Fin.append_right]
  · congr 1
    funext i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simp only [oneWireJoinOrder_right,Function.comp_apply,Fin.append_left,Fin.append_right]
    · simp only [oneWireJoinOrder_rightPort,Function.comp_apply,Fin.append_left,Fin.append_right]

/-- Joining two supported tensors along a common final site gives a tensor supported on the first
    word followed by the reversed second word. -/
theorem ordinaryWordSupported_joinFinal
    (u : Fin a → S) (v : Fin b → S) (site : S)
    (f : (Fin (a+1) → C) → K) (g : (Fin (b+1) → C) → K)
    (left : OrdinaryWordSupported coordinates (Fin.append u (fun _ : Fin 1 => site)) f)
    (right : OrdinaryWordSupported coordinates (Fin.append v (fun _ : Fin 1 => site)) g) :
    OrdinaryWordSupported coordinates (Fin.append u (v ∘ Fin.rev)) (joinFinalTensor f g) := by
  have all := ordinaryWordSupported_reindex coordinates (oneWireJoinOrder a b) _ _
    (ordinaryWordSupported_juxtapose coordinates _ _ f g left right)
  rw [oneWireJoin_reindexedWord] at all
  rw [joinFinalTensor_eq_capInitial]
  exact ordinaryWordSupported_capInitial coordinates site _ _ all

variable [Fintype X] (embed : K →+* ℂ)

/-- The ordered one-wire seam reads the exact join in the common
product charts. The arithmetic comparison uses only its two
matched ordinary site labels. -/
theorem ambientOrdinaryWordRead_joinFinal
    (u : Fin a → S) (v : Fin b → S) (site : S)
    (real : ∀ p i, star (chart site p i) = chart site p i) (unit : (chart site)ᴴ * chart site = 1)
    (f : (Fin (a+1) → C) → K) (g : (Fin (b+1) → C) → K)
    (left : OrdinaryWordSupported coordinates (Fin.append u (fun _ : Fin 1 => site)) f)
    (right : OrdinaryWordSupported coordinates (Fin.append v (fun _ : Fin 1 => site)) g) :
    joinFinalTensor
      (ambientOrdinaryWordRead coordinates chart embed (Fin.append u (fun _ : Fin 1 => site)) f)
      (ambientOrdinaryWordRead coordinates chart embed (Fin.append v (fun _ : Fin 1 => site)) g) =
    ambientOrdinaryWordRead coordinates chart embed (Fin.append u (v ∘ Fin.rev)) (joinFinalTensor f g) := by
  let order := oneWireJoinOrder a b
  let source := fun pins => juxtaposeBoundaryTensors f g (pins ∘ order)
  have all := ordinaryWordSupported_reindex coordinates order _ _
    (ordinaryWordSupported_juxtapose coordinates _ _ f g left right)
  rw [oneWireJoin_reindexedWord] at all
  have moved :
      ambientOrdinaryWordRead coordinates chart embed
        (Fin.append (fun _ : Fin 2 => site) (Fin.append u (v ∘ Fin.rev))) source =
      fun pins => juxtaposeBoundaryTensors
        (ambientOrdinaryWordRead coordinates chart embed (Fin.append u (fun _ : Fin 1 => site)) f)
        (ambientOrdinaryWordRead coordinates chart embed (Fin.append v (fun _ : Fin 1 => site)) g) (pins ∘ order) := by
    funext pins
    rw [← oneWireJoin_reindexedWord,ambientOrdinaryWordRead_reindex,
      ambientOrdinaryWordRead_juxtapose]
  rw [joinFinalTensor_eq_capInitial,← moved,
    ambientOrdinaryWordRead_capInitial coordinates chart embed site _ real unit source all,
    ← joinFinalTensor_eq_capInitial]

end SymPlGH.TwoSorted
