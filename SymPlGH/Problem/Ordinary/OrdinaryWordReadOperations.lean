module

public import SymPlGH.Problem.Ordinary.OrdinaryAmbientWordChart

/-!
# Ordered product reads of ordinary tensors

The padded reads respect literal port reindexing and disjoint
juxtaposition. The rectangular read across two blocks puts
their physical charts on the two original index sets.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open Matrix
open scoped Classical BigOperators

variable {n m a b : ℕ} {S C X K : Type} {Code : S → Type}
  (coordinates : ∀ s, Code s ↪ C) (chart : ∀ s, Matrix (Fin 1 → X) (Code s) ℂ)

/-- A tensor is supported on a word when it vanishes on every pin tuple outside the coordinates of
    the word. -/
def OrdinaryWordSupported [Zero K] (word : Fin n → S) (f : (Fin n → C) → K) : Prop :=
  ∀ pins ∉ Set.range (ordinaryWordCoordinates coordinates word), f pins = 0

/-- An appended pin word lies in the range exactly when both parts do. -/
theorem mem_range_ordinaryWordCoordinates_append (u : Fin a → S) (v : Fin b → S)
    (p : Fin a → C) (q : Fin b → C) :
    Fin.append p q ∈ Set.range (ordinaryWordCoordinates coordinates (Fin.append u v)) ↔
      p ∈ Set.range (ordinaryWordCoordinates coordinates u) ∧
      q ∈ Set.range (ordinaryWordCoordinates coordinates v) := by
  simp only [mem_range_ordinaryWordCoordinates]
  let on (x : C) (s : S) : Prop := x ∈ Set.range (coordinates s)
  have left (i : Fin a) : on ((Fin.append p q) (Fin.castAdd b i))
      ((Fin.append u v) (Fin.castAdd b i)) = on (p i) (u i) :=
    congrArg₂ on (Fin.append_left p q i) (Fin.append_left u v i)
  have right (j : Fin b) : on ((Fin.append p q) (Fin.natAdd a j))
      ((Fin.append u v) (Fin.natAdd a j)) = on (q j) (v j) :=
    congrArg₂ on (Fin.append_right p q j) (Fin.append_right u v j)
  constructor
  · intro all
    exact ⟨fun i => (left i).mp (all (Fin.castAdd b i)),fun j => (right j).mp (all (Fin.natAdd a j))⟩
  · rintro ⟨head,tail⟩ i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · exact (left j).mpr (head j)
    · exact (right j).mpr (tail j)

/-- A pin word lies in the coordinate range of a reindexed word exactly when the reindexed pins lie
    in the coordinate range of the original word. -/
theorem mem_range_ordinaryWordCoordinates_reindex (order : Fin n ≃ Fin m)
    (word : Fin n → S) (pins : Fin m → C) :
    pins ∈ Set.range (ordinaryWordCoordinates coordinates (word ∘ order.symm)) ↔
      pins ∘ order ∈ Set.range (ordinaryWordCoordinates coordinates word) := by
  simp only [mem_range_ordinaryWordCoordinates,Function.comp_apply]
  constructor
  · intro all i
    exact (congrArg (fun j => pins (order i) ∈ Set.range (coordinates (word j)))
      (order.symm_apply_apply i)).mp (all (order i))
  · intro all j
    exact (congrArg (fun i => pins i ∈ Set.range (coordinates (word (order.symm j))))
      (order.apply_symm_apply j)).mp (all (order.symm j))

variable [Fintype C] [Field K] (embed : K →+* ℂ)

/-- The ambient word read commutes with reindexing the word and the tensor along the same
    equivalence. -/
theorem ambientOrdinaryWordRead_reindex (order : Fin n ≃ Fin m)
    (word : Fin n → S) (f : (Fin n → C) → K) (pins : Fin m → X) :
    ambientOrdinaryWordRead coordinates chart embed (word ∘ order.symm)
      (fun z => f (z ∘ order)) pins =
        ambientOrdinaryWordRead coordinates chart embed word f (pins ∘ order) := by
  unfold ambientOrdinaryWordRead
  apply Fintype.sum_equiv (order.symm.arrowCongr (Equiv.refl C))
  intro z
  change ordinaryAmbientWordChart coordinates chart (word ∘ order.symm) pins z * embed (f (z ∘ order)) =
    ordinaryAmbientWordChart coordinates chart word (pins ∘ order) (z ∘ order) * embed (f (z ∘ order))
  congr 1
  unfold ordinaryAmbientWordChart
  apply Fintype.prod_equiv order.symm
  intro i
  simp only [Function.comp_apply,Equiv.apply_symm_apply]

/-- The ambient word read on a concatenated word is the first ambient word chart times the tensor
    matrix times the transposed second ambient word chart. -/
theorem ambientOrdinaryWordRead_append_matrix (u : Fin a → S) (v : Fin b → S)
    (f : (Fin (a+b) → C) → K) (p : Fin a → X) (q : Fin b → X) :
    ambientOrdinaryWordRead coordinates chart embed (Fin.append u v) f (Fin.append p q) =
      (ordinaryAmbientWordChart coordinates chart u *
        (Matrix.of fun x y => embed (f (Fin.append x y))) *
        (ordinaryAmbientWordChart coordinates chart v)ᵀ) p q := by
  rw [ambientOrdinaryWordRead_append,Fintype.sum_prod_type,Finset.sum_comm,Matrix.mul_apply]
  simp only [Matrix.mul_apply,Matrix.of_apply,Finset.sum_mul,Matrix.transpose_apply]
  apply Finset.sum_congr rfl
  intro x _
  apply Finset.sum_congr rfl
  intro y _
  ring

/-- The ambient word read of a juxtaposition is the juxtaposition of the ambient word reads. -/
theorem ambientOrdinaryWordRead_juxtapose (u : Fin a → S) (v : Fin b → S)
    (f : (Fin a → C) → K) (g : (Fin b → C) → K) :
    ambientOrdinaryWordRead coordinates chart embed (Fin.append u v) (juxtaposeBoundaryTensors f g) =
      juxtaposeBoundaryTensors (ambientOrdinaryWordRead coordinates chart embed u f)
        (ambientOrdinaryWordRead coordinates chart embed v g) := by
  funext pins
  obtain ⟨⟨p,q⟩,rfl⟩ := (Fin.appendEquiv a b).surjective pins
  change ambientOrdinaryWordRead coordinates chart embed (Fin.append u v)
      (juxtaposeBoundaryTensors f g) (Fin.append p q) = _
  rw [ambientOrdinaryWordRead_append,Fintype.sum_prod_type,juxtaposeBoundaryTensors]
  have first {Y : Type} (p : Fin a → Y) (q : Fin b → Y) : Fin.append p q ∘ Fin.castAdd b = p :=
    funext (Fin.append_left _ _)
  have second {Y : Type} (p : Fin a → Y) (q : Fin b → Y) : Fin.append p q ∘ Fin.natAdd a = q :=
    funext (Fin.append_right _ _)
  change _ = ambientOrdinaryWordRead coordinates chart embed u f (Fin.append p q ∘ Fin.castAdd b) *
    ambientOrdinaryWordRead coordinates chart embed v g (Fin.append p q ∘ Fin.natAdd a)
  rw [first,second]
  simp only [ambientOrdinaryWordRead,Finset.sum_mul_sum,juxtaposeBoundaryTensors,first,second,map_mul]
  apply Finset.sum_congr rfl
  intro x _
  apply Finset.sum_congr rfl
  intro y _
  ring

end SymPlGH.TwoSorted
