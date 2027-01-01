module

public import SymPlGH.Problem.Placed.PlacedFieldReaderGram
public import SymPlGH.Problem.Ordered.OrderedPortSubstitution
public import SymPlGH.Problem.TwoSorted.TwoSortedOrderedSwap

/-!
# The typed assignments of a decoder input cut

The decoder coordinates enumerate every correctly typed physical
pinning once. This remains true under shore exchange and ordered
concatenation of the original input blocks.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open SymPlGH.OrderedGraphDisk (blockPins blockPins_at)
open scoped Classical BigOperators

/-- A numbering of precisely the assignments of a given physical word. -/
structure TypedCutNumbering {l r n : ℕ} {X : Type} (word : Fin n → Bool)
    (number : X → Fin n → Fin l ⊕ Fin r) : Prop where
  typed : ∀ x i, shoreSide (number x i) = word i
  injective : Function.Injective number
  complete : ∀ pins : Fin n → Fin l ⊕ Fin r, (∀ i, shoreSide (pins i) = word i) → pins ∈ Set.range number

namespace TypedCutNumbering

variable {l r n m : ℕ} {X Y : Type} {word : Fin n → Bool} {other : Fin m → Bool}
  {number : X → Fin n → Fin l ⊕ Fin r} {number' : Y → Fin m → Fin l ⊕ Fin r}

/-- Exchange the shore names and the corresponding endpoint colours. -/
theorem swap (C : TypedCutNumbering word number) :
    TypedCutNumbering (Bool.not ∘ word) (fun x => Sum.swap ∘ number x) where
  typed x i := (shoreSide_swap (number x i)).trans (congrArg Bool.not (C.typed x i))
  injective := by
    intro x y equal
    apply C.injective
    funext i
    exact (Equiv.sumComm _ _).injective (congrFun equal i)
  complete pins typed := by
    have oldType (i : Fin n) : shoreSide ((Sum.swap ∘ pins) i) = word i := by
      rw [Function.comp_apply,shoreSide_swap,typed]
      exact Bool.not_not _
    obtain ⟨x,h⟩ := C.complete (Sum.swap ∘ pins) oldType
    refine ⟨x,?_⟩
    funext i
    exact (congrArg Sum.swap (congrFun h i)).trans (Sum.swap_swap _)

/-- The colours of a homogeneous left word already form a full chart. -/
theorem leftWord : TypedCutNumbering (fun _ : Fin n => false) (fun x : Fin n → Fin l => Sum.inl (β := Fin r) ∘ x) where
  typed _ _ := rfl
  injective := by
    intro x y equal
    funext i
    exact Sum.inl.inj (congrFun equal i)
  complete pins typed := by
    have left (i : Fin n) : ∃ x, (Sum.inl x : Fin l ⊕ Fin r) = pins i := by
      cases read : pins i with
      | inl x => exact ⟨x,rfl⟩
      | inr y =>
        have wrong := typed i
        rw [read] at wrong
        cases wrong
    choose x hx using left
    exact ⟨x,funext hx⟩

/-- A homogeneous right word uses exactly its right colours. -/
theorem rightWord : TypedCutNumbering (fun _ : Fin n => true) (fun x : Fin n → Fin r => Sum.inr (α := Fin l) ∘ x) :=
  (leftWord (l := r) (r := l) (n := n)).swap

/-- The two-output numbering contains exactly the two left colours. -/
theorem leftPair : TypedCutNumbering FieldReaderCycle.leftOutputs (FieldReaderCycle.outputEmbedding l r) where
  typed x i := by fin_cases i <;> rfl
  injective := (FieldReaderCycle.outputEmbedding l r).injective
  complete := FieldReaderCycle.outputEmbedding_complete

/-- The ordered join of numbered input blocks keeps all their colours. -/
theorem append (C : TypedCutNumbering word number) (D : TypedCutNumbering other number') :
    TypedCutNumbering (Fin.append word other) (fun x : X×Y => Fin.append (number x.1) (number' x.2)) where
  typed x i := by
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simpa only [Fin.append_left] using C.typed x.1 j
    · simpa only [Fin.append_right] using D.typed x.2 j
  injective := by
    intro x y same
    apply Prod.ext
    · apply C.injective
      funext i
      simpa only [Fin.append_left] using congrFun same (Fin.castAdd m i)
    · apply D.injective
      funext i
      simpa only [Fin.append_right] using congrFun same (Fin.natAdd n i)
  complete pins typed := by
    obtain ⟨x,hx⟩ := C.complete (pins ∘ Fin.castAdd m) (fun i => by
      simpa only [Fin.append_left,Function.comp_apply] using typed (Fin.castAdd m i))
    obtain ⟨y,hy⟩ := D.complete (pins ∘ Fin.natAdd n) (fun i => by
      simpa only [Fin.append_right,Function.comp_apply] using typed (Fin.natAdd n i))
    refine ⟨(x,y),funext (fun i => ?_)⟩
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simpa only [Fin.append_left,Function.comp_apply] using congrFun hx j
    · simpa only [Fin.append_right,Function.comp_apply] using congrFun hy j

/-- Every pin of the product word belongs to exactly one of the
original input blocks, at its canonical numbered position. -/
theorem blocks {m : ℕ} (arity : Fin m → ℕ) (word : ∀ i, Fin (arity i) → Bool) {X : Fin m → Type}
    (number : ∀ i, X i → Fin (arity i) → Fin l ⊕ Fin r)
    (C : ∀ i, TypedCutNumbering (word i) (number i)) :
    TypedCutNumbering (blockPins arity word) (fun x : ∀ i, X i => blockPins arity (fun i => number i (x i))) where
  typed x j := by
    obtain ⟨⟨i,k⟩,rfl⟩ := (finSigmaFinEquiv (n := arity)).surjective j
    simpa only [blockPins_at] using (C i).typed (x i) k
  injective := by
    intro x y eq
    funext i
    apply (C i).injective
    funext j
    simpa only [blockPins_at] using congrFun eq (finSigmaFinEquiv ⟨i,j⟩)
  complete pins typed := by
    have valid (i : Fin m) (j : Fin (arity i)) : shoreSide (pins (finSigmaFinEquiv ⟨i,j⟩)) = word i j := by
      simpa only [blockPins_at] using typed (finSigmaFinEquiv ⟨i,j⟩)
    choose x hx using fun i => (C i).complete (fun j => pins (finSigmaFinEquiv ⟨i,j⟩)) (valid i)
    refine ⟨x,funext (fun j => ?_)⟩
    obtain ⟨⟨i,k⟩,rfl⟩ := (finSigmaFinEquiv (n := arity)).surjective j
    simpa only [blockPins_at] using congrFun (hx i) k

end TypedCutNumbering
end SymPlGH.TwoSorted
