module

public import SymPlGH.Problem.CertifiedOrdinaryRoster

/-!
# Cuts and adjacent caps of a typed ordinary contour

An adjacent pair can be closed anywhere on the contour. Changing the
cut rotates the physical ports and keeps the marked tensor and each
surviving coefficient in the inherited order.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open Matrix SymPlGH
open scoped Classical BigOperators

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P}
  {D : FramedProductData P R} {S C K : Type} {Code : S → Type}
  {shore : S → Bool} {coordinates : ∀ s, Code s ↪ C}
  {chart : ∀ s, Matrix (Fin 1 → Fin l ⊕ Fin r) (Code s) ℂ}
  [Fintype C] [Field K] {embed : K →+* ℂ} {conjugate : K →+* K}
  {roster : Finset (OrderedCoupon C K)} {copies : Finset (Finset C)}
  {one : Set (Matrix (Fin 1 → C) (Fin 1 → C) K)}
  {two : Set (Matrix (Fin 2 → C) (Fin 2 → C) K)}

namespace CertifiedOrdinaryRosterAssembly

variable {a b : ℕ}

private theorem append_comp_finAddFlip {X : Type} (x : Fin a → X) (y : Fin b → X) :
    Fin.append y x ∘ (finAddFlip : Fin (a+b) ≃ Fin (b+a)) = Fin.append x y := by
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · simp only [Function.comp_apply,finAddFlip_apply_castAdd,Fin.append_left,Fin.append_right]
  · simp only [Function.comp_apply,finAddFlip_apply_natAdd,Fin.append_left,Fin.append_right]

private theorem append_comp_finAddFlip_symm {X : Type} (x : Fin a → X) (y : Fin b → X) :
    Fin.append x y ∘ (finAddFlip : Fin (a+b) ≃ Fin (b+a)).symm = Fin.append y x := by
  funext i
  simpa only [Function.comp_apply,Equiv.apply_symm_apply] using
    (congrFun (append_comp_finAddFlip x y) ((finAddFlip : Fin (a+b) ≃ Fin (b+a)).symm i)).symm

/-- Change the cut by moving the initial block to the end. -/
theorem rotateBlocks {u : Fin a → S} {v : Fin b → S} {f : (Fin (a+b) → C) → K}
    (source : CertifiedOrdinaryRosterAssembly D shore coordinates chart embed conjugate roster copies
      one two (a+b) (Fin.append u v) f) :
    CertifiedOrdinaryRosterAssembly D shore coordinates chart embed conjugate roster copies
      one two (b+a) (Fin.append v u)
      (fun pins => f (pins ∘ (finAddFlip : Fin (a+b) ≃ Fin (b+a)))) := by
  rw [← append_comp_finAddFlip_symm u v]
  exact .reindex finAddFlip (fun G => G.gadget.ordered.rotateBlocks) source

/-- Casting the port count keeps a certified roster read. -/
theorem castPortCount {word : Fin a → S} {f : (Fin a → C) → K}
    (source : CertifiedOrdinaryRosterAssembly D shore coordinates chart embed conjugate roster copies
      one two a word f) (width : a = b) :
    CertifiedOrdinaryRosterAssembly D shore coordinates chart embed conjugate roster copies
      one two b (word ∘ Fin.cast width.symm) (fun pins => f (pins ∘ Fin.cast width)) := by
  subst b
  simpa only [Fin.cast_refl,Function.comp_id] using source

/-- Move the cut to the start of the adjacent pair. -/
def adjacentCutTensor (f : (Fin (a+(2+b)) → C) → K) (pins : Fin (2+(b+a)) → C) : K :=
  f ((pins ∘ Fin.cast (Nat.add_assoc 2 b a)) ∘ (finAddFlip : Fin (a+(2+b)) ≃ Fin ((2+b)+a)))

omit [Fintype C] [Field K] in
/-- The adjacent cut tensor rotates the pair to the front. -/
theorem adjacentCutTensor_append (f : (Fin (a+(2+b)) → C) → K)
    (pair : Fin 2 → C) (front : Fin a → C) (back : Fin b → C) :
    adjacentCutTensor f (Fin.append pair (Fin.append back front)) =
      f (Fin.append front (Fin.append pair back)) := by
  unfold adjacentCutTensor
  rw [← Fin.append_assoc,append_comp_finAddFlip]

/-- Place the specified adjacent pair first, retaining the two
surviving intervals in their cyclic order. -/
theorem at_adjacent_cut {u : Fin a → S} {v : Fin b → S} {f : (Fin (a+(2+b)) → C) → K}
    (site : S) (source : CertifiedOrdinaryRosterAssembly D shore coordinates chart embed conjugate
      roster copies one two (a+(2+b)) (Fin.append u (Fin.append (fun _ : Fin 2 => site) v)) f) :
    CertifiedOrdinaryRosterAssembly D shore coordinates chart embed conjugate roster copies
      one two (2+(b+a)) (Fin.append (fun _ : Fin 2 => site) (Fin.append v u)) (adjacentCutTensor f) := by
  have word : Fin.append (Fin.append (fun _ : Fin 2 => site) v) u ∘ Fin.cast (Nat.add_assoc 2 b a).symm =
      Fin.append (fun _ : Fin 2 => site) (Fin.append v u) := by
    funext i
    rw [Fin.append_assoc]
    simp only [Function.comp_apply,Fin.cast_cast,Fin.cast_eq_self]
  have rotated := (source.rotateBlocks).castPortCount (Nat.add_assoc 2 b a)
  rw [word] at rotated
  exact rotated

/-- Contract an adjacent pair and return the two surviving
intervals in their original order. -/
theorem capAdjacent {u : Fin a → S} {v : Fin b → S} {f : (Fin (a+(2+b)) → C) → K}
    (site : S) (source : CertifiedOrdinaryRosterAssembly D shore coordinates chart embed conjugate
      roster copies one two (a+(2+b)) (Fin.append u (Fin.append (fun _ : Fin 2 => site) v)) f)
    (gram : normalizedOrdinaryReducedGram conjugate (initialBoundaryArray (adjacentCutTensor f)) ∈ two) :
    CertifiedOrdinaryRosterAssembly D shore coordinates chart embed conjugate roster copies
      one two (a+b) (Fin.append u v)
      (fun pins => ∑ colour : C, f (Fin.append (pins ∘ Fin.castAdd b)
        (Fin.append (fun _ : Fin 2 => colour) (pins ∘ Fin.natAdd a)))) := by
  have cut := source.at_adjacent_cut site
  have capped := CertifiedOrdinaryRosterAssembly.cap site gram cut
  have rotated := capped.rotateBlocks
  convert rotated using 1
  funext pins
  have appendPins : Fin.append (pins ∘ Fin.castAdd b) (pins ∘ Fin.natAdd a) = pins :=
    Fin.append_castAdd_natAdd
  conv_rhs => rw [← appendPins]
  simp only [capInitialTensor]
  apply Finset.sum_congr rfl
  intro colour _
  rw [append_comp_finAddFlip,adjacentCutTensor_append]

end CertifiedOrdinaryRosterAssembly
end SymPlGH.TwoSorted
