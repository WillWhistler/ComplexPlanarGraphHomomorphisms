module

public import SymPlGH.Problem.Marked.MarkedExactClosedPair
public import SymPlGH.Problem.Marked.MarkedOrdinaryContractions
public import SymPlGH.Problem.Marked.MarkedMixedChannelRotation
public import SymPlGH.Problem.Marked.MarkedReflectedPrefix

/-!
# The next adjacent cut of a reflected prefix pairing

The next two matching ports are the first and last points of
the remaining contour. Reflecting the whole boundary and moving
its last point to the front puts them first in the original
left-right order. The discarded interval is still contiguous.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open scoped Classical BigOperators

variable {b : ℕ}
theorem reversePairedWord {X : Type} (x y : X) (u v : Fin b → X) :
    Fin.append (Fin.cons x u) (Fin.cons y v ∘ Fin.rev) ∘ Fin.rev =
      Fin.append (Fin.append (Fin.cons y v) (u ∘ Fin.rev)) (fun _ : Fin 1 => x) := by
  rw [Fin.append_comp_rev]
  have word : (Fin.cons y v ∘ Fin.rev) ∘ Fin.rev = Fin.cons y v := by
    funext i
    simp only [Function.comp_apply,Fin.rev_rev]
  rw [word,Fin.cons_comp_rev,Fin.append_snoc,Fin.append_right_eq_snoc]
  rfl

theorem rotatedPairedWord {X : Type} (x y : X) (u v : Fin b → X) :
    (Fin.append (fun _ : Fin 1 => x) (Fin.append (Fin.cons y v) (u ∘ Fin.rev))) ∘
        Fin.cast (show 2+(b+b) = 1+((b+1)+b) by omega) =
      Fin.append ![x,y] (Fin.append v (u ∘ Fin.rev)) := by
  funext i
  refine Fin.addCases (fun p => ?_) (fun p => ?_) i
  · fin_cases p <;> rfl
  · refine Fin.addCases (fun j => ?_) (fun j => ?_) p
    · have read : Fin.cast (show 2+(b+b) = 1+((b+1)+b) by omega) (Fin.natAdd 2 (Fin.castAdd b j)) =
          Fin.natAdd 1 (Fin.castAdd b j.succ) := by
        apply Fin.ext
        simp only [Fin.val_cast,Fin.val_natAdd,Fin.val_castAdd,Fin.val_succ]
        omega
      simp only [Function.comp_apply,read,Fin.append_right,Fin.append_left,Fin.cons_succ]
    · have read : Fin.cast (show 2+(b+b) = 1+((b+1)+b) by omega) (Fin.natAdd 2 (Fin.natAdd b j)) =
          Fin.natAdd 1 (Fin.natAdd (b+1) j) := by
        apply Fin.ext
        simp only [Fin.val_cast,Fin.val_natAdd]
        omega
      simp only [Function.comp_apply,read,Fin.append_right]

theorem pairedWord_atFirstTwo (side : Bool) :
    (![side,side] : Fin 2 → Bool) = MarkedRectangularOperator.mixedChannelWord side side := by
  funext i
  fin_cases i <;> rfl


namespace ResidueBoundaryGadget

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P}
  (side : Bool) {tail : Fin b → Bool}

local notation "W" => Fin.cons side tail
local notation "Discards" => Fin.append tail (tail ∘ Fin.rev)
local notation "Pair" => MarkedRectangularOperator.mixedChannelWord side side
/-- Change the native contour to retain the next matching two
ports in order. No graph label or exterior current is changed. -/
theorem exists_neutralMarkedNextPairCut
    (G : ResidueBoundaryGadget R (Fin.append W (W ∘ Fin.rev))) (neutral : G.HasNeutralPorts) :
    ∃ H : ResidueBoundaryGadget R (Fin.append Pair Discards), H.HasNeutralPorts ∧
      ∀ (x₀ y₀ : Fin l ⊕ Fin r) (x y : Fin b → Fin l ⊕ Fin r),
        H.tensor (Fin.append ![x₀,y₀] (Fin.append y (x ∘ Fin.rev))) =
          G.tensor (Fin.append (Fin.cons x₀ x) (Fin.cons y₀ y ∘ Fin.rev)) := by
  let V : Fin ((b+1)+b) → Bool := Fin.append W (tail ∘ Fin.rev)
  let S : Fin 1 → Bool := fun _ => side
  have reverseWord : (Fin.append W (W ∘ Fin.rev) ∘ Fin.rev) = Fin.append V S :=
    reversePairedWord side side tail tail
  let F : ResidueBoundaryGadget R (Fin.append V S) := reverseWord ▸ G.reverseOrderedMarked
  have F_neutral : F.HasNeutralPorts := by
    intro i
    have current : F.portCurrent i = G.portCurrent i.rev :=
      (castMarkedWord_current reverseWord G.reverseOrderedMarked i).trans (G.reverseOrderedMarked_current i)
    rw [current,← congrFun reverseWord i]
    exact neutral i.rev
  obtain ⟨rotated,rotated_neutral,rotated_read⟩ := F.exists_neutralMarkedRotateBlocks F_neutral
  let size : 2+(b+b) = 1+((b+1)+b) := by omega
  let renamed : ResidueBoundaryGadget R (Fin.append S V ∘ Fin.cast size) := rotated.castMarkedBoundary size
  have newWord : Fin.append S V ∘ Fin.cast size = Fin.append Pair Discards := by
    rw [← pairedWord_atFirstTwo side]
    exact rotatedPairedWord side side tail tail
  refine ⟨newWord ▸ renamed,?_,?_⟩
  · intro i
    change R.CurrentNeutral (Fin.append Pair Discards i)
      ((newWord ▸ renamed : ResidueBoundaryGadget R (Fin.append Pair Discards)).portCurrent i)
    rw [castMarkedWord_current,← congrFun newWord i]
    exact rotated_neutral (Fin.cast size i)
  · intro x₀ y₀ x y
    rw [castMarkedWord_tensor]
    change (rotated.castMarkedBoundary size).tensor (Fin.append ![x₀,y₀] (Fin.append y (x ∘ Fin.rev))) = _
    rw [castMarkedBoundary_tensor,← rotatedPairedWord x₀ y₀ x y]
    have castBack : ((Fin.append (fun _ : Fin 1 => x₀) (Fin.append (Fin.cons y₀ y) (x ∘ Fin.rev))) ∘
      Fin.cast size) ∘ Fin.cast size.symm =
        Fin.append (fun _ : Fin 1 => x₀) (Fin.append (Fin.cons y₀ y) (x ∘ Fin.rev)) := by
      funext i
      rfl
    rw [castBack,rotated_read]
    dsimp only [F]
    rw [castMarkedWord_tensor,G.reverseOrderedMarked_tensor]
    congr 1
    rw [← reversePairedWord x₀ y₀ x y]
    funext i
    simp only [Function.comp_apply,Fin.rev_rev]


end ResidueBoundaryGadget

namespace FramedProductData

variable {l r a : ℕ} {P : Presentation l r} {R : ResiduePalette P}
  (D : FramedProductData P R) {head : Fin a → Bool} (side : Bool) {tail : Fin b → Bool}
  {K : Type} [Field K]
  (coefficients : D.presentation.field.K →+* K) (embed : K →+* ℂ) (conjugate : K →+* K)

local notation "W" => Fin.cons side tail
local notation "Discards" => Fin.append tail (tail ∘ Fin.rev)
local notation "Pair" => MarkedRectangularOperator.mixedChannelWord side side

/-- The next two-port cut of a native reflected prefix sewing
has the exact partial sum at every set of retained and discarded pins. -/
theorem exists_nextMarkedReflectedPrefixCut
    (reads : ∀ z, embed (coefficients z) = D.presentation.field.complexEmbedding z)
    (compatible : ∀ z, embed (conjugate z) = star (embed z))
    (F G : ResidueBoundaryGadget D.residuePalette (Fin.append head W))
    (first : F.HasNeutralPorts) (second : G.HasNeutralPorts)
    (period : ℕ) (positive : 0 < period) (periodic : ∀ x y, D.presentation.block x y ^ period = 1) :
    ∃ H : ResidueBoundaryGadget D.residuePalette (Fin.append Pair Discards), H.HasNeutralPorts ∧
      ∀ (x₀ y₀ : Fin l ⊕ Fin r) (x y : Fin b → Fin l ⊕ Fin r),
        coefficients (H.tensor (Fin.append ![x₀,y₀] (Fin.append y (x ∘ Fin.rev)))) =
          ∑ z : Fin a → Fin l ⊕ Fin r,
            conjugate (coefficients (F.tensor (Fin.append z (Fin.cons x₀ x)))) *
              coefficients (G.tensor (Fin.append z (Fin.cons y₀ y))) := by
  obtain ⟨joined,joined_neutral,seam⟩ :=
    D.exists_exactMarkedReflectedPrefix coefficients embed conjugate reads compatible F G first second period positive periodic
  obtain ⟨H,H_neutral,cut⟩ := joined.exists_neutralMarkedNextPairCut side joined_neutral
  refine ⟨H,H_neutral,?_⟩
  intro x₀ y₀ x y
  first | rw [cut,seam] | (rw [cut]; dsimp only; rw [seam])

end FramedProductData
end SymPlGH.TwoSorted
