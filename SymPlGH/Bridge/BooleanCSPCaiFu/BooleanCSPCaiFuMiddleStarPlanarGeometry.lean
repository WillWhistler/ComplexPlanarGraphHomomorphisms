module

public import SymPlGH.Bridge.Palette.PaletteUnaryRetainedPrefix

/-!
# Planar collar geometry with a middle survivor

One original first port and one arbitrary later port survive. Close
all ports after the survivor by last-port collars. Close the first
port before the survivor with a selected cyclic collar, then close
the remaining head ports and rotate the two survivors into the
requested order.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement

variable {F : Type} [Field F] {d : ℕ}

/-- The first retained physical port. -/
def middleStarFirst (before after : ℕ) :
    Fin ((before + 2) + after) :=
  ⟨0, by omega⟩

/-- The retained tail port after `before` closed ports. -/
def middleStarSurvivor (before after : ℕ) :
    Fin ((before + 2) + after) :=
  ⟨before + 1, by omega⟩

/-- One closed physical port before the survivor. -/
def middleStarBefore (before after : ℕ)
    (j : Fin before) : Fin ((before + 2) + after) :=
  ⟨j.val + 1, by omega⟩

/-- The two surviving boundary colours in first-then-survivor order. -/
def middleStarWord (before after : ℕ)
    (word : Fin ((before + 2) + after) → Bool) :
    Fin 2 → Bool :=
  fun j => if j = 0 then word (middleStarFirst before after)
    else word (middleStarSurvivor before after)

/-- After closing the old physical port one, the first `before`
survivors are the remaining ports before the selected survivor. -/
theorem middleStarSelected_head (before : ℕ)
    (j : Fin before) :
    selectedUnarySurvivor (before + 2)
      (1 : Fin (before + 3)) (twoPortHead before j) =
        (⟨j.val + 2, by omega⟩ : Fin (before + 3)) := by
  rw [selectedUnarySurvivor_eq_add]
  apply Fin.ext
  have hinner : j.val + 1 < before + 2 + 1 := by omega
  have houter : 1 + (j.val + 1) < before + 2 + 1 := by
    omega
  simp [Fin.val_add, twoPortHead,
    Nat.mod_eq_of_lt hinner, Nat.mod_eq_of_lt houter]
  omega

/-- The final two survivors after the selected collar are the
original selected tail port followed by the original first port. -/
theorem middleStarSelected_last (before : ℕ)
    (j : Fin 2) :
    selectedUnarySurvivor (before + 2)
      (1 : Fin (before + 3)) (twoPortLast before j) =
        (if j = 0 then
          (⟨before + 2, by omega⟩ : Fin (before + 3))
        else 0) := by
  fin_cases j
  · rw [selectedUnarySurvivor_eq_add]
    apply Fin.ext
    have hinner : before + 1 < before + 2 + 1 := by
      omega
    have houter : 1 + (before + 1) <
        before + 2 + 1 := by omega
    simp [twoPortLast, Fin.val_add,
      Nat.mod_eq_of_lt hinner, Nat.mod_eq_of_lt houter]
    omega
  · rw [selectedUnarySurvivor_eq_add]
    apply Fin.ext
    have hsize : 1 + (before + 1 + 1) =
        before + 2 + 1 := by omega
    simp [twoPortLast, Fin.val_add, hsize]

/-- With at least one port before the survivor, the physical schedule
closes the suffix, then the first before-port, then the remaining
head ports. The last cyclic turn restores first-then-survivor order. -/
theorem actualBoundaryValues_middleStar_positive
    (palette : Palette F d)
    (before after : ℕ)
    (word : Fin (((before + 1) + 2) + after) → Bool)
    (tensor :
      (Fin (((before + 1) + 2) + after) → Domain d) → F)
    (beforeProbe : Fin (before + 1) → Domain d → F)
    (afterProbe : Fin after → Domain d → F)
    (htensor : tensor ∈
      actualBoundaryValues palette
        (((before + 1) + 2) + after) word)
    (hbefore : ∀ j : Fin (before + 1),
      unaryBoundaryValue (beforeProbe j) ∈
        actualBoundaryValues palette 1
          ![!word (middleStarBefore (before + 1) after j)])
    (hafter : ∀ j : Fin after,
      unaryBoundaryValue (afterProbe j) ∈
        actualBoundaryValues palette 1
          ![!word (retainedSuffixPort
            ((before + 1) + 2) after j)]) :
    rotateBoundaryTensorLinear (F := F) (d := d) 2
      (contractBeforeTwo before
        (selectedUnaryContraction (before + 2)
          (1 : Fin (before + 3))
          (contractAfterPrefix ((before + 1) + 2)
            after tensor afterProbe)
          (beforeProbe 0))
        (fun j => beforeProbe j.succ)) ∈
      actualBoundaryValues palette 2
        (middleStarWord (before + 1) after word) := by
  let frontWord : Fin (before + 3) → Bool :=
    fun j => word (retainedPrefixPort (before + 3)
      after j)
  let frontTensor :=
    contractAfterPrefix (before + 3) after tensor afterProbe
  have hfront : frontTensor ∈
      actualBoundaryValues palette (before + 3)
        frontWord := by
    exact actualBoundaryValues_contractAfterPrefix
      palette (before + 3) after word tensor afterProbe
        htensor hafter
  have hfirst : unaryBoundaryValue (beforeProbe 0) ∈
      actualBoundaryValues palette 1
        ![!frontWord (1 : Fin (before + 3))] := by
    have hindex :
        retainedPrefixPort (before + 3) after
            (1 : Fin (before + 3)) =
          middleStarBefore (before + 1) after 0 :=
      Fin.ext rfl
    simpa only [frontWord, hindex] using hbefore 0
  let selectedWord := selectedUnaryWord (before + 2)
    (1 : Fin (before + 3)) frontWord
  let selectedTensor := selectedUnaryContraction (before + 2)
    (1 : Fin (before + 3)) frontTensor (beforeProbe 0)
  have hselected : selectedTensor ∈
      actualBoundaryValues palette (before + 2)
        selectedWord :=
    actualBoundaryValues_selectedUnaryContraction
      palette (before + 2) frontWord 1 frontTensor
      (beforeProbe 0) hfront hfirst
  have hremaining (j : Fin before) :
      unaryBoundaryValue (beforeProbe j.succ) ∈
        actualBoundaryValues palette 1
          ![!selectedWord (twoPortHead before j)] := by
    have hindex :
        retainedPrefixPort (before + 3) after
            (⟨j.val + 2, by omega⟩ : Fin (before + 3)) =
          middleStarBefore (before + 1) after j.succ :=
      Fin.ext rfl
    simpa only [selectedWord, selectedUnaryWord,
      middleStarSelected_head, frontWord, hindex]
      using hbefore j.succ
  let finalWord : Fin 2 → Bool :=
    fun j => selectedWord (twoPortLast before j)
  let finalTensor := contractBeforeTwo before selectedTensor
    (fun j => beforeProbe j.succ)
  have hfinal : finalTensor ∈
      actualBoundaryValues palette 2 finalWord :=
    actualBoundaryValues_contractBeforeTwo palette before
      selectedWord selectedTensor
      (fun j => beforeProbe j.succ) hselected hremaining
  have hfinalWord (j : Fin 2) :
      finalWord j =
        if j = 0 then
          word (middleStarSurvivor (before + 1) after)
        else word (middleStarFirst (before + 1) after) := by
    fin_cases j
    · simp [finalWord, selectedWord, selectedUnaryWord,
        middleStarSelected_last, frontWord,
        retainedPrefixPort, middleStarSurvivor]
    · simp [finalWord, selectedWord, selectedUnaryWord,
        middleStarSelected_last, frontWord,
        retainedPrefixPort, middleStarFirst]
  have hrotated := actualBoundaryValues_rotate_mem
    palette 2 finalWord hfinal
  have hword : rotateBoundaryColour finalWord =
      middleStarWord (before + 1) after word := by
    funext j
    fin_cases j
    · have hrotate : (finRotate 2).symm 0 = 1 := by decide
      simpa [rotateBoundaryColour, middleStarWord,
        hrotate] using hfinalWord 1
    · have hrotate : (finRotate 2).symm 1 = 0 := by decide
      simpa [rotateBoundaryColour, middleStarWord,
        hrotate] using hfinalWord 0
  simpa only [finalTensor, selectedTensor, frontTensor,
    hword] using hrotated

/-- The fixed physical collar schedule for either zero or positive
numbers of ports before the survivor. -/
def middleStarContract : (before after : ℕ) →
    ((Fin ((before + 2) + after) → Domain d) → F) →
    (Fin before → Domain d → F) →
    (Fin after → Domain d → F) →
    ((Fin 2 → Domain d) → F)
  | 0, after, tensor, _, afterProbe =>
      contractAfterPrefix 2 after tensor afterProbe
  | before + 1, after, tensor, beforeProbe, afterProbe =>
      rotateBoundaryTensorLinear (F := F) (d := d) 2
        (contractBeforeTwo before
          (selectedUnaryContraction (before + 2)
            (1 : Fin (before + 3))
            (contractAfterPrefix ((before + 1) + 2)
              after tensor afterProbe)
            (beforeProbe 0))
          (fun j => beforeProbe j.succ))

/-- The exact collar schedule is a genuine outer-plane palette
boundary for every middle-survivor position. Its two ordered ports
are the original first port and the selected survivor. -/
theorem actualBoundaryValues_middleStarContract
    (palette : Palette F d)
    (before after : ℕ)
    (word : Fin ((before + 2) + after) → Bool)
    (tensor :
      (Fin ((before + 2) + after) → Domain d) → F)
    (beforeProbe : Fin before → Domain d → F)
    (afterProbe : Fin after → Domain d → F)
    (htensor : tensor ∈
      actualBoundaryValues palette
        ((before + 2) + after) word)
    (hbefore : ∀ j : Fin before,
      unaryBoundaryValue (beforeProbe j) ∈
        actualBoundaryValues palette 1
          ![!word (middleStarBefore before after j)])
    (hafter : ∀ j : Fin after,
      unaryBoundaryValue (afterProbe j) ∈
        actualBoundaryValues palette 1
          ![!word (retainedSuffixPort
            (before + 2) after j)]) :
    middleStarContract before after tensor
        beforeProbe afterProbe ∈
      actualBoundaryValues palette 2
        (middleStarWord before after word) := by
  cases before with
  | zero =>
      have h := actualBoundaryValues_contractAfterPrefix
        palette 2 after word tensor afterProbe htensor hafter
      have hword :
          (fun j : Fin 2 =>
            word (retainedPrefixPort 2 after j)) =
              middleStarWord 0 after word := by
        funext j
        fin_cases j <;>
          simp [middleStarWord, middleStarFirst,
            middleStarSurvivor, retainedPrefixPort]
      simpa only [middleStarContract, hword] using h
  | succ before =>
      exact actualBoundaryValues_middleStar_positive
        palette before after word tensor beforeProbe
        afterProbe htensor hbefore hafter

end SymPlGH.Bridge
