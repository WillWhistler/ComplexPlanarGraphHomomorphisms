module

public import SymPlGH.Bridge.Palette.PaletteRectangularPairing
public import SymPlGH.Bridge.Palette.PaletteOperatorTrace
public import SymPlGH.Core.VisibleMatrixCategory
public import SymPlGH.Source.OrientedCyclePairing

/-!
# Rotation of actual and visible ordinary boundaries

Cyclic rotation changes the chosen first port of a palette boundary.
The induced tensor permutation carries actual values, their spans, and
ultimately their closure-visible classes to the rotated colour word.
The reverse-order closing context turns in the opposite direction.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH SymPlGH.Statement SymPlGH.Diagram
open SymPlGH.Diagram.OrderedGadget

variable {F : Type} [Field F] {d : ℕ}

private theorem finRotate_iterate_width (n : ℕ) (i : Fin n) :
    ((finRotate n)^[n]) i = i := by
  cases n with
  | zero => exact i.elim0
  | succ k =>
      haveI : NeZero (k + 1) := ⟨by omega⟩
      have h := rotateAssignmentN_apply
        (domainCardinality := k + 1) (k + 1)
        (fun j : Fin (k + 1) => j) i
      rw [rotateAssignmentN_eq_iterate] at h
      simpa [Function.comp_def, Fin.ofNat_eq_cast,
        Fin.add_def] using h

private theorem finRotate_symm_iterate_width (n : ℕ) (i : Fin n) :
    (((finRotate n).symm)^[n]) i = i := by
  have hright : Function.RightInverse
      (⇑(finRotate n)) (⇑(finRotate n).symm) :=
    (finRotate n).symm_apply_apply
  have hiter := hright.iterate n i
  rw [finRotate_iterate_width] at hiter
  exact hiter

private theorem rotateBoundaryTensor_iterate_apply
    (n steps : ℕ) (tensor : boundaryTensor (F := F) (d := d) n)
    (assignment : Fin n → Domain d) :
    ((fun value => rotateBoundaryTensorLinear (F := F) (d := d) n value)^[steps])
        tensor assignment =
      tensor (assignment ∘ (finRotate n)^[steps]) := by
  induction steps generalizing assignment with
  | zero => rfl
  | succ steps ih =>
      rw [Function.iterate_succ_apply']
      change ((fun value => rotateBoundaryTensorLinear (F := F)
        (d := d) n value)^[steps]) tensor
          (assignment ∘ finRotate n) = _
      rw [ih]
      congr 1
      funext j
      simp only [Function.comp_apply]
      rw [Function.iterate_succ_apply']

private theorem rotateBoundaryColour_iterate_apply
    (n steps : ℕ) (word : Fin n → Bool) (i : Fin n) :
    (rotateBoundaryColour^[steps]) word i =
      word (((finRotate n).symm)^[steps] i) := by
  induction steps generalizing i with
  | zero => rfl
  | succ steps ih =>
      rw [Function.iterate_succ_apply']
      change ((rotateBoundaryColour^[steps]) word)
        ((finRotate n).symm i) = _
      rw [ih]
      congr 1

/-- One complete boundary turn is the identity on tensors. -/
theorem rotateBoundaryTensor_iterate_width
    (n : ℕ) (tensor : boundaryTensor (F := F) (d := d) n) :
    ((fun value => rotateBoundaryTensorLinear (F := F) (d := d) n value)^[n])
      tensor = tensor := by
  funext assignment
  rw [rotateBoundaryTensor_iterate_apply]
  congr 1
  funext i
  simp [finRotate_iterate_width]

/-- One complete boundary turn is the identity on colour words. -/
theorem rotateBoundaryColour_iterate_width
    (n : ℕ) (word : Fin n → Bool) :
    (rotateBoundaryColour^[n]) word = word := by
  funext i
  rw [rotateBoundaryColour_iterate_apply,
    finRotate_symm_iterate_width]

/-- The one-step tensor reindexing is a linear equivalence. -/
def rotateBoundaryTensorEquiv (n : ℕ) :
    boundaryTensor (F := F) (d := d) n ≃ₗ[F]
      boundaryTensor (F := F) (d := d) n where
  toLinearMap := rotateBoundaryTensorLinear (F := F) (d := d) n
  invFun tensor assignment :=
    tensor (assignment ∘ (finRotate n).symm)
  left_inv := by
    intro tensor
    funext assignment
    change tensor ((assignment ∘ (finRotate n).symm) ∘
      finRotate n) = tensor assignment
    congr 1
    funext i
    exact congrArg assignment ((finRotate n).symm_apply_apply i)
  right_inv := by
    intro tensor
    funext assignment
    change tensor ((assignment ∘ finRotate n) ∘
      (finRotate n).symm) = tensor assignment
    congr 1
    funext i
    exact congrArg assignment ((finRotate n).apply_symm_apply i)

/-- Rotating once gives exactly all actual values at the rotated word. -/
theorem actualBoundaryValues_rotate_image
    (palette : Palette F d) (n : ℕ) (word : Fin n → Bool) :
    rotateBoundaryTensorLinear (F := F) (d := d) n ''
        actualBoundaryValues palette n word =
      actualBoundaryValues palette n (rotateBoundaryColour word) := by
  apply Set.Subset.antisymm
  · rintro value ⟨source, hsource, rfl⟩
    exact actualBoundaryValues_rotate_mem palette n word hsource
  · intro value hvalue
    cases n with
    | zero =>
        refine ⟨value, ?_, ?_⟩
        · simpa [rotateBoundaryColour] using hvalue
        · funext assignment
          change value (assignment ∘ finRotate 0) = value assignment
          rfl
    | succ k =>
        let source :=
          ((fun tensor => rotateBoundaryTensorLinear (F := F)
            (d := d) (k + 1) tensor)^[k]) value
        have hsource : source ∈
            actualBoundaryValues palette (k + 1) word := by
          have h := actualBoundaryValues_rotate_iterate_mem
            palette (k + 1) (rotateBoundaryColour word) hvalue k
          rw [← Function.iterate_succ_apply] at h
          simpa only [source,
            rotateBoundaryColour_iterate_width] using h
        refine ⟨source, hsource, ?_⟩
        have hcycle := rotateBoundaryTensor_iterate_width (k + 1) value
        rw [Function.iterate_succ_apply'] at hcycle
        exact hcycle

/-- Cyclic rotation identifies the linear spans of actual palette tensors. -/
def paletteBoundarySpanRotateEquiv
    (palette : Palette F d) (n : ℕ) (word : Fin n → Bool) :
    paletteBoundarySpan palette word ≃ₗ[F]
      paletteBoundarySpan palette (rotateBoundaryColour word) := by
  let src := Submodule.span F (actualBoundaryValues palette n word)
  have hspan :
      Submodule.map (rotateBoundaryTensorEquiv (F := F) (d := d) n).toLinearMap
        src = Submodule.span F
          (actualBoundaryValues palette n (rotateBoundaryColour word)) := by
    rw [Submodule.map_span]
    exact congrArg (Submodule.span F)
      (actualBoundaryValues_rotate_image palette n word)
  exact ((rotateBoundaryTensorEquiv (F := F) (d := d) n).submoduleMap
    src).trans (LinearEquiv.ofEq _ _ hspan)

/-- The boundary span rotation rotates the tensor. -/
@[simp] theorem paletteBoundarySpanRotateEquiv_apply_val
    (palette : Palette F d) (n : ℕ) (word : Fin n → Bool)
    (tensor : paletteBoundarySpan palette word) :
    ((paletteBoundarySpanRotateEquiv palette n word) tensor).val =
      rotateBoundaryTensorLinear (F := F) (d := d) n tensor.val := rfl

/-- A boundary assignment rotated by one step. -/
private def rotateBoundaryAssignmentEquiv (n : ℕ) :
    (Fin n → Domain d) ≃ (Fin n → Domain d) where
  toFun assignment := assignment ∘ finRotate n
  invFun assignment := assignment ∘ (finRotate n).symm
  left_inv assignment := by
    funext i
    exact congrArg assignment ((finRotate n).apply_symm_apply i)
  right_inv assignment := by
    funext i
    exact congrArg assignment ((finRotate n).symm_apply_apply i)

/-- Moving the cut on the source side moves it oppositely on the
reversed-order closing side. -/
theorem reversedBoundaryPairing_rotate_left
    (n : ℕ)
    (source context : boundaryTensor (F := F) (d := d) n) :
    reversedBoundaryPairing n
        (rotateBoundaryTensorLinear (F := F) (d := d) n source)
        context =
      reversedBoundaryPairing n source
        (rotateBoundaryTensorLinear (F := F) (d := d) n context) := by
  unfold reversedBoundaryPairing
  let e := rotateBoundaryAssignmentEquiv (d := d) n
  apply Fintype.sum_equiv e
  intro assignment
  change source (assignment ∘ finRotate n) *
      context (assignment ∘ Fin.revPerm) =
    source (assignment ∘ finRotate n) *
      context ((assignment ∘ finRotate n) ∘ Fin.revPerm ∘
        finRotate n)
  congr 1
  congr 1
  funext i
  change assignment (Fin.rev i) =
    assignment (finRotate n (Fin.rev (finRotate n i)))
  exact congrArg assignment
    (by
      have h := SymPlGH.Source.Permutation.finRotate_symm_apply_rev
        n i
      calc
        Fin.rev i =
            finRotate n ((finRotate n).symm (Fin.rev i)) :=
          ((finRotate n).apply_symm_apply _).symm
        _ = finRotate n (Fin.rev (finRotate n i)) :=
          congrArg (finRotate n) h)

/-- The opposite reversed word of a rotated boundary turns back to the
old context word after one forward context rotation. -/
theorem rotate_oppositeReversedWord_rotate
    {n : ℕ} (word : Fin n → Bool) :
    rotateBoundaryColour
        (oppositeReversedWord (rotateBoundaryColour word)) =
      oppositeReversedWord word := by
  funext i
  simp only [rotateBoundaryColour, oppositeReversedWord,
    Function.comp_apply]
  rw [SymPlGH.Source.Permutation.finRotate_symm_apply_rev,
    (finRotate n).apply_symm_apply]

/-- A context for the rotated boundary rotates forward to a context
for the original boundary. -/
def paletteOppositeContextRotateEquiv
    (palette : Palette F d) (n : ℕ) (word : Fin n → Bool) :
    paletteBoundarySpan palette
        (oppositeReversedWord (rotateBoundaryColour word)) ≃ₗ[F]
      paletteBoundarySpan palette (oppositeReversedWord word) :=
  (paletteBoundarySpanRotateEquiv palette n
    (oppositeReversedWord (rotateBoundaryColour word))).trans
    (LinearEquiv.ofEq _ _
      (congrArg (fun w : Fin n → Bool =>
          Submodule.span F (actualBoundaryValues palette n w))
        (rotate_oppositeReversedWord_rotate word)))

private theorem submodule_ofEq_val
    {V : Type} [AddCommGroup V] [Module F V]
    {S T : Submodule F V} (h : S = T) (x : S) :
    ((LinearEquiv.ofEq S T h) x).val = x.val := by
  cases h
  rfl

/-- The opposite context rotation rotates the context tensor. -/
@[simp] theorem paletteOppositeContextRotateEquiv_apply_val
    (palette : Palette F d) (n : ℕ) (word : Fin n → Bool)
    (context : paletteBoundarySpan palette
      (oppositeReversedWord (rotateBoundaryColour word))) :
    ((paletteOppositeContextRotateEquiv palette n word) context).val =
      rotateBoundaryTensorLinear (F := F) (d := d) n context.val := by
  unfold paletteOppositeContextRotateEquiv
  rw [LinearEquiv.trans_apply, submodule_ofEq_val]
  exact paletteBoundarySpanRotateEquiv_apply_val palette n _ context

/-- Context invisibility is unchanged by a cyclic move of the marked
first port. Both tests still use only actual legal palette contexts. -/
theorem paletteBoundarySpanRotate_radical_iff
    (palette : Palette F d) (n : ℕ) (word : Fin n → Bool)
    (source : paletteBoundarySpan palette word) :
    source ∈ (formalSourceClosure palette word).ker ↔
      (paletteBoundarySpanRotateEquiv palette n word source) ∈
        (formalSourceClosure palette (rotateBoundaryColour word)).ker := by
  rw [formalSourceClosure_ker_iff_contextSpan,
    formalSourceClosure_ker_iff_contextSpan]
  constructor
  · intro hsource context
    have h := hsource
      (paletteOppositeContextRotateEquiv palette n word context)
    rw [paletteOppositeContextRotateEquiv_apply_val] at h
    rw [paletteBoundarySpanRotateEquiv_apply_val,
      reversedBoundaryPairing_rotate_left]
    exact h
  · intro htarget context
    let e := paletteOppositeContextRotateEquiv palette n word
    have h := htarget (e.symm context)
    rw [paletteBoundarySpanRotateEquiv_apply_val,
      reversedBoundaryPairing_rotate_left] at h
    have he := e.apply_symm_apply context
    have hval := congrArg Subtype.val he
    rw [paletteOppositeContextRotateEquiv_apply_val] at hval
    rw [hval] at h
    exact h

/-- Rotation descends from the actual tensor span to the quotient by
all legal closing contexts. -/
noncomputable def paletteVisibleRotateEquiv
    (palette : Palette F d) (n : ℕ) (word : Fin n → Bool) :
    evaluatedVisible (formalSourceClosure palette word) ≃ₗ[F]
      evaluatedVisible
        (formalSourceClosure palette (rotateBoundaryColour word)) := by
  let e := paletteBoundarySpanRotateEquiv palette n word
  let sourceRadical := (formalSourceClosure palette word).ker
  let targetRadical :=
    (formalSourceClosure palette (rotateBoundaryColour word)).ker
  have hrad : Submodule.map e.toLinearMap sourceRadical =
      targetRadical := by
    ext value
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact (paletteBoundarySpanRotate_radical_iff
        palette n word x).mp hx
    · intro hy
      let x := e.symm value
      have hx : x ∈ sourceRadical :=
        (paletteBoundarySpanRotate_radical_iff
          palette n word x).mpr (by
            change e x ∈ targetRadical
            simpa only [x, LinearEquiv.apply_symm_apply] using hy)
      exact ⟨x, hx, by simp [x, e]⟩
  exact Submodule.Quotient.equiv sourceRadical targetRadical e hrad

/-- The visible rotation carries an actual tensor mark to the mark of
its physical one-step rotated gadget. -/
@[simp] theorem paletteVisibleRotateEquiv_mark
    (palette : Palette F d) (n : ℕ) (word : Fin n → Bool)
    (tensor : boundaryTensor (F := F) (d := d) n)
    (hactual : tensor ∈ actualBoundaryValues palette n word) :
    paletteVisibleRotateEquiv palette n word
        (Submodule.Quotient.mk
          (⟨tensor, Submodule.subset_span hactual⟩ :
            paletteBoundarySpan palette word)) =
      Submodule.Quotient.mk
        (⟨rotateBoundaryTensorLinear (F := F) (d := d) n tensor,
          Submodule.subset_span
            (actualBoundaryValues_rotate_mem palette n word hactual)⟩ :
          paletteBoundarySpan palette (rotateBoundaryColour word)) := by
  unfold paletteVisibleRotateEquiv
  simp only [Submodule.Quotient.equiv_apply, Submodule.mapQ_apply]
  rfl

namespace PaletteFlagGadget

variable {K L : Type} [Field K] [Field L] {n d : ℕ}
variable {first : Palette K d} {gadget : OrderedGadget K d n}

/-- Relabelling the boundary and decoding the palette coefficients
commute for every finite permutation. -/
theorem reinterpretedGadget_relabel
    (cert : PaletteFlagGadget first gadget)
    (second : Palette L d) (permutation : Equiv.Perm (Fin n)) :
    (cert.relabel permutation).reinterpretedGadget second =
      (cert.reinterpretedGadget second).relabel permutation := by
  rfl

end PaletteFlagGadget

namespace PaletteFormalBoundary

variable {K L : Type} [Field K] [Field L] {n d : ℕ}
variable {first : Palette K d} {word : Fin n → Bool}

/-- Rotate one labelled planar generator without changing its labels. -/
def rotate (diagram : PaletteFormalBoundary first word) :
    PaletteFormalBoundary first (rotateBoundaryColour word) where
  gadget := diagram.gadget.relabel (finRotate n)
  planar := diagram.gadget.rotateExternal_isComponentwiseOuterPlane
    diagram.planar
  cert := diagram.cert.relabel (finRotate n)
  word := by
    rw [PaletteFlagGadget.typedColour_relabel, diagram.word]
    rfl

/-- The value of a rotated diagram is the rotated value. -/
@[simp] theorem sourceValue_rotate
    (diagram : PaletteFormalBoundary first word) :
    diagram.rotate.sourceValue =
      rotateBoundaryTensorLinear (F := K) (d := d) n
        diagram.sourceValue := by
  funext assignment
  exact diagram.gadget.evaluate_rotateExternal assignment

/-- The target-palette value of a rotated diagram is the rotated target value. -/
@[simp] theorem targetValue_rotate
    (second : Palette L d)
    (diagram : PaletteFormalBoundary first word) :
    diagram.rotate.targetValue second =
      rotateBoundaryTensorLinear (F := L) (d := d) n
        (diagram.targetValue second) := by
  rw [targetValue, rotate,
    PaletteFlagGadget.reinterpretedGadget_relabel]
  funext assignment
  exact (diagram.cert.reinterpretedGadget second).evaluate_rotateExternal
    assignment

end PaletteFormalBoundary

end SymPlGH.Bridge
