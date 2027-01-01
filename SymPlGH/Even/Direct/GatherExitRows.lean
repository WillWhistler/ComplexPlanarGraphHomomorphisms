module

public import SymPlGH.Even.Direct.ChordPlanarSteps

/-!
# The label rows of the exit of a vacuum

Theorem 14.10 and Lemma 14.23. The exit of a vacuum through the
last strip of a stem keeps a drawing plane in two configurations. Next to its owner, when the owner reads the inner side
`y₁` of the last strip and then the wire `r` of the vacuum, the last strip, the vacuum and the owner contract to one row,
and so do the two strips, the moved vacuum and the owner after the exit (`exitOwnerOld_steps`, `exitOwnerNew_steps`).
Far from its owner, when the owner reads a lead `u` of the white face and then `r`, the region also holds the outside path
from `u` to the corner end of the stem: the strip on `u`, the COPY node of `x` read from its deleted root followed by the
leg of the surviving corner, and the two corners joined by their host ribbon (`exitFarOld_steps`, `exitFarNew_steps`).
-/

@[expose] public section

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Source.MapCode

variable {α : Type} [DecidableEq α] (p : α → α)

/-- **The old region of the exit next to its owner contracts to one row**: the last strip `ℓ y₁ prev y₂`, the vacuum on
`r` and the owner reading `y₁` and then `r`. -/
theorem exitOwnerOld_steps (a₀ a₁ a₂ a₃ b₀ : α) (Zl : List α) :
    LabelSteps p [[a₀,a₁,a₂,a₃],[b₀],Zl ++ [p a₁,p b₀]] [[a₂,a₃,a₀] ++ Zl] := by
  refine .perm _ ([b₀] :: (Zl ++ [p a₁,p b₀]) :: [[a₀,a₁,a₂,a₃]]) _
    (by rw [List.perm_iff_count]; intro z; simp only [List.count_cons,List.count_nil]; omega) ?_
  -- the vacuum along `r`
  refine LabelSteps.rotate_second (row' := p b₀ :: (Zl ++ [p a₁])) ?_ ?_
  · simpa [List.append_assoc] using isRotated_swap_append (Zl ++ [p a₁]) [p b₀]
  refine .contract b₀ [] (Zl ++ [p a₁]) _ _ ?_
  simp only [List.nil_append]
  -- the strip along `y₁`
  refine .perm _ ([a₀,a₁,a₂,a₃] :: [Zl ++ [p a₁]]) _ (List.Perm.swap _ _ _) ?_
  refine .rotate _ (a₁ :: [a₂,a₃,a₀]) _ _ ⟨1,rfl⟩ ?_
  refine LabelSteps.rotate_second (row' := p a₁ :: Zl) ?_ ?_
  · simpa using isRotated_swap_append Zl [p a₁]
  exact .contract a₁ [a₂,a₃,a₀] Zl _ _ (.refl _)

/-- **The new region of the exit next to its owner contracts to the same row**: the last strip from `x`, the strip
`ℓ r x r''`, the vacuum on `r''` and the owner. -/
theorem exitOwnerNew_steps (a₀ a₁ a₂ a₃ b₀ x₀ r₀ : α) (Zl : List α) :
    LabelSteps p [[x₀,a₁,a₂,a₃],[a₀,b₀,p x₀,r₀],[p r₀],Zl ++ [p a₁,p b₀]] [[a₂,a₃,a₀] ++ Zl] := by
  refine .perm _ ([a₀,b₀,p x₀,r₀] :: [p r₀] :: [x₀,a₁,a₂,a₃] :: [Zl ++ [p a₁,p b₀]]) _
    (by rw [List.perm_iff_count]; intro z; simp only [List.count_cons,List.count_nil]; omega) ?_
  -- the moved vacuum along `r''`
  refine .rotate _ (r₀ :: [a₀,b₀,p x₀]) _ _ ⟨3,rfl⟩ ?_
  refine .contract r₀ [a₀,b₀,p x₀] [] _ _ ?_
  simp only [List.append_nil]
  -- the last strip along `x`
  refine .perm _ ([x₀,a₁,a₂,a₃] :: [a₀,b₀,p x₀] :: [Zl ++ [p a₁,p b₀]]) _ (List.Perm.swap _ _ _) ?_
  refine LabelSteps.rotate_second (row' := p x₀ :: [a₀,b₀]) ⟨2,rfl⟩ ?_
  refine .contract x₀ [a₁,a₂,a₃] [a₀,b₀] _ _ ?_
  -- the owner along `y₁`
  refine LabelSteps.rotate_second (row' := p a₁ :: (p b₀ :: Zl)) ?_ ?_
  · simpa using isRotated_swap_append Zl [p a₁,p b₀]
  refine .contract a₁ ([a₂,a₃] ++ [a₀,b₀]) (p b₀ :: Zl) _ _ ?_
  -- the loop of `r`
  refine .rotate _ (b₀ :: p b₀ :: (Zl ++ [a₂,a₃,a₀])) _ _ ?_ ?_
  · simpa [List.append_assoc] using isRotated_swap_append [a₂,a₃,a₀] (b₀ :: p b₀ :: Zl)
  refine .loop b₀ (Zl ++ [a₂,a₃,a₀]) _ _ ?_
  exact .rotate _ ([a₂,a₃,a₀] ++ Zl) _ _ (isRotated_swap_append Zl [a₂,a₃,a₀]) (.refl _)

/-- **The old region of the exit far from its owner contracts to one row**: the COPY node of `x` read from its deleted
root `xr` and then the leg `xl` of the surviving corner, the strip on the lead `u`, the corners of the surviving `P` and
of the deleted `Q` joined by their host ribbon, the last strip of the stem of the deleted `Q`, the vacuum on `r` and the
owner reading `u` and then `r`. -/
theorem exitFarOld_steps {xr xl s₁ s₂ s₃ d₀ d₁ d₂ g₂ q₁ q₂ q₃ j₁ : α} (XA : List α) :
    LabelSteps p [xr :: xl :: XA,[p xr,s₁,s₂,s₃],[p xl,p d₂,g₂],[d₀,d₁,d₂],[p d₀,q₁,q₂,q₃],[p j₁],[p s₃,j₁]]
      [[d₁,g₂] ++ XA ++ [s₁,s₂,q₁,q₂,q₃]] := by
  refine .perm _ ([p s₃,j₁] :: [p j₁] :: [p xr,s₁,s₂,s₃] :: (xr :: xl :: XA) :: [p xl,p d₂,g₂] ::
      [d₀,d₁,d₂] :: [[p d₀,q₁,q₂,q₃]]) _
    (by rw [List.perm_iff_count]; intro z; simp only [List.count_cons,List.count_nil]; omega) ?_
  -- the vacuum along `r`
  refine .rotate _ (j₁ :: [p s₃]) _ _ ⟨1,rfl⟩ ?_
  refine .contract j₁ [p s₃] [] _ _ ?_
  simp only [List.append_nil]
  -- the strip on `u`
  refine .perm _ ([p xr,s₁,s₂,s₃] :: [p s₃] :: (xr :: xl :: XA) :: [p xl,p d₂,g₂] :: [d₀,d₁,d₂] ::
      [[p d₀,q₁,q₂,q₃]]) _ (List.Perm.swap _ _ _) ?_
  refine .rotate _ (s₃ :: [p xr,s₁,s₂]) _ _ ⟨3,rfl⟩ ?_
  refine .contract s₃ [p xr,s₁,s₂] [] _ _ ?_
  simp only [List.append_nil]
  -- the COPY node of `x` along its deleted root
  refine .perm _ ((xr :: xl :: XA) :: [p xr,s₁,s₂] :: [p xl,p d₂,g₂] :: [d₀,d₁,d₂] :: [[p d₀,q₁,q₂,q₃]]) _
    (List.Perm.swap _ _ _) ?_
  refine .contract xr (xl :: XA) [s₁,s₂] _ _ ?_
  -- the surviving corner along its leg
  refine .contract xl (XA ++ [s₁,s₂]) [p d₂,g₂] _ _ ?_
  -- the deleted corner along the host ribbon
  refine .perm _ ([d₀,d₁,d₂] :: (XA ++ [s₁,s₂] ++ [p d₂,g₂]) :: [[p d₀,q₁,q₂,q₃]]) _ (List.Perm.swap _ _ _) ?_
  refine .rotate _ (d₂ :: [d₀,d₁]) _ _ ⟨2,rfl⟩ ?_
  refine LabelSteps.rotate_second (row' := p d₂ :: (g₂ :: (XA ++ [s₁,s₂]))) ?_ ?_
  · simpa [List.append_assoc] using isRotated_swap_append (XA ++ [s₁,s₂]) [p d₂,g₂]
  refine .contract d₂ [d₀,d₁] (g₂ :: (XA ++ [s₁,s₂])) _ _ ?_
  -- the last strip along the leg of the deleted corner
  refine .contract d₀ ([d₁] ++ g₂ :: (XA ++ [s₁,s₂])) [q₁,q₂,q₃] _ _ ?_
  simpa [List.append_assoc] using LabelSteps.refl (p := p) [[d₁,g₂] ++ XA ++ [s₁,s₂,q₁,q₂,q₃]]

/-- **The new region of the exit far from its owner contracts to the same row**: the last strip from `x`, the strip
`ℓ r x r''`, the vacuum on `r''`, the owner, and the outside path. -/
theorem exitFarNew_steps (hp : Function.Involutive p) {xr xl s₁ s₂ s₃ d₀ d₁ d₂ g₂ q₁ q₂ q₃ j₁ x₀ r₀ : α}
    (XA : List α) :
    LabelSteps p [xr :: xl :: XA,[p xr,s₁,s₂,s₃],[p xl,p d₂,g₂],[d₀,d₁,d₂],[x₀,q₁,q₂,q₃],[p d₀,p j₁,p x₀,r₀],[p r₀],
        [p s₃,j₁]]
      [[d₁,g₂] ++ XA ++ [s₁,s₂,q₁,q₂,q₃]] := by
  refine .perm _ ([p d₀,p j₁,p x₀,r₀] :: [p r₀] :: [x₀,q₁,q₂,q₃] :: [p s₃,j₁] :: [p xr,s₁,s₂,s₃] ::
      (xr :: xl :: XA) :: [p xl,p d₂,g₂] :: [[d₀,d₁,d₂]]) _
    (by rw [List.perm_iff_count]; intro z; simp only [List.count_cons,List.count_nil]; omega) ?_
  -- the moved vacuum along `r''`
  refine .rotate _ (r₀ :: [p d₀,p j₁,p x₀]) _ _ ⟨3,rfl⟩ ?_
  refine .contract r₀ [p d₀,p j₁,p x₀] [] _ _ ?_
  simp only [List.append_nil]
  -- the last strip along `x`
  refine .perm _ ([x₀,q₁,q₂,q₃] :: [p d₀,p j₁,p x₀] :: [p s₃,j₁] :: [p xr,s₁,s₂,s₃] :: (xr :: xl :: XA) ::
      [p xl,p d₂,g₂] :: [[d₀,d₁,d₂]]) _ (List.Perm.swap _ _ _) ?_
  refine LabelSteps.rotate_second (row' := p x₀ :: [p d₀,p j₁]) ⟨2,rfl⟩ ?_
  refine .contract x₀ [q₁,q₂,q₃] [p d₀,p j₁] _ _ ?_
  -- the owner along `r`
  refine .perm _ ([p s₃,j₁] :: ([q₁,q₂,q₃] ++ [p d₀,p j₁]) :: [p xr,s₁,s₂,s₃] :: (xr :: xl :: XA) ::
      [p xl,p d₂,g₂] :: [[d₀,d₁,d₂]]) _ (List.Perm.swap _ _ _) ?_
  refine .rotate _ (j₁ :: [p s₃]) _ _ ⟨1,rfl⟩ ?_
  refine LabelSteps.rotate_second (row' := p j₁ :: [q₁,q₂,q₃,p d₀]) ⟨4,rfl⟩ ?_
  refine .contract j₁ [p s₃] [q₁,q₂,q₃,p d₀] _ _ ?_
  -- the strip on `u`
  refine .perm _ ([p xr,s₁,s₂,s₃] :: ([p s₃] ++ [q₁,q₂,q₃,p d₀]) :: (xr :: xl :: XA) :: [p xl,p d₂,g₂] ::
      [[d₀,d₁,d₂]]) _ (List.Perm.swap _ _ _) ?_
  refine .rotate _ (s₃ :: [p xr,s₁,s₂]) _ _ ⟨3,rfl⟩ ?_
  refine .contract s₃ [p xr,s₁,s₂] [q₁,q₂,q₃,p d₀] _ _ ?_
  -- the COPY node of `x` along its deleted root
  refine .perm _ ((xr :: xl :: XA) :: ([p xr,s₁,s₂] ++ [q₁,q₂,q₃,p d₀]) :: [p xl,p d₂,g₂] :: [[d₀,d₁,d₂]]) _
    (List.Perm.swap _ _ _) ?_
  refine .contract xr (xl :: XA) [s₁,s₂,q₁,q₂,q₃,p d₀] _ _ ?_
  -- the surviving corner along its leg
  refine .contract xl (XA ++ [s₁,s₂,q₁,q₂,q₃,p d₀]) [p d₂,g₂] _ _ ?_
  -- the deleted corner along the host ribbon
  refine .perm _ ([d₀,d₁,d₂] :: [XA ++ [s₁,s₂,q₁,q₂,q₃,p d₀] ++ [p d₂,g₂]]) _ (List.Perm.swap _ _ _) ?_
  refine .rotate _ (d₂ :: [d₀,d₁]) _ _ ⟨2,rfl⟩ ?_
  refine LabelSteps.rotate_second (row' := p d₂ :: (g₂ :: (XA ++ [s₁,s₂,q₁,q₂,q₃,p d₀]))) ?_ ?_
  · simpa [List.append_assoc] using isRotated_swap_append (XA ++ [s₁,s₂,q₁,q₂,q₃,p d₀]) [p d₂,g₂]
  refine .contract d₂ [d₀,d₁] (g₂ :: (XA ++ [s₁,s₂,q₁,q₂,q₃,p d₀])) _ _ ?_
  -- the loop of the leg of the deleted corner
  refine .rotate _ (p d₀ :: p (p d₀) :: ([d₁,g₂] ++ XA ++ [s₁,s₂,q₁,q₂,q₃])) _ _ ?_ ?_
  · rw [hp d₀]
    simpa [List.append_assoc] using isRotated_swap_append (d₀ :: d₁ :: g₂ :: (XA ++ [s₁,s₂,q₁,q₂,q₃])) [p d₀]
  exact .loop (p d₀) _ _ _ (.refl _)

end SymPlGH.Source.MapCode
