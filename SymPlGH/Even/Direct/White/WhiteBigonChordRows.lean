module

public import SymPlGH.Even.Direct.ChordPlanarSteps

/-!
# The two regions of the chord contract to the boundary row

See Theorem 14.10 and Lemma 14.23. Label rows of the old region of a white
bigon read as one chord: the two COPY nodes read from the roots of the deleted corners (`xr`, `yr`) followed by the
legs of the surviving corners (`xl`, `yl`), the two strips, the four corners, the corners of the rest of the segment
and the interior, a disk on the inner sides `u`, `w` of the strips or two disks, one on each. They contract to the
boundary row: the legs of the segment in reverse order, the other legs of `x`, the outer side `e₁`, the host ribbons
`a`, `b`, the other legs of `y`, the outer side `e₃` (`chordOld_steps_one`, `chordOld_steps_two`). The new region, the
COPY nodes without the deleted roots, the interior writing `e₁`, the surviving `Q` and the unfolded segment, contracts
to the same row when the interior is one disk (`chordNew_steps_one`), and to the row `[e₁]` and the rest of the row
when it is two disks (`chordNew_steps_two`).
-/

@[expose] public section

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Source.MapCode

variable {α : Type} [DecidableEq α] (p : α → α)

/-- The boundary row of the chord. -/
def chordBoundary (rs XA : List α) (e₁L aL bL : α) (YA : List α) (e₃L : α) : List α :=
  rs ++ XA ++ [e₁L, aL, bL] ++ YA ++ [e₃L]

/-- The old region after the strips, the COPY nodes and the corners of the face of `P` are contracted: the corners of
the face of `Q` and the rest of the segment close the row. -/
theorem chordOld_tail (hp : Function.Involutive p) {xl e₁L aL bL ly₂L e₃L cL h₂L dL : α} {XA YA : List α}
    (cs : List (α × α)) (last : (cs.getLast?.map Prod.snd).getD dL = p cL) :
    LabelSteps p ((YA ++ [e₃L, ly₂L] ++ xl :: XA ++ [e₁L, aL, bL]) :: [p ly₂L, cL, h₂L] :: [p xl, p h₂L, dL] ::
        cornerRows p dL cs)
      [chordBoundary ((cs.map Prod.fst).reverse) XA e₁L aL bL YA e₃L] := by
  refine .rotate _ (ly₂L :: (xl :: XA ++ [e₁L, aL, bL] ++ YA ++ [e₃L])) _ _ ?_ ?_
  · simpa [List.append_assoc] using isRotated_swap_append (YA ++ [e₃L]) (ly₂L :: xl :: XA ++ [e₁L, aL, bL])
  refine .contract ly₂L (xl :: XA ++ [e₁L, aL, bL] ++ YA ++ [e₃L]) [cL, h₂L] _ _ ?_
  refine .rotate _ (h₂L :: (xl :: XA ++ [e₁L, aL, bL] ++ YA ++ [e₃L, cL])) _ _ ?_ ?_
  · simpa [List.append_assoc] using
      isRotated_swap_append (xl :: XA ++ [e₁L, aL, bL] ++ YA ++ [e₃L, cL]) [h₂L]
  refine LabelSteps.rotate_second (row' := [p h₂L, dL, p xl]) ⟨1, rfl⟩ ?_
  refine .contract h₂L (xl :: XA ++ [e₁L, aL, bL] ++ YA ++ [e₃L, cL]) [dL, p xl] _ _ ?_
  refine .rotate _ (p xl :: p (p xl) :: (XA ++ [e₁L, aL, bL] ++ YA ++ [e₃L, cL, dL])) _ _ ?_ ?_
  · rw [hp xl]
    simpa [List.append_assoc] using
      isRotated_swap_append (xl :: XA ++ [e₁L, aL, bL] ++ YA ++ [e₃L, cL, dL]) [p xl]
  refine .loop (p xl) _ _ _ ?_
  refine .rotate _ ([e₃L, cL] ++ [dL] ++ (XA ++ [e₁L, aL, bL] ++ YA)) _ _ ?_ ?_
  · simpa [List.append_assoc] using isRotated_swap_append (XA ++ [e₁L, aL, bL] ++ YA) [e₃L, cL, dL]
  have chain := cornerChain_steps p [e₃L, cL] cs dL (XA ++ [e₁L, aL, bL] ++ YA) []
  rw [List.append_nil, last] at chain
  refine chain.trans ?_
  refine .rotate _ (cL :: p cL :: ((cs.map Prod.fst).reverse ++ (XA ++ [e₁L, aL, bL] ++ YA) ++ [e₃L])) _ _ ?_ ?_
  · simpa [List.append_assoc] using
      isRotated_swap_append [e₃L] (cL :: p cL :: ((cs.map Prod.fst).reverse ++ (XA ++ [e₁L, aL, bL] ++ YA)))
  refine .loop cL _ _ _ ?_
  simpa [chordBoundary, List.append_assoc] using LabelSteps.refl (p := p)
    [(cs.map Prod.fst).reverse ++ XA ++ [e₁L, aL, bL] ++ YA ++ [e₃L]]

/-- **The old region of the chord with one disk inside contracts to the boundary row**
(Theorem 14.10 and Lemma 14.23). -/
theorem chordOld_steps_one (hp : Function.Involutive p)
    {xr xl yr yl e₁L uL lx₁L ly₂L wL e₃L aL h₁L bL cL h₂L dL : α} {XA YA : List α} (cs : List (α × α))
    (last : (cs.getLast?.map Prod.snd).getD dL = p cL) (rowsO : List (List α))
    (disk : LabelSteps p rowsO [[p uL, p wL]]) :
    LabelSteps p ((xr :: xl :: XA) :: (yr :: yl :: YA) :: [p xr, e₁L, lx₁L, uL] :: [ly₂L, wL, p yr, e₃L] ::
        [p lx₁L, aL, h₁L] :: [p yl, p h₁L, bL] :: [p ly₂L, cL, h₂L] :: [p xl, p h₂L, dL] ::
        (rowsO ++ cornerRows p dL cs))
      [chordBoundary ((cs.map Prod.fst).reverse) XA e₁L aL bL YA e₃L] := by
  refine .perm _ (rowsO ++ ([p xr, e₁L, lx₁L, uL] :: [ly₂L, wL, p yr, e₃L] :: (xr :: xl :: XA) ::
      (yr :: yl :: YA) :: [p lx₁L, aL, h₁L] :: [p yl, p h₁L, bL] :: [p ly₂L, cL, h₂L] :: [p xl, p h₂L, dL] ::
        cornerRows p dL cs)) _
    (by rw [List.perm_iff_count]; intro z; simp only [List.count_cons, List.count_append]; omega) ?_
  refine (disk.append_rows _).trans ?_
  simp only [List.singleton_append]
  -- the interior joins the strip of `x` along `u`
  refine .perm _ ([p xr, e₁L, lx₁L, uL] :: [p uL, p wL] :: [ly₂L, wL, p yr, e₃L] :: (xr :: xl :: XA) ::
      (yr :: yl :: YA) :: [p lx₁L, aL, h₁L] :: [p yl, p h₁L, bL] :: [p ly₂L, cL, h₂L] :: [p xl, p h₂L, dL] ::
        cornerRows p dL cs) _ (List.Perm.swap _ _ _) ?_
  refine .rotate _ (uL :: [p xr, e₁L, lx₁L]) _ _ ⟨3, rfl⟩ ?_
  refine .contract uL [p xr, e₁L, lx₁L] [p wL] _ _ ?_
  -- and the strip of `y` along `w`
  refine .perm _ ([ly₂L, wL, p yr, e₃L] :: [p xr, e₁L, lx₁L, p wL] :: (xr :: xl :: XA) ::
      (yr :: yl :: YA) :: [p lx₁L, aL, h₁L] :: [p yl, p h₁L, bL] :: [p ly₂L, cL, h₂L] :: [p xl, p h₂L, dL] ::
        cornerRows p dL cs) _ (List.Perm.swap _ _ _) ?_
  refine .rotate _ (wL :: [p yr, e₃L, ly₂L]) _ _ ⟨1, rfl⟩ ?_
  refine LabelSteps.rotate_second (row' := p wL :: [p xr, e₁L, lx₁L]) ⟨3, rfl⟩ ?_
  refine .contract wL [p yr, e₃L, ly₂L] [p xr, e₁L, lx₁L] _ _ ?_
  -- the COPY node of `x` along its deleted root
  refine .perm _ ((xr :: xl :: XA) :: [p yr, e₃L, ly₂L, p xr, e₁L, lx₁L] :: (yr :: yl :: YA) ::
      [p lx₁L, aL, h₁L] :: [p yl, p h₁L, bL] :: [p ly₂L, cL, h₂L] :: [p xl, p h₂L, dL] :: cornerRows p dL cs) _
    (List.Perm.swap _ _ _) ?_
  refine LabelSteps.rotate_second (row' := p xr :: [e₁L, lx₁L, p yr, e₃L, ly₂L]) ⟨3, rfl⟩ ?_
  refine .contract xr (xl :: XA) [e₁L, lx₁L, p yr, e₃L, ly₂L] _ _ ?_
  -- the COPY node of `y` along its deleted root
  refine .perm _ ((yr :: yl :: YA) :: (xl :: XA ++ [e₁L, lx₁L, p yr, e₃L, ly₂L]) ::
      [p lx₁L, aL, h₁L] :: [p yl, p h₁L, bL] :: [p ly₂L, cL, h₂L] :: [p xl, p h₂L, dL] :: cornerRows p dL cs) _
    (List.Perm.swap _ _ _) ?_
  refine LabelSteps.rotate_second (row' := p yr :: ([e₃L, ly₂L] ++ xl :: XA ++ [e₁L, lx₁L])) ?_ ?_
  · simpa [List.append_assoc] using isRotated_swap_append (xl :: XA ++ [e₁L, lx₁L]) [p yr, e₃L, ly₂L]
  refine .contract yr (yl :: YA) ([e₃L, ly₂L] ++ xl :: XA ++ [e₁L, lx₁L]) _ _ ?_
  -- the deleted `P` along its leg, the surviving `Q` along the host ribbon `h₁`, the loop of the leg of `Q`
  refine .rotate _ (lx₁L :: (yl :: YA ++ [e₃L, ly₂L] ++ xl :: XA ++ [e₁L])) _ _ ?_ ?_
  · simpa [List.append_assoc] using isRotated_swap_append (yl :: YA ++ [e₃L, ly₂L] ++ xl :: XA ++ [e₁L]) [lx₁L]
  refine .contract lx₁L (yl :: YA ++ [e₃L, ly₂L] ++ xl :: XA ++ [e₁L]) [aL, h₁L] _ _ ?_
  refine .rotate _ (h₁L :: (yl :: YA ++ [e₃L, ly₂L] ++ xl :: XA ++ [e₁L, aL])) _ _ ?_ ?_
  · simpa [List.append_assoc] using isRotated_swap_append (yl :: YA ++ [e₃L, ly₂L] ++ xl :: XA ++ [e₁L, aL]) [h₁L]
  refine LabelSteps.rotate_second (row' := p h₁L :: [bL, p yl]) ⟨1, rfl⟩ ?_
  refine .contract h₁L (yl :: YA ++ [e₃L, ly₂L] ++ xl :: XA ++ [e₁L, aL]) [bL, p yl] _ _ ?_
  refine .rotate _ (p yl :: p (p yl) :: (YA ++ [e₃L, ly₂L] ++ xl :: XA ++ [e₁L, aL, bL])) _ _ ?_ ?_
  · rw [hp yl]
    simpa [List.append_assoc] using isRotated_swap_append (yl :: YA ++ [e₃L, ly₂L] ++ xl :: XA ++ [e₁L, aL, bL]) [p yl]
  refine .loop (p yl) _ _ _ ?_
  exact chordOld_tail p hp cs last

/-- **The old region of the chord with two disks inside contracts to the boundary row**
(Theorem 14.10 and Lemma 14.23): one disk
on `u`, one on `w`. -/
theorem chordOld_steps_two (hp : Function.Involutive p)
    {xr xl yr yl e₁L uL lx₁L ly₂L wL e₃L aL h₁L bL cL h₂L dL : α} {XA YA : List α} (cs : List (α × α))
    (last : (cs.getLast?.map Prod.snd).getD dL = p cL) (rowsU rowsW : List (List α))
    (diskU : LabelSteps p rowsU [[p uL]]) (diskW : LabelSteps p rowsW [[p wL]]) :
    LabelSteps p ((xr :: xl :: XA) :: (yr :: yl :: YA) :: [p xr, e₁L, lx₁L, uL] :: [ly₂L, wL, p yr, e₃L] ::
        [p lx₁L, aL, h₁L] :: [p yl, p h₁L, bL] :: [p ly₂L, cL, h₂L] :: [p xl, p h₂L, dL] ::
        ((rowsU ++ rowsW) ++ cornerRows p dL cs))
      [chordBoundary ((cs.map Prod.fst).reverse) XA e₁L aL bL YA e₃L] := by
  refine .perm _ (rowsU ++ (rowsW ++ ([p xr, e₁L, lx₁L, uL] :: [ly₂L, wL, p yr, e₃L] :: (xr :: xl :: XA) ::
      (yr :: yl :: YA) :: [p lx₁L, aL, h₁L] :: [p yl, p h₁L, bL] :: [p ly₂L, cL, h₂L] :: [p xl, p h₂L, dL] ::
        cornerRows p dL cs))) _
    (by rw [List.perm_iff_count]; intro z; simp only [List.count_cons, List.count_append]; omega) ?_
  refine (diskU.append_rows _).trans ?_
  simp only [List.singleton_append]
  refine .perm _ (rowsW ++ ([p uL] :: [p xr, e₁L, lx₁L, uL] :: [ly₂L, wL, p yr, e₃L] :: (xr :: xl :: XA) ::
      (yr :: yl :: YA) :: [p lx₁L, aL, h₁L] :: [p yl, p h₁L, bL] :: [p ly₂L, cL, h₂L] :: [p xl, p h₂L, dL] ::
        cornerRows p dL cs)) _
    (by rw [List.perm_iff_count]; intro z; simp only [List.count_cons, List.count_append]; omega) ?_
  refine (diskW.append_rows _).trans ?_
  simp only [List.singleton_append]
  -- the disk on `u` joins the strip of `x`, the disk on `w` the strip of `y`
  refine .perm _ ([p xr, e₁L, lx₁L, uL] :: [p uL] :: [ly₂L, wL, p yr, e₃L] :: [p wL] :: (xr :: xl :: XA) ::
      (yr :: yl :: YA) :: [p lx₁L, aL, h₁L] :: [p yl, p h₁L, bL] :: [p ly₂L, cL, h₂L] :: [p xl, p h₂L, dL] ::
        cornerRows p dL cs) _
    (by rw [List.perm_iff_count]; intro z; simp only [List.count_cons, List.count_append]; omega) ?_
  refine .rotate _ (uL :: [p xr, e₁L, lx₁L]) _ _ ⟨3, rfl⟩ ?_
  refine .contract uL [p xr, e₁L, lx₁L] [] _ _ ?_
  refine .perm _ ([ly₂L, wL, p yr, e₃L] :: [p wL] :: ([p xr, e₁L, lx₁L] ++ []) :: (xr :: xl :: XA) ::
      (yr :: yl :: YA) :: [p lx₁L, aL, h₁L] :: [p yl, p h₁L, bL] :: [p ly₂L, cL, h₂L] :: [p xl, p h₂L, dL] ::
        cornerRows p dL cs) _
    (by rw [List.perm_iff_count]; intro z; simp only [List.count_cons, List.count_append]; omega) ?_
  refine .rotate _ (wL :: [p yr, e₃L, ly₂L]) _ _ ⟨1, rfl⟩ ?_
  refine .contract wL [p yr, e₃L, ly₂L] [] _ _ ?_
  simp only [List.append_nil]
  -- the COPY nodes along the deleted roots
  refine .perm _ ((xr :: xl :: XA) :: [p xr, e₁L, lx₁L] :: (yr :: yl :: YA) :: [p yr, e₃L, ly₂L] ::
      [p lx₁L, aL, h₁L] :: [p yl, p h₁L, bL] :: [p ly₂L, cL, h₂L] :: [p xl, p h₂L, dL] :: cornerRows p dL cs) _
    (by rw [List.perm_iff_count]; intro z; simp only [List.count_cons, List.count_append]; omega) ?_
  refine .contract xr (xl :: XA) [e₁L, lx₁L] _ _ ?_
  refine .perm _ ((yr :: yl :: YA) :: [p yr, e₃L, ly₂L] :: (xl :: XA ++ [e₁L, lx₁L]) ::
      [p lx₁L, aL, h₁L] :: [p yl, p h₁L, bL] :: [p ly₂L, cL, h₂L] :: [p xl, p h₂L, dL] :: cornerRows p dL cs) _
    (by rw [List.perm_iff_count]; intro z; simp only [List.count_cons]; omega) ?_
  refine .contract yr (yl :: YA) [e₃L, ly₂L] _ _ ?_
  -- the deleted `P` and the surviving `Q` join the row of `x`
  refine .perm _ ((xl :: XA ++ [e₁L, lx₁L]) :: [p lx₁L, aL, h₁L] :: (yl :: YA ++ [e₃L, ly₂L]) ::
      [p yl, p h₁L, bL] :: [p ly₂L, cL, h₂L] :: [p xl, p h₂L, dL] :: cornerRows p dL cs) _
    (by rw [List.perm_iff_count]; intro z; simp only [List.count_cons, List.count_append]; omega) ?_
  refine .rotate _ (lx₁L :: (xl :: XA ++ [e₁L])) _ _ ?_ ?_
  · simpa [List.append_assoc] using isRotated_swap_append (xl :: XA ++ [e₁L]) [lx₁L]
  refine .contract lx₁L (xl :: XA ++ [e₁L]) [aL, h₁L] _ _ ?_
  refine .perm _ ((xl :: XA ++ [e₁L] ++ [aL, h₁L]) :: [p yl, p h₁L, bL] :: (yl :: YA ++ [e₃L, ly₂L]) ::
      [p ly₂L, cL, h₂L] :: [p xl, p h₂L, dL] :: cornerRows p dL cs) _
    (List.Perm.cons _ (List.Perm.swap _ _ _)) ?_
  refine .rotate _ (h₁L :: (xl :: XA ++ [e₁L, aL])) _ _ ?_ ?_
  · simpa [List.append_assoc] using isRotated_swap_append (xl :: XA ++ [e₁L, aL]) [h₁L]
  refine LabelSteps.rotate_second (row' := p h₁L :: [bL, p yl]) ⟨1, rfl⟩ ?_
  refine .contract h₁L (xl :: XA ++ [e₁L, aL]) [bL, p yl] _ _ ?_
  -- the row of `y` joins along the leg of the surviving `Q`
  refine .perm _ ((yl :: YA ++ [e₃L, ly₂L]) :: (xl :: XA ++ [e₁L, aL] ++ [bL, p yl]) ::
      [p ly₂L, cL, h₂L] :: [p xl, p h₂L, dL] :: cornerRows p dL cs) _ (List.Perm.swap _ _ _) ?_
  refine LabelSteps.rotate_second (row' := p yl :: (xl :: XA ++ [e₁L, aL, bL])) ?_ ?_
  · simpa [List.append_assoc] using isRotated_swap_append (xl :: XA ++ [e₁L, aL, bL]) [p yl]
  refine .contract yl (YA ++ [e₃L, ly₂L]) (xl :: XA ++ [e₁L, aL, bL]) _ _ ?_
  simpa [List.append_assoc] using chordOld_tail p hp (xl := xl) (e₁L := e₁L) (aL := aL) (bL := bL)
    (ly₂L := ly₂L) (e₃L := e₃L) (cL := cL) (h₂L := h₂L) (XA := XA) (YA := YA) cs last

/-- The new region after the interior and the first term are contracted: the rest of the segment, the surviving `Q`
and the COPY node of `y` close the row. -/
theorem chordNew_tail (P : List α) {yl aL bL cL dL y₁L e₃L : α} {XA YA : List α}
    (ts : List (α × α × α × α × α)) (lastX : termsLastX dL ts = p cL) (last_y : termsLastY y₁L ts = e₃L) :
    LabelSteps p ((XA ++ P ++ [aL, dL] ++ [y₁L]) :: [p yl, cL, bL] :: (yl :: YA) :: termRows p dL y₁L ts)
      [YA ++ [e₃L] ++ (ts.map (·.1)).reverse ++ XA ++ P ++ [aL, bL]] := by
  refine .rotate _ ((P ++ [aL]) ++ [dL, y₁L] ++ XA) _ _ ?_ ?_
  · simpa [List.append_assoc] using isRotated_swap_append XA (P ++ [aL, dL] ++ [y₁L])
  refine .perm _ (((P ++ [aL]) ++ [dL, y₁L] ++ XA) :: (termRows p dL y₁L ts ++ [[p yl, cL, bL], yl :: YA])) _
    (by rw [List.perm_iff_count]; intro z; simp only [List.count_cons, List.count_append, List.count_nil]; omega) ?_
  refine (termChain_steps p (P ++ [aL]) ts dL y₁L XA _).trans ?_
  rw [lastX, last_y]
  -- the surviving `Q` along `c`
  refine .rotate _ (p cL :: ([e₃L] ++ (ts.map (·.1)).reverse ++ XA ++ P ++ [aL])) _ _ ?_ ?_
  · simpa [List.append_assoc] using
      isRotated_swap_append (P ++ [aL]) (p cL :: e₃L :: ((ts.map (·.1)).reverse ++ XA))
  refine .perm _ ([p yl, cL, bL] :: (p cL :: ([e₃L] ++ (ts.map (·.1)).reverse ++ XA ++ P ++ [aL])) ::
      [yl :: YA]) _ (List.Perm.swap _ _ _) ?_
  refine .rotate _ (cL :: [bL, p yl]) _ _ ⟨1, rfl⟩ ?_
  refine .contract cL [bL, p yl] ([e₃L] ++ (ts.map (·.1)).reverse ++ XA ++ P ++ [aL]) _ _ ?_
  -- the COPY node of `y` along the leg of the surviving `Q`
  refine .perm _ ((yl :: YA) :: ([bL, p yl] ++ ([e₃L] ++ (ts.map (·.1)).reverse ++ XA ++ P ++ [aL])) :: []) _
    (List.Perm.swap _ _ _) ?_
  refine LabelSteps.rotate_second (row' := p yl :: ([e₃L] ++ (ts.map (·.1)).reverse ++ XA ++ P ++ [aL, bL])) ?_ ?_
  · simpa [List.append_assoc] using
      isRotated_swap_append [bL] (p yl :: ([e₃L] ++ (ts.map (·.1)).reverse ++ XA ++ P ++ [aL]))
  refine .contract yl YA ([e₃L] ++ (ts.map (·.1)).reverse ++ XA ++ P ++ [aL, bL]) _ _ ?_
  simpa [List.append_assoc] using
    LabelSteps.refl (p := p) [YA ++ [e₃L] ++ (ts.map (·.1)).reverse ++ XA ++ P ++ [aL, bL]]

/-- **The new region of the chord with one disk inside contracts to the boundary row**
(Theorem 14.10 and Lemma 14.23). -/
theorem chordNew_steps_one
    {xl yl e₁L wL ℓ₁L yo₁L y₁L aL bL cL dL e₃L : α} {XA YA : List α} (ts : List (α × α × α × α × α))
    (lastX : termsLastX dL ts = p cL) (last_y : termsLastY y₁L ts = e₃L) (rowsO : List (List α))
    (disk : LabelSteps p rowsO [[e₁L, p wL]]) :
    LabelSteps p ((xl :: XA) :: (yl :: YA) :: [p xl, wL, ℓ₁L, yo₁L] :: [p yo₁L, y₁L] :: [p ℓ₁L, aL, dL] ::
        [p yl, cL, bL] :: (rowsO ++ termRows p dL y₁L ts))
      [chordBoundary ((ts.map (·.1)).reverse) XA e₁L aL bL YA e₃L] := by
  refine .perm _ (rowsO ++ ([p xl, wL, ℓ₁L, yo₁L] :: (xl :: XA) :: [p ℓ₁L, aL, dL] :: [p yo₁L, y₁L] ::
      [p yl, cL, bL] :: (yl :: YA) :: termRows p dL y₁L ts)) _
    (by rw [List.perm_iff_count]; intro z; simp only [List.count_cons, List.count_append]; omega) ?_
  refine (disk.append_rows _).trans ?_
  simp only [List.singleton_append]
  -- the first strip along `w`
  refine .perm _ ([p xl, wL, ℓ₁L, yo₁L] :: [e₁L, p wL] :: (xl :: XA) :: [p ℓ₁L, aL, dL] :: [p yo₁L, y₁L] ::
      [p yl, cL, bL] :: (yl :: YA) :: termRows p dL y₁L ts) _ (List.Perm.swap _ _ _) ?_
  refine .rotate _ (wL :: [ℓ₁L, yo₁L, p xl]) _ _ ⟨1, rfl⟩ ?_
  refine LabelSteps.rotate_second (row' := p wL :: [e₁L]) ⟨1, rfl⟩ ?_
  refine .contract wL [ℓ₁L, yo₁L, p xl] [e₁L] _ _ ?_
  -- the COPY node of `x` along the leg of the surviving `P`
  refine .perm _ ((xl :: XA) :: [ℓ₁L, yo₁L, p xl, e₁L] :: [p ℓ₁L, aL, dL] :: [p yo₁L, y₁L] ::
      [p yl, cL, bL] :: (yl :: YA) :: termRows p dL y₁L ts) _ (List.Perm.swap _ _ _) ?_
  refine LabelSteps.rotate_second (row' := p xl :: [e₁L, ℓ₁L, yo₁L]) ⟨2, rfl⟩ ?_
  refine .contract xl XA [e₁L, ℓ₁L, yo₁L] _ _ ?_
  -- the first corner along its new leg, the first junction along `yo₁`
  refine .rotate _ (ℓ₁L :: ([yo₁L] ++ XA ++ [e₁L])) _ _ ?_ ?_
  · simpa [List.append_assoc] using isRotated_swap_append (XA ++ [e₁L]) [ℓ₁L, yo₁L]
  refine .contract ℓ₁L ([yo₁L] ++ XA ++ [e₁L]) [aL, dL] _ _ ?_
  refine .perm _ (([yo₁L] ++ XA ++ [e₁L] ++ [aL, dL]) :: [p yo₁L, y₁L] :: [p yl, cL, bL] :: (yl :: YA) ::
      termRows p dL y₁L ts) _ (List.Perm.refl _) ?_
  refine .contract yo₁L (XA ++ [e₁L] ++ [aL, dL]) [y₁L] _ _ ?_
  simpa [chordBoundary, List.append_assoc] using
    (chordNew_tail p [e₁L] (yl := yl) (aL := aL) (bL := bL) (cL := cL) (dL := dL) (y₁L := y₁L) (e₃L := e₃L)
      (XA := XA) (YA := YA) ts lastX last_y).trans
    (.rotate _ ((ts.map (·.1)).reverse ++ XA ++ [e₁L] ++ [aL, bL] ++ YA ++ [e₃L]) [] _ (by
      simpa [List.append_assoc] using
        isRotated_swap_append (YA ++ [e₃L]) ((ts.map (·.1)).reverse ++ XA ++ [e₁L] ++ [aL, bL])) (.refl _))

/-- **The new region of the chord with two disks inside contracts to the row `[e₁]` and the rest of the boundary
row** (Theorem 14.10 and Lemma 14.23): the disk on `u` now hangs on `e₁`. -/
theorem chordNew_steps_two
    {xl yl e₁L wL ℓ₁L yo₁L y₁L aL bL cL dL e₃L : α} {XA YA : List α} (ts : List (α × α × α × α × α))
    (lastX : termsLastX dL ts = p cL) (last_y : termsLastY y₁L ts = e₃L) (rowsU rowsW : List (List α))
    (diskU : LabelSteps p rowsU [[e₁L]]) (diskW : LabelSteps p rowsW [[p wL]]) :
    LabelSteps p ((xl :: XA) :: (yl :: YA) :: [p xl, wL, ℓ₁L, yo₁L] :: [p yo₁L, y₁L] :: [p ℓ₁L, aL, dL] ::
        [p yl, cL, bL] :: ((rowsU ++ rowsW) ++ termRows p dL y₁L ts))
      [[e₁L], [aL, bL] ++ YA ++ [e₃L] ++ (ts.map (·.1)).reverse ++ XA] := by
  refine .perm _ (rowsU ++ (rowsW ++ ([p xl, wL, ℓ₁L, yo₁L] :: (xl :: XA) :: [p ℓ₁L, aL, dL] :: [p yo₁L, y₁L] ::
      [p yl, cL, bL] :: (yl :: YA) :: termRows p dL y₁L ts))) _
    (by rw [List.perm_iff_count]; intro z; simp only [List.count_cons, List.count_append]; omega) ?_
  refine (diskU.append_rows _).trans ?_
  simp only [List.singleton_append]
  refine .perm _ (rowsW ++ ([e₁L] :: [p xl, wL, ℓ₁L, yo₁L] :: (xl :: XA) :: [p ℓ₁L, aL, dL] :: [p yo₁L, y₁L] ::
      [p yl, cL, bL] :: (yl :: YA) :: termRows p dL y₁L ts)) _
    (by rw [List.perm_iff_count]; intro z; simp only [List.count_cons, List.count_append]; omega) ?_
  refine (diskW.append_rows _).trans ?_
  simp only [List.singleton_append]
  -- the first strip along `w`
  refine .perm _ ([p xl, wL, ℓ₁L, yo₁L] :: [p wL] :: (xl :: XA) :: [p ℓ₁L, aL, dL] :: [p yo₁L, y₁L] ::
      [p yl, cL, bL] :: (yl :: YA) :: termRows p dL y₁L ts ++ [[e₁L]]) _
    (by rw [List.perm_iff_count]; intro z; simp only [List.count_cons, List.count_append, List.count_nil]; omega) ?_
  refine .rotate _ (wL :: [ℓ₁L, yo₁L, p xl]) _ _ ⟨1, rfl⟩ ?_
  refine .contract wL [ℓ₁L, yo₁L, p xl] [] _ _ ?_
  simp only [List.append_nil]
  refine .perm _ ((xl :: XA) :: [ℓ₁L, yo₁L, p xl] :: [p ℓ₁L, aL, dL] :: [p yo₁L, y₁L] ::
      [p yl, cL, bL] :: (yl :: YA) :: termRows p dL y₁L ts ++ [[e₁L]]) _ (List.Perm.swap _ _ _) ?_
  refine LabelSteps.rotate_second (row' := p xl :: [ℓ₁L, yo₁L]) ⟨2, rfl⟩ ?_
  refine .contract xl XA [ℓ₁L, yo₁L] _ _ ?_
  refine .rotate _ (ℓ₁L :: ([yo₁L] ++ XA)) _ _ ?_ ?_
  · simpa [List.append_assoc] using isRotated_swap_append XA [ℓ₁L, yo₁L]
  refine .contract ℓ₁L ([yo₁L] ++ XA) [aL, dL] _ _ ?_
  refine .contract yo₁L (XA ++ [aL, dL]) [y₁L] _ _ ?_
  have tail := chordNew_tail p [] (yl := yl) (aL := aL) (bL := bL) (cL := cL) (dL := dL) (y₁L := y₁L) (e₃L := e₃L)
    (XA := XA) (YA := YA) ts lastX last_y
  simp only [List.append_nil] at tail
  have tail' := tail.append_rows [[e₁L]]
  refine tail'.trans ?_
  refine .rotate _ ([aL, bL] ++ YA ++ [e₃L] ++ (ts.map (·.1)).reverse ++ XA) _ _ ?_ ?_
  · simpa [List.append_assoc] using isRotated_swap_append (YA ++ [e₃L] ++ (ts.map (·.1)).reverse ++ XA) [aL, bL]
  exact .perm _ [[e₁L], [aL, bL] ++ YA ++ [e₃L] ++ (ts.map (·.1)).reverse ++ XA] _ (List.Perm.swap _ _ _) (.refl _)

end SymPlGH.Source.MapCode
