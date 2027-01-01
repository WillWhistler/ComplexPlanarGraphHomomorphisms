module

public import SymPlGH.Even.Direct.LabelSteps

/-!
# The corner pass replaces a region by a plane filling of its boundary

See Section 14. Steps on port label rows used by the corner pass and the
bundling of a stem: a row carrying a block `W` and a row carrying the reversed mates of `W` merge into one row
(`zip_steps`); a row ending at a host ribbon takes in the rows of the fringe leaves of a host path one by one, each
adding its crossings behind the host ribbon (`hostPath_steps`).
-/

@[expose] public section

set_option autoImplicit false

namespace SymPlGH.Source.MapCode

variable {α : Type} [DecidableEq α] (p : α → α)

/-- A block followed by the reversed mates of its labels cancels by adjacent loops. -/
theorem cancel_steps (hp : ∀ a, p (p a) = a) (Z : List α) :
    ∀ (W : List α) (rest : List (List α)), LabelSteps p ((W ++ Z ++ (W.map p).reverse) :: rest) (Z :: rest)
  | [], rest => by simpa using LabelSteps.refl (p := p) (Z :: rest)
  | v :: V, rest => by
      refine .rotate _ (p v :: v :: (V ++ Z ++ (V.map p).reverse)) _ _ ?_ ?_
      · have : v :: V ++ Z ++ ((v :: V).map p).reverse = (v :: (V ++ Z ++ (V.map p).reverse)) ++ [p v] := by simp
        rw [this]
        exact List.isRotated_concat _ _
      have := LabelSteps.loop (p := p) (p v) (V ++ Z ++ (V.map p).reverse) rest _ (cancel_steps hp Z V rest)
      rwa [hp] at this

/-- **Two rows carrying a block and its reversed mates merge** (Lemma 14.23): `W ++ X` and
`(W.map p).reverse ++ Y` reduce to
`X ++ Y`, for `W` not empty. -/
theorem zip_steps (hp : ∀ a, p (p a) = a) (w : α) (W X Y : List α) (rest : List (List α)) :
    LabelSteps p ((w :: W ++ X) :: (((w :: W).map p).reverse ++ Y) :: rest) ((X ++ Y) :: rest) := by
  refine LabelSteps.rotate_second (row' := p w :: (Y ++ (W.map p).reverse)) ?_ ?_
  · have : ((w :: W).map p).reverse ++ Y = (W.map p).reverse ++ (p w :: Y) := by simp
    rw [this]
    have h := List.isRotated_append (l := (W.map p).reverse) (l' := p w :: Y)
    simpa using h
  refine .contract w (W ++ X) (Y ++ (W.map p).reverse) _ _ ?_
  have := cancel_steps p hp (X ++ Y) W rest
  simpa [List.append_assoc] using this

/-- The rows of a host path, each reduced to `C ++ [u, v]`, are linked: the incoming host end `u` of each is the mate of
the outgoing end before it. -/
def PathLinked : α → List (List α × α × α) → Prop
  | _, [] => True
  | h, (_, u, v) :: rs => u = p h ∧ PathLinked v rs

/-- The outgoing host end of a host path. -/
def pathEnd : α → List (List α × α × α) → α
  | h, [] => h
  | _, (_, _, v) :: rs => pathEnd v rs

/-- **A row ending at a host ribbon takes in the rows of a host path** (Lemma 14.23): the row
`P ++ [h] ++ Cs` and the rows
`C ++ [u, v]` of a linked path reduce to `P ++ [v_last] ++ C_k ++ … ++ C_1 ++ Cs`. -/
theorem hostPath_steps : ∀ (rs : List (List α × α × α)) (P Cs : List α) (h : α) (rest : List (List α)),
    PathLinked p h rs →
    LabelSteps p ((P ++ [h] ++ Cs) :: (rs.map (fun r => r.1 ++ [r.2.1, r.2.2]) ++ rest))
      ((P ++ [pathEnd h rs] ++ ((rs.map (·.1)).reverse.flatten ++ Cs)) :: rest)
  | [], P, Cs, h, rest, _ => by simpa [pathEnd] using LabelSteps.refl (p := p) ((P ++ [h] ++ Cs) :: rest)
  | (C, u, v) :: rs, P, Cs, h, rest, hl => by
      obtain ⟨hu, hl'⟩ := hl
      subst hu
      simp only [List.map_cons, List.cons_append]
      refine .rotate _ (h :: (Cs ++ P)) _ _ ?_ ?_
      · have := List.isRotated_append (l := P) (l' := h :: Cs)
        simpa [List.append_assoc] using this
      refine LabelSteps.rotate_second (row' := p h :: (v :: C)) ?_ ?_
      · have := List.isRotated_append (l := C) (l' := [p h, v])
        simpa [List.append_assoc] using this
      refine .contract h (Cs ++ P) (v :: C) _ _ ?_
      refine .rotate _ (P ++ [v] ++ (C ++ Cs)) _ _ ?_ ?_
      · have := List.isRotated_append (l := Cs) (l' := P ++ v :: C)
        simpa [List.append_assoc] using this
      have := hostPath_steps rs P (C ++ Cs) v rest hl'
      simpa [pathEnd, List.append_assoc] using this

/-- **The corner with the fringe leaves of its host path contracts to the boundary row** (Section 14): the corner
`[ℓ, a, h₀]` and the reduced rows of the leaves of the path from `h₀` reduce to `[ℓ, a, b] ++ W`, `b` the end of the
path and `W` the crossings of the leaves, the last leaf first. -/
theorem passOld_steps (l a h₀ : α) (rs : List (List α × α × α)) (rest : List (List α)) (hl : PathLinked p h₀ rs) :
    LabelSteps p ([l, a, h₀] :: (rs.map (fun r => r.1 ++ [r.2.1, r.2.2]) ++ rest))
      (([l, a, pathEnd h₀ rs] ++ (rs.map (·.1)).reverse.flatten) :: rest) := by
  have := hostPath_steps p rs [l, a] [] h₀ rest hl
  simpa using this

/-- **The written filling of the pass contracts to the boundary row** (Section 14): the moved leaves of the path from
`a` (their reduced rows `r₁ :: rs`), the corner `[ḡ, ē, b]` at the end `e` of the path, the unbundling junction
carrying the reversed mates of the crossings `W` of the moved leaves and the bundle `B̄`, the strip `[ℓ, B, g, B']`
and the bundling junction `[B̄', Wb]` reduce to `[ℓ, a, b] ++ Wb`. -/
theorem passNew_steps (hp : ∀ a, p (p a) = a) (l a b g sB sB' v₁ : α) (C₁ Wb : List α)
    (rs : List (List α × α × α)) (rest : List (List α)) (hl : PathLinked p v₁ rs)
    (hW : (rs.map (·.1)).reverse.flatten ++ C₁ ≠ []) :
    LabelSteps p ((C₁ ++ [a, v₁]) :: (rs.map (fun r => r.1 ++ [r.2.1, r.2.2]) ++
      ([p g, p (pathEnd v₁ rs), b] :: ((((rs.map (·.1)).reverse.flatten ++ C₁).map p).reverse ++ [p sB]) ::
        [l, sB, g, sB'] :: (p sB' :: Wb) :: rest)))
      (([l, a, b] ++ Wb) :: rest) := by
  set W := (rs.map (·.1)).reverse.flatten ++ C₁ with hWdef
  set e := pathEnd v₁ rs with he
  refine .rotate _ ([a] ++ [v₁] ++ C₁) _ _ ?_ ?_
  · have := List.isRotated_append (l := C₁) (l' := [a, v₁])
    simpa using this
  refine (hostPath_steps p rs [a] C₁ v₁ _ hl).trans ?_
  rw [← he, ← hWdef]
  refine .rotate _ (e :: (W ++ [a])) _ _ ?_ ?_
  · have := List.isRotated_append (l := [a]) (l' := e :: W)
    simpa using this
  refine LabelSteps.rotate_second (row' := p e :: [b, p g]) ⟨1, rfl⟩ ?_
  refine .contract e (W ++ [a]) [b, p g] _ _ ?_
  obtain ⟨w, W', hw⟩ := List.exists_cons_of_ne_nil hW
  rw [hw]
  have hz := zip_steps p hp w W' [a, b, p g] [p sB] ([l, sB, g, sB'] :: (p sB' :: Wb) :: rest)
  have e : w :: W' ++ [a] ++ [b, p g] = w :: W' ++ [a, b, p g] := by simp
  rw [e]
  refine hz.trans ?_
  refine .rotate _ (p g :: p sB :: [a, b]) _ _ ⟨2, rfl⟩ ?_
  refine LabelSteps.rotate_second (row' := p (p sB) :: p (p g) :: [sB', l]) ?_ ?_
  · rw [hp, hp]; exact ⟨1, rfl⟩
  refine .digon (p g) (p sB) [a, b] [sB', l] _ _ ?_
  refine LabelSteps.rotate_second (row' := p (p sB) :: [sB', l]) ⟨2, by rw [hp]; rfl⟩ ?_
  refine .contract (p sB) [a, b] [sB', l] _ _ ?_
  refine .rotate _ (sB' :: [l, a, b]) _ _ ⟨2, rfl⟩ ?_
  exact .contract sB' [l, a, b] Wb rest _ (.refl _)

end SymPlGH.Source.MapCode
