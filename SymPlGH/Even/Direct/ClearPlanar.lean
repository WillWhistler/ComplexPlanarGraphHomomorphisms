module

public import SymPlGH.Even.Direct.LabelSteps

/-!
# The clearing of a stem replaces a region by a plane filling of its boundary

See Section 14. On port label rows: the COPY node `[r, o₁, …, oₖ]` with the
moved strip `[r̄, B, c, w]` contracts along the root to the boundary row `[o₁, …, oₖ, B, c, w]`
(`clearOld_steps`); the cleared COPY node `[c, f₁, …, fₖ]` with the chain of strips crossing the other legs in the
reverse of their order at the node (`[oₖ, B, f̄ₖ, w₁]`, `[oₖ₋₁, w̄₁, f̄ₖ₋₁, w₂]`, …) contracts to the same row
(`clearNew_steps`).
-/

@[expose] public section

set_option autoImplicit false

namespace SymPlGH.Source.MapCode

variable {α : Type} [DecidableEq α] (p : α → α)

/-- The rows of a clearing chain entering at the label `yIn`: the strip of `(o, f, w)` reads the leg `o`, the incoming
`Y` ribbon, the new leg `f` and the outgoing `Y` ribbon `w`. -/
def clearStripRows : α → List (α × α × α) → List (List α)
  | _, [] => []
  | yIn, (o, f, w) :: ts => [o, yIn, p f, w] :: clearStripRows (p w) ts

/-- The outgoing `Y` label of a clearing chain. -/
def clearLast : α → List (α × α × α) → α
  | y, [] => y
  | _, (_, _, w) :: ts => clearLast w ts

/-- The steps of the chain after its first strip: the row `Q ++ [B, c] ++ [fⱼ, …, f₁] ++ [y]` takes in the strips one
by one, each adding its leg `o` in front. -/
theorem clearChain_steps (B c : α) : ∀ (ts : List (α × α × α)) (Q : List α) (y : α) (rest : List (List α)),
    LabelSteps p ((Q ++ B :: c :: ((ts.map (·.2.1)).reverse ++ [y])) :: (clearStripRows p (p y) ts ++ rest))
      (((ts.map (·.1)).reverse ++ Q ++ [B, c, clearLast y ts]) :: rest)
  | [], Q, y, rest => by
      simp only [List.map_nil, List.reverse_nil, List.nil_append, clearStripRows, clearLast]
      exact .refl _
  | (o, f, w) :: ts, Q, y, rest => by
      set G := (ts.map (·.2.1)).reverse with hG
      set A := Q ++ B :: c :: G with hA
      have row₀ : Q ++ B :: c :: ((((o, f, w) :: ts).map (·.2.1)).reverse ++ [y]) = (A ++ [f]) ++ [y] := by
        simp [hA, hG, List.append_assoc]
      rw [row₀]
      simp only [clearStripRows]
      refine .rotate _ (y :: (A ++ [f])) _ _ (List.isRotated_concat _ _) ?_
      refine LabelSteps.rotate_second (row' := p y :: [p f, w, o]) ⟨1, rfl⟩ ?_
      refine .contract y (A ++ [f]) [p f, w, o] _ _ ?_
      refine .rotate _ (f :: p f :: ([w, o] ++ A)) _ _ ?_ ?_
      · have : A ++ [f] ++ [p f, w, o] = A ++ (f :: p f :: [w, o]) := by simp
        rw [this]
        exact List.isRotated_append
      refine .loop f ([w, o] ++ A) _ _ ?_
      refine .rotate _ ((o :: Q) ++ B :: c :: ((ts.map (·.2.1)).reverse ++ [w])) _ _ ?_ ?_
      · have : (o :: Q) ++ B :: c :: ((ts.map (·.2.1)).reverse ++ [w]) = (o :: A) ++ [w] := by
          simp [hA, hG, List.append_assoc]
        rw [this]
        exact (List.isRotated_concat _ _).symm
      have := clearChain_steps B c ts (o :: Q) w rest
      simpa [clearLast, List.append_assoc] using this

/-- **The cleared COPY node and its chain contract to the boundary row** (Section 14): the COPY node `c :: [fₖ, …, f₁]`
read in the order of the old legs, and the strips of `ts` (`ts` in the order the chain meets them). -/
theorem clearNew_steps (B c : α) (t : α × α × α) (ts : List (α × α × α)) (rest : List (List α)) :
    LabelSteps p ((c :: ((t :: ts).map (·.2.1)).reverse) :: (clearStripRows p B (t :: ts) ++ rest))
      ((((t :: ts).map (·.1)).reverse ++ [B, c, clearLast B (t :: ts)]) :: rest) := by
  obtain ⟨o, f, w⟩ := t
  set G := (ts.map (·.2.1)).reverse with hG
  have row₀ : c :: (((o, f, w) :: ts).map (·.2.1)).reverse = (c :: G) ++ [f] := by simp [hG]
  rw [row₀]
  simp only [clearStripRows]
  refine .rotate _ (f :: (c :: G)) _ _ (List.isRotated_concat _ _) ?_
  refine LabelSteps.rotate_second (row' := p f :: [w, o, B]) ⟨2, rfl⟩ ?_
  refine .contract f (c :: G) [w, o, B] _ _ ?_
  refine .rotate _ ([o] ++ B :: c :: (G ++ [w])) _ _ ?_ ?_
  · have : c :: G ++ [w, o, B] = (c :: (G ++ [w])) ++ [o, B] := by simp
    rw [this]
    simpa using (List.isRotated_append (l := c :: (G ++ [w])) (l' := [o, B]))
  have := clearChain_steps p B c ts [o] w rest
  simpa [clearLast, List.append_assoc] using this

/-- **The two COPY nodes and corners of a fusion contract to the boundary row** (Section 14): the COPY nodes
`[ℓx, Ox]`, `[ℓx', Ox']` and the corners `[ℓ̄x, c, b]`, `[ℓ̄x', b̄, h']` contract along `ℓx`, `ℓx'` and `b`. -/
theorem fuseOld_steps (lx lx' cin bx hx' : α) (Ox Ox' : List α) (rest : List (List α)) :
    LabelSteps p ((lx :: Ox) :: [p lx, cin, bx] :: (lx' :: Ox') :: [p lx', p bx, hx'] :: rest)
      ((Ox' ++ Ox ++ [cin, hx']) :: rest) := by
  refine .contract lx Ox [cin, bx] _ _ ?_
  refine .perm _ ((lx' :: Ox') :: [p lx', p bx, hx'] :: (Ox ++ [cin, bx]) :: rest) _ ?_ ?_
  · exact (List.Perm.swap _ _ _).trans (List.Perm.cons _ (List.Perm.swap _ _ _))
  refine .contract lx' Ox' [p bx, hx'] _ _ ?_
  refine .perm _ ((Ox ++ [cin, bx]) :: (Ox' ++ [p bx, hx']) :: rest) _ (List.Perm.swap _ _ _) ?_
  refine .rotate _ (bx :: (Ox ++ [cin])) _ _ ?_ ?_
  · have : Ox ++ [cin, bx] = (Ox ++ [cin]) ++ [bx] := by simp
    rw [this]; exact List.isRotated_concat _ _
  refine LabelSteps.rotate_second (row' := p bx :: (hx' :: Ox')) ?_ ?_
  · have : Ox' ++ [p bx, hx'] = Ox' ++ (p bx :: [hx']) := rfl
    rw [this]
    simpa using (List.isRotated_append (l := Ox') (l' := [p bx, hx']))
  refine .contract bx (Ox ++ [cin]) (hx' :: Ox') _ _ ?_
  refine .rotate _ (Ox' ++ Ox ++ [cin, hx']) _ _ ?_ (.refl _)
  have : Ox ++ [cin] ++ hx' :: Ox' = (Ox ++ [cin, hx']) ++ Ox' := by simp
  rw [this]
  simpa using (List.isRotated_append (l := Ox ++ [cin, hx']) (l' := Ox'))

/-- **The fused COPY node and corner contract to the boundary row** (Section 14): the fused COPY node `[ℓ, Ox' ++ Ox]`
and the corner `[ℓ̄, c, h']`. -/
theorem fuseNew_steps (l cin hx' : α) (Ox Ox' : List α) (rest : List (List α)) :
    LabelSteps p ((l :: (Ox' ++ Ox)) :: [p l, cin, hx'] :: rest) ((Ox' ++ Ox ++ [cin, hx']) :: rest) :=
  .contract l (Ox' ++ Ox) [cin, hx'] rest _ (.refl _)

/-- **The cleared row takes in the two junctions** (Section 14): the row `Os ++ [B, c, B']` with the
unbundling junction `P ++ [B̄]` and the bundling junction `[B̄', X]` reduces to `Os ++ P ++ [c] ++ X`. -/
theorem clearJoin_steps (Os P X : List α) (sB c sB' : α) (rest : List (List α)) :
    LabelSteps p ((Os ++ [sB, c, sB']) :: (P ++ [p sB]) :: (p sB' :: X) :: rest) ((Os ++ P ++ [c] ++ X) :: rest) := by
  refine .rotate _ (sB :: ([c, sB'] ++ Os)) _ _ ?_ ?_
  · have := List.isRotated_append (l := Os) (l' := [sB, c, sB'])
    simpa using this
  refine LabelSteps.rotate_second (row' := p sB :: P) (by simpa using List.isRotated_concat (p sB) P) ?_
  refine .contract sB ([c, sB'] ++ Os) P _ _ ?_
  refine .rotate _ (sB' :: (Os ++ P ++ [c])) _ _ ?_ ?_
  · have := List.isRotated_append (l := [c]) (l' := sB' :: (Os ++ P))
    simpa [List.append_assoc] using this
  have := LabelSteps.contract (p := p) sB' (Os ++ P ++ [c]) X rest _ (.refl _)
  simpa [List.append_assoc] using this

omit [DecidableEq α] in
/-- The last output of a nonempty chain does not depend on the default. -/
theorem clearLast_irrel : ∀ (y y' : α) (ts : List (α × α × α)), ts ≠ [] → clearLast y ts = clearLast y' ts
  | _, _, [], h => absurd rfl h
  | _, _, (_, _, _) :: _, _ => rfl

/-- The labels of a clearing chain: the legs, the incoming label, the mates of the new legs, the outgoing labels and
the mates of all but the last. -/
theorem clearStripRows_count (z : α) : ∀ (y : α) (ts : List (α × α × α)),
    ((clearStripRows p y ts).flatten.count z + (if ts = [] then 0 else (p (clearLast y ts) :: []).count z)) =
      (ts.map (·.1)).count z + (y :: []).count z * (if ts = [] then 0 else 1) +
        (ts.map (fun t => p t.2.1)).count z + (ts.map (·.2.2)).count z + (ts.map (fun t => p t.2.2)).count z
  | _, [] => by simp [clearStripRows]
  | y, (o, f, w) :: ts => by
      have ih := clearStripRows_count z (p w) ts
      by_cases h : ts = []
      · subst h
        simp [clearStripRows, clearLast, List.count_cons]
        omega
      · rw [clearLast_irrel (p w) w ts h] at ih
        simp only [clearStripRows, clearLast, List.flatten_cons, List.count_append, List.map_cons, List.count_cons,
          List.count_nil, h, ↓reduceIte, reduceCtorEq] at ih ⊢
        omega

end SymPlGH.Source.MapCode
