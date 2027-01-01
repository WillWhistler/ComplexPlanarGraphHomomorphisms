module

public import SymPlGH.Decision.Loops.StepLe
public import SymPlGH.Decision.Loops.Transport

/-!
# Transported arrows (Theorem 44.3)

Theorem 44.3: every `D_c` is identified with `D_(00)` by `w_(c,00)`, and `w` again denotes the transported
bisections, now permutations of one finite set. On a loop graph passing the
checks, every vertex `x` has the vertex `hat x` under the base position `o` with `edge (part x) (hat x) = x`;
the reverse letter `tr x` goes from `x` to `hat x`. The *transport* of a letter `a` from `x` to `y` is the
word `[tr x]⁻¹ a [tr y]` between vertices under `o` (`tl`). The transport of a path is the path conjugated
by `tr` up to at most `|w|` deletions of inverse pairs (`StepLe.transport`). The transported arrow
`α c d p` of the bisection `w_(c,d)` at a vertex `p` under `o` is the transport of the edge of `w_(c,d)` at
`edge d p`; it is trivial when `c = d` and when `d = o`, in two steps each (`α_diag`, `α_base`).
-/

@[expose] public section

set_option autoImplicit false

namespace SymPlGH.Decision.Loops

namespace LoopGraph

variable {g : LoopGraph}

/-- A loop graph passing its checks is structural. -/
theorem Checks.structural (hc : g.Checks) : g.Structural := hc.1
/-- Under the checks, the edge at the part of a vertex returns the vertex. -/
theorem Checks.diag (hc : g.Checks) (x : Fin g.nv) : g.edge (g.part x) x = x := (hc.2.1 x).1
/-- Under the checks, the diagonal step at every vertex is a listed relation. -/
theorem Checks.diag_rel (hc : g.Checks) (x : Fin g.nv) : [(x, g.part x, true)] ∈ g.rels := (hc.2.1 x).2
/-- Under the checks, the inverse of every listed relation is listed. -/
theorem Checks.inv_rel (hc : g.Checks) : ∀ r ∈ g.rels, g.inv r ∈ g.rels := hc.2.2.2.2.2.2.2

variable (hc : g.Checks) (hL : 0 < g.hL) (hR : 0 < g.hR)

/-- The vertex under the base position over a vertex. -/
def hat (x : Fin g.nv) : Fin g.nv := g.preV hc.structural (g.part x) (base hL hR) x rfl

/-- The base vertex `hat x` lies in the base part. -/
theorem part_hat (x : Fin g.nv) : g.part (hat hc hL hR x) = base hL hR := (preV_spec _ _).1

/-- The edge at the part of `x` sends `hat x` back to `x`. -/
theorem edge_hat (x : Fin g.nv) : g.edge (g.part x) (hat hc hL hR x) = x := (preV_spec _ _).2

/-- A vertex in the base part is its own base vertex. -/
theorem hat_of_base {x : Fin g.nv} (hx : g.part x = base hL hR) : hat hc hL hR x = x :=
  preV_unique _ _ hx (hc.diag x)

/-- The base vertex of an edge image of a base vertex `p` is `p`. -/
theorem hat_edge {d : g.Pos} {p : Fin g.nv} (hp : g.part p = base hL hR) :
    hat hc hL hR (g.edge d p) = p :=
  preV_unique _ _ hp (by rw [hc.structural.2.1 d p])

/-- The reverse letter from `x` to `hat x`. -/
def tr (x : Fin g.nv) : g.Letter := (hat hc hL hR x, g.part x, false)

/-- The transport arrow of a vertex starts at it. -/
theorem src_tr (x : Fin g.nv) : g.src (tr hc hL hR x) = x := by
  simp [src, tr, edge_hat]

/-- The transport arrow of a vertex ends at its transported vertex. -/
theorem tgt_tr (x : Fin g.nv) : g.tgt (tr hc hL hR x) = hat hc hL hR x := by
  simp [tgt, tr]

/-- **The transport of a letter**: `[tr x]⁻¹ a [tr y]`. -/
def tl (a : g.Letter) : List g.Letter :=
  [g.inv1 (tr hc hL hR (g.src a)), a, tr hc hL hR (g.tgt a)]

/-- The transport of a word. -/
def tw (w : List g.Letter) : List g.Letter := (w.map (tl hc hL hR)).flatten

/-- The transfer letter is a path from `x` to its base vertex. -/
theorem path_tr (x : Fin g.nv) : g.Path x (hat hc hL hR x) [tr hc hL hR x] := by
  refine ⟨src_tr hc hL hR x, ?_⟩; exact tgt_tr hc hL hR x

/-- The inverse transfer letter is a path from the base vertex of `x` back to `x`. -/
theorem path_tr_inv (x : Fin g.nv) : g.Path (hat hc hL hR x) x [g.inv1 (tr hc hL hR x)] := by
  have := Path.inv (path_tr hc hL hR x)
  simpa [inv] using this

/-- The transport of a letter is a path between the vertices under the base over its ends. -/
theorem path_tl (a : g.Letter) : g.Path (hat hc hL hR (g.src a)) (hat hc hL hR (g.tgt a)) (tl hc hL hR a) := by
  have h := Path.append (Path.append (path_tr_inv hc hL hR (g.src a)) (Path.single (a := a)))
    (path_tr hc hL hR (g.tgt a))
  simpa [tl] using h

/-- Conjugating a path by the transport arrows gives a path between the transported vertices. -/
theorem path_conj {x y : Fin g.nv} {w : List g.Letter} (h : g.Path x y w) :
    g.Path (hat hc hL hR x) (hat hc hL hR y) ([g.inv1 (tr hc hL hR x)] ++ w ++ [tr hc hL hR y]) :=
  Path.append (Path.append (path_tr_inv hc hL hR x) h) (path_tr hc hL hR y)

/-- **Transport of a path**: the path conjugated by `tr` and its transport differ by at most `|w|` steps. -/
theorem StepLe.transport : ∀ (w : List g.Letter) (x y : Fin g.nv), g.Path x y w → w ≠ [] →
    g.StepLe (hat hc hL hR x) (hat hc hL hR y) w.length (tw hc hL hR w)
      ([g.inv1 (tr hc hL hR x)] ++ w ++ [tr hc hL hR y])
  | [], _, _, _, h => absurd rfl h
  | [a], x, y, hp, _ => by
    obtain ⟨h1, h2⟩ := hp
    have h2' : g.tgt a = y := h2
    have e : tw hc hL hR [a] = [g.inv1 (tr hc hL hR x)] ++ [a] ++ [tr hc hL hR y] := by
      simp [tw, tl, h1, h2']
    rw [e]
    exact StepLe.refl (path_conj hc hL hR (show g.Path x y [a] from ⟨h1, h2⟩)) _
  | a :: b :: w, x, y, hp, _ => by
    obtain ⟨h1, h2⟩ := hp
    have ih := StepLe.transport (b :: w) (g.tgt a) y h2 (by simp)
    have e : tw hc hL hR (a :: b :: w) = tl hc hL hR a ++ tw hc hL hR (b :: w) := by simp [tw]
    rw [e]
    have hta := path_tl hc hL hR a
    rw [h1] at hta
    have h3 := ih.context hta (Path.nil _)
    simp only [List.append_nil] at h3
    refine (h3.trans (?_ : g.StepLe _ _ 1 _ _)).mono (by simp)
    have hp := Step.delPair (g := g) [g.inv1 (tr hc hL hR (g.src a)), a] (b :: w ++ [tr hc hL hR y])
      (tr hc hL hR (g.tgt a))
    refine (StepIn.single ?_ ?_ ?_).le
    · simpa [tl, h1, List.append_assoc] using hp
    · have := Path.append hta (path_conj hc hL hR h2)
      simpa [tl, List.append_assoc] using this
    · have := path_conj hc hL hR (show g.Path x y (a :: b :: w) from ⟨h1, h2⟩)
      simpa [List.append_assoc] using this

end LoopGraph

end SymPlGH.Decision.Loops
