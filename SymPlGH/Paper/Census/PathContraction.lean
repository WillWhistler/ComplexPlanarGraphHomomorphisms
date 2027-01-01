module

public import SymPlGH.Statement.PlaneGraphUnsubdivide

/-!
# Contracting disjoint paths of a plane multigraph

Section 50.4. Let `G` have a plane drawing, and suppose every edge occurrence `f` of a multigraph
`H` is given by a path of `G` between the images of its two ends, the paths sharing no edge
occurrence and no inner vertex, and no inner vertex being the image of a vertex of `H`. Then `H`
has a plane drawing: draw each edge occurrence of `H` along its path. This is the step from a
subdivision of `H` inside `G` to `H`.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement unitInterval
open PlanarCounting.Statement.PlaneDrawing (half half_inside halfParameter halfParameter_inside
  halfParameter_injective halfParameter_false_one inside_half_or_midpoint)

/-! ### Concatenating a sequence of paths -/

/-- The concatenation of the paths `c 0, …, c n`. -/
def chainPath : (n : ℕ) → (pts : ℕ → Plane) → (c : ∀ j, Path (pts j) (pts (j + 1))) →
    Path (pts 0) (pts (n + 1))
  | 0, _, c => c 0
  | n + 1, pts, c => (c 0).trans (chainPath n (fun j => pts (j + 1)) (fun j => c (j + 1)))

theorem trans_halfParameter_false {x y z : Plane} (p : Path x y) (q : Path y z) (t : I) :
    (p.trans q) (halfParameter false t) = p t := by
  have ht : ((halfParameter false t : I) : ℝ) ≤ 1 / 2 := by
    change (t : ℝ) / 2 ≤ 1 / 2
    linarith [t.2.2]
  rw [Path.trans_apply, dite_eq_left ht]
  apply congrArg p
  apply Subtype.ext
  dsimp [halfParameter]
  ring

theorem trans_halfParameter_true {x y z : Plane} (p : Path x y) (q : Path y z) (t : I) :
    (p.trans q) (halfParameter true t) = q t := by
  by_cases ht0 : t = 0
  · subst t
    rw [PlanarCounting.Statement.PlaneDrawing.halfParameter_true_zero, Path.trans_apply]
    norm_num [PlaneDrawing.half]
  · have htpos : (0 : ℝ) < t :=
      lt_of_le_of_ne t.2.1 (fun h => ht0 (Subtype.ext h.symm))
    have ht : ¬ (((halfParameter true t : I) : ℝ) ≤ 1 / 2) := by
      change ¬ ((1 + (t : ℝ)) / 2 ≤ 1 / 2)
      linarith
    rw [Path.trans_apply, dite_eq_right ht]
    apply congrArg q
    apply Subtype.ext
    dsimp [halfParameter]
    ring

theorem trans_half {x y z : Plane} (p : Path x y) (q : Path y z) :
    (p.trans q) PlaneDrawing.half = y := by
  rw [← halfParameter_false_one, trans_halfParameter_false, Path.target]

/-- An inner point of the concatenation is an inner point of one of the paths or one of the
junctions `pts 1, …, pts n`. -/
theorem chainPath_inside (n : ℕ) (pts : ℕ → Plane) (c : ∀ j, Path (pts j) (pts (j + 1)))
    (t : I) (ht : Inside t) :
    (∃ j ≤ n, ∃ s, Inside s ∧ chainPath n pts c t = c j s) ∨
      (∃ i, 1 ≤ i ∧ i ≤ n ∧ chainPath n pts c t = pts i) := by
  induction n generalizing pts t with
  | zero => exact Or.inl ⟨0, le_rfl, t, ht, rfl⟩
  | succ n ih =>
    rcases inside_half_or_midpoint t ht with rfl | ⟨b, s, hs, rfl⟩
    · exact Or.inr ⟨1, le_rfl, by omega, trans_half _ _⟩
    · cases b
      · exact Or.inl ⟨0, by omega, s, hs, trans_halfParameter_false _ _ s⟩
      · have hv : chainPath (n + 1) pts c (halfParameter true s) =
            chainPath n (fun j => pts (j + 1)) (fun j => c (j + 1)) s :=
          trans_halfParameter_true _ _ s
        rw [hv]
        rcases ih (fun j => pts (j + 1)) (fun j => c (j + 1)) s hs with
          ⟨j, hj, u, hu, h⟩ | ⟨i, hi1, hin, h⟩
        · exact Or.inl ⟨j + 1, by omega, u, hu, h⟩
        · exact Or.inr ⟨i + 1, by omega, by omega, h⟩

/-- The concatenation is injective on inner points when the inner points of the paths and the
junctions are all distinct. -/
theorem chainPath_injective (n : ℕ) (pts : ℕ → Plane) (c : ∀ j, Path (pts j) (pts (j + 1)))
    (hc : ∀ j ≤ n, ∀ j' ≤ n, ∀ s s', Inside s → Inside s' → c j s = c j' s' → j = j' ∧ s = s')
    (hcp : ∀ j ≤ n, ∀ i, 1 ≤ i → i ≤ n → ∀ s, Inside s → c j s ≠ pts i)
    (hp : ∀ i i', 1 ≤ i → i ≤ n → 1 ≤ i' → i' ≤ n → pts i = pts i' → i = i')
    (t t' : I) (ht : Inside t) (ht' : Inside t') (h : chainPath n pts c t = chainPath n pts c t') :
    t = t' := by
  induction n generalizing pts t t' with
  | zero => exact (hc 0 le_rfl 0 le_rfl t t' ht ht' h).2
  | succ n ih =>
    -- the value at a parameter of the second half
    have hB : ∀ s, Inside s → ∀ x, chainPath n (fun j => pts (j + 1)) (fun j => c (j + 1)) s = x →
        (∃ j ≤ n, ∃ u, Inside u ∧ x = c (j + 1) u) ∨ (∃ i, 2 ≤ i ∧ i ≤ n + 1 ∧ x = pts i) := by
      intro s hs x hx
      rcases chainPath_inside n _ _ s hs with ⟨j, hj, u, hu, h⟩ | ⟨i, hi1, hin, h⟩
      · exact Or.inl ⟨j, hj, u, hu, hx ▸ h⟩
      · exact Or.inr ⟨i + 1, by omega, by omega, hx ▸ h⟩
    -- the first piece meets neither the junction `pts 1` nor the second half
    have hAB : ∀ s s', Inside s → Inside s' →
        c 0 s ≠ chainPath n (fun j => pts (j + 1)) (fun j => c (j + 1)) s' := by
      intro s s' hs hs' he
      rcases hB s' hs' _ rfl with ⟨j, hj, u, hu, hx⟩ | ⟨i, hi2, hin, hx⟩
      · have := (hc 0 (by omega) (j + 1) (by omega) s u hs hu (he.trans hx)).1
        omega
      · exact hcp 0 (by omega) i (by omega) hin s hs (he.trans hx)
    have hMB : ∀ s', Inside s' →
        pts 1 ≠ chainPath n (fun j => pts (j + 1)) (fun j => c (j + 1)) s' := by
      intro s' hs' he
      rcases hB s' hs' _ rfl with ⟨j, hj, u, hu, hx⟩ | ⟨i, hi2, hin, hx⟩
      · exact hcp (j + 1) (by omega) 1 le_rfl (by omega) u hu (he.trans hx).symm
      · have := hp 1 i le_rfl (by omega) (by omega) hin (he.trans hx)
        omega
    have hAM : ∀ s, Inside s → c 0 s ≠ pts 1 := fun s hs =>
      hcp 0 (by omega) 1 le_rfl (by omega) s hs
    change ((c 0).trans _) t = ((c 0).trans _) t' at h
    rcases inside_half_or_midpoint t ht with rfl | ⟨b, s, hs, rfl⟩ <;>
      rcases inside_half_or_midpoint t' ht' with rfl | ⟨b', s', hs', rfl⟩
    · rfl
    · rw [trans_half] at h
      cases b'
      · rw [trans_halfParameter_false] at h
        exact absurd h.symm (hAM s' hs')
      · rw [trans_halfParameter_true] at h
        exact absurd h (hMB s' hs')
    · rw [trans_half] at h
      cases b
      · rw [trans_halfParameter_false] at h
        exact absurd h (hAM s hs)
      · rw [trans_halfParameter_true] at h
        exact absurd h.symm (hMB s hs)
    · cases b <;> cases b'
      · rw [trans_halfParameter_false, trans_halfParameter_false] at h
        rw [(hc 0 (by omega) 0 (by omega) s s' hs hs' h).2]
      · rw [trans_halfParameter_false, trans_halfParameter_true] at h
        exact absurd h (hAB s s' hs hs')
      · rw [trans_halfParameter_true, trans_halfParameter_false] at h
        exact absurd h.symm (hAB s' s hs' hs)
      · rw [trans_halfParameter_true, trans_halfParameter_true] at h
        have := ih (fun j => pts (j + 1)) (fun j => c (j + 1))
          (fun j hj j' hj' s s' hs hs' h => by
            have := hc (j + 1) (by omega) (j' + 1) (by omega) s s' hs hs' h
            exact ⟨by omega, this.2⟩)
          (fun j hj i hi1 hin s hs => hcp (j + 1) (by omega) (i + 1) (by omega) (by omega) s hs)
          (fun i i' hi1 hin hi1' hin' h => by
            have := hp (i + 1) (i' + 1) (by omega) (by omega) (by omega) (by omega) h
            omega)
          s s' hs hs' h
        rw [this]

/-! ### Edge occurrences as paths between given vertices -/

section EdgePath

variable {V E : Type} {G : MultiGraph V E}

open Classical in
/-- The curve of `e` as a path from the point of `u` to the point of `v`, read backwards when `e`
runs from `v` to `u` (any path when `e` joins neither way). -/
def edgePath (d : PlaneDrawing G) (e : E) (u v : V) : Path (d.point u) (d.point v) :=
  if h : G.src e = u ∧ G.dst e = v then
    { toContinuousMap := d.curve e
      source' := (d.curve_zero e).trans (congrArg d.point h.1)
      target' := (d.curve_one e).trans (congrArg d.point h.2) }
  else if h' : G.src e = v ∧ G.dst e = u then
    Path.symm
      { toContinuousMap := d.curve e
        source' := (d.curve_zero e).trans (congrArg d.point h'.1)
        target' := (d.curve_one e).trans (congrArg d.point h'.2) }
  else Path.symm (PathConnectedSpace.somePath _ _)

theorem inside_symm {s : I} (hs : Inside s) : Inside (σ s) := by
  rcases hs with ⟨h0, h1⟩
  constructor <;> simp only [unitInterval.coe_symm_eq] <;> linarith

/-- An inner point of the path of `e` is an inner point of the curve of `e`, at a parameter
determined by the point. -/
theorem edgePath_apply (d : PlaneDrawing G) {e : E} {u v : V}
    (huv : (G.src e = u ∧ G.dst e = v) ∨ (G.src e = v ∧ G.dst e = u)) :
    ∃ τ : I → I, Function.Injective τ ∧ (∀ s, Inside s → Inside (τ s)) ∧
      ∀ s, edgePath d e u v s = d.curve e (τ s) := by
  by_cases h : G.src e = u ∧ G.dst e = v
  · refine ⟨id, Function.injective_id, fun s hs => hs, fun s => ?_⟩
    rw [edgePath, dite_eq_left_of_eq_true (eq_true h)]
    rfl
  · have h' : G.src e = v ∧ G.dst e = u := huv.resolve_left h
    refine ⟨σ, unitInterval.symm_bijective.injective, fun s hs => inside_symm hs, fun s => ?_⟩
    rw [edgePath, dite_eq_right_of_eq_false (eq_false h), dite_eq_left_of_eq_true (eq_true h'), Path.symm_apply]
    rfl

theorem edgePath_injective (d : PlaneDrawing G) {e : E} {u v : V}
    (huv : (G.src e = u ∧ G.dst e = v) ∨ (G.src e = v ∧ G.dst e = u)) {s s' : I}
    (hs : Inside s) (hs' : Inside s') (h : edgePath d e u v s = edgePath d e u v s') : s = s' := by
  obtain ⟨τ, hτi, hτ, hτc⟩ := edgePath_apply d huv
  rw [hτc, hτc] at h
  exact hτi (d.interior_injective _ _ _ _ (hτ s hs) (hτ s' hs') h).2

end EdgePath

/-! ### The contraction -/

/-- **Contracting paths.** If each edge occurrence `f` of `H` is drawn along a path of `G` with
vertices `vs f 0, …, vs f (len f + 1)` and edge occurrences `es f 0, …, es f (len f)` between
the images of its ends, the paths sharing no edge occurrence and no inner vertex and no inner
vertex being the image of a vertex of `H`, then a plane drawing of `G` gives one of `H`. -/
theorem isPlane_of_pathSystem {V E W F : Type} {G : MultiGraph V E} (hG : G.IsPlane)
    (H : MultiGraph W F) (φ : W → V) (hφ : Function.Injective φ) (len : F → ℕ)
    (vs : F → ℕ → V) (es : F → ℕ → E)
    (hsrc : ∀ f, vs f 0 = φ (H.src f)) (hdst : ∀ f, vs f (len f + 1) = φ (H.dst f))
    (hedge : ∀ f, ∀ j ≤ len f,
      (G.src (es f j) = vs f j ∧ G.dst (es f j) = vs f (j + 1)) ∨
        (G.src (es f j) = vs f (j + 1) ∧ G.dst (es f j) = vs f j))
    (hes : ∀ f f' j j', j ≤ len f → j' ≤ len f' → es f j = es f' j' → f = f' ∧ j = j')
    (hvs : ∀ f f' i i', 1 ≤ i → i ≤ len f → 1 ≤ i' → i' ≤ len f' → vs f i = vs f' i' →
      f = f' ∧ i = i')
    (hbr : ∀ f i, 1 ≤ i → i ≤ len f → ∀ w, vs f i ≠ φ w) :
    H.IsPlane := by
  obtain ⟨d⟩ := hG
  let c : ∀ f j, Path (d.point (vs f j)) (d.point (vs f (j + 1))) := fun f j =>
    edgePath d (es f j) (vs f j) (vs f (j + 1))
  let γ : ∀ f, Path (d.point (vs f 0)) (d.point (vs f (len f + 1))) := fun f =>
    chainPath (len f) (fun j => d.point (vs f j)) (c f)
  -- inner points of the pieces are inner points of edge curves
  have hc : ∀ f, ∀ j ≤ len f, ∃ τ : I → I, Function.Injective τ ∧ (∀ s, Inside s → Inside (τ s)) ∧
      ∀ s, c f j s = d.curve (es f j) (τ s) := fun f j hj => edgePath_apply d (hedge f j hj)
  -- the location of an inner point of `γ f`
  have hloc : ∀ f t, Inside t →
      (∃ j ≤ len f, ∃ s, Inside s ∧ γ f t = d.curve (es f j) s) ∨
        (∃ i, 1 ≤ i ∧ i ≤ len f ∧ γ f t = d.point (vs f i)) := by
    intro f t ht
    rcases chainPath_inside (len f) _ (c f) t ht with ⟨j, hj, s, hs, h⟩ | h
    · obtain ⟨τ, -, hτ, hτc⟩ := hc f j hj
      exact Or.inl ⟨j, hj, τ s, hτ s hs, h.trans (hτc s)⟩
    · exact Or.inr h
  refine ⟨{
    point := fun w => d.point (φ w)
    point_injective := d.point_injective.comp hφ
    curve := fun f => (γ f).toContinuousMap
    curve_zero := fun f => by
      change γ f 0 = _
      rw [Path.source, hsrc]
    curve_one := fun f => by
      change γ f 1 = _
      rw [Path.target, hdst]
    interior_injective := ?_
    interior_avoids := ?_ }⟩
  · intro f f' s t hs ht h
    change γ f s = γ f' t at h
    by_cases hff : f = f'
    · subst hff
      refine ⟨rfl, chainPath_injective (len f) _ (c f) ?_ ?_ ?_ s t hs ht h⟩
      · intro j hj j' hj' u u' hu hu' hcu
        obtain ⟨τ, hτi, hτ, hτc⟩ := hc f j hj
        obtain ⟨τ', hτi', hτ', hτc'⟩ := hc f j' hj'
        rw [hτc, hτc'] at hcu
        obtain ⟨he, hpar⟩ := d.interior_injective _ _ _ _ (hτ u hu) (hτ' u' hu') hcu
        obtain ⟨-, hjj⟩ := hes f f j j' hj hj' he
        subst hjj
        rw [← hτc, ← hτc'] at hcu
        exact ⟨rfl, edgePath_injective d (hedge f j hj) hu hu' hcu⟩
      · intro j hj i hi1 hin u hu hcu
        obtain ⟨τ, -, hτ, hτc⟩ := hc f j hj
        rw [hτc] at hcu
        exact d.interior_avoids _ _ (hτ u hu) _ hcu
      · intro i i' hi1 hin hi1' hin' hpi
        exact (hvs f f i i' hi1 hin hi1' hin' (d.point_injective hpi)).2
    · exfalso
      rcases hloc f s hs with ⟨j, hj, u, hu, hu'⟩ | ⟨i, hi1, hin, hi⟩ <;>
        rcases hloc f' t ht with ⟨j', hj', u', hv, hv'⟩ | ⟨i', hi1', hin', hi'⟩
      · rw [hu', hv'] at h
        exact hff (hes f f' j j' hj hj' (d.interior_injective _ _ _ _ hu hv h).1).1
      · rw [hu', hi'] at h
        exact d.interior_avoids _ _ hu _ h
      · rw [hi, hv'] at h
        exact d.interior_avoids _ _ hv _ h.symm
      · rw [hi, hi'] at h
        exact hff (hvs f f' i i' hi1 hin hi1' hin' (d.point_injective h)).1
  · intro f t ht w h
    change γ f t = d.point (φ w) at h
    rcases hloc f t ht with ⟨j, hj, u, hu, hu'⟩ | ⟨i, hi1, hin, hi⟩
    · exact d.interior_avoids _ _ hu _ (hu'.symm.trans h)
    · exact hbr f i hi1 hin w (d.point_injective (hi.symm.trans h))

end SymPlGH.Paper.Census
