module

public import SymPlGH.Problem.Projecting.ProjectingSpiderOrderedOpenValue
public import SymPlGH.Problem.Ordered.OrderedRootedAttachment
public import SymPlGH.FiniteType.SortedConnect
public import SymPlGH.Util.SharedFacts

/-!
# A sorted two-mark table as a bipartite incidence

See Section 16. A sorted
graph with two row marks whose sorts alternate along every edge is an
incidence between the left vertices (the marks and the private vertices of
sort `0`) and the right vertices (sort `1`); its typed value is the plain
incidence sum (`typed_eq_incidenceSum`). Its ordered boundary drawing,
with the edges reversed that start on the right, is an ordered port
drawing of the incidence's host graph with the right vertices above the
axis (`exists_incidencePortDrawing`). This is the input of the
spider `Incidence.exists_ordered_chainDrawing_withExactValue`.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Evaluation.Parity

open PlanarHom PlanarHom.MultiGraph SymPlGH SymPlGH.ProjectingSpider SymPlGH.FiniteType unitInterval
open scoped BigOperators Classical

variable {V E : Type}

/-- The sort of every vertex: the marks are row vertices. -/
def markSort (sort : V → Fin 2) : Fin 2 ⊕ V → Fin 2 := Sum.elim (fun _ => 0) sort

/-- The left vertices: the two marks and the private vertices of sort `0`. -/
abbrev LeftV (sort : V → Fin 2) := Fin 2 ⊕ {v // sort v = 0}

/-- The right vertices: the private vertices of sort `1`. -/
abbrev RightV (sort : V → Fin 2) := {v // sort v = 1}

/-- Every element of `Fin 2` is `0` or `1`. -/
alias fin2_cases := SymPlGH.Shared.fin2_cases

/-- The left vertex named by a vertex of sort `0`. -/
def asLeft (sort : V → Fin 2) : (u : Fin 2 ⊕ V) → markSort sort u = 0 → LeftV sort
  | .inl i, _ => .inl i
  | .inr v, h => .inr ⟨v, h⟩

/-- The right vertex named by a vertex of sort `1`. -/
def asRight (sort : V → Fin 2) : (u : Fin 2 ⊕ V) → markSort sort u = 1 → RightV sort
  | .inl _, h => absurd h (by simp [markSort])
  | .inr v, h => ⟨v, h⟩

variable (G : MultiGraph (Fin 2 ⊕ V) E) (sort : V → Fin 2)
  (proper : ∀ e, markSort sort (G.src e) ≠ markSort sort (G.dst e))

/-- Reverse exactly the edges that start on the right. -/
def flipRight (e : E) : Bool := decide (markSort sort (G.src e) = 1)

include proper in
/-- After reversing the right-to-left edges, every edge starts on the left shore. -/
theorem reversed_src_left (e : E) :
    markSort sort ((G.reverseWhere (flipRight G sort)).src e) = 0 := by
  simp only [MultiGraph.reverseWhere, flipRight]
  rcases fin2_cases (markSort sort (G.src e)) with h | h
  · simp [h]
  · have := proper e
    rw [h] at this
    rcases fin2_cases (markSort sort (G.dst e)) with h' | h'
    · simp [h, h']
    · exact absurd h'.symm this

include proper in
/-- After reversing the right-to-left edges, every edge ends on the right shore. -/
theorem reversed_dst_right (e : E) :
    markSort sort ((G.reverseWhere (flipRight G sort)).dst e) = 1 := by
  simp only [MultiGraph.reverseWhere, flipRight]
  rcases fin2_cases (markSort sort (G.src e)) with h | h
  · have := proper e
    rw [h] at this
    rcases fin2_cases (markSort sort (G.dst e)) with h' | h'
    · exact absurd h'.symm this
    · simp [h, h']
  · simp [h]

/-- **The incidence of a properly sorted graph.** -/
def sortedIncidence : Incidence (LeftV sort) (RightV sort) E where
  left e := asLeft sort _ (reversed_src_left G sort proper e)
  right e := asRight sort _ (reversed_dst_right G sort proper e)

/-- Vertices split into left and right. -/
def splitVertex : Fin 2 ⊕ V ≃ LeftV sort ⊕ RightV sort where
  toFun u := if h : markSort sort u = 0 then .inl (asLeft sort u h)
    else .inr (asRight sort u ((fin2_cases _).resolve_left h))
  invFun w := match w with
    | .inl (.inl i) => .inl i
    | .inl (.inr v) => .inr v.val
    | .inr v => .inr v.val
  left_inv u := by
    rcases u with i | v
    · simp [markSort, asLeft]
    · by_cases h : sort v = 0
      · simp [markSort, asLeft, h]
      · simp [markSort, asRight, h]
  right_inv w := by
    rcases w with (i | ⟨v, hv⟩) | ⟨v, hv⟩
    · simp [markSort, asLeft]
    · simp [markSort, asLeft, hv]
    · have : sort v ≠ 0 := by rw [hv]; decide
      simp [markSort, asRight, this]

/-- Vertices of sort `0` go to the left shore. -/
theorem splitVertex_left (u : Fin 2 ⊕ V) (h : markSort sort u = 0) :
    splitVertex sort u = .inl (asLeft sort u h) := by
  simp [splitVertex, h]

/-- Vertices of sort `1` go to the right shore. -/
theorem splitVertex_right (u : Fin 2 ⊕ V) (h : markSort sort u = 1) :
    splitVertex sort u = .inr (asRight sort u h) := by
  have h' : markSort sort u ≠ 0 := by rw [h]; decide
  simp [splitVertex, h']

/-- The reversed graph is the host graph of the incidence. -/
def hostEquiv : IncidenceEquiv (G.reverseWhere (flipRight G sort))
    (sortedIncidence G sort proper).ordinaryHostGraph where
  vertex := splitVertex sort
  edge := Equiv.refl E
  src_eq e := (splitVertex_left sort _ (reversed_src_left G sort proper e)).symm
  dst_eq e := (splitVertex_right sort _ (reversed_dst_right G sort proper e)).symm

/-- The parameter of a curve, reversed or not. -/
def flipParameter (b : Bool) : C(I, I) :=
  if b then ⟨unitInterval.symm, unitInterval.continuous_symm⟩ else ContinuousMap.id I

/-- Flipping a parameter keeps it inside. -/
theorem flipParameter_inside (b : Bool) (t : I) (ht : Inside t) : Inside (flipParameter b t) := by
  cases b
  · simpa [flipParameter] using ht
  · simpa [flipParameter] using (inside_symm_iff t).2 ht

/-- Flipping parameters is injective. -/
theorem flipParameter_injective (b : Bool) : Function.Injective (flipParameter b) := by
  cases b
  · intro x y h
    simpa [flipParameter] using h
  · simpa [flipParameter] using unitInterval.symm_bijective.injective

/-- A plane drawing with a chosen set of curves reversed. -/
def flippedDrawing {G : MultiGraph (Fin 2 ⊕ V) E} (D : PlaneDrawing G) (flip : E → Bool) :
    PlaneDrawing (G.reverseWhere flip) where
  point := D.point
  point_injective := D.point_injective
  curve e := (D.curve e).comp (flipParameter (flip e))
  curve_zero e := by
    cases h : flip e
    · simpa [MultiGraph.reverseWhere, flipParameter, h] using D.curve_zero e
    · simpa [MultiGraph.reverseWhere, flipParameter, h] using D.curve_one e
  curve_one e := by
    cases h : flip e
    · simpa [MultiGraph.reverseWhere, flipParameter, h] using D.curve_one e
    · simpa [MultiGraph.reverseWhere, flipParameter, h] using D.curve_zero e
  interior_injective e f s t hs ht heq := by
    obtain ⟨hef, hst⟩ := D.interior_injective e f _ _ (flipParameter_inside (flip e) s hs)
      (flipParameter_inside (flip f) t ht) heq
    subst f
    exact ⟨rfl, flipParameter_injective (flip e) hst⟩
  interior_avoids e t ht v h :=
    D.interior_avoids e _ (flipParameter_inside (flip e) t ht) v h

/-- The two marks as left ports. -/
def markPorts : Fin 2 ↪ LeftV sort := ⟨Sum.inl, Sum.inl_injective⟩

/-- **The ordered port drawing of the incidence**, with every right
vertex strictly above the axis. -/
theorem exists_incidencePortDrawing (D : OrderedBoundaryDrawing G) :
    ∃ out : OrderedPortDrawing (sortedIncidence G sort proper).ordinaryHostGraph
        ((markPorts sort).trans ⟨Sum.inl, Sum.inl_injective⟩),
      ∀ r : RightV sort, 0 < (out.drawing.point (.inr r)).2 := by
  let draw := (flippedDrawing D.drawing (flipRight G sort)).transport (hostEquiv G sort proper)
  have hpoint (w : LeftV sort ⊕ RightV sort) :
      draw.point w = D.drawing.point ((splitVertex sort).symm w) := rfl
  refine ⟨⟨draw, ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro w
    rw [hpoint]
    rcases (splitVertex sort).symm w with i | v
    · rw [D.boundaryAxis i]
    · exact (D.privateVertices v).le
  · intro e t ht
    exact D.privateCurves e _ (flipParameter_inside _ t ht)
  · intro i
    exact D.boundaryAxis i
  · exact D.boundaryOrder
  · intro r
    exact D.privateVertices r.val

/-- The left shore vertex is invariant under equality. -/
theorem asLeft_congr {u u' : Fin 2 ⊕ V} (hu : u = u') (h : markSort sort u = 0)
    (h' : markSort sort u' = 0) : asLeft sort u h = asLeft sort u' h' := by
  subst hu; rfl

/-- The right shore vertex is invariant under equality. -/
theorem asRight_congr {u u' : Fin 2 ⊕ V} (hu : u = u') (h : markSort sort u = 1)
    (h' : markSort sort u' = 1) : asRight sort u h = asRight sort u' h' := by
  subst hu; rfl

/-- The colouring of all private vertices assembled from the two shores. -/
def shoreColouring {q n : ℕ} (a : {v // sort v = 0} → Fin q) (b : RightV sort → Fin n) :
    V → Fin q ⊕ Fin n := fun v =>
  if h : sort v = 0 then .inl (a ⟨v, h⟩) else .inr (b ⟨v, (fin2_cases _).resolve_left h⟩)

section Values

variable {q n : ℕ} (x : Fin 2 → Fin q) (a : {v // sort v = 0} → Fin q) (b : RightV sort → Fin n)

/-- On a vertex of sort `0`, the combined colouring is the left colour of its left shore vertex. -/
theorem colour_left (u : Fin 2 ⊕ V) (h : markSort sort u = 0) :
    Sum.elim (fun i => Sum.inl (x i)) (shoreColouring sort a b) u =
      .inl (Sum.elim x a (asLeft sort u h)) := by
  rcases u with i | v
  · rfl
  · simp [shoreColouring, asLeft, show sort v = 0 from h]

/-- On a vertex of sort `1`, the combined colouring is the right colour `b` of its right shore
    vertex. -/
theorem colour_right (u : Fin 2 ⊕ V) (h : markSort sort u = 1) :
    Sum.elim (fun i => Sum.inl (x i)) (shoreColouring sort a b) u =
      .inr (b (asRight sort u h)) := by
  rcases u with i | v
  · exact absurd h (by simp [markSort])
  · have h0 : sort v ≠ 0 := by rw [show sort v = 1 from h]; decide
    simp [shoreColouring, asRight, h0]

/-- The doubled table at the colours of the ends of an edge is the entry of `Bm` at the left and
    right colours of that edge in the sorted incidence. -/
theorem edge_value {K : Type} [Field K] (Bm : Matrix (Fin q) (Fin n) K) (e : E) :
    doubleTable Bm (Sum.elim (fun i => Sum.inl (x i)) (shoreColouring sort a b) (G.src e))
        (Sum.elim (fun i => Sum.inl (x i)) (shoreColouring sort a b) (G.dst e)) =
      Bm (Sum.elim x a ((sortedIncidence G sort proper).left e))
        (b ((sortedIncidence G sort proper).right e)) := by
  have hl := reversed_src_left G sort proper e
  have hr := reversed_dst_right G sort proper e
  change doubleTable Bm _ _ = Bm (Sum.elim x a (asLeft sort _ hl)) (b (asRight sort _ hr))
  by_cases hf : markSort sort (G.src e) = 1
  · have flip : flipRight G sort e = true := by simp [flipRight, hf]
    have es : (G.reverseWhere (flipRight G sort)).src e = G.dst e := by
      simp [MultiGraph.reverseWhere, flip]
    have ed : (G.reverseWhere (flipRight G sort)).dst e = G.src e := by
      simp [MultiGraph.reverseWhere, flip]
    have h0 : markSort sort (G.dst e) = 0 := by rw [← es]; exact hl
    rw [colour_right sort x a b _ hf, colour_left sort x a b _ h0,
      asLeft_congr sort es hl h0, asRight_congr sort ed hr hf]
    rfl
  · have h0 : markSort sort (G.src e) = 0 := (fin2_cases _).resolve_right hf
    have flip : flipRight G sort e = false := by simp [flipRight, hf]
    have es : (G.reverseWhere (flipRight G sort)).src e = G.src e := by
      simp [MultiGraph.reverseWhere, flip]
    have ed : (G.reverseWhere (flipRight G sort)).dst e = G.dst e := by
      simp [MultiGraph.reverseWhere, flip]
    have h1 : markSort sort (G.dst e) = 1 := by rw [← ed]; exact hr
    rw [colour_left sort x a b _ h0, colour_right sort x a b _ h1,
      asLeft_congr sort es hl h0, asRight_congr sort ed hr h1]
    rfl

/-- The private colourings respecting the sorts are the pairs of shore
colourings. -/
def shoreEquiv : {f : V → Fin q ⊕ Fin n // ∀ v, shoreOf (f v) = sort v} ≃
    ({v // sort v = 0} → Fin q) × (RightV sort → Fin n) where
  toFun f := (fun v => match h : f.val v.val with
      | .inl c => c
      | .inr _ => absurd (f.2 v.val) (by rw [h, v.2]; simp [shoreOf]),
    fun v => match h : f.val v.val with
      | .inl _ => absurd (f.2 v.val) (by rw [h, v.2]; simp [shoreOf])
      | .inr c => c)
  invFun p := ⟨shoreColouring sort p.1 p.2, fun v => by
    by_cases h : sort v = 0
    · simp [shoreColouring, h, shoreOf]
    · rcases fin2_cases (sort v) with h' | h'
      · exact absurd h' h
      · simp [shoreColouring, shoreOf, h']⟩
  left_inv f := by
    apply Subtype.ext
    funext v
    by_cases h : sort v = 0
    · simp only [shoreColouring, h, dite_true]
      split
      · next c hc => exact hc.symm
      · next c hc => exact absurd (f.2 v) (by rw [hc, h]; simp [shoreOf])
    · simp only [shoreColouring, h, dite_false]
      split
      · next c hc => exact absurd (f.2 v) (by
          rw [hc]; rcases fin2_cases (sort v) with h' | h'
          · exact absurd h' h
          · rw [h']; simp [shoreOf])
      · next c hc => exact hc.symm
  right_inv p := by
    refine Prod.ext (funext fun v => ?_) (funext fun v => ?_)
    · simp only
      split
      · next c hc => simpa [shoreColouring, v.2] using hc.symm
      · next c hc => simp [shoreColouring, v.2] at hc
    · have h0 : sort v.val ≠ 0 := by rw [v.2]; decide
      simp only
      split
      · next c hc => simp [shoreColouring, h0] at hc
      · next c hc => simpa [shoreColouring, h0] using hc.symm

/-- **The typed value of a properly sorted graph is the incidence sum.** -/
theorem typed_eq_incidenceSum [Fintype V] [Fintype E] {K : Type} [Field K]
    (Bm : Matrix (Fin q) (Fin n) K) :
    typedBoundaryGraphValue G (fun _ => doubleTable Bm) shoreOf (markSort sort)
        (fun i => Sum.inl (x i)) =
      ∑ a : {v // sort v = 0} → Fin q, ∑ b : RightV sort → Fin n,
        ∏ e, Bm (Sum.elim x a ((sortedIncidence G sort proper).left e))
          (b ((sortedIncidence G sort proper).right e)) := by
  rw [typedBoundaryGraphValue_eq_pinned G (fun _ => doubleTable Bm) shoreOf (markSort sort)
    (fun i => Sum.inl (x i)) (fun i => rfl)]
  let P : (V → Fin q ⊕ Fin n) → Prop := fun f => ∀ v, shoreOf (f v) = sort v
  let g : (V → Fin q ⊕ Fin n) → K := fun f => ∏ e,
    doubleTable Bm (Sum.elim (fun i => Sum.inl (x i)) f (G.src e))
      (Sum.elim (fun i => Sum.inl (x i)) f (G.dst e))
  calc _ = ∑ f : V → Fin q ⊕ Fin n, if P f then g f else 0 := by
          refine Finset.sum_congr rfl fun f _ => ?_
          by_cases hP : P f
          · rw [ite_eq_left hP]
            convert one_mul (g f) using 2
            exact Finset.prod_eq_one fun v _ => ite_eq_left (hP v)
          · obtain ⟨v, hv⟩ := not_forall.mp hP
            rw [ite_eq_right hP]
            apply mul_eq_zero_of_left
            exact Finset.prod_eq_zero (Finset.mem_univ v) (ite_eq_right hv)
    _ = ∑ f : {f // P f}, g f.val := by
          rw [← Finset.sum_filter]
          exact Finset.sum_subtype _ (fun f => by simp) g
    _ = ∑ f : {f // P f}, ∏ e, Bm (Sum.elim x ((shoreEquiv sort f).1) ((sortedIncidence G sort proper).left e))
          ((shoreEquiv sort f).2 ((sortedIncidence G sort proper).right e)) := by
          refine Finset.sum_congr rfl fun f _ => ?_
          have hf : f.val = shoreColouring sort (shoreEquiv sort f).1 (shoreEquiv sort f).2 :=
            congrArg Subtype.val ((shoreEquiv sort).symm_apply_apply f).symm
          change (∏ e, doubleTable Bm (Sum.elim (fun i => Sum.inl (x i)) f.val (G.src e))
            (Sum.elim (fun i => Sum.inl (x i)) f.val (G.dst e))) = _
          rw [hf]
          exact Finset.prod_congr rfl fun e _ => edge_value G sort proper x _ _ Bm e
    _ = ∑ p : ({v // sort v = 0} → Fin q) × (RightV sort → Fin n), ∏ e,
          Bm (Sum.elim x p.1 ((sortedIncidence G sort proper).left e))
            (p.2 ((sortedIncidence G sort proper).right e)) :=
          (shoreEquiv sort).sum_comp (fun p => ∏ e,
            Bm (Sum.elim x p.1 ((sortedIncidence G sort proper).left e))
              (p.2 ((sortedIncidence G sort proper).right e)))
    _ = _ := Fintype.sum_prod_type _

end Values

end SymPlGH.Evaluation.Parity
