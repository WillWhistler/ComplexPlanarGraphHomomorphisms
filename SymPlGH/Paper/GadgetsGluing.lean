module

public import SymPlGH.Paper.GadgetsConjugate
public import SymPlGH.FiniteType.Comparison

/-!
# Gluing a gadget to a conjugate copy of another, on twin classes

Let `Ψ₁` and `Ψ₂` be plane gadgets of a twinned Hadamard matrix with `w = m + j`
terminals each, and let `ℓ` be a period. Draw the conjugate mirror image `Ψ₂*` to
the right of `Ψ₁` and close the `j` innermost pairs of corresponding terminals,
the last terminal of `Ψ₁` with its partner first. If the degrees of each closed
terminal of `Ψ₁` and of its partner in `Ψ₂*` add up to a multiple of `ℓ`, the
result is a plane gadget whose terminals are the first `m` terminals of `Ψ₁`
followed by their partners in the reverse order; its value on twin classes is
`t ^ j` times the tensor obtained from `f ⊗ conj g`, for the values `f`, `g` on
twin classes of `Ψ₁`, `Ψ₂`, by summing the `j` closed pairs of indices, under any
complex embedding (`IsPeriod.gluing`). After all `w` closings it is a plane graph
with the value `t ^ w ⟨g, f⟩` on twin classes (`IsPeriod.gluing_closed`).

The closings are made at once by the seam join of the library
(`boundarySeamGraph`, `SplitBoundaryDrawing.joinOrderedSeam`), applied to `Ψ₁` and
to `Ψ₂` with every edge replaced by `ℓ - 1` parallel edges and the terminals kept
in their order (`conjEdges`): the seam join reflects its right piece. Each closed
vertex is neutral and so has the moment `t` at every class
(`classValue_seamGadget`).
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Paper

open PlanarCounting.Statement SymPlGH.FiniteType
open scoped BigOperators ComplexConjugate

/-! ### Counting the ends at a vertex through a map of vertices -/

section Counting

variable {X Y E : Type} [Fintype E] [DecidableEq X] [DecidableEq Y]

/-- If exactly one vertex `x` is sent to `y`, the ends sent to `y` are the ends
at `x`. -/
theorem sum_ends_map_eq_degree (G : MultiGraph X E) (φ : X → Y) (y : Y) (x : X)
    (h : ∀ z, φ z = y ↔ z = x) :
    ∑ e, ((if φ (G.src e) = y then 1 else 0) + (if φ (G.dst e) = y then 1 else 0)) =
      vertexDegree G x := by
  rw [vertexDegree_eq_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [if_congr (h _) rfl rfl, if_congr (h _) rfl rfl]

omit [DecidableEq X] in
/-- If no vertex is sent to `y`, no end is. -/
theorem sum_ends_map_eq_zero (G : MultiGraph X E) (φ : X → Y) (y : Y) (h : ∀ z, φ z ≠ y) :
    ∑ e, ((if φ (G.src e) = y then 1 else 0) + (if φ (G.dst e) = y then 1 else 0)) = 0 := by
  refine Finset.sum_eq_zero fun e _ => ?_
  simp [h]

end Counting

/-! ### Conjugate edges, the terminals kept in their order -/

section ConjEdges

variable {k : ℕ} {V E : Type}

/-- The gadget `Ψ` with every edge replaced by `ℓ - 1` parallel edges, the
terminals kept in their order: the conjugate gadget `Ψ*` read with its terminals
in the order of `Ψ`. -/
def conjEdges (G : MultiGraph (Fin k ⊕ V) E) (ℓ : ℕ) :
    MultiGraph (Fin k ⊕ V) (Σ _ : E, Fin (ℓ - 1)) :=
  ofLibGraph ((toLibGraph G).replicateOccurrences fun _ => ℓ - 1)

theorem conjEdges_src (G : MultiGraph (Fin k ⊕ V) E) (ℓ : ℕ) (p : Σ _ : E, Fin (ℓ - 1)) :
    (conjEdges G ℓ).src p = G.src p.1 := rfl

theorem conjEdges_dst (G : MultiGraph (Fin k ⊕ V) E) (ℓ : ℕ) (p : Σ _ : E, Fin (ℓ - 1)) :
    (conjEdges G ℓ).dst p = G.dst p.1 := rfl

/-- The gadget with conjugate edges is a plane gadget. -/
theorem conjEdges_drawing (G : MultiGraph (Fin k ⊕ V) E) (hG : Nonempty (TerminalDrawing G))
    (ℓ : ℕ) [Finite V] [Finite E] : Nonempty (TerminalDrawing (conjEdges G ℓ)) := by
  obtain ⟨d⟩ := hG
  let D := d.toOrdered
  have nonnegative : ∀ v, 0 ≤ (D.drawing.point v).2 := by
    rintro (i | v)
    · rw [D.boundaryAxis i]
    · exact (D.privateVertices v).le
  obtain ⟨out, same, inside⟩ :=
    D.drawing.exists_replicateDrawing_upperHalfPlane nonnegative D.privateCurves fun _ => ℓ - 1
  exact ⟨TerminalDrawing.ofOrdered
    ⟨out, fun i => by rw [same]; exact D.boundaryAxis i, by rw [same]; exact D.boundaryOrder,
      fun v => by rw [same]; exact D.privateVertices v, inside⟩⟩

open scoped Classical in
/-- Every degree is multiplied by `ℓ - 1`. -/
theorem vertexDegree_conjEdges [Fintype E] (G : MultiGraph (Fin k ⊕ V) E) (ℓ : ℕ)
    (w : Fin k ⊕ V) : vertexDegree (conjEdges G ℓ) w = (ℓ - 1) * vertexDegree G w := by
  rw [vertexDegree_eq_sum, vertexDegree_eq_sum, Fintype.sum_sigma, Finset.mul_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  change ∑ _y : Fin (ℓ - 1), ((if G.src e = w then 1 else 0) +
    (if G.dst e = w then 1 else 0)) = _
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]

namespace TwinnedHadamard

variable {q : ℕ} {M : Fin q → Fin q → Qbar} {T : TwinnedHadamard M}

open scoped Classical in
/-- **Conjugate edges on twin classes**: under any complex embedding the value on
twin classes of the gadget with conjugate edges is the complex conjugate of that
of the gadget, at the same indices. -/
theorem IsPeriod.classValue_conjEdges {ℓ : ℕ} (hℓ : T.IsPeriod ℓ) (ι : Qbar →+* ℂ)
    [Fintype V] [Fintype E] (G : MultiGraph (Fin k ⊕ V) E) (α : Fin k → Fin T.order) :
    ι (T.classValue (conjEdges G ℓ) α) = conj (ι (T.classValue G α)) := by
  unfold classValue
  rw [map_sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun β _ => ?_
  simp only [map_mul, map_prod]
  congr 1
  · refine Finset.prod_congr rfl fun v _ => ?_
    rw [vertexDegree_conjEdges, hℓ.moment_pred_mul]
    rfl
  · rw [Fintype.prod_sigma]
    refine Finset.prod_congr rfl fun e _ => ?_
    simp only [conjEdges_src, conjEdges_dst, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin]
    rw [← map_pow, ← hℓ.star_of_pow ι (hℓ.core_pow _ _)]
    rfl

end TwinnedHadamard

end ConjEdges

/-! ### Reindexing the terminals -/

section Reindex

variable {n n' : ℕ} {V E : Type}

/-- The gadget with its terminals renamed by `σ`; the `i`th terminal of the new
gadget is the terminal `σ.symm i` of the old one. -/
def reindexTerminals (σ : Fin n ≃ Fin n') (G : MultiGraph (Fin n ⊕ V) E) :
    MultiGraph (Fin n' ⊕ V) E :=
  ofLibGraph ((toLibGraph G).reindex (σ.sumCongr (Equiv.refl V)) (Equiv.refl E))

theorem reindexTerminals_src (σ : Fin n ≃ Fin n') (G : MultiGraph (Fin n ⊕ V) E) (e : E) :
    (reindexTerminals σ G).src e = Sum.map σ id (G.src e) := rfl

theorem reindexTerminals_dst (σ : Fin n ≃ Fin n') (G : MultiGraph (Fin n ⊕ V) E) (e : E) :
    (reindexTerminals σ G).dst e = Sum.map σ id (G.dst e) := rfl

/-- An order-preserving renaming of the terminals keeps a terminal drawing. -/
theorem reindexTerminals_drawing (σ : Fin n ≃ Fin n') (mono : StrictMono σ.symm)
    (G : MultiGraph (Fin n ⊕ V) E) (hG : Nonempty (TerminalDrawing G)) :
    Nonempty (TerminalDrawing (reindexTerminals σ G)) := by
  obtain ⟨d⟩ := hG
  let D := d.toOrdered
  let drawing := D.drawing.transport
    ((toLibGraph G).reindexEquiv (σ.sumCongr (Equiv.refl V)) (Equiv.refl E))
  exact ⟨TerminalDrawing.ofOrdered ⟨drawing, fun i => D.boundaryAxis (σ.symm i),
    fun i j h => D.boundaryOrder (mono h), fun v => D.privateVertices v,
    fun e t ht => D.privateCurves e t ht⟩⟩

variable [Fintype E]

open scoped Classical in
theorem vertexDegree_reindexTerminals_inl (σ : Fin n ≃ Fin n') (G : MultiGraph (Fin n ⊕ V) E)
    (i : Fin n') : vertexDegree (reindexTerminals σ G) (.inl i) = vertexDegree G (.inl (σ.symm i)) := by
  rw [vertexDegree_eq_sum]
  refine sum_ends_map_eq_degree G (Sum.map σ id) _ _ fun z => ?_
  rcases z with k | v
  · simp only [Sum.map_inl, Sum.inl.injEq]
    exact ⟨fun h => by rw [← h, Equiv.symm_apply_apply], fun h => by rw [h, Equiv.apply_symm_apply]⟩
  · simp

open scoped Classical in
theorem vertexDegree_reindexTerminals_inr (σ : Fin n ≃ Fin n') (G : MultiGraph (Fin n ⊕ V) E)
    (v : V) : vertexDegree (reindexTerminals σ G) (.inr v) = vertexDegree G (.inr v) := by
  rw [vertexDegree_eq_sum]
  refine sum_ends_map_eq_degree G (Sum.map σ id) _ _ fun z => ?_
  rcases z with k | w <;> simp

namespace TwinnedHadamard

variable {q : ℕ} {M : Fin q → Fin q → Qbar} (T : TwinnedHadamard M)

open scoped Classical in
/-- Renaming the terminals renames the indices of the value on twin classes. -/
theorem classValue_reindexTerminals [Fintype V] (σ : Fin n ≃ Fin n')
    (G : MultiGraph (Fin n ⊕ V) E) (α : Fin n' → Fin T.order) :
    T.classValue (reindexTerminals σ G) α = T.classValue G (α ∘ σ) := by
  unfold classValue
  refine Finset.sum_congr rfl fun β _ => ?_
  have h (u : Fin n ⊕ V) : Sum.elim α β (Sum.map σ id u) = Sum.elim (α ∘ σ) β u := by
    rcases u with k | v <;> rfl
  simp only [vertexDegree_reindexTerminals_inr, reindexTerminals_src, reindexTerminals_dst, h]

end TwinnedHadamard

end Reindex

/-! ### The seam join of two gadgets -/

section Seam

variable {a b c : ℕ} {V W E F : Type}

/-- The vertex of the seam join that a vertex of the left piece becomes: its
first `a` terminals stay terminals, its last `b` terminals become the closed
vertices. -/
def seamLeftVertex : Fin (a + b) ⊕ V → Fin (a + c) ⊕ (Fin b ⊕ (V ⊕ W))
  | .inl i => Fin.addCases (fun k => .inl (Fin.castAdd c k)) (fun j => .inr (.inl j)) i
  | .inr v => .inr (.inr (.inl v))

/-- The vertex of the seam join that a vertex of the right piece becomes: its
first `c` terminals stay terminals, in the reverse order after those of the left
piece, its last `b` terminals become the closed vertices. -/
def seamRightVertex : Fin (c + b) ⊕ W → Fin (a + c) ⊕ (Fin b ⊕ (V ⊕ W))
  | .inl i => Fin.addCases (fun k => .inl (Fin.natAdd a k.rev)) (fun j => .inr (.inl j)) i
  | .inr w => .inr (.inr (.inr w))

/-- **The seam join** of two gadgets: the last `b` terminals of `G` are identified
with the last `b` terminals of `H`, in the same order, and become inner vertices;
the terminals are the first `a` terminals of `G` followed by the first `c`
terminals of `H` in the reverse order. -/
def seamGadget (G : MultiGraph (Fin (a + b) ⊕ V) E) (H : MultiGraph (Fin (c + b) ⊕ W) F) :
    MultiGraph (Fin (a + c) ⊕ (Fin b ⊕ (V ⊕ W))) (E ⊕ F) :=
  ofLibGraph (boundarySeamGraph (splitBoundaryGraph (toLibGraph G))
    (splitBoundaryGraph (toLibGraph H)))

theorem seamLeft_split (u : Fin (a + b) ⊕ V) :
    seamLeft (c := c) (W := W) (splitBoundaryVertexEquiv.symm u) = seamLeftVertex u := by
  rcases u with i | v
  · refine Fin.addCases (fun k => ?_) (fun k => ?_) i
    · simp [splitBoundaryVertexEquiv, seamLeftVertex, seamLeft, finSumFinEquiv_symm_apply_castAdd]
    · simp [splitBoundaryVertexEquiv, seamLeftVertex, seamLeft, finSumFinEquiv_symm_apply_natAdd]
  · rfl

theorem seamRight_split (u : Fin (c + b) ⊕ W) :
    seamRight (a := a) (V := V) (splitBoundaryVertexEquiv.symm u) = seamRightVertex u := by
  rcases u with i | v
  · refine Fin.addCases (fun k => ?_) (fun k => ?_) i
    · simp [splitBoundaryVertexEquiv, seamRightVertex, seamRight,
        finSumFinEquiv_symm_apply_castAdd]
    · simp [splitBoundaryVertexEquiv, seamRightVertex, seamRight,
        finSumFinEquiv_symm_apply_natAdd]
  · rfl

theorem seamGadget_src_inl (G : MultiGraph (Fin (a + b) ⊕ V) E)
    (H : MultiGraph (Fin (c + b) ⊕ W) F) (e : E) :
    (seamGadget G H).src (.inl e) = seamLeftVertex (G.src e) :=
  seamLeft_split _

theorem seamGadget_dst_inl (G : MultiGraph (Fin (a + b) ⊕ V) E)
    (H : MultiGraph (Fin (c + b) ⊕ W) F) (e : E) :
    (seamGadget G H).dst (.inl e) = seamLeftVertex (G.dst e) :=
  seamLeft_split _

theorem seamGadget_src_inr (G : MultiGraph (Fin (a + b) ⊕ V) E)
    (H : MultiGraph (Fin (c + b) ⊕ W) F) (e : F) :
    (seamGadget G H).src (.inr e) = seamRightVertex (H.src e) :=
  seamRight_split _

theorem seamGadget_dst_inr (G : MultiGraph (Fin (a + b) ⊕ V) E)
    (H : MultiGraph (Fin (c + b) ⊕ W) F) (e : F) :
    (seamGadget G H).dst (.inr e) = seamRightVertex (H.dst e) :=
  seamRight_split _

/-- **The seam join is a plane gadget.** -/
theorem seamGadget_drawing (G : MultiGraph (Fin (a + b) ⊕ V) E)
    (H : MultiGraph (Fin (c + b) ⊕ W) F) (hG : Nonempty (TerminalDrawing G))
    (hH : Nonempty (TerminalDrawing H)) : Nonempty (TerminalDrawing (seamGadget G H)) := by
  obtain ⟨d⟩ := hG
  obtain ⟨r⟩ := hH
  exact ⟨TerminalDrawing.ofOrdered (SplitBoundaryDrawing.joinOrderedSeam d.toOrdered r.toOrdered)⟩

/-! #### Which vertices are sent where -/

theorem seamLeftVertex_eq_kept (u : Fin (a + b) ⊕ V) (i : Fin a) :
    seamLeftVertex (c := c) (W := W) u = .inl (Fin.castAdd c i) ↔ u = .inl (Fin.castAdd b i) := by
  rcases u with k | v
  · refine Fin.addCases (fun k => ?_) (fun k => ?_) k
    · simp [seamLeftVertex, Fin.ext_iff]
    · simp only [seamLeftVertex, Fin.addCases_right, reduceCtorEq, false_iff, Sum.inl.injEq,
        Fin.ext_iff, Fin.val_natAdd, Fin.val_castAdd]
      omega
  · simp [seamLeftVertex]

theorem seamRightVertex_ne_kept (u : Fin (c + b) ⊕ W) (i : Fin a) :
    seamRightVertex (a := a) (V := V) u ≠ .inl (Fin.castAdd c i) := by
  rcases u with k | v
  · refine Fin.addCases (fun k => ?_) (fun k => ?_) k
    · simp only [seamRightVertex, Fin.addCases_left, ne_eq, Sum.inl.injEq, Fin.ext_iff,
        Fin.val_natAdd, Fin.val_castAdd]
      omega
    · simp [seamRightVertex]
  · simp [seamRightVertex]

theorem seamRightVertex_eq_kept (u : Fin (c + b) ⊕ W) (i : Fin c) :
    seamRightVertex (a := a) (V := V) u = .inl (Fin.natAdd a i) ↔
      u = .inl (Fin.castAdd b i.rev) := by
  rcases u with k | v
  · refine Fin.addCases (fun k => ?_) (fun k => ?_) k
    · simp only [seamRightVertex, Fin.addCases_left, Sum.inl.injEq, Fin.ext_iff,
        Fin.val_natAdd, Fin.val_castAdd, Fin.val_rev]
      omega
    · simp only [seamRightVertex, Fin.addCases_right, reduceCtorEq, false_iff, Sum.inl.injEq,
        Fin.ext_iff, Fin.val_natAdd, Fin.val_castAdd, Fin.val_rev]
      omega
  · simp [seamRightVertex]

theorem seamLeftVertex_ne_right (u : Fin (a + b) ⊕ V) (i : Fin c) :
    seamLeftVertex (W := W) u ≠ .inl (Fin.natAdd a i) := by
  rcases u with k | v
  · refine Fin.addCases (fun k => ?_) (fun k => ?_) k
    · simp only [seamLeftVertex, Fin.addCases_left, ne_eq, Sum.inl.injEq, Fin.ext_iff,
        Fin.val_natAdd, Fin.val_castAdd]
      omega
    · simp [seamLeftVertex]
  · simp [seamLeftVertex]

theorem seamLeftVertex_eq_shared (u : Fin (a + b) ⊕ V) (j : Fin b) :
    seamLeftVertex (c := c) (W := W) u = .inr (.inl j) ↔ u = .inl (Fin.natAdd a j) := by
  rcases u with k | v
  · refine Fin.addCases (fun k => ?_) (fun k => ?_) k
    · simp only [seamLeftVertex, Fin.addCases_left, reduceCtorEq, false_iff, Sum.inl.injEq,
        Fin.ext_iff, Fin.val_natAdd, Fin.val_castAdd]
      omega
    · simp [seamLeftVertex]
  · simp [seamLeftVertex]

theorem seamRightVertex_eq_shared (u : Fin (c + b) ⊕ W) (j : Fin b) :
    seamRightVertex (a := a) (V := V) u = .inr (.inl j) ↔ u = .inl (Fin.natAdd c j) := by
  rcases u with k | v
  · refine Fin.addCases (fun k => ?_) (fun k => ?_) k
    · simp only [seamRightVertex, Fin.addCases_left, reduceCtorEq, false_iff, Sum.inl.injEq,
        Fin.ext_iff, Fin.val_natAdd, Fin.val_castAdd]
      omega
    · simp [seamRightVertex]
  · simp [seamRightVertex]

theorem seamLeftVertex_eq_inner (u : Fin (a + b) ⊕ V) (v : V) :
    seamLeftVertex (c := c) (W := W) u = .inr (.inr (.inl v)) ↔ u = .inr v := by
  rcases u with k | v
  · refine Fin.addCases (fun k => ?_) (fun k => ?_) k <;> simp [seamLeftVertex]
  · simp [seamLeftVertex]

theorem seamRightVertex_ne_inner (u : Fin (c + b) ⊕ W) (v : V) :
    seamRightVertex (a := a) u ≠ .inr (.inr (.inl v)) := by
  rcases u with k | v
  · refine Fin.addCases (fun k => ?_) (fun k => ?_) k <;> simp [seamRightVertex]
  · simp [seamRightVertex]

theorem seamLeftVertex_ne_inner (u : Fin (a + b) ⊕ V) (w : W) :
    seamLeftVertex (c := c) u ≠ .inr (.inr (.inr w)) := by
  rcases u with k | v
  · refine Fin.addCases (fun k => ?_) (fun k => ?_) k <;> simp [seamLeftVertex]
  · simp [seamLeftVertex]

theorem seamRightVertex_eq_inner (u : Fin (c + b) ⊕ W) (w : W) :
    seamRightVertex (a := a) (V := V) u = .inr (.inr (.inr w)) ↔ u = .inr w := by
  rcases u with k | v
  · refine Fin.addCases (fun k => ?_) (fun k => ?_) k <;> simp [seamRightVertex]
  · simp [seamRightVertex]

/-! #### Degrees in the seam join -/

variable [Fintype E] [Fintype F]

open scoped Classical in
theorem vertexDegree_seamGadget_eq (G : MultiGraph (Fin (a + b) ⊕ V) E)
    (H : MultiGraph (Fin (c + b) ⊕ W) F) (y : Fin (a + c) ⊕ (Fin b ⊕ (V ⊕ W))) :
    vertexDegree (seamGadget G H) y =
      (∑ e, ((if seamLeftVertex (G.src e) = y then 1 else 0) +
        (if seamLeftVertex (G.dst e) = y then 1 else 0))) +
      ∑ e, ((if seamRightVertex (H.src e) = y then 1 else 0) +
        (if seamRightVertex (H.dst e) = y then 1 else 0)) := by
  rw [vertexDegree_eq_sum, Fintype.sum_sum_type]
  simp only [seamGadget_src_inl, seamGadget_dst_inl, seamGadget_src_inr, seamGadget_dst_inr]

open scoped Classical in
/-- A kept terminal of the left piece keeps its degree. -/
theorem vertexDegree_seamGadget_left (G : MultiGraph (Fin (a + b) ⊕ V) E)
    (H : MultiGraph (Fin (c + b) ⊕ W) F) (i : Fin a) :
    vertexDegree (seamGadget G H) (.inl (Fin.castAdd c i)) =
      vertexDegree G (.inl (Fin.castAdd b i)) := by
  rw [vertexDegree_seamGadget_eq, sum_ends_map_eq_degree G _ _ _ (fun u => seamLeftVertex_eq_kept u i),
    sum_ends_map_eq_zero H _ _ (fun u => seamRightVertex_ne_kept u i), add_zero]

open scoped Classical in
/-- A kept terminal of the right piece keeps its degree. -/
theorem vertexDegree_seamGadget_right (G : MultiGraph (Fin (a + b) ⊕ V) E)
    (H : MultiGraph (Fin (c + b) ⊕ W) F) (i : Fin c) :
    vertexDegree (seamGadget G H) (.inl (Fin.natAdd a i)) =
      vertexDegree H (.inl (Fin.castAdd b i.rev)) := by
  rw [vertexDegree_seamGadget_eq, sum_ends_map_eq_zero G _ _ (fun u => seamLeftVertex_ne_right u i),
    sum_ends_map_eq_degree H _ _ _ (fun u => seamRightVertex_eq_kept u i), zero_add]

open scoped Classical in
/-- A closed vertex has the sum of the degrees of the two terminals it joins. -/
theorem vertexDegree_seamGadget_shared (G : MultiGraph (Fin (a + b) ⊕ V) E)
    (H : MultiGraph (Fin (c + b) ⊕ W) F) (j : Fin b) :
    vertexDegree (seamGadget G H) (.inr (.inl j)) =
      vertexDegree G (.inl (Fin.natAdd a j)) + vertexDegree H (.inl (Fin.natAdd c j)) := by
  rw [vertexDegree_seamGadget_eq,
    sum_ends_map_eq_degree G _ _ _ (fun u => seamLeftVertex_eq_shared u j),
    sum_ends_map_eq_degree H _ _ _ (fun u => seamRightVertex_eq_shared u j)]

open scoped Classical in
theorem vertexDegree_seamGadget_innerLeft (G : MultiGraph (Fin (a + b) ⊕ V) E)
    (H : MultiGraph (Fin (c + b) ⊕ W) F) (v : V) :
    vertexDegree (seamGadget G H) (.inr (.inr (.inl v))) = vertexDegree G (.inr v) := by
  rw [vertexDegree_seamGadget_eq,
    sum_ends_map_eq_degree G _ _ _ (fun u => seamLeftVertex_eq_inner u v),
    sum_ends_map_eq_zero H _ _ (fun u => seamRightVertex_ne_inner u v), add_zero]

open scoped Classical in
theorem vertexDegree_seamGadget_innerRight (G : MultiGraph (Fin (a + b) ⊕ V) E)
    (H : MultiGraph (Fin (c + b) ⊕ W) F) (w : W) :
    vertexDegree (seamGadget G H) (.inr (.inr (.inr w))) = vertexDegree H (.inr w) := by
  rw [vertexDegree_seamGadget_eq,
    sum_ends_map_eq_zero G _ _ (fun u => seamLeftVertex_ne_inner u w),
    sum_ends_map_eq_degree H _ _ _ (fun u => seamRightVertex_eq_inner u w), zero_add]

/-! #### The value on twin classes of the seam join -/

omit [Fintype E] [Fintype F] in
/-- A sum over the functions on a disjoint union, as a double sum, for any
instance of finiteness of the functions. -/
theorem sum_sumArrow {A B X R : Type} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    [Fintype X] [AddCommMonoid R] {inst : Fintype (A ⊕ B → X)} (f : (A ⊕ B → X) → R) :
    @Finset.sum _ _ _ (@Finset.univ _ inst) f = ∑ γ : A → X, ∑ δ : B → X, f (Sum.elim γ δ) := by
  classical
  have : inst = Pi.instFintype := Subsingleton.elim _ _
  subst this
  rw [← Fintype.sum_prod_type']
  exact Fintype.sum_equiv (Equiv.sumArrowEquivProdArrow _ _ _) _ _ fun β => by
    congr 1
    funext u
    rcases u with u | u <;> rfl

namespace TwinnedHadamard

variable {q : ℕ} {M : Fin q → Fin q → Qbar} {T : TwinnedHadamard M}

theorem elim_seamLeftVertex {X : Type} (α : Fin (a + c) → X) (γ : Fin b → X) (β₁ : V → X)
    (β₂ : W → X) (u : Fin (a + b) ⊕ V) :
    Sum.elim α (Sum.elim γ (Sum.elim β₁ β₂)) (seamLeftVertex u) =
      Sum.elim (Fin.append (fun i => α (Fin.castAdd c i)) γ) β₁ u := by
  rcases u with i | v
  · refine Fin.addCases (fun k => ?_) (fun k => ?_) i <;> simp [seamLeftVertex]
  · rfl

theorem elim_seamRightVertex {X : Type} (α : Fin (a + c) → X) (γ : Fin b → X) (β₁ : V → X)
    (β₂ : W → X) (u : Fin (c + b) ⊕ W) :
    Sum.elim α (Sum.elim γ (Sum.elim β₁ β₂)) (seamRightVertex u) =
      Sum.elim (Fin.append (fun i => α (Fin.natAdd a i.rev)) γ) β₂ u := by
  rcases u with i | v
  · refine Fin.addCases (fun k => ?_) (fun k => ?_) i <;> simp [seamRightVertex]
  · rfl

variable [Fintype V] [Fintype W]

open scoped Classical in
/-- **The seam join on twin classes**: if every closed vertex is neutral, the
value on twin classes of the seam join is `t ^ b` times the sum, over the indices
of the closed vertices, of the product of the values on twin classes of the two
pieces. -/
theorem IsPeriod.classValue_seamGadget {ℓ : ℕ} (hℓ : T.IsPeriod ℓ)
    (G : MultiGraph (Fin (a + b) ⊕ V) E) (H : MultiGraph (Fin (c + b) ⊕ W) F)
    (neutral : ∀ j : Fin b,
      ℓ ∣ vertexDegree G (.inl (Fin.natAdd a j)) + vertexDegree H (.inl (Fin.natAdd c j)))
    (α : Fin (a + c) → Fin T.order) :
    T.classValue (seamGadget G H) α = (T.twinSize : Qbar) ^ b *
      ∑ γ : Fin b → Fin T.order,
        T.classValue G (Fin.append (fun i => α (Fin.castAdd c i)) γ) *
          T.classValue H (Fin.append (fun i => α (Fin.natAdd a i.rev)) γ) := by
  unfold classValue
  rw [sum_sumArrow, Finset.mul_sum]
  refine Finset.sum_congr rfl fun γ _ => ?_
  rw [sum_sumArrow, Finset.sum_mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun β₁ _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun β₂ _ => ?_
  rw [Fintype.prod_sum_type, Fintype.prod_sum_type, Fintype.prod_sum_type]
  simp only [Sum.elim_inl, Sum.elim_inr, seamGadget_src_inl, seamGadget_dst_inl,
    seamGadget_src_inr, seamGadget_dst_inr, elim_seamLeftVertex, elim_seamRightVertex,
    vertexDegree_seamGadget_shared, vertexDegree_seamGadget_innerLeft,
    vertexDegree_seamGadget_innerRight]
  rw [Finset.prod_congr rfl fun j _ => hℓ.moment_of_dvd (γ j) (neutral j), Finset.prod_const,
    Finset.card_univ, Fintype.card_fin]
  ring

end TwinnedHadamard

end Seam

/-! ### The gluing lemma on twin classes -/

namespace TwinnedHadamard

variable {q : ℕ} {M : Fin q → Fin q → Qbar} {T : TwinnedHadamard M}

theorem append_comp_cast_refl {X : Type} {m j : ℕ} (a : Fin m → X) (c : Fin j → X) :
    Fin.append a c ∘ Fin.cast (rfl : m + j = m + j).symm = Fin.append a c := rfl

/-- The glued gadget: `Ψ₁` and `Ψ₂` with conjugate edges, seam-joined along their
last `j` terminals. -/
def glued {m j : ℕ} {V₁ V₂ E₁ E₂ : Type} (G₁ : MultiGraph (Fin (m + j) ⊕ V₁) E₁)
    (G₂ : MultiGraph (Fin (m + j) ⊕ V₂) E₂) (ℓ : ℕ) :
    MultiGraph (Fin (m + m) ⊕ (Fin j ⊕ (V₁ ⊕ V₂))) (E₁ ⊕ (Σ _ : E₂, Fin (ℓ - 1))) :=
  seamGadget G₁ (conjEdges G₂ ℓ)

open scoped Classical in
/-- The value on twin classes of the glued gadget. -/
theorem IsPeriod.classValue_glued {ℓ : ℕ} (hℓ : T.IsPeriod ℓ) (ι : Qbar →+* ℂ) {m j : ℕ}
    {V₁ V₂ E₁ E₂ : Type} [Fintype V₁] [Fintype V₂] [Fintype E₁] [Fintype E₂]
    (G₁ : MultiGraph (Fin (m + j) ⊕ V₁) E₁) (G₂ : MultiGraph (Fin (m + j) ⊕ V₂) E₂)
    (neutral : ∀ i : Fin j, ℓ ∣ vertexDegree G₁ (.inl (Fin.natAdd m i)) +
      (ℓ - 1) * vertexDegree G₂ (.inl (Fin.natAdd m i)))
    (A B : Fin m → Fin T.order) :
    ι (T.classValue (glued G₁ G₂ ℓ) (Fin.append A (B ∘ Fin.rev))) =
      (T.twinSize : ℂ) ^ j * seamDisk (fun α => ι (T.classValue G₁ α))
        (fun α => ι (T.classValue G₂ α)) m j rfl A B := by
  have neutral' : ∀ i : Fin j, ℓ ∣ vertexDegree G₁ (.inl (Fin.natAdd m i)) +
      vertexDegree (conjEdges G₂ ℓ) (.inl (Fin.natAdd m i)) := fun i => by
    rw [vertexDegree_conjEdges]; exact neutral i
  rw [glued, hℓ.classValue_seamGadget G₁ _ neutral', map_mul, map_pow, map_natCast, map_sum]
  congr 1
  refine Finset.sum_congr rfl fun γ _ => ?_
  rw [map_mul, hℓ.classValue_conjEdges ι, append_comp_cast_refl, append_comp_cast_refl]
  have e1 : (fun i => Fin.append A (B ∘ Fin.rev) (Fin.castAdd m i)) = A :=
    funext fun i => by simp
  have e2 : (fun i => Fin.append A (B ∘ Fin.rev) (Fin.natAdd m i.rev)) = B :=
    funext fun i => by rw [Fin.append_right, Function.comp_apply, Fin.rev_rev]
  rw [e1, e2]

open scoped Classical in
/-- **The gluing lemma on twin classes** (7.7). Let `Ψ₁`, `Ψ₂` be plane gadgets with
`w = m + j` terminals, and `ℓ` a period, such that for every `i` the degree of the
`i`th terminal of `Ψ₁` and the degree `(ℓ - 1) d` of the corresponding terminal of
the conjugate gadget `Ψ₂*` add up to a multiple of `ℓ`. After the `j` innermost
pairs are closed, the result is a plane gadget whose terminals are the first `m`
terminals of `Ψ₁` (with their degrees) followed by their partners in `Ψ₂*` in the
reverse order (with the degrees `(ℓ - 1) d`), and whose value on twin classes,
at the indices `A` of the first `m` terminals and `B` of their partners, is
`t ^ j` times the tensor `f ⊗ conj g` with the `j` closed pairs of indices summed,
under any complex embedding. -/
theorem IsPeriod.gluing {ℓ : ℕ} (hℓ : T.IsPeriod ℓ) (ι : Qbar →+* ℂ) {m j : ℕ}
    {V₁ V₂ E₁ E₂ : Type} [Fintype V₁] [Fintype V₂] [Fintype E₁] [Fintype E₂]
    (G₁ : MultiGraph (Fin (m + j) ⊕ V₁) E₁) (G₂ : MultiGraph (Fin (m + j) ⊕ V₂) E₂)
    (hG₁ : Nonempty (TerminalDrawing G₁)) (hG₂ : Nonempty (TerminalDrawing G₂))
    (degrees : ∀ i : Fin (m + j),
      ℓ ∣ vertexDegree G₁ (.inl i) + (ℓ - 1) * vertexDegree G₂ (.inl i)) :
    ∃ (V E : Type) (_ : Fintype V) (_ : Fintype E) (G : MultiGraph (Fin (m + m) ⊕ V) E),
      Nonempty (TerminalDrawing G) ∧
      (∀ i : Fin m, vertexDegree G (.inl (Fin.castAdd m i)) =
        vertexDegree G₁ (.inl (Fin.castAdd j i))) ∧
      (∀ i : Fin m, vertexDegree G (.inl (Fin.natAdd m i.rev)) =
        (ℓ - 1) * vertexDegree G₂ (.inl (Fin.castAdd j i))) ∧
      ∀ A B : Fin m → Fin T.order,
        ι (T.classValue G (Fin.append A (B ∘ Fin.rev))) =
          (T.twinSize : ℂ) ^ j * seamDisk (fun α => ι (T.classValue G₁ α))
            (fun α => ι (T.classValue G₂ α)) m j rfl A B := by
  refine ⟨_, _, inferInstance, inferInstance, glued G₁ G₂ ℓ,
    seamGadget_drawing _ _ hG₁ (conjEdges_drawing G₂ hG₂ ℓ), fun i => ?_, fun i => ?_,
    hℓ.classValue_glued ι G₁ G₂ (fun i => degrees _)⟩
  · exact vertexDegree_seamGadget_left _ _ i
  · rw [glued, vertexDegree_seamGadget_right, Fin.rev_rev, vertexDegree_conjEdges]

set_option maxHeartbeats 400000 in
open scoped Classical in
/-- **The gluing lemma, all pairs closed** (7.7, last clause): after all `w`
closings the result is a plane graph, a gadget without terminals, whose value on
twin classes is `t ^ w ⟨g, f⟩ = t ^ w ∑ f conj g` under any complex embedding. -/
theorem IsPeriod.gluing_closed {ℓ : ℕ} (hℓ : T.IsPeriod ℓ) (ι : Qbar →+* ℂ) {w : ℕ}
    {V₁ V₂ E₁ E₂ : Type} [Fintype V₁] [Fintype V₂] [Fintype E₁] [Fintype E₂]
    (G₁ : MultiGraph (Fin w ⊕ V₁) E₁) (G₂ : MultiGraph (Fin w ⊕ V₂) E₂)
    (hG₁ : Nonempty (TerminalDrawing G₁)) (hG₂ : Nonempty (TerminalDrawing G₂))
    (degrees : ∀ i : Fin w,
      ℓ ∣ vertexDegree G₁ (.inl i) + (ℓ - 1) * vertexDegree G₂ (.inl i)) :
    ∃ (V E : Type) (_ : Fintype V) (_ : Fintype E) (G : MultiGraph (Fin 0 ⊕ V) E),
      Nonempty (TerminalDrawing G) ∧
      ι (T.classValue G Fin.elim0) = (T.twinSize : ℂ) ^ w *
        ∑ x : Fin w → Fin T.order, ι (T.classValue G₁ x) * conj (ι (T.classValue G₂ x)) := by
  let σ : Fin w ≃ Fin (0 + w) := finCongr (Nat.zero_add w).symm
  have mono : StrictMono σ.symm := fun i j h => h
  obtain ⟨V, E, _, _, G, hG, -, -, val⟩ := hℓ.gluing ι (m := 0) (j := w)
    (reindexTerminals σ G₁) (reindexTerminals σ G₂)
    (reindexTerminals_drawing σ mono G₁ hG₁) (reindexTerminals_drawing σ mono G₂ hG₂)
    (fun i => by
      rw [vertexDegree_reindexTerminals_inl, vertexDegree_reindexTerminals_inl]
      exact degrees _)
  refine ⟨V, E, inferInstance, inferInstance, G, hG, ?_⟩
  have e0 : (Fin.elim0 : Fin 0 → Fin T.order) = Fin.append Fin.elim0 (Fin.elim0 ∘ Fin.rev) :=
    funext fun i => i.elim0
  rw [e0, val Fin.elim0 Fin.elim0, seamDisk]
  congr 1
  refine Finset.sum_congr rfl fun c _ => ?_
  simp only [append_comp_cast_refl, classValue_reindexTerminals]
  have hc : Fin.append (Fin.elim0 : Fin 0 → Fin T.order) c ∘ σ = c := by
    funext i
    simp [σ, Fin.elim0_append]
  rw [hc]

end TwinnedHadamard

end SymPlGH.Paper
