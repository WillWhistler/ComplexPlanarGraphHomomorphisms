module

public import SymPlGH.Paper.EvenWeightsTraces
public import SymPlGH.Paper.GadgetsGluing
public import SymPlGH.Problem.CopyVertexGraph
public import SymPlGH.Problem.BoundaryRibbonInsertion

/-!
# Traces of harmonic vectors of a plane gadget are closed under products

Let `G` be a plane gadget with `k` terminals, with a side at every vertex such that every edge
joins the two sides and all terminals are on the side `s` (the rows). A vector `Z` on the
vertices, vanishing off the rows, is harmonic exactly when every column has an even number of
edges to rows where `Z` is `1` and every row where `Z` is `1` has even degree. Its *trace* is its
restriction to the terminals.

**The traces of the harmonic vectors vanishing off the rows are closed under pointwise
products** (`trace_mul`). The gadget is closed by its seam join with the *connector star*: a new
row, the apex, joined to each terminal through a new column, the connector, by two edges to the
apex and two to the terminal. The closed graph is plane, harmonic vectors of the gadget extend
by zero to harmonic vectors of the closed graph and conversely, and the apex structure gives the
product (`SymPlGH.Paper.EvenWeights.exists_harmonic_mul`).
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Paper.EvenWeights

open PlanarCounting.Statement SymPlGH.Paper SymPlGH.Paper.OrderEight SymPlGH.FiniteType
open scoped BigOperators

/-! ### The connector star -/

/-- **The connector star** with `k` terminals: an apex `inr (inl ())` and for each terminal `t`
a connector `inr (inr t)`, with two edges from the terminal to the connector and two from the
connector to the apex. -/
def connGraph (k : ℕ) : MultiGraph (Fin k ⊕ (Unit ⊕ Fin k)) (Fin k × (Fin 2 ⊕ Fin 2)) where
  src p := match p with
    | (t, .inl _) => .inl t
    | (t, .inr _) => .inr (.inr t)
  dst p := match p with
    | (t, .inl _) => .inr (.inr t)
    | (_, .inr _) => .inr (.inl ())

/-- Two edges into a connector, two out of it. -/
abbrev connGad : Gad := (Gad.edges 2).series (Gad.edges 2)

/-- The connector star as an inserted star. -/
abbrev connInserted (k : ℕ) :=
  (SymPlGH.copyVertexGraph k).insertFamily (fun _ : Fin k => connGad.G)

def connVertexEquiv (k : ℕ) :
    (Fin k ⊕ Unit) ⊕ (Σ _ : Fin k, connGad.I) ≃ Fin k ⊕ (Unit ⊕ Fin k) where
  toFun
    | .inl (.inl t) => .inl t
    | .inl (.inr u) => .inr (.inl u)
    | .inr ⟨t, .inl _⟩ => .inr (.inr t)
    | .inr ⟨_, .inr (.inl e)⟩ => e.elim
    | .inr ⟨_, .inr (.inr e)⟩ => e.elim
  invFun
    | .inl t => .inl (.inl t)
    | .inr (.inl u) => .inl (.inr u)
    | .inr (.inr t) => .inr ⟨t, .inl PUnit.unit⟩
  left_inv := by
    rintro ((t | u) | ⟨t, u | e | e⟩)
    · rfl
    · rfl
    · rfl
    · exact e.elim
    · exact e.elim
  right_inv := by
    rintro (t | u | t) <;> rfl

def connEquiv (k : ℕ) :
    PlanarHom.MultiGraph.IncidenceEquiv (connInserted k) (toLibGraph (connGraph k)) where
  vertex := connVertexEquiv k
  edge := Equiv.sigmaEquivProd _ _
  src_eq := by rintro ⟨t, j | j⟩ <;> rfl
  dst_eq := by rintro ⟨t, j | j⟩ <;> rfl

/-- **The connector star is plane**, with its terminals in order on the outer face. -/
theorem connGraph_drawing (k : ℕ) : Nonempty (TerminalDrawing (connGraph k)) := by
  let D := SymPlGH.copyVertexOrderedDrawing k
  have nonneg : ∀ v, 0 ≤ (D.drawing.point v).2 := by
    rintro (t | u)
    · exact (D.boundaryAxis t).ge
    · exact (D.privateVertices u).le
  obtain ⟨out, same, inner, curves⟩ :=
    D.drawing.exists_insertFamilyDrawing_upperHalfPlane nonneg D.privateCurves
      (K := fun _ : Fin k => connGad.G)
      (fun _ => Classical.choice connGad.plane.exists_stripDrawing)
  let R := out.transport (connEquiv k)
  have point : ∀ w, R.point w = out.point ((connVertexEquiv k).symm w) := fun _ => rfl
  have all : ∀ w, 0 ≤ (R.point w).2 := by
    intro w
    rw [point]
    rcases (connVertexEquiv k).symm w with v | v
    · rw [same]
      exact nonneg v
    · exact (inner v).le
  have axis : ∀ t : Fin k, (R.point (.inl t)).2 = 0 := by
    intro t
    change (out.point (.inl (.inl t))).2 = 0
    rw [same]
    exact D.boundaryAxis t
  have order : StrictMono fun t : Fin k => (R.point (.inl t)).1 := by
    intro a b h
    change (out.point (.inl (.inl a))).1 < (out.point (.inl (.inl b))).1
    rw [same, same]
    exact D.boundaryOrder h
  exact ⟨TerminalDrawing.ofOrdered
    (SymPlGH.OrderedBoundaryDrawing.ofNonnegative R all (fun f t ht => curves _ t ht) axis order)⟩

/-! ### The closed graph -/

variable {k : ℕ} {V E : Type}

/-- The terminals renumbered as the last `k` of `0 + k`. -/
abbrev shift (k : ℕ) : Fin k ≃ Fin (0 + k) := finCongr (zero_add k).symm

/-- **The closed graph** of a gadget: its seam join with the connector star along all `k`
terminals. -/
def closed (G : MultiGraph (Fin k ⊕ V) E) :
    MultiGraph (Fin (0 + 0) ⊕ (Fin k ⊕ (V ⊕ (Unit ⊕ Fin k)))) (E ⊕ (Fin k × (Fin 2 ⊕ Fin 2))) :=
  seamGadget (reindexTerminals (shift k) G) (reindexTerminals (shift k) (connGraph k))

theorem closed_isPlane (G : MultiGraph (Fin k ⊕ V) E) (hG : Nonempty (TerminalDrawing G)) :
    (closed G).IsPlane := by
  have mono : StrictMono (shift k).symm := fun a b h => h
  obtain ⟨d⟩ := seamGadget_drawing _ _ (reindexTerminals_drawing (shift k) mono G hG)
    (reindexTerminals_drawing (shift k) mono _ (connGraph_drawing k))
  exact ⟨d.drawing⟩

/-- A vertex of the gadget in the closed graph. -/
def φG : Fin k ⊕ V → Fin (0 + 0) ⊕ (Fin k ⊕ (V ⊕ (Unit ⊕ Fin k)))
  | .inl t => .inr (.inl t)
  | .inr v => .inr (.inr (.inl v))

/-- A vertex of the connector star in the closed graph. -/
def φH : Fin k ⊕ (Unit ⊕ Fin k) → Fin (0 + 0) ⊕ (Fin k ⊕ (V ⊕ (Unit ⊕ Fin k)))
  | .inl t => .inr (.inl t)
  | .inr w => .inr (.inr (.inr w))

theorem φG_injective : Function.Injective (φG (k := k) (V := V)) := by
  rintro (a | a) (b | b) h <;> simp_all [φG]

theorem seamLeft_shift (u : Fin k ⊕ V) :
    seamLeftVertex (a := 0) (c := 0) (W := Unit ⊕ Fin k) (Sum.map (shift k) id u) = φG u := by
  rcases u with t | v
  · have hs : (shift k) t = Fin.natAdd 0 t := Fin.ext (Nat.zero_add _).symm
    rw [Sum.map_inl, hs]
    exact (seamLeftVertex_eq_shared _ t).mpr rfl
  · rfl

theorem seamRight_shift (u : Fin k ⊕ (Unit ⊕ Fin k)) :
    seamRightVertex (a := 0) (c := 0) (V := V) (Sum.map (shift k) id u) = φH u := by
  rcases u with t | w
  · have hs : (shift k) t = Fin.natAdd 0 t := Fin.ext (Nat.zero_add _).symm
    rw [Sum.map_inl, hs]
    exact (seamRightVertex_eq_shared _ t).mpr rfl
  · rfl

theorem closed_src_inl (G : MultiGraph (Fin k ⊕ V) E) (e : E) :
    (closed G).src (.inl e) = φG (G.src e) := by
  rw [closed, seamGadget_src_inl, reindexTerminals_src, seamLeft_shift]

theorem closed_dst_inl (G : MultiGraph (Fin k ⊕ V) E) (e : E) :
    (closed G).dst (.inl e) = φG (G.dst e) := by
  rw [closed, seamGadget_dst_inl, reindexTerminals_dst, seamLeft_shift]

theorem closed_src_inr (G : MultiGraph (Fin k ⊕ V) E) (f : Fin k × (Fin 2 ⊕ Fin 2)) :
    (closed G).src (.inr f) = φH ((connGraph k).src f) := by
  rw [closed, seamGadget_src_inr, reindexTerminals_src, seamRight_shift]

theorem closed_dst_inr (G : MultiGraph (Fin k ⊕ V) E) (f : Fin k × (Fin 2 ⊕ Fin 2)) :
    (closed G).dst (.inr f) = φH ((connGraph k).dst f) := by
  rw [closed, seamGadget_dst_inr, reindexTerminals_dst, seamRight_shift]

/-- A vector on the gadget extended by zero to the closed graph. -/
def ext (Z : Fin k ⊕ V → ZMod 2) : Fin (0 + 0) ⊕ (Fin k ⊕ (V ⊕ (Unit ⊕ Fin k))) → ZMod 2
  | .inl _ => 0
  | .inr (.inl t) => Z (.inl t)
  | .inr (.inr (.inl v)) => Z (.inr v)
  | .inr (.inr (.inr _)) => 0

theorem ext_φG (Z : Fin k ⊕ V → ZMod 2) (u : Fin k ⊕ V) : ext Z (φG u) = Z u := by
  rcases u with t | v <;> rfl

variable [Fintype V] [DecidableEq V] [Fintype E]

theorem laplacian_closed_ext (G : MultiGraph (Fin k ⊕ V) E) (Z : Fin k ⊕ V → ZMod 2)
    (w : Fin (0 + 0) ⊕ (Fin k ⊕ (V ⊕ (Unit ⊕ Fin k)))) :
    laplacian (closed G) (ext Z) w =
      if h : ∃ u, φG u = w then laplacian G Z h.choose else 0 := by
  unfold laplacian
  rw [Fintype.sum_sum_type]
  have hH : ∑ f : Fin k × (Fin 2 ⊕ Fin 2), ends (closed G) (.inr f) w *
      (ext Z ((closed G).src (.inr f)) + ext Z ((closed G).dst (.inr f))) = 0 := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_eq_zero fun t _ => ?_
    rw [Fintype.sum_sum_type]
    have h1 : ∀ j : Fin 2, ends (closed G) (.inr (t, .inl j)) w *
        (ext Z ((closed G).src (.inr (t, .inl j))) + ext Z ((closed G).dst (.inr (t, .inl j)))) =
        ends (closed G) (.inr (t, .inl 0)) w * Z (.inl t) := by
      intro j
      rw [closed_src_inr, closed_dst_inr]
      simp only [ends, closed_src_inr, closed_dst_inr, connGraph, φH, ext, add_zero]
    have h2 : ∀ j : Fin 2, ends (closed G) (.inr (t, .inr j)) w *
        (ext Z ((closed G).src (.inr (t, .inr j))) + ext Z ((closed G).dst (.inr (t, .inr j)))) =
        0 := by
      intro j
      rw [closed_src_inr, closed_dst_inr]
      simp only [connGraph, φH, ext, add_zero, mul_zero]
    simp only [h1, h2, Finset.sum_const_zero, add_zero, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    have t2 : ((2 : ℕ) : ZMod 2) = 0 := rfl
    rw [t2, zero_mul]
  rw [hH, add_zero]
  simp only [closed_src_inl, closed_dst_inl, ext_φG]
  have key : ∀ u, ∑ e, ends (closed G) (.inl e) (φG u) * (Z (G.src e) + Z (G.dst e)) =
      laplacian G Z u := by
    intro u
    refine Finset.sum_congr rfl fun e _ => ?_
    congr 1
    simp only [ends, closed_src_inl, closed_dst_inl, φG_injective.eq_iff]
  split_ifs with h
  · conv_lhs => rw [← h.choose_spec]
    exact key _
  · simp only [not_exists] at h
    refine Finset.sum_eq_zero fun e _ => ?_
    have h0 : ends (closed G) (.inl e) w = 0 := by
      simp only [ends, closed_src_inl, closed_dst_inl, ite_eq_right (h _), add_zero]
    rw [h0, zero_mul]

theorem isHarmonic_closed_ext_iff (G : MultiGraph (Fin k ⊕ V) E) (Z : Fin k ⊕ V → ZMod 2) :
    IsHarmonic (closed G) (ext Z) ↔ IsHarmonic G Z := by
  constructor
  · intro h
    funext u
    have := congrFun h (φG u)
    rw [laplacian_closed_ext] at this
    have hu : ∃ u', φG u' = φG (V := V) u := ⟨u, rfl⟩
    rw [dite_eq_left hu, φG_injective hu.choose_spec] at this
    exact this
  · intro h
    funext w
    rw [laplacian_closed_ext]
    split_ifs
    · exact congrFun h _
    · rfl

/-! ### The apex of the closed graph -/

/-- The rows of the closed graph: the vertices of the gadget on the side `s` (all terminals),
and the apex. -/
def closedRow (side : Fin k ⊕ V → Fin 2) (s : Fin 2) :
    Fin (0 + 0) ⊕ (Fin k ⊕ (V ⊕ (Unit ⊕ Fin k))) → Prop
  | .inl _ => False
  | .inr (.inl t) => side (.inl t) = s
  | .inr (.inr (.inl v)) => side (.inr v) = s
  | .inr (.inr (.inr (.inl _))) => True
  | .inr (.inr (.inr (.inr _))) => False

omit [Fintype V] [DecidableEq V] in
theorem closedRow_φG (side : Fin k ⊕ V → Fin 2) (s : Fin 2) (u : Fin k ⊕ V) :
    closedRow side s (φG u) ↔ side u = s := by
  rcases u with t | v <;> rfl

theorem fin_two_ne_iff {a b s : Fin 2} (h : a ≠ b) : a = s ↔ ¬ b = s := by
  fin_cases a <;> fin_cases b <;> fin_cases s <;> simp_all

/-- The apex structure of the closed graph. -/
def closedApex (G : MultiGraph (Fin k ⊕ V) E) (side : Fin k ⊕ V → Fin 2) (s : Fin 2)
    (hbip : ∀ e, side (G.src e) ≠ side (G.dst e)) (hterm : ∀ t, side (.inl t) = s) :
    PlaneApex (closed G) k where
  row := closedRow side s
  bip := by
    rintro (e | ⟨t, j | j⟩)
    · rw [closed_src_inl, closed_dst_inl, closedRow_φG, closedRow_φG]
      exact fin_two_ne_iff (hbip e)
    · rw [closed_src_inr, closed_dst_inr]
      change side (.inl t) = s ↔ ¬ False
      simp [hterm t]
    · rw [closed_src_inr, closed_dst_inr]
      change False ↔ ¬ True
      simp
  z := .inr (.inr (.inr (.inl ())))
  τ t := .inr (.inl t)
  γ t := .inr (.inr (.inr (.inr t)))
  z_row := trivial
  τ_row t := hterm t
  γ_col _ := id
  τ_ne t h := by cases h
  edges := by
    intro t e
    rcases e with e | ⟨t', j | j⟩
    · rw [closed_src_inl, closed_dst_inl]
      constructor
      · intro h
        rcases hs : G.src e with u | u <;> rw [hs] at h <;> cases h
      · intro h
        rcases hs : G.dst e with u | u <;> rw [hs] at h <;> cases h
    · rw [closed_src_inr, closed_dst_inr]
      constructor
      · intro h; cases h
      · intro h
        right
        have : t' = t := by
          simp only [connGraph, φH, Sum.inr.injEq] at h
          exact h
        subst this
        rfl
    · rw [closed_src_inr, closed_dst_inr]
      constructor
      · intro _; left; rfl
      · intro h; cases h
  to_z t := ⟨.inr (t, .inr 0), .inl ⟨by rw [closed_src_inr]; rfl, by rw [closed_dst_inr]; rfl⟩⟩
  to_τ t := ⟨.inr (t, .inl 0), .inr ⟨by rw [closed_dst_inr]; rfl, by rw [closed_src_inr]; rfl⟩⟩

/-- **The traces of harmonic vectors are closed under products.** For a plane gadget whose
edges join the two sides and whose terminals are on the side `s`, and two harmonic vectors
vanishing off the side `s`, there is a third with the same properties whose value at each
terminal is the product of theirs. -/
theorem trace_mul (G : MultiGraph (Fin k ⊕ V) E) (hG : Nonempty (TerminalDrawing G))
    (side : Fin k ⊕ V → Fin 2) (s : Fin 2) (hbip : ∀ e, side (G.src e) ≠ side (G.dst e))
    (hterm : ∀ t, side (.inl t) = s) {Z₁ Z₂ : Fin k ⊕ V → ZMod 2}
    (h₁ : IsHarmonic G Z₁) (h₂ : IsHarmonic G Z₂)
    (r₁ : ∀ u, side u ≠ s → Z₁ u = 0) (r₂ : ∀ u, side u ≠ s → Z₂ u = 0) :
    ∃ Z : Fin k ⊕ V → ZMod 2, IsHarmonic G Z ∧ (∀ u, side u ≠ s → Z u = 0) ∧
      ∀ t, Z (.inl t) = Z₁ (.inl t) * Z₂ (.inl t) := by
  let A := closedApex G side s hbip hterm
  have rowExt : ∀ Zi : Fin k ⊕ V → ZMod 2, (∀ u, side u ≠ s → Zi u = 0) →
      ∀ w, ¬ A.row w → ext Zi w = 0 := by
    intro Zi r w hw
    rcases w with i | t | v | u | t
    · rfl
    · exact r _ hw
    · exact r _ hw
    · rfl
    · rfl
  obtain ⟨Z, hZ, hrow, hz, hτ⟩ := exists_harmonic_mul (closed_isPlane G hG) A
    ((isHarmonic_closed_ext_iff G Z₁).mpr h₁) ((isHarmonic_closed_ext_iff G Z₂).mpr h₂)
    (rowExt _ r₁) (rowExt _ r₂) rfl rfl
  have hext : ext (fun u => Z (φG u)) = Z := by
    funext w
    rcases w with i | t | v | u | t
    · exact i.elim0
    · rfl
    · rfl
    · cases u; exact hz.symm
    · exact (hrow _ id).symm
  refine ⟨fun u => Z (φG u), ?_, fun u hu => hrow _ ((closedRow_φG side s u).not.mpr hu),
    fun t => hτ t⟩
  rw [← isHarmonic_closed_ext_iff, hext]
  exact hZ

/-! ### In terms of columns -/

/-- Every column (a vertex off the side `s`) has an even number of edges into `Z`, counted
over the edge ends at the column. -/
def ColumnsEven (G : MultiGraph (Fin k ⊕ V) E) (side : Fin k ⊕ V → Fin 2) (s : Fin 2)
    (Z : Fin k ⊕ V → ZMod 2) : Prop :=
  ∀ c, side c ≠ s → ∑ e, ((if G.src e = c then Z (G.dst e) else 0) +
    (if G.dst e = c then Z (G.src e) else 0)) = 0

/-- **An admissible vector** of a gadget with sides: it vanishes off the side `s`, and every
column has an even number of edges into it. -/
def IsAdmissible (G : MultiGraph (Fin k ⊕ V) E) (side : Fin k ⊕ V → Fin 2) (s : Fin 2)
    (Z : Fin k ⊕ V → ZMod 2) : Prop :=
  (∀ u, side u ≠ s → Z u = 0) ∧ ColumnsEven G side s Z

omit [Fintype V] in
open scoped Classical in
/-- With every edge joining the two sides and every vertex of even degree, a vector vanishing
off the side `s` is harmonic exactly when every column has an even number of edges into it. -/
theorem isHarmonic_iff_columnsEven (G : MultiGraph (Fin k ⊕ V) E) (side : Fin k ⊕ V → Fin 2)
    (s : Fin 2) (hbip : ∀ e, side (G.src e) ≠ side (G.dst e))
    (heven : ∀ u, Even (vertexDegree G u)) {Z : Fin k ⊕ V → ZMod 2}
    (hZ : ∀ u, side u ≠ s → Z u = 0) : IsHarmonic G Z ↔ ColumnsEven G side s Z := by
  have deg : ∀ v, ∑ e, ends G e v = 0 := by
    intro v
    have h := (ZMod.natCast_eq_zero_iff_even).mpr (heven v)
    rw [vertexDegree_eq_sum, Nat.cast_sum] at h
    rw [← h]
    refine Finset.sum_congr rfl fun e _ => ?_
    simp only [ends, Nat.cast_add, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
  have term : ∀ v e, ends G e v * (Z (G.src e) + Z (G.dst e)) =
      if side v = s then ends G e v * Z v else
        (if G.src e = v then Z (G.dst e) else 0) + (if G.dst e = v then Z (G.src e) else 0) := by
    intro v e
    have hne := hbip e
    by_cases hs : G.src e = v <;> by_cases hd : G.dst e = v
    · exact absurd (by rw [hs, hd]) hne
    · subst hs
      have e1 : ends G e (G.src e) = 1 := by simp [ends, hd]
      rw [e1, one_mul]
      by_cases hv : side (G.src e) = s
      · rw [ite_eq_left hv, one_mul, hZ (G.dst e) (fun h => hne (hv.trans h.symm)), add_zero]
      · rw [ite_eq_right hv, hZ _ hv, zero_add, ite_eq_left rfl, ite_eq_right hd, add_zero]
    · subst hd
      have e1 : ends G e (G.dst e) = 1 := by simp [ends, hs]
      rw [e1, one_mul]
      by_cases hv : side (G.dst e) = s
      · rw [ite_eq_left hv, one_mul, hZ (G.src e) (fun h => hne (h.trans hv.symm)), zero_add]
      · rw [ite_eq_right hv, hZ _ hv, add_zero, ite_eq_left rfl, ite_eq_right hs, zero_add]
    · have e0 : ends G e v = 0 := by simp [ends, hs, hd]
      rw [e0, zero_mul, ite_eq_right hs, ite_eq_right hd, add_zero]
      split_ifs <;> simp
  constructor
  · intro h c hc
    have := congrFun h c
    simp only [laplacian, term, ite_eq_right hc] at this
    exact this
  · intro h
    funext v
    simp only [laplacian, Pi.zero_apply]
    by_cases hv : side v = s
    · simp only [term, ite_eq_left hv, ← Finset.sum_mul, deg, zero_mul]
    · simp only [term, ite_eq_right hv]
      exact h v hv

/-- **The product of two traces is a trace**, for admissible vectors of a plane gadget whose
edges join the two sides, whose terminals are all on the side `s` and whose vertices all have
even degree. -/
theorem admissible_trace_mul (G : MultiGraph (Fin k ⊕ V) E) (hG : Nonempty (TerminalDrawing G))
    (side : Fin k ⊕ V → Fin 2) (s : Fin 2) (hbip : ∀ e, side (G.src e) ≠ side (G.dst e))
    (hterm : ∀ t, side (.inl t) = s) (heven : ∀ u, Even (vertexDegree G u))
    {Z₁ Z₂ : Fin k ⊕ V → ZMod 2} (h₁ : IsAdmissible G side s Z₁) (h₂ : IsAdmissible G side s Z₂) :
    ∃ Z : Fin k ⊕ V → ZMod 2, IsAdmissible G side s Z ∧
      ∀ t, Z (.inl t) = Z₁ (.inl t) * Z₂ (.inl t) := by
  obtain ⟨Z, hZ, hrow, hτ⟩ := trace_mul G hG side s hbip hterm
    ((isHarmonic_iff_columnsEven G side s hbip heven h₁.1).mpr h₁.2)
    ((isHarmonic_iff_columnsEven G side s hbip heven h₂.1).mpr h₂.2) h₁.1 h₂.1
  exact ⟨Z, ⟨hrow, (isHarmonic_iff_columnsEven G side s hbip heven hrow).mp hZ⟩, hτ⟩

end SymPlGH.Paper.EvenWeights
