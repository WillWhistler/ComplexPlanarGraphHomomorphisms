module

public import SymPlGH.Paper.SortedDiamond
public import SymPlGH.Problem.TypedBoundaryPadding

@[expose] public section

attribute [local simp] Function.swap

/-!
# Gadgets with neutral terminals, bipartite kind, and the diamond

Lemma 9.7(i), bipartite kind, with the hypothesis as printed.

Let `B` be a bipartite twinned Hadamard matrix, read in `ℂ` through a
periodic lift with scalar `c`, phases `θ` and Hadamard core `H`, and let `h` be
a period of the lift. Every entry of the double table of `B` is
`c θ(u) θ(v) H(a(u), a(v))`, with `H` extended by zero between two colours of
one side. On a gadget the phases regroup by vertex, each to the power of the
degree of its vertex. So the value at terminal colours `x` depends on `x` only
through the twin classes and the phases `θ(x_i) ^ deg i`
(`map_typedValue_eq_of_classes`). When the degree of every terminal is
divisible by `h`, those phase powers are `1`, and the value depends on the twin
classes of the terminals only (`map_typedValue_neutral`).

`box_diamond_neutral` combines this with `box_diamond_classes`: if the two
terminals of a gadget with two right terminals are neutral, its value is `Y` on
twin classes for some `Y`. The box (the four-cycle with two conjugate edges
drawn around the gadget) is then a gadget with two left terminals, and its
value is `t'^2 c^{2h} ◇(Y)` on twin classes.
-/

noncomputable section

namespace SymPlGH.Hardness.Sorted.PumpOne

open PlanarHom SymPlGH SymPlGH.FiniteType SymPlGH.Assembly
open scoped BigOperators Classical

/-- On a graph, an edge table of the form `s φ(u) φ(v) H(κ(u), κ(v))` gives
the same product over the edges at two colourings with the same classes `κ`
and the same powers `φ ^ deg` at every vertex. -/
theorem prod_edges_eq_of_classes {W E C D : Type} [Fintype W] [Fintype E]
    (G : MultiGraph W E) (A : C → C → ℂ) (s : ℂ) (φ : C → ℂ) (Hc : D → D → ℂ) (κ : C → D)
    (hA : ∀ u v, A u v = s * φ u * φ v * Hc (κ u) (κ v)) (g g' : W → C)
    (hκ : ∀ w, κ (g w) = κ (g' w)) (hφ : ∀ w, φ (g w) ^ G.degree w = φ (g' w) ^ G.degree w) :
    ∏ e, A (g (G.src e)) (g (G.dst e)) = ∏ e, A (g' (G.src e)) (g' (G.dst e)) := by
  have split (g : W → C) : ∏ e, A (g (G.src e)) (g (G.dst e)) =
      (∏ _e : E, s) * (∏ w, φ (g w) ^ G.degree w) *
        ∏ e, Hc (κ (g (G.src e))) (κ (g (G.dst e))) := by
    rw [G.prod_pow_degree (fun w => φ (g w)), ← Finset.prod_mul_distrib,
      ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun e _ => ?_
    rw [hA]
    ring
  rw [split g, split g', Finset.prod_congr rfl fun w _ => hφ w]
  simp only [hκ]

variable {K : Type} [Field K] {l r : ℕ} {B : Matrix (Fin l) (Fin r) K} {ι : K →+* ℂ}

/-- The phase of a colour of either side. -/
def sidePhase (L : PeriodicLift fun x y => ι (B x y)) : Fin l ⊕ Fin r → ℂ :=
  Sum.elim L.rowPhase L.colPhase

/-- The twin class of a colour of either side. -/
def sideClass (L : PeriodicLift fun x y => ι (B x y)) : Fin l ⊕ Fin r → Fin L.order ⊕ Fin L.order :=
  Sum.map L.rowClass L.colClass

/-- The Hadamard core on the classes of both sides, zero within a side. -/
def sideCore (L : PeriodicLift fun x y => ι (B x y)) :
    Fin L.order ⊕ Fin L.order → Fin L.order ⊕ Fin L.order → ℂ :=
  Matrix.fromBlocks 0 L.core (Matrix.transpose L.core) 0

/-- Every entry of the double table is `c θ(u) θ(v) H(a(u), a(v))`. -/
theorem map_doubleTable (L : PeriodicLift fun x y => ι (B x y)) (u v : Fin l ⊕ Fin r) :
    ι (doubleTable B u v) = L.scale * sidePhase L u * sidePhase L v *
      sideCore L (sideClass L u) (sideClass L v) := by
  rcases u with x | y <;> rcases v with x' | y'
  · simp [doubleTable, sideCore, sideClass]
  · simp only [doubleTable, Matrix.fromBlocks_apply₁₂, sidePhase, sideClass, sideCore,
      Sum.elim_inl, Sum.elim_inr, Sum.map_inl, Sum.map_inr]
    exact L.entry x y'
  · simp only [doubleTable, Matrix.fromBlocks_apply₂₁, Matrix.transpose_apply, sidePhase,
      sideClass, sideCore, Sum.elim_inl, Sum.elim_inr, Sum.map_inl, Sum.map_inr]
    rw [L.entry x' y]
    ring
  · simp [doubleTable, sideCore, sideClass]

/-- **The value of a gadget depends on the terminal colours only through their
twin classes and the phase powers `θ(x_i) ^ deg i`.** -/
theorem map_typedValue_eq_of_classes (L : PeriodicLift fun x y => ι (B x y)) {n : ℕ}
    {V E : Type} [Fintype V] [Fintype E] (G : MultiGraph (Fin n ⊕ V) E)
    (sort : Fin n ⊕ V → Fin 2) (x x' : Fin n → Fin l ⊕ Fin r)
    (fits : ∀ i, shoreOf (x i) = sort (.inl i)) (fits' : ∀ i, shoreOf (x' i) = sort (.inl i))
    (classes : ∀ i, sideClass L (x i) = sideClass L (x' i))
    (phases : ∀ i, sidePhase L (x i) ^ G.degree (.inl i) =
      sidePhase L (x' i) ^ G.degree (.inl i)) :
    ι (typedBoundaryGraphValue G (fun _ => doubleTable B) shoreOf sort x) =
      ι (typedBoundaryGraphValue G (fun _ => doubleTable B) shoreOf sort x') := by
  rw [typedBoundaryGraphValue_eq_pinned G _ shoreOf sort x fits,
    typedBoundaryGraphValue_eq_pinned G _ shoreOf sort x' fits', map_sum, map_sum]
  refine Finset.sum_congr rfl fun f _ => ?_
  simp only [map_mul, map_prod]
  congr 1
  refine prod_edges_eq_of_classes G (fun u v => ι (doubleTable B u v)) L.scale (sidePhase L)
    (sideCore L) (sideClass L) (map_doubleTable L) _ _ ?_ ?_
  · rintro (i | v)
    · exact classes i
    · rfl
  · rintro (i | v)
    · exact phases i
    · rfl

/-- **A gadget with neutral terminals**: if the degree of every terminal is
divisible by a period `h`, the value depends on the twin classes of the
terminal colours only. -/
theorem map_typedValue_neutral (L : PeriodicLift fun x y => ι (B x y)) {h : ℕ}
    (hper : L.IsPeriod h) {n : ℕ} {V E : Type} [Fintype V] [Fintype E]
    (G : MultiGraph (Fin n ⊕ V) E) (sort : Fin n ⊕ V → Fin 2)
    (neutral : ∀ i, h ∣ G.degree (.inl i)) (x x' : Fin n → Fin l ⊕ Fin r)
    (fits : ∀ i, shoreOf (x i) = sort (.inl i)) (fits' : ∀ i, shoreOf (x' i) = sort (.inl i))
    (classes : ∀ i, sideClass L (x i) = sideClass L (x' i)) :
    ι (typedBoundaryGraphValue G (fun _ => doubleTable B) shoreOf sort x) =
      ι (typedBoundaryGraphValue G (fun _ => doubleTable B) shoreOf sort x') := by
  have one (u : Fin l ⊕ Fin r) (i : Fin n) : sidePhase L u ^ G.degree (.inl i) = 1 := by
    obtain ⟨k, hk⟩ := neutral i
    rw [hk, pow_mul]
    rcases u with x | y
    · rw [show sidePhase L (.inl x) = L.rowPhase x from rfl, hper.rowPhase_pow, one_pow]
    · rw [show sidePhase L (.inr y) = L.colPhase y from rfl, hper.colPhase_pow, one_pow]
  exact map_typedValue_eq_of_classes L G sort x x' fits fits' classes
    fun i => by rw [one, one]

/-- **The diamond of a gadget with neutral terminals, bipartite kind**
(Lemma 9.7(i)). Let `L` be a periodic lift of `B` read through `ι`, `h` a
period of it, and `X` the value of a plane gadget with two right terminals,
both of degree divisible by `h`. Then `X` is a matrix `Y` on twin classes, the
box of `X` (the four-cycle with the conjugate edges `x' y`, `x y'` drawn around
the gadget) is the value of a gadget with two left terminals, and on twin
classes it is `t'^2 c^{2h} ◇(Y)`, where `t'` is the number of colours of a right
twin class and `c` the scalar. -/
theorem box_diamond_neutral (L : PeriodicLift fun x y => ι (B x y)) {h : ℕ}
    (hper : L.IsPeriod h) {V E : Type} [Fintype V] [Fintype E] (G : MultiGraph (Fin 2 ⊕ V) E)
    (drawing : Nonempty (OrderedBoundaryDrawing G)) (sort : V → Fin 2)
    (neutral : ∀ i, h ∣ G.degree (.inl i)) :
    let X := typedBoundaryGraphValue G (fun _ => doubleTable B) shoreOf (Sum.elim ![1, 1] sort)
    box B 1 1 (h - 1) (h - 1) 1 X ∈ sortedMarkedTensors B ![0, 0] ∧
    ∃ Y : Matrix (Fin L.order) (Fin L.order) ℂ,
      (∀ y y', ι (X ![.inr y, .inr y']) = Y (L.colClass y) (L.colClass y')) ∧
      ∀ x x', ι (box B 1 1 (h - 1) (h - 1) 1 X ![.inl x, .inl x']) =
        (L.colSize : ℂ) ^ 2 * L.scale ^ (2 * h) *
          coreDiamond L.core Y (L.rowClass x) (L.rowClass x') := by
  intro X
  have hX : X ∈ sortedMarkedTensors B ![1, 1] := ⟨V, E, inferInstance, inferInstance, G, drawing,
    sort, rfl⟩
  have onto : Function.Surjective L.colClass := fun b => by
    have : 0 < Fintype.card {y // L.colClass y = b} := (L.col_card b).symm ▸ L.colSize_pos
    obtain ⟨⟨y, hy⟩⟩ := Fintype.card_pos_iff.mp this
    exact ⟨y, hy⟩
  let sec := Function.surjInv onto
  let Y : Matrix (Fin L.order) (Fin L.order) ℂ := fun b b' => ι (X ![.inr (sec b), .inr (sec b')])
  have fitsR (y y' : Fin r) (i : Fin 2) :
      shoreOf ((![.inr y, .inr y'] : Fin 2 → Fin l ⊕ Fin r) i) =
        Sum.elim (![1, 1] : Fin 2 → Fin 2) sort (.inl i) := by
    fin_cases i <;> rfl
  have classes (y y' : Fin r) : ι (X ![.inr y, .inr y']) = Y (L.colClass y) (L.colClass y') := by
    refine map_typedValue_neutral L hper G _ neutral _ _ (fitsR y y') (fitsR _ _) fun i => ?_
    fin_cases i
    · exact congrArg Sum.inr (Function.surjInv_eq onto _).symm
    · exact congrArg Sum.inr (Function.surjInv_eq onto _).symm
  obtain ⟨mem, value⟩ := box_diamond_classes L hper hX Y classes
  exact ⟨mem, Y, classes, value⟩

end SymPlGH.Hardness.Sorted.PumpOne
