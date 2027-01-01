module

public import SymPlGH.Paper.OpeningTorsion
public import SymPlGH.Paper.Statement.Gadget
public import SymPlGH.FiniteType.Sheet

/-!
# Finite type of a bipartite block: torsion at two terminals of either side

Let `B` be a bipartite block of finite type.

* Every gadget with sides whose two terminals lie on one side, the row side or the
  column side, has a torsion value (`sorted_twoTerminal_torsion`). Thickening: `k`
  copies of such a gadget in `k` strips between the two terminals form a gadget with
  sides with the same sides at its terminals, whose value is the `k`-th entrywise
  power; finitely many lines of these powers make the value torsion. Read on the
  colours of the side, this is `rowTensor_hasTorsionRatios` on the row side and
  `colTensor_hasTorsionRatios` on the column side. The same holds in the vocabulary of
  the public statement (`FiniteTypeBlock.twoTerminal_torsion`).
* For every `h`, the two-terminal tables of connected gadgets with two distinct
  terminals on the column side, both of degree exactly `h`, read on column colours,
  are torsion (`sortedColExactFlat_of_frt`); the row side is
  `EdgeProblem.exactFlat_of_frt`.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Paper.OpeningTorsion

open PlanarHom SymPlGH SymPlGH.FiniteType SymPlGH.Assembly
open scoped Classical

section Sorted

variable {L R K : Type} [Fintype L] [Fintype R] [Field K]

theorem sideTensors_rotate (B : Matrix L R K) (s : Fin 2) {a : ℕ}
    {f : (Fin (a + 2) → L ⊕ R) → K} (hf : f ∈ sideTensors B s (a + 2)) :
    (fun p => f (p ∘ finRotate (a + 2))) ∈ sideTensors B s (a + 2) := by
  obtain ⟨V, E, _, _, G, ⟨D⟩, sort, rfl⟩ := hf
  exact sideTensors_portMap B s G (cyclicBoundaryGraph G) ⟨D.rotateCut⟩ (finRotate (a + 2))
    (finRotate (a + 2)).surjective (fun _ => rfl) (fun _ => rfl) sort

theorem sideTensors_reflect (B : Matrix L R K) (s : Fin 2) {a : ℕ}
    {f : (Fin a → L ⊕ R) → K} (hf : f ∈ sideTensors B s a) :
    (fun p => f (p ∘ Fin.rev)) ∈ sideTensors B s a := by
  obtain ⟨V, E, _, _, G, ⟨D⟩, sort, rfl⟩ := hf
  exact sideTensors_portMap B s G (reflectedBoundaryGraph G) ⟨D.reflectBoundary⟩ Fin.rev
    Fin.rev_surjective (fun _ => rfl) (fun _ => rfl) sort

/-- Pointwise products of two-terminal values with both terminals on the side `s`. -/
theorem sideTensors_mul_two (B : Matrix L R K) (s : Fin 2) {f g : (Fin 2 → L ⊕ R) → K}
    (hf : f ∈ sideTensors B s 2) (hg : g ∈ sideTensors B s 2) :
    (fun x => f x * g x) ∈ sideTensors B s 2 := by
  have h1 := sideTensors_juxtaposeRev B s hf hg
  have h2 := sideTensors_rotate (a := 2) B s h1
  have h3 := sideTensors_gather (a := 2) (b := 1) B s h2
  have h4 := sideTensors_rotate (a := 1) B s h3
  have h5 := sideTensors_gather (a := 1) (b := 1) B s h4
  have h6 := sideTensors_reflect B s h5
  convert h6 using 1
  funext x
  congr 1
  · congr 1
    funext i
    fin_cases i <;> rfl
  · congr 1
    funext i
    fin_cases i <;> rfl

theorem sideTensors_pow_two (B : Matrix L R K) (s : Fin 2) {f : (Fin 2 → L ⊕ R) → K}
    (hf : f ∈ sideTensors B s 2) : ∀ j : ℕ, (fun x => f x ^ (j + 1)) ∈ sideTensors B s 2
  | 0 => by simpa using hf
  | j + 1 => by
    have := sideTensors_mul_two B s (sideTensors_pow_two B s hf j) hf
    simpa only [← pow_succ] using this

/-- **Finite type gives torsion at two terminals of one side, bipartite kind**: the
two terminals both on the row side or both on the column side. -/
theorem sorted_twoTerminal_torsion (B : Matrix L R K) (hB : SortedFRT B) (s : Fin 2) :
    ∀ f ∈ sortedMarkedTensors B (fun _ : Fin 2 => s), HasTorsionRatios f := by
  intro f hf
  apply hasTorsionRatios_of_finite_powerRays
  apply ((sortedFRT_iff_distinct B).mp hB 2 (fun _ => s)).subset
  rintro r ⟨_, ⟨j, rfl⟩, rfl⟩
  exact ⟨_, sideTensors_pow_two B s hf j, rfl⟩

/-- **Torsion at two column terminals**: under finite type of the block, the value of a
gadget with sides with both terminals on the column side, read on pairs of column
colours, is torsion. The row form is `rowTensor_hasTorsionRatios`. -/
theorem colTensor_hasTorsionRatios (B : Matrix L R K) (frt : SortedFRT B)
    {f : (Fin 2 → L ⊕ R) → K} (hf : f ∈ sortedMarkedTensors B (fun _ : Fin 2 => (1 : Fin 2))) :
    HasTorsionRatios fun p : R × R => f ![Sum.inr p.1, Sum.inr p.2] := by
  intro i j hi hj
  exact sorted_twoTerminal_torsion B frt 1 f hf _ _ hi hj

/-- Sorted two-terminal tables at two distinct column-side terminals, each of degree
exactly `h`, of a connected gadget, read on column colours. -/
def sortedColExactTables (B : Matrix L R K) (h : ℕ) : Set (Matrix R R K) :=
  {t | ∃ (V E : Type) (_ : Fintype V) (_ : Fintype E) (G : MultiGraph (Fin 2 ⊕ V) E),
    Nonempty (OrderedBoundaryDrawing G) ∧ GraphConnected G ∧ (∀ i, G.degree (.inl i) = h) ∧
      ∃ sort : V → Fin 2, t = Matrix.of fun x y =>
        typedBoundaryGraphValue G (fun _ => doubleTable B) shoreOf
          (Sum.elim (fun _ => 1) sort) ![Sum.inr x, Sum.inr y]}

/-- Torsion of the tables at connected, cofacial, distinct column-side terminals of degree
exactly `h`. -/
def SortedColExactFlat (B : Matrix L R K) (h : ℕ) : Prop :=
  ∀ t ∈ sortedColExactTables B h, HasTorsionRatios (fun p : R × R => t p.1 p.2)

/-- **Finite type gives torsion at two column terminals of degree exactly `h`**, for every
`h`: the column form of `sortedExactFlat_of_frt`. -/
theorem sortedColExactFlat_of_frt (B : Matrix L R K) (h : ℕ) (frt : SortedFRT B) :
    SortedColExactFlat B h := by
  rintro t ⟨V, E, _, _, G, hD, -, -, sort, rfl⟩
  exact colTensor_hasTorsionRatios B frt ⟨V, E, inferInstance, inferInstance, G, hD, sort, rfl⟩

/-- **The column side of an edge problem in sorted mode**: finite type gives, for every
`h`, torsion of the tables at two connected column-side terminals of degree exactly `h`. -/
theorem sortedEdgeProblem_colExactFlat_of_frt
    (F : PlanarCounting.Statement.ExactFieldPresentation) {l r : ℕ}
    (B : Fin l → Fin r → F.K) (h : ℕ)
    (frt : (EdgeProblem.sorted F B).FRT) :
    SortedColExactFlat (Matrix.of B) h :=
  sortedColExactFlat_of_frt _ h frt

end Sorted

end SymPlGH.Paper.OpeningTorsion

namespace SymPlGH.Paper

open PlanarCounting.Statement

variable {K : Type} [Field K] {L R : Type} [Fintype L] [Fintype R]

/-- The library's ordered boundary graph with the incidences of a gadget. -/
private def sidedLibGraph {n : ℕ} {V E : Type} (G : MultiGraph (Fin n ⊕ V) E) :
    PlanarHom.MultiGraph (Fin n ⊕ V) E :=
  ⟨G.src, G.dst⟩

/-- A terminal drawing is an ordered boundary drawing of the library. -/
private def sidedLibDrawing {n : ℕ} {V E : Type} {G : MultiGraph (Fin n ⊕ V) E}
    (d : TerminalDrawing G) : SymPlGH.OrderedBoundaryDrawing (sidedLibGraph G) where
  drawing :=
    { point := d.drawing.point
      point_injective := d.drawing.point_injective
      curve := d.drawing.curve
      curve_zero := d.drawing.curve_zero
      curve_one := d.drawing.curve_one
      interior_injective := d.drawing.interior_injective
      interior_avoids := d.drawing.interior_avoids }
  boundaryAxis := d.terminal_axis
  boundaryOrder := d.terminal_order
  privateVertices := d.inner_above
  privateCurves := d.curve_above

/-- Every gadget value of a bipartite block is a sorted tensor of the library with the
same shores. -/
theorem blockGadgetValues_subset_sortedMarkedTensors (B : Matrix L R K) {m : ℕ}
    (word : Fin m → Fin 2) :
    blockGadgetValues B word ⊆ SymPlGH.FiniteType.sortedMarkedTensors B word := by
  rintro _ ⟨V, E, _, _, G, ⟨d⟩, sort, rfl⟩
  refine ⟨V, E, inferInstance, inferInstance, sidedLibGraph G, ⟨sidedLibDrawing d⟩, sort, ?_⟩
  funext x
  rw [SymPlGH.typedBoundaryGraphValue_eq_taggedSum]
  unfold blockGadgetValue
  refine Finset.sum_congr (congrArg (@Finset.univ _) (Subsingleton.elim _ _)) fun f _ => ?_
  congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  by_cases same : f.val (.inl i) = x i <;> simp [same]

/-- **Finite type of a bipartite block gives torsion at two terminals of one side**: every
gadget with sides whose two terminals lie on one side, row or column, has a torsion
value. -/
theorem FiniteTypeBlock.twoTerminal_torsion {B : Matrix L R K} (hB : FiniteTypeBlock B)
    (s : Fin 2) : ∀ f ∈ blockGadgetValues B (fun _ : Fin 2 => s), HasTorsionRatios f :=
  fun f hf => SymPlGH.Paper.OpeningTorsion.sorted_twoTerminal_torsion B
    ((finiteTypeBlock_iff_sortedFRT B).mp hB) s f
    (blockGadgetValues_subset_sortedMarkedTensors B _ hf)

/-- **Finite type of a bipartite block gives torsion at one terminal of either side**, in
the vocabulary of the public statement. -/
theorem FiniteTypeBlock.oneTerminal_torsion {B : Matrix L R K} (hB : FiniteTypeBlock B)
    (s : Fin 2) : ∀ f ∈ blockGadgetValues B (fun _ : Fin 1 => s), HasTorsionRatios f :=
  fun f hf => SymPlGH.Paper.OpeningTorsion.sorted_oneTerminal_torsion B
    ((finiteTypeBlock_iff_sortedFRT B).mp hB) s f
    (blockGadgetValues_subset_sortedMarkedTensors B _ hf)

end SymPlGH.Paper

end
