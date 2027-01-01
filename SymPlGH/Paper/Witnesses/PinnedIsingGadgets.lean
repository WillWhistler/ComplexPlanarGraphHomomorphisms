module

public import SymPlGH.Paper.Witnesses.PinnedIsingSites
public import SymPlGH.Paper.Witnesses.PinnedFormula

/-!
# Pins as edges of four Ising weights

Section 48 and Theorem 4.1. The pinned Ising sum
`I(G, S; κ | σ|_P = τ)` (`pinnedSiteIsingSum`) is a constant times a plain
Ising sum with sign insertions whose edge weights lie in `{κ, 0, 2, -1/2}`:

* every pinned vertex gets a spoke from a new centre spin, carrying the point
  indicator of its pinned spin (`pinnedSiteIsingSum_eq_star`);
* every edge is subdivided (`subdivideAll_tableIsingSum`). An old edge gets
  the halves `κ` and `0`, whose path has the table `(1, κ)`. A spoke to a
  vertex pinned to `0` gets the halves `0` and `0`, with table `(1, 0)`. A
  spoke to a vertex pinned to `1` gets the halves `2` and `-1/2`, with table
  `(0, 3/2)` (`pinnedSiteIsingSum_eq_gadget`).

Subdividing every edge keeps a plane graph plane. Together with the planarity
of the star over the pins of one face, `fp_labelSiteIsingValue` with the four
weights `![κ, 0, 2, -1/2]` then evaluates the pinned sum.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Paper.Witnesses

open PlanarCounting.Statement
open scoped BigOperators

variable {K : Type} [Field K]

@[simp] theorem siteSign_false (c : Fin 2) : (siteSign false c : K) = 1 := by
  simp [siteSign]

/-! ### Subdividing every edge -/

section Subdivide

variable {W F : Type} [Fintype W] [Fintype F] [DecidableEq W] [DecidableEq F]

/-- Subdivide every edge `f` of `H` by a new vertex `inr f`: the half
`(f, false)` runs from the old source to the new vertex, the half `(f, true)`
from the new vertex to the old target. -/
def subdivideAll (H : MultiGraph W F) : MultiGraph (W ⊕ F) (F × Bool) where
  src p := if p.2 then Sum.inr p.1 else Sum.inl (H.src p.1)
  dst p := if p.2 then Sum.inl (H.dst p.1) else Sum.inr p.1

/-- The new vertices of a subdivision are not sites. -/
def subdivideSites (sites : W → Bool) : W ⊕ F → Bool :=
  Sum.elim sites (fun _ => false)

/-- The tables of the two halves of every edge. -/
def halvesTable (ta tb : F → Fin 2 → K) (p : F × Bool) : Fin 2 → K :=
  if p.2 then tb p.1 else ta p.1

/-- The table of a two-edge path with tables `a` and `b`. -/
def pathIsingTable (a b : Fin 2 → K) (d : Fin 2) : K :=
  ∑ m, a m * b (m + d)

theorem sum_path_shift (a b : Fin 2 → K) (x y : Fin 2) :
    ∑ m, b (m + y) * a (x + m) = pathIsingTable a b (x + y) := by
  unfold pathIsingTable
  fin_cases x <;> fin_cases y <;> simp [Fin.sum_univ_two] <;> ring

/-- **Subdivision.** The Ising sum on the subdivided graph is the Ising sum
on `H` with the path table on every edge. -/
theorem subdivideAll_tableIsingSum (H : MultiGraph W F) (ta tb : F → Fin 2 → K)
    (sites : W → Bool) :
    tableIsingSum (subdivideAll H) (halvesTable ta tb) (subdivideSites sites) =
      tableIsingSum H (fun f => pathIsingTable (ta f) (tb f)) sites := by
  unfold tableIsingSum
  rw [Fintype.sum_equiv (Equiv.sumArrowEquivProdArrow W F (Fin 2)) _
    (fun p : (W → Fin 2) × (F → Fin 2) => (∏ v, siteSign (sites v) (p.1 v)) *
      ∏ f, (tb f (p.2 f + p.1 (H.dst f)) * ta f (p.1 (H.src f) + p.2 f))) (fun σ => ?_),
    Fintype.sum_prod_type]
  · refine Finset.sum_congr rfl fun σ _ => ?_
    dsimp only
    rw [← Finset.mul_sum]
    congr 1
    rw [Finset.prod_congr rfl fun f _ => (sum_path_shift (ta f) (tb f) _ _).symm,
      Fintype.prod_sum]
  · simp only [Fintype.prod_sum_type, Fintype.prod_prod_type, Fintype.prod_bool, subdivideSites,
      subdivideAll, halvesTable, Sum.elim_inl, Sum.elim_inr, siteSign_false,
      Finset.prod_const_one, mul_one, ↓reduceIte, Bool.false_eq_true]
    rfl

/-- Scaling the tables of the edges scales the sum by the product of the
factors. -/
theorem tableIsingSum_smul {V E : Type} [Fintype V] [Fintype E] [DecidableEq V]
    (G : MultiGraph V E) (c : E → K) (table : E → Fin 2 → K) (sites : V → Bool) :
    tableIsingSum G (fun e d => c e * table e d) sites =
      (∏ e, c e) * tableIsingSum G table sites := by
  unfold tableIsingSum
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [Finset.prod_mul_distrib]
  ring

end Subdivide

/-! ### Pins as a star -/

section Star

variable [CharZero K] {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]

/-- The sites at free vertices. -/
def freeSites (sites : V → Bool) (pins : V → Option Bool) (v : V) : Bool :=
  sites v && (pins v).isNone

/-- The point indicator of the bit `b` as an edge table on a spoke. -/
def pointTable (b : Bool) (d : Fin 2) : K :=
  if decide (d = 1) = b then 1 else 0

/-- The edge table of coupling `κ`. -/
def isingTable (κ : K) (d : Fin 2) : K :=
  if d = 0 then 1 else κ

/-- The pinned vertices are the distinct vertices `spoke p`, pinned to the bit
`bit p`. -/
structure SpokeFamily (pins : V → Option Bool) (P : Type) where
  spoke : P → V
  bit : P → Bool
  injective : Function.Injective spoke
  pinned : ∀ p, pins (spoke p) = some (bit p)
  free : ∀ v, (∀ p, spoke p ≠ v) → pins v = none

omit [CharZero K] [Fintype E] [DecidableEq E] in
theorem pinnedSiteWeight_split (sites : V → Bool) (pins : V → Option Bool) {P : Type}
    [Fintype P] (S : SpokeFamily pins P) (σ : V → Fin 2) :
    (∏ v, (pinnedSiteWeight (sites v) (pins v) (σ v) : K)) =
      (∏ v, siteSign (freeSites sites pins v) (σ v)) *
        ∏ p, pointTable (S.bit p) (σ (S.spoke p)) := by
  classical
  have himg : (∏ p, (pointTable (S.bit p) (σ (S.spoke p)) : K)) =
      ∏ v, if (pins v).isSome = true then pointTable ((pins v).getD false) (σ v) else 1 := by
    rw [← Finset.prod_filter]
    have hfil : Finset.univ.filter (fun v => (pins v).isSome = true) =
        Finset.univ.image S.spoke := by
      ext v
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      constructor
      · intro h
        by_contra hne
        push Not at hne
        rw [S.free v hne] at h
        exact absurd h (by simp)
      · rintro ⟨p, rfl⟩
        simp [S.pinned]
    rw [hfil, Finset.prod_image fun a _ b _ h => S.injective h]
    exact Finset.prod_congr rfl fun p _ => by simp [S.pinned]
  rw [himg, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun v _ => ?_
  rcases hv : pins v with _ | b
  · rcases Fin.exists_fin_two.mp ⟨σ v, rfl⟩ with h | h <;> rw [h] <;> cases hs : sites v <;>
      simp [pinnedSiteWeight, pinnedBitWeight, freeSites, siteSign, hv, hs]
  · simp [pinnedSiteWeight, pinnedBitWeight, freeSites, siteSign, pointTable, hv]

omit [DecidableEq E] in
/-- **Pins by a star spin** (Theorem 5.1). The pinned Ising sum is half
the Ising sum on the star of `G` over the pinned vertices: point indicators on
the spokes, coupling `κ` on the old edges, sign insertions at the free sites
and at the centre when their number is odd. -/
theorem pinnedSiteIsingSum_eq_star (G : MultiGraph V E) (κ : K) (sites : V → Bool)
    (pins : V → Option Bool) {P : Type} [Fintype P] (S : SpokeFamily pins P) :
    pinnedSiteIsingSum G κ sites pins =
      (1 / 2 : K) * tableIsingSum (isingStarGraph G S.spoke)
        (Sum.elim (fun _ => isingTable κ) fun p => pointTable (S.bit p))
        (starSites (freeSites sites pins)) := by
  rw [starIsingSum_eq]
  unfold pinnedSiteIsingSum unaryIsingSum
  rw [← mul_assoc, one_div, inv_mul_cancel₀ (two_ne_zero' K), one_mul]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [pinnedSiteWeight_split sites pins S σ]
  have he : (∏ ε, if σ (G.src ε) = σ (G.dst ε) then (1 : K) else κ) =
      ∏ ε, isingTable κ (σ (G.src ε) + σ (G.dst ε)) :=
    Finset.prod_congr rfl fun ε _ => by simp only [isingTable, fin_two_add_eq_zero_iff]
  rw [he]
  ring

end Star

/-! ### Pins as four Ising weights -/

section Gadget

variable [CharZero K] {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]

/-- The weights of the halves: `κ` and `0` on an old edge, `0` and `0` on a
spoke to a vertex pinned to `0`, `2` and `-1/2` on a spoke to a vertex pinned
to `1`. -/
def gadgetWeight {P : Type} (κ : K) (bit : P → Bool) : (E ⊕ P) × Bool → K
  | (Sum.inl _, false) => κ
  | (Sum.inl _, true) => 0
  | (Sum.inr p, false) => if bit p then 2 else 0
  | (Sum.inr p, true) => if bit p then -1 / 2 else 0

/-- The label of a half among the four weights `![κ, 0, 2, -1/2]`. -/
def gadgetLabel {P : Type} (bit : P → Bool) : (E ⊕ P) × Bool → Fin 4
  | (Sum.inl _, false) => 0
  | (Sum.inl _, true) => 1
  | (Sum.inr p, false) => if bit p then 2 else 1
  | (Sum.inr p, true) => if bit p then 3 else 1

omit [CharZero K] [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E] in
theorem gadgetWeight_eq_label {P : Type} (κ : K) (bit : P → Bool) (h : (E ⊕ P) × Bool) :
    gadgetWeight κ bit h = ![κ, 0, 2, -1 / 2] (gadgetLabel bit h) := by
  rcases h with ⟨e | p, _ | _⟩
  · rfl
  · rfl
  · simp only [gadgetWeight, gadgetLabel]
    split <;> rfl
  · simp only [gadgetWeight, gadgetLabel]
    split <;> rfl

/-- The factor of one subdivided spoke: `3/2` for a pin to `1`, `1` for a
pin to `0`. -/
def gadgetFactor (b : Bool) : K :=
  if b then 3 / 2 else 1

omit [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E] in
theorem gadgetFactor_ne_zero (b : Bool) : (gadgetFactor b : K) ≠ 0 := by
  unfold gadgetFactor
  split <;> norm_num

omit [CharZero K] [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E] in
theorem pathIsingTable_old (κ : K) :
    pathIsingTable (isingTable κ) (isingTable 0) = isingTable κ := by
  funext d
  unfold pathIsingTable
  fin_cases d <;> simp [Fin.sum_univ_two, isingTable]

omit [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E] in
theorem pathIsingTable_gadget (b : Bool) :
    pathIsingTable (isingTable (if b then (2 : K) else 0)) (isingTable (if b then -1 / 2 else 0)) =
      fun d => gadgetFactor b * pointTable b d := by
  funext d
  unfold pathIsingTable
  cases b <;> fin_cases d <;>
    simp [Fin.sum_univ_two, isingTable, gadgetFactor, pointTable] <;> norm_num

/-- **Pins as four Ising weights** (Theorems 5.1 and 4.1). The
pinned Ising sum is `1/2 · (2/3)^{#pins to 1}` times the Ising sum on the star
of `G` over the pinned vertices with every edge subdivided; the edge weights
are `κ`, `0`, `2` and `-1/2` (`gadgetWeight`), the sign insertions sit at the
free sites, and at the centre when their number is odd. -/
theorem pinnedSiteIsingSum_eq_gadget (G : MultiGraph V E) (κ : K) (sites : V → Bool)
    (pins : V → Option Bool) {P : Type} [Fintype P] [DecidableEq P] (S : SpokeFamily pins P) :
    pinnedSiteIsingSum G κ sites pins =
      (1 / 2 : K) * (∏ p, gadgetFactor (S.bit p))⁻¹ *
        tableIsingSum (subdivideAll (isingStarGraph G S.spoke))
          (weightTable (gadgetWeight κ S.bit))
          (subdivideSites (starSites (freeSites sites pins))) := by
  have htab : weightTable (gadgetWeight (E := E) κ S.bit) =
      halvesTable (Sum.elim (fun _ => isingTable κ)
          (fun p => isingTable (if S.bit p then (2 : K) else 0)))
        (Sum.elim (fun _ => isingTable 0)
          (fun p => isingTable (if S.bit p then -1 / 2 else 0))) := by
    funext h d
    rcases h with ⟨e | p, _ | _⟩ <;> rfl
  have hpath : (fun f : E ⊕ P => pathIsingTable
        (Sum.elim (fun _ => isingTable κ) (fun p => isingTable (if S.bit p then (2 : K) else 0)) f)
        (Sum.elim (fun _ => isingTable 0) (fun p => isingTable (if S.bit p then -1 / 2 else 0)) f))
            =
      fun f d => Sum.elim (fun _ => (1 : K)) (fun p => gadgetFactor (S.bit p)) f *
        Sum.elim (fun _ => isingTable κ) (fun p => pointTable (S.bit p)) f d := by
    funext f d
    rcases f with e | p
    · simp [pathIsingTable_old]
    · simp only [Sum.elim_inr, pathIsingTable_gadget]
  rw [htab, subdivideAll_tableIsingSum, hpath, tableIsingSum_smul, Fintype.prod_sum_type,
    pinnedSiteIsingSum_eq_star G κ sites pins S]
  simp only [Sum.elim_inl, Sum.elim_inr, Finset.prod_const_one, one_mul]
  have hne : (∏ p, gadgetFactor (S.bit p) : K) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun p _ => gadgetFactor_ne_zero _
  field_simp

end Gadget

end SymPlGH.Paper.Witnesses
