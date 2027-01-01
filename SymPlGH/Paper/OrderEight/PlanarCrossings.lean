module

public import SymPlGH.Paper.OrderEight.Defs
public import SymPlGH.Paper.OrderEight.PlanarPairCounts

/-!
# Harmonic vectors given by strands, and the two planar parities

For a multigraph `G` and `y : V → 𝔽₂`, the cut `δy` is the set of edges whose ends have
different values; `y` is harmonic when every vertex meets an even number of edge ends of `δy`
(a loop is never in a cut). This is the kernel of the Laplacian over `𝔽₂`.

A *strand description* of `G` assigns to each edge an ordered pair of strands, the two branches
of the medial graph through its middle, such that the cuts of the harmonic vectors are exactly
the edge sets `{e : exactly one of the two branches at e lies in 𝒯}` for the sets of strands `𝒯`
(after Shank). Every plane multigraph has one.

From a strand description alone follow the two planar parities:
* for harmonic vectors `y_j`, indexed by a nonempty finite set, the number of edges lying in
  every cut `δy_j` is even; for four vectors this is the parity of `t₄`;
* for three harmonic vectors in the radical of the cut form (each `y` such that `|δr ∩ δy|` is
  divisible by four for every harmonic `r`), `|δy₁ ∩ δy₂ ∩ δy₃|` is divisible by four.

The first uses that two distinct strands cross an even number of times: that number is
`|δσ_P ∩ δσ_{P'}|`, the intersection of a cut with an even subgraph.
-/

@[expose] public section

namespace SymPlGH.Paper.OrderEight

open PlanarCounting.Statement Finset

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]

/-- The cut vector of `y`: the edge `e` lies in `δy` when its ends have different values. -/
def cutVec (G : MultiGraph V E) (y : V → ZMod 2) (e : E) : ZMod 2 :=
  y (G.src e) + y (G.dst e)

/-- A cut meets the cut of a harmonic vector evenly. -/
theorem sum_cutVec_mul_eq_zero (G : MultiGraph V E) {a : V → ZMod 2} (ha : IsHarmonic G a)
    (b : V → ZMod 2) : ∑ e, cutVec G b e * cutVec G a e = 0 := by
  have h1 : ∀ w : V, ∑ v, b v * (if w = v then (1 : ZMod 2) else 0) = b w := by
    intro w; simp
  have hsum : ∑ e, cutVec G b e * cutVec G a e = ∑ v, b v * laplacian G a v := by
    simp only [laplacian, ends, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun e _ => ?_
    have : ∀ v, b v * (((if G.src e = v then (1 : ZMod 2) else 0) +
        (if G.dst e = v then 1 else 0)) * (a (G.src e) + a (G.dst e))) =
        (b v * (if G.src e = v then (1 : ZMod 2) else 0) +
          b v * (if G.dst e = v then 1 else 0)) * (a (G.src e) + a (G.dst e)) := fun v => by ring
    rw [Finset.sum_congr rfl fun v _ => this v, ← Finset.sum_mul, Finset.sum_add_distrib, h1, h1]
    rfl
  rw [hsum, ha]
  simp

theorem card_filter_eq_one_cast (f : E → ZMod 2) :
    ((univ.filter fun e => f e = 1).card : ZMod 2) = ∑ e, f e := by
  rw [Finset.card_filter, Nat.cast_sum]
  exact Finset.sum_congr rfl fun e _ => zmod2_indicator_cast (f e)

theorem zmod2_prod_eq_one_iff {ι : Type} [Fintype ι] (x : ι → ZMod 2) :
    (∏ j, x j = 1) ↔ ∀ j, x j = 1 := by
  constructor
  · intro h j
    by_contra hj
    have h0 : x j = 0 := by
      revert hj; generalize x j = z; revert z; decide
    rw [Finset.prod_eq_zero (Finset.mem_univ j) h0] at h
    exact zero_ne_one h
  · intro h
    exact Finset.prod_eq_one fun j _ => h j

/-- **A strand description** of a multigraph: each edge carries an ordered pair of strands, its
two branches, and the cuts of the harmonic vectors are exactly the edge sets
`{e : T(first e) + T(second e) = 1}` for the indicators `T` of sets of strands. -/
structure StrandDescription (G : MultiGraph V E) where
  /-- The strands. -/
  Strand : Type
  [fin : Fintype Strand]
  /-- The first branch through the middle of an edge. -/
  first : E → Strand
  /-- The second branch through the middle of an edge. -/
  second : E → Strand
  harmonic_iff : ∀ y : V → ZMod 2, IsHarmonic G y ↔
    ∃ T : Strand → ZMod 2, ∀ e, cutVec G y e = T (first e) + T (second e)
  exists_cut : ∀ T : Strand → ZMod 2, ∃ y : V → ZMod 2,
    ∀ e, cutVec G y e = T (first e) + T (second e)

attribute [instance] StrandDescription.fin

namespace StrandDescription

variable {G : MultiGraph V E} (X : StrandDescription G)

omit [Fintype V] in
/-- Every set of strands gives a harmonic vector. -/
theorem exists_harmonic (T : X.Strand → ZMod 2) :
    ∃ y, IsHarmonic G y ∧ ∀ e, cutVec G y e = T (X.first e) + T (X.second e) := by
  obtain ⟨y, hy⟩ := X.exists_cut T
  exact ⟨y, (X.harmonic_iff y).mpr ⟨T, hy⟩, hy⟩

/-- **Two closed curves cross evenly.** Two distinct strands cross at an even number of edges. -/
theorem crossing_even (P P' : X.Strand) (h : P ≠ P') :
    Even (pairNumber X.first X.second (P, P') + pairNumber X.first X.second (P', P)) := by
  classical
  have key : ∀ x y : X.Strand,
      ((if x = P then (1 : ZMod 2) else 0) + (if y = P then 1 else 0)) *
        ((if x = P' then (1 : ZMod 2) else 0) + (if y = P' then 1 else 0)) = 1 ↔
        (x = P ∧ y = P') ∨ (x = P' ∧ y = P) := by
    have two : (1 : ZMod 2) + 1 = 0 := rfl
    have hne := Ne.symm h
    intro x y
    by_cases hx : x = P <;> by_cases hy : y = P <;> by_cases hx' : x = P' <;>
      by_cases hy' : y = P' <;> simp_all
  let ind : X.Strand → X.Strand → ZMod 2 := fun Q R => if R = Q then 1 else 0
  obtain ⟨r, hr, hrc⟩ := X.exists_harmonic (ind P)
  obtain ⟨r', hr', hrc'⟩ := X.exists_harmonic (ind P')
  have hz := sum_cutVec_mul_eq_zero G hr' r
  have hset : (univ.filter fun e => cutVec G r e * cutVec G r' e = 1) =
      (univ.filter fun e => (X.first e, X.second e) = (P, P')) ∪
        univ.filter fun e => (X.first e, X.second e) = (P', P) := by
    ext e
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, hrc, hrc',
      Prod.mk.injEq, ind]
    exact key _ _
  have hcard := card_filter_eq_one_cast (fun e => cutVec G r e * cutVec G r' e)
  rw [hz, hset, Finset.card_union_of_disjoint] at hcard
  · unfold pairNumber
    rw [← ZMod.natCast_eq_zero_iff_even]
    convert hcard using 3
  · rw [Finset.disjoint_filter]
    intro e _ h1 h2
    rw [h1, Prod.mk.injEq] at h2
    exact h h2.2.symm

/-- **The parity of `t₄`**. For harmonic vectors `y_j`, indexed by a
nonempty finite set, the number of edges lying in every cut `δy_j` is even. -/
theorem even_card_cut_all (X : StrandDescription G) {ι : Type} [Fintype ι] [Nonempty ι]
    (y : ι → V → ZMod 2)
    (hy : ∀ j, IsHarmonic G (y j)) :
    Even (univ.filter fun e => ∀ j, cutVec G (y j) e = 1).card := by
  choose T hT using fun j => (X.harmonic_iff (y j)).mp (hy j)
  let q : X.Strand → X.Strand → ZMod 2 := fun P P' => ∏ j, (T j P + T j P')
  have hfilter : (univ.filter fun e => ∀ j, cutVec G (y j) e = 1) =
      univ.filter fun e => q (X.first e) (X.second e) = 1 := by
    ext e
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, hT, q]
    exact (zmod2_prod_eq_one_iff _).symm
  rw [hfilter, ← ZMod.natCast_eq_zero_iff_even, card_filter_eq_one_cast]
  refine sum_branches_eq_zero X.first X.second X.crossing_even q (fun P P' => ?_) (fun P => ?_)
  · exact Finset.prod_congr rfl fun j _ => add_comm _ _
  · exact Finset.prod_eq_zero (Finset.mem_univ (Classical.arbitrary ι)) (CharTwo.add_self_eq_zero _)

end StrandDescription

/-- `y` lies in the radical of the cut form: it is harmonic, and for every harmonic `r` the
number `|δr ∩ δy|` is divisible by four. -/
def InCutRadical (G : MultiGraph V E) (y : V → ZMod 2) : Prop :=
  IsHarmonic G y ∧ ∀ r, IsHarmonic G r →
    4 ∣ (univ.filter fun e => cutVec G r e = 1 ∧ cutVec G y e = 1).card

namespace StrandDescription

variable {G : MultiGraph V E} (X : StrandDescription G)

theorem zmod2_and_iff : ∀ a b : ZMod 2, (a = 1 ∧ b = 1) ↔ a * b = 1 := by decide

theorem zmod2_and3_iff : ∀ a b c : ZMod 2, (a = 1 ∧ b = 1 ∧ c = 1) ↔ a * b * c = 1 := by decide

/-- A set of strands whose harmonic vector lies in the radical of the cut form is in the kernel of
the Laplacian of the graph of strands weighted by the halved crossing numbers. -/
theorem strandLaplacian_eq_zero [LinearOrder X.Strand] {y : V → ZMod 2} (hy : InCutRadical G y)
    (T : X.Strand → ZMod 2) (hT : ∀ e, cutVec G y e = T (X.first e) + T (X.second e))
    (P₀ : X.Strand) :
    strandLaplacian (halfCrossing X.first X.second) T P₀ = 0 := by
  let ind : X.Strand → ZMod 2 := fun R => if R = P₀ then 1 else 0
  obtain ⟨r, hr, hrc⟩ := X.exists_harmonic ind
  have h4 := hy.2 r hr
  let q : X.Strand → X.Strand → ZMod 2 := fun P P' => (ind P + ind P') * (T P + T P')
  have hfilter : (univ.filter fun e => cutVec G r e = 1 ∧ cutVec G y e = 1) =
      univ.filter fun e => q (X.first e) (X.second e) = 1 := by
    ext e
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, hrc, hT, q]
    exact zmod2_and_iff _ _
  rw [hfilter, four_dvd_card_iff X.first X.second X.crossing_even q
    (fun P P' => by
      simp only [q]; ring) (fun P => by simp only [q, CharTwo.add_self_eq_zero, mul_zero])] at h4
  rw [← sum_lt_indicator _ (halfCrossing_symm X.first X.second) T P₀]
  exact h4

/-- **The parity of `t₃` modulo four**. For three harmonic vectors in the
radical of the cut form, the number of edges lying in all three cuts is divisible by four. -/
theorem four_dvd_card_cut_three (X : StrandDescription G) {y₁ y₂ y₃ : V → ZMod 2}
    (h₁ : InCutRadical G y₁) (h₂ : InCutRadical G y₂) (h₃ : InCutRadical G y₃) :
    4 ∣ (univ.filter fun e => cutVec G y₁ e = 1 ∧ cutVec G y₂ e = 1 ∧ cutVec G y₃ e = 1).card := by
  let _ : LinearOrder X.Strand :=
    LinearOrder.lift' (Fintype.equivFin X.Strand) (Fintype.equivFin X.Strand).injective
  obtain ⟨T₁, hT₁⟩ := (X.harmonic_iff y₁).mp h₁.1
  obtain ⟨T₂, hT₂⟩ := (X.harmonic_iff y₂).mp h₂.1
  obtain ⟨T₃, hT₃⟩ := (X.harmonic_iff y₃).mp h₃.1
  let q : X.Strand → X.Strand → ZMod 2 := fun P P' =>
    (T₁ P + T₁ P') * (T₂ P + T₂ P') * (T₃ P + T₃ P')
  have hfilter : (univ.filter fun e => cutVec G y₁ e = 1 ∧ cutVec G y₂ e = 1 ∧
      cutVec G y₃ e = 1) = univ.filter fun e => q (X.first e) (X.second e) = 1 := by
    ext e
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, hT₁, hT₂, hT₃, q]
    exact zmod2_and3_iff _ _ _
  rw [hfilter, four_dvd_card_iff X.first X.second X.crossing_even q
    (fun P P' => by
      simp only [q]; ring) (fun P => by simp only [q, CharTwo.add_self_eq_zero, mul_zero])]
  exact sum_lt_cubic_eq_zero _ (halfCrossing_symm X.first X.second) T₁ T₂ T₃
    (X.strandLaplacian_eq_zero h₁ T₁ hT₁) (X.strandLaplacian_eq_zero h₂ T₂ hT₂)
    (X.strandLaplacian_eq_zero h₃ T₃ hT₃)

end StrandDescription

theorem zmod2_ne_iff : ∀ a b : ZMod 2, a ≠ b ↔ a + b = 1 := by decide

omit [Fintype V] [DecidableEq V] in
/-- The number of edges cut by every vector of a family, read through the cut vectors. -/
theorem cutCount_eq_card (G : MultiGraph V E) {k : ℕ} (w : Fin k → V → ZMod 2) :
    cutCount G w = (univ.filter fun e => ∀ j, cutVec G (w j) e = 1).card := by
  unfold cutCount
  congr 1
  exact Finset.filter_congr fun e _ => forall_congr' fun j => zmod2_ne_iff _ _

/-- A vector of the radical of the pairing lies in the radical of the cut form: the common cut
with a harmonic vector is even, so a vanishing half means divisibility by four. -/
theorem inCutRadical_of_inRadical {G : MultiGraph V E} {y : V → ZMod 2} (h : InRadical G y) :
    InCutRadical G y := by
  refine ⟨h.1, fun r hr => ?_⟩
  have hp := h.2 r hr
  have hset : (univ.filter fun e => ∀ j, cutVec G (![r, y] j) e = 1) =
      univ.filter fun e => cutVec G r e = 1 ∧ cutVec G y e = 1 :=
    Finset.filter_congr fun e _ => by simp [Fin.forall_fin_two]
  unfold cutPairing at hp
  rw [cutCount_eq_card, hset] at hp
  have hev : Even (univ.filter fun e => cutVec G r e = 1 ∧ cutVec G y e = 1).card := by
    rw [← ZMod.natCast_eq_zero_iff_even]
    have hc := card_filter_eq_one_cast (fun e => cutVec G r e * cutVec G y e)
    rw [sum_cutVec_mul_eq_zero G h.1 r] at hc
    rw [← hc]
    congr 2
    exact Finset.filter_congr fun e _ => StrandDescription.zmod2_and_iff _ _
  obtain ⟨k, hk⟩ := hev
  obtain ⟨m, hm⟩ := (ZMod.natCast_eq_zero_iff_even).mp hp
  exact ⟨m, by omega⟩

end SymPlGH.Paper.OrderEight
