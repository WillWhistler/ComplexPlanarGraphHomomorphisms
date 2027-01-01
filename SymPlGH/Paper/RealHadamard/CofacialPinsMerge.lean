module

public import SymPlGH.Paper.RealHadamard.CofacialPinsApex
public import SymPlGH.Paper.RealHadamard.Parity

/-!
# The parity lemma with cofacial exceptions

The planar parity lemma asks for the neighbour equation at every vertex of
nonzero label. Here the equation may fail at a set `T` of pins lying on
specified faces, provided that on each face the pins of `T` assigned to it lie on
one shore, carry one label, and have neighbour sums adding up to zero. Merging
them face by face (`isPlane_mergedGraph`) gives a plane graph to which the
parity lemma applies, with the same edge counts between labels.

On a single face the condition on the sum is automatic (Section 49):
if the only vertices of nonzero label where the equation fails are pins on one
face, all on one shore and of one label `t`, then their neighbour sums add up to
zero. For each nonzero label on the opposite shore, the numbers of edges from
its class to the classes `t`, `γ` and `t + γ` agree modulo two, and the edges to
the class `γ ≠ t` only meet vertices where the equation holds.
-/

@[expose] public section

namespace SymPlGH.Paper.RealHadamard

open PlanarCounting.Statement

variable {V E ι : Type}

section Sums

variable [Fintype E] [DecidableEq V]

/-- The neighbour sums over a set `R` of vertices, as one sum over edge
occurrences. -/
theorem sum_neighbourSum (G : MultiGraph V E) (ℓ : V → ZMod 2 × ZMod 2) (R : Finset V) :
    ∑ v ∈ R, neighbourSum G ℓ v =
      ∑ e, ((if G.src e ∈ R then ℓ (G.dst e) else 0) +
        if G.dst e ∈ R then ℓ (G.src e) else 0) := by
  unfold neighbourSum
  rw [Finset.sum_add_distrib, Finset.sum_comm, Finset.sum_comm (s := R),
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [Finset.sum_ite_eq, Finset.sum_ite_eq]

/-- The neighbour sum of a scalar function: one term for each endpoint incidence. -/
def scalarNeighbourSum (G : MultiGraph V E) (k : V → ZMod 2) (v : V) : ZMod 2 :=
  ∑ e, ((if G.src e = v then k (G.dst e) else 0) + if G.dst e = v then k (G.src e) else 0)

theorem map_neighbourSum (G : MultiGraph V E) (ℓ : V → ZMod 2 × ZMod 2)
    (φ : ZMod 2 × ZMod 2 →+ ZMod 2) (v : V) :
    φ (neighbourSum G ℓ v) = scalarNeighbourSum G (fun w => φ (ℓ w)) v := by
  unfold neighbourSum scalarNeighbourSum
  rw [map_add, map_sum, map_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun e _ => ?_
  split_ifs <;> simp

theorem sum_mul_scalarNeighbourSum [Fintype V] (G : MultiGraph V E) (g k : V → ZMod 2) :
    ∑ v, g v * scalarNeighbourSum G k v =
      ∑ e, (g (G.src e) * k (G.dst e) + g (G.dst e) * k (G.src e)) := by
  unfold scalarNeighbourSum
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun e _ => ?_
  simp only [mul_add, mul_ite, mul_zero, Finset.sum_add_distrib]
  rw [Finset.sum_ite_eq, Finset.sum_ite_eq]
  simp

theorem sum_mul_scalarNeighbourSum_comm [Fintype V] (G : MultiGraph V E) (g k : V → ZMod 2) :
    ∑ v, g v * scalarNeighbourSum G k v = ∑ v, k v * scalarNeighbourSum G g v := by
  rw [sum_mul_scalarNeighbourSum, sum_mul_scalarNeighbourSum]
  refine Finset.sum_congr rfl fun e _ => ?_
  ring

/-- Only the values on the opposite shore enter the neighbour sum at a vertex. -/
theorem scalarNeighbourSum_congr {G : MultiGraph V E} {side : V → Bool} (hside : G.ProperSide side)
    {k k' : V → ZMod 2} (v : V) (hk : ∀ w, side w ≠ side v → k w = k' w) :
    scalarNeighbourSum G k v = scalarNeighbourSum G k' v := by
  unfold scalarNeighbourSum
  refine Finset.sum_congr rfl fun e _ => ?_
  congr 1
  · split_ifs with h
    · exact hk _ (h ▸ (hside e).symm)
    · rfl
  · split_ifs with h
    · exact hk _ (h ▸ hside e)
    · rfl

end Sums

/-- The linear form `x ↦ a x₁ + b x₂` on `𝔽₂²`. -/
def linForm (a b : ZMod 2) : ZMod 2 × ZMod 2 →+ ZMod 2 where
  toFun x := a * x.1 + b * x.2
  map_zero' := by simp
  map_add' x y := by simp only [Prod.fst_add, Prod.snd_add]; ring

theorem exists_indicator_split :
    ∀ t : ZMod 2 × ZMod 2, t ≠ 0 → ∃ γ : ZMod 2 × ZMod 2, γ ≠ 0 ∧ γ ≠ t ∧
      ∃ a b : ZMod 2, ∀ x : ZMod 2 × ZMod 2,
        (if x = t then (1 : ZMod 2) else 0) = a * x.1 + b * x.2 + if x = γ then 1 else 0 := by
  decide

section OneFace

variable [Fintype V] [DecidableEq V] [Fintype E]

/-- **The merged equation on one face.** Let the only vertices of nonzero label
where the neighbour equation may fail form a set `T` on one shore, all of one
nonzero label `t`. Then the neighbour sums over `T` add up to zero. -/
theorem sum_neighbourSum_eq_zero {G : MultiGraph V E} {side : V → Bool}
    (hside : G.ProperSide side) (ℓ : V → ZMod 2 × ZMod 2) (T : Finset V) (s₀ : Bool)
    {t : ZMod 2 × ZMod 2} (ht : t ≠ 0) (hT : ∀ v ∈ T, side v = s₀ ∧ ℓ v = t)
    (hfree : ∀ v ∉ T, ℓ v ≠ 0 → neighbourSum G ℓ v = 0) :
    ∑ v ∈ T, neighbourSum G ℓ v = 0 := by
  obtain ⟨γ, hγ0, hγt, a, b, hsplit⟩ := exists_indicator_split t ht
  have hcoord : ∀ μ : ZMod 2 × ZMod 2 →+ ZMod 2, μ (∑ v ∈ T, neighbourSum G ℓ v) = 0 := by
    intro μ
    let g : V → ZMod 2 := fun v => if side v = s₀ then 0 else μ (ℓ v)
    let hk : (ZMod 2 × ZMod 2 → ZMod 2) → V → ZMod 2 :=
      fun k v => if side v = s₀ then k (ℓ v) else 0
    have hopp : ∀ v w : V, side v ≠ s₀ → side w ≠ side v → side w = s₀ := by
      intro v w h1 h2
      cases hv : side v <;> cases hw : side w <;> cases s₀ <;> simp_all
    have hsame : ∀ v w : V, side v = s₀ → side w ≠ side v → side w ≠ s₀ := by
      intro v w h1 h2 h3
      exact h2 (h3.trans h1.symm)
    -- the left equations
    have h1 : ∑ v, g v * scalarNeighbourSum G (hk (linForm a b)) v = 0 := by
      refine Finset.sum_eq_zero fun v _ => ?_
      by_cases hv : side v = s₀
      · simp [g, hv]
      · have hc : scalarNeighbourSum G (hk (linForm a b)) v =
            scalarNeighbourSum G (fun w => linForm a b (ℓ w)) v :=
          scalarNeighbourSum_congr hside v fun w hw => by simp [hk, hopp v w hv hw]
        rw [hc, ← map_neighbourSum]
        by_cases hl : ℓ v = 0
        · simp [g, hv, hl]
        · have hvT : v ∉ T := fun hvT => hv (hT v hvT).1
          rw [hfree v hvT hl, map_zero, mul_zero]
    -- the right side, rewritten
    have h2 : ∀ k, ∑ v, hk k v * scalarNeighbourSum G g v =
        ∑ v, if side v = s₀ then k (ℓ v) * μ (neighbourSum G ℓ v) else 0 := by
      intro k
      refine Finset.sum_congr rfl fun v _ => ?_
      by_cases hv : side v = s₀
      · have hc : scalarNeighbourSum G g v = scalarNeighbourSum G (fun w => μ (ℓ w)) v :=
          scalarNeighbourSum_congr hside v fun w hw => by simp [g, hsame v w hv hw]
        simp only [hk, hv, ite_true, hc, map_neighbourSum]
      · simp [hk, hv]
    have h3 : ∑ v, (if side v = s₀ then (if ℓ v = γ then (1 : ZMod 2) else 0) *
        μ (neighbourSum G ℓ v) else 0) = 0 := by
      refine Finset.sum_eq_zero fun v _ => ?_
      by_cases hv : side v = s₀
      · by_cases hl : ℓ v = γ
        · have hvT : v ∉ T := fun hvT => hγt (hl.symm.trans (hT v hvT).2)
          rw [hfree v hvT (hl ▸ hγ0)]
          simp
        · simp [hv, hl]
      · simp [hv]
    have h4 : ∑ v, (if side v = s₀ then (if ℓ v = t then (1 : ZMod 2) else 0) *
        μ (neighbourSum G ℓ v) else 0) = 0 := by
      have hsum := sum_mul_scalarNeighbourSum_comm G g (hk (linForm a b))
      rw [h1, h2] at hsum
      calc _ = ∑ v, ((if side v = s₀ then linForm a b (ℓ v) * μ (neighbourSum G ℓ v) else 0) +
            if side v = s₀ then (if ℓ v = γ then (1 : ZMod 2) else 0) *
              μ (neighbourSum G ℓ v) else 0) := by
            refine Finset.sum_congr rfl fun v _ => ?_
            by_cases hv : side v = s₀
            · simp only [hv, ite_true]
              rw [hsplit (ℓ v), add_mul]
              rfl
            · simp [hv]
        _ = 0 := by rw [Finset.sum_add_distrib, ← hsum, h3, add_zero]
    rw [map_sum, ← h4]
    rw [← Finset.sum_subset (Finset.subset_univ T)]
    · refine Finset.sum_congr rfl fun v hv => ?_
      simp [(hT v hv).1, (hT v hv).2]
    · intro v _ hvT
      by_cases hc : side v = s₀ ∧ ℓ v = t
      · rw [hfree v hvT (hc.2 ▸ ht)]
        simp
      · by_cases hv : side v = s₀
        · have hl : ℓ v ≠ t := fun hl => hc ⟨hv, hl⟩
          simp [hv, hl]
        · simp [hv]
  exact Prod.ext (hcoord (AddMonoidHom.fst _ _)) (hcoord (AddMonoidHom.snd _ _))

end OneFace

section Merged

variable [Fintype E] [DecidableEq V]

theorem neighbourSum_mergedGraph (G : MultiGraph V E)
    (T : Finset V) (f : V → ι) [DecidableEq ({v : V // v ∉ T} ⊕ ι)] (ℓ : V → ZMod 2 × ZMod 2)
        (t : ι → ZMod 2 × ZMod 2)
    (ht : ∀ v ∈ T, ℓ v = t (f v)) (x : {v : V // v ∉ T} ⊕ ι) :
    neighbourSum (mergedGraph G T f) (Sum.elim (fun w => ℓ w.1) t) x =
      ∑ e, ((if mergedVertex T f (G.src e) = x then ℓ (G.dst e) else 0) +
        if mergedVertex T f (G.dst e) = x then ℓ (G.src e) else 0) := by
  have hℓ : ∀ w, Sum.elim (fun w : {v : V // v ∉ T} => ℓ w.1) t (mergedVertex T f w) = ℓ w := by
    intro w
    by_cases hw : w ∈ T
    · rw [mergedVertex_of_mem f hw, ht w hw]; rfl
    · rw [mergedVertex_of_not_mem f hw]; rfl
  unfold neighbourSum
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun e _ => ?_
  simp only [mergedGraph, hℓ]

theorem neighbourSum_mergedGraph_inl (G : MultiGraph V E)
    (T : Finset V) (f : V → ι) [DecidableEq ({v : V // v ∉ T} ⊕ ι)] (ℓ : V → ZMod 2 × ZMod 2)
        (t : ι → ZMod 2 × ZMod 2)
    (ht : ∀ v ∈ T, ℓ v = t (f v)) (v : V) (hv : v ∉ T) :
    neighbourSum (mergedGraph G T f) (Sum.elim (fun w => ℓ w.1) t) (.inl ⟨v, hv⟩) =
      neighbourSum G ℓ v := by
  have hiff : ∀ w, mergedVertex T f w = .inl ⟨v, hv⟩ ↔ w = v := by
    intro w
    by_cases hw : w ∈ T
    · rw [mergedVertex_of_mem f hw]
      exact ⟨fun h => by simp at h, fun h => absurd (h ▸ hw) hv⟩
    · rw [mergedVertex_of_not_mem f hw]
      simp
  rw [neighbourSum_mergedGraph G T f ℓ t ht, neighbourSum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [if_congr (hiff _) rfl rfl, if_congr (hiff _) rfl rfl]

theorem neighbourSum_mergedGraph_inr (G : MultiGraph V E)
    (T : Finset V) (f : V → ι) [DecidableEq ({v : V // v ∉ T} ⊕ ι)] [DecidableEq ι]
    (ℓ : V → ZMod 2 × ZMod 2) (t : ι → ZMod 2 × ZMod 2) (ht : ∀ v ∈ T, ℓ v = t (f v)) (j : ι) :
    neighbourSum (mergedGraph G T f) (Sum.elim (fun w => ℓ w.1) t) (.inr j) =
      ∑ v ∈ T.filter (fun v => f v = j), neighbourSum G ℓ v := by
  classical
  have hiff : ∀ w, mergedVertex T f w = .inr j ↔ w ∈ T.filter (fun v => f v = j) := by
    intro w
    by_cases hw : w ∈ T
    · rw [mergedVertex_of_mem f hw]
      simp [hw]
    · rw [mergedVertex_of_not_mem f hw]
      simp [hw]
  rw [neighbourSum_mergedGraph G T f ℓ t ht, sum_neighbourSum]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [if_congr (hiff _) rfl rfl, if_congr (hiff _) rfl rfl]

theorem side_mergedVertex {T : Finset V} {f : V → ι} {side : V → Bool}
    {s : ι → Bool} (hT : ∀ v ∈ T, side v = s (f v)) (v : V) :
    Sum.elim (fun w : {v : V // v ∉ T} => side w.1) s (mergedVertex T f v) = side v := by
  by_cases hv : v ∈ T
  · rw [mergedVertex_of_mem f hv, hT v hv]; rfl
  · rw [mergedVertex_of_not_mem f hv]; rfl

theorem label_mergedVertex {T : Finset V} {f : V → ι} {ℓ : V → ZMod 2 × ZMod 2}
    {t : ι → ZMod 2 × ZMod 2} (hT : ∀ v ∈ T, ℓ v = t (f v)) (v : V) :
    Sum.elim (fun w : {v : V // v ∉ T} => ℓ w.1) t (mergedVertex T f v) = ℓ v := by
  by_cases hv : v ∈ T
  · rw [mergedVertex_of_mem f hv, hT v hv]; rfl
  · rw [mergedVertex_of_not_mem f hv]; rfl

theorem labelEdgeCount_mergedGraph (G : MultiGraph V E) (T : Finset V) (f : V → ι)
    {side : V → Bool} {s : ι → Bool} {ℓ : V → ZMod 2 × ZMod 2} {t : ι → ZMod 2 × ZMod 2}
    (hT : ∀ v ∈ T, side v = s (f v) ∧ ℓ v = t (f v)) (α β : ZMod 2 × ZMod 2) :
    labelEdgeCount (mergedGraph G T f) (Sum.elim (fun w => side w.1) s)
        (Sum.elim (fun w => ℓ w.1) t) α β = labelEdgeCount G side ℓ α β := by
  classical
  unfold labelEdgeCount
  congr 1
  refine Finset.filter_congr fun e _ => ?_
  simp only [JoinsLabels, mergedGraph, side_mergedVertex (fun v hv => (hT v hv).1),
    label_mergedVertex (fun v hv => (hT v hv).2)]

/-- **The parity lemma with exceptions merged inside faces.** Let the pins `P` lie
on the faces `f` of a plane bipartite multigraph, and let the neighbour equation
hold at every vertex of nonzero label outside a set `T ⊆ P`. Suppose that the
vertices of `T` assigned to one face lie on one shore, carry one label, and have
neighbour sums adding up to zero. Then between any nonzero left label and any
nonzero right label the number of edges is even. -/
theorem even_labelEdgeCount_of_faceMerge [Fintype V] [Fintype ι]
    [DecidableEq ι] {G : MultiGraph V E} {P T : Finset V} (f : V → ι) (hTP : T ⊆ P)
    (hplane : (faceApexGraph G P f).IsPlane) {side : V → Bool} (hside : G.ProperSide side)
    (ℓ : V → ZMod 2 × ZMod 2) (s : ι → Bool) (t : ι → ZMod 2 × ZMod 2)
    (hT : ∀ v ∈ T, side v = s (f v) ∧ ℓ v = t (f v))
    (hfree : ∀ v ∉ T, ℓ v ≠ 0 → neighbourSum G ℓ v = 0)
    (hsum : ∀ j, ∑ v ∈ T.filter (fun v => f v = j), neighbourSum G ℓ v = 0)
    {α β : ZMod 2 × ZMod 2} (hα : α ≠ 0) (hβ : β ≠ 0) :
    Even (labelEdgeCount G side ℓ α β) := by
  have hside' : (mergedGraph G T f).ProperSide (Sum.elim (fun w => side w.1) s) := by
    intro e
    have h := hside e
    rwa [← side_mergedVertex (f := f) (s := s) (fun v hv => (hT v hv).1) (G.src e),
      ← side_mergedVertex (f := f) (s := s) (fun v hv => (hT v hv).1) (G.dst e)] at h
  have heq : ∀ x, Sum.elim (fun w : {v : V // v ∉ T} => ℓ w.1) t x ≠ 0 →
      neighbourSum (mergedGraph G T f) (Sum.elim (fun w => ℓ w.1) t) x = 0 := by
    rintro (⟨v, hv⟩ | j) hx
    · rw [neighbourSum_mergedGraph_inl G T f ℓ t (fun v hv => (hT v hv).2) v hv]
      exact hfree v hv hx
    · rw [neighbourSum_mergedGraph_inr G T f ℓ t (fun v hv => (hT v hv).2) j]
      exact hsum j
  have h := planarParity (mergedGraph G T f) (isPlane_mergedGraph f hTP hplane) _ hside' _ heq α β
    hα hβ
  rwa [labelEdgeCount_mergedGraph G T f hT] at h

end Merged

/-- **The parity lemma with cofacial exceptions.** Let the pins `P` of a plane
bipartite multigraph lie on one face. Suppose the neighbour equation holds at
every free vertex of nonzero label, and that all pins of nonzero label lie on one
shore `s₀` and carry one label `t`. Then between any nonzero left label and any
nonzero right label the number of edges is even. -/
theorem even_labelEdgeCount_of_cofacial [Fintype V] [DecidableEq V]
    [Fintype E] {G : MultiGraph V E} {P : Finset V} (hplane : (apexGraph G P).IsPlane)
    {side : V → Bool} (hside : G.ProperSide side) (ℓ : V → ZMod 2 × ZMod 2) (s₀ : Bool)
    {t : ZMod 2 × ZMod 2} (ht : t ≠ 0) (hpin : ∀ v ∈ P, ℓ v ≠ 0 → side v = s₀ ∧ ℓ v = t)
    (hfree : ∀ v ∉ P, ℓ v ≠ 0 → neighbourSum G ℓ v = 0)
    {α β : ZMod 2 × ZMod 2} (hα : α ≠ 0) (hβ : β ≠ 0) :
    Even (labelEdgeCount G side ℓ α β) := by
  classical
  let T := P.filter fun v => ℓ v ≠ 0
  have hT : ∀ v ∈ T, side v = s₀ ∧ ℓ v = t := by
    intro v hv
    simp only [T, Finset.mem_filter] at hv
    exact hpin v hv.1 hv.2
  have hfreeT : ∀ v ∉ T, ℓ v ≠ 0 → neighbourSum G ℓ v = 0 := by
    intro v hv hl
    have hvP : v ∉ P := fun hvP => hv (Finset.mem_filter.mpr ⟨hvP, hl⟩)
    exact hfree v hvP hl
  refine even_labelEdgeCount_of_faceMerge (fun _ => ()) (Finset.filter_subset _ P) hplane
    hside ℓ (fun _ => s₀) (fun _ => t) hT hfreeT (fun _ => ?_) hα hβ
  rw [Finset.filter_true_of_mem (fun _ _ => rfl)]
  exact sum_neighbourSum_eq_zero hside ℓ T s₀ ht hT hfreeT

end SymPlGH.Paper.RealHadamard
