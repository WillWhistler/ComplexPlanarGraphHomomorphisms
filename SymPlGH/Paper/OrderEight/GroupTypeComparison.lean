module

public import SymPlGH.Paper.OrderEight.PlanarValuesGroupType
public import SymPlGH.Paper.OrderEight.PowerSums
public import PlanarHom.FisherLeafAttachments

/-!
# The matrix of order eight against matrices of group type, on three kinds of graphs

Section 50.6 of the paper (matrices of group type): let
`D(x, x') = c θ(x) θ(x') b(a(x), a(x'))` with `c ≠ 0`, nonzero numbers `θ(x)`, a nondegenerate
symmetric bicharacter `b` of a finite abelian group `Ξ`, and a map `a` of the colours onto `Ξ`
whose fibres have one size, so that twin colours are allowed. Then `D` does not agree with the
matrix `C` of order eight on all of the following plane multigraphs: one vertex with `k` loops
(`0 ≤ k ≤ 8`), two vertices joined by `k` parallel edges (`1 ≤ k ≤ 64`), and two vertices joined
by two parallel edges with a loop at the first.

The proof follows the paper. The values on one vertex with loops and on bundles of parallel edges
are the power sums of the diagonal entries and of all entries; by Newton's identities they give
eight colours, entries that are fourth roots of unity, and diagonal entries `1` or `i`, with the
trace `4 + 4i`. Normalising at a colour `o` with `D(o, o) = 1` gives
`D(x, x') = η(x) η(x') b(a(x) - a(o), a(x') - a(o))`; then `b` takes fourth roots of unity as
values, `4Ξ = 0`, `|Ξ| ≤ 8`, and so the doubles `2Ξ` are `{0, t}`. This determines `b²`, and with
it the squares of the entries. On the third graph the value of `D` is then
`S² - QS + i (QS - 2Q²)` for two integers `S` and `Q`, while that of `C` is `16 + 16i`, which is
impossible.

The map `a` need not have fibres of one size: being onto suffices, and the main theorem is stated
so; the version with fibres of one size follows. It strengthens
`not_hasPlanarValuesOf_orderEight_of_bicharacterForm`, which takes a bijection `a` and all plane
multigraphs.
-/

@[expose] public section

namespace SymPlGH.Paper.OrderEight

open PlanarCounting.Statement SymPlGH.Paper SymPlGH.Paper.Example

/-! ### The graphs -/

section Graphs

variable {V E I : Type}

/-- The multigraph `G` with one further loop at the vertex `root i` for each `i`. -/
def graphWithLoops (G : MultiGraph V E) (root : I → V) : MultiGraph V (E ⊕ I) where
  src := Sum.elim G.src root
  dst := Sum.elim G.dst root

/-- Loops added to a finite plane multigraph keep it plane. -/
theorem withLoops_isPlane [Finite V] [Finite E] [Fintype I] {G : MultiGraph V E}
    (hG : G.IsPlane) (root : I → V) : (graphWithLoops G root).IsPlane := by
  obtain ⟨d⟩ := hG
  have hP : (⟨G.src, G.dst⟩ : PlanarHom.MultiGraph V E).Planar :=
    ⟨{ point := d.point
       point_injective := d.point_injective
       curve := d.curve
       curve_zero := d.curve_zero
       curve_one := d.curve_one
       interior_injective := d.interior_injective
       interior_avoids := d.interior_avoids }⟩
  obtain ⟨d'⟩ := hP.addIndexedLoops root
  exact ⟨{ point := d'.point
           point_injective := d'.point_injective
           curve := d'.curve
           curve_zero := d'.curve_zero
           curve_one := d'.curve_one
           interior_injective := d'.interior_injective
           interior_avoids := d'.interior_avoids }⟩

/-- One vertex with `k` loops. -/
def loopGraph (k : ℕ) : MultiGraph Unit (Empty ⊕ Fin k) :=
  graphWithLoops pointGraph fun _ => ()

/-- Two vertices joined by two parallel edges, with a loop at the first. -/
def bundleLoopGraph : MultiGraph (Fin 2) ((Σ _ : Unit, Fin 2) ⊕ Unit) :=
  graphWithLoops (bundleGraph 2) fun _ => 0

theorem loopGraph_isPlane (k : ℕ) : (loopGraph k).IsPlane :=
  withLoops_isPlane pointGraph_isPlane _

theorem bundleLoopGraph_isPlane : bundleLoopGraph.IsPlane :=
  withLoops_isPlane (bundleGraph_isPlane 2) _

end Graphs

/-! ### Their values -/

section Values

variable {C : Type} [Fintype C]

/-- One vertex with `k` loops has the value `∑ M(x,x)^k`. -/
theorem partitionFunction_loopGraph (M : Matrix C C ℂ) (k : ℕ) :
    partitionFunction (loopGraph k) M = ∑ x, M x x ^ k := by
  unfold partitionFunction
  rw [← (Equiv.funUnique Unit C).symm.sum_comp]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Fintype.prod_sum_type]
  simp [loopGraph, graphWithLoops]

/-- `k` parallel edges have the value `∑ M(x,y)^k`. -/
theorem partitionFunction_bundleGraph (M : Matrix C C ℂ) (k : ℕ) :
    partitionFunction (bundleGraph k) M = ∑ x, ∑ y, M x y ^ k := by
  rw [bundleGraph, partitionFunction_replicateEdges_const]
  unfold partitionFunction
  rw [sum_finTwo_colourings]
  simp [edgeGraph]

/-- Two parallel edges with a loop at the first vertex have the value `∑ M(x,x) M(x,y)²`. -/
theorem partitionFunction_bundleLoopGraph (M : Matrix C C ℂ) :
    partitionFunction bundleLoopGraph M = ∑ x, ∑ y, M x x * M x y ^ 2 := by
  unfold partitionFunction
  rw [sum_finTwo_colourings]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  rw [Fintype.prod_sum_type, Fintype.prod_sigma, Fintype.prod_unique]
  simp [bundleLoopGraph, graphWithLoops, bundleGraph, replicateEdges, edgeGraph]
  ring

end Values

/-! ### The values of the matrix of order eight -/

theorem exponent_diag (y : Fin 8) : exponent y y = 0 ∨ exponent y y = 1 := by
  revert y; decide

theorem card_exponent_diag_eq_one :
    (Finset.univ.filter fun y : Fin 8 => exponent y y = 1).card = 4 := by
  decide

theorem card_exponent_diag_ne_one :
    (Finset.univ.filter fun y : Fin 8 => ¬ exponent y y = 1).card = 4 := by
  decide

/-- The diagonal entries of `C` are `1` and `i`. -/
theorem orderEightComplex_diag (y : Fin 8) :
    orderEightComplex y y = if exponent y y = 1 then Complex.I else 1 := by
  rw [orderEightComplex, show orderEight y y = ipow (exponent y y) from rfl]
  rcases exponent_diag y with h | h <;> rw [h]
  · simp [show (0 : ZMod 4) ≠ 1 by decide]
  · rw [ipow_one, toComplex_gaussI]
    simp

/-- The trace of `C` is `4 + 4i`. -/
theorem sum_orderEightComplex_diag : ∑ y, orderEightComplex y y = 4 + 4 * Complex.I := by
  simp only [orderEightComplex_diag]
  rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, card_exponent_diag_eq_one,
    card_exponent_diag_ne_one]
  simp only [nsmul_eq_mul]
  push_cast
  ring

theorem sum_squareSign_row (x : Fin 8) : ∑ y, squareSign x y = 4 := by
  revert x; decide

/-- Two parallel edges with a loop at the first vertex: the value of `C` is
`4 tr C = 16 + 16i`. -/
theorem sum_orderEightComplex_bundleLoop :
    ∑ x, ∑ y, orderEightComplex x x * orderEightComplex x y ^ 2 = 16 + 16 * Complex.I := by
  have hrow : ∀ x, ∑ y, orderEightComplex x x * orderEightComplex x y ^ 2 =
      4 * orderEightComplex x x := by
    intro x
    rw [← Finset.mul_sum]
    simp only [orderEightComplex_sq]
    have := congrArg (fun z : ℤ => (z : ℂ)) (sum_squareSign_row x)
    push_cast at this
    rw [this]
    ring
  rw [Finset.sum_congr rfl fun x _ => hrow x, ← Finset.mul_sum, sum_orderEightComplex_diag]
  ring

/-! ### Groups whose doubles form a subgroup of order at most two -/

/-- In an abelian group of order at most eight and exponent dividing four, any two nonzero
doubles are equal. -/
theorem two_nsmul_eq_of_card_le_eight {A : Type} [AddCommGroup A] [Fintype A]
    (hA : Fintype.card A ≤ 8) (h4 : ∀ g : A, 4 • g = 0) {u v : A} (hu : 2 • u ≠ 0)
    (hv : 2 • v ≠ 0) : 2 • u = 2 • v := by
  classical
  by_contra huv
  let f : A →+ A := nsmulAddMonoidHom 2
  have hle : f.range ≤ f.ker := by
    rintro _ ⟨g, rfl⟩
    simp only [AddMonoidHom.mem_ker, f, nsmulAddMonoidHom_apply, smul_smul]
    exact h4 g
  have h3 : 3 ≤ Nat.card f.range := by
    have hsub : ({0, 2 • u, 2 • v} : Finset A) ⊆ (f.range : Set A).toFinset := by
      intro y hy
      simp only [Finset.mem_insert, Finset.mem_singleton] at hy
      rw [Set.mem_toFinset]
      rcases hy with rfl | rfl | rfl
      · exact f.range.zero_mem
      · exact ⟨u, rfl⟩
      · exact ⟨v, rfl⟩
    have hc : ({0, 2 • u, 2 • v} : Finset A).card = 3 := by
      rw [Finset.card_insert_of_notMem, Finset.card_pair huv]
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨Ne.symm hu, Ne.symm hv⟩
    rw [← hc]
    exact (Finset.card_le_card hsub).trans_eq (Nat.card_eq_card_toFinset (f.range : Set A)).symm
  have hcard := AddSubgroup.card_ker_mul_card_range f
  have hr := AddSubgroup.card_le_of_le hle
  rw [Nat.card_eq_fintype_card (α := A)] at hcard
  nlinarith

/-! ### The comparison -/

/-- A matrix has the **bicharacter form onto** the abelian group `Ξ` if
`D(x, x') = c θ(x) θ(x') b(a(x), a(x'))` for a map `a` of the colours onto `Ξ`, a nondegenerate
symmetric bicharacter `b`, a nonzero scalar `c` and nonzero numbers `θ(x)`. -/
def HasBicharacterFormOnto {C : Type} (D : Matrix C C ℂ) (Ξ : Type) [AddCommGroup Ξ] : Prop :=
  ∃ (a : C → Ξ) (b : Ξ → Ξ → ℂ) (c : ℂ) (θ : C → ℂ), Function.Surjective a ∧
    IsNondegenerateSymmetricBicharacter b ∧ c ≠ 0 ∧ (∀ x, θ x ≠ 0) ∧
    ∀ x x', D x x' = c * θ x * θ x' * b (a x) (a x')

/-- A matrix has the **bicharacter form with classes of one size** on the abelian group `Ξ` if
`D(x, x') = c θ(x) θ(x') b(a(x), a(x'))` for a map `a` of the colours onto `Ξ` whose fibres all
have the same number of colours, a nondegenerate symmetric bicharacter `b`, a nonzero scalar `c`
and nonzero numbers `θ(x)`. -/
def HasBicharacterFormEqualClasses {C : Type} (D : Matrix C C ℂ) (Ξ : Type) [AddCommGroup Ξ] :
    Prop :=
  ∃ (a : C → Ξ) (b : Ξ → Ξ → ℂ) (c : ℂ) (θ : C → ℂ), Function.Surjective a ∧
    (∀ g g', Nat.card {x // a x = g} = Nat.card {x // a x = g'}) ∧
    IsNondegenerateSymmetricBicharacter b ∧ c ≠ 0 ∧ (∀ x, θ x ≠ 0) ∧
    ∀ x x', D x x' = c * θ x * θ x' * b (a x) (a x')

theorem HasBicharacterFormEqualClasses.hasBicharacterFormOnto {C : Type} {D : Matrix C C ℂ}
    {Ξ : Type} [AddCommGroup Ξ] (h : HasBicharacterFormEqualClasses D Ξ) :
    HasBicharacterFormOnto D Ξ := by
  obtain ⟨a, b, c, θ, ha, -, hb, hc, hθ, hD⟩ := h
  exact ⟨a, b, c, θ, ha, hb, hc, hθ, hD⟩

theorem HasBicharacterForm.hasBicharacterFormOnto {C : Type} {D : Matrix C C ℂ}
    {Ξ : Type} [AddCommGroup Ξ] (h : HasBicharacterForm D Ξ) :
    HasBicharacterFormOnto D Ξ := by
  obtain ⟨a, b, c, θ, hb, hc, hθ, hD⟩ := h
  exact ⟨a, b, c, θ, a.surjective, hb, hc, hθ, hD⟩

/-- `D` **agrees with `M` on the comparison graphs**: on one vertex with `k` loops for
`0 ≤ k ≤ 8`, on two vertices joined by `k` parallel edges for `1 ≤ k ≤ 64`, and on two vertices
joined by two parallel edges with a loop at the first. -/
def AgreesOnComparisonGraphs {C C' : Type} [Fintype C] [Fintype C'] (D : Matrix C C ℂ)
    (M : Matrix C' C' ℂ) : Prop :=
  (∀ k ≤ 8, partitionFunction (loopGraph k) D = partitionFunction (loopGraph k) M) ∧
    (∀ k, 1 ≤ k → k ≤ 64 →
      partitionFunction (bundleGraph k) D = partitionFunction (bundleGraph k) M) ∧
    partitionFunction bundleLoopGraph D = partitionFunction bundleLoopGraph M

theorem HasPlanarValuesOf.agrees_on_comparison_graphs {C C' : Type} [Fintype C] [Fintype C']
    {D : Matrix C C ℂ} {M : Matrix C' C' ℂ} (h : HasPlanarValuesOf D M) :
    AgreesOnComparisonGraphs D M :=
  ⟨fun k _ => h _ _ _ (loopGraph_isPlane k), fun k _ _ => h _ _ _ (bundleGraph_isPlane k),
    h _ _ _ bundleLoopGraph_isPlane⟩

section Comparison

variable {C Ξ : Type} [Fintype C] [AddCommGroup Ξ] [Fintype Ξ]

/-- The step *The squares* and *The graph* of the comparison: a matrix of bicharacter form onto
`Ξ` with eight colours, entries that are fourth roots of unity, diagonal entries `1` or `i`, the
trace `4 + 4i` of `C`, and the value `16 + 16i` of `C` on two parallel edges with a loop at the
first vertex, does not exist. -/
theorem false_of_bicharacterFormOnto_of_entries {D : Matrix C C ℂ} {a : C → Ξ}
    {b : Ξ → Ξ → ℂ} {c : ℂ} {θ : C → ℂ} (ha : Function.Surjective a)
    (hb : IsNondegenerateSymmetricBicharacter b)
    (hD : ∀ x x', D x x' = c * θ x * θ x' * b (a x) (a x'))
    (hcard : Fintype.card C = 8) (h4 : ∀ x y, D x y ^ 4 = 1)
    (hdiag : ∀ x, D x x = 1 ∨ D x x = Complex.I)
    (htrace : ∑ x, D x x = 4 + 4 * Complex.I)
    (hval : ∑ x, ∑ y, D x x * D x y ^ 2 = 16 + 16 * Complex.I) : False := by
  classical
  -- a colour with the diagonal entry `1`, and one with the diagonal entry `i`
  obtain ⟨o, ho⟩ : ∃ o, D o o = 1 := by
    by_contra hno
    push Not at hno
    have h8 : ∑ x, D x x = 8 * Complex.I := by
      rw [Finset.sum_congr rfl fun x _ => (hdiag x).resolve_left (hno x)]
      simp [hcard]
    have := congrArg Complex.re (h8.symm.trans htrace)
    simp at this
  obtain ⟨s, hs⟩ : ∃ s, D s s = Complex.I := by
    by_contra hno
    push Not at hno
    have h8 : ∑ x, D x x = 8 := by
      rw [Finset.sum_congr rfl fun x _ => (hdiag x).resolve_right (hno x)]
      simp [hcard]
    have := congrArg Complex.im (h8.symm.trans htrace)
    simp at this
  have hsymm : ∀ x y, D x y = D y x := by
    intro x y; rw [hD, hD, hb.symm (a x)]; ring
  -- the normalisation at `o`
  have hcocycle : ∀ u v w : Ξ,
      b (u + w) (v + w) * b w w = b (u + w) w * b w (v + w) * b u v := by
    intro u v w
    simp only [hb.map_add_left, hb.map_add_right]
    ring
  have hkey : ∀ x y, D x y = D x o * D y o * b (a x - a o) (a y - a o) := by
    intro x y
    have h1 : D x y * D o o = D x o * D o y * b (a x - a o) (a y - a o) := by
      have := hcocycle (a x - a o) (a y - a o) (a o)
      rw [sub_add_cancel, sub_add_cancel] at this
      rw [hD x y, hD o o, hD x o, hD o y]
      linear_combination (c ^ 2 * θ x * θ y * θ o ^ 2) * this
    rw [ho, mul_one] at h1
    rw [h1, hsymm o y]
  have hη4 : ∀ x, D x o ^ 4 = 1 := fun x => h4 x o
  -- the values of `b` are fourth roots of unity, and `4Ξ = 0`
  have hb4 : ∀ u v, b u v ^ 4 = 1 := by
    intro u v
    obtain ⟨x, hx⟩ := ha (u + a o)
    obtain ⟨y, hy⟩ := ha (v + a o)
    have := congrArg (· ^ 4) (hkey x y)
    simp only [mul_pow, h4, one_mul, hx, hy, add_sub_cancel_right] at this
    exact this.symm
  have h4g : ∀ g : Ξ, 4 • g = 0 := fun g =>
    hb.nondegenerate _ fun g' => by rw [hb.nsmul_left, hb4]
  have hcardΞ : Fintype.card Ξ ≤ 8 := hcard ▸ Fintype.card_le_of_surjective a ha
  have hsq : ∀ u v, b u v ^ 2 = b (2 • u) v := fun u v => (hb.nsmul_left 2 u v).symm
  have hsq' : ∀ u v, b u v ^ 2 = b u (2 • v) := by
    intro u v; rw [hb.symm u v, hsq, hb.symm]
  -- the squares of `b`
  set g : C → Ξ := fun x => a x - a o with hg
  have hdsq : ∀ x, D x x ^ 2 = b (g x) (g x) ^ 2 := by
    intro x
    rw [hkey x x]
    linear_combination b (g x) (g x) ^ 2 * hη4 x
  have hs2 : b (g s) (g s) ^ 2 = -1 := by rw [← hdsq, hs, Complex.I_sq]
  have ht : 2 • g s ≠ 0 := by
    intro h0
    rw [hsq, h0, hb.zero_left] at hs2
    norm_num at hs2
  have hbsq : ∀ u v, b u v ^ 2 = if 2 • u ≠ 0 ∧ 2 • v ≠ 0 then -1 else 1 := by
    intro u v
    split_ifs with huv
    · have eu := two_nsmul_eq_of_card_le_eight hcardΞ h4g huv.1 ht
      have ev := two_nsmul_eq_of_card_le_eight hcardΞ h4g huv.2 ht
      calc b u v ^ 2 = b (2 • u) v := hsq u v
        _ = b (2 • g s) v := by rw [eu]
        _ = b (g s) (2 • v) := by rw [← hsq, hsq']
        _ = b (g s) (2 • g s) := by rw [ev]
        _ = -1 := by rw [← hsq', hs2]
    · by_cases h2u : 2 • u = 0
      · rw [hsq, h2u, hb.zero_left]
      · have h2v : 2 • v = 0 := by
          by_contra h2v
          exact huv ⟨h2u, h2v⟩
        rw [hsq', h2v, hb.zero_right]
  -- the diagonal and the squares of the entries
  have hdiagP : ∀ x, D x x = if 2 • g x ≠ 0 then Complex.I else 1 := by
    intro x
    have h := hdsq x
    rw [hbsq] at h
    simp only [and_self] at h
    split_ifs at h ⊢ with hP
    · rcases hdiag x with h' | h'
      · rw [h'] at h; norm_num at h
      · exact h'
    · rcases hdiag x with h' | h'
      · exact h'
      · rw [h', Complex.I_sq] at h; norm_num at h
  have hent : ∀ x y, D x y ^ 2 =
      D x o ^ 2 * D y o ^ 2 * (if 2 • g x ≠ 0 ∧ 2 • g y ≠ 0 then -1 else 1) := by
    intro x y
    rw [hkey x y, mul_pow, mul_pow, hbsq]
  have hηsq : ∀ x, D x o ^ 2 = 1 ∨ D x o ^ 2 = -1 := by
    intro x
    have h : (D x o ^ 2 - 1) * (D x o ^ 2 + 1) = 0 := by linear_combination hη4 x
    rcases mul_eq_zero.mp h with h | h
    · exact Or.inl (sub_eq_zero.mp h)
    · exact Or.inr (eq_neg_of_add_eq_zero_left h)
  -- integers: the signs `η(x)²` and the indicator of `2 (a(x) - a(o)) ≠ 0`
  set sz : C → ℤ := fun x => if D x o ^ 2 = 1 then 1 else -1 with hsz
  set pz : C → ℤ := fun x => if 2 • g x ≠ 0 then 1 else 0 with hpz
  have hseq : ∀ x, D x o ^ 2 = (sz x : ℂ) := by
    intro x
    show D x o ^ 2 = ((if D x o ^ 2 = 1 then 1 else -1 : ℤ) : ℂ)
    rcases hηsq x with h | h
    · rw [h]; norm_num
    · rw [h]; norm_num
  have hterm : ∀ x y, D x x * D x y ^ 2 =
      (1 + (Complex.I - 1) * (pz x : ℂ)) *
        ((sz x : ℂ) * (sz y : ℂ) * (1 - 2 * (pz x : ℂ) * (pz y : ℂ))) := by
    intro x y
    rw [hdiagP x, hent x y, hseq x, hseq y]
    by_cases hx : 2 • g x = 0
    · by_cases hy : 2 • g y = 0
      · simp [hpz, hx, hy]
      · simp [hpz, hx, hy]
    · by_cases hy : 2 • g y = 0
      · simp [hpz, hx, hy]
      · simp [hpz, hx, hy]
        ring
  have hp2 : ∀ x, (pz x : ℂ) * (pz x : ℂ) = pz x := by
    intro x; by_cases hx : 2 • g x = 0 <;> simp [hpz, hx]
  -- the value on the third graph
  set S : ℤ := ∑ x, sz x with hS
  set Q : ℤ := ∑ x, pz x * sz x with hQ
  have hsum : ∑ x, ∑ y, D x x * D x y ^ 2 =
      ((S ^ 2 - Q * S : ℤ) : ℂ) + ((Q * S - 2 * Q ^ 2 : ℤ) : ℂ) * Complex.I := by
    have hin : ∀ x, ∑ y, D x x * D x y ^ 2 =
        (sz x : ℂ) * (S : ℂ) + (Complex.I - 1) * ((pz x : ℂ) * (sz x : ℂ)) * (S : ℂ) -
          2 * Complex.I * ((pz x : ℂ) * (sz x : ℂ)) * (Q : ℂ) := by
      intro x
      have hS' : (S : ℂ) = ∑ y, (sz y : ℂ) := by rw [hS]; push_cast; rfl
      have hQ' : (Q : ℂ) = ∑ y, (pz y : ℂ) * (sz y : ℂ) := by rw [hQ]; push_cast; rfl
      rw [Finset.sum_congr rfl fun y _ => hterm x y, hS', hQ', Finset.mul_sum, Finset.mul_sum,
        Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun y _ => ?_
      linear_combination (-2 * (Complex.I - 1) * (sz x : ℂ) * (sz y : ℂ) * (pz y : ℂ)) * hp2 x
    rw [Finset.sum_congr rfl fun x _ => hin x, Finset.sum_sub_distrib, Finset.sum_add_distrib,
      ← Finset.sum_mul, ← Finset.sum_mul, ← Finset.sum_mul, ← Finset.mul_sum, ← Finset.mul_sum]
    have hS' : (S : ℂ) = ∑ y, (sz y : ℂ) := by rw [hS]; push_cast; rfl
    have hQ' : (Q : ℂ) = ∑ y, (pz y : ℂ) * (sz y : ℂ) := by rw [hQ]; push_cast; rfl
    rw [← hS', ← hQ']
    push_cast
    ring
  rw [hsum] at hval
  have hre := congrArg Complex.re hval
  have him := congrArg Complex.im hval
  simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.intCast_re,
    Complex.intCast_im, Complex.I_re, Complex.I_im, Complex.re_ofNat,
    Complex.im_ofNat] at hre him
  have hre' : S ^ 2 - Q * S = 16 := by
    have : ((S ^ 2 - Q * S : ℤ) : ℝ) = 16 := by linarith
    exact_mod_cast this
  have him' : Q * S - 2 * Q ^ 2 = 16 := by
    have : ((Q * S - 2 * Q ^ 2 : ℤ) : ℝ) = 16 := by linarith
    exact_mod_cast this
  nlinarith [sq_nonneg (S - Q), sq_nonneg Q]

/-- **The comparison of Section 50.6, for a map onto the group**: no matrix of the bicharacter
form onto a finite abelian group agrees with the matrix `C` of order eight on one vertex with `k`
loops for `0 ≤ k ≤ 8`, on two vertices joined by `k` parallel edges for `1 ≤ k ≤ 64`, and on two
vertices joined by two parallel edges with a loop at the first. -/
theorem not_agreesOnComparisonGraphs_orderEight_of_bicharacterFormOnto {D : Matrix C C ℂ}
    (hD : HasBicharacterFormOnto D Ξ) : ¬ AgreesOnComparisonGraphs D orderEightComplex := by
  rintro ⟨hloop, hbundle, hthird⟩
  obtain ⟨a, b, c, θ, ha, hb, -, -, hform⟩ := hD
  simp only [partitionFunction_loopGraph] at hloop
  simp only [partitionFunction_bundleGraph] at hbundle
  rw [partitionFunction_bundleLoopGraph, partitionFunction_bundleLoopGraph,
    sum_orderEightComplex_bundleLoop] at hthird
  -- eight colours
  have hcard : Fintype.card C = 8 := by
    have := hloop 0 (by norm_num)
    simp only [pow_zero, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_one] at this
    exact_mod_cast this
  let e : C ≃ Fin 8 := Fintype.equivFinOfCardEq hcard
  -- the entries
  have h4 : ∀ x y, D x y ^ 4 = 1 := by
    intro x y
    let f : Fin 8 × Fin 8 → ℂ := fun p => D (e.symm p.1) (e.symm p.2)
    let g : Fin 8 × Fin 8 → ℂ := fun p => orderEightComplex p.1 p.2
    have hfg : ∀ k, 1 ≤ k → k ≤ Fintype.card (Fin 8 × Fin 8) →
        ∑ p, f p ^ k = ∑ p, g p ^ k := by
      intro k hk1 hk
      simp only [Fintype.card_prod, Fintype.card_fin] at hk
      rw [Fintype.sum_prod_type, Fintype.sum_prod_type, ← hbundle k hk1 (by omega),
        ← e.symm.sum_comp]
      refine Finset.sum_congr rfl fun x _ => ?_
      exact e.symm.sum_comp (fun y => D (e.symm x) y ^ k)
    obtain ⟨q, hq⟩ := exists_eq_of_sum_pow_eq f g hfg (e x, e y)
    simp only [f, g, Equiv.symm_apply_apply] at hq
    rw [hq]
    exact orderEightComplex_pow_four q.1 q.2
  -- the diagonal
  have hdiag : ∀ x, D x x = 1 ∨ D x x = Complex.I := by
    intro x
    let f : Fin 8 → ℂ := fun i => D (e.symm i) (e.symm i)
    let g : Fin 8 → ℂ := fun i => orderEightComplex i i
    have hfg : ∀ k, 1 ≤ k → k ≤ Fintype.card (Fin 8) → ∑ i, f i ^ k = ∑ i, g i ^ k := by
      intro k _ hk
      rw [Fintype.card_fin] at hk
      rw [← hloop k hk]
      exact e.symm.sum_comp (fun y => D y y ^ k)
    obtain ⟨j, hj⟩ := exists_eq_of_sum_pow_eq f g hfg (e x)
    simp only [f, g, Equiv.symm_apply_apply] at hj
    rw [hj, orderEightComplex_diag]
    split_ifs
    · exact Or.inr rfl
    · exact Or.inl rfl
  have htrace : ∑ x, D x x = 4 + 4 * Complex.I := by
    have := hloop 1 (by norm_num)
    simp only [pow_one] at this
    rw [this, sum_orderEightComplex_diag]
  exact false_of_bicharacterFormOnto_of_entries ha hb hform hcard h4 hdiag htrace hthird

/-- **The comparison of Section 50.6** (matrices of group type): no matrix
`D(x, x') = c θ(x) θ(x') b(a(x), a(x'))`, with `a` onto a finite abelian group and fibres of one
size, agrees with the matrix `C` of order eight on one vertex with `k` loops for `0 ≤ k ≤ 8`, on
two vertices joined by `k` parallel edges for `1 ≤ k ≤ 64`, and on two vertices joined by two
parallel edges with a loop at the first. -/
theorem not_agreesOnComparisonGraphs_orderEight_of_bicharacterFormEqualClasses
    {D : Matrix C C ℂ} (hD : HasBicharacterFormEqualClasses D Ξ) :
    ¬ AgreesOnComparisonGraphs D orderEightComplex :=
  not_agreesOnComparisonGraphs_orderEight_of_bicharacterFormOnto hD.hasBicharacterFormOnto

/-- No matrix of the bicharacter form onto a finite abelian group has the values of the matrix of
order eight on every plane multigraph. -/
theorem not_hasPlanarValuesOf_orderEight_of_bicharacterFormOnto {D : Matrix C C ℂ}
    (hD : HasBicharacterFormOnto D Ξ) : ¬ HasPlanarValuesOf D orderEightComplex := fun h =>
  not_agreesOnComparisonGraphs_orderEight_of_bicharacterFormOnto hD h.agrees_on_comparison_graphs

/-- **Section 50.6, matrices of group type**: no matrix of the bicharacter form with classes of
one size on a finite abelian group has the values of the matrix of order eight on every plane
multigraph. -/
theorem not_hasPlanarValuesOf_orderEight_of_bicharacterFormEqualClasses {D : Matrix C C ℂ}
    (hD : HasBicharacterFormEqualClasses D Ξ) : ¬ HasPlanarValuesOf D orderEightComplex :=
  not_hasPlanarValuesOf_orderEight_of_bicharacterFormOnto hD.hasBicharacterFormOnto

end Comparison

end SymPlGH.Paper.OrderEight
