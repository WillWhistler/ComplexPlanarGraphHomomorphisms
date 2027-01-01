module

public import SymPlGH.Paper.Classification.B3ForwardPart
public import SymPlGH.Paper.NormalForm.TypesValueBipartite

/-!
# Two twinned block expansions with proportional power sums reduce to each other

Let `B` and `D` be twinned expansions of one rectangular matrix `H`, read as
bipartite blocks, whose power sums are proportional at every degree on each
side: `μ_i(d) = κ(d) μ'_i(d)` on the rows and `ν_j(d) = κ'(d) ν'_j(d)` on the
columns. On every bipartite graph with its sides named,

  `Z_B(G) = (c/c')^{|E|} ∏_{u left} κ(deg u) ∏_{w right} κ'(deg w) · Z_D(G)`,

by the summation over the twins of each vertex. The power sums depend on the
degree only modulo a common order `N` of the phases, so the factors may be
chosen periodic, and they are computed in polynomial time from the degrees of
the two sides. So the bipartite problem of `B` reduces to that of `D` by one
query, and by Theorem 2.3 the problem of the bipartite double of `B` to that of
the bipartite double of `D`.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Paper

open PlanarCounting.Statement SymPlGH.GHStatement SymPlGH.Structure.Grid
open PlanarHom.Complexity
open scoped BigOperators
open SymPlGH.GHStatement (conjugateClosedExactField)
open SymPlGH.Statement (conjugateClosedQbarField_mem)
open SymPlGH.TwoSorted PlanarHom.Complexity.PairProjectionMachines

section Bipartite

variable {Lc Rc I J : Type} [Fintype Lc] [Fintype Rc] [Fintype I] [Fintype J] [DecidableEq I]
  [DecidableEq J] {H : Matrix I J Qbar} {M : Matrix Lc Rc Qbar}

/-- A power of every phase, on both sides, that is one. -/
def blockExpansionPeriod (T : TwinnedBlockExpansion H M) : ℕ :=
  (∏ x, orderOf (T.rowPhase x)) * ∏ y, orderOf (T.colPhase y)

omit [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J] in
theorem blockExpansionPeriod_pos (T : TwinnedBlockExpansion H M) : 0 < blockExpansionPeriod T :=
  Nat.mul_pos (Finset.prod_pos fun x _ => (T.rowPhase_finOrder x).orderOf_pos)
    (Finset.prod_pos fun y _ => (T.colPhase_finOrder y).orderOf_pos)

omit [Fintype I] [Fintype J] [DecidableEq J] in
/-- The row power sums depend on the degree only modulo a multiple of the
period. -/
theorem blockExpansion_rowPowerSum_mod (T : TwinnedBlockExpansion H M) {N : ℕ}
    (h : blockExpansionPeriod T ∣ N) (i : I) (d : ℕ) :
    T.rowPowerSum i d = T.rowPowerSum i (d % N) := by
  unfold TwinnedBlockExpansion.rowPowerSum
  refine Finset.sum_congr rfl fun x _ => pow_mod_of_pow_eq_one ?_ d
  exact orderOf_dvd_iff_pow_eq_one.mp ((Dvd.dvd.mul_right (Finset.dvd_prod_of_mem
    (fun x => orderOf (T.rowPhase x)) (Finset.mem_univ x)) _).trans h)

omit [Fintype I] [Fintype J] [DecidableEq I] in
/-- The column power sums depend on the degree only modulo a multiple of the
period. -/
theorem blockExpansion_colPowerSum_mod (T : TwinnedBlockExpansion H M) {N : ℕ}
    (h : blockExpansionPeriod T ∣ N) (j : J) (d : ℕ) :
    T.colPowerSum j d = T.colPowerSum j (d % N) := by
  unfold TwinnedBlockExpansion.colPowerSum
  refine Finset.sum_congr rfl fun y _ => pow_mod_of_pow_eq_one ?_ d
  exact orderOf_dvd_iff_pow_eq_one.mp ((Dvd.dvd.mul_left (Finset.dvd_prod_of_mem
    (fun y => orderOf (T.colPhase y)) (Finset.mem_univ y)) _).trans h)

end Bipartite

/-- **A twinned block expansion reduces to one with proportional power sums.**
For blocks `B` and `D` over exact fields whose matrices are twinned
expansions `T`, `T'` of one matrix, with proportional power sums at every
degree on each side, the problem of the bipartite double of `B` reduces to
that of the bipartite double of `D`. -/
theorem nonempty_blockExpansionQuery {l r l₀ r₀ : ℕ} (F F₀ : ExactFieldPresentation)
    (B : Fin l → Fin r → F.K) (D : Fin l₀ → Fin r₀ → F₀.K) {I J : Type} [Fintype I]
    [DecidableEq I] [Fintype J] [DecidableEq J] {H : Matrix I J Qbar}
    (T : TwinnedBlockExpansion H (Matrix.of fun x y => F.intoQbar (B x y)))
    (T' : TwinnedBlockExpansion H (Matrix.of fun x y => F₀.intoQbar (D x y)))
    (propR : ∀ d, ∃ κ : Qbar, ∀ i, T.rowPowerSum i d = κ * T'.rowPowerSum i d)
    (propC : ∀ d, ∃ κ : Qbar, ∀ j, T.colPowerSum j d = κ * T'.colPowerSum j d) :
    Nonempty (PublicFiniteQuery (SymPlGH.Paper.bipartiteDouble F B)
      (SymPlGH.Paper.bipartiteDouble F₀ D)) := by
  classical
  set N := blockExpansionPeriod T * blockExpansionPeriod T' with hNdef
  have hN : 0 < N := Nat.mul_pos (blockExpansionPeriod_pos T) (blockExpansionPeriod_pos T')
  let κ : ℕ → Qbar := fun r => Classical.choose (propR r)
  let κ' : ℕ → Qbar := fun r => Classical.choose (propC r)
  let g : ℕ → Qbar := fun d => κ (d % N)
  let g' : ℕ → Qbar := fun d => κ' (d % N)
  have hg : ∀ i d, T.rowPowerSum i d = g d * T'.rowPowerSum i d := by
    intro i d
    rw [blockExpansion_rowPowerSum_mod T (Dvd.intro _ rfl) i d,
      blockExpansion_rowPowerSum_mod T' (Dvd.intro_left _ rfl) i d]
    exact Classical.choose_spec (propR (d % N)) i
  have hg' : ∀ j d, T.colPowerSum j d = g' d * T'.colPowerSum j d := by
    intro j d
    rw [blockExpansion_colPowerSum_mod T (Dvd.intro _ rfl) j d,
      blockExpansion_colPowerSum_mod T' (Dvd.intro_left _ rfl) j d]
    exact Classical.choose_spec (propC (d % N)) j
  -- the data, in one exact field
  let datum : Unit ⊕ Fin N ⊕ Fin N → Qbar :=
    Sum.elim (fun _ => T.scale / T'.scale) (Sum.elim (fun r => κ r) (fun r => κ' r))
  let constants : Finset Qbar := (F.extensionConstants ∪ F₀.extensionConstants) ∪
    Finset.univ.image datum
  let L := conjugateClosedExactField constants
  let ιP := F.intoGenerated constants (Finset.subset_union_left.trans Finset.subset_union_left)
  let ι₀ := F₀.intoGenerated constants (Finset.subset_union_right.trans Finset.subset_union_left)
  let w : Unit ⊕ Fin N ⊕ Fin N → L.K := fun i =>
    ⟨datum i, conjugateClosedQbarField_mem constants _
      (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩))⟩
  have hw : ∀ i, L.intoQbar (w i) = datum i := fun _ => rfl
  let pick : (Fin N → L.K) → ℕ → L.K := fun c d =>
    ∑ r : Fin N, (if d % N = r.val then 1 else 0) * c r
  have hpick : ∀ (c : Fin N → L.K) (c' : ℕ → Qbar), (∀ r : Fin N, L.intoQbar (c r) = c' r) →
      ∀ d, L.intoQbar (pick c d) = c' (d % N) := by
    intro c c' hc d
    simp only [pick, map_sum, map_mul, apply_ite L.intoQbar, map_one, map_zero, hc]
    rw [Finset.sum_eq_single ⟨d % N, Nat.mod_lt d hN⟩]
    · simp
    · intro r _ hr
      rw [ite_eq_right_iff.mpr (fun h => absurd (Fin.ext h.symm) hr), zero_mul]
    · intro h
      exact absurd (Finset.mem_univ _) h
  let RLL : ℕ → L.K := pick fun r => w (.inr (.inl r))
  let RRL : ℕ → L.K := pick fun r => w (.inr (.inr r))
  have hRLL : ∀ d, L.intoQbar (RLL d) = g d := hpick _ (fun r => κ r) (fun _ => rfl)
  have hRRL : ∀ d, L.intoQbar (RRL d) = g' d := hpick _ (fun r => κ' r) (fun _ => rfl)
  -- the identity in `L`
  have identity : ∀ input : SymPlGH.TwoSorted.PlaneInput,
      ιP (SymPlGH.TwoSorted.bareValue (SymPlGH.TwoSorted.unmarkedPresentation F B) input) =
        (w (.inl ()) ^ input.val.edges.length *
          ((∏ u, RLL (input.val.leftDegree u)) * ∏ v, RRL (input.val.rightDegree v))) *
          ι₀ (SymPlGH.TwoSorted.bareValue (SymPlGH.TwoSorted.unmarkedPresentation F₀ D) input) := by
    intro input
    apply L.intoQbar.injective
    let left : Fin input.val.edges.length → Fin input.val.leftVertices :=
      fun ε => ⟨(input.val.edges.get ε).1, ((Classical.choose input.property) ε).1⟩
    let right : Fin input.val.edges.length → Fin input.val.rightVertices :=
      fun ε => ⟨(input.val.edges.get ε).2, ((Classical.choose input.property) ε).2⟩
    have hP : L.intoQbar (ιP (SymPlGH.TwoSorted.bareValue
        (SymPlGH.TwoSorted.unmarkedPresentation F B) input)) =
        bipartiteSum left right (Matrix.of fun x y => F.intoQbar (B x y)) := by
      change F.intoQbar (sortedSum input B) = _
      rw [map_sortedSum]
      rfl
    have hQ : L.intoQbar (ι₀ (SymPlGH.TwoSorted.bareValue
        (SymPlGH.TwoSorted.unmarkedPresentation F₀ D) input)) =
        bipartiteSum left right (Matrix.of fun x y => F₀.intoQbar (D x y)) := by
      change F₀.intoQbar (sortedSum input D) = _
      rw [map_sortedSum]
      rfl
    have formula := bipartiteSum_eq_of_powerSum T' T g g' hg hg' left right
    have hdegL : ∀ u, (bipartiteGraph left right).degree (.inl u) = input.val.leftDegree u :=
      fun u => SymPlGH.Structure.sortedGraph_degree_inl input u
    have hdegR : ∀ v, (bipartiteGraph left right).degree (.inr v) = input.val.rightDegree v :=
      fun v => SymPlGH.Structure.sortedGraph_degree_inr input v
    rw [Fintype.card_fin] at formula
    simp only [hdegL, hdegR] at formula
    rw [hP, formula, map_mul, map_mul, map_mul, map_pow, map_prod, map_prod, hw, hQ]
    simp only [hRLL, hRRL, datum, Sum.elim_inl]
    ring
  -- the factor is computed in polynomial time
  let src := BitEncoding.ofLocal SymPlGH.TwoSorted.publicInputBits
  let enc := numberFieldEncoding L.planarHomBasis
  have hgraph : FP src SymPlGH.GHStatement.publicInputBits PlaneInput.toOrdinaryInput :=
    PlaneInput.toOrdinaryBitized_polytime
  have hpickFP : ∀ c : Fin N → L.K, FP BitEncoding.unaryNat enc (pick c) := by
    intro c
    refine SymPlGH.Paper.Witnesses.fp_finsetSum L.planarHomBasis BitEncoding.unaryNat
      Finset.univ _ fun r _ => ?_
    have hind : FP BitEncoding.unaryNat enc (fun d : ℕ => if d % N = r.val then (1 : L.K) else 0) :=
      ((SymPlGH.Structure.fp_residueMember N [r.val]).comp
        (PlanarHom.ArithmeticCircuitPrimitives.fp_bool_unary enc
          fun b => if b then (1 : L.K) else 0)).congr fun d => by
        by_cases h : d % N = r.val <;> simp [h]
    exact (hind.pair (fp_const BitEncoding.unaryNat enc (c r))).comp
      (PlanarHom.FixedFieldArithmetic.fp_multiplication L.planarHomBasis)
  have hlocal := fp_sideProduct L RLL RRL (hpickFP _) (hpickFP _)
  have hscale : FP src enc (fun input : PlaneInput => w (.inl ()) ^ input.val.edges.length) :=
    ((hgraph.comp fp_publicEdgeCount).comp
      (PlanarHom.FixedPowerMachines.fp_power L.planarHomBasis (w (.inl ())))).congr fun input => by
        simp [PlaneInput.toOrdinaryInput, GraphCode.toOrdinaryCode]
  have hs := (hscale.pair hlocal).comp
    (PlanarHom.FixedFieldArithmetic.fp_multiplication L.planarHomBasis)
  rw [bipartiteDouble_eq_symmetricBlockPresentation F B,
    bipartiteDouble_eq_symmetricBlockPresentation F₀ D]
  exact SymPlGH.Classification.nonempty_sortedScaledQuery
    (SymPlGH.TwoSorted.unmarkedPresentation F B) (SymPlGH.TwoSorted.unmarkedPresentation F₀ D)
    L ιP ι₀ _ hs identity

end SymPlGH.Paper
