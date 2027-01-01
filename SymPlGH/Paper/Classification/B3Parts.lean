module

public import SymPlGH.Paper.Classification.B3Scaled
public import SymPlGH.Paper.NormalForm.ForwardFP
public import SymPlGH.Paper.NormalForm.TypesValue
public import SymPlGH.Paper.Classification.BridgesForm

/-!
# Two twinned expansions with proportional power sums reduce to each other

Let `D` and `D'` be twinned expansions of one matrix `H`, the matrices of
presentations `Q` and `Q'`, whose power sums are proportional at every degree:
`μ_b(d) = κ(d) μ'_b(d)` for all indices `b`. By the identity after Lemma 3.2,

  `Z_D(G) = (c/c')^{|E|} ∏_v κ(deg v) · Z_{D'}(G)`

on every finite multigraph. The power sums depend on `d` only modulo a common
order `N` of the phases, so `κ` may be chosen periodic: one value at each
residue modulo `N`. The factor is then computed in polynomial time from the
number of edges and the degrees, and the problem of `Q` reduces to that of
`Q'` by one query. Two Hadamard parts of one normal form have proportional
power sums with nonzero constants, so their problems reduce to each other.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Classification

open PlanarCounting.Statement SymPlGH.GHStatement SymPlGH.Structure.Grid
open PlanarHom.Complexity SymPlGH.Paper
open SymPlGH.GHStatement (conjugateClosedExactField)
open SymPlGH.Statement (conjugateClosedQbarField_mem)
open scoped BigOperators

section Expansion

variable {C I : Type} [Fintype C] [Fintype I] [DecidableEq I] {H : Matrix I I Qbar}
  {D : Matrix C C Qbar}

/-- A power of every phase that is one. -/
def expansionPeriod (T : TwinnedExpansion H D) : ℕ := ∏ x, orderOf (T.phase x)

omit [Fintype I] [DecidableEq I] in
theorem expansionPeriod_pos (T : TwinnedExpansion H D) : 0 < expansionPeriod T :=
  Finset.prod_pos fun x _ => (T.phase_finOrder x).orderOf_pos

omit [Fintype I] [DecidableEq I] in
theorem expansion_phase_pow_of_dvd (T : TwinnedExpansion H D) {N : ℕ}
    (h : expansionPeriod T ∣ N) (x : C) : T.phase x ^ N = 1 :=
  orderOf_dvd_iff_pow_eq_one.mp
    ((Finset.dvd_prod_of_mem (fun x => orderOf (T.phase x)) (Finset.mem_univ x)).trans h)

omit [Fintype I] in
/-- The power sums depend on the degree only modulo a multiple of the period. -/
theorem expansion_powerSum_mod (T : TwinnedExpansion H D) {N : ℕ} (h : expansionPeriod T ∣ N)
    (b : I) (d : ℕ) : T.powerSum b d = T.powerSum b (d % N) := by
  unfold TwinnedExpansion.powerSum
  exact Finset.sum_congr rfl fun x _ => pow_mod_of_pow_eq_one (expansion_phase_pow_of_dvd T h x) d

end Expansion

/-- **A twinned expansion reduces to one with proportional power sums.** For
presentations `Q`, `Q'` whose matrices are twinned expansions `T`, `T'` of one
matrix, with `μ_b(d) = κ(d) μ'_b(d)` at every degree, the problem of `Q`
reduces to that of `Q'`. -/
theorem nonempty_expansionQuery {n n' : ℕ} (Q : Presentation n) (Q' : Presentation n')
    {I : Type} [Fintype I] [DecidableEq I] {H : Matrix I I Qbar}
    (T : TwinnedExpansion H (Matrix.of Q.denotation.table))
    (T' : TwinnedExpansion H (Matrix.of Q'.denotation.table))
    (prop : ∀ d, ∃ κ : Qbar, ∀ b, T.powerSum b d = κ * T'.powerSum b d) :
    Nonempty (PublicFiniteQuery Q Q') := by
  classical
  set N := expansionPeriod T * expansionPeriod T' with hNdef
  have hN : 0 < N := Nat.mul_pos (expansionPeriod_pos T) (expansionPeriod_pos T')
  let κ : ℕ → Qbar := fun r => Classical.choose (prop r)
  let g : ℕ → Qbar := fun d => κ (d % N)
  have hg : ∀ b d, T.powerSum b d = g d * T'.powerSum b d := by
    intro b d
    rw [expansion_powerSum_mod T (Dvd.intro _ rfl) b d, expansion_powerSum_mod T' (Dvd.intro_left _ rfl) b d]
    exact Classical.choose_spec (prop (d % N)) b
  -- the data, in one exact field
  let datum : Unit ⊕ Fin N → Qbar := Sum.elim (fun _ => T.scale / T'.scale) (fun r => κ r)
  let constants : Finset Qbar := (Q.field.extensionConstants ∪ Q'.field.extensionConstants) ∪
    Finset.univ.image datum
  let L := conjugateClosedExactField constants
  let ιQ := Q.field.intoGenerated constants
    (Finset.subset_union_left.trans Finset.subset_union_left)
  let ιQ' := Q'.field.intoGenerated constants
    (Finset.subset_union_right.trans Finset.subset_union_left)
  let w : Unit ⊕ Fin N → L.K := fun i =>
    ⟨datum i, conjugateClosedQbarField_mem constants _
      (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩))⟩
  have hw : ∀ i, L.intoQbar (w i) = datum i := fun _ => rfl
  let RL : ℕ → L.K := fun d => ∑ r : Fin N, (if d % N = r.val then 1 else 0) * w (.inr r)
  have hRL : ∀ d, L.intoQbar (RL d) = g d := by
    intro d
    simp only [RL, map_sum, map_mul, apply_ite L.intoQbar, map_one, map_zero, hw]
    rw [Finset.sum_eq_single ⟨d % N, Nat.mod_lt d hN⟩]
    · simp [datum, g]
    · intro r _ hr
      rw [ite_eq_right_iff.mpr (fun h => absurd (Fin.ext h.symm) hr), zero_mul]
    · intro h
      exact absurd (Finset.mem_univ _) h
  let s : PlaneGraphInput → L.K := fun input =>
    w (.inl ()) ^ input.val.edges.length *
      ∏ v, RL ((input.val.toGraph (Classical.choose input.property)).degree v)
  -- the identity in `L`
  have identity : ∀ input, ιQ (value Q input) = s input * ιQ' (value Q' input) := by
    intro input
    apply L.intoQbar.injective
    let G := input.val.toGraph (Classical.choose input.property)
    have hQ : Q.field.intoQbar (value Q input) = homSum G (Matrix.of Q.denotation.table) := by
      change Q.field.intoQbar (homSum G Q.interaction.table) = _
      rw [map_homSum]
      rfl
    have hQ' : Q'.field.intoQbar (value Q' input) =
        homSum G (Matrix.of Q'.denotation.table) := by
      change Q'.field.intoQbar (homSum G Q'.interaction.table) = _
      rw [map_homSum]
      rfl
    have formula := homSum_eq_of_powerSum T' T g hg G
    rw [Fintype.card_fin] at formula
    change Q.field.intoQbar (value Q input) =
      L.intoQbar (w (.inl ()) ^ input.val.edges.length * ∏ v, RL (G.degree v)) *
        Q'.field.intoQbar (value Q' input)
    rw [hQ, hQ', formula, map_mul, map_pow, map_prod, hw]
    simp only [hRL]
    rfl
  -- the factor is computed in polynomial time
  let enc := numberFieldEncoding L.planarHomBasis
  have hscale : FP publicInputBits enc (fun input : PlaneGraphInput =>
      w (.inl ()) ^ input.val.edges.length) :=
    fp_publicEdgeCount.comp (PlanarHom.FixedPowerMachines.fp_power L.planarHomBasis _)
  have hRL1 : FP BitEncoding.unaryNat enc RL := by
    refine SymPlGH.Paper.Witnesses.fp_finsetSum L.planarHomBasis BitEncoding.unaryNat
      Finset.univ _ fun r _ => ?_
    have hind : FP BitEncoding.unaryNat enc (fun d : ℕ => if d % N = r.val then (1 : L.K) else 0) :=
      ((SymPlGH.Structure.fp_residueMember N [r.val]).comp
        (PlanarHom.ArithmeticCircuitPrimitives.fp_bool_unary enc
          fun b => if b then (1 : L.K) else 0)).congr fun d => by
        by_cases h : d % N = r.val <;> simp [h]
    exact (hind.pair (fp_const BitEncoding.unaryNat enc (w (.inr r)))).comp
      (PlanarHom.FixedFieldArithmetic.fp_multiplication L.planarHomBasis)
  have hlocal : FP publicInputBits enc (fun input : PlaneGraphInput =>
      ∏ v, RL ((input.val.toGraph (Classical.choose input.property)).degree v)) := by
    refine ((fp_tieSheetDegreeList.comp (PlanarHom.ListMapMachines.fp_map
      BitEncoding.unaryNat enc RL hRL1)).comp
        (PlanarHom.MaterializedFieldListMachines.fp_product L.planarHomBasis)).congr fun input => ?_
    simp only [Function.comp_apply, tieSheetDegreeList_eq_ofFn, List.map_ofFn, List.prod_ofFn]
  have hs : FP publicInputBits enc s :=
    (hscale.pair hlocal).comp (PlanarHom.FixedFieldArithmetic.fp_multiplication L.planarHomBasis)
  exact nonempty_scaledQuery Q Q' L ιQ ιQ' s hs identity

/-- **Twinned expansions with proportional power sums, both ways.** If the
power sums are proportional at every degree with nonzero constants, the
problems of `Q` and `Q'` reduce to each other. -/
theorem nonempty_expansionQueries {n n' : ℕ} (Q : Presentation n) (Q' : Presentation n')
    {I : Type} [Fintype I] [DecidableEq I] {H : Matrix I I Qbar}
    (T : TwinnedExpansion H (Matrix.of Q.denotation.table))
    (T' : TwinnedExpansion H (Matrix.of Q'.denotation.table))
    (prop : ∀ d, ∃ κ : Qbar, κ ≠ 0 ∧ ∀ b, T'.powerSum b d = κ * T.powerSum b d) :
    Nonempty (PublicFiniteQuery Q Q') ∧ Nonempty (PublicFiniteQuery Q' Q) := by
  refine ⟨nonempty_expansionQuery Q Q' T T' fun d => ?_,
    nonempty_expansionQuery Q' Q T' T fun d => ?_⟩
  · obtain ⟨κ, hκ, h⟩ := prop d
    exact ⟨κ⁻¹, fun b => by rw [h b, ← mul_assoc, inv_mul_cancel₀ hκ, one_mul]⟩
  · obtain ⟨κ, -, h⟩ := prop d
    exact ⟨κ, h⟩

/-- **Two Hadamard parts of one normal form reduce to each other** (the
identity after Lemma 3.2). -/
theorem HadamardPart.nonempty_queries {X : Type} {A : X → X → Qbar} {F : SymPlGH.Classification.NormalForm A}
    {n n' : ℕ} {Q : Presentation n} {Q' : Presentation n'}
    (S : HadamardPart F Q.denotation.table) (S' : HadamardPart F Q'.denotation.table) :
    Nonempty (PublicFiniteQuery Q Q') ∧ Nonempty (PublicFiniteQuery Q' Q) :=
  nonempty_expansionQueries Q Q' S.twinned.toExpansion S'.twinned.toExpansion fun d => by
    obtain ⟨κ, hκ, h⟩ := F.twins.proportional S.powerSums S'.powerSums d
    exact ⟨κ, hκ, fun a => (S'.twinned.powerSum_toExpansion a d).trans
      ((h a).trans (congrArg (κ * ·) (S.twinned.powerSum_toExpansion a d).symm))⟩

end SymPlGH.Classification
