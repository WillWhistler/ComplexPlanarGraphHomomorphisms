module

public import SymPlGH.Paper.NormalForm.ForwardFPBipartite
public import SymPlGH.Paper.Classification.B3ForwardScaled

/-!
# Theorem B (3): a block in normal form reduces to its Hadamard part

Let `A` be a block in normal form and `D` a Hadamard part of it. By the value
formula of Theorem B (2),

  `Z_A(G) = (λ/μ)^{|E|} ∏_v r(deg v) · Z_D(G) · ∏_j I(G, S_j; κ_j)`,

and every factor but `Z_D(G)` is computed in polynomial time in one exact
field containing all the data (Theorem 5.1). So one query to the problem of
`D` on the same graph, multiplied by the computed scalar, gives the value of
`A`: the problem of `A` reduces to that of `D`. For a bipartite block the
identity holds on every bipartite input with named sides, with the local
factors of the rows at the left vertices and of the columns at the right ones,
and the problem of a bipartite double is the bipartite problem of its block
(Theorem 2.3).

* `nonempty_partQuery`: nonbipartite blocks;
* `nonempty_partQuery_bipartite`: bipartite blocks.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Paper

open PlanarCounting.Statement SymPlGH.GHStatement SymPlGH.Structure.Grid
open PlanarHom.Complexity
open scoped BigOperators

open SymPlGH.GHStatement (conjugateClosedExactField)
open SymPlGH.Statement (conjugateClosedQbarField_mem)

/-- **Theorem B (3), forward reduction, nonbipartite blocks.** Let `P` and `Q`
be exact presentations, the matrix of `P` in normal form `F`, and the matrix of
`Q` a Hadamard part of `F`: `Q(y, y') = μ ψ_y ψ_{y'} H(a_y, a_{y'})` with
root-of-unity phases whose power sums are `c(d) ε_a(d)` against the multipliers
`ε` of the profile law, with `c(d) ≠ 0` off the set `Z` of degrees at which
every class vanishes. Then the problem of `P` reduces to that of `Q` by one
query on the same graph: by the value formula (Theorem B (2)) the value of `P`
is that of `Q` times the edge scalar, the local factors and the Ising sums,
all computed in polynomial time (Theorem 5.1). -/
theorem nonempty_partQuery {q m : ℕ} (P : Presentation q) (Q : Presentation m)
    (F : NormalForm P.denotation.table) {index : Fin m → Fin F.order} {ψ : Fin m → Qbar} {μ : Qbar}
    (hμ0 : μ ≠ 0) (hψ : ∀ y, IsOfFinOrder (ψ y))
    (entry : ∀ y y', Q.denotation.table y y' = μ * ψ y * ψ y' * F.hadamard (index y) (index y'))
    {ε : Fin F.order → ℕ → Qbar} {π : ℕ → Qbar → Qbar} {c : ℕ → Qbar} {Z : Set ℕ}
    (hprof : ∀ a d, phaseProfile F.phase F.magnitude 0 a d = ε a d • π d)
    (hZdef : ∀ d ∈ Z, ∀ a, phaseProfile F.phase F.magnitude 0 a d = 0)
    (hc : ∀ d, d ∉ Z → c d ≠ 0) (hμ : ∀ a d, indexPowerSum index ψ a d = c d * ε a d) :
    Nonempty (PublicFiniteQuery P Q) := by
  classical
  set N := F.commonPeriod ψ with hNdef
  have hN : 0 < N := F.commonPeriod_pos hψ
  -- the data, as algebraic numbers
  let datum : Unit ⊕ Fin F.bits ⊕ (Fin F.order × Fin F.twins) ⊕ Fin N → Qbar :=
    Sum.elim (fun _ => F.scale / μ) (Sum.elim F.coupling
      (Sum.elim (fun p => F.magnitude p.2 * F.phase 0 p.1 p.2)
        (fun r => F.residueCoeff index ψ r)))
  let constants : Finset Qbar := (P.field.extensionConstants ∪ Q.field.extensionConstants) ∪
    Finset.univ.image datum
  let L := conjugateClosedExactField constants
  let ιP := P.field.intoGenerated constants
    (Finset.subset_union_left.trans Finset.subset_union_left)
  let ιQ := Q.field.intoGenerated constants
    (Finset.subset_union_right.trans Finset.subset_union_left)
  let w : Unit ⊕ Fin F.bits ⊕ (Fin F.order × Fin F.twins) ⊕ Fin N → L.K := fun i =>
    ⟨datum i, conjugateClosedQbarField_mem constants _
      (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩))⟩
  have hw : ∀ i, L.intoQbar (w i) = datum i := fun _ => rfl
  have hιP : ∀ x, L.intoQbar (ιP x) = P.field.intoQbar x := fun _ => rfl
  have hιQ : ∀ x, L.intoQbar (ιQ x) = Q.field.intoQbar x := fun _ => rfl
  let κL : Fin F.bits → L.K := fun j => w (.inr (.inl j))
  let RL : ℕ → L.K := fun d => ∑ r : Fin N, (if d % N = r.val then 1 else 0) *
    (w (.inr (.inr (.inr r))) * ∑ k, w (.inr (.inr (.inl (F.residueIndex index ψ r, k)))) ^ d)
  have hRL : ∀ d, L.intoQbar (RL d) = F.partFactor index ψ d := by
    intro d
    rw [F.partFactor_eq_residueFactor hψ hprof hZdef hc hμ d]
    simp only [RL, NormalForm.residueFactor, map_sum, map_mul, apply_ite L.intoQbar, map_one,
      map_zero, map_pow, hw, datum, Sum.elim_inr, Sum.elim_inl]
    rfl
  -- the identity in `L`
  have identity : ∀ input : PlaneGraphInput, ιP (value P input) =
      w (.inl ()) ^ input.val.edges.length *
        (∏ v, RL ((input.val.toGraph (Classical.choose input.property)).degree v)) *
        ιQ (value Q input) *
        ∏ j, requestedSpinIsingValue L (κL j) input
          (fun v => F.periodicSign ψ ((input.val.toGraph
            (Classical.choose input.property)).degree v) j) := by
    intro input
    apply L.intoQbar.injective
    let g := input.val.toGraph (Classical.choose input.property)
    have hP : P.field.intoQbar (value P input) = homSum g P.denotation.table := by
      change P.field.intoQbar (homSum g P.interaction.table) = _
      rw [map_homSum]
      rfl
    have hQ : Q.field.intoQbar (value Q input) = homSum g Q.denotation.table := by
      change Q.field.intoQbar (homSum g Q.interaction.table) = _
      rw [map_homSum]
      rfl
    have formula := NormalForm.homSum_eq_of_part_signs (F := F) hμ0 entry hprof hZdef hc hμ
      (F.periodicSign ψ) (fun d s a => F.periodicSign_spec ψ d s a) g
    rw [Fintype.card_fin] at formula
    have : CharZero L.K := charZero_of_injective_algebraMap (algebraMap ℚ L.K).injective
    rw [hιP, hP, formula]
    simp only [map_mul, map_pow, map_prod, hw, hRL, hιQ, hQ, requestedSpinIsingValue,
      map_siteInsertedIsingSum L.intoQbar, datum, Sum.elim_inl, Sum.elim_inr, κL]
    rfl
  -- the factors are computed in polynomial time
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
    have hpow : FP BitEncoding.unaryNat enc (fun d : ℕ =>
        ∑ k, w (.inr (.inr (.inl (F.residueIndex index ψ r, k)))) ^ d) :=
      SymPlGH.Paper.Witnesses.fp_finsetSum L.planarHomBasis BitEncoding.unaryNat Finset.univ _
        fun k _ => PlanarHom.FixedPowerMachines.fp_power L.planarHomBasis _
    have hcoef := ((fp_const BitEncoding.unaryNat enc (w (.inr (.inr (.inr r))))).pair hpow).comp
      (PlanarHom.FixedFieldArithmetic.fp_multiplication L.planarHomBasis)
    exact (hind.pair hcoef).comp (PlanarHom.FixedFieldArithmetic.fp_multiplication L.planarHomBasis)
  have hlocal : FP publicInputBits enc (fun input : PlaneGraphInput =>
      ∏ v, RL ((input.val.toGraph (Classical.choose input.property)).degree v)) := by
    refine ((fp_tieSheetDegreeList.comp (PlanarHom.ListMapMachines.fp_map
      BitEncoding.unaryNat enc RL hRL1)).comp
        (PlanarHom.MaterializedFieldListMachines.fp_product L.planarHomBasis)).congr fun input => ?_
    simp only [Function.comp_apply, tieSheetDegreeList_eq_ofFn, List.map_ofFn, List.prod_ofFn]
  have hising := SymPlGH.Structure.fp_isingProduct L κL (F.periodicSign ψ) N hN
    (F.periodicSign_periodic ψ)
  have hs : FP publicInputBits enc (fun input : PlaneGraphInput =>
      w (.inl ()) ^ input.val.edges.length *
        (∏ v, RL ((input.val.toGraph (Classical.choose input.property)).degree v)) *
        ∏ j, requestedSpinIsingValue L (κL j) input
          (fun v => F.periodicSign ψ ((input.val.toGraph
            (Classical.choose input.property)).degree v) j)) :=
    (((hscale.pair hlocal).comp
      (PlanarHom.FixedFieldArithmetic.fp_multiplication L.planarHomBasis)).pair hising).comp
        (PlanarHom.FixedFieldArithmetic.fp_multiplication L.planarHomBasis)
  exact SymPlGH.Classification.nonempty_scaledQuery P Q L ιP ιQ _ hs fun input =>
    (identity input).trans (by ring)

section Bipartite

open SymPlGH.TwoSorted PlanarHom.Complexity.PairProjectionMachines

/-- **Theorem B (3), forward reduction, bipartite blocks.** Let `B` and `D` be
rectangular matrices over exact fields, `B` in bipartite normal form `F` over
the algebraic numbers and `D` a Hadamard part of it:
`D(y, y') = μ ψ_y ψ'_{y'} H(a_y, a'_{y'})` with root-of-unity phases whose power
sums on each side are `c(d) ε_a(d)` against the multipliers of the profile law of
that side, `c(d) ≠ 0` off the degrees at which every class of that side
vanishes. Then the problem of the bipartite double of `B` reduces to that of
the bipartite double of `D`: by the value formula (Theorem B (2)) on every
bipartite input with named sides the value of `B` is that of `D` times the
edge scalar, the local factors of the two sides and the Ising sums, all
computed in polynomial time (Theorem 5.1 and Lemma 4.7), and the problem of a
bipartite double is the bipartite problem of its block (Theorem 2.3). -/
theorem nonempty_partQuery_bipartite {l r l₀ r₀ : ℕ} (F F₀ : ExactFieldPresentation)
    (B : Fin l → Fin r → F.K) (D : Fin l₀ → Fin r₀ → F₀.K)
    (Fb : BipartiteNormalForm fun x y => F.intoQbar (B x y))
    {index : Fin l₀ → Fin Fb.order} {index' : Fin r₀ → Fin Fb.order} {ψ : Fin l₀ → Qbar}
    {ψ' : Fin r₀ → Qbar} {μ : Qbar} (hμ0 : μ ≠ 0) (hψ : ∀ y, IsOfFinOrder (ψ y))
    (hψ' : ∀ y, IsOfFinOrder (ψ' y))
    (entry : ∀ y y', F₀.intoQbar (D y y') = μ * ψ y * ψ' y' * Fb.hadamard (index y) (index' y'))
    {ε : Fin Fb.order → ℕ → Qbar} {π : ℕ → Qbar → Qbar} {c : ℕ → Qbar} {Z : Set ℕ}
    (hprof : ∀ a d, phaseProfile Fb.rowPhase Fb.rowMagnitude 0 a d = ε a d • π d)
    (hZdef : ∀ d ∈ Z, ∀ a, phaseProfile Fb.rowPhase Fb.rowMagnitude 0 a d = 0)
    (hc : ∀ d, d ∉ Z → c d ≠ 0) (hμ : ∀ a d, indexPowerSum index ψ a d = c d * ε a d)
    {ε' : Fin Fb.order → ℕ → Qbar} {π' : ℕ → Qbar → Qbar} {c' : ℕ → Qbar} {Z' : Set ℕ}
    (hprof' : ∀ a d, phaseProfile Fb.colPhase Fb.colMagnitude 0 a d = ε' a d • π' d)
    (hZdef' : ∀ d ∈ Z', ∀ a, phaseProfile Fb.colPhase Fb.colMagnitude 0 a d = 0)
    (hc' : ∀ d, d ∉ Z' → c' d ≠ 0) (hμ' : ∀ a d, indexPowerSum index' ψ' a d = c' d * ε' a d)
    :
    Nonempty (PublicFiniteQuery (SymPlGH.Paper.bipartiteDouble F B)
      (SymPlGH.Paper.bipartiteDouble F₀ D)) := by
  classical
  -- a common period of all phases
  let N : ℕ :=
    ((∏ p : (Fin Fb.bits → Fin 2) × Fin Fb.order × Fin Fb.rowTwins,
        orderOf (Fb.rowPhase p.1 p.2.1 p.2.2)) *
      ∏ p : (Fin Fb.bits → Fin 2) × Fin Fb.order × Fin Fb.colTwins,
        orderOf (Fb.colPhase p.1 p.2.1 p.2.2)) * ((∏ y, orderOf (ψ y)) * ∏ y, orderOf (ψ' y))
  have hN : 0 < N := Nat.mul_pos
    (Nat.mul_pos (Finset.prod_pos fun _ _ => (Fb.rowPhase_root _ _ _).orderOf_pos)
      (Finset.prod_pos fun _ _ => (Fb.colPhase_root _ _ _).orderOf_pos))
    (Nat.mul_pos (Finset.prod_pos fun y _ => (hψ y).orderOf_pos)
      (Finset.prod_pos fun y _ => (hψ' y).orderOf_pos))
  have hrowN : ∀ s a k, Fb.rowPhase s a k ^ N = 1 := fun s a k => pow_eq_one_of_orderOf_dvd
    (Dvd.dvd.mul_right (Dvd.dvd.mul_right (Finset.dvd_prod_of_mem
      (fun p : (Fin Fb.bits → Fin 2) × Fin Fb.order × Fin Fb.rowTwins =>
        orderOf (Fb.rowPhase p.1 p.2.1 p.2.2)) (Finset.mem_univ (s, a, k))) _) _)
  have hcolN : ∀ s a k, Fb.colPhase s a k ^ N = 1 := fun s a k => pow_eq_one_of_orderOf_dvd
    (Dvd.dvd.mul_right (Dvd.dvd.mul_left (Finset.dvd_prod_of_mem
      (fun p : (Fin Fb.bits → Fin 2) × Fin Fb.order × Fin Fb.colTwins =>
        orderOf (Fb.colPhase p.1 p.2.1 p.2.2)) (Finset.mem_univ (s, a, k))) _) _)
  have hψN : ∀ y, ψ y ^ N = 1 := fun y => pow_eq_one_of_orderOf_dvd
    (Dvd.dvd.mul_left (Dvd.dvd.mul_right (Finset.dvd_prod_of_mem (fun y => orderOf (ψ y))
      (Finset.mem_univ y)) _) _)
  have hψ'N : ∀ y, ψ' y ^ N = 1 := fun y => pow_eq_one_of_orderOf_dvd
    (Dvd.dvd.mul_left (Dvd.dvd.mul_left (Finset.dvd_prod_of_mem (fun y => orderOf (ψ' y))
      (Finset.mem_univ y)) _) _)
  -- periodic sign vectors on the two sides
  let bL : ℕ → Fin Fb.bits → Bool := fun d => profileSignVector Fb.rowSignLaw (d % N)
  let bR : ℕ → Fin Fb.bits → Bool := fun d => profileSignVector Fb.colSignLaw (d % N)
  have hbL : ∀ d s a, phaseProfile Fb.rowPhase Fb.rowMagnitude s a d =
      signCharacter (K := Qbar) (bL d) s • phaseProfile Fb.rowPhase Fb.rowMagnitude 0 a d := by
    intro d s a
    rw [phaseProfile_mod_side hrowN s a d, phaseProfile_mod_side hrowN 0 a d]
    exact profileSignVector_spec Fb.rowSignLaw _ s a
  have hbR : ∀ d s a, phaseProfile Fb.colPhase Fb.colMagnitude s a d =
      signCharacter (K := Qbar) (bR d) s • phaseProfile Fb.colPhase Fb.colMagnitude 0 a d := by
    intro d s a
    rw [phaseProfile_mod_side hcolN s a d, phaseProfile_mod_side hcolN 0 a d]
    exact profileSignVector_spec Fb.colSignLaw _ s a
  let leftT : ShoreInsertionTable Fb.bits := ⟨N, hN, fun _ => true, fun r j => bL r.val j⟩
  let rightT : ShoreInsertionTable Fb.bits := ⟨N, hN, fun _ => true, fun r j => bR r.val j⟩
  have hleftT : ∀ d j, leftT.insertionAt d j = bL d j := fun d j => by
    simp only [ShoreInsertionTable.insertionAt, ShoreInsertionTable.residue, leftT, bL, Nat.mod_mod]
  have hrightT : ∀ d j, rightT.insertionAt d j = bR d j := fun d j => by
    simp only [ShoreInsertionTable.insertionAt, ShoreInsertionTable.residue, rightT,
      bR, Nat.mod_mod]
  -- the data, as algebraic numbers, in one exact field
  let a₀ : Fin Fb.order := ⟨0, Fb.order_pos⟩
  let datum : Unit ⊕ Fin Fb.bits ⊕ (Fin Fb.order × Fin Fb.rowTwins) ⊕
      (Fin Fb.order × Fin Fb.colTwins) ⊕ Fin N ⊕ Fin N → Qbar :=
    Sum.elim (fun _ => Fb.scale / μ) (Sum.elim Fb.coupling
      (Sum.elim (fun p => Fb.rowMagnitude p.2 * Fb.rowPhase 0 p.1 p.2)
        (Sum.elim (fun p => Fb.colMagnitude p.2 * Fb.colPhase 0 p.1 p.2)
          (Sum.elim (fun r => sideResidueCoeff index ψ r)
            (fun r => sideResidueCoeff index' ψ' r)))))
  let constants : Finset Qbar := (F.extensionConstants ∪ F₀.extensionConstants) ∪
    Finset.univ.image datum
  let L := conjugateClosedExactField constants
  let ιP := F.intoGenerated constants (Finset.subset_union_left.trans Finset.subset_union_left)
  let ι₀ := F₀.intoGenerated constants (Finset.subset_union_right.trans Finset.subset_union_left)
  let w : Unit ⊕ Fin Fb.bits ⊕ (Fin Fb.order × Fin Fb.rowTwins) ⊕
      (Fin Fb.order × Fin Fb.colTwins) ⊕ Fin N ⊕ Fin N → L.K := fun i =>
    ⟨datum i, conjugateClosedQbarField_mem constants _
      (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩))⟩
  have hw : ∀ i, L.intoQbar (w i) = datum i := fun _ => rfl
  let κL : Fin Fb.bits → L.K := fun j => w (.inr (.inl j))
  let RLL : ℕ → L.K := fun d => ∑ r : Fin N, (if d % N = r.val then 1 else 0) *
    (w (.inr (.inr (.inr (.inr (.inl r))))) *
      ∑ k, w (.inr (.inr (.inl (sideResidueIndex index ψ a₀ r, k)))) ^ d)
  let RRL : ℕ → L.K := fun d => ∑ r : Fin N, (if d % N = r.val then 1 else 0) *
    (w (.inr (.inr (.inr (.inr (.inr r))))) *
      ∑ k, w (.inr (.inr (.inr (.inl (sideResidueIndex index' ψ' a₀ r, k))))) ^ d)
  have hRLL : ∀ d, L.intoQbar (RLL d) = sidePartFactor Fb.rowPhase Fb.rowMagnitude index ψ d := by
    intro d
    rw [sidePartFactor_eq_residue hprof hZdef hc hμ a₀ hN hψN d]
    simp only [RLL, sideResidueFactor, map_sum, map_mul, apply_ite L.intoQbar, map_one,
      map_zero, map_pow, hw, datum, Sum.elim_inr, Sum.elim_inl]
  have hRRL : ∀ d, L.intoQbar (RRL d) = sidePartFactor Fb.colPhase Fb.colMagnitude index' ψ' d := by
    intro d
    rw [sidePartFactor_eq_residue hprof' hZdef' hc' hμ' a₀ hN hψ'N d]
    simp only [RRL, sideResidueFactor, map_sum, map_mul, apply_ite L.intoQbar, map_one,
      map_zero, map_pow, hw, datum, Sum.elim_inr, Sum.elim_inl]
  let sites : (input : PlaneInput) → Fin Fb.bits → Fin input.toOrdinaryInput.val.vertices → Bool :=
    fun input j => input.joinVertexFunction (fun v => leftT.insertionAt (input.val.leftDegree v) j)
      (fun v => rightT.insertionAt (input.val.rightDegree v) j)
  -- the identity in `L`
  have identity : ∀ input : PlaneInput,
      ιP (bareValue (unmarkedPresentation F B) input) =
        w (.inl ()) ^ input.val.edges.length *
          ((∏ u, RLL (input.val.leftDegree u)) * ∏ v, RRL (input.val.rightDegree v)) *
          ι₀ (bareValue (unmarkedPresentation F₀ D) input) *
          ∏ j, requestedSpinIsingValue L (κL j) input.toOrdinaryInput (sites input j) := by
    intro input
    have : CharZero L.K := charZero_of_injective_algebraMap (algebraMap ℚ L.K).injective
    have hI : ∀ j, requestedSpinIsingValue L (κL j) input.toOrdinaryInput (sites input j) =
        siteInsertedIsingSum (sortedGraph input) (fun _ => κL j)
          (Sum.elim (fun v => leftT.insertionAt (input.val.leftDegree v) j)
            (fun v => rightT.insertionAt (input.val.rightDegree v) j)) := fun j =>
      (SymPlGH.Structure.siteInsertedIsingSum_sortedGraph L input _ _ _).symm
    rw [Finset.prod_congr rfl fun j _ => hI j]
    apply L.intoQbar.injective
    let left : Fin input.val.edges.length → Fin input.val.leftVertices :=
      fun ε => ⟨(input.val.edges.get ε).1, ((Classical.choose input.property) ε).1⟩
    let right : Fin input.val.edges.length → Fin input.val.rightVertices :=
      fun ε => ⟨(input.val.edges.get ε).2, ((Classical.choose input.property) ε).2⟩
    have hP : L.intoQbar (ιP (bareValue (unmarkedPresentation F B) input)) =
        bipartiteSum left right (fun x y => F.intoQbar (B x y)) := by
      change F.intoQbar (sortedSum input B) = _
      rw [map_sortedSum]
      rfl
    have hQ : L.intoQbar (ι₀ (bareValue (unmarkedPresentation F₀ D) input)) =
        bipartiteSum left right (fun x y => F₀.intoQbar (D x y)) := by
      change F₀.intoQbar (sortedSum input D) = _
      rw [map_sortedSum]
      rfl
    have formula := Fb.bipartiteSum_eq_of_part (D := fun x y => F₀.intoQbar (D x y)) hμ0 entry
      hprof hZdef hc hμ hprof' hZdef' hc' hμ' bL bR hbL hbR left right
    have hdegL : ∀ u, (bipartiteGraph left right).degree (.inl u) = input.val.leftDegree u :=
      fun u => SymPlGH.Structure.sortedGraph_degree_inl input u
    have hdegR : ∀ v, (bipartiteGraph left right).degree (.inr v) = input.val.rightDegree v :=
      fun v => SymPlGH.Structure.sortedGraph_degree_inr input v
    have hsites : ∀ j, (fun v => Sum.elim (fun _ => bL) (fun _ => bR) v
        ((bipartiteGraph left right).degree v) j) =
        Sum.elim (fun v => leftT.insertionAt (input.val.leftDegree v) j)
          (fun v => rightT.insertionAt (input.val.rightDegree v) j) := fun j => by
      funext v
      rcases v with v | v
      · simp only [Sum.elim_inl, hdegL, hleftT]
      · simp only [Sum.elim_inr, hdegR, hrightT]
    rw [Fintype.card_fin] at formula
    simp only [hdegL, hdegR, hsites] at formula
    rw [hP, formula]
    simp only [map_mul, map_pow, map_prod, hw, hRLL, hRRL, hQ,
      map_siteInsertedIsingSum L.intoQbar, datum, Sum.elim_inl, Sum.elim_inr, κL, mul_assoc]
    rfl
  -- the factors are computed in polynomial time
  let src := BitEncoding.ofLocal SymPlGH.TwoSorted.publicInputBits
  let enc := numberFieldEncoding L.planarHomBasis
  have hgraph : FP src SymPlGH.GHStatement.publicInputBits PlaneInput.toOrdinaryInput :=
    PlaneInput.toOrdinaryBitized_polytime
  have hRL1 : ∀ (sel : Fin N → ℕ → L.K), (∀ r, FP BitEncoding.unaryNat enc (sel r)) →
      FP BitEncoding.unaryNat enc (fun d => ∑ r : Fin N,
        (if d % N = r.val then 1 else 0) * sel r d) := by
    intro sel hsel
    refine SymPlGH.Paper.Witnesses.fp_finsetSum L.planarHomBasis BitEncoding.unaryNat
      Finset.univ _ fun r _ => ?_
    have hind : FP BitEncoding.unaryNat enc (fun d : ℕ => if d % N = r.val then (1 : L.K) else 0) :=
      ((SymPlGH.Structure.fp_residueMember N [r.val]).comp
        (PlanarHom.ArithmeticCircuitPrimitives.fp_bool_unary enc
          fun b => if b then (1 : L.K) else 0)).congr fun d => by
        by_cases h : d % N = r.val <;> simp [h]
    exact (hind.pair (hsel r)).comp (PlanarHom.FixedFieldArithmetic.fp_multiplication
      L.planarHomBasis)
  have hpowSum : ∀ (n : ℕ) (c : L.K) (g : Fin n → L.K), FP BitEncoding.unaryNat enc (fun d : ℕ =>
      c * ∑ k, g k ^ d) := by
    intro n c g
    have hpow : FP BitEncoding.unaryNat enc (fun d : ℕ => ∑ k, g k ^ d) :=
      SymPlGH.Paper.Witnesses.fp_finsetSum L.planarHomBasis BitEncoding.unaryNat Finset.univ _
        fun k _ => PlanarHom.FixedPowerMachines.fp_power L.planarHomBasis _
    exact ((fp_const BitEncoding.unaryNat enc c).pair hpow).comp
      (PlanarHom.FixedFieldArithmetic.fp_multiplication L.planarHomBasis)
  have hRLLfp : FP BitEncoding.unaryNat enc RLL := hRL1 _ fun r => hpowSum _ _ _
  have hRRLfp : FP BitEncoding.unaryNat enc RRL := hRL1 _ fun r => hpowSum _ _ _
  have hlocal := fp_sideProduct L RLL RRL hRLLfp hRRLfp
  have hscale : FP src enc (fun input : PlaneInput => w (.inl ()) ^ input.val.edges.length) :=
    ((hgraph.comp fp_publicEdgeCount).comp
      (PlanarHom.FixedPowerMachines.fp_power L.planarHomBasis (w (.inl ())))).congr fun input => by
        simp [PlaneInput.toOrdinaryInput, GraphCode.toOrdinaryCode]
  have hising : FP src enc (fun input => ∏ j, requestedSpinIsingValue L (κL j) input.toOrdinaryInput
      (sites input j)) :=
    fp_fixedFieldProduct _ L Finset.univ _ fun j =>
      fp_requestedSpinIsingValue_of_siteWriters _ L (κL j) PlaneInput.toOrdinaryInput
        (fun input => sites input j) (hgraph.comp fp_publicPlanarHomGraphCode)
        (SymPlGH.Structure.fp_splitSiteList leftT rightT j)
  have hs : FP src enc (fun input : PlaneInput =>
      w (.inl ()) ^ input.val.edges.length *
        ((∏ u, RLL (input.val.leftDegree u)) * ∏ v, RRL (input.val.rightDegree v)) *
        ∏ j, requestedSpinIsingValue L (κL j) input.toOrdinaryInput (sites input j)) :=
    (((hscale.pair hlocal).comp
      (PlanarHom.FixedFieldArithmetic.fp_multiplication L.planarHomBasis)).pair hising).comp
        (PlanarHom.FixedFieldArithmetic.fp_multiplication L.planarHomBasis)
  rw [bipartiteDouble_eq_symmetricBlockPresentation F B,
    bipartiteDouble_eq_symmetricBlockPresentation F₀ D]
  exact SymPlGH.Classification.nonempty_sortedScaledQuery (unmarkedPresentation F B)
    (unmarkedPresentation F₀ D) L ιP ι₀ _ hs fun input =>
      (identity input).trans (mul_right_comm _ _ _)

end Bipartite

end SymPlGH.Paper
