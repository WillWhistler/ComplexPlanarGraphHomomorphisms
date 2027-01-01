module

public import SymPlGH.Paper.NormalForm.ValuePartBipartite
public import SymPlGH.Paper.NormalForm.ForwardFP
public import SymPlGH.Structure.Sheet.ForwardSorted
public import SymPlGH.Paper.BipartiteTransfer

/-!
# A bipartite block in normal form is as easy as its Hadamard part

Let `B` be a bipartite block in normal form and `D` a Hadamard part of it,
each a rectangular matrix over an exact field. If the problem of the bipartite
double of `D` is in FP, so is the problem of the bipartite double of `B`. By
the value formula, on every bipartite plane input with named sides,

  `Z_B(G) = (λ/μ)^{|E|} ∏_{v ∈ V_L} r(deg v) ∏_{v ∈ V_R} r'(deg v) · Z_D(G) · ∏_j I(G, S_j; κ_j)`,

and every factor but `Z_D(G)` is computed in polynomial time in one number field
containing the data: the local factors through residues of the degree, the
side of each vertex read off its position in the numbered ordinary graph, and
the Ising sums with periodically chosen sign vectors on the two sides by the
planar Ising evaluator (Theorem 5.1 and Lemma 4.7).
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Paper

open PlanarCounting.Statement SymPlGH.GHStatement SymPlGH.TwoSorted SymPlGH.Structure.Grid
open PlanarHom.Complexity PlanarHom.Complexity.PairProjectionMachines
open scoped BigOperators

/-! ### Residues of the local factor of one side -/

section Residues

variable {e m t : ℕ} (θ : (Fin e → Fin 2) → Fin m → Fin t → Qbar) (ρ : Fin t → Qbar)
  {Y : Type} [Fintype Y] (index : Y → Fin m) (ψ : Y → Qbar)

open Classical in
/-- The index used for the local factor of one side at the residue `r`. -/
def sideResidueIndex (a₀ : Fin m) (r : ℕ) : Fin m :=
  if h : ∃ a, indexPowerSum index ψ a r ≠ 0 then Classical.choose h else a₀

open Classical in
/-- The coefficient of the local factor of one side at the residue `r`. -/
def sideResidueCoeff (r : ℕ) : Qbar :=
  if h : ∃ a, indexPowerSum index ψ a r ≠ 0 then (indexPowerSum index ψ (Classical.choose h) r)⁻¹
  else 0

/-- The local factor of one side through residues modulo `N`. -/
def sideResidueFactor (a₀ : Fin m) (N : ℕ) (d : ℕ) : Qbar :=
  ∑ r : Fin N, (if d % N = r.val then 1 else 0) *
    (sideResidueCoeff index ψ r * ∑ k, (ρ k * θ 0 (sideResidueIndex index ψ a₀ r) k) ^ d)

variable {θ ρ index ψ}

theorem indexPowerSum_mod_side {N : ℕ} (hψ : ∀ y, ψ y ^ N = 1) (a : Fin m) (d : ℕ) :
    indexPowerSum index ψ a d = indexPowerSum index ψ a (d % N) := by
  unfold indexPowerSum
  exact Finset.sum_congr rfl fun y _ => by rw [← pow_mod_of_pow_eq_one (hψ y)]

theorem sidePartFactor_eq_residue {ε : Fin m → ℕ → Qbar} {π : ℕ → Qbar → Qbar} {c : ℕ → Qbar}
    {Z : Set ℕ} (hprof : ∀ a d, phaseProfile θ ρ 0 a d = ε a d • π d)
    (hZdef : ∀ d ∈ Z, ∀ a, phaseProfile θ ρ 0 a d = 0)
    (hc : ∀ d, d ∉ Z → c d ≠ 0) (hμ : ∀ a d, indexPowerSum index ψ a d = c d * ε a d)
    (a₀ : Fin m) {N : ℕ} (hN : 0 < N) (hψ : ∀ y, ψ y ^ N = 1) (d : ℕ) :
    sidePartFactor θ ρ index ψ d = sideResidueFactor θ ρ index ψ a₀ N d := by
  classical
  have hsum : sideResidueFactor θ ρ index ψ a₀ N d = sideResidueCoeff index ψ (d % N) *
      ∑ k, (ρ k * θ 0 (sideResidueIndex index ψ a₀ (d % N)) k) ^ d := by
    unfold sideResidueFactor
    rw [Finset.sum_eq_single ⟨d % N, Nat.mod_lt d hN⟩]
    · simp
    · intro r _ hr
      rw [ite_eq_right (fun h => hr (Fin.ext h.symm)), zero_mul]
    · intro h
      exact absurd (Finset.mem_univ _) h
  rw [hsum]
  by_cases h : ∃ a, indexPowerSum index ψ a (d % N) ≠ 0
  · have h₀ := Classical.choose_spec h
    have hd : indexPowerSum index ψ (Classical.choose h) d ≠ 0 := by
      rwa [indexPowerSum_mod_side hψ]
    have ht := twinSum_sidePartFactor hprof hZdef hc hμ (Classical.choose h) d
    unfold sideResidueCoeff sideResidueIndex
    rw [dite_eq_left h, dite_eq_left h, ht, ← indexPowerSum_mod_side hψ, mul_comm,
      mul_assoc, mul_inv_cancel₀ hd, mul_one]
  · push Not at h
    have hzero : ∀ a, indexPowerSum index ψ a d = 0 := fun a => by
      rw [indexPowerSum_mod_side hψ]
      exact h a
    unfold sidePartFactor sideResidueCoeff
    rw [dite_eq_right (fun ⟨a, ha⟩ => ha (hzero a)), dite_eq_right (fun ⟨a, ha⟩ => ha (h a)),
      zero_mul]

theorem phaseProfile_mod_side {N : ℕ} (hθ : ∀ s a k, θ s a k ^ N = 1) (s : Fin e → Fin 2)
    (a : Fin m) (d : ℕ) : phaseProfile θ ρ s a d = phaseProfile θ ρ s a (d % N) := by
  funext r
  unfold phaseProfile
  exact Finset.sum_congr rfl fun k _ => by rw [← pow_mod_of_pow_eq_one (hθ s a k)]

end Residues

/-! ### Products over the vertices of each side -/

/-- A relabelling of a multigraph keeps the degrees. -/
theorem MultiGraph.degree_relabel {V W E F : Type} [Fintype E] [Fintype F] (G : MultiGraph V E)
    (H : MultiGraph W F) (σ : V ≃ W) (τ : E ≃ F)
    (src : ∀ e, H.src (τ e) = σ (G.src e)) (dst : ∀ e, H.dst (τ e) = σ (G.dst e)) (v : V) :
    H.degree (σ v) = G.degree v := by
  classical
  unfold MultiGraph.degree
  congr 1
  · refine (Finset.card_equiv τ fun e => ?_).symm
    simp [src]
  · refine (Finset.card_equiv τ fun e => ?_).symm
    simp [dst]

/-- The degree of a vertex of the numbered ordinary graph of a sorted input is
its degree in the typed graph. -/
theorem ordinary_degree_eq (input : PlaneInput)
    (v : Fin input.val.leftVertices ⊕ Fin input.val.rightVertices) :
    (input.toOrdinaryInput.val.toGraph (Classical.choose input.toOrdinaryInput.property)).degree
        (finSumFinEquiv v) = (sortedGraph input).degree v :=
  MultiGraph.degree_relabel (sortedGraph input)
    (input.toOrdinaryInput.val.toGraph (Classical.choose input.toOrdinaryInput.property))
    finSumFinEquiv input.val.edgeEquiv
    (fun e => input.val.toOrdinaryCode_src (Classical.choose input.property) e)
    (fun e => input.val.toOrdinaryCode_dst (Classical.choose input.property) e) v

/-- The constant insertion table. -/
def constantTable (b : Bool) : ShoreInsertionTable 1 :=
  ⟨1, one_pos, fun _ => true, fun _ _ => b⟩

/-- **The product of local factors over both sides is polynomial time.** -/
theorem fp_sideProduct (L : ExactFieldPresentation) (RL RR : ℕ → L.K)
    (hL : FP BitEncoding.unaryNat (numberFieldEncoding L.planarHomBasis) RL)
    (hR : FP BitEncoding.unaryNat (numberFieldEncoding L.planarHomBasis) RR) :
    FP (BitEncoding.ofLocal SymPlGH.TwoSorted.publicInputBits)
      (numberFieldEncoding L.planarHomBasis)
      (fun input : PlaneInput =>
        (∏ u, RL (input.val.leftDegree u)) * ∏ w, RR (input.val.rightDegree w)) := by
  classical
  let enc := numberFieldEncoding L.planarHomBasis
  let src := BitEncoding.ofLocal SymPlGH.TwoSorted.publicInputBits
  have hgraph : FP src SymPlGH.GHStatement.publicInputBits PlaneInput.toOrdinaryInput :=
    PlaneInput.toOrdinaryBitized_polytime
  -- the sides, as Booleans, and the number of left vertices
  have hsides : FP src BitEncoding.bool.list (fun input : PlaneInput =>
      List.ofFn (input.joinVertexFunction (fun _ => true) (fun _ => false))) :=
    (SymPlGH.Structure.fp_splitSiteList (constantTable true) (constantTable false) 0).congr
      fun input => by
        simp [ShoreInsertionTable.insertionAt, constantTable]
  have hleft : FP src BitEncoding.nat (fun input : PlaneInput => input.val.leftVertices) := by
    refine (((hsides.comp (PlanarHom.ListFilterMachines.fp_filter BitEncoding.bool id
      (fp_id BitEncoding.bool))).comp (PlanarHom.ListUnaryLengthMachine.fp_length
        BitEncoding.bool)).comp
        PlanarHom.UnaryNatConversionMachine.fp_conversion).congr fun input => ?_
    simp [PlaneInput.ofFn_joinVertexFunction, List.filter_append]
  -- the degrees of the numbered ordinary graph, with their positions
  have hdeg : FP src BitEncoding.unaryNat.list (fun input : PlaneInput =>
      (List.ofFn fun v : Fin input.toOrdinaryInput.val.vertices =>
        (input.toOrdinaryInput.val.toGraph (Classical.choose
          input.toOrdinaryInput.property)).degree v)) :=
    (hgraph.comp fp_tieSheetDegreeList).congr fun input => by
      simp only [Function.comp_apply, tieSheetDegreeList_eq_ofFn]
  let f : ℕ × (ℕ × ℕ) → L.K := fun p => if p.2.2 < p.1 then RL p.2.1 else RR p.2.1
  have hf : FP (BitEncoding.nat.prod (BitEncoding.unaryNat.prod BitEncoding.nat)) enc f := by
    have hlt : FP (BitEncoding.nat.prod (BitEncoding.unaryNat.prod BitEncoding.nat))
      BitEncoding.bool
        (fun p : ℕ × (ℕ × ℕ) => decide (p.2.2 < p.1)) :=
      PlanarHom.RadialPotts.Numeric.fp_lt
        ((fp_snd _ _).comp (fp_snd BitEncoding.unaryNat BitEncoding.nat)) (fp_fst _ _)
    have hd := (fp_snd BitEncoding.nat (BitEncoding.unaryNat.prod BitEncoding.nat)).comp
      (fp_fst BitEncoding.unaryNat BitEncoding.nat)
    exact FP.ite hlt (hd.comp hL) (hd.comp hR)
  have hlist := ((hleft.pair (hdeg.comp (PlanarHom.ListIndexMachines.fp_zipIdx
    BitEncoding.unaryNat))).comp (PlanarHom.ListContextMachines.fp_mapWithContext BitEncoding.nat
      (BitEncoding.unaryNat.prod BitEncoding.nat) enc f hf)).comp
        (PlanarHom.MaterializedFieldListMachines.fp_product L.planarHomBasis)
  refine hlist.congr fun input => ?_
  simp only [Function.comp_apply]
  have hzip : ((List.ofFn fun v : Fin input.toOrdinaryInput.val.vertices =>
      (input.toOrdinaryInput.val.toGraph
        (Classical.choose input.toOrdinaryInput.property)).degree v).zipIdx.map
        fun a => f (input.val.leftVertices, a)) =
      List.ofFn fun v : Fin input.toOrdinaryInput.val.vertices => f (input.val.leftVertices,
        ((input.toOrdinaryInput.val.toGraph
          (Classical.choose input.toOrdinaryInput.property)).degree v, v.val)) := by
    apply List.ext_getElem
    · simp
    · intro i h1 h2
      simp [List.getElem_zipIdx]
  rw [hzip, List.prod_ofFn]
  change (∏ v : Fin (input.val.leftVertices + input.val.rightVertices), _) = _
  rw [Fin.prod_univ_add]
  congr 1
  · refine Finset.prod_congr rfl fun u _ => ?_
    have hd := ordinary_degree_eq input (.inl u)
    rw [finSumFinEquiv_apply_left] at hd
    simp only [f, Fin.val_castAdd, u.isLt, ite_true, hd,
      SymPlGH.Structure.sortedGraph_degree_inl]
  · refine Finset.prod_congr rfl fun w _ => ?_
    have hd := ordinary_degree_eq input (.inr w)
    rw [finSumFinEquiv_apply_right] at hd
    have hnot : ¬ (Fin.natAdd input.val.leftVertices w : ℕ) < input.val.leftVertices := by
      simp
    simp only [f, hnot, ite_false, hd, SymPlGH.Structure.sortedGraph_degree_inr]

/-! ### The forward reduction, bipartite blocks -/

theorem map_sortedSum {K L X Y : Type} [Field K] [Field L] [Fintype X] [Fintype Y] (f : K →+* L)
    (input : PlaneInput) (B : X → Y → K) :
    f (sortedSum input B) = sortedSum input (fun x y => f (B x y)) := by
  unfold sortedSum
  simp only [map_sum, map_prod]

theorem pow_eq_one_of_orderOf_dvd {K : Type} [Monoid K] {x : K} {N : ℕ} (h : orderOf x ∣ N) :
    x ^ N = 1 :=
  orderOf_dvd_iff_pow_eq_one.1 h

open SymPlGH.GHStatement (conjugateClosedExactField)
open SymPlGH.Statement (conjugateClosedQbarField_mem)

/-- **A bipartite block in normal form is in FP when a Hadamard part is.** Let
`B` and `D` be rectangular matrices over exact fields, `B` in bipartite normal
form `F` over the algebraic numbers and `D` a Hadamard part of it:
`D(y, y') = μ ψ_y ψ'_{y'} H(a_y, a'_{y'})` with root-of-unity phases whose power
sums on each side are `c(d) ε_a(d)` against the multipliers of the profile law of
that side, `c(d) ≠ 0` off the degrees at which every class of that side
vanishes. If the problem of the bipartite double of `D` is in FP, so is the
problem of the bipartite double of `B`. -/
theorem hasPolynomialTimeAlgorithm_of_part_bipartite {l r l₀ r₀ : ℕ} (F F₀ : ExactFieldPresentation)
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
    (fast : HasPolynomialTimeAlgorithm (SymPlGH.Paper.bipartiteDouble F₀ D)) :
    HasPolynomialTimeAlgorithm (SymPlGH.Paper.bipartiteDouble F B) := by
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
  have fastBare := (bipartiteDouble_transfer F₀ D).1.mp fast
  have hpart : FP src enc (fun input => ι₀ (bareValue (unmarkedPresentation F₀ D) input)) :=
    (SymPlGH.Structure.fp_of_hasBarePolynomialTimeAlgorithm _ fastBare).comp
      (PlanarHom.FixedFieldEncodingTransport.fp_fieldEmbedding _ _ ι₀)
  have hising : FP src enc (fun input => ∏ j, requestedSpinIsingValue L (κL j) input.toOrdinaryInput
      (sites input j)) :=
    fp_fixedFieldProduct _ L Finset.univ _ fun j =>
      fp_requestedSpinIsingValue_of_siteWriters _ L (κL j) PlaneInput.toOrdinaryInput
        (fun input => sites input j) (hgraph.comp fp_publicPlanarHomGraphCode)
        (SymPlGH.Structure.fp_splitSiteList leftT rightT j)
  have hproduct : FP src enc (fun input => ιP (bareValue (unmarkedPresentation F B) input)) := by
    have h1 := (hscale.pair hlocal).comp
      (PlanarHom.FixedFieldArithmetic.fp_multiplication L.planarHomBasis)
    have h2 := (h1.pair hpart).comp
      (PlanarHom.FixedFieldArithmetic.fp_multiplication L.planarHomBasis)
    exact ((h2.pair hising).comp
      (PlanarHom.FixedFieldArithmetic.fp_multiplication L.planarHomBasis)).congr
        fun input => (identity input).symm
  obtain ⟨ret, inverse, fpRet⟩ := PlanarHom.FixedFieldEncodingTransport.exists_fp_leftInverse
    F.planarHomBasis L.planarHomBasis ιP.toLinearMap ιP.injective
  have hbare := SymPlGH.Structure.hasBarePolynomialTimeAlgorithm_of_fp (unmarkedPresentation F B)
    ((hproduct.comp fpRet).congr fun input => inverse _)
  exact (bipartiteDouble_transfer F B).1.mpr hbare

end SymPlGH.Paper
