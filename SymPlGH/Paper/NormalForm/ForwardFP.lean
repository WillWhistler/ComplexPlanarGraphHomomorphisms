module

public import SymPlGH.Paper.NormalForm.ValuePart
public import SymPlGH.Structure.Sheet.Forward
public import SymPlGH.Paper.Witnesses.RankOneProgram

/-!
# A block in normal form is as easy as its Hadamard part

Let `A` be a nonbipartite block in normal form and `D` a Hadamard part of it,
each the matrix of an exact presentation. If the problem of `D` is in FP, so is
the problem of `A`. By the value formula,

  `Z_A(G) = (λ/μ)^{|E|} ∏_v r(deg v) · Z_D(G) · ∏_j I(G, S_j; κ_j)`,

and every factor but `Z_D(G)` is computed in polynomial time on a plane graph,
in one number field containing all the data: the edge scalar is a power read
off the number of edges; the local factor `r(d)` is, at each residue of `d`
modulo a common period of the phases, a fixed multiple of a power sum
`∑_k (ρ_k θ_{(0,a,k)})^d`; and the Ising sums, with the insertion sites read off
the degrees through periodically chosen vectors `b(d)`, are computed by the
planar Ising evaluator (Section 4 and Theorem 5.1).
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Paper

open PlanarCounting.Statement SymPlGH.GHStatement SymPlGH.Structure.Grid
open PlanarHom.Complexity
open scoped BigOperators

/-- A ring homomorphism of fields of characteristic zero maps an Ising sum with
sign insertions to the Ising sum with the mapped weights. -/
theorem map_siteInsertedIsingSum {K L V E : Type} [Field K] [CharZero K] [Field L] [CharZero L]
    [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E] (f : K →+* L) (G : MultiGraph V E)
    (w : E → K) (sites : V → Bool) :
    f (siteInsertedIsingSum G w sites) = siteInsertedIsingSum G (fun e => f (w e)) sites := by
  rw [siteInsertedIsingSum_expansion, siteInsertedIsingSum_expansion]
  simp only [map_mul, map_pow, map_ofNat, map_sum, apply_ite f, map_zero, map_prod, map_div₀,
    map_sub, map_add, map_one]

/-- Powers of an element of finite order depend on the exponent only modulo
any exponent that kills it. -/
theorem pow_mod_of_pow_eq_one {K : Type} [Monoid K] {x : K} {N : ℕ} (h : x ^ N = 1) (d : ℕ) :
    x ^ d = x ^ (d % N) := by
  conv_lhs => rw [← Nat.div_add_mod d N, pow_add, pow_mul, h, one_pow, one_mul]

namespace NormalForm

variable {q m : ℕ} {A : Fin q → Fin q → Qbar} (F : NormalForm A)

/-- A common period of the phases of the form and of the phases `ψ`. -/
def commonPeriod (ψ : Fin m → Qbar) : ℕ :=
  (∏ p : (Fin F.bits → Fin 2) × Fin F.order × Fin F.twins, orderOf (F.phase p.1 p.2.1 p.2.2)) *
    ∏ y, orderOf (ψ y)

theorem commonPeriod_pos {ψ : Fin m → Qbar} (hψ : ∀ y, IsOfFinOrder (ψ y)) :
    0 < F.commonPeriod ψ :=
  Nat.mul_pos (Finset.prod_pos fun _ _ => (F.phase_root _ _ _).orderOf_pos)
    (Finset.prod_pos fun y _ => (hψ y).orderOf_pos)

theorem phase_pow_period {ψ : Fin m → Qbar} (s : Fin F.bits → Fin 2) (a : Fin F.order)
    (k : Fin F.twins) : F.phase s a k ^ F.commonPeriod ψ = 1 := by
  apply orderOf_dvd_iff_pow_eq_one.1
  exact Dvd.dvd.mul_right (Finset.dvd_prod_of_mem
    (fun p : (Fin F.bits → Fin 2) × Fin F.order × Fin F.twins => orderOf (F.phase p.1 p.2.1 p.2.2))
    (Finset.mem_univ (s, a, k))) _

theorem psi_pow_period {ψ : Fin m → Qbar} (y : Fin m) : ψ y ^ F.commonPeriod ψ = 1 := by
  apply orderOf_dvd_iff_pow_eq_one.1
  exact Dvd.dvd.mul_left (Finset.dvd_prod_of_mem (fun y => orderOf (ψ y)) (Finset.mem_univ y)) _

theorem phaseProfile_mod {ψ : Fin m → Qbar} (s : Fin F.bits → Fin 2) (a : Fin F.order) (d : ℕ) :
    phaseProfile F.phase F.magnitude s a d =
      phaseProfile F.phase F.magnitude s a (d % F.commonPeriod ψ) := by
  funext r
  unfold phaseProfile
  exact Finset.sum_congr rfl fun k _ => by rw [← pow_mod_of_pow_eq_one (F.phase_pow_period s a k)]

theorem indexPowerSum_mod {index : Fin m → Fin F.order} {ψ : Fin m → Qbar} (a : Fin F.order)
    (d : ℕ) : indexPowerSum index ψ a d = indexPowerSum index ψ a (d % F.commonPeriod ψ) := by
  unfold indexPowerSum
  exact Finset.sum_congr rfl fun y _ => by rw [← pow_mod_of_pow_eq_one (F.psi_pow_period y)]

/-- Periodically chosen vectors of the sign law. -/
def periodicSign (ψ : Fin m → Qbar) (d : ℕ) : Fin F.bits → Bool :=
  F.signVector (d % F.commonPeriod ψ)

theorem periodicSign_spec (ψ : Fin m → Qbar) (d : ℕ) (s : Fin F.bits → Fin 2) (a : Fin F.order) :
    phaseProfile F.phase F.magnitude s a d =
      signCharacter (K := Qbar) (F.periodicSign ψ d) s • phaseProfile F.phase
        F.magnitude 0 a d := by
  rw [F.phaseProfile_mod (ψ := ψ) s a d, F.phaseProfile_mod (ψ := ψ) 0 a d]
  exact profileSignVector_spec F.signLaw _ s a

theorem periodicSign_periodic (ψ : Fin m → Qbar) (d : ℕ) :
    F.periodicSign ψ d = F.periodicSign ψ (d % F.commonPeriod ψ) := by
  unfold periodicSign
  rw [Nat.mod_mod]

open Classical in
/-- The index used for the local factor at the residue `r`. -/
def residueIndex (index : Fin m → Fin F.order) (ψ : Fin m → Qbar) (r : ℕ) : Fin F.order :=
  if h : ∃ a, indexPowerSum index ψ a r ≠ 0 then Classical.choose h else ⟨0, F.order_pos⟩

open Classical in
/-- The coefficient of the local factor at the residue `r`. -/
def residueCoeff (index : Fin m → Fin F.order) (ψ : Fin m → Qbar) (r : ℕ) : Qbar :=
  if h : ∃ a, indexPowerSum index ψ a r ≠ 0 then (indexPowerSum index ψ (Classical.choose h) r)⁻¹
  else 0

/-- The local factor through residues: at the residue `r` of `d`, a fixed
coefficient times the power sum `∑_k (ρ_k θ_{(0,a,k)})^d` of one index `a`. -/
def residueFactor (index : Fin m → Fin F.order) (ψ : Fin m → Qbar) (d : ℕ) : Qbar :=
  ∑ r : Fin (F.commonPeriod ψ), (if d % F.commonPeriod ψ = r.val then 1 else 0) *
    (F.residueCoeff index ψ r * ∑ k, (F.magnitude k * F.phase 0 (F.residueIndex index ψ r) k) ^ d)

theorem partFactor_eq_residueFactor {index : Fin m → Fin F.order} {ψ : Fin m → Qbar}
    (hψ : ∀ y, IsOfFinOrder (ψ y))
    {ε : Fin F.order → ℕ → Qbar} {π : ℕ → Qbar → Qbar} {c : ℕ → Qbar} {Z : Set ℕ}
    (hprof : ∀ a d, phaseProfile F.phase F.magnitude 0 a d = ε a d • π d)
    (hZdef : ∀ d ∈ Z, ∀ a, phaseProfile F.phase F.magnitude 0 a d = 0)
    (hc : ∀ d, d ∉ Z → c d ≠ 0) (hμ : ∀ a d, indexPowerSum index ψ a d = c d * ε a d) (d : ℕ) :
    F.partFactor index ψ d = F.residueFactor index ψ d := by
  classical
  set N := F.commonPeriod ψ with hNdef
  have hN : 0 < N := F.commonPeriod_pos hψ
  have hsum : F.residueFactor index ψ d = F.residueCoeff index ψ (d % N) *
      ∑ k, (F.magnitude k * F.phase 0 (F.residueIndex index ψ (d % N)) k) ^ d := by
    unfold residueFactor
    rw [Finset.sum_eq_single ⟨d % N, Nat.mod_lt d hN⟩]
    · simp [hNdef]
    · intro r _ hr
      rw [ite_eq_right (fun h => hr (Fin.ext h.symm)), zero_mul]
    · intro h
      exact absurd (Finset.mem_univ _) h
  rw [hsum]
  by_cases h : ∃ a, indexPowerSum index ψ a (d % N) ≠ 0
  · have h₀ := Classical.choose_spec h
    have hd : indexPowerSum index ψ (Classical.choose h) d ≠ 0 := by
      rwa [F.indexPowerSum_mod]
    have ht := NormalForm.twinSum_partFactor (F := F) hprof hZdef hc hμ (Classical.choose h) d
    unfold residueCoeff residueIndex
    rw [dite_eq_left h, dite_eq_left h, ht, ← F.indexPowerSum_mod, mul_comm,
      mul_assoc, mul_inv_cancel₀ hd, mul_one]
  · push Not at h
    have hzero : ∀ a, indexPowerSum index ψ a d = 0 := fun a => by
      rw [F.indexPowerSum_mod]
      exact h a
    unfold partFactor residueCoeff
    rw [dite_eq_right (fun ⟨a, ha⟩ => ha (hzero a)), dite_eq_right (fun ⟨a, ha⟩ => ha (h a)),
      zero_mul]

end NormalForm

/-! ### The forward reduction -/

open SymPlGH.GHStatement (conjugateClosedExactField)
open SymPlGH.Statement (conjugateClosedQbarField_mem)

/-- **A block in normal form is in FP when a Hadamard part is** (nonbipartite
blocks). Let `P` and `Q` be exact presentations, the matrix of `P` in normal
form `F`, and the matrix of `Q` a Hadamard part of `F`:
`Q(y, y') = μ ψ_y ψ_{y'} H(a_y, a_{y'})` with root-of-unity phases whose power
sums are `c(d) ε_a(d)` against the multipliers `ε` of the profile law, with
`c(d) ≠ 0` off the set `Z` of degrees at which every class vanishes. If the
problem of `Q` is in FP, so is the problem of `P`. -/
theorem hasPolynomialTimeAlgorithm_of_part {q m : ℕ} (P : Presentation q) (Q : Presentation m)
    (F : NormalForm P.denotation.table) {index : Fin m → Fin F.order} {ψ : Fin m → Qbar} {μ : Qbar}
    (hμ0 : μ ≠ 0) (hψ : ∀ y, IsOfFinOrder (ψ y))
    (entry : ∀ y y', Q.denotation.table y y' = μ * ψ y * ψ y' * F.hadamard (index y) (index y'))
    {ε : Fin F.order → ℕ → Qbar} {π : ℕ → Qbar → Qbar} {c : ℕ → Qbar} {Z : Set ℕ}
    (hprof : ∀ a d, phaseProfile F.phase F.magnitude 0 a d = ε a d • π d)
    (hZdef : ∀ d ∈ Z, ∀ a, phaseProfile F.phase F.magnitude 0 a d = 0)
    (hc : ∀ d, d ∉ Z → c d ≠ 0) (hμ : ∀ a d, indexPowerSum index ψ a d = c d * ε a d)
    (fast : HasPolynomialTimeAlgorithm Q) : HasPolynomialTimeAlgorithm P := by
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
  have hpart : FP publicInputBits enc (fun input => ιQ (value Q input)) :=
    (fp_publicValue_of_algorithm Q fast).comp
      (PlanarHom.FixedFieldEncodingTransport.fp_fieldEmbedding _ _ ιQ)
  have hising := SymPlGH.Structure.fp_isingProduct L κL (F.periodicSign ψ) N hN
    (F.periodicSign_periodic ψ)
  have hproduct : FP publicInputBits enc (fun input => ιP (value P input)) := by
    have h1 := (hscale.pair hlocal).comp
      (PlanarHom.FixedFieldArithmetic.fp_multiplication L.planarHomBasis)
    have h2 := (h1.pair hpart).comp
      (PlanarHom.FixedFieldArithmetic.fp_multiplication L.planarHomBasis)
    exact ((h2.pair hising).comp
      (PlanarHom.FixedFieldArithmetic.fp_multiplication L.planarHomBasis)).congr
        fun input => (identity input).symm
  obtain ⟨ret, inverse, fpRet⟩ := PlanarHom.FixedFieldEncodingTransport.exists_fp_leftInverse
    P.field.planarHomBasis L.planarHomBasis ιP.toLinearMap ιP.injective
  exact hasPolynomialTimeAlgorithm_of_fp_publicValue P
    ((hproduct.comp fpRet).congr fun input => inverse (value P input))

end SymPlGH.Paper
