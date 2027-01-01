module

public import SymPlGH.Hardness.Sorted.Necessity
public import SymPlGH.Hardness.Sorted.PumpRank
public import SymPlGH.Structure.Primary.Lift
public import SymPlGH.Structure.Primary.SheetRays
public import SymPlGH.Structure.Cross.TwinData
public import SymPlGH.Structure.Rectangular.SortedUnaryTest
public import SymPlGH.Structure.Rectangular.BinaryColumnSums
public import SymPlGH.Problem.PhasedCoreNativeSchur
public import SymPlGH.Problem.Native.NativePhaseCycleUniform

/-!
# The actual sorted pump as a native Schur pump

Theorem 28.1 and the first step of its proof, with
Section 6 (the sorted lift read in the coefficient field). An
actual neutral pump of a sorted sheet at the full period of a lift
(`HasActualSortedPump F B P.period`) is a native Schur pump
(`TwinPhaseCompletionData.HasNativeSchurPump`) of the dephased lift data
`D` of `exists_twinPhaseData`:

* `sortedExact_interaction`: a nonzero exact table at two row marks is
  the interaction of a plane two-terminal gadget whose edges all join
  opposite shores, on the cross-shore domains of `Fin (l + r)`;
* `coloredDomainInteraction_scale`: scaling the edge table by `κ`
  multiplies the interaction by `κ^{|E|}`;
* `isPump_iff_not_sq`, `isPump_smul_submatrix`: the pump property is the
  failure of `P² = s P`, hence survives positive scaling and renaming;
* `exists_nativeSchurPump_of_sortedPump`: the pump, divided by one of its
  positive diagonal entries, is a real label of the native Hadamard
  closure of the gadget, constant on twin classes.

`sortedNoPump_of_nativeExclusion` derives `SortedNoPump` from the
exclusion of native Schur pumps at nonhard lifted sorted sheets
(`SortedNativePumpExclusion`).
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Hardness.Sorted

open SymPlGH.Assembly SymPlGH.FiniteType SymPlGH.Structure.Rectangular
open PlanarCounting.Statement SymPlGH.GHStatement SymPlGH.TwoSorted
open PlanarHom PlanarHom.TypedGadgetAppend
open scoped BigOperators Classical Matrix

variable {l r : ℕ}

/-! ### The pump property as a failure of scaled idempotence -/

section Pump

variable {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]

/-- The square of a pump is not a scalar multiple of the pump. -/
theorem not_sq_eq_smul_of_isPump {P : Matrix α α ℝ} (hp : IsPump P) (s : ℝ) :
    P * P ≠ s • P := by
  intro hsq
  obtain ⟨-, psd, i, j, hi, hj, hne⟩ := hp
  have hev : ∀ k, psd.isHermitian.eigenvalues k = 0 ∨ psd.isHermitian.eigenvalues k = s := by
    intro k
    have hv := psd.isHermitian.mulVec_eigenvectorBasis k
    set v := ⇑(psd.isHermitian.eigenvectorBasis k)
    have hv0 : v ≠ 0 := by
      intro h0
      have := (psd.isHermitian.eigenvectorBasis).orthonormal.1 k
      have h1 : psd.isHermitian.eigenvectorBasis k = 0 := by ext j; exact congrFun h0 j
      rw [h1, norm_zero] at this
      exact zero_ne_one this
    have h2 : (P * P) *ᵥ v =
        (psd.isHermitian.eigenvalues k * psd.isHermitian.eigenvalues k) • v := by
      rw [← Matrix.mulVec_mulVec, hv, Matrix.mulVec_smul, hv, smul_smul]
    rw [hsq, Matrix.smul_mulVec, hv, smul_smul] at h2
    have h3 : (s * psd.isHermitian.eigenvalues k -
        psd.isHermitian.eigenvalues k * psd.isHermitian.eigenvalues k) • v = 0 := by
      rw [sub_smul, h2, sub_self]
    rcases smul_eq_zero.mp h3 with h4 | h4
    · have : psd.isHermitian.eigenvalues k * (s - psd.isHermitian.eigenvalues k) = 0 := by
        linarith
      rcases mul_eq_zero.mp this with h5 | h5
      · exact Or.inl h5
      · exact Or.inr (by linarith)
    · exact absurd h4 hv0
  rcases hev i with h | h
  · exact absurd h hi.ne'
  rcases hev j with h' | h'
  · exact absurd h' hj.ne'
  exact hne (h.trans h'.symm)

/-- A nonnegative positive semidefinite matrix is a pump exactly when it
is not a scaled idempotent. -/
theorem isPump_iff_not_sq {P : Matrix α α ℝ} (nn : ∀ i j, 0 ≤ P i j) (psd : P.PosSemidef) :
    IsPump P ↔ ¬ ∃ s : ℝ, P * P = s • P := by
  constructor
  · rintro hp ⟨s, hs⟩
    exact not_sq_eq_smul_of_isPump hp s hs
  · intro h
    by_contra hn
    exact h (exists_sq_eq_smul_of_not_isPump P nn psd hn)

/-- A positive multiple of a renamed pump is a pump. -/
theorem isPump_smul_submatrix {P : Matrix α α ℝ} (hp : IsPump P) (e : β ≃ α) {a : ℝ}
    (ha : 0 < a) : IsPump (a • P.submatrix e e) := by
  have nn : ∀ i j, 0 ≤ P i j := hp.1
  have psd : P.PosSemidef := hp.2.1
  have nn' : ∀ i j, 0 ≤ (a • P.submatrix e e) i j := fun i j => by
    simp only [Matrix.smul_apply, Matrix.submatrix_apply, smul_eq_mul]
    exact mul_nonneg ha.le (nn _ _)
  have psd' : (a • P.submatrix e e).PosSemidef := (psd.submatrix e).smul ha.le
  rw [isPump_iff_not_sq nn' psd']
  rintro ⟨s, hs⟩
  apply not_sq_eq_smul_of_isPump hp (s / a)
  have hmul : (a • P.submatrix e e) * (a • P.submatrix e e) =
      (a * a) • (P * P).submatrix e e := by
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.submatrix_mul_equiv]
  rw [hmul, smul_smul] at hs
  ext i j
  have h := congrFun (congrFun hs (e.symm i)) (e.symm j)
  simp only [Matrix.smul_apply, Matrix.submatrix_apply, Equiv.apply_symm_apply,
    smul_eq_mul] at h
  simp only [Matrix.smul_apply, smul_eq_mul]
  have ha0 : a ≠ 0 := ha.ne'
  have h' : a * (a * (P * P) i j) = a * (s * P i j) := by linear_combination h
  have h'' := mul_left_cancel₀ ha0 h'
  rw [div_mul_eq_mul_div, eq_div_iff ha0]
  linear_combination h''

/-- A pump has a positive diagonal entry. -/
theorem IsPump.exists_diag_pos {P : Matrix α α ℝ} (hp : IsPump P) : ∃ i, 0 < P i i := by
  by_contra hall
  push Not at hall
  apply hp.ne_zero
  ext i j
  have hi : P i i = 0 := le_antisymm (hall i) (hp.2.1.diag_nonneg)
  exact Channel.row_zero_of_diag hp.2.1 hi j

end Pump

/-! ### Exact tables as cross-shore interactions -/

/-- A nonzero exact table at two row marks is the interaction of a plane
two-terminal gadget, all of whose edges join opposite shores, on the
cross-shore domains (Section 6, the sorted tables read on `Fin (l + r)`). -/
theorem sortedExact_interaction {K : Type} [Field K] {B : Fin l → Fin r → K} {h : ℕ}
    {t : Matrix (Fin l) (Fin l) K} (ht : t ∈ sortedExactTables (Matrix.of B) h)
    (live : ∃ a b, t a b ≠ 0) :
    ∃ (p e : ℕ) (H : TwoTerminal (Fin p) (Fin e)) (privateTag : Fin p → Fin 2),
      TwoTerminal.PlanarEdgeGadget H ∧
      (∀ k, TwoTerminal.extend (0 : Fin 2) 0 privateTag (H.src k) ≠
        TwoTerminal.extend (0 : Fin 2) 0 privateTag (H.dst k)) ∧
      ∀ a b : Fin l, t a b = coloredDomainInteraction H (fun _ => (0 : Fin 1)) privateTag
        (fun _ : Fin 1 => symmetricBlock B) (crossDomains l r) (Fin.castAdd r a)
        (Fin.castAdd r b) := by
  obtain ⟨V, E, _, _, G, ⟨d⟩, -, -, sort, rfl⟩ := ht
  let s : Fin 2 ⊕ V → Fin 2 := Sum.elim (fun _ => 0) sort
  have cross : ∀ e, s (G.src e) ≠ s (G.dst e) := by
    intro e same
    obtain ⟨a, b, hx⟩ := live
    apply hx
    simp only [Matrix.of_apply]
    have fits : ∀ i, shoreOf ((![Sum.inl a, Sum.inl b] : Fin 2 → Fin l ⊕ Fin r) i) =
        s (.inl i) := fun i => by fin_cases i <;> rfl
    rw [SymPlGH.typedBoundaryGraphValue_eq_pinned _ _ _ _ _ fits]
    refine Finset.sum_eq_zero fun fc _ => ?_
    by_cases good : ∀ v, shoreOf (fc v) = sort v
    · apply mul_eq_zero_of_right
      apply Finset.prod_eq_zero (Finset.mem_univ e)
      apply doubleTable_sameShore
      have agree (w : Fin 2 ⊕ V) :
          shoreOf (Sum.elim (![Sum.inl a, Sum.inl b] : Fin 2 → Fin l ⊕ Fin r) fc w) = s w := by
        rcases w with i | v
        · exact fits i
        · exact good v
      rw [agree, agree, same]
    · obtain ⟨v, hv⟩ := not_forall.mp good
      apply mul_eq_zero_of_left
      exact Finset.prod_eq_zero (Finset.mem_univ v) (by split_ifs with h; exacts [absurd h hv, rfl])
  let eV := Fintype.equivFin V
  let eE := Fintype.equivFin E
  let vmap : Fin 2 ⊕ V ≃ Bool ⊕ Fin (Fintype.card V) := finTwoEquiv.sumCongr eV
  let privateTag : Fin (Fintype.card V) → Fin 2 := sort ∘ eV.symm
  have tagRead (w : Fin 2 ⊕ V) :
      TwoTerminal.extend (0 : Fin 2) 0 privateTag (vmap w) = s w := by
    rcases w with i | v
    · fin_cases i <;> rfl
    · simp [vmap, privateTag, s, TwoTerminal.extend]
  let H : TwoTerminal (Fin (Fintype.card V)) (Fin (Fintype.card E)) := G.reindex vmap eE
  let reindexed := G.reindexEquiv vmap eE
  have outer := d.drawing.outerCofacial_of_upperHalfPlane d.support_upperHalfPlane (.inl 0)
    (.inl 1) (d.boundaryAxis 0) (d.boundaryAxis 1)
  refine ⟨_, _, H, privateTag, ⟨d.drawing.transport reindexed,
    (d.drawing.outerCofacial_transport_iff reindexed (.inl 0) (.inl 1)).mpr outer⟩,
    fun k => ?_, fun a b => ?_⟩
  · simp only [H, MultiGraph.reindex, tagRead]
    exact cross _
  · have fits : ∀ i, shoreOf ((![Sum.inl a, Sum.inl b] : Fin 2 → Fin l ⊕ Fin r) i) =
        s (.inl i) := fun i => by fin_cases i <;> rfl
    simp only [Matrix.of_apply]
    rw [SymPlGH.typedBoundaryGraphValue_eq_pinned _ _ _ _ _ fits]
    unfold coloredDomainInteraction
    refine Fintype.sum_equiv (Equiv.arrowCongr eV finSumFinEquiv) _ _ fun fc => ?_
    have arrow : (Equiv.arrowCongr eV finSumFinEquiv) fc = finSumFinEquiv ∘ fc ∘ eV.symm := rfl
    rw [arrow]
    have elim (w : Fin 2 ⊕ V) : TwoTerminal.extend (Fin.castAdd r a) (Fin.castAdd r b)
        (finSumFinEquiv ∘ fc ∘ eV.symm) (vmap w) =
        finSumFinEquiv (Sum.elim (![Sum.inl a, Sum.inl b] : Fin 2 → Fin l ⊕ Fin r) fc w) := by
      rcases w with i | v
      · fin_cases i <;> simp [vmap, TwoTerminal.extend, finSumFinEquiv_apply_left] <;>
          intro hb <;> exact absurd hb (by decide)
      · simp [vmap, TwoTerminal.extend]
    congr 1
    · refine Fintype.prod_equiv eV _ _ fun v => ?_
      simp only [PrescribedDomains.indicator, Function.comp_apply, Equiv.symm_apply_apply, privateTag,
        finSumFinEquiv_mem_crossDomains]
      by_cases h : shoreOf (fc v) = sort v <;> simp [h, s]
    · refine Fintype.prod_equiv eE _ _ fun e => ?_
      simp only [H, MultiGraph.reindex, Equiv.symm_apply_apply, elim,
        symmetricBlock_finSumFinEquiv]

/-- Scaling the edge table by `κ` multiplies the interaction by `κ^{|E|}`. -/
theorem coloredDomainInteraction_scale {K : Type} [Field K] {p e n : ℕ}
    (H : TwoTerminal (Fin p) (Fin e)) (privateTag : Fin p → Fin 2)
    (M M' : Matrix (Fin n) (Fin n) K) (κ : K) (scaled : ∀ i j, M i j = κ * M' i j)
    (Dm : Fin 2 → Set (Fin n)) (X Y : Fin n) :
    coloredDomainInteraction H (fun _ => (0 : Fin 1)) privateTag (fun _ : Fin 1 => M) Dm X Y =
      κ ^ e * coloredDomainInteraction H (fun _ => (0 : Fin 1)) privateTag
        (fun _ : Fin 1 => M') Dm X Y := by
  unfold coloredDomainInteraction
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun η _ => ?_
  simp only [scaled, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin]
  ring

/-! ### The native pump -/

/-- The original block of the dephased lift data is the sorted edge
divided by `κ`. -/
theorem original_eq {F : ExactFieldPresentation} {B : Fin l → Fin r → F.K} {c d : ℕ}
    (D : TwinPhaseCompletionData F l r c d) {κ : F.K} (live : κ ≠ 0)
    (scaled : ∀ x y, B x y = κ * (D.leftPhase x * D.core (D.leftClass x) (D.rightClass y) *
      D.rightPhase y)) :
    D.originalPresentation = unmarkedPresentation F (fun x y => κ⁻¹ * B x y) := by
  unfold TwinPhaseCompletionData.originalPresentation phasedPresentation unmarkedPresentation
  congr 1
  funext x y
  rw [scaled, ← mul_assoc, inv_mul_cancel₀ live, one_mul]
  rfl

/-- Nonhardness of the sorted edge passes to the original block of the
dephased lift data. -/
theorem not_hard_original {F : ExactFieldPresentation} {B : Fin l → Fin r → F.K} {c d : ℕ}
    (D : TwinPhaseCompletionData F l r c d) {κ : F.K} (live : κ ≠ 0)
    (scaled : ∀ x y, B x y = κ * (D.leftPhase x * D.core (D.leftClass x) (D.rightClass y) *
      D.rightPhase y))
    (notHard : ¬ IsTuringHard (EdgeProblem.sorted F B).member.2) :
    ¬ IsTuringHard D.originalPresentation.symmetricBlockPresentation := by
  rw [original_eq D live scaled]
  exact SymPlGH.Structure.Cross.not_hard_scaled κ⁻¹ (inv_ne_zero live) notHard

/-- **The laws of the dephased core** (Section 28 with the
Hadamard core of the lift): at the data of `exists_twinPhaseData` the core
is reduced, zero-free, Hadamard in the complex embedding and has entries
of order dividing the full period. -/
theorem liftCore_laws {F : ExactFieldPresentation} {B : Fin l → Fin r → F.K}
    (P : PeriodicLift fun x y => F.complexEmbedding (B x y))
    (D : TwinPhaseCompletionData F l r P.order P.order)
    (hleft : D.leftClass = P.rowClass) (hright : D.rightClass = P.colClass)
    (gauge : ∃ ρ σ : Fin P.order → ℂ, (∀ a, ρ a ^ P.period = 1) ∧ (∀ b, σ b ^ P.period = 1) ∧
      ∀ a b, F.complexEmbedding (D.core a b) = ρ a * P.core a b * σ b) :
    D.HasReducedCore ∧ (∀ i j, D.core i j ≠ 0) ∧
      (Matrix.of fun i j => F.complexEmbedding (D.core i j / ((1 : F.Kˣ) : F.K))).IsHadamard ∧
      ∀ i j, (D.core i j / ((1 : F.Kˣ) : F.K)) ^ P.period = 1 := by
  let _ : CharZero F.K := F.charZero
  obtain ⟨ρ, σ, hρ, hσ, read⟩ := gauge
  have hpos := P.period_pos
  obtain ⟨periodic, rows, columns⟩ := SymPlGH.Structure.Primary.coreLaws_of_gauge hpos D.core
    P.core P.hadamard (fun a b => P.core_pow_period a b) ρ σ hρ hσ read
  have qPos := P.order_pos
  have onto {m k : ℕ} (cls : Fin m → Fin k) {size : ℕ} (pos : 0 < size)
      (card : ∀ i, Fintype.card {x // cls x = i} = size) : Function.Surjective cls := fun i => by
    have : 0 < Fintype.card {x // cls x = i} := (card i).symm ▸ pos
    obtain ⟨⟨x, hx⟩⟩ := Fintype.card_pos_iff.mp this
    exact ⟨x, hx⟩
  have entryLive (i j : Fin P.order) : D.core i j ≠ 0 := fun z => by
    have := periodic i j
    rw [z, zero_pow hpos.ne'] at this
    exact zero_ne_one this
  have reduced : D.HasReducedCore := D.hasReducedCore_of_shores
    (onto D.leftClass P.rowSize_pos (fun i => by rw [hleft]; exact P.row_card i))
    (onto D.rightClass P.colSize_pos (fun j => by rw [hright]; exact P.col_card j))
    (fun i => ⟨⟨0, qPos⟩, entryLive _ _⟩) (fun j => ⟨⟨0, qPos⟩, entryLive _ _⟩)
    (fun i i' s sLive prop => TwinPhaseCompletionData.eq_of_proportional_rows qPos rows i i' s
      sLive prop)
    (fun j j' s sLive prop => TwinPhaseCompletionData.eq_of_proportional_rows
      (M := fun j i => D.core i j) qPos columns j j' s sLive prop)
  let ι := F.complexEmbedding
  have conjE (i j : Fin P.order) : star (ι (D.core i j)) = ι (D.core i j ^ (P.period - 1)) := by
    rw [map_pow]
    exact (SymPlGH.Structure.Primary.pow_pred_eq_star hpos
      (by rw [← map_pow, periodic, map_one])).symm
  have gram (i i' : Fin P.order) : ∑ j, ι (D.core i j) * star (ι (D.core i' j)) =
      if i = i' then (P.order : ℂ) else 0 := by
    simp only [conjE, ← map_mul, ← map_sum, rows]
    split_ifs <;> simp
  have gramCol (j j' : Fin P.order) : ∑ i, star (ι (D.core i j)) * ι (D.core i j') =
      if j = j' then (P.order : ℂ) else 0 := by
    simp only [conjE, ← map_mul, ← map_sum]
    rw [Finset.sum_congr rfl (fun i _ => mul_comm _ _), columns j' j]
    by_cases hjj : j = j'
    · subst hjj; simp
    · simp [hjj, Ne.symm hjj]
  refine ⟨reduced, entryLive, ?_, fun i j => by simpa using periodic i j⟩
  refine ⟨fun i j => ?_, ?_, ?_⟩
  · rw [Unitary.mem_iff_star_mul_self]
    simp only [Matrix.of_apply, Units.val_one, div_one]
    change star (ι (D.core i j)) * ι (D.core i j) = 1
    rw [conjE, ← map_mul, ← pow_succ, Nat.sub_add_cancel hpos, periodic, map_one]
  · ext i i'
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply, Units.val_one,
      div_one, RCLike.star_def, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, Fintype.card_fin]
    have := gram i i'
    simp only [RCLike.star_def] at this
    rw [this]
    split_ifs <;> simp
  · ext j j'
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply, Units.val_one,
      div_one, RCLike.star_def, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, Fintype.card_fin]
    have := gramCol j j'
    simp only [RCLike.star_def] at this
    rw [this]
    split_ifs <;> simp

end SymPlGH.Hardness.Sorted
