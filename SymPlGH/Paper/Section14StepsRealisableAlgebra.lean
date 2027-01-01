module

public import SymPlGH.Paper.Section14StepsRealisableLabels
public import SymPlGH.Paper.Section14StepsRealisableSide
public import SymPlGH.Paper.Section14StepsCommutant
public import SymPlGH.Paper.Section14StepsChannelBridgeRanks

@[expose] public section

attribute [local simp] Function.swap

/-!
# The algebra of a side at finite type (Section 14.6, `The algebra of a side' and the normal form of a channel)

At finite type at the four legs of the colour wire of a side, Theorem 13.6 (in the form
`labelWire_labels_of_equalityStructure`) gives the least realisable expectation `E` on the matrices of the colour
wire, its split model of multiplicity one, and its code atoms; with the torsion of the realisable maps of the
colour wire (`controlWire_torsion`) the atoms are flat, and they are the minimal projections `E_g` of an algebra
of the side `A` (`sideAlgebra_of_atoms`), `E_0` being the atom that fixes `𝟙`.

* `exists_sideAlgebra`: such an `A` exists, its `E_g` are the code atoms of the least realisable expectation, and
  for every channel `Φ` on the colour wire every matrix commuting with the fixed space of `Ψ = Φ^*Φ` lies in the
  span of the `E_g` (the range of the least expectation lies in the range of `Ψ`).
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.StepsFiveWire

open Matrix SymPlGH.CopyPartition SymPlGH.TwoSorted MarkedRectangularOperator SymPlGH.Paper.StepsChannel
  SymPlGH.Paper.StepsDisplacement
open scoped Kronecker ComplexOrder

variable {q : ℕ} {P : Presentation q q} {R : ResiduePalette P} (D : FramedProductData P R)
variable {side : Bool} {colour : Fin q ↪ Fin q ⊕ Fin q}
  (c : CheckerboardEncoderControl D.residuePalette side colour D.presentation.field.complexEmbedding)

/-- **The algebra of a side** (Section 14.6): at finite type at the four legs of the colour wire, there is an
algebra of the side whose minimal projections are the code atoms of the least realisable expectation, and the
commutant of the fixed space of `Ψ = Φ^*Φ` of every channel `Φ` lies in its span. -/
theorem exists_sideAlgebraM (entryPeriod : ℕ) (positive : 0 < entryPeriod)
    (periodic : ∀ x y, D.presentation.block x y ^ entryPeriod = 1) [Nonempty (Fin q)]
    (finite : FiniteAt D (neutralChannelWord side)) :
    ∃ (r d : ℕ) (_ : NeZero r) (A : SideAlgebra (Fin q) r d),
      (∃ E : Matrix (Fin q × Fin q) (Fin q × Fin q) ℂ,
        SupportedAnchoredExpectation (I := Fin q) D.residuePalette (neutralChannelWord side) 0
          (orderedProductChart (controlWire D c).chart (controlWire D c).chart) E ∧
        (∀ A', SupportedAnchoredExpectation (I := Fin q) D.residuePalette (neutralChannelWord side) 0
          (orderedProductChart (controlWire D c).chart (controlWire D c).chart) A' → E * A' = E ∧ A' * E = E) ∧
        sop A.E = E ∧
        ∃ (Dm : SymPlGH.SplitExpectationModel (Fin q) E) (e : Fin r ≃ Fin Dm.blockCount),
          ∀ g, A.E g = Dm.codeAtom (e g)) ∧
      ∀ {L : Type} [Fintype L] [DecidableEq L] (G : L → Matrix (Fin q) (Fin q) ℂ),
        IsMatrixChannel D (controlWire D c) G →
        ∀ Y ∈ StepsCommutant.comm {X | psi G X = X}, ∃ cf : Fin r → ℂ, Y = StepsCommutant.comb A cf := by
  obtain ⟨E, hE, least, -, Dm, one, -, -, a₀, line, -, tors⟩ :=
    labelWire_labels_of_equalityStructure (controlWire D c).chart (controlWire D c).iso inferInstance
      (controlWire_wire_current D c) (controlWire_copy_current D c) (controlWire_copyAdj_current D c)
      (controlWire_ones_current D c) (controlWire_conjugate_current D c) finite
  obtain ⟨habs, hsupp⟩ := tors (controlWire_torsion D c finite)
  have : NeZero Dm.blockCount := ⟨fun h => by have := a₀.2; omega⟩
  let e : Fin Dm.blockCount ≃ Fin Dm.blockCount := Equiv.swap 0 a₀
  have e0 : e 0 = a₀ := Equiv.swap_apply_left 0 a₀
  let Pa : Fin Dm.blockCount → Matrix (Fin q) (Fin q) ℂ := fun g => Dm.codeAtom (e g)
  obtain ⟨d, A, hA⟩ := sideAlgebra_of_atoms Pa (fun g => (Dm.codeAtom_hermitian (e g)).eq)
    (fun g h => by
      simp only [Pa, Dm.codeAtom_mul, e.injective.eq_iff])
    (by simp only [Pa]; rw [Equiv.sum_comp e (fun a => Dm.codeAtom a)]; exact Dm.codeAtom_sum)
    (by simp only [Pa, e0]; have := line a₀; rw [ite_eq_left_iff.mpr (fun h => absurd rfl h)] at this; exact this)
    (fun g x y h => by simpa using habs (e g) x y h)
    (fun g x y => by simp only [Pa, e0]; exact hsupp (e g) x y)
  have hsop : sop A.E = E := by
    obtain ⟨Z, _, U, mass, mpos, hread⟩ := hE.kraus
    have herm : E.IsHermitian := hE.hermitian
    have fwd : normalizedGramChannel U mass *ᵥ SymPlGH.ChannelProjection.entries (1 : Matrix (Fin q) (Fin q) ℂ) =
        SymPlGH.ChannelProjection.entries 1 := by rw [← hread]; exact hE.identity
    have bwd : (normalizedGramChannel U mass)ᴴ *ᵥ SymPlGH.ChannelProjection.entries (1 : Matrix (Fin q) (Fin q) ℂ) =
        SymPlGH.ChannelProjection.entries 1 := by rw [← hread, herm.eq]; exact hE.identity
    have kz : ∀ X : Matrix (Fin q) (Fin q) ℂ, (∀ g, Commute X (A.E g)) → ∀ M : Matrix (Fin q) (Fin q) ℂ,
        (∀ Y : Matrix (Fin q) (Fin q) ℂ, E *ᵥ SymPlGH.ChannelProjection.entries Y =
          SymPlGH.ChannelProjection.entries Y → Commute Y M) → Commute X M := by
      intro X hX M hM
      obtain ⟨cf, hcf⟩ := Dm.coefficients_of_code_fixed one M
        ((Dm.commutantChannel_fixed_iff_commutes one M).mpr hM)
      rw [hcf]
      refine Commute.sum_right _ _ _ fun a _ => Commute.smul_right ?_ _
      obtain ⟨g, rfl⟩ := e.surjective a
      have := hX g; rw [hA] at this; exact this
    have fixE : ∀ X : Matrix (Fin q) (Fin q) ℂ, E *ᵥ SymPlGH.ChannelProjection.entries X =
        SymPlGH.ChannelProjection.entries X ↔ ∀ g, Commute X (A.E g) := by
      intro X
      constructor
      · intro h g; rw [hA]; exact Dm.codeAtom_commutes_of_expectationFixed X h (e g)
      · intro h
        rw [hread]
        refine (normalizedGramChannel_fixed_iff_commutes_of_identities U mpos fwd bwd X).mpr fun z => ?_
        have hfix : ∀ Y : Matrix (Fin q) (Fin q) ℂ, E *ᵥ SymPlGH.ChannelProjection.entries Y =
            SymPlGH.ChannelProjection.entries Y →
            Commute Y (adjacentKraus U z) ∧ Commute Y (adjacentKraus U z)ᴴ := by
          intro Y hY
          rw [hread] at hY
          exact (normalizedGramChannel_fixed_iff_commutes_of_identities U mpos fwd bwd Y).mp hY z
        exact ⟨kz X h _ fun Y hY => (hfix Y hY).1, kz X h _ fun Y hY => (hfix Y hY).2⟩
    have Eh : ∀ g, (A.E g)ᴴ = A.E g := fun g => StepsCommutant.E_herm A g
    have fixS : ∀ X : Matrix (Fin q) (Fin q) ℂ, kraus A.E X = X ↔ ∀ g, Commute X (A.E g) := by
      intro X
      constructor
      · intro h g
        have h1 : A.E g * X = A.E g * X * A.E g := by
          conv_lhs => rw [← h]
          simp only [kraus, Eh, Matrix.mul_sum, Matrix.sum_mul, ← Matrix.mul_assoc, A.orth]
          simp [ite_mul, Matrix.mul_assoc, A.orth]
        have h2 : X * A.E g = A.E g * X * A.E g := by
          conv_lhs => rw [← h]
          simp only [kraus, Eh, Matrix.sum_mul, Matrix.mul_assoc, A.orth]
          simp [mul_ite, ← Matrix.mul_assoc]
        exact (h2.trans h1.symm)
      · intro h
        simp only [kraus, Eh]
        simp only [(h _).eq.symm, Matrix.mul_assoc, A.orth, if_pos rfl]
        simp only [ite_true, ← Matrix.mul_sum, A.sum_one, Matrix.mul_one]
    symm
    apply eq_of_hermitianProjection_same_fixed E (sop A.E) herm
    · rw [Matrix.IsHermitian, ← sop_krausAdj]; simp only [Eh]
    · exact hE.idempotent
    · show sop A.E * sop A.E = sop A.E
      apply matrix_ext_vecE; intro X
      rw [← mulVec_mulVec, sop_mulVec, sop_mulVec]
      congr 1
      exact (fixS _).mpr fun g => by
        rw [Commute, SemiconjBy]
        simp only [kraus, Eh, Matrix.mul_sum, Matrix.sum_mul, ← Matrix.mul_assoc]
        refine Finset.sum_congr rfl fun h _ => ?_
        rw [A.orth g h, Matrix.mul_assoc (A.E h * X) (A.E h) (A.E g), A.orth h g]
        by_cases h1 : g = h
        · subst h1; simp [Matrix.mul_assoc]
        · simp [h1, Ne.symm h1]
    · intro v
      let X : Matrix (Fin q) (Fin q) ℂ := Matrix.of fun i j => v (i, j)
      have hv : v = vecE X := rfl
      rw [hv]
      change E *ᵥ SymPlGH.ChannelProjection.entries X = SymPlGH.ChannelProjection.entries X ↔ _
      rw [fixE, sop_mulVec]
      constructor
      · intro h; rw [(fixS X).mpr h]
      · intro h; exact (fixS X).mp (StepsChannel.vec_injective h)
  refine ⟨Dm.blockCount, d, inferInstance, A, ⟨E, hE, least, hsop, Dm, e, fun g => hA g⟩, ?_⟩
  intro L _ _ G hG Y hY
  have hΨ := supportedAnchoredExpectation_psiM D c entryPeriod positive periodic hG finite
  have hEΨ := (least _ hΨ).2
  have commutes : ∀ Z : Matrix (Fin q) (Fin q) ℂ, E *ᵥ SymPlGH.ChannelProjection.entries Z =
      SymPlGH.ChannelProjection.entries Z → Commute Z Y := by
    intro Z hZ
    have hfix : psi G Z = Z := by
      apply StepsChannel.vec_injective
      rw [← sopPsi_mulVec]
      change sopPsi G *ᵥ SymPlGH.ChannelProjection.entries Z = SymPlGH.ChannelProjection.entries Z
      rw [← hZ, mulVec_mulVec, hEΨ]
    exact hY Z hfix
  have fixed := (Dm.commutantChannel_fixed_iff_commutes one Y).mpr commutes
  obtain ⟨cf, hcf⟩ := Dm.coefficients_of_code_fixed one Y fixed
  refine ⟨fun g => cf (e g), ?_⟩
  rw [hcf, StepsCommutant.comb]
  simp only [hA, Pa]
  exact (Equiv.sum_comp e (fun a => cf a • Dm.codeAtom a)).symm


/-- **The algebra of a side**, for channels. -/
theorem exists_sideAlgebra (entryPeriod : ℕ) (positive : 0 < entryPeriod)
    (periodic : ∀ x y, D.presentation.block x y ^ entryPeriod = 1) [Nonempty (Fin q)]
    (finite : FiniteAt D (neutralChannelWord side)) :
    ∃ (r d : ℕ) (_ : NeZero r) (A : SideAlgebra (Fin q) r d),
      (∃ E : Matrix (Fin q × Fin q) (Fin q × Fin q) ℂ,
        SupportedAnchoredExpectation (I := Fin q) D.residuePalette (neutralChannelWord side) 0
          (orderedProductChart (controlWire D c).chart (controlWire D c).chart) E ∧
        (∀ A', SupportedAnchoredExpectation (I := Fin q) D.residuePalette (neutralChannelWord side) 0
          (orderedProductChart (controlWire D c).chart (controlWire D c).chart) A' → E * A' = E ∧ A' * E = E) ∧
        sop A.E = E ∧
        ∃ (Dm : SymPlGH.SplitExpectationModel (Fin q) E) (e : Fin r ≃ Fin Dm.blockCount),
          ∀ g, A.E g = Dm.codeAtom (e g)) ∧
      ∀ {L : Type} [Fintype L] [DecidableEq L] (G : L → Matrix (Fin q) (Fin q) ℂ),
        IsChannel D (controlWire D c) G →
        ∀ Y ∈ StepsCommutant.comm {X | psi G X = X}, ∃ cf : Fin r → ℂ, Y = StepsCommutant.comb A cf := by
  obtain ⟨r, d, hr, A, hE, hl⟩ := exists_sideAlgebraM D c entryPeriod positive periodic finite
  exact ⟨r, d, hr, A, hE, fun G hG => hl G (hG.toMatrix entryPeriod positive periodic)⟩

open SymPlGH.Paper.StepsChannelBridge in
/-- **Sizes and multiplicities** (Lemma 14.17, the normal form of a channel, the step `The commutant'): the minimal
projections `E'_k` of the commutant of the range of `Ψ = Φ^*Φ` of a channel all have one rank. The Choi operator
of the realisable expectation `Ψ` is a positive semidefinite realisable map, hence `t Q` for an orthogonal
projection `Q` (Lemma 13.1), and the `vec(E'_k)` are its eigenvectors with the eigenvalues `tr E'_k`. -/
theorem trace_Ep_eqM (entryPeriod : ℕ) (positive : 0 < entryPeriod)
    (periodic : ∀ x y, D.presentation.block x y ^ entryPeriod = 1) [Nonempty (Fin q)]
    (finite : FiniteAt D (neutralChannelWord side)) {r d : ℕ} [NeZero r] (A : SideAlgebra (Fin q) r d)
    {L : Type} [Fintype L] [DecidableEq L] (G : L → Matrix (Fin q) (Fin q) ℂ)
    (hG : IsMatrixChannel D (controlWire D c) G)
    (hleast : ∀ Y ∈ StepsCommutant.comm {X | psi G X = X}, ∃ cf, Y = StepsCommutant.comb A cf)
    (k l : StepsCommutant.Cls A {X | psi G X = X}) :
    trace (StepsCommutant.Ep A {X | psi G X = X} k) = trace (StepsCommutant.Ep A {X | psi G X = X} l) := by
  classical
  have hΨ := supportedAnchoredExpectation_psiM D c entryPeriod positive periodic hG finite
  have fin := hG.finitePowerRays_psi entryPeriod positive periodic finite
  have iso := (controlWire D c).iso
  have cup := wireCup_mem_bank_of_copy iso (controlWire_copy_current D c)
    (controlWire_ones_current D c)
  have cap := wireCap_mem_bank_of_copyAdj (controlWire D c).chart iso (controlWire_copyAdj_current D c)
  have chM := adjacentChoi_mem_bank_of_wireCup (controlWire D c).chart iso (controlWire_wire_current D c)
    cup cap hΨ.placed
  have pos : (adjacentChoiOperator (sopPsi G)).PosSemidef := by
    obtain ⟨Z, _, U, m, _, read⟩ := hΨ.kraus
    rw [read]; exact adjacentChoiOperator_normalizedGramChannel_posSemidef U m
  have one : sopPsi G *ᵥ vecE (1 : Matrix (Fin q) (Fin q) ℂ) = vecE 1 := by
    rw [sopPsi_mulVec, psi_one G hG.tp hG.unital]
  have nz : adjacentChoiOperator (sopPsi G) ≠ 0 := by
    intro h0
    have hz : sopPsi G = 0 := by
      ext p q'
      have := congrFun (congrFun h0 (p.2, q'.2)) (p.1, q'.1)
      simpa [adjacentChoiOperator] using this
    obtain ⟨x₀⟩ := (inferInstance : Nonempty (Fin q))
    have := congrFun one (x₀, x₀)
    rw [hz, zero_mulVec] at this
    simp [vecE] at this
  have pairIso := orderedProductChart_isometry _ _ iso iso
  obtain ⟨t, -, Q, -, Qi, -, hQ, -⟩ := D.residuePalette.exists_supportedPsdProjection
    (orderedProductChart (controlWire D c).chart (controlWire D c).chart) (by convert pairIso) _ pos nz chM finite
  let Ep : StepsCommutant.Cls A {X | psi G X = X} → Matrix (Fin q) (Fin q) ℂ := fun k => StepsCommutant.Ep A {X | psi G X = X} k
  have hs : sopPsi G = sop Ep := by
    apply matrix_ext_vecE
    intro X
    rw [sopPsi_mulVec, sop_mulVec, StepsCommutant.psi_eq_sandwich A G hG.tp hG.unital fin hleast]
    congr 1
    simp only [StepsCommutant.sandwich, kraus, Ep, StepsCommutant.Ep_herm]
  have hchoi : choi Ep = (t : ℂ) • Qᵀ := by
    ext p q'
    have := congrFun (congrFun hQ q') p
    rw [hs] at this
    simp only [adjacentChoiOperator, sop, Matrix.of_apply, Matrix.smul_apply] at this
    simp only [choi, Matrix.of_apply, Matrix.smul_apply, Matrix.transpose_apply]
    rw [← this]
    exact Finset.sum_congr rfl fun j _ => by rw [Complex.star_def, mul_comm]
  have Qti : Qᵀ * Qᵀ = Qᵀ := by rw [← Matrix.transpose_mul, Qi.eq]
  have ne : ∀ k, Ep k ≠ 0 := by
    intro k h0
    obtain ⟨g, hg⟩ := Quotient.exists_rep k
    have e := StepsCommutant.Ep_mul_E A {X | psi G X = X} k g
    rw [show StepsCommutant.Ep A {X | psi G X = X} k = 0 from h0, Matrix.zero_mul, ← hg, if_pos rfl] at e
    obtain ⟨x₀⟩ := (inferInstance : Nonempty (Fin q))
    have h1 := congrFun (congrFun e.symm x₀) x₀
    rw [A.E_eq, if_pos rfl, Matrix.zero_apply, mul_comm] at h1
    have hv := A.v_abs g x₀
    rw [h1] at hv
    exact (inv_ne_zero (show (r : ℂ) ≠ 0 by exact_mod_cast NeZero.ne r)) hv.symm
  have orth : ∀ a b, Ep a * Ep b = if a = b then Ep a else 0 := fun a b => StepsCommutant.Ep_mul A {X | psi G X = X} a b
  exact (trace_eq_of_choi Ep (fun k => StepsCommutant.Ep_herm A {X | psi G X = X} k) orth ne Qti hchoi k).trans
    (trace_eq_of_choi Ep (fun k => StepsCommutant.Ep_herm A {X | psi G X = X} k) orth ne Qti hchoi l).symm

/-- **Sizes and multiplicities**, for channels. -/
theorem trace_Ep_eq (entryPeriod : ℕ) (positive : 0 < entryPeriod)
    (periodic : ∀ x y, D.presentation.block x y ^ entryPeriod = 1) [Nonempty (Fin q)]
    (finite : FiniteAt D (neutralChannelWord side)) {r d : ℕ} [NeZero r] (A : SideAlgebra (Fin q) r d)
    {L : Type} [Fintype L] [DecidableEq L] (G : L → Matrix (Fin q) (Fin q) ℂ) (hG : IsChannel D (controlWire D c) G)
    (hleast : ∀ Y ∈ StepsCommutant.comm {X | psi G X = X}, ∃ cf, Y = StepsCommutant.comb A cf)
    (k l : StepsCommutant.Cls A {X | psi G X = X}) :
    trace (StepsCommutant.Ep A {X | psi G X = X} k) = trace (StepsCommutant.Ep A {X | psi G X = X} l) :=
  trace_Ep_eqM D c entryPeriod positive periodic finite A G (hG.toMatrix entryPeriod positive periodic) hleast k l

end SymPlGH.Paper.StepsFiveWire
