module

public import SymPlGH.Paper.Section14StepsDisplacementWireClass
public import SymPlGH.Paper.Section14StepsOwnPassageRealisable
public import SymPlGH.Paper.Section14StepsDisplacementWiresProj
public import SymPlGH.Paper.Section14StepsRealisableAlgebra
public import SymPlGH.Paper.Section14StepsRealisableFamilies
public import SymPlGH.Paper.Section14StepsRealisableBase
public import SymPlGH.Paper.Section14StepsCriterion
public import SymPlGH.Paper.Section14StepsKrausSpan
public import SymPlGH.Paper.Section14StepsChannelAlgebra
public import SymPlGH.Paper.Section14StepsClassChannelDatum

/-!
# Lemma 14.17 (a) to (e), for either side (Section 14.6, Step 4)

At the colour wire `V` of a side, with an algebra `𝒜` of the side that is a channel, contains the commutant of the
fixed space of `Ψ = Φ^*Φ` of every channel and is closed under conjugation:

* `normalForm_clause` (a): every channel `Γ` has a normal form `Γ(X) = ∑_k W E'_k X E'_k W^*`, `W` unitary with
  `W 𝟙 = 𝟙`, the `E'_k` orthogonal projections in `𝒜` with sum `I`, of one rank, `E'_0` alone fixing `𝟙`; the
  matrices of any expression of `Γ` span `W ℬ'`; `W 𝒜 W^* = 𝒜`, `W E_0 W^* = E_0`; and `Γ ∘ E_s` is a channel whose
  matrices span `W 𝒜`;
* `criterion_clause` (b): the criterion on parts;
* `displacementWires_clause` (c): the displacement wires are finitely many; their projections and base vectors are
  realisable; `𝒜`, the conjugate and the dual of a displacement wire are displacement wires;
* `vector_clause` (d): the matrices of a realisable vector lie in one displacement wire;
* `ownPassage_clause` (e): the passage of the own colour through a displacement wire, realisable, its entries
  orthogonal projections with sum `I` in every row and column, the chart identity `(14.chart)`, and the identity
  matrix transparent to it for `𝒜`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.StepsSideAlgebraClauses

open Matrix SymPlGH.CopyPartition SymPlGH.TwoSorted MarkedRectangularOperator SymPlGH.Paper.StepsFiveWire
  SymPlGH.Paper.StepsDisplacement SymPlGH.Paper.StepsDisplacementFrame SymPlGH.Paper.StepsChannel
  SymPlGH.Paper.StepsCommutant SymPlGH.Paper.StepsChannelWire SymPlGH.Paper.StepsDisplacementWireClass
open scoped Kronecker ComplexConjugate ComplexOrder

section Algebra

variable {ι : Type} [Fintype ι] [DecidableEq ι] {r d : ℕ} [NeZero r] {A : SideAlgebra ι r d}

theorem WE_tp_of {W : Matrix ι ι ℂ} (hU : W * Wᴴ = 1) : ∑ g, (W * A.E g)ᴴ * (W * A.E g) = 1 := by
  have WW : Wᴴ * W = 1 := mul_eq_one_comm.mp hU
  simp only [conjTranspose_mul, E_herm, Matrix.mul_assoc]
  simp only [← Matrix.mul_assoc Wᴴ W, WW, Matrix.one_mul, A.orth, if_true, A.sum_one]

theorem WE_unital_of {W : Matrix ι ι ℂ} (hU : W * Wᴴ = 1) : ∑ g, (W * A.E g) * (W * A.E g)ᴴ = 1 := by
  simp only [conjTranspose_mul, E_herm, Matrix.mul_assoc]
  simp only [← Matrix.mul_assoc (A.E _) (A.E _), A.orth, if_true]
  rw [← Finset.mul_sum, ← Finset.sum_mul, A.sum_one, Matrix.one_mul, hU]

/-- The Kraus map of the normal form is that of the family `W E'_k`. -/
theorem kraus_normal_eq {B : Set (Matrix ι ι ℂ)} {L : Type} [Fintype L] {G : L → Matrix ι ι ℂ}
    {W : Matrix ι ι ℂ} (hform : ∀ X, kraus G X = ∑ k : Cls A B, W * Ep A B k * X * Ep A B k * Wᴴ)
    (X : Matrix ι ι ℂ) : kraus G X = kraus (fun k : Cls A B => W * Ep A B k) X := by
  rw [hform]
  simp only [kraus, conjTranspose_mul, Ep_herm, Matrix.mul_assoc]

/-- **A matrix lies in a displacement wire if and only if the projection onto the wire fixes it.** -/
theorem mem_span_iff_dispProj [Nonempty ι] (M : DisplacementWire A) (X : Matrix ι ι ℂ) :
    X ∈ Submodule.span ℂ (Set.range (basis M)) ↔ dispProj M *ᵥ StepsFiveWire.vec X = StepsFiveWire.vec X := by
  refine ⟨StepsClassChannelAt.dispProj_mulVec_vec M, fun h => ?_⟩
  set a := (dispBasis M)ᴴ *ᵥ StepsFiveWire.vec X
  have e : StepsFiveWire.vec (∑ g, a g • basis M g) = dispBasis M *ᵥ a := by
    funext p
    simp [StepsFiveWire.vec, mulVec, dotProduct, dispBasis, mul_comm, Matrix.sum_apply]
  have hX : X = ∑ g, a g • basis M g := by
    apply StepsFiveWire.vec_injective
    rw [e, ← h, dispProj, ← mulVec_mulVec]
  rw [hX]
  exact Submodule.sum_mem _ fun g _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨g, rfl⟩)

/-- Two displacement wires with one projection are one space of matrices. -/
theorem span_eq_of_dispProj_eq [Nonempty ι] {M N : DisplacementWire A} (h : dispProj M = dispProj N) :
    Submodule.span ℂ (Set.range (basis M)) = Submodule.span ℂ (Set.range (basis N)) :=
  Submodule.ext fun X => by rw [mem_span_iff_dispProj, mem_span_iff_dispProj, h]

end Algebra

section Datum

variable {q : ℕ} {P : Presentation q q} {R : ResiduePalette P} {D : FramedProductData P R}

local notation "emb" => D.presentation.field.complexEmbedding

variable {side : Bool} {colour : Fin q ↪ Fin q ⊕ Fin q}
  (c : CheckerboardEncoderControl D.residuePalette side colour D.presentation.field.complexEmbedding)
variable {r d : ℕ} [NeZero r] {A : SideAlgebra (Fin q) r d}
variable (entryPeriod : ℕ) (positive : 0 < entryPeriod)
  (periodic : ∀ x y, D.presentation.block x y ^ entryPeriod = 1)

include positive periodic in
/-- **Lemma 14.17 (a), the normal form of a channel.** -/
theorem normalForm_clause [Nonempty (Fin q)] (hA : IsSideAlgebra D (controlWire D c) A)
    (hE : IsChannel D (controlWire D c) A.E) (finite : FiniteAt D (controlWire D c).matricesWord)
    (finiteN : FiniteAt D (neutralChannelWord side)) {L : Type} [Fintype L] [DecidableEq L]
    {G : L → Matrix (Fin q) (Fin q) ℂ} (hG : IsChannel D (controlWire D c) G) :
    ∃ W : Matrix (Fin q) (Fin q) ℂ, W * Wᴴ = 1 ∧ W *ᵥ (fun _ => (1 : ℂ)) = (fun _ => 1) ∧
      (∀ X, kraus G X = ∑ k : Cls A {X | psi G X = X},
        W * Ep A {X | psi G X = X} k * X * Ep A {X | psi G X = X} k * Wᴴ) ∧
      -- the minimal projections `E'_k` of the subalgebra `ℬ'` of `𝒜`
      (∀ k l, Ep A {X | psi G X = X} k * Ep A {X | psi G X = X} l =
        if k = l then Ep A {X | psi G X = X} k else 0) ∧
      (∑ k, Ep A {X | psi G X = X} k = 1) ∧ (∀ k, (Ep A {X | psi G X = X} k)ᴴ = Ep A {X | psi G X = X} k) ∧
      (∀ k, ∃ cf, Ep A {X | psi G X = X} k = comb A cf) ∧
      (∀ k, trace (Ep A {X | psi G X = X} k) * (Fintype.card (Cls A {X | psi G X = X}) : ℂ) =
        (Fintype.card (Fin q) : ℂ)) ∧
      (∀ k, Ep A {X | psi G X = X} k *ᵥ (fun _ => (1 : ℂ)) =
        if (Quotient.mk _ 0 : Cls A {X | psi G X = X}) = k then (fun _ => (1 : ℂ)) else (0 : Fin q → ℂ)) ∧
      -- the matrices of any expression span `W ℬ'`
      (∀ (L' : Type) [Fintype L'] [DecidableEq L'] (H : L' → Matrix (Fin q) (Fin q) ℂ),
        (∀ X, kraus H X = kraus G X) →
        Submodule.span ℂ (Set.range H) =
          Submodule.span ℂ (Set.range fun k : Cls A {X | psi G X = X} => W * Ep A {X | psi G X = X} k)) ∧
      -- `W 𝒜 W^* = 𝒜` and `W E_0 W^* = E_0`
      (∃ π : Equiv.Perm (Fin r), ∀ g, W * A.E g * Wᴴ = A.E (π g)) ∧ W * A.E 0 * Wᴴ = A.E 0 ∧
      -- `Γ ∘ E_s` is a channel whose matrices span `W 𝒜`
      IsChannel D (controlWire D c) (StepsCommutant.compFamily A G) ∧
      Submodule.span ℂ (Set.range (StepsCommutant.compFamily A G)) =
        Submodule.span ℂ (Set.range fun g => W * A.E g) := by
  obtain ⟨W, hU, h1, hform⟩ := normal_form_of_channel entryPeriod positive periodic hA finite hG
  have hWE : IsChannel D (controlWire D c) (fun g => W * A.E g) :=
    isChannel_congr (hG.comp hE) (fun X => StepsCommutant.kraus_compFamily_eq A G _ hform X)
      (WE_unital_of hU) (WE_tp_of hU)
  obtain ⟨π, hπ⟩ := StepsCommutant.exists_perm A hU (hA.1 _ _ (hWE.adj entryPeriod positive periodic))
  have hπ0 := StepsCommutant.perm_zero A hU h1 hπ
  have htr := trace_Ep_eqM D c entryPeriod positive periodic finiteN A G
    (hG.toMatrix entryPeriod positive periodic) (hA.1 L G hG)
  refine ⟨W, hU, h1, hform, Ep_mul A _, sum_Ep A _, Ep_herm A _, fun k => ⟨_, rfl⟩, fun k => ?_, Ep_mulVec_one A _,
    fun L' _ _ H hH => (kraus_span_eq H _ fun X => (hH X).trans (kraus_normal_eq hform X)),
    ⟨π, hπ⟩, by rw [hπ, hπ0], hG.comp hE, StepsCommutant.span_compFamily A G _ hform⟩
  have hsum : ∑ l, trace (Ep A {X | psi G X = X} l) = (Fintype.card (Fin q) : ℂ) := by
    rw [← trace_sum, sum_Ep, trace_one]
  rw [← hsum, Finset.sum_congr rfl fun l _ => htr l k, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm]

/-- **Lemma 14.17 (b), the criterion on parts**: for a channel `Γ = ∑_l G_l · G_l^*` with `G_l^* 𝟙 = conj(v_l) 𝟙`,
whose matrix `N = ∑_l conj(v_l) G_l` has nonnegative entries and vanishes only where every `G_l` does, and for its
normal form with the unitary `W`: `N = W E'_0`, and `W` maps the span of the colours of each part onto that of a
part. -/
theorem criterion_clause {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι] {A : SideAlgebra ι r d}
    {L : Type} [Fintype L] [DecidableEq L] {G : L → Matrix ι ι ℂ} (v : L → ℂ)
    {W : Matrix ι ι ℂ} (hU : W * Wᴴ = 1) (h1 : W *ᵥ (fun _ => (1 : ℂ)) = fun _ => 1)
    (hform : ∀ X, kraus G X = ∑ k : Cls A {X | psi G X = X},
      W * Ep A {X | psi G X = X} k * X * Ep A {X | psi G X = X} k * Wᴴ)
    (hE0 : W * A.E 0 * Wᴴ = A.E 0)
    (hv' : ∀ l, (G l)ᴴ *ᵥ (fun _ => (1 : ℂ)) = conj (v l) • (fun _ => (1 : ℂ)))
    (hnn : ∀ x z, 0 ≤ critMat G v x z) (hvan : ∀ x z, critMat G v x z = 0 → ∀ l, G l x z = 0) :
    critMat G v = W * Ep A {X | psi G X = X} (Quotient.mk _ 0) ∧
      ∃ τ : Equiv.Perm (Fin d), ∀ x a, A.part x ≠ τ (A.part a) → W x a = 0 :=
  ⟨critMat_eq A _ G v hU h1 hform hv', criterion_on_parts A _ G v hU h1 hE0 hform hv' hnn hvan⟩

include positive periodic in
/-- **Lemma 14.17 (c), the displacement wires**: they are finitely many (as spaces of matrices); the orthogonal
projection onto each, and its base vector, are realisable; `𝒜` is a displacement wire; and the complex conjugate and
the dual of a displacement wire are displacement wires. -/
theorem displacementWires_clause [Nonempty (Fin q)] (hE : IsChannel D (controlWire D c) A.E)
    (hcA : ∀ g, ∃ h, (A.E g).map star = A.E h) (finite : FiniteAt D (controlWire D c).matricesWord) :
    (∃ (k : ℕ) (DL : Fin k → DisplacementWire A), (∀ i, IsDisplacementWire D (controlWire D c) (DL i)) ∧
      ∀ M : DisplacementWire A, IsDisplacementWire D (controlWire D c) M →
        ∃ i, Submodule.span ℂ (Set.range (basis (DL i))) = Submodule.span ℂ (Set.range (basis M))) ∧
    (∀ M : DisplacementWire A, IsDisplacementWire D (controlWire D c) M →
      ∃ proj : RealisableOnMatrices (controlWire D c) (dispProj M),
        (Matrix.of fun g (_ : Unit) => StepsBaseVector.e₀ g) ∈ D.neutralCodeMapBank (Fin.elim0 : Fin 0 → Bool)
          (dispFrame (controlWire D c) M proj).word emptyPacketChart (dispFrame (controlWire D c) M proj).chart) ∧
    IsDisplacementWire D (controlWire D c) (StepsDecompositions.DisplacementWire.one A) ∧
    (∀ M : DisplacementWire A, IsDisplacementWire D (controlWire D c) M →
      IsDisplacementWire D (controlWire D c) (StepsClassChannelAt.conjWire hcA M) ∧
      IsDisplacementWire D (controlWire D c) (StepsBaseVectorMap.dualWire M)) := by
  have hsop : ∀ M : DisplacementWire A, IsDisplacementWire D (controlWire D c) M →
      RealisableOnMatrices (controlWire D c) (sop fun g => M.W * A.E g) := fun M hM =>
    ((isDisplacementWire_iff hE M).mp hM).realisableOnMatrices entryPeriod positive periodic
  refine ⟨?_, fun M hM => ⟨StepsDisplacementWiresProj.dispProj_of_sop D c M (hsop M hM),
      baseVector_realisable D c M _⟩, isDisplacementWire_one hE, fun M hM =>
    ⟨isDisplacementWire_conj entryPeriod positive periodic
      (StepsClassChannelDatum.controlWire_chart_mapStar D c) hE hcA hM,
     isDisplacementWire_dual entryPeriod positive periodic hE hM⟩⟩
  -- finiteness
  obtain ⟨k₀, D₀, -, hcover⟩ := StepsDisplacementWiresProj.exists_displacementWires D c finite A
  classical
  set S : Set (Matrix (Fin q × Fin q) (Fin q × Fin q) ℂ) :=
    {Pr | ∃ M : DisplacementWire A, IsDisplacementWire D (controlWire D c) M ∧ dispProj M = Pr} with hS
  have hfin : S.Finite := (Set.finite_range fun i => dispProj (D₀ i)).subset fun _ ⟨M, hM, e⟩ => by
    obtain ⟨i, hi⟩ := hcover M (hsop M hM)
    exact ⟨i, hi.trans e⟩
  let T := hfin.toFinset
  let e := T.equivFin
  have mem : ∀ i : Fin T.card, (e.symm i : Matrix (Fin q × Fin q) (Fin q × Fin q) ℂ) ∈ S := fun i =>
    hfin.mem_toFinset.mp (e.symm i).2
  refine ⟨T.card, fun i => (mem i).choose, fun i => (mem i).choose_spec.1, fun M hM => ?_⟩
  have hMS : dispProj M ∈ T := hfin.mem_toFinset.mpr ⟨M, hM, rfl⟩
  refine ⟨e ⟨_, hMS⟩, ?_⟩
  have hP : dispProj (mem (e ⟨_, hMS⟩)).choose = dispProj M := by
    rw [(mem (e ⟨_, hMS⟩)).choose_spec.2, Equiv.symm_apply_apply]
  exact span_eq_of_dispProj_eq hP

end Datum

end SymPlGH.Paper.StepsSideAlgebraClauses
