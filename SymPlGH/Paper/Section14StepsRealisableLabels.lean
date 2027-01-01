module

public import SymPlGH.Paper.Section14StepsRealisable
public import SymPlGH.Paper.Section14StepsFiveWireCrossing
public import SymPlGH.Paper.Section13LabelWireLabels
public import SymPlGH.Paper.Section13PrintedBLabels
public import SymPlGH.Problem.Placed.PlacedDoubleFineCycle

/-!
# The algebra of a side from Theorem 13.6 (Section 14.6, `The algebra of a side')

The realisable maps of Section 13 (`currentCodeMapBank`, scales in the coefficient field) and those of the
wires of Section 14 (`neutralCodeMapBank`, complex scales) agree on the maps that fix a vector with a
fixed linear functional: the scale is then a sum of entries of the table (`current_of_neutral`).

For the colour wire of a side (`controlWire`), the map `Ψ = Φ^*Φ` of a channel is a realisable expectation
in the sense of Section 13.7 (`supportedAnchoredExpectation_psi`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.StepsFiveWire

open Matrix SymPlGH.CopyPartition SymPlGH.TwoSorted MarkedRectangularOperator SymPlGH.Paper.StepsChannel
open scoped Kronecker

section Convert

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P} {D : FramedProductData P R}

/-- **From complex scales to field scales**: a realisable map whose reading `B T A^*` has a sum of entries
in one row equal to `1` is realisable with a scale in the coefficient field. -/
theorem current_of_neutral {a b : ℕ} {X Y κ : Type} [Fintype X] [Fintype Y] [Fintype κ]
    {u : Fin a → Bool} {v : Fin b → Bool} {A : Matrix (Fin a → Fin l ⊕ Fin r) X ℂ}
    {B : Matrix (Fin b → Fin l ⊕ Fin r) Y ℂ} {T : Matrix Y X ℂ} (h : T ∈ D.neutralCodeMapBank u v A B)
    (p₀ : Fin b → Fin l ⊕ Fin r) (g : κ → (Fin a → Fin l ⊕ Fin r)) (sum : ∑ k, (B * T * Aᴴ) p₀ (g k) = 1) :
    T ∈ D.residuePalette.currentCodeMapBank u v 0 0 A B := by
  obtain ⟨G, s, hs, tab⟩ := h
  have key : D.presentation.field.complexEmbedding (∑ k, G.table p₀ (g k)) = s := by
    rw [map_sum]
    have : ∀ k, D.presentation.field.complexEmbedding (G.table p₀ (g k)) = s * (B * T * Aᴴ) p₀ (g k) := by
      intro k
      have := congrFun (congrFun tab p₀) (g k)
      simpa [Matrix.map_apply, Matrix.smul_apply] using this
    simp only [this, ← Finset.mul_sum, sum, mul_one]
  refine ⟨G, ∑ k, G.table p₀ (g k), ?_, ?_⟩
  · intro h0; apply hs; rw [← key, h0, map_zero]
  · rw [key]; exact tab

end Convert


/-- Reading a matrix through a chart that is a coordinate injection at the pins `pin`. -/
theorem read_pins {n : ℕ} {X : Type} [Fintype X] [DecidableEq X] {l r : ℕ}
    (B : Matrix (Fin n → Fin l ⊕ Fin r) X ℂ) (pin : X → (Fin n → Fin l ⊕ Fin r))
    (hB : ∀ a i, B (pin a) i = if i = a then 1 else 0) (T : Matrix X X ℂ) (a b : X) :
    (B * T * Bᴴ) (pin a) (pin b) = T a b := by
  simp [Matrix.mul_apply, conjTranspose_apply, hB, Finset.sum_ite_eq', ite_mul, mul_ite]

/-- Reading a map through two charts that are coordinate injections at the pins. -/
theorem read_pins₂ {n m : ℕ} {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] {l r : ℕ}
    (A : Matrix (Fin n → Fin l ⊕ Fin r) X ℂ) (B : Matrix (Fin m → Fin l ⊕ Fin r) Y ℂ)
    (pinA : X → (Fin n → Fin l ⊕ Fin r)) (pinB : Y → (Fin m → Fin l ⊕ Fin r))
    (hA : ∀ a i, A (pinA a) i = if i = a then 1 else 0) (hB : ∀ a i, B (pinB a) i = if i = a then 1 else 0)
    (T : Matrix Y X ℂ) (b : Y) (a : X) : (B * T * Aᴴ) (pinB b) (pinA a) = T b a := by
  simp [Matrix.mul_apply, conjTranspose_apply, hA, hB, Finset.sum_ite_eq', ite_mul, mul_ite]

section Datum

variable {q : ℕ} {P : Presentation q q} {R : ResiduePalette P} (D : FramedProductData P R)


/-- The pins of a pair of colours on the wire of the matrices of a colour wire. -/
def pairPins (colour : Fin q ↪ Fin q ⊕ Fin q) (p : Fin q × Fin q) : Fin (1 + 1) → Fin q ⊕ Fin q :=
  Fin.append (fun _ : Fin 1 => colour p.1) (fun _ : Fin 1 => colour p.2)

variable {side : Bool} {colour : Fin q ↪ Fin q ⊕ Fin q}
  (c : CheckerboardEncoderControl D.residuePalette side colour D.presentation.field.complexEmbedding)

theorem controlWire_matricesChart :
    (controlWire D c).matricesChart = orderedProductChart (controlWire D c).chart (controlWire D c).chart := by
  rw [FramedWire.matricesChart, controlWire_dualChart]

local notation "site[" s "]" => (fun _ : Fin 1 => s)

/-- The pin of a colour on the colour wire. -/
def colourPin (colour : Fin q ↪ Fin q ⊕ Fin q) (x : Fin q) : Fin 1 → Fin q ⊕ Fin q := fun _ => colour x

theorem controlWire_colourPin (a i : Fin q) :
    (controlWire D c).chart (colourPin colour a) i = if i = a then 1 else 0 := by
  simp only [controlWire, colourWire, physicalPinChart, Matrix.of_apply, singleHostNumbering,
    Function.Embedding.coeFn_mk, colourPin]
  by_cases h : i = a
  · subst h; simp; rfl
  · rw [if_neg, if_neg h]
    intro e; exact h (colour.injective (congrFun e 0)).symm

theorem controlWire_pairPins (a i : Fin q × Fin q) :
    orderedProductChart (controlWire D c).chart (controlWire D c).chart (StepsFiveWire.pairPins colour a) i =
      if i = a then 1 else 0 := by
  obtain ⟨i1, i2⟩ := i
  change ((controlWire D c).chart ⊗ₖ (controlWire D c).chart) ((Fin.appendEquiv 1 1).symm
    (Fin.appendEquiv 1 1 (colourPin colour a.1, colourPin colour a.2))) (i1, i2) = _
  rw [Equiv.symm_apply_apply]
  show (controlWire D c).chart (colourPin colour a.1) i1 * (controlWire D c).chart (colourPin colour a.2) i2 = _
  rw [controlWire_colourPin, controlWire_colourPin]
  by_cases h1 : i1 = a.1 <;> by_cases h2 : i2 = a.2 <;> simp [h1, h2, Prod.ext_iff]

theorem controlWire_wire_current [Nonempty (Fin q)] :
    (1 : Matrix (Fin q) (Fin q) ℂ) ∈ D.residuePalette.currentCodeMapBank site[side] site[side] 0 0
      (controlWire D c).chart (controlWire D c).chart := by
  obtain ⟨x₀⟩ := (inferInstance : Nonempty (Fin q))
  refine current_of_neutral (controlWire D c).unit (colourPin colour x₀) (fun _ : Unit => colourPin colour x₀) ?_
  rw [Fintype.sum_unique, read_pins _ (colourPin colour) (controlWire_colourPin D c)]
  simp

theorem copyingTensor_eq : copyingTensor (Fin q) = coordinateCopy (C := Fin q) := by
  ext p a
  simp [copyingTensor, coordinateCopy, Prod.ext_iff]

theorem controlWire_copy_current [Nonempty (Fin q)] :
    copyingTensor (Fin q) ∈ D.residuePalette.currentCodeMapBank site[side] (neutralChannelWord side) 0 0
      (controlWire D c).chart (orderedProductChart (controlWire D c).chart (controlWire D c).chart) := by
  obtain ⟨x₀⟩ := (inferInstance : Nonempty (Fin q))
  rw [copyingTensor_eq]
  refine current_of_neutral (controlWire_copy D c) (StepsFiveWire.pairPins colour (x₀, x₀)) (fun _ : Unit => colourPin colour x₀) ?_
  rw [Fintype.sum_unique, read_pins₂ _ _ (colourPin colour) (StepsFiveWire.pairPins colour) (controlWire_colourPin D c)
    (controlWire_pairPins D c)]
  simp [coordinateCopy]

theorem controlWire_copyAdj_current [Nonempty (Fin q)] :
    (copyingTensor (Fin q))ᴴ ∈ D.residuePalette.currentCodeMapBank (neutralChannelWord side) site[side] 0 0
      (orderedProductChart (controlWire D c).chart (controlWire D c).chart) (controlWire D c).chart := by
  obtain ⟨x₀⟩ := (inferInstance : Nonempty (Fin q))
  rw [copyingTensor_eq]
  refine current_of_neutral (controlWire_copyAdj D c) (colourPin colour x₀) (fun _ : Unit => StepsFiveWire.pairPins colour (x₀, x₀)) ?_
  rw [Fintype.sum_unique, read_pins₂ _ _ (StepsFiveWire.pairPins colour) (colourPin colour) (controlWire_pairPins D c)
    (controlWire_colourPin D c)]
  simp [coordinateCopy]

theorem controlWire_ones_neutral :
    (Matrix.of fun (_ : Fin q) (_ : Unit) => (1 : ℂ)) ∈ D.neutralCodeMapBank (Fin.elim0 : Fin 0 → Bool) site[side]
      emptyPacketChart (controlWire D c).chart := by
  have cup := (controlWire D c).cupS_holds
  unfold FramedWire.cupS at cup
  rw [controlWire_dualChart] at cup
  have iso2 := orderedProductChart_isometry _ _ (controlWire D c).iso (controlWire D c).iso
  have h := D.neutralCodeMapBank_series (by convert iso2) cup (controlWire_copyAdj D c)
  convert h using 1
  ext x u
  simp [Matrix.mul_apply, coordinateCopy, coordCup, Fintype.sum_prod_type, conjTranspose_apply, Prod.ext_iff]

theorem controlWire_ones_current [Nonempty (Fin q)] :
    (Matrix.of fun (_ : Fin q) (_ : Unit) => (1 : ℂ)) ∈ D.residuePalette.currentCodeMapBank (Fin.elim0 : Fin 0 → Bool)
      site[side] 0 0 emptyPacketChart (controlWire D c).chart := by
  obtain ⟨x₀⟩ := (inferInstance : Nonempty (Fin q))
  refine current_of_neutral (controlWire_ones_neutral D c) (colourPin colour x₀)
    (fun _ : Unit => (Fin.elim0 : Fin 0 → Fin q ⊕ Fin q)) ?_
  simp [Matrix.mul_apply, conjTranspose_apply, emptyPacketChart]
  show ∑ i, (controlWire D c).chart (colourPin colour x₀) i * (1 : ℂ) = 1
  simp [controlWire_colourPin]

theorem controlWire_chart_real (p : Fin 1 → Fin q ⊕ Fin q) (i : Fin q) :
    star ((controlWire D c).chart p i) = (controlWire D c).chart p i := by
  simp only [controlWire, colourWire, physicalPinChart, Matrix.of_apply]
  split_ifs <;> simp

theorem controlWire_conjugate_current :
    ∀ X, X ∈ D.residuePalette.currentCodeMapBank (neutralChannelWord side) (neutralChannelWord side) 0 0
        (orderedProductChart (controlWire D c).chart (controlWire D c).chart)
        (orderedProductChart (controlWire D c).chart (controlWire D c).chart) →
      X.map (starRingEnd ℂ) ∈ D.residuePalette.currentCodeMapBank (neutralChannelWord side) (neutralChannelWord side)
        0 0 (orderedProductChart (controlWire D c).chart (controlWire D c).chart)
        (orderedProductChart (controlWire D c).chart (controlWire D c).chart) := by
  intro X hX
  have h := ResiduePalette.currentCodeMapBank_conjugate D.residuePalette c.mirror c.conjugate c.compatible
    c.edge c.left c.right hX
  have real : (orderedProductChart (controlWire D c).chart (controlWire D c).chart).map (starRingEnd ℂ) =
      orderedProductChart (controlWire D c).chart (controlWire D c).chart := by
    have hA : (controlWire D c).chart.map (starRingEnd ℂ) = (controlWire D c).chart := by
      ext p i; exact controlWire_chart_real D c p i
    have hm : ∀ {n m : ℕ} {X Y : Type} (A : Matrix (Fin n → Fin q ⊕ Fin q) X ℂ)
        (B : Matrix (Fin m → Fin q ⊕ Fin q) Y ℂ),
        (orderedProductChart A B).map (starRingEnd ℂ) = orderedProductChart (A.map (starRingEnd ℂ))
          (B.map (starRingEnd ℂ)) := by
      intro n m X Y A B
      ext p i
      simp [orderedProductChart, Matrix.kronecker_apply]
    rw [hm, hA]
  rw [neg_zero] at h
  erw [real] at h
  exact h

variable {L : Type} [Fintype L] [DecidableEq L]

/-- **`Ψ = Φ^*Φ` is a realisable expectation** (Section 13.7) on the colour wire of a side: realisable with
field scales, Hermitian, idempotent, in normalised Kraus form, fixing `I` and `𝟙𝟙^*`. -/
theorem supportedAnchoredExpectation_psiM (entryPeriod : ℕ) (positive : 0 < entryPeriod)
    (periodic : ∀ x y, D.presentation.block x y ^ entryPeriod = 1) [Nonempty (Fin q)] {G : L → Matrix (Fin q) (Fin q) ℂ}
    (h : IsMatrixChannel D (controlWire D c) G) (finite : FiniteAt D (controlWire D c).matricesWord) :
    SupportedAnchoredExpectation (I := Fin q) D.residuePalette (neutralChannelWord side) 0
      (orderedProductChart (controlWire D c).chart (controlWire D c).chart) (sopPsi G) := by
  have fin := h.finitePowerRays_psi entryPeriod positive periodic finite
  have hs := h.real
  have ha := realisableOnMatrices_adjoint entryPeriod positive periodic hs
  have hp : sopPsi G ∈ D.neutralCodeMapBank (controlWire D c).matricesWord (controlWire D c).matricesWord
      (controlWire D c).matricesChart (controlWire D c).matricesChart :=
    D.neutralCodeMapBank_series (by convert matricesChart_iso (controlWire D c)) hs ha
  rw [controlWire_matricesChart] at hp
  have one : sopPsi G *ᵥ vecE (1 : Matrix (Fin q) (Fin q) ℂ) = vecE 1 := by
    rw [sopPsi_mulVec, psi_one G h.tp h.unital]
  obtain ⟨x₀⟩ := (inferInstance : Nonempty (Fin q))
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine current_of_neutral hp (StepsFiveWire.pairPins colour (x₀, x₀)) (fun y => StepsFiveWire.pairPins colour (y, y)) ?_
    simp only [read_pins _ (StepsFiveWire.pairPins colour) (controlWire_pairPins D c)]
    have := congrFun one (x₀, x₀)
    simpa [mulVec, dotProduct, vecE, Fintype.sum_prod_type, Matrix.one_apply] using this
  · rw [sopPsi]; exact isHermitian_conjTranspose_mul_self _
  · show sopPsi G * sopPsi G = sopPsi G
    apply matrix_ext_vecE
    intro X
    rw [← mulVec_mulVec, sopPsi_mulVec, sopPsi_mulVec, psi_idem G h.tp h.unital fin]
  · refine ⟨L × L, inferInstance, Matrix.of fun p m => ((G m.2)ᴴ * G m.1) p.2 p.1, 1, one_pos, ?_⟩
    apply matrix_ext_vecE
    intro X
    rw [sopPsi_mulVec]
    have := normalizedGramChannel_kraus (Matrix.of fun (p : Fin q × Fin q) (m : L × L) =>
      ((G m.2)ᴴ * G m.1) p.2 p.1) 1 X
    rw [show (SymPlGH.ChannelProjection.entries X) = vecE X from rfl] at this
    have hk : ∀ z : L × L, adjacentKraus (Matrix.of fun (p : Fin q × Fin q) (m : L × L) =>
        ((G m.2)ᴴ * G m.1) p.2 p.1) z = (G z.2)ᴴ * G z.1 := fun z => by ext; rfl
    rw [this]
    simp only [Nat.cast_one, inv_one, one_smul, hk]
    congr 1
    rw [psi, krausAdj_kraus, kraus]
    exact Finset.sum_congr rfl fun m _ => by rw [Matrix.mul_assoc]
  · exact one
  · have := psi_ones G h.tp h.unital fin h.ones
    have e := sopPsi_mulVec G ones
    rw [this] at e
    exact e





/-! ## Torsion of the realisable maps of the colour wire -/

theorem neutral_of_current {a b : ℕ} {X Y : Type} [Fintype X] [Fintype Y] {u : Fin a → Bool} {v : Fin b → Bool}
    {A : Matrix (Fin a → Fin q ⊕ Fin q) X ℂ} {B : Matrix (Fin b → Fin q ⊕ Fin q) Y ℂ} {T : Matrix Y X ℂ}
    (h : T ∈ D.residuePalette.currentCodeMapBank u v 0 0 A B) : T ∈ D.neutralCodeMapBank u v A B := by
  obtain ⟨G, s, hs, tab⟩ := h
  exact ⟨G, D.presentation.field.complexEmbedding s, (map_ne_zero _).mpr hs, tab⟩

/-- The entrywise powers `M^{∘(k+1)}`. -/
def spow (M : Matrix (Fin q) (Fin q) ℂ) (k : ℕ) : Matrix (Fin q) (Fin q) ℂ := Matrix.of fun a b => M a b ^ (k + 1)

/-- **Entrywise products are realisable**: `M ∘ N = cp^* (M ⊗ N) cp`. -/
theorem schur_mem {M N : Matrix (Fin q) (Fin q) ℂ}
    (hM : M ∈ D.neutralCodeMapBank site[side] site[side] (controlWire D c).chart (controlWire D c).chart)
    (hN : N ∈ D.neutralCodeMapBank site[side] site[side] (controlWire D c).chart (controlWire D c).chart) :
    (Matrix.of fun a b => M a b * N a b) ∈
      D.neutralCodeMapBank site[side] site[side] (controlWire D c).chart (controlWire D c).chart := by
  have iso2 := orderedProductChart_isometry _ _ (controlWire D c).iso (controlWire D c).iso
  have h1 := D.neutralCodeMapBank_parallel hM hN
  have h2 := D.neutralCodeMapBank_series (by convert iso2 <;> rfl) (controlWire_copy D c) h1
  have h3 := D.neutralCodeMapBank_series (by convert iso2 <;> rfl) h2 (controlWire_copyAdj D c)
  convert h3 using 1
  ext a b
  simp only [Matrix.mul_apply, coordinateCopy, Fintype.sum_prod_type, conjTranspose_apply, Matrix.kronecker_apply,
    Prod.ext_iff, Matrix.of_apply]
  simp [ite_and, Finset.sum_ite_eq']

theorem spow_mem {M : Matrix (Fin q) (Fin q) ℂ}
    (hM : M ∈ D.neutralCodeMapBank site[side] site[side] (controlWire D c).chart (controlWire D c).chart) (k : ℕ) :
    spow M k ∈ D.neutralCodeMapBank site[side] site[side] (controlWire D c).chart (controlWire D c).chart := by
  induction k with
  | zero => convert hM using 1; ext a b; simp [spow]
  | succ k ih =>
    convert schur_mem D c ih hM using 1
    ext a b; simp [spow, pow_succ]

omit [Fintype L] [DecidableEq L] in
theorem hasTorsionRatios_of_finitePointwiseRays {α : Type} {g : α → ℂ}
    (h : SymPlGH.Evaluation.Structural.FinitePointwiseRays g) : SymPlGH.HasTorsionRatios g := by
  intro i j hi hj
  obtain ⟨m, hm, e⟩ := SymPlGH.Evaluation.Structural.exists_pow_eq_of_finitePointwiseRays h hi hj
  refine isOfFinOrder_iff_pow_eq_one.mpr ⟨m, hm, ?_⟩
  rw [div_pow, e, div_self (pow_ne_zero _ hj)]

/-- **The realisable maps of the colour wire are torsion** at finite type at four legs: the entrywise powers of
`M ⊗ 1` are realisable at four legs, so they lie on finitely many rays. -/
theorem controlWire_torsion [Nonempty (Fin q)] (finite : FiniteAt D (neutralChannelWord side))
    (M : Matrix (Fin q) (Fin q) ℂ)
    (hM : M ∈ D.residuePalette.currentCodeMapBank site[side] site[side] 0 0 (controlWire D c).chart
      (controlWire D c).chart) :
    SymPlGH.HasTorsionRatios (fun p : Fin q × Fin q => M p.1 p.2) := by
  obtain ⟨x₀⟩ := (inferInstance : Nonempty (Fin q))
  have hN := neutral_of_current D hM
  let g : (Fin q × Fin q) × (Fin q × Fin q) → ℂ := fun p => (M ⊗ₖ (1 : Matrix (Fin q) (Fin q) ℂ)) p.1 p.2
  let Lm : Matrix (Fin q × Fin q) (Fin q × Fin q) ℂ →ₗ[ℂ] ((Fin q × Fin q) × (Fin q × Fin q) → ℂ) :=
    { toFun := fun T p => T p.1 p.2, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  have iso2 := orderedProductChart_isometry _ _ (controlWire D c).iso (controlWire D c).iso
  have fin4 := finite_bank_rays (orderedProductChart (controlWire D c).chart (controlWire D c).chart)
    (by convert iso2) finite
  have fin' := SymPlGH.finite_projectiveRay_image ℂ Lm _ fin4
  have rays : SymPlGH.Evaluation.Structural.FinitePointwiseRays g := by
    refine fin'.subset ?_
    rintro _ ⟨k, rfl⟩
    refine ⟨Lm (spow M k ⊗ₖ (1 : Matrix (Fin q) (Fin q) ℂ)),
      ⟨_, D.neutralCodeMapBank_parallel (spow_mem D c hN k) (controlWire D c).unit, rfl⟩, ?_⟩
    congr 1
    funext p
    show (spow M k ⊗ₖ (1 : Matrix (Fin q) (Fin q) ℂ)) p.1 p.2 = (g ^ (k + 1)) p
    simp only [g, Pi.pow_apply, Matrix.kronecker_apply, spow, Matrix.of_apply, Matrix.one_apply, mul_pow]
    by_cases h : p.1.2 = p.2.2 <;> simp [h, Matrix.one_apply]
  have tg := hasTorsionRatios_of_finitePointwiseRays rays
  have := LabelWireLabels.hasTorsionRatios_comp tg (fun p : Fin q × Fin q => ((p.1, x₀), (p.2, x₀)))
  convert this using 1
  funext p
  simp [g, Matrix.kronecker_apply]

/-- **`Ψ = Φ^*Φ` is a realisable expectation**, for a channel. -/
theorem supportedAnchoredExpectation_psi (entryPeriod : ℕ) (positive : 0 < entryPeriod)
    (periodic : ∀ x y, D.presentation.block x y ^ entryPeriod = 1) [Nonempty (Fin q)] {G : L → Matrix (Fin q) (Fin q) ℂ}
    (h : IsChannel D (controlWire D c) G) (finite : FiniteAt D (controlWire D c).matricesWord) :
    SupportedAnchoredExpectation (I := Fin q) D.residuePalette (neutralChannelWord side) 0
      (orderedProductChart (controlWire D c).chart (controlWire D c).chart) (sopPsi G) :=
  supportedAnchoredExpectation_psiM D c entryPeriod positive periodic (h.toMatrix entryPeriod positive periodic) finite

end Datum

end SymPlGH.Paper.StepsFiveWire
