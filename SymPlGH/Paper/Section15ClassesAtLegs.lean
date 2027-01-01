module

public import SymPlGH.Evaluation.Odd.Structure.DoubleHadamard

@[expose] public section

attribute [local simp] Function.swap

/-!
# The classes of a realisable indicator, from finite type at two and four legs

Theorem 15.9 of the paper with its printed hypotheses: finite type at two legs `L_0` and at
four left legs of the degrees `1, -1, 1, -1` (in this order), and no other finite type.

A leg of a left terminal is its current: the degree of the terminal minus the grades of the
weights at it, modulo the left order. Finite type at a list of left legs means that the
nonzero values of the gadgets on left terminals with these currents lie on finitely many
lines.

The proof follows the library proof of the double Hadamard form. The two families of gadgets
it uses lie on the given legs:

* the iterates of the annulus applied to the alternating four-star keep the currents
  `1, -1, 1, -1` of the four-star;
* of the entrywise powers of the radial path, whose two terminals have the currents `1` and
  `-1`, we use only the powers whose exponent is a multiple of the period; they have two
  terminals of current zero, and two of them are proportional, which is all the fourth
  moment of the radial correlation needs.

Both families are built on a palette with the mask added and both moduli raised to the
period; passing back to the given palette keeps the currents of the terminals.
-/

noncomputable section
set_option autoImplicit false

namespace SymPlGH.TwoSorted

open SymPlGH Matrix
open SymPlGH.TwoSorted.TwinPhaseCompletionData (boundaryVertexDegree)
open scoped Classical Matrix BigOperators ComplexConjugate

section Legs

variable {l r : ℕ} {P : Presentation l r}

namespace ResidueBoundaryGadget

/-- The lines of the nonzero values of the gadgets on `n` left terminals whose currents
are `c`. -/
def leftLegRays (R : ResiduePalette P) {n : ℕ} (c : Fin n → ZMod R.leftOrder) :
    Set (Submodule P.field.K ((Fin n → Fin l ⊕ Fin r) → P.field.K)) :=
  {ray | ∃ G : ResidueBoundaryGadget R (fun _ : Fin n => false),
    (∀ i, (G.portCurrent i).1 = c i) ∧ G.tensor ≠ 0 ∧ projectiveRay P.field.K G.tensor = ray}

/-- Finite type at the list of left legs `c`. -/
def FiniteTypeAtLeftLegs (R : ResiduePalette P) {n : ℕ} (c : Fin n → ZMod R.leftOrder) : Prop :=
  (leftLegRays R c).Finite

variable {R : ResiduePalette P}

theorem leftLegRays_subset_rays {n : ℕ} (c : Fin n → ZMod R.leftOrder) :
    leftLegRays R c ⊆ rays R (fun _ : Fin n => false) := by
  rintro _ ⟨G, _, live, rfl⟩
  exact ⟨G, live, rfl⟩

/-- Finite type at all left words of length `n` gives finite type at each list of left legs. -/
theorem finiteTypeAtLeftLegs_of_rays {n : ℕ} {c : Fin n → ZMod R.leftOrder}
    (finite : (rays R (fun _ : Fin n => false)).Finite) : FiniteTypeAtLeftLegs R c :=
  finite.subset (leftLegRays_subset_rays c)

/-- A linear read of a family of gadgets on one list of legs has finitely many lines. -/
theorem finite_linearRead_rays_atLegs {n : ℕ} {c : Fin n → ZMod R.leftOrder}
    {I A : Type*} [AddCommGroup A] [Module P.field.K A]
    (G : I → ResidueBoundaryGadget R (fun _ : Fin n => false))
    (onLegs : ∀ k i, ((G k).portCurrent i).1 = c i)
    (read : ((Fin n → Fin l ⊕ Fin r) → P.field.K) →ₗ[P.field.K] A)
    (finite : FiniteTypeAtLeftLegs R c) :
    (projectiveRay P.field.K '' Set.range (fun k => read (G k).tensor)).Finite := by
  let tensors := Set.range (fun k => (G k).tensor)
  have finiteTensors : (projectiveRay P.field.K '' tensors).Finite := by
    apply (finite.insert ⊥).subset
    rintro _ ⟨f, ⟨k, rfl⟩, rfl⟩
    by_cases live : (G k).tensor ≠ 0
    · exact Set.mem_insert_of_mem _ ⟨G k, onLegs k, live, rfl⟩
    · dsimp only
      rw [not_ne_iff.mp live, projectiveRay_zero]
      exact Set.mem_insert _ _
  apply (finite_projectiveRay_image P.field.K read tensors finiteTensors).subset
  rintro _ ⟨x, ⟨k, rfl⟩, rfl⟩
  exact ⟨_, ⟨_, ⟨k, rfl⟩, rfl⟩, rfl⟩

/-- The left current of a port, read off the vertex. -/
theorem portCurrent_fst_eq {n : ℕ} {word : Fin n → Bool} (G : ResidueBoundaryGadget R word)
    (i : Fin n) (v : Fin G.input.graph.val.leftVertices) (at_ : G.ports i = .inl v) :
    (G.portCurrent i).1 = (G.input.graph.val.leftDegree v : ZMod R.leftOrder) -
      ((G.input.leftMarks v).map R.left_grade).sum := by
  simp only [portCurrent, ResiduePalette.vertexCurrent, at_, ResiduePalette.currentAt,
    boundaryVertexDegree, Sum.elim_inl]

/-- The parallel join of two gadgets on two left terminals adds the left currents. -/
theorem joinParallel_leftPortCurrent (G H : ResidueBoundaryGadget R (fun _ : Fin 2 => false))
    (i : Fin 2) :
    ((G.joinParallel H).portCurrent i).1 = (G.portCurrent i).1 + (H.portCurrent i).1 := by
  let O := G.parallelOccurrence H
  have side : shoreSide (O.vertexNumber (binaryStripPorts _ i)) = false :=
    (O.vertexNumber_side _).trans (G.parallelOccurrence_port H i)
  obtain ⟨a, ha⟩ : ∃ a, G.ports i = .inl a := by
    have t := G.typed i
    cases h : G.ports i with
    | inl a => exact ⟨a, rfl⟩
    | inr a => rw [h] at t; cases t
  obtain ⟨b, hb⟩ : ∃ b, H.ports i = .inl b := by
    have t := H.typed i
    cases h : H.ports i with
    | inl b => exact ⟨b, rfl⟩
    | inr b => rw [h] at t; cases t
  cases hc : O.vertexNumber (binaryStripPorts _ i) with
  | inr c => rw [hc] at side; cases side
  | inl c =>
    have port : (G.joinParallel H).ports i = .inl c := hc
    have degree := G.joinParallel_portDegree H i
    rw [port, ha, hb] at degree
    have marks : (G.joinParallel H).input.leftMarks c =
        G.input.leftMarks a ++ H.input.leftMarks b := by
      change G.parallelLeftRows H (O.vertexNumber.symm (.inl c)) = _
      rw [← hc, Equiv.symm_apply_apply]
      change G.stripLeftRows (.inl (finTwoEquiv i)) ++ H.stripLeftRows (.inl (finTwoEquiv i)) = _
      have hG : G.stripVertex (.inl (finTwoEquiv i)) = .inl a :=
        (G.stripVertex_port i).trans ha
      have hH : H.stripVertex (.inl (finTwoEquiv i)) = .inl b :=
        (H.stripVertex_port i).trans hb
      simp only [stripLeftRows, hG, hH, Sum.elim_inl]
    rw [portCurrent_fst_eq _ i c port, portCurrent_fst_eq G i a ha, portCurrent_fst_eq H i b hb,
      marks, List.map_append, List.sum_append]
    have degree' : (G.joinParallel H).input.graph.val.leftDegree c =
        G.input.graph.val.leftDegree a + H.input.graph.val.leftDegree b := degree
    rw [degree']
    push_cast
    ring

/-- The parallel powers of a gadget on two left terminals, with their currents. -/
theorem exists_tensor_power_with_leftCurrents (G : ResidueBoundaryGadget R (fun _ : Fin 2 => false))
    (k : ℕ) :
    ∃ H : ResidueBoundaryGadget R (fun _ : Fin 2 => false),
      (∀ i, (H.portCurrent i).1 = ((k + 1 : ℕ) : ZMod R.leftOrder) * (G.portCurrent i).1) ∧
      ∀ pins, H.tensor pins = G.tensor pins ^ (k + 1) := by
  induction k with
  | zero => exact ⟨G, fun _ => by simp, fun _ => (pow_one _).symm⟩
  | succ k ih =>
    obtain ⟨H, current, read⟩ := ih
    refine ⟨H.joinParallel G, fun i => ?_, fun pins => ?_⟩
    · rw [joinParallel_leftPortCurrent, current]
      push_cast
      ring
    · rw [joinParallel_tensor, read]
      exact (pow_succ (G.tensor pins) (k + 1)).symm

end ResidueBoundaryGadget

end Legs

section Radial

variable {I : Type} [Fintype I] [DecidableEq I]

private def legMaskIndicator (S : Finset I) (j : I) : ℂ :=
  if j ∈ S then 1 else 0

private theorem legMaskedRadial_eq_weightedKernel (H : Matrix I I ℂ) (S : Finset I) :
    maskedRadialMatrix H S = weightedHadamardKernel Hᵀ (legMaskIndicator S) := by
  ext x y
  rw [weightedHadamardKernel_apply]
  simp only [maskedRadialMatrix, Matrix.transpose_apply, legMaskIndicator, ite_mul, one_mul,
    zero_mul]
  have sumOn : (∑ j : S, H x j.val * star (H y j.val)) = ∑ j ∈ S, H x j * star (H y j) :=
    Finset.sum_attach S (fun j => H x j * star (H y j))
  rw [sumOn, ← Finset.sum_filter]
  simp

theorem maskedRadial_diagonal_eq_card (H : Matrix I I ℂ) (hadamard : H.IsHadamard)
    (S : Finset I) (x : I) : maskedRadialMatrix H S x x = (S.card : ℂ) := by
  simp only [maskedRadialMatrix,
    fun j : S => Unitary.mul_star_self_of_mem (hadamard.apply_mem x j.val),
    Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul, mul_one]

theorem maskedRadial_squaredRow_eq (H : Matrix I I ℂ) (hadamard : H.IsHadamard)
    (S : Finset I) (x : I) :
    (∑ y, ‖maskedRadialMatrix H S x y‖ ^ 2) = (Fintype.card I : ℝ) * (S.card : ℝ) := by
  let A := maskedRadialMatrix H S
  have hermitian : Aᴴ = A := by
    change (maskedRadialMatrix H S)ᴴ = maskedRadialMatrix H S
    rw [legMaskedRadial_eq_weightedKernel, weightedHadamardKernel_conjTranspose]
    congr 1
    funext j
    by_cases active : j ∈ S <;> simp [legMaskIndicator, active]
  have mulRead : A * A = (Fintype.card I : ℂ) • A := by
    change maskedRadialMatrix H S * maskedRadialMatrix H S = _ • maskedRadialMatrix H S
    rw [legMaskedRadial_eq_weightedKernel, weightedHadamardKernel_mul _ hadamard.transpose]
    congr 2
    funext j
    by_cases active : j ∈ S <;> simp [legMaskIndicator, active]
  have diag : A x x = (S.card : ℂ) := maskedRadial_diagonal_eq_card H hadamard S x
  have energy : (∑ y, A x y * A y x) = (∑ y, (‖A x y‖ : ℂ) ^ 2) := by
    apply Finset.sum_congr rfl
    intro y _
    have mate : A y x = star (A x y) :=
      (congrArg (fun B : Matrix I I ℂ => B y x) hermitian).symm
    rw [mate]
    exact Complex.mul_conj' _
  have eq' : ((∑ y, ‖A x y‖ ^ 2 : ℝ) : ℂ) = (Fintype.card I : ℂ) * (S.card : ℂ) := by
    rw [Complex.ofReal_sum]
    simp only [Complex.ofReal_pow]
    rw [← energy]
    have h := congrArg (fun B : Matrix I I ℂ => B x x) mulRead
    simpa only [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, diag] using h
  exact_mod_cast eq'

/-- The nonzero radial entries have full mask mass, as soon as the entrywise powers of the
radial correlation at the positive multiples of one period lie on finitely many lines. -/
theorem maskedRadial_norm_of_multipleRays
    (H : Matrix I I ℂ) (hadamard : H.IsHadamard) (S : Finset I) (nonempty : S.Nonempty)
    (N : ℕ) (positive : 0 < N)
    (finite : (Set.range (fun n : ℕ => projectiveRay ℂ
      (fun p : I × I => maskedRadialMatrix H S p.1 p.2 ^ ((n + 1) * N)))).Finite)
    (x y : I) (live : maskedRadialMatrix H S x y ≠ 0) :
    ‖maskedRadialMatrix H S x y‖ = (S.card : ℝ) := by
  let f (p : I × I) := maskedRadialMatrix H S p.1 p.2
  let powers (n : ℕ) : I × I → ℂ := fun p => f p ^ ((n + 1) * N)
  have frame : (projectiveRay ℂ '' Set.range powers).Finite := by
    rw [← Set.range_comp']
    exact finite
  have diag : f (x, x) = (S.card : ℂ) := maskedRadial_diagonal_eq_card H hadamard S x
  have cardPos : 0 < (S.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr nonempty)
  have diagLive : f (x, x) ≠ 0 := fun zero =>
    (Nat.cast_ne_zero.mpr (Finset.card_pos.mpr nonempty).ne' : (S.card : ℂ) ≠ 0)
      (diag.symm.trans zero)
  obtain ⟨k, kpos, periodic⟩ := finite_power_tables_nonzero_entry_ratio_has_finite_order
    (Set.range powers) frame f id N positive powers (fun n => ⟨n, rfl⟩)
    (fun n p => by simp [powers]) (show f (x, y) ≠ 0 from live) diagLive
  have norm := Complex.norm_eq_one_of_pow_eq_one periodic kpos.ne'
  rw [norm_div, diag, Complex.norm_natCast] at norm
  exact (div_eq_iff cardPos.ne').mp norm |>.trans (one_mul _)

/-- The fourth moment of the radial correlation, from the powers at the multiples of one
period. -/
theorem maskedRadial_fourthMoment_of_multipleRays
    (H : Matrix I I ℂ) (hadamard : H.IsHadamard) (S : Finset I) (nonempty : S.Nonempty)
    (N : ℕ) (positive : 0 < N)
    (finite : (Set.range (fun n : ℕ => projectiveRay ℂ
      (fun p : I × I => maskedRadialMatrix H S p.1 p.2 ^ ((n + 1) * N)))).Finite) (x : I) :
    (∑ y, ‖maskedRadialMatrix H S x y‖ ^ 4) = (Fintype.card I : ℝ) * (S.card : ℝ) ^ 3 := by
  let f (p : I × I) := maskedRadialMatrix H S p.1 p.2
  have read (y : I) : ‖f (x, y)‖ ^ 4 = (S.card : ℝ) ^ 2 * ‖f (x, y)‖ ^ 2 := by
    by_cases live : f (x, y) ≠ 0
    · rw [show ‖f (x, y)‖ = (S.card : ℝ) from
        maskedRadial_norm_of_multipleRays H hadamard S nonempty N positive finite x y live,
        ← pow_add]
    · simp [not_not.mp live]
  change (∑ y, ‖f (x, y)‖ ^ 4) = _
  calc
    _ = ∑ y, (S.card : ℝ) ^ 2 * ‖f (x, y)‖ ^ 2 := Finset.sum_congr rfl (fun y _ => read y)
    _ = _ := by
      rw [← Finset.mul_sum]
      change (S.card : ℝ) ^ 2 * (∑ y, ‖maskedRadialMatrix H S x y‖ ^ 2) = _
      rw [maskedRadial_squaredRow_eq H hadamard]
      ring

/-- The row chart of the radial correlation, from the powers at the multiples of one
period. -/
theorem nonempty_maskedRadialRowChart_of_multipleRays (H : Matrix I I ℂ)
    (hadamard : H.IsHadamard) (S : Finset I) (nonempty : S.Nonempty) (N : ℕ) (positive : 0 < N)
    (finite : (Set.range (fun n : ℕ => projectiveRay ℂ
      (fun p : I × I => maskedRadialMatrix H S p.1 p.2 ^ ((n + 1) * N)))).Finite) :
    Nonempty (MaskedRadialRowChart H S) := by
  have value (a b : I) :
      weightedSupportPairing Hᵀ S (fun _ => 1) a b = maskedRadialMatrix H S a b := by
    simp only [weightedSupportPairing, Matrix.transpose_apply, Complex.ofReal_one, one_mul,
      maskedRadialMatrix]
  have cardPos : (0 : ℝ) < ∑ _ : S, (1 : ℝ) := by
    simpa using (Nat.cast_pos.mpr (Finset.card_pos.mpr nonempty) : (0 : ℝ) < S.card)
  have saturated (a b : I) (live : weightedSupportPairing Hᵀ S (fun _ => 1) a b ≠ 0) :
      ‖weightedSupportPairing Hᵀ S (fun _ => 1) a b‖ = ∑ _ : S, (1 : ℝ) := by
    rw [value] at live ⊢
    simpa using maskedRadial_norm_of_multipleRays H hadamard S nonempty N positive finite a b live
  obtain ⟨phase, index, unit, entry, _, size, off, chart⟩ :=
    weightedSupport_hadamardClass_of_saturatedPairings Hᵀ hadamard.transpose S
      (fun _ => 1) (fun _ => zero_lt_one) cardPos saturated
  exact ⟨⟨phase, index, unit, entry, size, off, chart.transpose⟩⟩

end Radial

end SymPlGH.TwoSorted

namespace SymPlGH.TwoSorted.MaskedAnnulusLayer

open SymPlGH Matrix SymPlGH.TwoSorted.ResidueBoundaryGadget
open SymPlGH.GHStatement (finiteOrderPhase_conjugate_eq_power)
open scoped Classical BigOperators Matrix

section Orbit

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P}

private def legOnLeft : (Fin 4 → Fin l) ↪ (Fin 4 → Fin l ⊕ Fin r) :=
  ⟨fun a => Sum.inl ∘ a, fun _ _ equal => funext fun i => Sum.inl_injective (congrFun equal i)⟩

private theorem legFitsLeft (z : Fin 4 → Fin l ⊕ Fin r) (fits : ∀ i, shoreSide (z i) = false) :
    ∃ a, legOnLeft a = z := by
  have existsLeft (i : Fin 4) : ∃ a, Sum.inl a = z i := by
    cases eq : z i with
    | inl a => exact ⟨a, rfl⟩
    | inr b =>
      have fit := fits i
      simp [eq, shoreSide] at fit
  exact ⟨fun i => Classical.choose (existsLeft i),
    funext fun i => Classical.choose_spec (existsLeft i)⟩

private def legLeftRead :
    ((Fin 4 → Fin l ⊕ Fin r) → P.field.K) →ₗ[P.field.K] ((Fin 4 → Fin l) → P.field.K) where
  toFun f := f ∘ legOnLeft
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

variable (mask : Fin P.rightFields.length) (common : R.rightOrder = R.leftOrder)
    (neutralMask : R.right_grade mask = 0)
variable (embed : P.field.K →+* ℂ) (torsion : ∀ x y, embed (P.block x y) ^ R.leftOrder = 1)
    (S : Finset (Fin r)) (maskRead : ∀ j, embed (P.rightFields.get mask j) = if j ∈ S then 1 else 0)

include torsion maskRead in
private theorem legEmbed_attach (H : ResidueBoundaryGadget R (fun _ : Fin 4 => false))
    (current : AlternatingCurrent H) :
    (embed ∘ legLeftRead (attach H mask common neutralMask current).tensor) =
      maskedAnnulusGram (Matrix.of fun a b => embed (P.block a b)) S *ᵥ
        (embed ∘ legLeftRead H.tensor) := by
  funext a
  change embed ((attach H mask common neutralMask current).tensor (legOnLeft a)) = _
  rw [attach_tensor]
  let term (z : Fin 4 → Fin l ⊕ Fin r) :=
    layerValue R.leftOrder (symmetricBlock P.block) (annulusSiteWeight (P.rightFields.get mask))
      (finSumFinEquiv ∘ legOnLeft a) (finSumFinEquiv ∘ z) * H.tensor z
  let included := (Finset.univ : Finset (Fin 4 → Fin l)).map (legOnLeft (r := r))
  have restrict : (∑ z ∈ included, term z) = ∑ z, term z := by
    apply Finset.sum_subset (Finset.subset_univ _)
    intro z _ off
    have wrong : ¬ ∀ i, shoreSide (z i) = false := by
      intro fits
      obtain ⟨b, rfl⟩ := legFitsLeft z fits
      exact off (Finset.mem_map.mpr ⟨b, Finset.mem_univ _, rfl⟩)
    have vanishes : H.tensor z = 0 := by
      rw [H.tensor_eq_weightedRead]
      exact ite_eq_right wrong
    simp only [term, vanishes, mul_zero]
  change embed (∑ z, term z) = _
  rw [← restrict, Finset.sum_map, map_sum]
  unfold Matrix.mulVec dotProduct
  apply Finset.sum_congr rfl
  intro b _
  unfold term
  rw [map_mul]
  exact congrArg (· * embed (H.tensor (legOnLeft b)))
    (embed_layerValue_eq_gram R.leftPositive embed P.block torsion _ S maskRead a b)

include torsion maskRead in
private theorem legEmbed_iterate (seed : ResidueBoundaryGadget R (fun _ : Fin 4 => false))
    (start : AlternatingCurrent seed) (n : ℕ) :
    embed ∘ legLeftRead (iterate mask common neutralMask seed start n).val.tensor =
      (maskedAnnulusGram (Matrix.of fun a b => embed (P.block a b)) S) ^ n *ᵥ
        (embed ∘ legLeftRead seed.tensor) := by
  induction n with
  | zero => rw [pow_zero, one_mulVec]; rfl
  | succ n ih =>
    rw [iterate, legEmbed_attach mask common neutralMask embed torsion S maskRead, ih, pow_succ',
      mulVec_mulVec]

/-- The currents of an alternating four-terminal gadget: `1, -1, 1, -1` modulo the left
order, written through the multiplicities of the radial edges. -/
def alternatingLegs (R : ResiduePalette P) : Fin 4 → ZMod R.leftOrder :=
  fun i => (copies R.leftOrder (.radial i true) : ZMod R.leftOrder)

include mask common neutralMask torsion maskRead in
/-- Finite type at the four alternating left legs bounds the projective orbit of the
annulus on any alternating seed. -/
theorem finite_annulusOrbit_atLegs (seed : ResidueBoundaryGadget R (fun _ : Fin 4 => false))
    (start : AlternatingCurrent seed) (finite : FiniteTypeAtLeftLegs R (alternatingLegs R)) :
    (Set.range (fun n : ℕ => projectiveRay ℂ
      ((maskedAnnulusGram (Matrix.of fun a b => embed (P.block a b)) S) ^ n *ᵥ
        (fun a => embed (seed.tensor (fun i => .inl (a i))))))).Finite := by
  let f (n : ℕ) := legLeftRead (iterate mask common neutralMask seed start n).val.tensor
  have rays := finite_linearRead_rays_atLegs
    (fun n => (iterate mask common neutralMask seed start n).val)
    (fun n i => (iterate mask common neutralMask seed start n).property i) legLeftRead finite
  have mapped := finite_projectiveRays_coefficientMap embed (Set.range f) rays
  apply mapped.subset
  rintro _ ⟨n, rfl⟩
  exact ⟨embed ∘ f n, ⟨f n, Set.mem_range_self n, rfl⟩,
    congrArg (projectiveRay ℂ)
      (legEmbed_iterate mask common neutralMask embed torsion S maskRead seed start n)⟩

end Orbit

section RadialGadget

variable {q : ℕ} {Q : Presentation q q} {T : ResiduePalette Q}

private def legPairRead :
    ((Fin 2 → Fin q ⊕ Fin q) → Q.field.K) →ₗ[Q.field.K] (Fin q × Fin q → Q.field.K) where
  toFun f p := f (fun i => Sum.inl ((![p.1, p.2] : Fin 2 → Fin q) i))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The entrywise powers of the radial path at the multiples of the left order lie on two
terminals of current zero; finite type at two legs `L_0` bounds their lines. -/
theorem finite_radialMultipleRays_atLegs (embed : Q.field.K →+* ℂ)
    (torsion : ∀ x y, embed (Q.block x y) ^ T.leftOrder = 1)
    (mask : Fin Q.rightFields.length) (common : T.rightOrder = T.leftOrder)
    (neutralMask : T.right_grade mask = 0)
    (S : Finset (Fin q)) (maskRead : ∀ j, embed (Q.rightFields.get mask j) = if j ∈ S then 1 else 0)
    (finite : FiniteTypeAtLeftLegs T (fun _ : Fin 2 => 0)) :
    (Set.range (fun n : ℕ => projectiveRay ℂ
      (fun p : Fin q × Fin q => maskedRadialMatrix (Matrix.of fun a b => embed (Q.block a b)) S
        p.1 p.2 ^ ((n + 1) * T.leftOrder)))).Finite := by
  let N := T.leftOrder
  let G := radialPath (R := T) mask common neutralMask
  have exponent (n : ℕ) : ((n + 1) * N - 1) + 1 = (n + 1) * N :=
    Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr (Nat.mul_pos n.succ_pos T.leftPositive).ne')
  let powers (n : ℕ) := Classical.choose (G.exists_tensor_power_with_leftCurrents ((n + 1) * N - 1))
  have spec (n : ℕ) := Classical.choose_spec (G.exists_tensor_power_with_leftCurrents ((n + 1) * N - 1))
  have onLegs (n : ℕ) (i : Fin 2) : ((powers n).portCurrent i).1 = 0 := by
    rw [(spec n).1 i, exponent n]
    push_cast
    simp [N, ZMod.natCast_self]
  let f (n : ℕ) := legPairRead (powers n).tensor
  have rays := finite_linearRead_rays_atLegs powers onLegs legPairRead finite
  have mapped := finite_projectiveRays_coefficientMap embed (Set.range f) rays
  apply mapped.subset
  rintro _ ⟨n, rfl⟩
  refine ⟨embed ∘ f n, ⟨f n, Set.mem_range_self n, rfl⟩, congrArg (projectiveRay ℂ) ?_⟩
  funext p
  change embed ((powers n).tensor (fun i => Sum.inl ((![p.1, p.2] : Fin 2 → Fin q) i))) = _
  rw [(spec n).2, exponent n, map_pow]
  congr 1
  exact embed_radialPath embed torsion mask common neutralMask S maskRead p.1 p.2

end RadialGadget

end SymPlGH.TwoSorted.MaskedAnnulusLayer

namespace SymPlGH.TwoSorted

open SymPlGH Matrix SymPlGH.TwoSorted.ResidueBoundaryGadget
open scoped Classical BigOperators Matrix

section Transport

variable {l r : ℕ} {P : Presentation l r}

private theorem legRaised_law {A : Type*} (grade : A → ℕ) (marks : List A) {order N : ℕ}
    (divides : order ∣ N) (small : ∀ a, grade a < order) (degree : ℕ)
    (law : (marks.map grade).sum % N = degree % N) :
    (marks.map grade).sum % order = degree % order := by
  have h := gradeLaw_of_dvd grade marks divides degree law
  have same : (fun a => grade a % order) = grade := funext fun a => Nat.mod_eq_of_lt (small a)
  rwa [same] at h

theorem castHom_sub_natCast {m N : ℕ} (h : m ∣ N) (a b : ℕ) :
    ZMod.castHom h (ZMod m) ((a : ZMod N) - (b : ZMod N)) = (a : ZMod m) - (b : ZMod m) := by
  simp only [map_sub, map_natCast]

/-- A gadget legal at the raised palette is legal at the original one, with its left currents
reduced modulo the original left order. -/
theorem leftLegRays_raised_subset (R : ResiduePalette P) (N : ℕ) (positive : 0 < N)
    (leftDivides : R.leftOrder ∣ N) (rightDivides : R.rightOrder ∣ N) {n : ℕ}
    (c : Fin n → ZMod N) :
    leftLegRays (R.raised N positive leftDivides rightDivides) c ⊆
      leftLegRays R (fun i => ZMod.castHom leftDivides (ZMod R.leftOrder) (c i)) := by
  rintro ray ⟨G, current, live, rfl⟩
  let G' : ResidueBoundaryGadget R (fun _ : Fin n => false) :=
    ⟨G.input, G.ports, G.typed, G.ordered,
      ⟨fun v off => legRaised_law R.left_grade _ leftDivides R.leftGrade_lt _ (G.legal.1 v off),
       fun v off => legRaised_law R.right_grade _ rightDivides R.rightGrade_lt _ (G.legal.2 v off)⟩⟩
  refine ⟨G', fun i => ?_, live, rfl⟩
  obtain ⟨v, hv⟩ : ∃ v, G.ports i = .inl v := by
    have t := G.typed i
    cases h : G.ports i with
    | inl v => exact ⟨v, rfl⟩
    | inr v => rw [h] at t; cases t
  show _ = ZMod.castHom leftDivides (ZMod R.leftOrder) (c i)
  rw [← current i, portCurrent_fst_eq G' i v hv, portCurrent_fst_eq G i v hv]
  exact (castHom_sub_natCast leftDivides _ _).symm

/-- Substituting the placed fields keeps the left currents of the terminals. -/
theorem PlacedUnaryPalette.leftLegRays_subset_original {R : ResiduePalette P}
    (A : PlacedUnaryPalette R) {n : ℕ} (c : Fin n → ZMod R.leftOrder) :
    leftLegRays (P := A.presentation) A.residuePalette c ⊆ leftLegRays (P := P) R c := by
  rintro _ ⟨H, current, live, rfl⟩
  have table : (PlacedUnaryPalette.OpenInput.assemble A H).tensor =
      PlacedUnaryPalette.OpenInput.totalScale A H • PlacedUnaryPalette.OpenInput.hostTensor A H :=
    funext (PlacedUnaryPalette.OpenInput.assemble_tensor A H)
  have live' : (PlacedUnaryPalette.OpenInput.assemble A H).tensor ≠ 0 := by
    rw [table]
    exact smul_ne_zero (PlacedUnaryPalette.OpenInput.totalScale_ne_zero A H)
      (show PlacedUnaryPalette.OpenInput.hostTensor A H ≠ 0 from live)
  have same := (congrArg (projectiveRay P.field.K) table).trans
    (projectiveRay_smul_nonzero P.field.K _ (PlacedUnaryPalette.OpenInput.totalScale_ne_zero A H)
      (PlacedUnaryPalette.OpenInput.hostTensor A H))
  refine ⟨PlacedUnaryPalette.OpenInput.assemble A H, fun i => ?_, live', same⟩
  obtain ⟨v, hv⟩ : ∃ v, H.ports i = .inl v := by
    have t := H.typed i
    cases h : H.ports i with
    | inl v => exact ⟨v, rfl⟩
    | inr v => rw [h] at t; cases t
  exact (PlacedUnaryPalette.OpenInput.assemble_leftPortCurrent A H hv).trans (current i)

end Transport

section Placed

variable {q : ℕ} {P : Presentation q q} {R : ResiduePalette P}

open SymPlGH.TwoSorted.MaskedAnnulusLayer
open SymPlGH.TwoSorted.PlacedUnaryPalette (singletonNeutralRight singletonNeutralRightLabel)

/-- The alternating currents of the raised palette, read at the original left order, are
`1, -1, 1, -1`. -/
theorem castHom_alternatingLegs (R : ResiduePalette P) (N : ℕ) (positive : 0 < N)
    (leftDivides : R.leftOrder ∣ N) (rightDivides : R.rightOrder ∣ N) (i : Fin 4) :
    ZMod.castHom leftDivides (ZMod R.leftOrder)
        (alternatingLegs (R.raised N positive leftDivides rightDivides) i) =
      (![1, -1, 1, -1] : Fin 4 → ZMod R.leftOrder) i := by
  have zero : ((N : ℕ) : ZMod R.leftOrder) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr leftDivides
  have one : 1 ≤ N := positive
  change ZMod.castHom leftDivides (ZMod R.leftOrder)
    ((copies N (.radial i true) : ℕ) : ZMod N) = _
  rw [map_natCast]
  fin_cases i <;>
    simp [copies, MaskedAnnulusLayer.conjugated, Nat.cast_sub one, zero,
      show ¬ Even (3 : ℕ) by decide]

set_option backward.isDefEq.respectTransparency false in
/-- **Theorem 15.9 (classes of a realisable indicator)**, at its printed legs. Let `S` be a
nonempty set of columns whose indicator is a placed right field of grade zero, and let the
instance have finite type at two left legs of current zero and at four left legs of the
currents `1, -1, 1, -1`. Then `S` cuts the matrix into fine classes of rows and coarse
classes of columns (the class numbering), and the matrix has the double Hadamard form on
them. -/
theorem nonempty_doubleHadamard_of_placedMask_atLegs (embed : P.field.K →+* ℂ)
    (N : ℕ) (positive : 0 < N) (leftDivides : R.leftOrder ∣ N) (rightDivides : R.rightOrder ∣ N)
    (torsion : ∀ x y, embed (P.block x y) ^ N = 1)
    (hadamard : (Matrix.of fun a b => embed (P.block a b)).IsHadamard)
    (table : Fin q → P.field.K) (placed : PlacedUnaryField R true 0 (table ∘ rightUnaryIndex))
    (S : Finset (Fin q)) (live : S.Nonempty)
    (maskRead : ∀ j, embed (table j) = if j ∈ S then 1 else 0)
    (finiteTwo : FiniteTypeAtLeftLegs R (fun _ : Fin 2 => 0))
    (finiteFour : FiniteTypeAtLeftLegs R ![1, -1, 1, -1]) :
    ∃ C : MaskedHadamardClassNumbering (Matrix.of fun a b => embed (P.block a b)) S,
      Nonempty (MaskedDoubleHadamardForm C) := by
  let A := singletonNeutralRight table placed
  let label := singletonNeutralRightLabel table placed
  let B := A.residuePalette.raised N positive leftDivides rightDivides
  let H := Matrix.of fun a b => embed (P.block a b)
  have two : FiniteTypeAtLeftLegs B (fun _ : Fin 2 => 0) := by
    apply Set.Finite.subset finiteTwo
    refine ((leftLegRays_raised_subset A.residuePalette N positive leftDivides rightDivides _).trans
      (A.leftLegRays_subset_original _)).trans ?_
    intro ray h
    simpa only [map_zero] using h
  have four : FiniteTypeAtLeftLegs B (alternatingLegs B) := by
    apply Set.Finite.subset finiteFour
    refine ((leftLegRays_raised_subset A.residuePalette N positive leftDivides rightDivides _).trans
      (A.leftLegRays_subset_original _)).trans ?_
    have legs : (fun i => ZMod.castHom leftDivides (ZMod R.leftOrder) (alternatingLegs B i)) =
        (![1, -1, 1, -1] : Fin 4 → ZMod R.leftOrder) :=
      funext (castHom_alternatingLegs A.residuePalette N positive leftDivides rightDivides)
    intro ray h
    exact legs ▸ h
  have radial := finite_radialMultipleRays_atLegs (T := B) embed torsion label rfl rfl S maskRead two
  have orbit := finite_annulusOrbit_atLegs (R := B) label rfl rfl embed torsion S maskRead
    (seed rfl) (seed_alternatingCurrent rfl) four
  simp_rw [embed_seed (R := B) embed torsion rfl] at orbit
  have moment := maskedRadial_fourthMoment_of_multipleRays H hadamard S live N positive radial
  have stationarity : maskedAnnulusGram H S *ᵥ alternatingFourStar H =
      ((q : ℂ) ^ 5 * (S.card : ℂ) ^ 3) • alternatingFourStar H := by
    obtain ⟨j, active⟩ := live
    simpa only [Fintype.card_fin] using maskedAnnulus_mulStar_of_fourthMoment
      H hadamard S ⟨j, active⟩ moment orbit
  have support := balancedClassSupport_of_stationarity H hadamard S live
    (by rw [Fintype.card_fin]; exact stationarity)
  obtain ⟨row⟩ := nonempty_maskedRadialRowChart_of_multipleRays H hadamard S live N positive radial
  obtain ⟨numbering⟩ := nonempty_maskedHadamardClassNumbering hadamard live row support
  exact ⟨numbering, nonempty_maskedDoubleHadamardForm numbering hadamard⟩

end Placed

end SymPlGH.TwoSorted
