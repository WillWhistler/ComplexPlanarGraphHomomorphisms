module

public import SymPlGH.Paper.Section21IsingFamiliesComplexClosure
public import SymPlGH.Paper.CSPFieldChange

/-!
# Lemmas 21.5, 21.6 and 21.7 as printed

Under the hypothesis on an Ising product (a signature set on `𝔽₂ᵉ` whose planar `#CSP` is not
`#P`-hard, the closure of whose binary gadget values contains an Ising product with algebraic
couplings in `(0, 1)`), `𝒴` is the component through the all-ones matrix of the closure.

* `gadgetClosure_map`: the closure of the binary gadget values, and so `𝒴`, is unchanged when
  the atoms are read over a larger exact field.
* `theorem_21_isingFamilies_algebraic`: Theorem 21.8 for an Ising product with algebraic
  couplings, by presenting the atoms over an exact field that contains the couplings.

* `IsingFamilies.classify_positive_mixedPoint_full`: Lemma 21.5 (symmetric positive points).
* `IsingFamilies.exists_ties_for_expIsingClosure_full`: Lemma 21.6 (ties), with the groups of
  bits defined as in the paper from the set `𝒞_ℝ` of the vectors `β` with `exp(c + ∑ⱼ βⱼ δⱼ)`
  in `𝒴`.
* `IsingFamilies.all_log_symmetric_of_tied_disagreementPart_full`: Lemma 21.7 (no skew part).
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Paper.IsingFamilies

open SymPlGH.IsingProbes SymPlGH.TwoSorted
open PlanarHom.Boolean (Cube)
open SymPlGH SymPlGH.Structure.Frame
open SymPlGH.Hardness.Sorted.Cycles
open SymPlGH.Paper.Standalone.CSPHard
open scoped Classical Matrix BigOperators

variable {e : ℕ}

/-- The bit vector `0`. -/
def cubeZero : Cube e := fun _ => false

/-- The unit bit vector of the coordinate `j`. -/
def cubeUnit (j : Fin e) : Cube e := Function.update cubeZero j true

/-- The Ising product `c ∏ⱼ ηⱼ^{δⱼ}` in the given bits, `δⱼ(s, u) = [sⱼ ≠ uⱼ]`. -/
def isingProductMatrix (c : ℝ) (η : Fin e → ℝ) : Matrix (Cube e) (Cube e) ℂ :=
  Matrix.of fun x y => (c : ℂ) * ∏ j, if x j = y j then (1 : ℂ) else (η j : ℂ)

/-- A matrix whose entries are positive real numbers. -/
def IsPositiveMatrix (A : Matrix (Cube e) (Cube e) ℂ) : Prop :=
  ∀ x y, ∃ t : ℝ, 0 < t ∧ A x y = t

/-- The matrix `exp(c + ∑ⱼ βⱼ δⱼ)`, the exponential taken entrywise. -/
def expIsingMatrix (c : ℝ) (β : Fin e → ℝ) : Matrix (Cube e) (Cube e) ℂ :=
  Matrix.of fun x y => (Real.exp (c + ∑ j, if x j = y j then 0 else β j) : ℂ)

/-- The set `𝒞_ℝ` of the vectors `β` that occur in a symmetric logarithm `c + ∑ⱼ βⱼ δⱼ` of a
positive point of `𝒴`. -/
def tieVectors (Y : Set (Matrix (Cube e) (Cube e) ℂ)) : Set (Fin e → ℝ) :=
  {β | ∃ c : ℝ, expIsingMatrix c β ∈ Y}

/-- Two bits are tied if `βᵢ = βⱼ` for all `β ∈ 𝒞_ℝ`; the classes are the groups. -/
def BitsTied (Y : Set (Matrix (Cube e) (Cube e) ℂ)) (i j : Fin e) : Prop :=
  ∀ β ∈ tieVectors Y, β i = β j

theorem prod_cubeZero_cubeUnit {M : Type*} [CommMonoid M] (j : Fin e) (f : Fin e → M) :
    ∏ k, (if cubeZero k = cubeUnit j k then 1 else f k) = f j := by
  rw [Finset.prod_eq_single j]
  · simp [cubeUnit, cubeZero]
  · intro k _ hk
    simp [cubeUnit, cubeZero, Function.update_of_ne hk]
  · simp

theorem isingProductMatrix_zero_zero (c : ℝ) (η : Fin e → ℝ) :
    isingProductMatrix c η cubeZero cubeZero = c := by
  simp [isingProductMatrix]

theorem isingProductMatrix_zero_unit (c : ℝ) (η : Fin e → ℝ) (j : Fin e) :
    isingProductMatrix c η cubeZero (cubeUnit j) = c * η j := by
  simp only [isingProductMatrix, Matrix.of_apply]
  rw [prod_cubeZero_cubeUnit j (fun k => (η k : ℂ))]

theorem isingProductMatrix_transpose (c : ℝ) (η : Fin e → ℝ) :
    (isingProductMatrix c η)ᵀ = isingProductMatrix c η := by
  ext x y
  simp only [Matrix.transpose_apply, isingProductMatrix, Matrix.of_apply]
  congr 1
  exact Finset.prod_congr rfl fun j _ => by simp only [eq_comm]

theorem isingProductMatrix_positive {c : ℝ} (hc : 0 < c) {η : Fin e → ℝ} (hη : ∀ j, 0 < η j) :
    IsPositiveMatrix (isingProductMatrix c η) := by
  intro x y
  refine ⟨c * ∏ j, if x j = y j then 1 else η j, mul_pos hc (Finset.prod_pos fun j _ => ?_), ?_⟩
  · split_ifs
    · exact one_pos
    · exact hη j
  · simp only [isingProductMatrix, Matrix.of_apply, Complex.ofReal_mul, Complex.ofReal_prod]
    congr 1
    exact Finset.prod_congr rfl fun j _ => by split_ifs <;> simp

theorem expIsingMatrix_eq (c : ℝ) (β : Fin e → ℝ) :
    expIsingMatrix c β = isingProductMatrix (Real.exp c) (fun j => Real.exp (β j)) := by
  ext x y
  simp only [expIsingMatrix, isingProductMatrix, Matrix.of_apply, Real.exp_add, Real.exp_sum,
    Complex.ofReal_mul, Complex.ofReal_prod]
  congr 1
  exact Finset.prod_congr rfl fun j _ => by split_ifs <;> simp

section Tied

variable {m : ℕ} {grp : Fin e → Fin m}

theorem tiedIsingFamily_formula {Z : Matrix (Cube e) (Cube e) ℂ} (hZ : Z ∈ tiedIsingFamily grp)
    (live : Z cubeZero cubeZero ≠ 0) :
    ∃ η : Fin m → ℂ, ∀ x y, Z x y = Z cubeZero cubeZero * ∏ j, if x j = y j then 1 else η (grp j) := by
  obtain ⟨c, α, β, hZ⟩ := hZ
  have h00 : Z cubeZero cubeZero = c * ∏ j, (α (grp j) + β (grp j)) := by
    rw [hZ]
    simp
  have ne : ∀ j, α (grp j) + β (grp j) ≠ 0 := by
    intro j hj
    apply live
    rw [h00, Finset.prod_eq_zero (Finset.mem_univ j) hj, mul_zero]
  refine ⟨fun g => β g / (α g + β g), fun x y => ?_⟩
  rw [hZ x y, h00, mul_assoc, ← Finset.prod_mul_distrib]
  congr 1
  refine Finset.prod_congr rfl fun j _ => ?_
  split_ifs
  · ring
  · field_simp [ne j]
    ring

theorem mem_tiedIsingFamily_of_const (onto : Function.Surjective grp) (c : ℝ) (η : Fin e → ℝ)
    (const : ∀ i j, grp i = grp j → η i = η j) : isingProductMatrix c η ∈ tiedIsingFamily grp := by
  let ηg : Fin m → ℂ := fun g => (η (Function.surjInv onto g) : ℂ)
  have read : ∀ j, (η j : ℂ) = ηg (grp j) := fun j => by
    simp only [ηg]
    rw [const _ _ (Function.surjInv_eq onto (grp j)).symm]
  refine ⟨c, fun g => 1 - ηg g, ηg, fun x y => ?_⟩
  simp only [isingProductMatrix, Matrix.of_apply]
  congr 1
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [read j]
  split_ifs <;> ring

theorem positive_form {Z : Matrix (Cube e) (Cube e) ℂ} (hZ : Z ∈ tiedIsingFamily grp)
    (pos : IsPositiveMatrix Z) :
    ∃ c : ℝ, 0 < c ∧ ∃ η : Fin e → ℝ, (∀ j, 0 < η j) ∧ (∀ i j, grp i = grp j → η i = η j) ∧
      Z = isingProductMatrix c η := by
  choose t ht read using pos
  have live : Z cubeZero cubeZero ≠ 0 := by
    rw [read]
    exact Complex.ofReal_ne_zero.mpr (ht _ _).ne'
  obtain ⟨η, hη⟩ := tiedIsingFamily_formula hZ live
  let ηr : Fin e → ℝ := fun j => t cubeZero (cubeUnit j) / t cubeZero cubeZero
  have t0 : (t cubeZero cubeZero : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ht _ _).ne'
  have ηread : ∀ j, η (grp j) = (ηr j : ℂ) := by
    intro j
    have h := hη cubeZero (cubeUnit j)
    rw [prod_cubeZero_cubeUnit j (fun k => η (grp k)), read, read] at h
    simp only [ηr, Complex.ofReal_div]
    rw [h]
    field_simp
  refine ⟨t cubeZero cubeZero, ht _ _, ηr, fun j => div_pos (ht _ _) (ht _ _),
    fun i j same => Complex.ofReal_injective (by rw [← ηread, ← ηread, same]), ?_⟩
  ext x y
  rw [hη x y, read cubeZero cubeZero]
  simp only [isingProductMatrix, Matrix.of_apply]
  congr 1
  exact Finset.prod_congr rfl fun j _ => by rw [ηread j]

theorem isingProductMatrix_injective {c c' : ℝ} (hc : 0 < c) {η η' : Fin e → ℝ}
    (h : isingProductMatrix c η = isingProductMatrix c' η') : η = η' := by
  have h0 := congrFun (congrFun h cubeZero) cubeZero
  rw [isingProductMatrix_zero_zero, isingProductMatrix_zero_zero] at h0
  funext j
  have hj := congrFun (congrFun h cubeZero) (cubeUnit j)
  rw [isingProductMatrix_zero_unit, isingProductMatrix_zero_unit, ← h0] at hj
  have hc0 : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc.ne'
  exact Complex.ofReal_injective (mul_left_cancel₀ hc0 hj)

theorem bitsTied_iff (onto : Function.Surjective grp) (i j : Fin e) :
    BitsTied (tiedIsingFamily grp) i j ↔ grp i = grp j := by
  constructor
  · intro tied
    by_contra ne
    let β : Fin e → ℝ := fun k => if grp k = grp i then 1 else 0
    have mem : β ∈ tieVectors (tiedIsingFamily grp) := by
      refine ⟨0, ?_⟩
      rw [expIsingMatrix_eq]
      apply mem_tiedIsingFamily_of_const onto
      intro a b same
      simp only [β, same]
    have := tied β mem
    simp [β, Ne.symm ne] at this
  · intro same β ⟨c, hc⟩
    rw [expIsingMatrix_eq] at hc
    obtain ⟨c', -, η, -, const, eq⟩ :=
      positive_form hc (isingProductMatrix_positive (Real.exp_pos c) fun j => Real.exp_pos _)
    have := isingProductMatrix_injective (Real.exp_pos c) eq
    have hij := const i j same
    rw [← this] at hij
    exact Real.exp_injective hij

end Tied

section FieldChange

open SymPlGH.Hardness.Sorted.Cycles.NoMirror

/-- The gadgets with scalars from a smaller field are gadgets with scalars from a larger one. -/
theorem genPal_mono {S S' : Subfield ℂ} (le : S ≤ S') {pal : ℕ → Set (SymPlGH.Hardness.Sorted.Cycles.Tensor e)} {n : ℕ}
    {f : SymPlGH.Hardness.Sorted.Cycles.Tensor e} (h : NoMirror.GenPal S pal n f) : NoMirror.GenPal S' pal n f := by
  induction h with
  | atom hf => exact .atom hf
  | equality => exact .equality
  | congr _ hfg ih => exact .congr ih hfg
  | smul c hc _ ih => exact .smul c (le hc) ih
  | juxt _ _ ih₁ ih₂ => exact .juxt ih₁ ih₂
  | contract _ ih => exact .contract ih
  | rotate _ ih => exact .rotate ih

/-- A gadget with scalars from any field is a complex multiple of a gadget with scalars from a
given field, on the tuples of its arity. -/
theorem genPal_scalar {S S' : Subfield ℂ} {pal : ℕ → Set (SymPlGH.Hardness.Sorted.Cycles.Tensor e)} {n : ℕ} {f : SymPlGH.Hardness.Sorted.Cycles.Tensor e}
    (h : NoMirror.GenPal S' pal n f) :
    ∃ (c : ℂ) (g : SymPlGH.Hardness.Sorted.Cycles.Tensor e), NoMirror.GenPal S pal n g ∧
      ∀ l : List (Cube e), l.length = n → f l = c * g l := by
  induction h with
  | atom hf => exact ⟨1, _, .atom hf, fun l _ => (one_mul _).symm⟩
  | equality => exact ⟨1, _, .equality, fun l _ => (one_mul _).symm⟩
  | congr _ hfg ih =>
    obtain ⟨c, g, hg, hfc⟩ := ih
    exact ⟨c, g, hg, fun l hl => (hfg l hl).symm.trans (hfc l hl)⟩
  | smul c₀ _ _ ih =>
    obtain ⟨c, g, hg, hfc⟩ := ih
    exact ⟨c₀ * c, g, hg, fun l hl => by dsimp only; rw [hfc l hl, mul_assoc]⟩
  | @juxt m k _ _ _ _ ih₁ ih₂ =>
    obtain ⟨c₁, g₁, hg₁, h₁⟩ := ih₁
    obtain ⟨c₂, g₂, hg₂, h₂⟩ := ih₂
    refine ⟨c₁ * c₂, _, .juxt hg₁ hg₂, fun l hl => ?_⟩
    dsimp only
    rw [h₁ _ (by simp [hl]), h₂ _ (by simp [hl])]
    ring
  | @contract m k _ _ ih =>
    obtain ⟨c, g, hg, hfc⟩ := ih
    refine ⟨c, _, .contract hg, fun l hl => ?_⟩
    dsimp only
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun z _ => hfc _ ?_
    simp only [List.length_append, List.length_take, List.length_cons, List.length_drop, hl]
    omega
  | rotate _ ih =>
    obtain ⟨c, g, hg, hfc⟩ := ih
    exact ⟨c, _, .rotate hg, fun l hl => by dsimp only; exact hfc _ (by simp [hl])⟩

/-- The scaled binary gadget values do not depend on the field of scalars, between two fields. -/
theorem scaledGadgetMatrices_eq {F F' : PlanarCounting.Statement.ExactFieldPresentation}
    (le : coeffField F ≤ coeffField F') (pal : ℕ → Set (SymPlGH.Hardness.Sorted.Cycles.Tensor e)) :
    scaledGadgetMatrices F' pal = scaledGadgetMatrices F pal := by
  ext Z
  constructor
  · rintro ⟨s, f, hf, hZ⟩
    obtain ⟨c, g, hg, hfg⟩ := genPal_scalar (S := coeffField F) hf
    exact ⟨s * c, g, hg, fun x y => by rw [hZ, hfg [x, y] rfl, mul_assoc]⟩
  · rintro ⟨s, f, hf, hZ⟩
    exact ⟨s, f, genPal_mono le hf, hZ⟩

/-- The complex embedding of the larger field extends that of the smaller one. -/
theorem complexEmbedding_fieldEmbed {F L : PlanarCounting.Statement.ExactFieldPresentation}
    (embed : F.K →ₐ[ℚ] L.K) (same : ∀ x, L.intoQbar (embed x) = F.intoQbar x) (x : F.K) :
    L.complexEmbedding (embed x) = F.complexEmbedding x := by
  simp only [PlanarCounting.Statement.ExactFieldPresentation.complexEmbedding, RingHom.comp_apply,
    same]

theorem coeffField_le_of_embed {F L : PlanarCounting.Statement.ExactFieldPresentation}
    (embed : F.K →ₐ[ℚ] L.K) (same : ∀ x, L.intoQbar (embed x) = F.intoQbar x) :
    coeffField F ≤ coeffField L := by
  rintro _ ⟨x, rfl⟩
  exact ⟨embed x, complexEmbedding_fieldEmbed embed same x⟩

/-- The atoms read over the larger field are the same complex tensors. -/
theorem atomTensors_map {F L : PlanarCounting.Statement.ExactFieldPresentation}
    (embed : F.K →ₐ[ℚ] L.K) (same : ∀ x, L.intoQbar (embed x) = F.intoQbar x) {d : ℕ}
    (cube : Fin d ≃ Cube e) (atoms : List (SymPlGH.Statement.Signature F.K d)) :
    atomTensors L cube (atoms.map (SymPlGH.Statement.Signature.map embed.toRingHom)) =
      atomTensors F cube atoms := by
  have tensor : ∀ σ : SymPlGH.Statement.Signature F.K d,
      signatureTensor L.complexEmbedding cube (σ.map embed.toRingHom) =
        signatureTensor F.complexEmbedding cube σ := fun σ => by
    funext l
    unfold signatureTensor
    split_ifs with h₁ h₂ h₂
    · exact complexEmbedding_fieldEmbed embed same _
    · exact (h₂ h₁).elim
    · exact (h₁ h₂).elim
    · rfl
  funext n
  ext f
  simp only [atomTensors, List.mem_map, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨_, ⟨σ, hσ, rfl⟩, ar, rfl⟩
    exact ⟨σ, hσ, ar, tensor σ⟩
  · rintro ⟨σ, hσ, ar, rfl⟩
    exact ⟨_, ⟨σ, hσ, rfl⟩, ar, (tensor σ).symm⟩

/-- **The closure of the binary gadget values is unchanged** when the atoms are read over a
larger exact field. -/
theorem gadgetClosure_map {F L : PlanarCounting.Statement.ExactFieldPresentation}
    (embed : F.K →ₐ[ℚ] L.K) (same : ∀ x, L.intoQbar (embed x) = F.intoQbar x) {d : ℕ}
    (cube : Fin d ≃ Cube e) (atoms : List (SymPlGH.Statement.Signature F.K d)) :
    gadgetClosure L (atomTensors L cube (atoms.map (SymPlGH.Statement.Signature.map embed.toRingHom))) =
      gadgetClosure F (atomTensors F cube atoms) := by
  rw [atomTensors_map embed same]
  unfold gadgetClosure
  rw [scaledGadgetMatrices_eq (coeffField_le_of_embed embed same)]

theorem matrixAllOnesComponent_congr {C C' : Set (CubeMatrix e ℂ)} (h : C = C')
    (h₁ : (frameOnes : CubeMatrix e ℂ) ∈ C) (h₂ : (frameOnes : CubeMatrix e ℂ) ∈ C') :
    matrixAllOnesComponent C h₁ = matrixAllOnesComponent C' h₂ := by
  subst h
  rfl

/-- **Theorem 21.8** (Ising families on `𝔽₂ᵉ`), for the complex closure and an Ising product with
algebraic couplings. Let `atoms` be a signature set on `𝔽₂ᵉ` over an exact field whose planar
`#CSP` is not `#P`-hard, and let the closure of its binary gadget values contain the Ising
product `∏ⱼ κⱼ^[xⱼ ≠ yⱼ]` with algebraic numbers `0 < κⱼ < 1`. Then there are groups of the bits
such that `𝒴` is the tied Ising family of the groups; every member of the closure with nonzero
trace lies in `𝒴`; every member of `𝒴` is symmetric; and the couplings are equal on each
group. -/
theorem theorem_21_isingFamilies_algebraic (F : PlanarCounting.Statement.ExactFieldPresentation)
    {d : ℕ} (cube : Fin d ≃ Cube e) (atoms : List (SymPlGH.Statement.Signature F.K d))
    (notHard : ¬ SymPlGH.Statement.IsTuringHard (cspPresentation F atoms))
    (κ : Fin e → ℝ) (strict : ∀ j, 0 < κ j ∧ κ j < 1) (alg : ∀ j, IsAlgebraic ℚ (κ j))
    (member : (Matrix.of fun x y : Cube e => ∏ j, if x j = y j then (1 : ℂ) else (κ j : ℂ)) ∈
      gadgetClosure F (atomTensors F cube atoms)) :
    ∃ (m : ℕ) (grp : Fin e → Fin m), Function.Surjective grp ∧
      matrixAllOnesComponent (gadgetClosure F (atomTensors F cube atoms)) gadgetClosure_ones =
        tiedIsingFamily grp ∧
      (∀ Z ∈ gadgetClosure F (atomTensors F cube atoms), Z.trace ≠ 0 →
        Z ∈ matrixAllOnesComponent (gadgetClosure F (atomTensors F cube atoms)) gadgetClosure_ones) ∧
      (∀ Z ∈ matrixAllOnesComponent (gadgetClosure F (atomTensors F cube atoms)) gadgetClosure_ones,
        Zᵀ = Z) ∧
      (∀ i j, grp i = grp j → κ i = κ j) := by
  have algC : ∀ j, IsAlgebraic ℚ ((κ j : ℝ) : ℂ) := fun j => by
    simpa using (alg j).algebraMap (A := ℂ)
  obtain ⟨L, embed, same, lift⟩ :=
    SymPlGH.Paper.FieldChange.exists_extension_with_values F (fun j => ((κ j : ℝ) : ℂ)) algC
  let atoms' := atoms.map (SymPlGH.Statement.Signature.map embed.toRingHom)
  have hcl := gadgetClosure_map embed same cube atoms
  have notHard' : ¬ SymPlGH.Statement.IsTuringHard (cspPresentation L atoms') := fun hard =>
    notHard (SymPlGH.Paper.FieldChange.isTuringHard_cspPresentation_of_map F L embed atoms hard)
  have exact' : ∀ j, ((κ j : ℝ) : ℂ) ∈ coeffField L := fun j =>
    let ⟨y, hy⟩ := lift j
    ⟨y, hy⟩
  have comp := matrixAllOnesComponent_congr hcl (gadgetClosure_ones (F := L)) gadgetClosure_ones
  obtain ⟨m, grp, onto, eq, absorb, symm, ties⟩ :=
    theorem_21_isingFamilies_complex_core L cube atoms' notHard' κ strict exact' (hcl ▸ member)
  rw [comp] at eq absorb symm
  rw [hcl] at absorb
  exact ⟨m, grp, onto, eq, absorb, symm, ties⟩

end FieldChange

/-- The consequences of Theorem 21.8 used below: `𝒴` is a tied Ising family, for groups given by
a surjection, and its members are symmetric. -/
theorem component_eq_tiedIsingFamily (F : PlanarCounting.Statement.ExactFieldPresentation)
    {d : ℕ} (cube : Fin d ≃ Cube e) (atoms : List (SymPlGH.Statement.Signature F.K d))
    (notHard : ¬ SymPlGH.Statement.IsTuringHard (cspPresentation F atoms))
    (κ : Fin e → ℝ) (strict : ∀ j, 0 < κ j ∧ κ j < 1)
    (alg : ∀ j, IsAlgebraic ℚ (κ j))
    (member : (Matrix.of fun x y : Cube e => ∏ j, if x j = y j then (1 : ℂ) else (κ j : ℂ)) ∈
      gadgetClosure F (atomTensors F cube atoms)) :
    ∃ (m : ℕ) (grp : Fin e → Fin m), Function.Surjective grp ∧
      matrixAllOnesComponent (gadgetClosure F (atomTensors F cube atoms)) gadgetClosure_ones =
        tiedIsingFamily grp := by
  obtain ⟨m, grp, onto, eq, -⟩ :=
    theorem_21_isingFamilies_algebraic F cube atoms notHard κ strict alg member
  exact ⟨m, grp, onto, eq⟩

/-- **Lemma 21.5 (symmetric positive points)**, as printed. Under the hypothesis on an Ising
product (a signature set on `𝔽₂ᵉ` over an exact field whose planar `#CSP` is not `#P`-hard, the
closure of whose binary gadget values contains the Ising product `∏ⱼ κⱼ^{δⱼ}` with algebraic
`0 < κⱼ < 1`), a symmetric positive algebraic point `A` of `𝒴` is an Ising product in the given
bits: `A = c ∏ⱼ ηⱼ^{δⱼ}` with positive `c` and `ηⱼ`. -/
theorem classify_positive_mixedPoint_full (F : PlanarCounting.Statement.ExactFieldPresentation)
    {d : ℕ} (cube : Fin d ≃ Cube e) (atoms : List (SymPlGH.Statement.Signature F.K d))
    (notHard : ¬ SymPlGH.Statement.IsTuringHard (cspPresentation F atoms))
    (κ : Fin e → ℝ) (strict : ∀ j, 0 < κ j ∧ κ j < 1)
    (alg : ∀ j, IsAlgebraic ℚ (κ j))
    (member : (Matrix.of fun x y : Cube e => ∏ j, if x j = y j then (1 : ℂ) else (κ j : ℂ)) ∈
      gadgetClosure F (atomTensors F cube atoms)) :
    ∀ A ∈ matrixAllOnesComponent (gadgetClosure F (atomTensors F cube atoms)) gadgetClosure_ones,
      Aᵀ = A → IsPositiveMatrix A → (∀ x y, IsAlgebraic ℚ (A x y)) →
      ∃ c : ℝ, 0 < c ∧ ∃ η : Fin e → ℝ, (∀ j, 0 < η j) ∧ A = isingProductMatrix c η := by
  intro A hA _ pos _
  obtain ⟨m, grp, _, eq⟩ := component_eq_tiedIsingFamily F cube atoms notHard κ strict alg member
  rw [eq] at hA
  obtain ⟨c, hc, η, hη, -, rfl⟩ := positive_form hA pos
  exact ⟨c, hc, η, hη, rfl⟩

/-- **Lemma 21.6 (ties)**, as printed. Under the hypothesis on an Ising product, the symmetric
positive real points of `𝒴` are the matrices `c ∏ⱼ ηⱼ^{δⱼ}` with `c > 0` and positive numbers
`ηⱼ` that are equal on each group (two bits are tied, `BitsTied`, if `βᵢ = βⱼ` for all `β` in the
set `𝒞_ℝ` of the vectors occurring in the symmetric logarithms `c + ∑ⱼ βⱼ δⱼ` of positive points
of `𝒴`); in particular `∏ⱼ (1/2)^{δⱼ} ∈ 𝒴`. Moreover `𝒞_ℝ` is the set of all vectors that are
constant on each group. -/
theorem exists_ties_for_expIsingClosure_full (F : PlanarCounting.Statement.ExactFieldPresentation)
    {d : ℕ} (cube : Fin d ≃ Cube e) (atoms : List (SymPlGH.Statement.Signature F.K d))
    (notHard : ¬ SymPlGH.Statement.IsTuringHard (cspPresentation F atoms))
    (κ : Fin e → ℝ) (strict : ∀ j, 0 < κ j ∧ κ j < 1)
    (alg : ∀ j, IsAlgebraic ℚ (κ j))
    (member : (Matrix.of fun x y : Cube e => ∏ j, if x j = y j then (1 : ℂ) else (κ j : ℂ)) ∈
      gadgetClosure F (atomTensors F cube atoms)) :
    let Y := matrixAllOnesComponent (gadgetClosure F (atomTensors F cube atoms)) gadgetClosure_ones
    (∀ A : Matrix (Cube e) (Cube e) ℂ, (A ∈ Y ∧ Aᵀ = A ∧ IsPositiveMatrix A) ↔
      ∃ c : ℝ, 0 < c ∧ ∃ η : Fin e → ℝ, (∀ j, 0 < η j) ∧ (∀ i j, BitsTied Y i j → η i = η j) ∧
        A = isingProductMatrix c η) ∧
    isingProductMatrix 1 (fun _ => 1 / 2) ∈ Y ∧
    tieVectors Y = {β | ∀ i j, BitsTied Y i j → β i = β j} := by
  intro Y
  obtain ⟨m, grp, onto, eq⟩ := component_eq_tiedIsingFamily F cube atoms notHard κ strict alg member
  have hY : Y = tiedIsingFamily grp := eq
  have tied : ∀ i j, BitsTied Y i j ↔ grp i = grp j := fun i j => by
    rw [hY]
    exact bitsTied_iff onto i j
  refine ⟨fun A => ⟨fun ⟨hA, _, pos⟩ => ?_, fun ⟨c, hc, η, hη, const, hA⟩ => ?_⟩, ?_, ?_⟩
  · rw [hY] at hA
    obtain ⟨c, hc, η, hη, const, rfl⟩ := positive_form hA pos
    exact ⟨c, hc, η, hη, fun i j t => const i j ((tied i j).mp t), rfl⟩
  · subst hA
    refine ⟨?_, isingProductMatrix_transpose c η, isingProductMatrix_positive hc hη⟩
    rw [hY]
    exact mem_tiedIsingFamily_of_const onto c η fun i j same => const i j ((tied i j).mpr same)
  · rw [hY]
    exact mem_tiedIsingFamily_of_const onto 1 _ fun _ _ _ => rfl
  · ext β
    refine ⟨fun hβ i j t => t β hβ, fun const => ⟨0, ?_⟩⟩
    rw [hY, expIsingMatrix_eq]
    apply mem_tiedIsingFamily_of_const onto
    intro i j same
    rw [const i j ((tied i j).mpr same)]

/-- **Lemma 21.7 (no skew part)**, as printed. Under the hypothesis on an Ising product, every
positive point of `𝒴` is symmetric. -/
theorem all_log_symmetric_of_tied_disagreementPart_full
    (F : PlanarCounting.Statement.ExactFieldPresentation)
    {d : ℕ} (cube : Fin d ≃ Cube e) (atoms : List (SymPlGH.Statement.Signature F.K d))
    (notHard : ¬ SymPlGH.Statement.IsTuringHard (cspPresentation F atoms))
    (κ : Fin e → ℝ) (strict : ∀ j, 0 < κ j ∧ κ j < 1)
    (alg : ∀ j, IsAlgebraic ℚ (κ j))
    (member : (Matrix.of fun x y : Cube e => ∏ j, if x j = y j then (1 : ℂ) else (κ j : ℂ)) ∈
      gadgetClosure F (atomTensors F cube atoms)) :
    ∀ A ∈ matrixAllOnesComponent (gadgetClosure F (atomTensors F cube atoms)) gadgetClosure_ones,
      IsPositiveMatrix A → Aᵀ = A := by
  intro A hA _
  obtain ⟨m, grp, onto, eq, -, symm, -⟩ :=
    theorem_21_isingFamilies_algebraic F cube atoms notHard κ strict alg member
  exact symm A hA

end SymPlGH.Paper.IsingFamilies
