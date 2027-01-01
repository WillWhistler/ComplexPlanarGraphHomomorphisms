module

public import SymPlGH.Evaluation.Odd.Selection.TrivialParity

/-!
# The graded blocks of the vacuum read in two charts (Lemma 15.17)

Lemma 15.17 (the graded-simple blocks `B_i` of the vacuum `B = C_0` all have one dimension `d_B`, which counts
vectors in the algebra; the same vacuum read at two places).

* `MatchingCutAlgebra.centralPart e`: the part `e C_0` of the vacuum cut by `e`, the elements `x` of `C_0` with
  `e x = x`; for a graded block unit `p_a` it is the graded block `B_a`.
* `CentralBlocks.sum_mul_p`, `CentralBlocks.eq_p_of_le`: the coefficient of a block unit in a combination of the
  block units; a nonzero idempotent combination below a block unit is that block unit.
* `SuperCutAlgebra.evenCentral_map_iff`, `SuperCutAlgebra.exists_superBlock_map`: **a parity-preserving
  multiplicative linear isomorphism of the vacua of two graded matching cuts carries every graded block unit to a
  graded block unit**, and the graded block onto the graded block; `SuperCutAlgebra.finrank_superBlock_map`: the two
  graded blocks have one dimension.
* `MatchingCutAlgebra.centralPart_blockUnit`, `finrank_centralPart_blockUnit`: a block `p_b C_0` is the image of
  `M_(d_b)`, of dimension `d_b²`; `finrank_superBlock_trivial`: at the trivial parity every graded block has dimension
  `d²`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Selection

open Matrix

namespace MatchingCutAlgebra

variable (A : MatchingCutAlgebra)

/-- **The part `e C_0` of the vacuum** cut by `e`: the elements `x` of `C_0` with `e x = x`. For a graded block unit
it is the graded block. -/
def centralPart (e : Matrix A.ι A.ι ℂ) : Submodule ℂ (Matrix A.ι A.ι ℂ) where
  carrier := {x | x ∈ A.part 0 ∧ e * x = x}
  add_mem' hx hy := ⟨(A.part 0).add_mem hx.1 hy.1, by rw [Matrix.mul_add, hx.2, hy.2]⟩
  zero_mem' := ⟨(A.part 0).zero_mem, Matrix.mul_zero e⟩
  smul_mem' t _ hx := ⟨(A.part 0).smul_mem t hx.1, by rw [Matrix.mul_smul, hx.2]⟩

/-- Membership in the central part cut by `e`. -/
theorem mem_centralPart {e x : Matrix A.ι A.ι ℂ} : x ∈ A.centralPart e ↔ x ∈ A.part 0 ∧ e * x = x := Iff.rfl

end MatchingCutAlgebra

namespace CentralBlocks

variable {A : MatchingCutAlgebra} (Z : CentralBlocks A)

/-- The coefficient of a block unit in a combination of the block units. -/
theorem sum_mul_p (t : Fin Z.r → ℂ) (a : Fin Z.r) : (∑ l, t l • Z.p l) * Z.p a = t a • Z.p a := by
  rw [Finset.sum_mul, Finset.sum_eq_single a]
  · rw [Matrix.smul_mul, Z.idem]
  · intro l _ hl
    rw [Matrix.smul_mul, Z.orth hl, smul_zero]
  · simp

/-- A coefficient of an idempotent combination of the block units is `0` or `1`. -/
theorem coeff_eq_one {t : Fin Z.r → ℂ} (idem : (∑ l, t l • Z.p l) * (∑ l, t l • Z.p l) = ∑ l, t l • Z.p l)
    {a : Fin Z.r} (ha : t a ≠ 0) : t a = 1 := by
  have h := congrArg (fun x => x * Z.p a) idem
  rw [Matrix.mul_assoc, Z.sum_mul_p, Matrix.mul_smul, Z.sum_mul_p, smul_smul] at h
  have h' : (t a * t a - t a) • Z.p a = 0 := by rw [sub_smul, h, sub_self]
  have hsq := (smul_eq_zero.mp h').resolve_right (Z.ne_zero a)
  exact mul_left_cancel₀ ha ((sub_eq_zero.mp hsq).trans (mul_one (t a)).symm)

/-- **A nonzero idempotent of the span of the block units below a block unit is that block unit.** -/
theorem eq_p_of_le {e : Matrix A.ι A.ι ℂ} (he : e ∈ Z.S) (idem : e * e = e) (ne : e ≠ 0) {a : Fin Z.r}
    (hle : e * Z.p a = e) : e = Z.p a := by
  obtain ⟨t, rfl⟩ := Z.span e he
  rw [Z.sum_mul_p] at hle
  have hta : t a ≠ 0 := fun h0 => ne (by rw [← hle, h0, zero_smul])
  rw [← hle, Z.coeff_eq_one idem hta, one_smul]

end CentralBlocks

namespace SuperCutAlgebra

variable {A B : SuperCutAlgebra} (φ : Matrix A.ι A.ι ℂ →ₗ[ℂ] Matrix B.ι B.ι ℂ)
  (hinj : ∀ x ∈ A.part 0, φ x = 0 → x = 0) (hrange : ∀ y, y ∈ B.part 0 ↔ ∃ x ∈ A.part 0, φ x = y)
  (hmul : ∀ x ∈ A.part 0, ∀ y ∈ A.part 0, φ (x * y) = φ x * φ y)
  (hγ : ∀ x ∈ A.part 0, φ (A.γ * x * A.γ) = B.γ * φ x * B.γ)

include hinj in
/-- The transport map `φ` is injective on elements of grade zero. -/
theorem map_eq_of {x y : Matrix A.ι A.ι ℂ} (hx : x ∈ A.part 0) (hy : y ∈ A.part 0) (h : φ x = φ y) : x = y :=
  sub_eq_zero.mp (hinj _ ((A.part 0).sub_mem hx hy) (by rw [map_sub, h, sub_self]))

include hinj hrange hmul hγ in
/-- **The reading of an element of the vacuum is even central exactly when the element is.** -/
theorem evenCentral_map_iff {x : Matrix A.ι A.ι ℂ} (hx : x ∈ A.part 0) :
    B.EvenCentral (φ x) ↔ A.EvenCentral x := by
  constructor
  · rintro ⟨⟨-, hc⟩, hg⟩
    refine ⟨⟨hx, fun c hc' => map_eq_of φ hinj (by simpa using A.mul_mem hx hc')
      (by simpa using A.mul_mem hc' hx) ?_⟩, ?_⟩
    · rw [hmul x hx c hc', hmul c hc' x hx]
      exact hc _ ((hrange _).mpr ⟨c, hc', rfl⟩)
    · exact map_eq_of φ hinj (A.part_γ hx) hx (by rw [hγ x hx, hg])
  · rintro ⟨⟨-, hc⟩, hg⟩
    refine ⟨⟨(hrange _).mpr ⟨x, hx, rfl⟩, fun c hc' => ?_⟩, ?_⟩
    · obtain ⟨y, hy, rfl⟩ := (hrange c).mp hc'
      rw [← hmul x hx y hy, ← hmul y hy x hx, hc y hy]
    · rw [← hγ x hx, hg]

include hinj hrange hmul hγ in
/-- **A parity-preserving multiplicative linear isomorphism of the vacua carries every graded block unit to a graded
block unit, and the graded block onto the graded block** (Lemma 15.17). -/
theorem exists_superBlock_map (a : Fin A.superBlocks.r) :
    ∃ b : Fin B.superBlocks.r, φ (A.superBlocks.p a) = B.superBlocks.p b ∧
      (A.centralPart (A.superBlocks.p a)).map φ = B.centralPart (B.superBlocks.p b) := by
  have hpa : A.superBlocks.p a ∈ A.part 0 := (A.superBlocks.central a).1
  have hc : B.EvenCentral (φ (A.superBlocks.p a)) :=
    (evenCentral_map_iff φ hinj hrange hmul hγ hpa).mpr (A.superBlocks.p_mem a)
  have hidem : φ (A.superBlocks.p a) * φ (A.superBlocks.p a) = φ (A.superBlocks.p a) := by
    rw [← hmul _ hpa _ hpa, A.superBlocks.idem]
  have hne : φ (A.superBlocks.p a) ≠ 0 := fun h => A.superBlocks.ne_zero a (hinj _ hpa h)
  obtain ⟨t, ht⟩ := B.superBlocks.span _ hc
  obtain ⟨b, hb⟩ : ∃ b, t b ≠ 0 := by
    by_contra hno
    push Not at hno
    exact hne (by rw [ht]; exact Finset.sum_eq_zero fun l _ => by rw [hno l, zero_smul])
  have htb : φ (A.superBlocks.p a) * B.superBlocks.p b = B.superBlocks.p b := by
    rw [ht] at hidem ⊢
    rw [B.superBlocks.sum_mul_p, B.superBlocks.coeff_eq_one hidem hb, one_smul]
  have hpb : B.superBlocks.p b ∈ B.part 0 := (B.superBlocks.central b).1
  obtain ⟨e, he, hφe⟩ := (hrange _).mp hpb
  have heC : A.EvenCentral e := (evenCentral_map_iff φ hinj hrange hmul hγ he).mp (hφe ▸ B.superBlocks.p_mem b)
  have heidem : e * e = e := map_eq_of φ hinj (by simpa using A.mul_mem he he) he
    (by rw [hmul e he e he, hφe, B.superBlocks.idem])
  have hene : e ≠ 0 := fun h => B.superBlocks.ne_zero b (by rw [← hφe, h, map_zero])
  have hle : e * A.superBlocks.p a = e := map_eq_of φ hinj (by simpa using A.mul_mem he hpa) he (by
    rw [hmul e he _ hpa, hφe, (B.superBlocks.central b).2 _ ((hrange _).mpr ⟨_, hpa, rfl⟩), htb])
  have hmap : φ (A.superBlocks.p a) = B.superBlocks.p b := by
    rw [← A.superBlocks.eq_p_of_le heC heidem hene hle, hφe]
  refine ⟨b, hmap, ?_⟩
  ext y
  rw [Submodule.mem_map, MatchingCutAlgebra.mem_centralPart]
  constructor
  · rintro ⟨x, ⟨hx, hpx⟩, rfl⟩
    exact ⟨(hrange _).mpr ⟨x, hx, rfl⟩, by rw [← hmap, ← hmul _ hpa _ hx, hpx]⟩
  · rintro ⟨hy, hpy⟩
    obtain ⟨x, hx, rfl⟩ := (hrange y).mp hy
    refine ⟨x, ⟨hx, map_eq_of φ hinj (by simpa using A.mul_mem hpa hx) hx ?_⟩, rfl⟩
    rw [hmul _ hpa _ hx, hmap, hpy]

include hinj hrange hmul hγ in
/-- **The graded blocks of the vacuum have the same dimensions in the two charts** (Lemma 15.17). -/
theorem finrank_superBlock_map (a : Fin A.superBlocks.r) :
    ∃ b : Fin B.superBlocks.r, Module.finrank ℂ (A.centralPart (A.superBlocks.p a)) =
      Module.finrank ℂ (B.centralPart (B.superBlocks.p b)) := by
  obtain ⟨b, -, hb⟩ := exists_superBlock_map φ hinj hrange hmul hγ a
  refine ⟨b, ?_⟩
  rw [← hb]
  let ψ := φ.comp (A.centralPart (A.superBlocks.p a)).subtype
  have hψ : Function.Injective ψ := fun x y h => Subtype.ext (map_eq_of φ hinj x.2.1 y.2.1 h)
  have e : (A.centralPart (A.superBlocks.p a)).map φ = LinearMap.range ψ := by
    rw [LinearMap.range_comp, Submodule.range_subtype]
  rw [e, LinearMap.finrank_range_of_inj hψ]

end SuperCutAlgebra

namespace MatchingCutAlgebra

variable (A : MatchingCutAlgebra)

/-- **A block `p_b C_0` of the vacuum is the image of the matrix block `M_(d_b)`.** -/
theorem centralPart_blockUnit (b : Fin A.vacuumChart.r) :
    A.centralPart (A.blockUnit b) = LinearMap.range (A.blockMap b) := by
  ext x
  rw [mem_centralPart, LinearMap.mem_range, ← A.mem_block_iff]
  constructor
  · rintro ⟨hx, h⟩
    exact ⟨hx, by rw [h, ← (A.blockUnit_central b).2 x hx, h]⟩
  · rintro ⟨hx, h⟩
    refine ⟨hx, ?_⟩
    conv_rhs => rw [← h]
    rw [(A.blockUnit_central b).2 x hx, mul_assoc, A.blockUnit_idem]

/-- **A block of the vacuum has dimension `d_b²`** (Lemma 15.17: `d_B = dim B_i`). -/
theorem finrank_centralPart_blockUnit (b : Fin A.vacuumChart.r) :
    Module.finrank ℂ (A.centralPart (A.blockUnit b)) = A.vacuumChart.d b ^ 2 := by
  rw [centralPart_blockUnit, LinearMap.finrank_range_of_inj (A.blockMap_injective b), Module.finrank_matrix,
    Module.finrank_self, Fintype.card_fin, mul_one, sq]

/-- **At the trivial parity every graded block has dimension `d²`**, `d` the common size of the blocks. -/
theorem finrank_superBlock_trivial (hfac : A.Factor) (a : Fin (A.trivialParity hfac).superBlocks.r)
    (b : Fin A.vacuumChart.r) :
    Module.finrank ℂ (A.centralPart ((A.trivialParity hfac).superBlocks.p a)) = A.vacuumChart.d b ^ 2 := by
  obtain ⟨b', hb'⟩ := superBlock_eq_blockUnit hfac a
  rw [hb', finrank_centralPart_blockUnit, A.blockDim_eq hfac b' b]

end MatchingCutAlgebra

end SymPlGH.Evaluation.Odd.Selection
