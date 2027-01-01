module

public import SymPlGH.Decision.ReplicaDatum.MixedTwoPort
public import SymPlGH.Decision.ReplicaDatum.Statement

/-!
# The mixed replica of a cyclic datum

Section 42, the replica of a cyclic datum: the period `h`, the residues and both core indices are kept at the
replica `D'`, with `H_λ = ⊗_i σ_{λ_i}(H)`, `U_λ = q^{-d/2} H_λ`, `f_λ = R_λ(f)`. Each factor of `H_λ` has
entries in `μ_h` and satisfies the image of `HH^* = qI`, so `H_λ` is complex Hadamard of order `q^d` with the
same entry exponent bound, and the normalization requires no action on `√q`. A product field is nonzero
exactly when its original is, as seen on constant tuples, so the same branch applies.

The input tables of the replica are the digit powers on the roots: digit `i` of the block, of the fields and of the
gauges is the `λ_i`-th power of the original entry, read in a field `F` through digit maps `ψ`; on roots of unity and
zero this is the twist `σ_{λ_i}`. The cyclic presentation keeps the entry period, the tag period `h`, the residues and
both core indices, with the positive root `(√q)^d`.

* `FramedCyclicPresentation.replicaThroughBy`: the cyclic presentation of the mixed replica, normalized in a field `L`
  containing `F` (through `embed`) and the field of the normalization of `C` (through `ext`); its normalized edge is
  `q^{-d/2} ⊗_i σ_{λ_i}H` (`replicaThroughBy_normalizedEntry`), unitary by `unitary_pow_of_unitary`.
* `rootDigits`, `mixedReplicaAtRoots`: the mixed replica in the extension of the field of the normalization with a
  conjugation and the square roots `√n`, `n ≤ q ^ d` (Theorem 14.1); `mixedReplicaAtRoots_conjugationRoots`.
* `isEvenDatum_replicaBy`: the mixed replica of an even datum is even.
* `FramedCyclicPresentation.rootsAt`: the block of a cyclic datum is in `μ_h` and its fields in `μ_h ∪ {0}`.
* `hasFiniteRawType_of_replicaBy`: finite raw type passes to every cyclic presentation of the mixed replica, for digit
  exponents coprime to `h`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.TwoSorted

open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Decision.ReplicaDatum SymPlGH.Decision.Arithmetic
open scoped BigOperators

namespace FramedCyclicPresentation

variable {q : ℕ} {P : Presentation q q} {R : ResiduePalette P} {D : FramedProductData P R} {period : ℕ}

/-- **The block of a cyclic datum is in `μ_h` and its fields in `μ_h ∪ {0}`**, `h` the tag period. -/
theorem rootsAt (C : FramedCyclicPresentation D period) : RootsAt D.presentation C.tagPeriod where
  pos := C.tag_period_positive
  block x y := by
    obtain ⟨k, hk⟩ := C.entryDivides
    rw [hk, pow_mul, C.entryPeriodic, one_pow]
  left := C.leftRoots
  right := C.rightRoots

/-- The gauged block of a cyclic datum is in `μ` of the entry period. -/
theorem gaugedBlock_pow (C : FramedCyclicPresentation D period) (a b : Fin q) : D.gaugedBlock a b ^ period = 1 :=
  C.entryPeriodic a b

/-- The normalized unitary of a cyclic datum: `(√q)⁻¹` times the complex reading of the gauged block. -/
theorem unitary_read (C : FramedCyclicPresentation D period) :
    (show Matrix (Fin q) (Fin q) ℂ from fun x y =>
      (Real.sqrt q : ℂ)⁻¹ * P.field.complexEmbedding (D.gaugedBlock x y)) ∈
      _root_.unitary (Matrix (Fin q) (Fin q) ℂ) := by
  convert C.unitary using 1
  funext x y
  change _ = C.field.complexEmbedding (C.root⁻¹ * C.embed (D.presentation.block x y))
  rw [map_mul, map_inv₀, C.readRoot, complexEmbedding_of_intoQbar C.embed C.preserve]
  rfl

/-- **The normalized entries of the mixed replica** (Section 42, `U_λ = q^{-d/2} H_λ`): read in `ℂ`, the
normalized block entry is the product over the digits of `(√q)⁻¹` times the `λ_i`-th power of the complex reading
of the gauged block of the datum. -/
theorem normalized_replicaBy_read (C : FramedCyclicPresentation D period) {d : ℕ} (lam : Fin d → ℕ)
    {F : ExactFieldPresentation} (ψ : Fin d → P.field.K →*₀ F.K) (L : ExactFieldPresentation)
    (embed : F.K →ₐ[ℚ] L.K) (ext : C.field.K →ₐ[ℚ] L.K)
    (read : ∀ i z, L.complexEmbedding (embed (ψ i z)) = P.field.complexEmbedding z ^ lam i)
    (preserveC : ∀ x, L.intoQbar (ext x) = C.field.intoQbar x) (x y : Fin (q ^ d)) :
    L.complexEmbedding ((ext C.root ^ d)⁻¹ * embed ((D.replicaBy ψ).presentation.block x y)) =
      ∏ i, (Real.sqrt q : ℂ)⁻¹ *
        P.field.complexEmbedding (D.gaugedBlock (digits q d x i) (digits q d y i)) ^ lam i := by
  rw [D.replicaBy_presentation_block_apply ψ x y, map_mul, map_inv₀, map_pow, map_prod, map_prod,
    complexEmbedding_of_intoQbar ext preserveC, C.readRoot,
    Finset.prod_congr rfl fun i _ => read i _, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, inv_pow]

/-- **The mixed replica of a cyclic datum** (Section 42, the replica of a cyclic datum): the mixed replica
frame `D.replicaBy ψ` with the same entry period and the same tag period `h`, normalized in a field `L` that contains
the field of the replica through `embed` and the field of the normalization of `C` through `ext`, with the root
`(ext √q) ^ d`. The digit maps read as the `λ_i`-th powers, `λ_i` coprime to `h`. -/
def replicaThroughBy (C : FramedCyclicPresentation D period) {d : ℕ} (lam : Fin d → ℕ)
    (hcop : ∀ i, (lam i).Coprime C.tagPeriod) {F : ExactFieldPresentation} (ψ : Fin d → P.field.K →*₀ F.K)
    (L : ExactFieldPresentation) (embed : F.K →ₐ[ℚ] L.K) (ext : C.field.K →ₐ[ℚ] L.K)
    (read : ∀ i z, L.complexEmbedding (embed (ψ i z)) = P.field.complexEmbedding z ^ lam i)
    (preserveF : ∀ x, L.intoQbar (embed x) = F.intoQbar x)
    (preserveC : ∀ x, L.intoQbar (ext x) = C.field.intoQbar x) :
    FramedCyclicPresentation (D.replicaBy ψ) period where
  entryPositive := C.entryPositive
  entryPeriodic x y := by
    rw [D.replicaBy_presentation_block_apply ψ x y]
    change (∏ i, ψ i (D.gaugedBlock (digits q d x i) (digits q d y i))) ^ period = (1 : F.K)
    rw [← Finset.prod_pow]
    exact Finset.prod_eq_one fun i _ => by rw [← map_pow, C.gaugedBlock_pow, map_one]
  tagPeriod := C.tagPeriod
  two_le := C.two_le
  even := C.even
  entryDivides := C.entryDivides
  leftDivides := C.leftDivides
  rightDivides := C.rightDivides
  leftRoots mark x := by
    rw [(D.replicaByLeftOrigin_spec ψ mark).2]
    exact repTableBy_rootOrZero ψ (fun z => C.leftRoots _ z) x
  rightRoots mark y := by
    rw [(D.replicaByRightOrigin_spec ψ mark).2]
    exact repTableBy_rootOrZero ψ (fun z => C.rightRoots _ z) y
  field := L
  embed := embed
  preserve := preserveF
  root := ext C.root ^ d
  rootNonzero := pow_ne_zero _ ((map_ne_zero ext).mpr C.rootNonzero)
  readRoot := by
    rw [map_pow, complexEmbedding_of_intoQbar ext preserveC, C.readRoot, sqrt_natCast_pow, Complex.ofReal_pow]
  unitary := by
    have hcop' : ∀ i, (lam i).Coprime period := fun i => Nat.Coprime.coprime_dvd_right C.entryDivides (hcop i)
    have h := repMatrixBy_mem_unitary (q := q) (d := d)
      (U := fun i x y => (Real.sqrt q : ℂ)⁻¹ * P.field.complexEmbedding (D.gaugedBlock x y) ^ lam i)
      fun i => unitary_pow_of_unitary C.entryPositive (hcop' i)
        (fun x y => by rw [← map_pow, C.gaugedBlock_pow, map_one]) C.unitary_read
    convert h using 1
    funext x y
    exact C.normalized_replicaBy_read lam ψ L embed ext read preserveC x y

section Through

variable (C : FramedCyclicPresentation D period) {d : ℕ} (lam : Fin d → ℕ)
  (hcop : ∀ i, (lam i).Coprime C.tagPeriod) {F : ExactFieldPresentation} (ψ : Fin d → P.field.K →*₀ F.K)
  (L : ExactFieldPresentation) (embed : F.K →ₐ[ℚ] L.K) (ext : C.field.K →ₐ[ℚ] L.K)
  (read : ∀ i z, L.complexEmbedding (embed (ψ i z)) = P.field.complexEmbedding z ^ lam i)
  (preserveF : ∀ x, L.intoQbar (embed x) = F.intoQbar x)
  (preserveC : ∀ x, L.intoQbar (ext x) = C.field.intoQbar x)

/-- The mixed replica of a cyclic datum keeps its tag period. -/
@[simp] theorem replicaThroughBy_tagPeriod :
    (C.replicaThroughBy lam hcop ψ L embed ext read preserveF preserveC).tagPeriod = C.tagPeriod := rfl

/-- **The normalized edge of the mixed replica is `q^{-d/2} ⊗_i σ_{λ_i}H`** (Section 42): every entry of the
normalized block of the replica, read in `ℂ`, is the product over the digits of `(√q)⁻¹` times the `λ_i`-th power of
the complex reading of the block of the datum. -/
theorem replicaThroughBy_normalizedEntry (x y : Fin (q ^ d)) :
    L.complexEmbedding
        ((((D.replicaBy ψ).presentation.coefficientExtend
          (C.replicaThroughBy lam hcop ψ L embed ext read preserveF preserveC).embed.toRingHom).edgeScaled
          (C.replicaThroughBy lam hcop ψ L embed ext read preserveF preserveC).root⁻¹).block x y) =
      ∏ i, (Real.sqrt q : ℂ)⁻¹ *
        P.field.complexEmbedding (D.gaugedBlock (digits q d x i) (digits q d y i)) ^ lam i :=
  C.normalized_replicaBy_read lam ψ L embed ext read preserveC x y

end Through

/-- **The digit maps at roots**: digit `i` reads `z ↦ (rootCoefficients z)^{λ_i}`. -/
def rootDigits (C : FramedCyclicPresentation D period) {d : ℕ} (lam : Fin d → ℕ) (hpos : ∀ i, lam i ≠ 0) :
    Fin d → P.field.K →*₀ (C.rootField d).K :=
  fun i => (powMonoidWithZeroHom (hpos i)).comp (C.rootCoefficients d : P.field.K →*₀ (C.rootField d).K)

/-- The root digit `i` is the root coefficient to the power `λ_i`. -/
theorem rootDigits_apply (C : FramedCyclicPresentation D period) {d : ℕ} (lam : Fin d → ℕ) (hpos : ∀ i, lam i ≠ 0)
    (i : Fin d) (z : P.field.K) : C.rootDigits lam hpos i z = C.rootCoefficients d z ^ lam i := rfl

/-- The digit maps at roots read as the powers of the complex reading. -/
theorem rootDigits_read (C : FramedCyclicPresentation D period) {d : ℕ} (lam : Fin d → ℕ) (hpos : ∀ i, lam i ≠ 0)
    (i : Fin d) (z : P.field.K) :
    (C.rootField d).complexEmbedding (C.rootDigits lam hpos i z) = P.field.complexEmbedding z ^ lam i := by
  rw [rootDigits_apply, map_pow, C.rootCoefficients_complexEmbedding d z]

/-- **The mixed replica at roots** (Sections 41, 42 and 14): the mixed replica frame read in
`rootField`, which has a conjugation and the square roots `√n`, `n ≤ q ^ d`, normalized in the same field. -/
def mixedReplicaAtRoots (C : FramedCyclicPresentation D period) {d : ℕ} (lam : Fin d → ℕ)
    (hcop : ∀ i, (lam i).Coprime C.tagPeriod) (hpos : ∀ i, lam i ≠ 0) :
    FramedCyclicPresentation (D.replicaBy (C.rootDigits lam hpos)) period :=
  C.replicaThroughBy lam hcop (C.rootDigits lam hpos) (C.rootField d) (AlgHom.id ℚ (C.rootField d).K)
    (C.rootLift d) (C.rootDigits_read lam hpos) (fun _ => rfl) (C.rootLift_spec d).1

/-- **The mixed replica frame at roots has a conjugation and the square roots** (Theorem 14.1). -/
theorem mixedReplicaAtRoots_conjugationRoots (C : FramedCyclicPresentation D period) {d : ℕ} (lam : Fin d → ℕ)
    (hpos : ∀ i, lam i ≠ 0) : (D.replicaBy (C.rootDigits lam hpos)).ConjugationRoots :=
  ⟨(C.rootLift_spec d).2.1, (C.rootLift_spec d).2.2⟩

/-- **The mixed replica of an even datum is even** (Section 42: both core indices and all nonzero
tags are even, before and after replication): the period and both local orders are unchanged, and an odd word of
fields of the replica has the table of the replica of an odd word of original fields with the same grades, which is
zero. -/
theorem isEvenDatum_replicaBy {d : ℕ} (hd : 0 < d) {F : ExactFieldPresentation} (ψ : Fin d → P.field.K →*₀ F.K)
    (even : IsEvenDatum D period) : IsEvenDatum (D.replicaBy ψ) period where
  entryPower := even.entryPower
  leftPower := even.leftPower
  rightPower := even.rightPower
  leftEven := even.leftEven
  rightEven := even.rightEven
  leftOddZero word odd := by
    have grades : (word.map (D.replicaByLeftOrigin ψ)).map (localPalette D period).left_grade =
        word.map (localPalette (D.replicaBy ψ) period).left_grade := by
      rw [List.map_map]
      refine List.map_congr_left fun μ _ => ?_
      change D.residuePalette.left_grade (D.replicaByLeftOrigin ψ μ) % _ =
        (D.replicaBy ψ).residuePalette.left_grade μ % _
      rw [(D.replicaByLeftOrigin_spec ψ μ).1]
      rfl
    have zero := even.leftOddZero _ (grades ▸ odd)
    exact (gradedProductTable_of_repBy ψ (D.replicaByLeftOrigin ψ)
      (fun μ => (D.replicaByLeftOrigin_spec ψ μ).2) word).trans
        ((congrArg (repTableBy ψ) zero).trans (repTableBy_zero ψ hd))
  rightOddZero word odd := by
    have grades : (word.map (D.replicaByRightOrigin ψ)).map (localPalette D period).right_grade =
        word.map (localPalette (D.replicaBy ψ) period).right_grade := by
      rw [List.map_map]
      refine List.map_congr_left fun μ _ => ?_
      change D.residuePalette.right_grade (D.replicaByRightOrigin ψ μ) % _ =
        (D.replicaBy ψ).residuePalette.right_grade μ % _
      rw [(D.replicaByRightOrigin_spec ψ μ).1]
      rfl
    have zero := even.rightOddZero _ (grades ▸ odd)
    exact (gradedProductTable_of_repBy ψ (D.replicaByRightOrigin ψ)
      (fun μ => (D.replicaByRightOrigin_spec ψ μ).2) word).trans
        ((congrArg (repTableBy ψ) zero).trans (repTableBy_zero ψ hd))

/-- **Finite raw type passes to the mixed replica** (Lemma 41.2: finite raw type passes to the replica at
every fixed boundary): for digit exponents coprime to the tag period and digit maps reading as their powers, every
actual gadget of the local palette of the replica has an original gadget with the same graph and ports and every mark
replaced by an original of the same grade, whose ray determines the ray of its tensor; so the finitely many rays of
the datum give finitely many rays of the replica. This holds for every cyclic presentation of the replica frame. -/
theorem hasFiniteRawType_of_replicaBy (C : FramedCyclicPresentation D period) {d : ℕ} (hd : 0 < d)
    (lam : Fin d → ℕ) (hcop : ∀ i, (lam i).Coprime C.tagPeriod) (hpos : ∀ i, 0 < lam i)
    {F : ExactFieldPresentation} {ψ : Fin d → P.field.K →*₀ F.K}
    (read : ∀ i z, F.complexEmbedding (ψ i z) = P.field.complexEmbedding z ^ lam i)
    (C' : FramedCyclicPresentation (D.replicaBy ψ) period) (finite : C.HasFiniteRawType) :
    C'.HasFiniteRawType := by
  rw [finiteRawType_iff_local] at finite ⊢
  intro n word
  rw [← ResidueBoundaryGadget.unmarkedRays_finite_iff_all_charges]
  have h := (ResidueBoundaryGadget.unmarkedRays_finite_iff_all_charges _ word).mpr (finite n word)
  refine finite_unmarkedRays_of_originsBy (P := D.presentation) (R := localPalette D period)
    (Q := (D.replicaBy ψ).presentation) (S := localPalette (D.replicaBy ψ) period)
    ψ P.field.complexEmbedding F.complexEmbedding C.rootsAt lam read hcop hpos hd ?_
    (D.replicaByLeftOrigin ψ) (D.replicaByRightOrigin ψ) ?_ ?_ rfl rfl ?_ ?_ h
  · intro x y
    rw [D.replicaBy_presentation_block ψ x y]
    rfl
  · intro μ x
    rw [(D.replicaByLeftOrigin_spec ψ μ).2]
    rfl
  · intro μ y
    rw [(D.replicaByRightOrigin_spec ψ μ).2]
    rfl
  · intro μ
    change D.residuePalette.left_grade (D.replicaByLeftOrigin ψ μ) % _ =
      (D.replicaBy ψ).residuePalette.left_grade μ % _
    rw [(D.replicaByLeftOrigin_spec ψ μ).1]
    rfl
  · intro μ
    change D.residuePalette.right_grade (D.replicaByRightOrigin ψ μ) % _ =
      (D.replicaBy ψ).residuePalette.right_grade μ % _
    rw [(D.replicaByRightOrigin_spec ψ μ).1]
    rfl

end FramedCyclicPresentation

end SymPlGH.TwoSorted
