module

public import SymPlGH.Decision.ReplicaDatum.Frame
public import SymPlGH.Decision.ReplicaDatum.Gadget
public import SymPlGH.Problem.RouteSAssembly
public import SymPlGH.Problem.Native.NativeOriginalBankRoots
public import SymPlGH.Structure.Primary.RootedEntrance

/-!
# The synchronized replica of a cyclic datum

Section 42, the replica of a cyclic datum: the period `h`, the residues and both core indices are kept at the
replica `D'`. Its matrix `H^{⊗d}` is complex Hadamard of order `q^d` with the same upper exponent bound on
entries, and its field sets consist of the powers `f^{⊗d}` with the original labels; they satisfy the axioms
of a cyclic datum, since multiplication, conjugation and the unit are preserved and nonzero entries are
products of `d` original values. A zero field stays zero and a nonzero one stays nonzero, and the normalized
source becomes `U^{⊗d}`.

The replica frame `D.replica d ψ` is read in a field `F` through `ψ`, and its cyclic presentation
in a field `L` containing the field of the normalization of `C` (through `ext`) and `F` (through
`embed`), compatibly.

* `FramedCyclicPresentation.replicaThrough`: the cyclic presentation of the replica, with the same
  entry period and tag period `h`, and the root `(ext √q) ^ d = √(q ^ d)`.
* `FramedCyclicPresentation.replica`: the replica in the field of the datum itself.
* `FramedCyclicPresentation.replicaAtRoots`: the replica in an extension of the field of the
  normalization with a conjugation compatible with the complex embedding and the square roots
  `√n`, `n ≤ (q ^ d) ^ 2` (Theorem 14.1); its frame satisfies `ConjugationRoots`
  (`replicaAtRoots_conjugationRoots`).
* `replicaThrough_normalizedEntry`: the normalized source of the replica is `U^{⊗d}`.
* `isEvenDatum_replica`: the replica of an even datum is even.
* `hasFiniteRawType_of_replica`: finite raw type passes to every cyclic presentation of the replica
  (Section 42).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Decision.ReplicaDatum

open PlanarCounting.Statement (ExactFieldPresentation)

/-- An embedding of exact fields preserving the algebraic numbers preserves the complex
embedding. -/
theorem complexEmbedding_of_intoQbar {F L : ExactFieldPresentation} (f : F.K →ₐ[ℚ] L.K)
    (h : ∀ x, L.intoQbar (f x) = F.intoQbar x) (x : F.K) :
    L.complexEmbedding (f x) = F.complexEmbedding x := by
  change SymPlGH.Bridge.qbarComplexEmbedding (L.intoQbar (f x)) =
    SymPlGH.Bridge.qbarComplexEmbedding (F.intoQbar x)
  rw [h]

end SymPlGH.Decision.ReplicaDatum

namespace SymPlGH.TwoSorted

open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Decision.ReplicaDatum
open scoped BigOperators

namespace FramedCyclicPresentation

variable {q : ℕ} {P : Presentation q q} {R : ResiduePalette P} {D : FramedProductData P R}
  {period : ℕ}

/-- **The synchronized replica of a cyclic datum** (Section 42, the replica of a cyclic
datum): the replica frame `D.replica d ψ` with the same entry period and the same tag period `h`,
normalized in a field `L` that contains the field of the replica through `embed` and the field of
the normalization of `C` through `ext`, compatibly, with the root `(ext √q) ^ d` of `q ^ d`. -/
def replicaThrough (C : FramedCyclicPresentation D period) (d : ℕ) {F : ExactFieldPresentation}
    (ψ : P.field.K →+* F.K) (L : ExactFieldPresentation) (embed : F.K →ₐ[ℚ] L.K)
    (ext : C.field.K →ₐ[ℚ] L.K) (compat : ∀ z, embed (ψ z) = ext (C.embed z))
    (preserveF : ∀ x, L.intoQbar (embed x) = F.intoQbar x)
    (preserveC : ∀ x, L.intoQbar (ext x) = C.field.intoQbar x) :
    FramedCyclicPresentation (D.replica d ψ) period where
  entryPositive := C.entryPositive
  entryPeriodic x y := by
    have key : ∀ z : P.field.K, z ^ period = 1 → ψ z ^ period = 1 := fun z hz => by
      rw [← map_pow, hz, map_one]
    rw [D.replica_presentation_block d ψ x y]
    show repBlock d (fun a b => ψ (D.presentation.block a b)) x y ^ period = 1
    rw [repBlock_apply, ← Finset.prod_pow]
    exact Finset.prod_eq_one fun i _ => key _ (C.entryPeriodic _ _)
  tagPeriod := C.tagPeriod
  two_le := C.two_le
  even := C.even
  entryDivides := C.entryDivides
  leftDivides := C.leftDivides
  rightDivides := C.rightDivides
  leftRoots mark x := by
    rw [(D.replicaLeftOrigin_spec d ψ mark).2]
    exact repTable_rootOrZero d (fun z => rootOrZero_map ψ (C.leftRoots _ z)) x
  rightRoots mark y := by
    rw [(D.replicaRightOrigin_spec d ψ mark).2]
    exact repTable_rootOrZero d (fun z => rootOrZero_map ψ (C.rightRoots _ z)) y
  field := L
  embed := embed
  preserve := preserveF
  root := ext C.root ^ d
  rootNonzero := pow_ne_zero _ ((map_ne_zero ext).mpr C.rootNonzero)
  readRoot := by
    rw [map_pow, complexEmbedding_of_intoQbar ext preserveC, C.readRoot, sqrt_natCast_pow,
      Complex.ofReal_pow]
  unitary := by
    have h := repMatrix_mem_unitary d C.unitary
    convert h using 1
    funext x y
    change L.complexEmbedding ((ext C.root ^ d)⁻¹ * embed ((D.replica d ψ).presentation.block x y)) =
      ∏ i, C.field.complexEmbedding
        (C.root⁻¹ * C.embed (D.presentation.block (digits q d x i) (digits q d y i)))
    rw [D.replica_presentation_block d ψ x y, repBlock_apply, map_prod]
    have hc : ∀ a b, embed (ψ (D.presentation.block a b)) = ext (C.embed (D.presentation.block a b)) :=
      fun a b => compat _
    simp only [hc]
    rw [← map_prod, ← map_pow, ← map_inv₀, ← map_mul, complexEmbedding_of_intoQbar ext preserveC]
    conv_rhs => rw [← map_prod]
    congr 1
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin, inv_pow]

section Through

variable (C : FramedCyclicPresentation D period) (d : ℕ) {F : ExactFieldPresentation}
  (ψ : P.field.K →+* F.K) (L : ExactFieldPresentation) (embed : F.K →ₐ[ℚ] L.K)
  (ext : C.field.K →ₐ[ℚ] L.K) (compat : ∀ z, embed (ψ z) = ext (C.embed z))
  (preserveF : ∀ x, L.intoQbar (embed x) = F.intoQbar x)
  (preserveC : ∀ x, L.intoQbar (ext x) = C.field.intoQbar x)

/-- The replica of a cyclic datum keeps its tag period. -/
@[simp] theorem replicaThrough_tagPeriod :
    (C.replicaThrough d ψ L embed ext compat preserveF preserveC).tagPeriod = C.tagPeriod := rfl
/-- **The normalized block of the replica is the replica of the normalized block**, read in `L`
through `ext`. -/
theorem replicaThrough_normalizedBlock (x y : Fin (q ^ d)) :
    (((D.replica d ψ).presentation.coefficientExtend
        (C.replicaThrough d ψ L embed ext compat preserveF preserveC).embed.toRingHom).edgeScaled
        (C.replicaThrough d ψ L embed ext compat preserveF preserveC).root⁻¹).block x y =
      ∏ i, ext (((D.presentation.coefficientExtend C.embed.toRingHom).edgeScaled C.root⁻¹).block
        (digits q d x i) (digits q d y i)) := by
  change (ext C.root ^ d)⁻¹ * embed ((D.replica d ψ).presentation.block x y) =
    ∏ i, ext (C.root⁻¹ * C.embed (D.presentation.block (digits q d x i) (digits q d y i)))
  rw [D.replica_presentation_block d ψ x y, repBlock_apply, map_prod]
  have hc : ∀ a b, embed (ψ (D.presentation.block a b)) = ext (C.embed (D.presentation.block a b)) :=
    fun a b => compat _
  simp only [hc, map_mul, map_inv₀]
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin, inv_pow]

/-- **The normalized source becomes `U^{⊗d}`** (Lemma 41.2): every entry of the normalized
block of the replica, read in `ℂ`, is the product over the digits of the entries of the normalized
block of the datum. -/
theorem replicaThrough_normalizedEntry (x y : Fin (q ^ d)) :
    L.complexEmbedding
        ((((D.replica d ψ).presentation.coefficientExtend
          (C.replicaThrough d ψ L embed ext compat preserveF preserveC).embed.toRingHom).edgeScaled
          (C.replicaThrough d ψ L embed ext compat preserveF preserveC).root⁻¹).block x y) =
      ∏ i, C.field.complexEmbedding
        (((D.presentation.coefficientExtend C.embed.toRingHom).edgeScaled C.root⁻¹).block
          (digits q d x i) (digits q d y i)) := by
  rw [C.replicaThrough_normalizedBlock d ψ L embed ext compat preserveF preserveC x y, map_prod]
  exact Finset.prod_congr rfl fun i _ => complexEmbedding_of_intoQbar ext preserveC _


end Through

/-- **The replica in the field of the datum** (Section 42): the replica frame read through the
identity, normalized in the field of the normalization of `C` with the root `√q ^ d`. -/
def replica (C : FramedCyclicPresentation D period) (d : ℕ) :
    FramedCyclicPresentation (D.replica d (RingHom.id P.field.K)) period :=
  C.replicaThrough d (RingHom.id P.field.K) C.field C.embed (AlgHom.id ℚ C.field.K)
    (fun _ => rfl) C.preserve (fun _ => rfl)

/-- The field of the replica at roots: an extension of the field of the normalization of `C` with
a conjugation compatible with the complex embedding and the square roots `√n`, `n ≤ (q ^ d) ^ 2`. -/
def rootField (C : FramedCyclicPresentation D period) (d : ℕ) : ExactFieldPresentation :=
  Classical.choose (C.field.exists_conjugateExtension_sqrtThrough ((q ^ d) ^ 2))

/-- The embedding of the field of the normalization of `C` into `rootField`. -/
def rootLift (C : FramedCyclicPresentation D period) (d : ℕ) : C.field.K →ₐ[ℚ] (C.rootField d).K :=
  Classical.choose (Classical.choose_spec (C.field.exists_conjugateExtension_sqrtThrough ((q ^ d) ^ 2)))

/-- The root lift into the field with a `d`-th root embeds compatibly and has the listed
    conjugation. -/
theorem rootLift_spec (C : FramedCyclicPresentation D period) (d : ℕ) :
    (∀ z, (C.rootField d).intoQbar (C.rootLift d z) = C.field.intoQbar z) ∧
      (∃ conj : (C.rootField d).K →+* (C.rootField d).K, ∀ z,
        (C.rootField d).complexEmbedding (conj z) = star ((C.rootField d).complexEmbedding z)) ∧
      ∀ n ≤ (q ^ d) ^ 2, ∃ root : (C.rootField d).K,
        (C.rootField d).complexEmbedding root = SymPlGH.CopyPartition.balancedCopyScale n :=
  Classical.choose_spec (Classical.choose_spec (C.field.exists_conjugateExtension_sqrtThrough ((q ^ d) ^ 2)))

/-- The coefficient map of the replica at roots: the normalization embedding followed by
`rootLift`. -/
abbrev rootCoefficients (C : FramedCyclicPresentation D period) (d : ℕ) :
    P.field.K →+* (C.rootField d).K :=
  (C.rootLift d).toRingHom.comp C.embed.toRingHom

/-- **The replica at roots** (Sections 42 and 14): the replica frame read in
`rootField`, which has a conjugation and the square roots `√n`, `n ≤ (q ^ d) ^ 2`, normalized in the same
field. -/
def replicaAtRoots (C : FramedCyclicPresentation D period) (d : ℕ) :
    FramedCyclicPresentation (D.replica d (C.rootCoefficients d)) period :=
  C.replicaThrough d (C.rootCoefficients d) (C.rootField d) (AlgHom.id ℚ (C.rootField d).K)
    (C.rootLift d) (fun _ => rfl) (fun _ => rfl) (C.rootLift_spec d).1

/-- **The replica frame at roots has a conjugation and the square roots** (Theorem 14.1). -/
theorem replicaAtRoots_conjugationRoots (C : FramedCyclicPresentation D period) (d : ℕ) :
    (D.replica d (C.rootCoefficients d)).ConjugationRoots :=
  ⟨(C.rootLift_spec d).2.1, (C.rootLift_spec d).2.2⟩

/-- **The replica of an even datum is even** (Section 42: both core indices and
all nonzero tags are even, before and after replication): the period and both local orders are
unchanged, and an odd word of fields of the replica has the table of the replica of an odd word of
original fields with the same grades, which is zero. -/
theorem isEvenDatum_replica {d : ℕ} (hd : 0 < d) {F : ExactFieldPresentation}
    (ψ : P.field.K →+* F.K) (even : IsEvenDatum D period) :
    IsEvenDatum (D.replica d ψ) period where
  entryPower := even.entryPower
  leftPower := even.leftPower
  rightPower := even.rightPower
  leftEven := even.leftEven
  rightEven := even.rightEven
  leftOddZero word odd := by
    have grades : (word.map (D.replicaLeftOrigin d ψ)).map (localPalette D period).left_grade =
        word.map (localPalette (D.replica d ψ) period).left_grade := by
      rw [List.map_map]
      refine List.map_congr_left fun μ _ => ?_
      change D.residuePalette.left_grade (D.replicaLeftOrigin d ψ μ) % _ =
        (D.replica d ψ).residuePalette.left_grade μ % _
      rw [(D.replicaLeftOrigin_spec d ψ μ).1]
      rfl
    have zero := even.leftOddZero _ (grades ▸ odd)
    have key : ∀ g : Fin q → P.field.K, g = 0 → (repTable d fun z => ψ (g z)) = 0 := by
      rintro g rfl
      funext x
      rw [repTable_apply, Pi.zero_apply]
      exact Finset.prod_eq_zero (Finset.mem_univ (⟨0, hd⟩ : Fin d)) (by simp)
    exact (gradedProductTable_of_rep d ψ (D.replicaLeftOrigin d ψ)
      (fun μ => (D.replicaLeftOrigin_spec d ψ μ).2) word).trans (key _ zero)
  rightOddZero word odd := by
    have grades : (word.map (D.replicaRightOrigin d ψ)).map (localPalette D period).right_grade =
        word.map (localPalette (D.replica d ψ) period).right_grade := by
      rw [List.map_map]
      refine List.map_congr_left fun μ _ => ?_
      change D.residuePalette.right_grade (D.replicaRightOrigin d ψ μ) % _ =
        (D.replica d ψ).residuePalette.right_grade μ % _
      rw [(D.replicaRightOrigin_spec d ψ μ).1]
      rfl
    have zero := even.rightOddZero _ (grades ▸ odd)
    have key : ∀ g : Fin q → P.field.K, g = 0 → (repTable d fun z => ψ (g z)) = 0 := by
      rintro g rfl
      funext x
      rw [repTable_apply, Pi.zero_apply]
      exact Finset.prod_eq_zero (Finset.mem_univ (⟨0, hd⟩ : Fin d)) (by simp)
    exact (gradedProductTable_of_rep d ψ (D.replicaRightOrigin d ψ)
      (fun μ => (D.replicaRightOrigin_spec d ψ μ).2) word).trans (key _ zero)

/-- **Finite raw type passes to the replica** (Lemma 41.2: a replica diagram has an original with the same
incidences, by choosing an original for every generator with its label): every actual gadget of the local
palette of the replica has an original gadget of the local palette of the datum with the same graph and ports,
every mark replaced by an original of the same grade, and its tensor is the replica of the original tensor; so
the rays of the replica at a boundary word are images of the finitely many rays of the datum. This
holds for every cyclic presentation of the replica frame. -/
theorem hasFiniteRawType_of_replica (C : FramedCyclicPresentation D period) {d : ℕ} (hd : 0 < d)
    {F : ExactFieldPresentation} {ψ : P.field.K →+* F.K}
    (C' : FramedCyclicPresentation (D.replica d ψ) period) (finite : C.HasFiniteRawType) :
    C'.HasFiniteRawType := by
  rw [finiteRawType_iff_local] at finite ⊢
  intro n word
  rw [← ResidueBoundaryGadget.unmarkedRays_finite_iff_all_charges]
  have h := (ResidueBoundaryGadget.unmarkedRays_finite_iff_all_charges _ word).mpr (finite n word)
  refine finite_unmarkedRays_of_origins (P := D.presentation) (R := localPalette D period)
    (Q := (D.replica d ψ).presentation) (S := localPalette (D.replica d ψ) period)
    ψ hd ?_ (D.replicaLeftOrigin d ψ) (D.replicaRightOrigin d ψ) ?_ ?_ rfl rfl ?_ ?_ h
  · intro x y
    rw [D.replica_presentation_block d ψ x y]
    rfl
  · intro μ x
    rw [(D.replicaLeftOrigin_spec d ψ μ).2]
    rfl
  · intro μ y
    rw [(D.replicaRightOrigin_spec d ψ μ).2]
    rfl
  · intro μ
    change D.residuePalette.left_grade (D.replicaLeftOrigin d ψ μ) % _ =
      (D.replica d ψ).residuePalette.left_grade μ % _
    rw [(D.replicaLeftOrigin_spec d ψ μ).1]
    rfl
  · intro μ
    change D.residuePalette.right_grade (D.replicaRightOrigin d ψ μ) % _ =
      (D.replica d ψ).residuePalette.right_grade μ % _
    rw [(D.replicaRightOrigin_spec d ψ μ).1]
    rfl

end FramedCyclicPresentation

end SymPlGH.TwoSorted
