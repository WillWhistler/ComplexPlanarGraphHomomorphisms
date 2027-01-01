module

public import SymPlGH.Paper.NormalForm.Defs
public import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
public import Mathlib.Algebra.Algebra.Subalgebra.Pointwise
public import Mathlib.Algebra.Order.Group.Subgroup
public import Mathlib.Algebra.Order.Hom.Units
public import Mathlib.CategoryTheory.Filtered.Connected
public import Mathlib.CategoryTheory.Limits.Connected
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Minpoly
public import Mathlib.RingTheory.ChainOfDivisors
public import Mathlib.RingTheory.Finiteness.Nakayama
public import Mathlib.RingTheory.FreeCommRing
public import Mathlib.RingTheory.PrincipalIdealDomainOfPrime
public import Mathlib.RingTheory.Valuation.IsTrivialOn

/-!
# Normal forms along an embedding of fields

Let `f : K → L` be an embedding of fields such that every root of unity of
`L` lies in the image of `f`. If the image of a block under `f` has a normal
form over `L`, then the block has a normal form over `K`.

The data of a normal form are determined by the entries up to roots of unity
and one common scale. Normalize the magnitudes so that the first one is `1`
(moving its square into the scalar). Then the ratio of two twins in one class
gives every magnitude, a diagonal entry gives the scalar, and the ratio of two
entries whose rows differ in one bit gives the coupling of that bit, each as
a product of entries and roots of unity. All of them lie in the image of `f`,
and the two laws are read through `f`, with the profiles evaluated at the
rescaled magnitudes.

The algebraic numbers and the complex numbers form such a pair
(`exists_preimage_of_isOfFinOrder`).
-/

@[expose] public section

namespace SymPlGH.Paper

open PlanarCounting.Statement SymPlGH.GHStatement SymPlGH.Structure.Grid
open scoped BigOperators

section Map

variable {K L : Type} [Field K] [Field L] (f : K →+* L)

theorem isOfFinOrder_map_iff (hf : Function.Injective f) (z : K) :
    IsOfFinOrder (f z) ↔ IsOfFinOrder z := by
  simp only [isOfFinOrder_iff_pow_eq_one]
  refine exists_congr fun n => and_congr Iff.rfl ?_
  rw [← map_pow, ← map_one f]
  exact hf.eq_iff

theorem map_gridFactor {e : ℕ} (κ : Fin e → K) (s u : Fin e → Fin 2) :
    f (gridFactor κ s u) = gridFactor (fun j => f (κ j)) s u := by
  unfold gridFactor
  rw [map_prod]
  refine Finset.prod_congr rfl fun j _ => ?_
  split_ifs <;> simp

theorem map_signCharacter {e : ℕ} (b : Fin e → Bool) (s : Fin e → Fin 2) :
    f (signCharacter b s) = signCharacter b s := by
  unfold signCharacter spin
  rw [map_prod]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [map_pow]
  split_ifs <;> simp

theorem map_phaseProfile (hf : Function.Injective f) {e m t : ℕ}
    (phase : (Fin e → Fin 2) → Fin m → Fin t → K) (magnitude : Fin t → K)
    (s : Fin e → Fin 2) (a : Fin m) (d : ℕ) (r : K) :
    f (phaseProfile phase magnitude s a d r) =
      phaseProfile (fun s a k => f (phase s a k)) (fun k => f (magnitude k)) s a d (f r) := by
  unfold phaseProfile
  rw [map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  by_cases h : magnitude k = r
  · rw [ite_eq_left h, ite_eq_left (congrArg f h), map_pow]
  · rw [ite_eq_right h, ite_eq_right (fun h' => h (hf h')), map_zero]

/-- Dividing the magnitudes by a common nonzero factor `c` moves the argument
of the profile by `c`. -/
theorem phaseProfile_div {M : Type} [Field M] {e m t : ℕ}
    (phase : (Fin e → Fin 2) → Fin m → Fin t → M) (magnitude : Fin t → M) {c : M} (hc : c ≠ 0)
    (s : Fin e → Fin 2) (a : Fin m) (d : ℕ) (z : M) :
    phaseProfile phase (fun k => magnitude k / c) s a d z =
      phaseProfile phase magnitude s a d (z * c) := by
  unfold phaseProfile
  refine Finset.sum_congr rfl fun k _ => ?_
  by_cases h : magnitude k = z * c
  · rw [ite_eq_left h, ite_eq_left ((div_eq_iff hc).mpr h)]
  · rw [ite_eq_right h, ite_eq_right (fun h' => h ((div_eq_iff hc).mp h'))]

/-- The grid factor between the bit vector with a single bit `j` and `0` is
the coupling of `j`. -/
theorem gridFactor_single_zero {M : Type} [Field M] {e : ℕ} (κ : Fin e → M) (j : Fin e) :
    gridFactor κ (Pi.single j 1) 0 = κ j := by
  unfold gridFactor
  rw [Finset.prod_eq_single j]
  · simp
  · intro b _ hb
    simp [hb]
  · simp

end Map

section Pull

variable {K L : Type} [Field K] [Field L] (f : K →+* L)

namespace NormalForm

variable {X : Type} {A : X → X → K} (F : NormalForm (fun x y => f (A x y)))

/-- The first twin number. -/
def firstTwin {M Y : Type} [Field M] {B : Y → Y → M} (F : NormalForm B) : Fin F.twins :=
  ⟨0, F.twins_pos⟩

/-- The first index. -/
def firstIndex {M Y : Type} [Field M] {B : Y → Y → M} (F : NormalForm B) : Fin F.order :=
  ⟨0, F.order_pos⟩

theorem phase_ne_zero {M Y : Type} [Field M] {B : Y → Y → M} (F : NormalForm B) (s a k) :
    F.phase s a k ≠ 0 :=
  (F.phase_root s a k).isUnit.ne_zero

theorem hadamard_ne_zero {M Y : Type} [Field M] {B : Y → Y → M} (F : NormalForm B) (a b) :
    F.hadamard a b ≠ 0 :=
  (F.hadamard_isRootHadamard.1 a b).isUnit.ne_zero

/-- The entry at the colours `(s, a, k)` and `(s', a', k')`, as an image under `f`. -/
theorem entry_map (s a k s' a' k') :
    f (A (F.colour.symm (s, a, k)) (F.colour.symm (s', a', k'))) =
      F.scale * gridFactor F.coupling s s' * F.hadamard a a' * F.magnitude k * F.magnitude k' *
        F.phase s a k * F.phase s' a' k' :=
  F.entry s a k s' a' k'

variable {f}

theorem mem_range_of_isOfFinOrder
    (hroots : ∀ z : L, IsOfFinOrder z → ∃ w, f w = z) {z : L} (h : IsOfFinOrder z) :
    z ∈ f.fieldRange :=
  RingHom.mem_fieldRange.mpr (hroots z h)

/-- The magnitudes relative to the first one are in the image of `f`. -/
theorem mem_range_magnitude (hroots : ∀ z : L, IsOfFinOrder z → ∃ w, f w = z) (k : Fin F.twins) :
    F.magnitude k / F.magnitude F.firstTwin ∈ f.fieldRange := by
  set a := F.firstIndex
  set k₀ := F.firstTwin
  have e1 := F.entry_map f 0 a k 0 a k₀
  have e0 := F.entry_map f 0 a k₀ 0 a k₀
  have hρ := F.magnitude_reduced.1 k₀
  have hθ := F.phase_ne_zero 0 a k
  have hθ₀ := F.phase_ne_zero 0 a k₀
  have hH := F.hadamard_ne_zero a a
  have hsc := F.scale_ne_zero
  have key : F.magnitude k / F.magnitude k₀ =
      f (A (F.colour.symm (0, a, k)) (F.colour.symm (0, a, k₀))) /
        f (A (F.colour.symm (0, a, k₀)) (F.colour.symm (0, a, k₀))) * F.phase 0 a k₀ /
          F.phase 0 a k := by
    rw [e1, e0, gridFactor_self]
    field_simp
  rw [key]
  have r : ∀ {z : L}, IsOfFinOrder z → z ∈ f.fieldRange := fun h =>
    mem_range_of_isOfFinOrder hroots h
  exact div_mem (mul_mem (div_mem (RingHom.mem_fieldRange_self f _)
    (RingHom.mem_fieldRange_self f _)) (r (F.phase_root _ _ _))) (r (F.phase_root _ _ _))

/-- The scalar times the square of the first magnitude is in the image of `f`. -/
theorem mem_range_scale (hroots : ∀ z : L, IsOfFinOrder z → ∃ w, f w = z) :
    F.scale * F.magnitude F.firstTwin ^ 2 ∈ f.fieldRange := by
  set a := F.firstIndex
  set k₀ := F.firstTwin
  have e0 := F.entry_map f 0 a k₀ 0 a k₀
  have hθ₀ := F.phase_ne_zero 0 a k₀
  have hH := F.hadamard_ne_zero a a
  have key : F.scale * F.magnitude k₀ ^ 2 =
      f (A (F.colour.symm (0, a, k₀)) (F.colour.symm (0, a, k₀))) /
        (F.hadamard a a * F.phase 0 a k₀ ^ 2) := by
    rw [e0, gridFactor_self]
    field_simp
  rw [key]
  have r : ∀ {z : L}, IsOfFinOrder z → z ∈ f.fieldRange := fun h =>
    mem_range_of_isOfFinOrder hroots h
  exact div_mem (RingHom.mem_fieldRange_self f _)
    (mul_mem (r (F.hadamard_isRootHadamard.1 a a)) (pow_mem (r (F.phase_root _ _ _)) 2))

/-- Every coupling is in the image of `f`. -/
theorem mem_range_coupling (hroots : ∀ z : L, IsOfFinOrder z → ∃ w, f w = z) (j : Fin F.bits) :
    F.coupling j ∈ f.fieldRange := by
  set a := F.firstIndex
  set k₀ := F.firstTwin
  have e1 := F.entry_map f (Pi.single j 1) a k₀ 0 a k₀
  have e0 := F.entry_map f 0 a k₀ 0 a k₀
  have hρ := F.magnitude_reduced.1 k₀
  have hθ := F.phase_ne_zero (Pi.single j 1) a k₀
  have hθ₀ := F.phase_ne_zero 0 a k₀
  have hH := F.hadamard_ne_zero a a
  have hsc := F.scale_ne_zero
  have key : F.coupling j =
      f (A (F.colour.symm (Pi.single j 1, a, k₀)) (F.colour.symm (0, a, k₀))) /
        f (A (F.colour.symm (0, a, k₀)) (F.colour.symm (0, a, k₀))) * F.phase 0 a k₀ /
          F.phase (Pi.single j 1) a k₀ := by
    rw [e1, e0, gridFactor_self, gridFactor_single_zero]
    field_simp
  rw [key]
  have r : ∀ {z : L}, IsOfFinOrder z → z ∈ f.fieldRange := fun h =>
    mem_range_of_isOfFinOrder hroots h
  exact div_mem (mul_mem (div_mem (RingHom.mem_fieldRange_self f _)
    (RingHom.mem_fieldRange_self f _)) (r (F.phase_root _ _ _))) (r (F.phase_root _ _ _))

end NormalForm

/-- A preimage under `f` (any value outside the image). -/
noncomputable def pre (z : L) : K := Function.invFun f z

variable {f}

theorem map_pre {z : L} (h : z ∈ f.fieldRange) : f (pre f z) = z :=
  Function.invFun_eq (RingHom.mem_fieldRange.mp h)

namespace NormalForm

variable {X : Type} {A : X → X → K} (F : NormalForm (fun x y => f (A x y)))
  (hroots : ∀ z : L, IsOfFinOrder z → ∃ w, f w = z)

/-- The scalar of the pulled-back form: the scalar times the square of the
first magnitude. -/
noncomputable def pullScale : K := pre f (F.scale * F.magnitude F.firstTwin ^ 2)

/-- The magnitudes of the pulled-back form, relative to the first one. -/
noncomputable def pullMagnitude (k : Fin F.twins) : K :=
  pre f (F.magnitude k / F.magnitude F.firstTwin)

/-- The phases of the pulled-back form. -/
noncomputable def pullPhase (s : Fin F.bits → Fin 2) (a : Fin F.order) (k : Fin F.twins) : K :=
  pre f (F.phase s a k)

/-- The couplings of the pulled-back form. -/
noncomputable def pullCoupling (j : Fin F.bits) : K := pre f (F.coupling j)

/-- The Hadamard factor of the pulled-back form. -/
noncomputable def pullHadamard (a b : Fin F.order) : K := pre f (F.hadamard a b)

include hroots

theorem map_pullScale : f F.pullScale = F.scale * F.magnitude F.firstTwin ^ 2 :=
  map_pre (F.mem_range_scale hroots)

theorem map_pullMagnitude (k : Fin F.twins) :
    f (F.pullMagnitude k) = F.magnitude k / F.magnitude F.firstTwin :=
  map_pre (F.mem_range_magnitude hroots k)

theorem map_pullPhase (s a k) : f (F.pullPhase s a k) = F.phase s a k :=
  map_pre (mem_range_of_isOfFinOrder hroots (F.phase_root s a k))

theorem map_pullCoupling (j) : f (F.pullCoupling j) = F.coupling j :=
  map_pre (F.mem_range_coupling hroots j)

theorem map_pullHadamard (a b) : f (F.pullHadamard a b) = F.hadamard a b :=
  map_pre (mem_range_of_isOfFinOrder hroots (F.hadamard_isRootHadamard.1 a b))

/-- The profiles of the pulled-back form are those of the form, read at the
rescaled magnitude. -/
theorem map_pullProfile (hf : Function.Injective f) (s a d) (r : K) :
    f (phaseProfile F.pullPhase F.pullMagnitude s a d r) =
      phaseProfile F.phase F.magnitude s a d (f r * F.magnitude F.firstTwin) := by
  rw [map_phaseProfile f hf]
  simp only [F.map_pullPhase hroots, F.map_pullMagnitude hroots]
  exact phaseProfile_div F.phase F.magnitude (F.magnitude_reduced.1 _) s a d (f r)

theorem pull_profileLaw (hf : Function.Injective f) : ProfileLaw F.pullPhase F.pullMagnitude := by
  intro d
  by_cases hz : ∀ a, phaseProfile F.pullPhase F.pullMagnitude 0 a d = 0
  · exact ⟨0, fun a => ⟨0, Or.inr rfl, by rw [hz a, zero_smul]⟩⟩
  simp only [not_forall] at hz
  obtain ⟨a₀, ha₀⟩ := hz
  obtain ⟨π, hπ⟩ := F.profileLaw d
  obtain ⟨ε₀, hε₀, h₀⟩ := hπ a₀
  have hne : ε₀ ≠ 0 := by
    rintro rfl
    apply ha₀
    funext r
    apply hf
    rw [F.map_pullProfile hroots hf, h₀, zero_smul]
    simp
  have mem : ∀ ε : L, (IsOfFinOrder ε ∨ ε = 0) → ε ∈ f.fieldRange := by
    rintro ε (hε | rfl)
    · exact mem_range_of_isOfFinOrder hroots hε
    · exact zero_mem _
  refine ⟨phaseProfile F.pullPhase F.pullMagnitude 0 a₀ d, fun a => ?_⟩
  obtain ⟨ε, hε, h⟩ := hπ a
  have hmem : ε / ε₀ ∈ f.fieldRange := div_mem (mem ε hε) (mem ε₀ hε₀)
  refine ⟨pre f (ε / ε₀), ?_, ?_⟩
  · rcases hε with hε | rfl
    · left
      rw [← isOfFinOrder_map_iff f hf, map_pre hmem]
      obtain ⟨n, hn, hp⟩ := isOfFinOrder_iff_pow_eq_one.mp hε
      obtain ⟨n₀, hn₀, hp₀⟩ := isOfFinOrder_iff_pow_eq_one.mp (hε₀.resolve_right hne)
      refine isOfFinOrder_iff_pow_eq_one.mpr ⟨n * n₀, Nat.mul_pos hn hn₀, ?_⟩
      rw [div_pow, pow_mul, hp, one_pow, mul_comm, pow_mul, hp₀, one_pow, div_one]
    · right
      apply hf
      rw [map_pre hmem, zero_div, map_zero]
  · funext r
    apply hf
    rw [Pi.smul_apply, smul_eq_mul, map_mul, map_pre hmem, F.map_pullProfile hroots hf,
      F.map_pullProfile hroots hf, h, h₀, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
    field_simp

theorem pull_signLaw (hf : Function.Injective f) : SignLaw F.pullPhase F.pullMagnitude := by
  intro d
  obtain ⟨b, hb⟩ := F.signLaw d
  refine ⟨b, fun s a => funext fun r => hf ?_⟩
  rw [Pi.smul_apply, smul_eq_mul, map_mul, map_signCharacter, F.map_pullProfile hroots hf,
    F.map_pullProfile hroots hf, congrFun (hb s a), Pi.smul_apply, smul_eq_mul]

/-- **A normal form pulled back along `f`.** If the image of `A` under an
embedding `f` that reaches every root of unity has a normal form `F`, then
`A` has the normal form with the same colours, bits, indices, twins,
Hadamard factor, couplings and phases (their preimages), the magnitudes
divided by the first one, and the scalar multiplied by its square. -/
noncomputable def pull (hf : Function.Injective f) : NormalForm A where
  bits := F.bits
  order := F.order
  twins := F.twins
  order_pos := F.order_pos
  twins_pos := F.twins_pos
  colour := F.colour
  scale := F.pullScale
  scale_ne_zero := by
    intro h
    have h' := congrArg f h
    rw [F.map_pullScale hroots, map_zero] at h'
    exact mul_ne_zero F.scale_ne_zero (pow_ne_zero 2 (F.magnitude_reduced.1 _)) h'
  coupling := F.pullCoupling
  coupling_ne_zero := by
    intro j h
    have h' := congrArg f h
    rw [F.map_pullCoupling hroots, map_zero] at h'
    exact F.coupling_ne_zero j h'
  coupling_pow_four_ne_one := by
    intro j h
    have h' := congrArg f h
    rw [map_pow, F.map_pullCoupling hroots, map_one] at h'
    exact F.coupling_pow_four_ne_one j h'
  hadamard := F.pullHadamard
  hadamard_isRootHadamard := by
    refine ⟨fun a b => ?_, fun a b => hf ?_⟩
    · rw [← isOfFinOrder_map_iff f hf, F.map_pullHadamard hroots]
      exact F.hadamard_isRootHadamard.1 a b
    · rw [map_sum]
      simp only [map_mul, map_inv₀, F.map_pullHadamard hroots]
      rw [F.hadamard_isRootHadamard.2 a b]
      split_ifs <;> simp
  hadamard_symm := fun a b => hf (by
    rw [F.map_pullHadamard hroots, F.map_pullHadamard hroots, F.hadamard_symm])
  magnitude := F.pullMagnitude
  magnitude_reduced := by
    have hc := F.magnitude_reduced.1 F.firstTwin
    refine ⟨fun k h => ?_, fun k l h => hf ?_⟩
    · have h' := congrArg f h
      rw [F.map_pullMagnitude hroots, map_zero] at h'
      exact div_ne_zero (F.magnitude_reduced.1 k) hc h'
    · rw [← isOfFinOrder_map_iff f hf, map_div₀, F.map_pullMagnitude hroots,
        F.map_pullMagnitude hroots, div_div_div_cancel_right₀ hc] at h
      rw [F.map_pullMagnitude hroots, F.map_pullMagnitude hroots, F.magnitude_reduced.2 k l h]
  phase := F.pullPhase
  phase_root := fun s a k => by
    rw [← isOfFinOrder_map_iff f hf, F.map_pullPhase hroots]
    exact F.phase_root s a k
  entry := by
    intro s a k s' a' k'
    apply hf
    rw [F.entry_map]
    simp only [map_mul, map_gridFactor, F.map_pullScale hroots, F.map_pullMagnitude hroots,
      F.map_pullPhase hroots, F.map_pullHadamard hroots, F.map_pullCoupling hroots]
    have hc := F.magnitude_reduced.1 F.firstTwin
    have : (fun j => F.coupling j) = F.coupling := rfl
    rw [this]
    field_simp
  profileLaw := F.pull_profileLaw hroots hf
  signLaw := F.pull_signLaw hroots hf

theorem map_pull_hadamard (hf : Function.Injective f) (a b) :
    f ((F.pull hroots hf).hadamard a b) = F.hadamard a b :=
  F.map_pullHadamard hroots a b

theorem map_pull_phase (hf : Function.Injective f) (s a k) :
    f ((F.pull hroots hf).phase s a k) = F.phase s a k :=
  F.map_pullPhase hroots s a k

/-- A normal form of the image of a block gives a normal form of the block. -/
theorem hasNormalForm_of_map (hf : Function.Injective f) {X : Type} {A : X → X → K}
    (h : HasNormalForm (fun x y => f (A x y))) : HasNormalForm A :=
  let ⟨F⟩ := h
  ⟨F.pull hroots hf⟩

end NormalForm

end Pull

/-- Every complex root of unity is the image of an algebraic number under any
embedding of the algebraic numbers into the complex numbers. -/
theorem exists_preimage_of_isOfFinOrder (f : Qbar →+* ℂ) (z : ℂ) (h : IsOfFinOrder z) :
    ∃ w, f w = z := by
  obtain ⟨n, hn, hp⟩ := isOfFinOrder_iff_pow_eq_one.mp h
  have : NeZero n := ⟨hn.ne'⟩
  have : NeZero (n : ℚ) := ⟨by exact_mod_cast hn.ne'⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot Qbar n
  obtain ⟨i, -, hi⟩ := (hζ.map_of_injective f.injective).eq_pow_of_pow_eq_one hp
  exact ⟨ζ ^ i, by rw [map_pow, hi]⟩

end SymPlGH.Paper
