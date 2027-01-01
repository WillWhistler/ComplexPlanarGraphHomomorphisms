module

public import SymPlGH.Core.Finite.FiniteUnitGramOrthogonalSplit
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.Module.ZMod
public import Mathlib.LinearAlgebra.Pi
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Batteries.Data.List.Count
public import Mathlib.Algebra.Group.TypeTags.Pointwise
public import Mathlib.Algebra.Order.Hom.TypeTags
public import Mathlib.Algebra.Order.Ring.Pow
public import Mathlib.Data.List.Indexes
public import Mathlib.Order.Int.LeastGreatest

/-!
# Additive residues of bounded root-valued characters

A primitive root identifies a multiplicative character killed by a
fixed modulus with an additive character into `ZMod` of that modulus.
This is the semantic residue map needed to project a mixed-order
primary pairing onto a selected unit Gram block.
-/

@[expose] public section

namespace SymPlGH.Core

open scoped Classical Matrix

/-- A character into the powers of one fixed primitive root has a
unique additive residue character modulo that root's order. -/
theorem exists_addHom_of_primitive_root_character
    {A K : Type*} [AddCommGroup A] [Field K]
    (m : ℕ) (hm : 0 < m)
    (root : K) (hroot : IsPrimitiveRoot root m)
    (character : A → K)
    (hzero : character 0 = 1)
    (hadd : ∀ x y,
      character (x + y) = character x * character y)
    (hpower : ∀ x, character x ^ m = 1) :
    ∃ residue : A →+ ZMod m,
      ∀ x, root ^ (residue x).val = character x := by
  classical
  letI : NeZero m := ⟨Nat.ne_of_gt hm⟩
  let index : A → ℕ := fun x =>
    Classical.choose
      (hroot.eq_pow_of_pow_eq_one (hpower x))
  have index_lt (x : A) : index x < m :=
    (Classical.choose_spec
      (hroot.eq_pow_of_pow_eq_one (hpower x))).1
  have index_pow (x : A) :
      root ^ index x = character x :=
    (Classical.choose_spec
      (hroot.eq_pow_of_pow_eq_one (hpower x))).2
  have index_zero : index 0 = 0 := by
    apply hroot.pow_inj (index_lt 0) hm
    simpa only [pow_zero, hzero] using index_pow 0
  have index_add (x y : A) :
      index (x + y) = (index x + index y) % m := by
    apply hroot.pow_inj (index_lt (x + y))
      (Nat.mod_lt _ hm)
    calc
      root ^ index (x + y) = character (x + y) :=
        index_pow (x + y)
      _ = character x * character y := hadd x y
      _ = root ^ (index x + index y) := by
        rw [pow_add, index_pow, index_pow]
      _ = root ^ ((index x + index y) % m) := by
        rw [hroot.eq_orderOf]
        exact (pow_mod_orderOf root _).symm
  let residue : A →+ ZMod m := {
    toFun := fun x => (index x : ZMod m)
    map_zero' := by
      simp [index_zero]
    map_add' := by
      intro x y
      simp [index_add, Nat.cast_add]
  }
  refine ⟨residue, ?_⟩
  intro x
  have hval : (residue x).val = index x := by
    simp [residue, ZMod.val_natCast, Nat.mod_eq_of_lt (index_lt x)]
  rw [hval]
  exact index_pow x

/-- A fixed right argument of a bounded bicharacter produces the
additive residue row used by a cyclic or two-generator Gram block. -/
theorem exists_pairing_residue_row
    {A K : Type*} [AddCommGroup A] [Field K]
    (m : ℕ) (hm : 0 < m)
    (root : K) (hroot : IsPrimitiveRoot root m)
    (pairing : A → A → K)
    (hzero : ∀ y, pairing 0 y = 1)
    (hadd : ∀ x z y,
      pairing (x + z) y = pairing x y * pairing z y)
    (hpower : ∀ x y, pairing x y ^ m = 1)
    (selected : A) :
    ∃ residue : A →+ ZMod m,
      ∀ x, root ^ (residue x).val = pairing x selected := by
  exact exists_addHom_of_primitive_root_character
    m hm root hroot (fun x => pairing x selected)
    (hzero selected)
    (fun x z => hadd x z selected)
    (fun x => hpower x selected)

/-- Every selected block generator gets a simultaneous additive
residue row. The resulting map is the `pairWithBlock` interface of
the unit-Gram orthogonal decomposition. -/
theorem exists_pairing_residue_block
    {A K : Type*} [AddCommGroup A] [Field K]
    (m : ℕ) (hm : 0 < m)
    (root : K) (hroot : IsPrimitiveRoot root m)
    (pairing : A → A → K)
    (hzero : ∀ y, pairing 0 y = 1)
    (hadd : ∀ x z y,
      pairing (x + z) y = pairing x y * pairing z y)
    (hpower : ∀ x y, pairing x y ^ m = 1)
    {r : ℕ} (selected : Fin r → A) :
    ∃ residue : A →+ (Fin r → ZMod m),
      ∀ x i, root ^ (residue x i).val =
        pairing x (selected i) := by
  classical
  let rows : (i : Fin r) → A →+ ZMod m := fun i =>
    Classical.choose
      (exists_pairing_residue_row m hm root hroot
        pairing hzero hadd hpower (selected i))
  have hrows (i : Fin r) (x : A) :
      root ^ (rows i x).val = pairing x (selected i) :=
    (Classical.choose_spec
      (exists_pairing_residue_row m hm root hroot
        pairing hzero hadd hpower (selected i))) x
  let residue : A →+ (Fin r → ZMod m) := {
    toFun := fun x i => rows i x
    map_zero' := by
      funext i
      exact map_zero (rows i)
    map_add' := by
      intro x y
      funext i
      exact map_add (rows i) x y
  }
  refine ⟨residue, ?_⟩
  intro x i
  exact hrows i x

/-- A primitive root separates exact residue classes. -/
theorem primitiveRoot_pow_val_injective
    {K : Type*} [Field K]
    (m : ℕ) (hm : 0 < m)
    (root : K) (hroot : IsPrimitiveRoot root m)
    (x y : ZMod m)
    (hpower : root ^ x.val = root ^ y.val) :
    x = y := by
  letI : NeZero m := ⟨Nat.ne_of_gt hm⟩
  apply ZMod.val_injective
  exact hroot.pow_inj (ZMod.val_lt x)
    (ZMod.val_lt y) hpower

/-- Printed root-power Gram entries on the selected generators
determine the full additive `ZMod` Gram equation. This is the
semantic law for the unit-Gram orthogonal split. -/
theorem pairing_residue_block_gram_of_generators
    {A K : Type*} [AddCommGroup A] [Field K]
    (m : ℕ) (hm : 0 < m)
    (root : K) (hroot : IsPrimitiveRoot root m)
    {r : ℕ} (selected : Fin r → A)
    (includeBlock : (Fin r → ZMod m) →+ A)
    (hinclude : ∀ j,
      includeBlock (Pi.single j 1) = selected j)
    (pairWithBlock : A →+ (Fin r → ZMod m))
    (pairing : A → A → K)
    (hpair : ∀ x i,
      root ^ (pairWithBlock x i).val =
        pairing x (selected i))
    (gram : Matrix (Fin r) (Fin r) (ZMod m))
    (hgram : ∀ i j,
      root ^ (gram i j).val =
        pairing (selected j) (selected i)) :
    ∀ coefficients,
      pairWithBlock (includeBlock coefficients) =
        gram *ᵥ coefficients := by
  classical
  let f : (Fin r → ZMod m) →ₗ[ZMod m]
      (Fin r → ZMod m) :=
    (pairWithBlock.comp includeBlock).toZModLinearMap m
  let g : (Fin r → ZMod m) →ₗ[ZMod m]
      (Fin r → ZMod m) := gram.mulVecLin
  have hunit (j : Fin r) :
      f (Pi.single j 1) = g (Pi.single j 1) := by
    change pairWithBlock
        (includeBlock (Pi.single j 1)) =
      gram *ᵥ Pi.single j 1
    rw [hinclude, Matrix.mulVec_single_one]
    funext i
    apply primitiveRoot_pow_val_injective
      m hm root hroot
    rw [hpair, Matrix.col_apply, hgram]
  have hfg : f = g := by
    apply LinearMap.pi_ext
    intro j x
    have hsingle :
        Pi.single j x =
          x • (Pi.single j (1 : ZMod m)) := by
      ext k
      by_cases hkj : k = j
      · subst k
        simp
      · simp [hkj]
    rw [hsingle, map_smul, map_smul, hunit]
  intro coefficients
  exact LinearMap.congr_fun hfg coefficients

/-- A multiplicative character that is one on the selected block
generators is one on the whole printed block. -/
theorem character_one_on_finite_zmod_block
    {A K : Type*} [AddCommGroup A] [Field K]
    (m : ℕ) (hm : 0 < m) {r : ℕ}
    (selected : Fin r → A)
    (includeBlock : (Fin r → ZMod m) →+ A)
    (hinclude : ∀ j,
      includeBlock (Pi.single j 1) = selected j)
    (character : A → K)
    (hzero : character 0 = 1)
    (hadd : ∀ x y,
      character (x + y) = character x * character y)
    (hone : ∀ j, character (selected j) = 1)
    (coefficients : Fin r → ZMod m) :
    character (includeBlock coefficients) = 1 := by
  classical
  letI : NeZero m := ⟨Nat.ne_of_gt hm⟩
  have hnsmul (n : ℕ) (a : A) :
      character (n • a) = character a ^ n := by
    induction n with
    | zero => simp [hzero]
    | succ n ih =>
        rw [succ_nsmul, hadd, ih, pow_succ]
  have hsingle (j : Fin r) :
      character
          (includeBlock (Pi.single j (coefficients j))) =
        1 := by
    have hword : Pi.single j (coefficients j) =
        (coefficients j).val •
          (Pi.single j (1 : ZMod m) :
            Fin r → ZMod m) := by
      ext i
      by_cases h : i = j
      · subst i
        simp
      · simp [h]
    rw [hword, map_nsmul, hnsmul, hinclude,
      hone, one_pow]
  have hsum (s : Finset (Fin r)) :
      character
          (∑ j ∈ s,
            includeBlock (Pi.single j (coefficients j))) =
        1 := by
    induction s using Finset.induction_on with
    | empty => simp [hzero]
    | @insert j s hnot ih =>
        rw [Finset.sum_insert hnot, hadd, hsingle, ih,
          one_mul]
  have hdecomp : coefficients =
      ∑ j : Fin r, Pi.single j (coefficients j) := by
    funext i
    simp
  rw [hdecomp, map_sum]
  exact hsum Finset.univ

/-- Vanishing of the printed residue row makes the corresponding
ambient element orthogonal to every coefficient word in the block. -/
theorem pairing_one_on_block_of_residue_zero
    {A K : Type*} [AddCommGroup A] [Field K]
    (m : ℕ) (hm : 0 < m)
    (root : K)
    {r : ℕ} (selected : Fin r → A)
    (includeBlock : (Fin r → ZMod m) →+ A)
    (hinclude : ∀ j,
      includeBlock (Pi.single j 1) = selected j)
    (pairing : A → A → K)
    (hzeroRight : ∀ x, pairing x 0 = 1)
    (haddRight : ∀ x y z,
      pairing x (y + z) = pairing x y * pairing x z)
    (pairWithBlock : A →+ (Fin r → ZMod m))
    (hpair : ∀ x i,
      root ^ (pairWithBlock x i).val =
        pairing x (selected i))
    (v : A) (hv : pairWithBlock v = 0)
    (coefficients : Fin r → ZMod m) :
    pairing v (includeBlock coefficients) = 1 := by
  apply character_one_on_finite_zmod_block
    m hm selected includeBlock hinclude
    (fun y => pairing v y)
    (hzeroRight v)
    (fun y z => haddRight v y z)
  intro j
  have hzero : pairWithBlock v j = 0 := by
    simp only [hv, Pi.zero_apply]
  rw [← hpair v j, hzero]
  simp

/-- If the ambient pairing detects zero, its restriction to the
orthogonal remainder of a unit printed block also detects zero.
This is the nondegeneracy invariant for repeated mixed-order splits. -/
theorem unitGram_residue_kernel_nondegenerate
    {A K : Type*} [AddCommGroup A] [Field K]
    (m : ℕ) (hm : 0 < m)
    (root : K)
    {r : ℕ} (selected : Fin r → A)
    (includeBlock : (Fin r → ZMod m) →+ A)
    (hinclude : ∀ j,
      includeBlock (Pi.single j 1) = selected j)
    (pairWithBlock : A →+ (Fin r → ZMod m))
    (pairing : A → A → K)
    (hzeroRight : ∀ x, pairing x 0 = 1)
    (haddRight : ∀ x y z,
      pairing x (y + z) = pairing x y * pairing x z)
    (hpair : ∀ x i,
      root ^ (pairWithBlock x i).val =
        pairing x (selected i))
    (gram : Matrix (Fin r) (Fin r) (ZMod m))
    (hunit : IsUnit gram)
    (hgramLaw : ∀ coefficients,
      pairWithBlock (includeBlock coefficients) =
        gram *ᵥ coefficients)
    (hdetect : ∀ v : A,
      (∀ w : A, pairing v w = 1) → v = 0) :
    ∀ v : pairWithBlock.ker,
      (∀ w : pairWithBlock.ker,
        pairing v.val w.val = 1) → v = 0 := by
  intro v hv
  apply Subtype.ext
  apply hdetect v.val
  intro ambient
  obtain ⟨parts, ⟨hambient, hkernel⟩, -⟩ :=
    unitGram_orthogonal_decomposition
      gram hunit includeBlock pairWithBlock
      hgramLaw ambient
  rcases parts with ⟨coefficients, remainder⟩
  rw [hambient, haddRight]
  have hblock :
      pairing v.val (includeBlock coefficients) = 1 :=
    pairing_one_on_block_of_residue_zero
      m hm root selected includeBlock hinclude
      pairing hzeroRight haddRight pairWithBlock
      hpair v.val v.property coefficients
  have hrem : pairing v.val remainder = 1 :=
    hv ⟨remainder, hkernel⟩
  rw [hblock, hrem, one_mul]

end SymPlGH.Core
