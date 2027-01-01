module

public import SymPlGH.Bridge.FiniteNetworkCyclic.FiniteNetworkCyclicSmithContract
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Group.Submonoid.Finite
public import Mathlib.Algebra.GroupWithZero.Units.Equiv
public import Mathlib.Algebra.Order.Interval.Finset.SuccPred
public import Mathlib.Logic.Equiv.Sigma

/-!
# Typed affine span of a printed cyclic Smith coset

The checked Smith/CRT solver prints a canonical numeric offset and
generator words. This module interprets those words as vectors over
the fixed cyclic ring. Its membership predicate is exactly the
offset plus the range of the additive generator map. The printed
generators may be dependent; no basis claim is made.
-/

@[expose] public section

namespace SymPlGH.Bridge.FiniteNetworkCyclicSmith

open scoped Classical BigOperators

/-- Canonical numeric word read as a vector over the fixed ring.
Defaulted indexing makes the conversion total. -/
def cosetTypedVector (modulus width : ℕ) (word : List ℕ) :
    Fin width → ZMod modulus :=
  fun coordinate => (word[coordinate.val]?.getD 0 : ZMod modulus)

/-- One printed generator, interpreted as a typed cyclic vector. -/
def cosetTypedGenerator (modulus : ℕ) (coset : CosetWord)
    (generator : Fin coset.2.2.length) :
    Fin coset.1 → ZMod modulus :=
  cosetTypedVector modulus coset.1
    (coset.2.2[generator.val]?.getD [])

/-- Additive combinations of the complete printed generator list.
The coefficient carrier has exactly one coordinate per printed word. -/
def cosetTypedGeneratorHom (modulus : ℕ) (coset : CosetWord) :
    (Fin coset.2.2.length → ZMod modulus) →+
      (Fin coset.1 → ZMod modulus) where
  toFun coefficients := fun coordinate =>
    ∑ generator : Fin coset.2.2.length,
      coefficients generator *
        cosetTypedGenerator modulus coset generator coordinate
  map_zero' := by
    funext coordinate
    simp
  map_add' := by
    intro left right
    funext coordinate
    simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]

private theorem list_range_sum_eq_fin_sum
    {M : Type*} [AddCommMonoid M] (f : ℕ → M) (n : ℕ) :
    ((List.range n).map f).sum =
      ∑ i : Fin n, f i.val := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [List.range_succ, List.map_append, List.sum_append]
      simp only [List.map_singleton, List.sum_singleton]
      rw [Fin.sum_univ_castSucc]
      simpa only [Fin.val_castSucc, Fin.val_last] using
        congrArg (fun x => x + f n) ih

private theorem canonical_nat_eq_of_zmod_eq
    (modulus left right : ℕ) [NeZero modulus]
    (hleft : left < modulus) (hright : right < modulus)
    (heq : (left : ZMod modulus) = (right : ZMod modulus)) :
    left = right := by
  have hval := congrArg ZMod.val heq
  simpa only [ZMod.val_natCast_of_lt hleft,
    ZMod.val_natCast_of_lt hright] using hval

/-- For canonical numeric labels, Smith coset membership is exactly
the affine range of the typed additive generator map. This retains
the whole coefficient space even when the printed generators have
relations. -/
theorem cosetContains_iff_typedAffineRange
    (modulus : ℕ) (coset : CosetWord)
    (hvalid : CosetValid modulus coset)
    (labels : List ℕ)
    (hlength : labels.length = coset.1)
    (hcanonical : ∀ value ∈ labels, value < modulus) :
    CosetContains modulus coset labels ↔
      ∃ coefficients : Fin coset.2.2.length → ZMod modulus,
        cosetTypedVector modulus coset.1 labels =
          cosetTypedVector modulus coset.1 coset.2.1 +
            cosetTypedGeneratorHom modulus coset coefficients := by
  letI : NeZero modulus := ⟨Nat.ne_of_gt hvalid.1⟩
  constructor
  · rintro ⟨_, _, _, coefficientWord, hcoeffLength, _, hcoordinate⟩
    refine ⟨fun generator =>
      (coefficientWord[generator.val]?.getD 0 : ZMod modulus), ?_⟩
    funext coordinate
    have hcast := congrArg (fun value : ℕ =>
      (value : ZMod modulus)) (hcoordinate coordinate)
    simp only [ZMod.natCast_mod, Nat.cast_add,
      Nat.cast_list_sum, List.map_map, Function.comp_def,
      Nat.cast_mul] at hcast
    rw [list_range_sum_eq_fin_sum] at hcast
    exact hcast
  · rintro ⟨coefficients, hvector⟩
    let coefficientWord : List ℕ :=
      List.ofFn fun generator : Fin coset.2.2.length =>
        (coefficients generator).val
    have hcoeffLength : coefficientWord.length =
        coset.2.2.length := by simp [coefficientWord]
    have hcoeffCanonical : ∀ value ∈ coefficientWord,
        value < modulus := by
      intro value hvalue
      obtain ⟨generator, rfl⟩ := List.mem_ofFn.mp hvalue
      exact ZMod.val_lt _
    refine ⟨hvalid, hlength, hcanonical, coefficientWord,
      hcoeffLength, hcoeffCanonical, ?_⟩
    intro coordinate
    have hlabelIndex : coordinate.val < labels.length := by
      rw [hlength]
      exact coordinate.isLt
    have hlabelBound : labels[coordinate.val]?.getD 0 < modulus := by
      rw [List.getElem?_eq_getElem hlabelIndex]
      exact hcanonical _ (List.getElem_mem hlabelIndex)
    let printedSum : ℕ :=
      ((List.range coset.2.2.length).map fun generator =>
        (coefficientWord[generator]?.getD 0) *
          (coset.2.2[generator]?.getD []).getD coordinate.val 0).sum
    have hrightBound :
        ((coset.2.1[coordinate.val]?.getD 0) + printedSum) %
          modulus < modulus := Nat.mod_lt _ hvalid.1
    change labels[coordinate.val]?.getD 0 =
      ((coset.2.1[coordinate.val]?.getD 0) + printedSum) %
        modulus
    apply canonical_nat_eq_of_zmod_eq modulus _ _
      hlabelBound hrightBound
    have hcast := congrFun hvector coordinate
    simp only [cosetTypedVector, Pi.add_apply,
      cosetTypedGeneratorHom, AddMonoidHom.coe_mk,
      ZeroHom.coe_mk, cosetTypedGenerator] at hcast
    have hcoeff (generator : Fin coset.2.2.length) :
        (coefficientWord[generator.val]?.getD 0 : ZMod modulus) =
          coefficients generator := by
      simp [coefficientWord]
    have hsum : (printedSum : ZMod modulus) =
        ∑ generator : Fin coset.2.2.length,
          coefficients generator *
            (((coset.2.2[generator.val]?.getD []).getD
              coordinate.val 0 : ℕ) : ZMod modulus) := by
      dsimp [printedSum]
      rw [Nat.cast_list_sum]
      simp only [List.map_map, Function.comp_def, Nat.cast_mul]
      rw [list_range_sum_eq_fin_sum]
      apply Finset.sum_congr rfl
      intro generator _
      rw [hcoeff]
    simpa only [List.getD, ZMod.natCast_mod,
      Nat.cast_add, hsum] using hcast

end SymPlGH.Bridge.FiniteNetworkCyclicSmith
