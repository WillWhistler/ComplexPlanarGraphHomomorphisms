module

public import Mathlib.InformationTheory.Hamming
public import Mathlib.Data.Fintype.BigOperators
public import Batteries.Control.ForInStep.Lemmas
public import Batteries.Control.Lemmas
public import Batteries.Data.BinomialHeap.Basic
public import Batteries.Data.List.Pairwise
public import Batteries.Data.UInt
public import Batteries.Lean.HashSet
public import Batteries.Lean.Meta.DiscrTree
public import Batteries.Lean.Meta.Inaccessible
public import Batteries.Lean.PersistentHashSet
public import Batteries.Linter.Misc
public import Batteries.Linter.Simp
public import Batteries.Tactic.Alias
public import Mathlib.Algebra.BigOperators.Group.Finset.Indicator
public import Mathlib.Algebra.FiniteSupport.Basic
public import Mathlib.Algebra.Group.Action.FunLike
public import Mathlib.Algebra.GroupWithZero.Pointwise.Set.Basic
public import Mathlib.Algebra.Module.End
public import Mathlib.Algebra.Module.FunLike
public import Mathlib.Algebra.Order.Group.Pointwise.CompleteLattice
public import Mathlib.Algebra.Order.GroupWithZero.Action.Synonym
public import Mathlib.Algebra.Order.Ring.Pow
public import Mathlib.Algebra.Ring.Semiconj
public import Mathlib.Control.Applicative
public import Mathlib.Data.Fintype.Order
public import Mathlib.Data.Int.DivMod
public import Mathlib.Data.List.Enum
public import Mathlib.Data.List.Flatten
public import Mathlib.Logic.Equiv.Sigma
public import Mathlib.Order.Filter.AtTopBot.Map
public import Mathlib.Order.Int.LeastGreatest
public import Mathlib.Order.UpperLower.Fibration
public import Mathlib.Tactic.AdaptationNote
public import Mathlib.Tactic.Basify.Attr
public import Mathlib.Tactic.DSimpPercent
public import Mathlib.Tactic.InferParam
public import Mathlib.Tactic.IrreducibleDef
public import Mathlib.Tactic.TypeStar
public import Mathlib.Topology.WithTopology

@[expose] public section

attribute [local simp] Function.swap

/-!
# Isomorphisms of Boolean cubes

Section 40 and Section 47. The words of a presentation
form the Boolean cube on its axes: two words are adjacent when they differ in
exactly one bit (Hamming distance one). A bijection between two cubes that
preserves adjacency in both directions preserves the Hamming distance, and is
an axis permutation followed by a translation: there are `π` and `t` with
`φ s = (s ∘ π⁻¹) xor t`. The bit `j` of a word `s` is read from distances
alone: it is set exactly when `s` is closer to the unit word at `j` than to
the zero word.
-/

namespace SymPlGH.Paper.Choices

variable {E F : Type} [Fintype E] [DecidableEq E] [Fintype F] [DecidableEq F]

/-- The word `s` with the bit `j` flipped. -/
def flipBit (s : E → Bool) (j : E) : E → Bool := Function.update s j (!s j)

omit [Fintype E] in
theorem flipBit_self (s : E → Bool) (j : E) : flipBit s j j = !s j :=
  Function.update_self _ _ _

omit [Fintype E] in
theorem flipBit_of_ne (s : E → Bool) {j i : E} (h : i ≠ j) : flipBit s j i = s i :=
  Function.update_of_ne h _ _

/-- The Hamming distance split at one coordinate. -/
theorem hammingDist_split (w v : E → Bool) (j : E) :
    hammingDist w v = (if w j = v j then 0 else 1) +
      ((Finset.univ.erase j).filter fun i => w i ≠ v i).card := by
  unfold hammingDist
  rw [Finset.card_filter, Finset.card_filter, ← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
  congr 1
  by_cases h : w j = v j <;> simp [h]

theorem erase_filter_flipBit (w v : E → Bool) (j : E) :
    ((Finset.univ.erase j).filter fun i => w i ≠ flipBit v j i) =
      (Finset.univ.erase j).filter fun i => w i ≠ v i :=
  Finset.filter_congr fun i hi => by rw [flipBit_of_ne v (Finset.ne_of_mem_erase hi)]

/-- Flipping a bit on which `w` and `v` agree moves `v` one step away from `w`. -/
theorem hammingDist_flipBit_of_eq {w v : E → Bool} {j : E} (h : w j = v j) :
    hammingDist w (flipBit v j) = hammingDist w v + 1 := by
  rw [hammingDist_split w (flipBit v j) j, hammingDist_split w v j, erase_filter_flipBit,
    flipBit_self]
  cases hv : v j <;> cases hw : w j <;> simp_all <;> omega

/-- Flipping a bit on which `w` and `v` differ moves `v` one step towards `w`. -/
theorem hammingDist_flipBit_of_ne {w v : E → Bool} {j : E} (h : w j ≠ v j) :
    hammingDist w (flipBit v j) + 1 = hammingDist w v := by
  rw [hammingDist_split w (flipBit v j) j, hammingDist_split w v j, erase_filter_flipBit,
    flipBit_self]
  cases hv : v j <;> cases hw : w j <;> simp_all <;> omega

theorem hammingDist_flipBit_self (v : E → Bool) (j : E) : hammingDist v (flipBit v j) = 1 := by
  rw [hammingDist_flipBit_of_eq rfl, hammingDist_self]

/-- The bit `j` of `w` differs from that of `v` exactly when flipping it
brings `v` closer to `w`. -/
theorem flipBit_lt_iff (w v : E → Bool) (j : E) :
    hammingDist w (flipBit v j) < hammingDist w v ↔ w j ≠ v j := by
  by_cases h : w j = v j
  · rw [hammingDist_flipBit_of_eq h]
    simp only [h, ne_eq, not_true_eq_false, iff_false]
    omega
  · have := hammingDist_flipBit_of_ne h
    simp only [h, ne_eq, not_false_eq_true, iff_true]
    omega

/-- Adjacent words differ by one flipped bit. -/
theorem exists_eq_flipBit {w v : E → Bool} (h : hammingDist w v = 1) :
    ∃ k, w = flipBit v k := by
  unfold hammingDist at h
  obtain ⟨k, hk⟩ := Finset.card_eq_one.mp h
  have mem : ∀ i, w i ≠ v i ↔ i = k := fun i => by
    have := Finset.ext_iff.mp hk i
    simpa using this
  refine ⟨k, funext fun i => ?_⟩
  by_cases hi : i = k
  · subst hi
    rw [flipBit_self]
    have := (mem i).2 rfl
    cases hw : w i <;> cases hv : v i <;> simp_all
  · rw [flipBit_of_ne v hi]
    by_contra hne
    exact hi ((mem i).1 hne)

omit [DecidableEq F] in
/-- A map sending adjacent words to adjacent words does not increase the
Hamming distance. -/
theorem hammingDist_map_le (f : (E → Bool) → (F → Bool))
    (adj : ∀ s s', hammingDist s s' = 1 → hammingDist (f s) (f s') = 1) :
    ∀ k s s', hammingDist s s' ≤ k → hammingDist (f s) (f s') ≤ k := by
  intro k
  induction k with
  | zero =>
      intro s s' h
      have : s = s' := hammingDist_eq_zero.mp (Nat.le_zero.mp h)
      subst this
      simp
  | succ k ih =>
      intro s s' h
      by_cases e : s = s'
      · subst e
        simp
      · obtain ⟨j, hj⟩ := Function.ne_iff.mp e
        have h1 := hammingDist_flipBit_of_ne hj
        have h2 := ih s (flipBit s' j) (by omega)
        have h3 := adj (flipBit s' j) s' (by
          rw [hammingDist_comm]
          exact hammingDist_flipBit_self s' j)
        have h4 := hammingDist_triangle (f s) (f (flipBit s' j)) (f s')
        omega

/-- A bijection of Boolean cubes preserving adjacency in both directions is a
Hamming isometry. -/
theorem hammingDist_eq_of_adj (φ : (E → Bool) ≃ (F → Bool))
    (adj : ∀ s s', hammingDist (φ s) (φ s') = 1 ↔ hammingDist s s' = 1) (s s' : E → Bool) :
    hammingDist (φ s) (φ s') = hammingDist s s' := by
  apply le_antisymm
  · exact hammingDist_map_le φ (fun s s' h => (adj s s').mpr h) _ s s' le_rfl
  · have := hammingDist_map_le φ.symm (fun w w' h => by
      apply (adj (φ.symm w) (φ.symm w')).mp
      simpa using h) _ (φ s) (φ s') le_rfl
    simpa using this

/-- A Hamming isometry between Boolean cubes is an axis permutation followed
by a translation: the bit `π j` of `φ s` is the bit `j` of `s` plus the bit
`π j` of `t = φ 0`. -/
theorem exists_perm_translation_of_isometry (φ : (E → Bool) ≃ (F → Bool))
    (iso : ∀ s s', hammingDist (φ s) (φ s') = hammingDist s s') :
    ∃ (π : E ≃ F) (t : F → Bool), ∀ s j, φ s (π j) = xor (s j) (t (π j)) := by
  set o : E → Bool := fun _ => false with ho
  set t := φ o with ht
  have unit : ∀ j, ∃ k, φ (flipBit o j) = flipBit t k := fun j =>
    exists_eq_flipBit (by
      rw [ht, iso, hammingDist_comm]
      exact hammingDist_flipBit_self o j)
  choose π0 hπ0 using unit
  have inj : Function.Injective π0 := by
    intro j j' h
    have same : flipBit o j = flipBit o j' := φ.injective (by rw [hπ0, hπ0, h])
    by_contra hne
    have := congrFun same j
    rw [flipBit_self, flipBit_of_ne o hne] at this
    simp [ho] at this
  have card : Fintype.card E = Fintype.card F := by
    have := Fintype.card_congr φ
    simp only [Fintype.card_fun, Fintype.card_bool] at this
    exact Nat.pow_right_injective (le_refl 2) this
  have bij : Function.Bijective π0 :=
    (Fintype.bijective_iff_injective_and_card π0).mpr ⟨inj, card⟩
  refine ⟨Equiv.ofBijective π0 bij, t, fun s j => ?_⟩
  change φ s (π0 j) = xor (s j) (t (π0 j))
  have e : hammingDist (φ s) (flipBit t (π0 j)) < hammingDist (φ s) t ↔
      hammingDist s (flipBit o j) < hammingDist s o := by
    rw [← hπ0 j, iso, ht, iso]
  have key := (flipBit_lt_iff (φ s) t (π0 j)).symm.trans (e.trans (flipBit_lt_iff s o j))
  simp only [ho] at key
  cases h3 : s j <;> cases h2 : t (π0 j) <;> cases h1 : φ s (π0 j) <;> simp_all

/-- Section 47: a bijection of Boolean cubes preserving adjacency in both
directions is an axis permutation followed by a translation. -/
theorem exists_perm_translation_of_adj (φ : (E → Bool) ≃ (F → Bool))
    (adj : ∀ s s', hammingDist (φ s) (φ s') = 1 ↔ hammingDist s s' = 1) :
    ∃ (π : E ≃ F) (t : F → Bool), ∀ s, φ s = fun j' => xor (s (π.symm j')) (t j') := by
  obtain ⟨π, t, h⟩ := exists_perm_translation_of_isometry φ (hammingDist_eq_of_adj φ adj)
  refine ⟨π, t, fun s => funext fun j' => ?_⟩
  have := h s (π.symm j')
  simpa using this

omit [Fintype E] [Fintype F] in
/-- A translated permutation of the cube carries the flip of the bit `j` to the
flip of the bit `π j`. -/
theorem translate_flipBit (π : E ≃ F) (t : F → Bool) (s : E → Bool) (j : E) :
    (fun j' => xor (flipBit s j (π.symm j')) (t j')) =
      flipBit (fun j' => xor (s (π.symm j')) (t j')) (π j) := by
  funext j'
  by_cases h : j' = π j
  · subst h
    simp only [Equiv.symm_apply_apply, flipBit_self]
    cases s j <;> cases t (π j) <;> rfl
  · have h' : π.symm j' ≠ j := fun e => h (by rw [← e, Equiv.apply_symm_apply])
    rw [flipBit_of_ne s h', flipBit_of_ne _ h]

end SymPlGH.Paper.Choices
