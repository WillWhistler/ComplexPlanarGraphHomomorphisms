module

public import SymPlGH.Evaluation.Odd.Record.Core.CoreWtSites

/-!
# The segment of the word tables of all the island cores in the further definitions

Lemma 14.36, with Section 12.

The segment of the word tables of the island cores is one segment at the keys of all the cores, the keys of each core
followed by one key without letters. Placed in the further definitions after the earlier parts, it is placed at its
start (`coreWtPlaced_of_eq`), and the part at the keys of one core is placed after the keys of the earlier cores
(`coreWtPlaced_core`), within the segment (`coreWtCore_end_le`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open SymPlGH SymPlGH.Core
open SymPlGH.Evaluation.Summation (FoldDefs)

section Place

variable {r : ℕ} {κ : Type} (mW cnt nt : ℕ) (mOf : κ → ℕ) (bF bG : κ → ℕ → ℕ) (tab : κ → ℕ → ℕ)

/-- **A segment written at `b` is placed there**: the definitions before it are `b` many. -/
theorem coreWtPlaced_of_eq {pre A B : FoldDefs r} {keys : List κ} {b : ℕ}
    (hpre : pre = A ++ coreWtDefs (r := r) mW cnt nt mOf bF bG tab keys b ++ B) (hA : A.length = b) :
    CoreWtPlaced pre mW cnt nt mOf bF bG tab keys b := by
  intro j hj
  rw [hpre, List.append_assoc, List.getElem?_append_right (by omega), hA, Nat.add_sub_cancel_left,
    List.getElem?_append_left hj]

/-- The keys of the cores are those of the earlier cores, of the core at `i` and of the later cores. -/
theorem flatMap_split {X : Type} (f : X → List κ) (cores : List X) {i : ℕ} (hi : i < cores.length) :
    cores.flatMap f = (cores.take i).flatMap f ++ f cores[i] ++ (cores.drop (i + 1)).flatMap f := by
  have h := List.take_append_drop i cores
  rw [List.drop_eq_getElem_cons hi] at h
  conv_lhs => rw [← h]
  rw [List.flatMap_append, List.flatMap_cons, List.append_assoc]

/-- **The part of the segment at the keys of one core** is placed after the keys of the earlier cores. -/
theorem coreWtPlaced_core {pre : FoldDefs r} {X : Type} (f : X → List κ) (cores : List X) {b : ℕ}
    (hpre : CoreWtPlaced pre mW cnt nt mOf bF bG tab (cores.flatMap f) b) {i : ℕ} (hi : i < cores.length) :
    CoreWtPlaced pre mW cnt nt mOf bF bG tab (f cores[i])
      (b + ((cores.take i).flatMap f).length * coreWtWidth mW nt) := by
  rw [flatMap_split f cores hi] at hpre
  exact CoreWtPlaced.of_append mW cnt nt mOf bF bG tab hpre

/-- **The part at the keys of one core ends within the segment.** -/
theorem coreWtCore_end_le {X : Type} (f : X → List κ) (cores : List X) {i : ℕ} (hi : i < cores.length) (b : ℕ) :
    b + ((cores.take i).flatMap f).length * coreWtWidth mW nt + (f cores[i]).length * coreWtWidth mW nt ≤
      b + (coreWtDefs (r := r) mW cnt nt mOf bF bG tab (cores.flatMap f) b).length := by
  rw [length_coreWtDefs, flatMap_split f cores hi, List.length_append, List.length_append, Nat.add_mul, Nat.add_mul]
  omega

end Place

end SymPlGH.Evaluation.Odd.Record
