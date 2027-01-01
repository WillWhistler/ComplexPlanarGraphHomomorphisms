module

public import SymPlGH.Core.TernaryRelationClosure
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Finset.Card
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
public import Mathlib.Data.List.Enum
public import Mathlib.Data.List.Flatten
public import Mathlib.Tactic.Basify.Attr
public import Mathlib.Tactic.TypeStar

/-!
# Saturate a fixed alphabet of quotient labels

Each round keeps the existing labels and adds all ternary
combinations. An unsaturated round introduces a label, so
the size of the alphabet bounds the number of rounds.
-/

@[expose] public section

namespace SymPlGH.Core

variable {Q : Type*} [DecidableEq Q]

/-- One round of the closure on an explicitly finite set. -/
def ternaryLabelRound (operation : Q → Q → Q → Q) (seeds : Finset Q) : Finset Q :=
  seeds ∪ (seeds.product (seeds.product seeds)).image fun t => operation t.1 t.2.1 t.2.2

/-- After one round of the ternary closure, `q` is reached exactly when it is a seed or the value
    of the operation on three seeds. -/
theorem mem_ternaryLabelRound_iff (operation : Q → Q → Q → Q) (seeds : Finset Q) (q : Q) :
    q ∈ ternaryLabelRound operation seeds ↔ q ∈ seeds ∨
      ∃ a ∈ seeds, ∃ b ∈ seeds, ∃ c ∈ seeds, operation a b c = q := by
  rw [ternaryLabelRound, Finset.mem_union, Finset.mem_image]
  constructor
  · rintro (old | ⟨⟨a,b,c⟩,live,rfl⟩)
    · exact Or.inl old
    · rcases Finset.mem_product.mp live with ⟨ha, tail⟩
      rcases Finset.mem_product.mp tail with ⟨hb,hc⟩
      exact Or.inr ⟨a,ha,b,hb,c,hc,rfl⟩
  · rintro (old | ⟨a,ha,b,hb,c,hc,rfl⟩)
    · exact Or.inl old
    · exact Or.inr ⟨(a,b,c), Finset.mem_product.mpr ⟨ha,Finset.mem_product.mpr ⟨hb,hc⟩⟩,rfl⟩

/-- The labels reachable in a supplied number of simultaneous rounds. -/
def ternaryLabelRounds (operation : Q → Q → Q → Q) (seeds : Finset Q) : ℕ → Finset Q
  | 0 => seeds
  | n+1 => ternaryLabelRound operation (ternaryLabelRounds operation seeds n)

/-- The label rounds increase. -/
theorem ternaryLabelRounds_mono (operation : Q → Q → Q → Q) (seeds : Finset Q) :
    Monotone (ternaryLabelRounds operation seeds) := by
  apply monotone_nat_of_le_succ
  intro n q live
  exact (mem_ternaryLabelRound_iff _ _ _).mpr (Or.inl live)

private theorem ternaryLabelRounds_eq_of_stable (operation : Q → Q → Q → Q) (seeds : Finset Q)
    (n : ℕ) (stable : ternaryLabelRounds operation seeds (n+1) = ternaryLabelRounds operation seeds n)
    (m : ℕ) (later : n ≤ m) :
    ternaryLabelRounds operation seeds m = ternaryLabelRounds operation seeds n := by
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le later
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [Nat.add_succ, ternaryLabelRounds, ih (Nat.le_add_right _ _)]
    exact stable

/-- The label rounds stabilise after as many rounds as there are labels. -/
theorem ternaryLabelRounds_card_stable [Fintype Q] (operation : Q → Q → Q → Q) (seeds : Finset Q) :
    ternaryLabelRounds operation seeds (Fintype.card Q+1) =
      ternaryLabelRounds operation seeds (Fintype.card Q) := by
  let sequence := ternaryLabelRounds operation seeds
  let limit := Fintype.card Q
  by_contra unstable
  have different (n : ℕ) (within : n ≤ limit) : sequence n ≠ sequence (n+1) := by
    intro same
    apply unstable
    exact (ternaryLabelRounds_eq_of_stable operation seeds n same.symm (limit+1) (by omega)).trans
      (ternaryLabelRounds_eq_of_stable operation seeds n same.symm limit within).symm
  have size (n : ℕ) (within : n ≤ limit+1) : n ≤ (sequence n).card := by
    induction n with
    | zero => exact Nat.zero_le _
    | succ n ih =>
      have grows : sequence n ⊂ sequence (n+1) :=
        Finset.ssubset_iff_subset_ne.mpr
          ⟨ternaryLabelRounds_mono operation seeds (Nat.le_succ _),different n (by omega)⟩
      exact (ih (by omega)).trans_lt (Finset.card_lt_card grows)
  have cap := Finset.card_le_univ (sequence (limit+1))
  have above := size (limit+1) le_rfl
  change (sequence (limit+1)).card ≤ limit at cap
  omega

/-- The fixed number of rounds computes the least ternary closure,
including for empty seed tables and the empty alphabet. -/
theorem mem_ternaryLabelRounds_card_iff [Fintype Q] (operation : Q → Q → Q → Q) (seeds : Finset Q) (q : Q) :
    q ∈ ternaryLabelRounds operation seeds (Fintype.card Q) ↔
      TernaryClosure operation (fun i => i ∈ seeds) q := by
  constructor
  · have includeAt (n : ℕ) (i : Q) (mem : i ∈ ternaryLabelRounds operation seeds n) :
        TernaryClosure operation (fun x => x ∈ seeds) i := by
      induction n generalizing i with
      | zero => exact .of_seed mem
      | succ n ih =>
        rw [ternaryLabelRounds, mem_ternaryLabelRound_iff] at mem
        rcases mem with live | ⟨a,ha,b,hb,c,hc,rfl⟩
        · exact ih i live
        · exact .combine (ih a ha) (ih b hb) (ih c hc)
    exact includeAt _ q
  · intro generated
    induction generated with
    | of_seed seed => exact ternaryLabelRounds_mono operation seeds (Nat.zero_le _) seed
    | combine _ _ _ a b c =>
      rw [← ternaryLabelRounds_card_stable operation seeds, ternaryLabelRounds, mem_ternaryLabelRound_iff]
      exact Or.inr ⟨_,a,_,b,_,c,rfl⟩

end SymPlGH.Core
