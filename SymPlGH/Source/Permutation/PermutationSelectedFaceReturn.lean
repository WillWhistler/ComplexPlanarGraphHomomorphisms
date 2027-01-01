module

public import SymPlGH.Source.Permutation.PermutationSelectedReturn
public import SymPlGH.Source.FinRotateFirstReturn

/-!
# Rotation and face returns after removing unpaired darts

When a pairing fixes the discarded positions, a face walk first
uses its surviving mate, then follows the same rotation segment
until its next surviving point. A removed position follows ordinary
rotation until it reaches a surviving dart.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Source.Permutation

open Classical

variable {A : Type} [Fintype A] [DecidableEq A]
variable {rot mate : Equiv.Perm A} {keep : A → Prop}
variable (fixed : ∀ d, ¬ keep d → mate d = d)

include fixed in
/-- Removing fixed pairing flags from a selected rotation word
also removes them from its face walks, including the wraparound. -/
theorem selectedReturn_faceFirstReturn (stable : ∀ d, keep (mate d) ↔ keep d) :
    FirstReturnOnEmbedding (rot * mate)
      (selectedReturn rot keep * mate.subtypePerm stable) Subtype.val := by
  intro start
  let source := mate.subtypePerm stable start
  obtain ⟨length,positive,finish,avoid⟩ := selectedReturn_firstReturn rot keep source
  have sourceVal : source.val = mate start.val := rfl
  have equalAlong (n : ℕ) (bound : n < length) :
      ((rot * mate) ^ (n+1)) start.val = (rot ^ (n+1)) source.val := by
    induction n with
    | zero =>
      simp only [zero_add,pow_one,Equiv.Perm.mul_apply,sourceVal]
    | succ n ih =>
      have stillOutside : ¬ keep ((rot ^ (n+1)) source.val) := by
        intro retained
        exact avoid (n+1) (by omega) (by omega) ⟨(rot ^ (n+1)) source.val,retained⟩ rfl
      have step : (rot * mate) ((rot ^ (n+1)) source.val) =
          rot ((rot ^ (n+1)) source.val) := by
        exact congrArg rot (fixed _ stillOutside)
      rw [pow_succ' (rot * mate) (n+1),Equiv.Perm.mul_apply,ih (by omega),step]
      exact (congrFun (congrArg Equiv.toFun (pow_succ' rot (n+1))) source.val).symm
  have path (n : ℕ) (lo : 0 < n) (hi : n ≤ length) :
      ((rot * mate)^n) start.val = (rot^n) source.val := by
    cases n with
    | zero => omega
    | succ n => exact equalAlong n (by omega)
  refine ⟨length,positive,(path length positive le_rfl).trans finish,?_⟩
  intro n lo hi target
  rw [path n lo hi.le]
  exact avoid n lo hi target

omit [DecidableEq A] in
include fixed in
/-- If each rotation cycle contains a retained dart, each face
cycle of the partially paired map also has a retained dart. -/
theorem faceCycle_hits_of_rotation_hits
    (covers : ∀ d, ∃ a : {d // keep d}, rot.SameCycle d a.val) :
    ∀ d, ∃ a : {d // keep d}, (rot * mate).SameCycle d a.val := by
  intro d
  obtain ⟨a,near⟩ := covers d
  obtain ⟨i,hit⟩ := near.exists_nat_pow_eq
  have existsHit : ∃ k : ℕ, keep ((rot^k) d) := ⟨i,hit.symm ▸ a.property⟩
  let first := Nat.find existsHit
  have firstHas : keep ((rot^first) d) := Nat.find_spec existsHit
  have before (j : ℕ) (earlier : j < first) : ¬ keep ((rot^j) d) :=
    Nat.find_min existsHit earlier
  have trace (j : ℕ) (atMost : j ≤ first) : ((rot * mate)^j) d = (rot^j) d := by
    induction j with
    | zero => rfl
    | succ j ih =>
      have step : (rot * mate) ((rot^j) d) = rot ((rot^j) d) := by
        exact congrArg rot (fixed _ (before j (by omega)))
      rw [pow_succ' (rot * mate),Equiv.Perm.mul_apply,ih (by omega),step,pow_succ' rot,Equiv.Perm.mul_apply]
  exact ⟨⟨(rot^first) d,firstHas⟩,⟨(first : ℤ),by simpa only [zpow_natCast] using trace first le_rfl⟩⟩

end SymPlGH.Source.Permutation
