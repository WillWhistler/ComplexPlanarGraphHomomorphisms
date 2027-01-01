module

public import SymPlGH.Paper.Section14RecordMoveWBTermVisitHost
public import SymPlGH.Paper.Section14OpenUnmarkedVisitFacts

/-!
# The unshaded bigon on records: the names of the new crossings (Theorem 14.10, `The diagram`)

The legs of the crossings of the visit are the sides of the visits that the state chose (`VisitPlan.csd`,
`VisitPlan.fsd`). The naming after the visit (`visitNaming`) keeps the old keys, and names the sides of the crossing
with the key `b + x` (the corner at the dart `x`) and `b + count·(j+1) + e` (the `j`-th hanging tree of the edge of
`e`) by those sides: near and far as the crossing reads them (`visitNaming_near`, `visitNaming_far`), so that the
entering side of a visit is the far side of a crossing on a leg and the near side of a crossing above a root or at a
hanging tree.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item

/-- **The naming after the visit**: the old names below the base `b`; above it, the near and far sides of the
crossing of the corner `x` (`corner x`) or of the `j`-th hanging tree of the edge of `e` (`fringe e j`). -/
def visitNaming (nm : Naming) (b count : ℕ) (corner : ℕ → Option (List ℕ × List ℕ))
    (fringe : ℕ → ℕ → Option (List ℕ × List ℕ)) : Naming := fun κ s j =>
  if κ < b then nm κ s j
  else
    let sides := if κ - b < count then corner (κ - b) else fringe ((κ - b) % count) ((κ - b) / count - 1)
    match sides with
    | some nf => if s = nearSide then nf.1.getD j 0 else if s = farSide then nf.2.getD j 0 else 0
    | none => 0

variable (nm : Naming) (b count : ℕ) (corner : ℕ → Option (List ℕ × List ℕ))
  (fringe : ℕ → ℕ → Option (List ℕ × List ℕ))

theorem visitNaming_old {κ : ℕ} (h : κ < b) : visitNaming nm b count corner fringe κ = nm κ := by
  funext s j; simp [visitNaming, h]

/-- The names of `len` letters read from a list of that length are the list. -/
theorem names_of_getD_visit (nm' : Naming) (κ s : ℕ) (l : List ℕ) (h : ∀ j, nm' κ s j = l.getD j 0) :
    names nm' κ s 0 l.length = l := by
  simp only [names, Nat.zero_add, h]
  apply List.ext_getElem (by simp)
  intro j h₁ h₂
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h₂]

theorem visitNaming_corner {x : ℕ} (hx : x < count) {nf : List ℕ × List ℕ} (h : corner x = some nf) :
    names (visitNaming nm b count corner fringe) (b + x) nearSide 0 nf.1.length = nf.1 ∧
      names (visitNaming nm b count corner fringe) (b + x) farSide 0 nf.2.length = nf.2 := by
  have hκ : ¬ b + x < b := by omega
  have hs : b + x - b = x := by omega
  constructor
  · refine names_of_getD_visit _ _ _ _ fun j => ?_
    simp [visitNaming, hκ, hs, hx, h, nearSide]
  · refine names_of_getD_visit _ _ _ _ fun j => ?_
    simp [visitNaming, hκ, hs, hx, h, nearSide, farSide]

theorem visitNaming_fringe {e j : ℕ} (he : e < count) {nf : List ℕ × List ℕ} (h : fringe e j = some nf) :
    names (visitNaming nm b count corner fringe) (b + count * (j + 1) + e) nearSide 0 nf.1.length = nf.1 ∧
      names (visitNaming nm b count corner fringe) (b + count * (j + 1) + e) farSide 0 nf.2.length = nf.2 := by
  have hκ : ¬ b + count * (j + 1) + e < b := by omega
  have hs : b + count * (j + 1) + e - b = count * (j + 1) + e := by omega
  have hc : ¬ count * (j + 1) + e < count := by nlinarith
  have hm : (count * (j + 1) + e) % count = e := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt he]
  have hd : (count * (j + 1) + e) / count - 1 = j := by
    have hpos : 0 < count := by omega
    rw [Nat.add_comm, Nat.add_mul_div_left _ _ hpos, Nat.div_eq_of_lt he]; omega
  constructor
  · refine names_of_getD_visit _ _ _ _ fun i => ?_
    simp [visitNaming, hκ, hs, hc, hm, hd, h, nearSide]
  · refine names_of_getD_visit _ _ _ _ fun i => ?_
    simp [visitNaming, hκ, hs, hc, hm, hd, h, nearSide, farSide]

end SymPlGH.Paper.Section14Record
