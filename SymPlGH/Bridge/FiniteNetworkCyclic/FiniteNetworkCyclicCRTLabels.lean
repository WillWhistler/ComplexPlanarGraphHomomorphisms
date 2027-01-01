module

public import SymPlGH.Bridge.FiniteNetworkCyclic.FiniteNetworkCyclicCRTComponentSemantics

/-!
# Coordinatewise CRT lift of canonical label words

Two same-width canonical component words lift to one canonical word
over the coprime product modulus, with exact component projections.
-/

@[expose] public section

namespace SymPlGH.Bridge.FiniteNetworkCyclicSmith

/-- Coordinatewise canonical Chinese-remainder lift. -/
def crtLabels (m n : ℕ) (hcoprime : m.Coprime n)
    (left right : List ℕ) : List ℕ :=
  List.zipWith (crtResidue m n hcoprime) left right

/-- The lift preserves width and projects to the two supplied
canonical component words. -/
theorem crtLabels_spec
    (m n : ℕ) (hcoprime : m.Coprime n)
    (hm : 0 < m) (hn : 0 < n)
    (left right : List ℕ)
    (hlength : left.length = right.length)
    (hleft : ∀ value ∈ left, value < m)
    (hright : ∀ value ∈ right, value < n) :
    (crtLabels m n hcoprime left right).length = left.length ∧
      (∀ value ∈ crtLabels m n hcoprime left right,
        value < m * n) ∧
      (crtLabels m n hcoprime left right).map
        (fun value => value % m) = left ∧
      (crtLabels m n hcoprime left right).map
        (fun value => value % n) = right := by
  induction left generalizing right with
  | nil =>
      cases right with
      | nil => simp [crtLabels]
      | cons head tail => simp at hlength
  | cons head tail ih =>
      cases right with
      | nil => simp at hlength
      | cons other rest =>
          have hlengthTail : tail.length = rest.length := by
            simpa using hlength
          have hleftTail : ∀ value ∈ tail, value < m := by
            intro value hmem
            exact hleft value (by simp [hmem])
          have hrightTail : ∀ value ∈ rest, value < n := by
            intro value hmem
            exact hright value (by simp [hmem])
          obtain ⟨hlen, hbounds, hprojLeft, hprojRight⟩ :=
            ih rest hlengthTail hleftTail hrightTail
          have hheadLeft : head < m := hleft head (by simp)
          have hheadRight : other < n :=
            hright other (by simp)
          simp only [crtLabels, List.zipWith_cons_cons,
            List.length_cons, List.map_cons,
            List.mem_cons] at *
          refine ⟨by simpa using hlen, ?_, ?_, ?_⟩
          · intro value hmem
            rcases hmem with rfl | hmem
            · exact crtResidue_lt m n hcoprime head other hm hn
            · exact hbounds value hmem
          · rw [crtResidue_mod_left,
              Nat.mod_eq_of_lt hheadLeft, hprojLeft]
          · rw [crtResidue_mod_right,
              Nat.mod_eq_of_lt hheadRight, hprojRight]

/-- A product-modulus system is satisfiable exactly when both
printed coprime component systems are satisfiable. -/
theorem cyclicComponentSystem_pair_exists_iff
    (m n : ℕ) (hcoprime : m.Coprime n)
    (hm : 0 < m) (hn : 0 < n)
    (system : SystemWord)
    (hvalid : SystemValid (m * n) system) :
    (∃ labels : List ℕ,
      SystemSolution (m * n) system labels) ↔
      (∃ left : List ℕ,
        SystemSolution m (cyclicComponentSystem m system) left) ∧
      (∃ right : List ℕ,
        SystemSolution n (cyclicComponentSystem n system) right) := by
  constructor
  · rintro ⟨labels, hsolution⟩
    have hpair := (cyclicComponentSystem_pair_solution_iff
      m n hcoprime hm hn system hvalid labels
      hsolution.2.1 hsolution.2.2.1).1 hsolution
    exact ⟨⟨_, hpair.1⟩, ⟨_, hpair.2⟩⟩
  · rintro ⟨⟨left, hleft⟩, ⟨right, hright⟩⟩
    have hleftLength : left.length = system.1 :=
      hleft.2.1
    have hrightLength : right.length = system.1 :=
      hright.2.1
    obtain ⟨hliftLength, hliftBound,
      hliftLeft, hliftRight⟩ :=
      crtLabels_spec m n hcoprime hm hn left right
        (hleftLength.trans hrightLength.symm)
        hleft.2.2.1 hright.2.2.1
    refine ⟨crtLabels m n hcoprime left right, ?_⟩
    apply (cyclicComponentSystem_pair_solution_iff
      m n hcoprime hm hn system hvalid _
        (hliftLength.trans hleftLength) hliftBound).2
    rw [hliftLeft, hliftRight]
    exact ⟨hleft, hright⟩

end SymPlGH.Bridge.FiniteNetworkCyclicSmith
