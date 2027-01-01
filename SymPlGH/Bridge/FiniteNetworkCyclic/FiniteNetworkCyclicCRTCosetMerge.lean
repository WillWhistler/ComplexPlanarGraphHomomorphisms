module

public import SymPlGH.Bridge.FiniteNetworkCyclic.FiniteNetworkCyclicCRTComponentSemantics

/-!
# Canonical CRT merge of cyclic coset words

The two component cosets have the same declared width. Their offsets
and generators are merged coordinatewise. Missing generators are
zero-padded, so the merged generator count is the maximum of the two
component counts and remains at most the declared width.
-/

@[expose] public section

namespace SymPlGH.Bridge.FiniteNetworkCyclicSmith

/-- Merge two numeric vectors at a fixed physical width, reading
zero if either input vector has a missing coordinate. -/
def crtMergeWord (m n : ℕ) (hcoprime : m.Coprime n)
    (width : ℕ) (left right : List ℕ) : List ℕ :=
  List.ofFn (fun coordinate : Fin width =>
    crtResidue m n hcoprime
      (left[coordinate.val]?.getD 0)
      (right[coordinate.val]?.getD 0))

/-- The merged word has the common width. -/
@[simp] theorem crtMergeWord_length
    (m n : ℕ) (hcoprime : m.Coprime n)
    (width : ℕ) (left right : List ℕ) :
    (crtMergeWord m n hcoprime width left right).length =
      width := by
  simp [crtMergeWord]

/-- Every merged coordinate is the canonical product residue. -/
theorem crtMergeWord_bound
    (m n : ℕ) (hcoprime : m.Coprime n)
    (hm : 0 < m) (hn : 0 < n)
    (width : ℕ) (left right : List ℕ) :
    ∀ value ∈ crtMergeWord m n hcoprime width left right,
      value < m * n := by
  intro value hmem
  obtain ⟨coordinate, rfl⟩ :=
    List.mem_ofFn.mp hmem
  exact crtResidue_lt m n hcoprime _ _ hm hn

/-- Coordinatewise merge of equal-width affine cosets. The shorter
generator list is zero-padded by the defaulted physical lookup. -/
def crtMergeCoset (m n : ℕ) (hcoprime : m.Coprime n)
    (left right : CosetWord) : CosetWord :=
  (left.1,
    (crtMergeWord m n hcoprime left.1 left.2.1 right.2.1,
      (List.range (max left.2.2.length right.2.2.length)).map
        (fun index => crtMergeWord m n hcoprime left.1
          (left.2.2[index]?.getD [])
          (right.2.2[index]?.getD []))))

/-- A merged pair of canonical equal-width component cosets is a
canonical product-modulus coset with at most one generator per
coordinate. -/
theorem crtMergeCoset_valid
    (m n : ℕ) (hcoprime : m.Coprime n)
    (left right : CosetWord)
    (hleft : CosetValid m left)
    (hright : CosetValid n right)
    (hwidth : right.1 = left.1) :
    CosetValid (m * n)
      (crtMergeCoset m n hcoprime left right) := by
  refine ⟨Nat.mul_pos hleft.1 hright.1,
    crtMergeWord_length m n hcoprime left.1 left.2.1
      right.2.1,
    crtMergeWord_bound m n hcoprime hleft.1 hright.1
      left.1 left.2.1 right.2.1, ?_, ?_⟩
  · simp only [crtMergeCoset, List.length_map,
      List.length_range]
    have hleftCount : left.2.2.length ≤ left.1 :=
      hleft.2.2.2.1
    have hrightCount : right.2.2.length ≤ left.1 := by
      rw [← hwidth]
      exact hright.2.2.2.1
    omega
  · intro generator hgenerator
    obtain ⟨index, hindex, rfl⟩ :=
      List.mem_map.mp hgenerator
    exact ⟨crtMergeWord_length m n hcoprime left.1 _ _,
      crtMergeWord_bound m n hcoprime hleft.1 hright.1
        left.1 _ _⟩

end SymPlGH.Bridge.FiniteNetworkCyclicSmith
