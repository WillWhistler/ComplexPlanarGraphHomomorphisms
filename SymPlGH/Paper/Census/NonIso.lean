module

public import SymPlGH.Paper.Census.Refine
public import SymPlGH.Paper.Census.AssemblyInterfaces

/-!
# Representatives that are pairwise not isomorphic

Each code gets two numbers: the hash of its plain colour refinement (`key₁`) and the hash of its
refinement with one vertex marked at a time (`key₂`). Both are invariants of isomorphism
(`refineInvariant`). A list whose consecutive members increase in the lexicographic order of
`(key₁, key₂)` consists of codes that are pairwise not isomorphic (`not_isoCode_of_adjacent`).
The test `lexLt` looks at `key₂` only when the two `key₁` agree.
-/

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement

/-- The hash of the plain refinement after three rounds. -/
def key₁ (g : GraphCode) : ℕ := hashList (refinePlain g 3)

/-- The hash of the marked refinement after three rounds. -/
def key₂ (g : GraphCode) : ℕ := hashList (refine g 3)

/-- `(key₁ a, key₂ a) < (key₁ b, key₂ b)` lexicographically; `key₂` is read only on a tie. -/
def lexLt (a b : GraphCode) : Bool :=
  decide (key₁ a < key₁ b) || (decide (key₁ a = key₁ b) && decide (key₂ a < key₂ b))

/-- The default code. -/
def dflt : GraphCode := ⟨0, []⟩

theorem lexLt_iff (a b : GraphCode) :
    lexLt a b = true ↔ key₁ a < key₁ b ∨ (key₁ a = key₁ b ∧ key₂ a < key₂ b) := by
  simp [lexLt]

theorem lexLt_trans {a b c : GraphCode} (h₁ : lexLt a b = true) (h₂ : lexLt b c = true) :
    lexLt a c = true := by
  rw [lexLt_iff] at *
  omega

theorem keys_ne_of_lexLt {a b : GraphCode} (h : lexLt a b = true) :
    ¬ (key₁ a = key₁ b ∧ key₂ a = key₂ b) := by
  rw [lexLt_iff] at h
  omega

theorem isoCode_keys {a b : GraphCode} (h : IsoCode a b) : key₁ a = key₁ b ∧ key₂ a = key₂ b := by
  obtain ⟨ha, hb, hi⟩ := h
  obtain ⟨h1, h2⟩ := refineInvariant a b ha hb hi 3
  exact ⟨by rw [key₁, key₁, h1], by rw [key₂, key₂, h2]⟩

/-- Increasing along consecutive members, increasing between any two. -/
theorem lexLt_of_adjacent (L : List GraphCode)
    (hadj : ∀ i, i + 1 < L.length → lexLt (L.getD i dflt) (L.getD (i + 1) dflt) = true) :
    ∀ i j, i < j → j < L.length → lexLt (L.getD i dflt) (L.getD j dflt) = true := by
  intro i j hij hj
  induction j with
  | zero => omega
  | succ j ih =>
    rcases Nat.lt_succ_iff_lt_or_eq.mp hij with h | h
    · exact lexLt_trans (ih h (by omega)) (hadj j hj)
    · subst h; exact hadj i hj

/-- **Pairwise not isomorphic**, from the consecutive members. -/
theorem not_isoCode_of_adjacent (L : List GraphCode)
    (hadj : ∀ i, i + 1 < L.length → lexLt (L.getD i dflt) (L.getD (i + 1) dflt) = true)
    {i j : ℕ} (hi : i < L.length) (hj : j < L.length) (hij : i ≠ j) :
    ¬ IsoCode (L.getD i dflt) (L.getD j dflt) := by
  intro h
  rcases Nat.lt_or_gt_of_ne hij with hlt | hlt
  · exact keys_ne_of_lexLt (lexLt_of_adjacent L hadj i j hlt hj) (isoCode_keys h)
  · have h' := isoCode_keys h
    exact keys_ne_of_lexLt (lexLt_of_adjacent L hadj j i hlt hi) ⟨h'.1.symm, h'.2.symm⟩

/-- The adjacent pairs from `a` to `a + k - 1` are increasing. -/
def adjacentFrom (L : List GraphCode) (a k : ℕ) : Bool :=
  (List.range' a k).all fun i => lexLt (L.getD i dflt) (L.getD (i + 1) dflt)

theorem adjacent_of_cover (L : List GraphCode) (a b : ℕ) (hs : adjacentFrom L a (b - a) = true)
    (i : ℕ) (h₁ : a ≤ i) (h₂ : i < b) : lexLt (L.getD i dflt) (L.getD (i + 1) dflt) = true := by
  unfold adjacentFrom at hs
  rw [List.all_eq_true] at hs
  exact hs i (List.mem_range'_1.mpr ⟨h₁, by omega⟩)

end SymPlGH.Paper.Census
