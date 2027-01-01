module

public import SymPlGH.Paper.StabilisationTree.Height
public import SymPlGH.Paper.OddMomentSharp.C.StableIndex

/-!
# The bound for the height `β` of the tree of Lemma 43.8

The height `β` of the tree of Lemma 43.8 (`treeDepth`, the largest length of a sequence in the tree) satisfies
`β ≤ dk_(n_var)(1) - 1` with `f(t) = len_(ϱ + t)`: for the lengths `len_0 = m₀`, `len_(j+1) = g(len_j)` with
`g(m) > m` of the stable interval of Lemma 43.8 (`treeDepth_mseq_le_dk`), and at the function `G` of the
prescribed maps of Section 43, for the height `oddMomentβ` of the stable interval
`exists_stable_interval_paper`, with `n_var = 2 (dim exw)²` variables (`oddMomentβ_le_dk`).
-/

@[expose] public section

namespace SymPlGH.Paper.StabilisationTree

open SymPlGH.Decision.Bounded SymPlGH.Paper.OddMomentSharp SymPlGH.Paper.OddMomentBounds

/-- **The height `β` of the tree of Lemma 43.8 is at most `dk_K(1) - 1`**, at the lengths `len_0 = m₀`,
`len_(j+1) = g(len_j)` with `g(m) > m` and `f(t) = len_(ϱ + t)`. -/
theorem treeDepth_mseq_le_dk {g : ℕ → ℕ} (hg : ∀ m, 1 ≤ m → m < g m) {m₀ : ℕ} (hm₀ : 1 ≤ m₀) (ϱ K : ℕ) :
    treeDepth K (fun j => mseq g m₀ (ϱ + (j + 1))) ≤ dk (fun t => mseq g m₀ (ϱ + t)) K 1 - 1 := by
  have := treeHeight_mseq_le_dk hg hm₀ ϱ K
  unfold treeDepth
  omega

/-- **The lengths `len_0 = 6`, `len_(j+1) = 2 (G(len_j) + len_j)` of Lemma 43.8**, for any `G`: the height `β` of
the tree with the degree bounds `len_(ϱ+a)` is at most `dk_K(1) - 1`, where `f(t) = len_(ϱ + t)`. -/
theorem treeDepth_sharpSeq_le_dk (G : ℕ → ℕ) (ϱ K : ℕ) :
    treeDepth K (fun j => sharpSeq G (ϱ + (j + 1))) ≤ dk (fun t => sharpSeq G (ϱ + t)) K 1 - 1 :=
  treeDepth_mseq_le_dk (g := fun m => 2 * (G m + m)) (fun m hm => by omega) (by norm_num) ϱ K

/-- **The bound for `β` in Lemma 43.8 at the function `G` of the prescribed maps of Section 43**: the
height `β = oddMomentβ T m` of the tree, the index bound of the stable interval `exists_stable_interval_paper`,
is at most `dk_(n_var)(1) - 1`, where `n_var = 2 (dim exw)²` and `f(t) = len_(ϱ + t)` with `ϱ = (4 m n_Z)²` and
the lengths at the prescribed length `l_pre`. -/
theorem oddMomentβ_le_dk (T m : ℕ) :
    oddMomentβ T m ≤ dk (fun t => oddMomentLen (preLen T m) (rhoBound m + t)) (2 * exwDim m ^ 2) 1 - 1 :=
  treeDepth_sharpSeq_le_dk (oddMomentG (preLen T m)) (rhoBound m) (2 * exwDim m ^ 2)

end SymPlGH.Paper.StabilisationTree
