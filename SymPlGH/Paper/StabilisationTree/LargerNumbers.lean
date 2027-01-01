module

public import SymPlGH.Paper.StabilisationTree.OddMoment

/-!
# Lemma 43.8: the bound for `β` in ASCII, and larger numbers in the place of `ϱ` and `n_var`

* `oddMomentBeta_le_dk`: the bound `β ≤ dk_(n_var)(1) - 1` of Lemma 43.8 for the height `β` of the tree (the
  largest number of members of a sequence of the tree, `treeDepth`), at the function `G` of the prescribed maps of
  Section 43.
* `ValidList.pad`: a sequence of the tree, with zeros added to its vectors at new coordinates, is a sequence of
  the tree with more coordinates.
* `treeDepth_le_of_le`: the step "Larger numbers in the place of `ϱ` and `n_var`" after Lemma 43.8, for any
  nondecreasing lengths: for `ϱ ≤ ϱ'` and `n_var ≤ n'_var`, `β ≤ β'`, `ϱ + β ≤ ϱ' + β'` and
  `len_(ϱ+β) ≤ len_(ϱ'+β')`.
* `largerNumbers`: the same step for the lengths `len_0 = 6`, `len_(j+1) = 2 (G(len_j) + len_j)` of Lemma 43.8,
  with `β' ≤ dk_(n'_var)(1) - 1` for the recursion formed with `len_(ϱ'+t)`; `largerNumbers_oddMoment` at the
  function `G` of the prescribed maps of Section 43.
-/

@[expose] public section

set_option autoImplicit false

namespace SymPlGH.Paper.StabilisationTree

open SymPlGH.Decision.Bounded SymPlGH.Decision.Bounds SymPlGH.Paper.OddMomentSharp SymPlGH.Paper.OddMomentBounds

/-- **The bound for `β` in Lemma 43.8** (`oddMomentβ_le_dk` under an ASCII name): the height `β = oddMomentβ T m`
of the tree, the largest number of members of a sequence of the tree, is at most `dk_(n_var)(1) - 1`, where
`n_var = 2 (dim exw)²` and `f(t) = len_(ϱ + t)` with `ϱ = (4 m n_Z)²` and the lengths at the prescribed length
`l_pre`. -/
theorem oddMomentBeta_le_dk (T m : ℕ) :
    oddMomentβ T m ≤ dk (fun t => oddMomentLen (preLen T m) (rhoBound m + t)) (2 * exwDim m ^ 2) 1 - 1 :=
  oddMomentβ_le_dk T m

/-- The height `β` of Lemma 43.8 is the largest number of members of a sequence of the tree. -/
theorem oddMomentBeta_eq_treeDepth (T m : ℕ) :
    oddMomentβ T m =
      treeDepth (2 * exwDim m ^ 2) (fun j => oddMomentLen (preLen T m) (rhoBound m + (j + 1))) := rfl

/-- **Zeros added at new coordinates**: a sequence of `ℓ` vectors in `ℕ^k` of the tree with degree bounds `B` gives
one in `ℕ^k'` for `k ≤ k'`. -/
theorem ValidList.pad {k k' : ℕ} (hk : k ≤ k') (B : ℕ → ℕ) {ℓ : ℕ} (v : ValidList k B ℓ) :
    Nonempty (ValidList k' B ℓ) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
  have h1 : ∀ i j : Fin ℓ, i < j → ¬ Fin.append (v.1 i) (0 : Fin d → ℕ) ≤ Fin.append (v.1 j) 0 := by
    intro i j hij hle
    refine v.2.1 i j hij fun c => ?_
    have := hle (Fin.castAdd d c)
    simpa only [Fin.append_left] using this
  have h2 : ∀ j : Fin ℓ, ∑ c, Fin.append (v.1 j) (0 : Fin d → ℕ) c ≤ B j := by
    intro j
    rw [Fin.sum_univ_add]
    simp only [Fin.append_left, Fin.append_right, Pi.zero_apply, Finset.sum_const_zero, add_zero]
    exact v.2.2 j
  exact ⟨⟨fun j => Fin.append (v.1 j) (0 : Fin d → ℕ), h1, h2⟩⟩

/-- More coordinates do not lower the height of the tree. -/
theorem treeDepth_le_of_coords {k k' : ℕ} (hk : k ≤ k') (B : ℕ → ℕ) : treeDepth k B ≤ treeDepth k' B := by
  obtain ⟨⟨v⟩, -⟩ := treeDepth_spec k B
  exact (treeDepth_spec k' B).2 _ (ValidList.pad hk B v)

/-- **Larger numbers in the place of `ϱ` and `n_var`** (after Lemma 43.8), for nondecreasing lengths `len_j`: let
`β` be the height of the tree formed with `ϱ` and `n_var` (`a`th member of coordinate sum at most `len_(ϱ+a)`) and
`β'` that formed with `ϱ' ≥ ϱ` and `n'_var ≥ n_var`. Then `β ≤ β'`, the index `ϱ + β` is at most `ϱ' + β'`, and
`len_(ϱ+β) ≤ len_(ϱ'+β')`. -/
theorem treeDepth_le_of_le {len : ℕ → ℕ} (hlen : Monotone len) {ϱ ϱ' n n' : ℕ} (hϱ : ϱ ≤ ϱ') (hn : n ≤ n') :
    treeDepth n (fun j => len (ϱ + (j + 1))) ≤ treeDepth n' (fun j => len (ϱ' + (j + 1))) ∧
      ϱ + treeDepth n (fun j => len (ϱ + (j + 1))) ≤ ϱ' + treeDepth n' (fun j => len (ϱ' + (j + 1))) ∧
      len (ϱ + treeDepth n (fun j => len (ϱ + (j + 1)))) ≤
        len (ϱ' + treeDepth n' (fun j => len (ϱ' + (j + 1)))) := by
  have h1 : treeDepth n (fun j => len (ϱ + (j + 1))) ≤ treeDepth n' (fun j => len (ϱ' + (j + 1))) :=
    (treeDepth_mono fun j => hlen (by omega)).trans (treeDepth_le_of_coords hn _)
  exact ⟨h1, by omega, hlen (by omega)⟩

/-- **Larger numbers in the place of `ϱ` and `n_var`** (after Lemma 43.8), at the lengths `len_0 = 6`,
`len_(j+1) = 2 (G(len_j) + len_j)` for any `G`: for `ϱ ≤ ϱ'` and `n_var ≤ n'_var`, with `β` and `β'` the heights
of the trees formed with `ϱ, n_var` and with `ϱ', n'_var`, `β ≤ β'`, `ϱ + β ≤ ϱ' + β'`,
`len_(ϱ+β) ≤ len_(ϱ'+β')`, and `β' ≤ dk_(n'_var)(1) - 1` for the recursion formed with `len_(ϱ'+t)`. -/
theorem largerNumbers (G : ℕ → ℕ) {ϱ ϱ' n n' : ℕ} (hϱ : ϱ ≤ ϱ') (hn : n ≤ n') :
    treeDepth n (fun j => sharpSeq G (ϱ + (j + 1))) ≤ treeDepth n' (fun j => sharpSeq G (ϱ' + (j + 1))) ∧
      ϱ + treeDepth n (fun j => sharpSeq G (ϱ + (j + 1))) ≤
        ϱ' + treeDepth n' (fun j => sharpSeq G (ϱ' + (j + 1))) ∧
      sharpSeq G (ϱ + treeDepth n (fun j => sharpSeq G (ϱ + (j + 1)))) ≤
        sharpSeq G (ϱ' + treeDepth n' (fun j => sharpSeq G (ϱ' + (j + 1)))) ∧
      treeDepth n' (fun j => sharpSeq G (ϱ' + (j + 1))) ≤ dk (fun t => sharpSeq G (ϱ' + t)) n' 1 - 1 := by
  have hmono : Monotone (sharpSeq G) :=
    (mseq_strictMono (g := fun m => 2 * (G m + m)) (fun m hm => by omega) (by norm_num)).monotone
  obtain ⟨h1, h2, h3⟩ := treeDepth_le_of_le hmono hϱ hn
  exact ⟨h1, h2, h3, treeDepth_sharpSeq_le_dk G ϱ' n'⟩

/-- **Larger numbers in the place of `ϱ` and `n_var`** at the function `G` of the prescribed maps of Section 43,
for a prescribed length `p` and the lengths `len_j = oddMomentLen p j`. -/
theorem largerNumbers_oddMoment (p : ℕ) {ϱ ϱ' n n' : ℕ} (hϱ : ϱ ≤ ϱ') (hn : n ≤ n') :
    treeDepth n (fun j => oddMomentLen p (ϱ + (j + 1))) ≤ treeDepth n' (fun j => oddMomentLen p (ϱ' + (j + 1))) ∧
      ϱ + treeDepth n (fun j => oddMomentLen p (ϱ + (j + 1))) ≤
        ϱ' + treeDepth n' (fun j => oddMomentLen p (ϱ' + (j + 1))) ∧
      oddMomentLen p (ϱ + treeDepth n (fun j => oddMomentLen p (ϱ + (j + 1)))) ≤
        oddMomentLen p (ϱ' + treeDepth n' (fun j => oddMomentLen p (ϱ' + (j + 1)))) ∧
      treeDepth n' (fun j => oddMomentLen p (ϱ' + (j + 1))) ≤
        dk (fun t => oddMomentLen p (ϱ' + t)) n' 1 - 1 :=
  largerNumbers (oddMomentG p) hϱ hn

end SymPlGH.Paper.StabilisationTree
