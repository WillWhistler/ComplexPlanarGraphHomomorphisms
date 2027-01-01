module

public import SymPlGH.Decision.Even.CertLists
public import SymPlGH.Decision.Even.EndMap
public import SymPlGH.Decision.Even.Flat

@[expose] public section

attribute [local simp] Function.swap

/-!
# The pair tests from flat entry identities

Theorem 42.2 (the zero tests are required on those lists, with all pairs for the last
contraction of the output space) with Theorem 41.3 (the tests `L_{x,y} = 0` on a basis). The tested matrices of
the even branch are indexed by the replica colours `Fin (p + 1) → Fin q` of the two marks, renamed by
`σ` to the colours of the mark leg of the pieces. The test vectors (`testVectors`) are the stored
two-mark vectors read on the marks and the contractions `x · d^{0,a} · yᵀ` of pairs of stored one-mark
vectors (in either contour order). Read through the stored flat matrices, the first is the flat matrix
itself at the two mark colours (`entry_mark`), and a contraction is one row of the flat product
`D (X ⊗ Y)` of the stored row of `d` with the stored vectors (`entry_pair`). The test of Theorem 41.3
compares the head tuple `(x, …, x, y)` and the tail tuple `(y, …, y, x)`, the distinguished digit last in both;
so equalities of these flat entries (`FlatTests`) give the tests of `EvenSoundInputs.tests`
(`tests_of_flatTests`); the second contour order is the transpose of the first, tested at the exchanged pair.
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Decision.Even.Cert

open Matrix Finset SymPlGH.Decision.Compile SymPlGH.Decision.Even SymPlGH.Decision.Replica
open scoped Kronecker

variable {ι : Type} {Hc : ι → Type} [∀ i, Fintype (Hc i)] [∀ i, DecidableEq (Hc i)]
variable {A : PieceAlphabet ℂ Hc} (Q : AlphaNum A) (mk : A.Kind) (N : NameData (K := ℂ) Hc)
variable {q p : ℕ} (σ : (Fin (p + 1) → Fin q) ≃ A.P mk)

/-- The flat index of a replica colour of a mark. -/
def tix (m : Fin (p + 1) → Fin q) : ℕ := (Q.pn mk).idx (σ m)

/-- **The flat pair tests** (Section 42): at every pair `(x₁, x₂), (y₁, y₂)` of colour pairs, the
head and tail coordinates agree on every stored two-mark vector of names zero read on the marks, and on the row
of every flat product `D (X ⊗ Y)` of a stored row of a summand of name zero of `d_{ij}` with stored one-mark
vectors of names `i`, `j`. -/
structure FlatTests (FL : JType A → List FM) (DF : ∀ i j, (N.dec i j).β → FM) : Prop where
  mark : ∀ S ∈ FL (.inr (.inl (some mk, N.zero, N.zero))), ∀ x₁ x₂ y₁ y₂ : Fin q,
    S (tix Q mk σ (replicaHead p x₂ y₂)) (tix Q mk σ (replicaHead p x₁ y₁)) =
      S (tix Q mk σ (replicaTail p x₂ y₂)) (tix Q mk σ (replicaTail p x₁ y₁))
  pair : ∀ i j (b : (N.dec i j).β), (N.dec i j).name b = N.zero →
    ∀ X ∈ FL (.inl (.inl (some mk, i))), ∀ Y ∈ FL (.inl (.inl (some mk, j))), ∀ x₁ x₂ y₁ y₂ : Fin q,
    fmul 1 ((Q.hn i).n * (Q.hn j).n) ((Q.pn mk).n * (Q.pn mk).n) (DF i j b)
        (fkron (Q.hn i).n (Q.pn mk).n (Q.hn j).n (Q.pn mk).n X Y) 0
        (tix Q mk σ (replicaHead p x₁ y₁) * (Q.pn mk).n + tix Q mk σ (replicaHead p x₂ y₂)) =
      fmul 1 ((Q.hn i).n * (Q.hn j).n) ((Q.pn mk).n * (Q.pn mk).n) (DF i j b)
        (fkron (Q.hn i).n (Q.pn mk).n (Q.hn j).n (Q.pn mk).n X Y) 0
        (tix Q mk σ (replicaTail p x₁ y₁) * (Q.pn mk).n + tix Q mk σ (replicaTail p x₂ y₂))

/-- The first row of a flat product only depends on the first row of the left factor. -/
theorem fmul_row_zero {r n c : ℕ} (hr : 0 < r) (F G : FM) (j : ℕ) :
    fmul r n c F G 0 j = fmul 1 n c F G 0 j := by
  simp [fmul, hr]

/-- A matrix on the replica colours passes the test at every pair when its entries at the head and tail
coordinates agree. -/
theorem pair_of_entries {v : Matrix (Fin (p + 1) → Fin q) (Fin (p + 1) → Fin q) ℂ}
    (h : ∀ x₁ x₂ y₁ y₂ : Fin q, v (replicaHead p x₁ y₁) (replicaHead p x₂ y₂) =
      v (replicaTail p x₁ y₁) (replicaTail p x₂ y₂)) :
    ∀ x y, zipL (p + 1) v (replicaHead p x y) = zipL (p + 1) v (replicaTail p x y) := by
  intro x y
  show v (fun k => (replicaHead p x y k).1) (fun k => (replicaHead p x y k).2) =
    v (fun k => (replicaTail p x y k).1) (fun k => (replicaTail p x y k).2)
  rw [replicaHead_comp p Prod.fst, replicaHead_comp p Prod.snd, replicaTail_comp p Prod.fst,
    replicaTail_comp p Prod.snd]
  exact h x.1 x.2 y.1 y.2

/-- **A contraction read through the stored vectors** is a row of the flat product. -/
theorem entry_pair {i j : ι} (b : (N.dec i j).β) (hb : (N.dec i j).name b = N.zero)
    (z : Hc ((N.dec i j).name b)) {DF X Y : FM}
    (hD : Rep (Q.hn ((N.dec i j).name b)) ((Q.hn i).prod (Q.hn j)) ((N.dec i j).row b) DF)
    {x : Matrix (A.P mk) (Hc i) ℂ} {y : Matrix (A.P mk) (Hc j) ℂ}
    (hx : Rep (Q.hn i) (Q.pn mk) xᵀ X) (hy : Rep (Q.hn j) (Q.pn mk) yᵀ Y)
    (m m' : Fin (p + 1) → Fin q) :
    (x.submatrix σ id * Matrix.of (fun h h' => (N.dec i j).row b z (h, h')) * (y.submatrix σ id)ᵀ) m m' =
      fmul 1 ((Q.hn i).n * (Q.hn j).n) ((Q.pn mk).n * (Q.pn mk).n) DF
        (fkron (Q.hn i).n (Q.pn mk).n (Q.hn j).n (Q.pn mk).n X Y) 0
        (tix Q mk σ m * (Q.pn mk).n + tix Q mk σ m') := by
  have R := Rep.mul hD (Rep.kron hx hy)
  have hz : (Q.hn ((N.dec i j).name b)).idx z = 0 := by
    have hn : (Q.hn ((N.dec i j).name b)).n = 1 := by
      have := Fintype.card_congr (Q.hn ((N.dec i j).name b)).e
      rw [Fintype.card_fin] at this
      rw [← this]
      revert z
      rw [hb]
      intro _
      exact Fintype.card_unique
    have := (Q.hn ((N.dec i j).name b)).idx_lt z
    omega
  have e := R.apply z (σ m, σ m')
  have hr : 0 < (Q.hn ((N.dec i j).name b)).n := by
    have := (Q.hn ((N.dec i j).name b)).idx_lt z; omega
  refine Eq.trans ?_ (e.trans ?_)
  · simp only [Matrix.mul_apply, Fintype.sum_prod_type, kroneckerMap_apply, transpose_apply, submatrix_apply, id,
      Matrix.of_apply, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  · rw [hz, Num.idx_prod, fmul_row_zero hr]
    rfl

variable {Q mk N σ}

/-- **The pair tests of the even branch from flat entry identities** (for Theorem 42.1). -/
theorem tests_of_flatTests {FL : JType A → List FM} {DF : ∀ i j, (N.dec i j).β → FM}
    (hD : ∀ i j e, Rep (Q.hn ((N.dec i j).name e)) ((Q.hn i).prod (Q.hn j)) ((N.dec i j).row e) (DF i j e))
    (hT : FlatTests Q mk N σ FL DF) :
    ∀ v ∈ testVectors (N := N) (F := (jointFrame mk).comapMarks σ) (listsOf Q mk FL), ∀ x y,
      zipL (p + 1) v (replicaHead p x y) = zipL (p + 1) v (replicaTail p x y) := by
  rintro v ((⟨s, hs, rfl⟩ | ⟨i, j, a, x, hx, y, hy, rfl⟩) | ⟨i, j, a, x, hx, y, hy, rfl⟩)
  · obtain ⟨S, hS, hst⟩ := hs rfl
    refine pair_of_entries fun x₁ x₂ y₁ y₂ => ?_
    have e : ∀ m m' : Fin (p + 1) → Fin q,
        (Matrix.of fun m m' => ((jointFrame mk).comapMarks σ).readRR N.zero N.zero s (m, default)
          (m', default) : Matrix (Fin (p + 1) → Fin q) (Fin (p + 1) → Fin q) ℂ) m m' =
          S (tix Q mk σ m') (tix Q mk σ m) := by
      intro m m'
      have this : (s : Matrix (A.P mk) (Hc N.zero × (A.P mk × Hc N.zero)) ℂ) (σ m) (default, (σ m', default)) =
          S ((Q.mcols mk N.zero N.zero).idx (default, (σ m', default))) ((Q.pn mk).idx (σ m)) :=
        Rep.apply hst (default, (σ m', default)) (σ m)
      simp only [AlphaNum.mcols, Num.idx_prod, Num.idx_eq_zero, zero_mul, zero_add, (Q.hn N.zero).n_eq_one,
        mul_one, add_zero] at this
      simp only [tix]
      rw [← this]
      rfl
    rw [e, e]
    exact hT.mark S hS x₁ x₂ y₁ y₂
  · obtain ⟨X, hX, hxs⟩ := hx rfl
    obtain ⟨Y, hY, hys⟩ := hy rfl
    refine pair_of_entries fun x₁ x₂ y₁ y₂ => ?_
    have e := entry_pair Q mk N σ a.1.1 a.2 a.1.2 (hD i j a.1.1) hxs hys
    exact (e _ _).trans ((hT.pair i j a.1.1 a.2 X hX Y hY x₁ x₂ y₁ y₂).trans (e _ _).symm)
  · obtain ⟨X, hX, hxs⟩ := hx rfl
    obtain ⟨Y, hY, hys⟩ := hy rfl
    refine pair_of_entries fun x₁ x₂ y₁ y₂ => ?_
    have e := entry_pair Q mk N σ a.1.1 a.2 a.1.2 (hD j i a.1.1) hys hxs
    have tr : ∀ m m', (x.submatrix σ id * (Matrix.of fun h h' => (N.dec j i).row a.1.1 a.1.2 (h, h'))ᵀ *
        (y.submatrix σ id)ᵀ) m m' = (y.submatrix σ id * Matrix.of (fun h h' =>
          (N.dec j i).row a.1.1 a.1.2 (h, h')) * (x.submatrix σ id)ᵀ) m' m := by
      intro m m'
      rw [← transpose_apply (y.submatrix σ id * _ * _), transpose_mul, transpose_mul, transpose_transpose]
      simp only [Matrix.mul_assoc]
    exact (tr _ _).trans ((e _ _).trans ((hT.pair j i a.1.1 a.2 Y hY X hX x₂ x₁ y₂ y₁).trans
      ((e _ _).symm.trans (tr _ _).symm)))

end SymPlGH.Decision.Even.Cert
