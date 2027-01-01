module

public import SymPlGH.Decision.Even.CertTests
public import SymPlGH.Paper.Section42CertifiedSpace

@[expose] public section

attribute [local simp] Function.swap

/-!
# The certified space of a certificate of the even case, read through its flat lists

For a certificate of the even case given by flat lists `FL` and flat decomposition rows `DF` (the matrices of a model
of its sentence), every test vector, and so every member of the certified space, is read from the flat matrices:

* a member `S` of the two-mark list at the names `0`, read at the marks, `T(m, m') = S(m', m)`; or
* a contraction, the row `0` of the flat product `D (X ⊗ Y)` of a decomposition row `D` at the name `0` with members
  `X`, `Y` of the one-mark lists, read at `(m, m')` or at `(m', m)`.

`testVector_reading` states this for one test vector, and `certifiedSpace_le_span_readings` for the certified space.
-/

noncomputable section

set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Even.Cert

open Matrix Finset SymPlGH.Decision.Compile SymPlGH.Decision.Even SymPlGH.Decision.Replica
open scoped Kronecker

variable {ι : Type} {Hc : ι → Type} [∀ i, Fintype (Hc i)] [∀ i, DecidableEq (Hc i)]
variable {A : PieceAlphabet ℂ Hc} {Q : AlphaNum A} {mk : A.Kind} {N : NameData (K := ℂ) Hc}
variable {q p : ℕ} {σ : (Fin (p + 1) → Fin q) ≃ A.P mk}

variable (Q mk N σ) in
/-- **The readings of the flat lists at the marks**: the members of the two-mark list at the names `0`, read at the
marks, and the rows `0` of the flat contractions `D (X ⊗ Y)` at the name `0`, read at the marks in either order. -/
def flatReadings (FL : JType A → List FM) (DF : ∀ i j, (N.dec i j).β → FM) :
    Set (Matrix (Fin (p + 1) → Fin q) (Fin (p + 1) → Fin q) ℂ) :=
  {v | ∃ S ∈ FL (.inr (.inl (some mk, N.zero, N.zero))), v = Matrix.of fun m m' =>
      S (tix Q mk σ m') (tix Q mk σ m)} ∪
  {v | ∃ (i j : ι) (b : (N.dec i j).β), (N.dec i j).name b = N.zero ∧ ∃ X ∈ FL (.inl (.inl (some mk, i))),
      ∃ Y ∈ FL (.inl (.inl (some mk, j))),
      (v = Matrix.of fun m m' => fmul 1 ((Q.hn i).n * (Q.hn j).n) ((Q.pn mk).n * (Q.pn mk).n) (DF i j b)
          (fkron (Q.hn i).n (Q.pn mk).n (Q.hn j).n (Q.pn mk).n X Y) 0
          (tix Q mk σ m * (Q.pn mk).n + tix Q mk σ m')) ∨
      (v = Matrix.of fun m m' => fmul 1 ((Q.hn i).n * (Q.hn j).n) ((Q.pn mk).n * (Q.pn mk).n) (DF i j b)
          (fkron (Q.hn i).n (Q.pn mk).n (Q.hn j).n (Q.pn mk).n X Y) 0
          (tix Q mk σ m' * (Q.pn mk).n + tix Q mk σ m))}

/-- **Every test vector is a reading of the flat lists.** -/
theorem testVector_reading {FL : JType A → List FM} {DF : ∀ i j, (N.dec i j).β → FM}
    (hD : ∀ i j e, Rep (Q.hn ((N.dec i j).name e)) ((Q.hn i).prod (Q.hn j)) ((N.dec i j).row e) (DF i j e))
    {v : Matrix (Fin (p + 1) → Fin q) (Fin (p + 1) → Fin q) ℂ}
    (hv : v ∈ testVectors (N := N) (F := (jointFrame mk).comapMarks σ) (listsOf Q mk FL)) :
    v ∈ flatReadings Q mk N σ FL DF := by
  rcases hv with ((⟨s, hs, rfl⟩ | ⟨i, j, a, x, hx, y, hy, rfl⟩) | ⟨i, j, a, x, hx, y, hy, rfl⟩)
  · obtain ⟨S, hS, hst⟩ := hs rfl
    refine Or.inl ⟨S, hS, ?_⟩
    ext m m'
    have this : (s : Matrix (A.P mk) (Hc N.zero × (A.P mk × Hc N.zero)) ℂ) (σ m) (default, (σ m', default)) =
        S ((Q.mcols mk N.zero N.zero).idx (default, (σ m', default))) ((Q.pn mk).idx (σ m)) :=
      Rep.apply hst (default, (σ m', default)) (σ m)
    simp only [AlphaNum.mcols, Num.idx_prod, Num.idx_eq_zero, zero_mul, zero_add, (Q.hn N.zero).n_eq_one,
      mul_one, add_zero] at this
    simp only [tix, Matrix.of_apply]
    rw [← this]
    rfl
  · obtain ⟨X, hX, hxs⟩ := hx rfl
    obtain ⟨Y, hY, hys⟩ := hy rfl
    refine Or.inr ⟨i, j, a.1.1, a.2, X, hX, Y, hY, Or.inl ?_⟩
    ext m m'
    exact entry_pair Q mk N σ a.1.1 a.2 a.1.2 (hD i j a.1.1) hxs hys m m'
  · obtain ⟨X, hX, hxs⟩ := hx rfl
    obtain ⟨Y, hY, hys⟩ := hy rfl
    refine Or.inr ⟨j, i, a.1.1, a.2, Y, hY, X, hX, Or.inr ?_⟩
    ext m m'
    have e := entry_pair Q mk N σ a.1.1 a.2 a.1.2 (hD j i a.1.1) hys hxs m' m
    have tr : (x.submatrix σ id * (Matrix.of fun h h' => (N.dec j i).row a.1.1 a.1.2 (h, h'))ᵀ *
        (y.submatrix σ id)ᵀ) m m' = (y.submatrix σ id * Matrix.of (fun h h' =>
          (N.dec j i).row a.1.1 a.1.2 (h, h')) * (x.submatrix σ id)ᵀ) m' m := by
      rw [← transpose_apply (y.submatrix σ id * _ * _), transpose_mul, transpose_mul, transpose_transpose]
      simp only [Matrix.mul_assoc]
    exact tr.trans e

/-- **The certified space lies in the span of the readings of the flat lists.** -/
theorem certifiedSpace_le_span_readings {FL : JType A → List FM} {DF : ∀ i j, (N.dec i j).β → FM}
    (hD : ∀ i j e, Rep (Q.hn ((N.dec i j).name e)) ((Q.hn i).prod (Q.hn j)) ((N.dec i j).row e) (DF i j e)) :
    certifiedSpace N ((jointFrame mk).comapMarks σ) (listsOf Q mk FL) ≤
      Submodule.span ℂ (flatReadings Q mk N σ FL DF) :=
  Submodule.span_mono fun _ hv => testVector_reading hD hv

end SymPlGH.Decision.Even.Cert
