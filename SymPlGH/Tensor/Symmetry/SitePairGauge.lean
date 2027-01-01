module

public import SymPlGH.Tensor.Symmetry.SitePairCoend
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.Matrix.PosDef

@[expose] public section

attribute [local simp] Function.swap

/-!
# A unitary even gauge between two readings in a pair family

Theorem 13.32 (a unitary tensor isomorphism between two faithful unitary tensor functors of the
same source, and the polar part of an identification) and Theorem 15.22 (the sites
`End(S_t)` with their product and unit).

A natural tensor transformation `g` of a pair family (`SitePair.PairFamily.exists_natural`) is invertible on every
letter: it keeps the trace form of the site algebra, the cap `ε μ` (`SitePair.capM`), a nondegenerate symmetric form,
so `B gᵀ B` is a left inverse (`SitePair.PairFamily.natural_leftInverse`). Its polar part is again natural: `θ = g^* g`
is natural for the first reading (the adjoint pairs lie in the family), positive definite, and on a word it is
`W D W^*` with `W` the tensor product of the eigenvector unitaries of the letters and `D` the product of their
eigenvalues; a matrix intertwining two such operators intertwines every common function of them
(`SitePair.intertwine_diagonal_fun`), here `x ↦ x^{-1/2}`, multiplicative on positive numbers. So `u = g θ^{-1/2}` is a
unitary natural tensor transformation; naturality at the parity, the product and the unit of each letter makes it
even, multiplicative and unital (`SitePair.PairFamily.exists_gauge`).
-/

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Tensor.Symmetry.SitePair

open SymPlGH.Evaluation.Odd.Overlap
open Matrix
open scoped BigOperators ComplexOrder

variable {S : SiteAlphabet}

/-! ### The cap of a letter -/

/-- **The cap of a letter**: `ε μ`, the trace form of the site algebra, `E_{ab} ⊗ E_{cd} ↦ [b = c][a = d]`. -/
def capM (a : Fin S.types) : SiteMatrix ℂ S [a, a] [] := (siteUnit (𝕜 := ℂ) (S := S) a)ᴴ * siteMul (𝕜 := ℂ) a

/-- The cap matrix pairs swapped site pairs. -/
theorem capM_apply (a : Fin S.types) (i j : SiteIdx S a) :
    capM a () (i, (j, ())) = if i.2 = j.1 ∧ i.1 = j.2 then 1 else 0 := by
  rw [capM, Matrix.mul_apply, Fintype.sum_prod_type]
  simp only [Fintype.univ_punit, Finset.sum_singleton, Matrix.conjTranspose_apply, siteUnit, siteMul,
    Matrix.of_apply]
  rw [Finset.sum_eq_single (i.1, j.2)]
  · by_cases h1 : i.2 = j.1 <;> by_cases h2 : i.1 = j.2 <;> simp [h1, h2]
  · rintro ⟨p, q⟩ _ hpq
    by_cases h : i.2 = j.1 ∧ p = i.1 ∧ q = j.2
    · exact absurd (by rw [h.2.1, h.2.2]) hpq
    · simp only [h, ite_false, mul_zero]
  · simp

/-- The trace form of a letter, as a matrix on its coordinates. -/
def capB (a : Fin S.types) : Matrix (WordSiteIdx S [a]) (WordSiteIdx S [a]) ℂ :=
  Matrix.of fun y x => capM a () (y.1, (x.1, ()))

/-- The block cap pairs swapped site pairs. -/
theorem capB_apply (a : Fin S.types) (y x : WordSiteIdx S [a]) :
    capB a y x = if y.1.2 = x.1.1 ∧ y.1.1 = x.1.2 then 1 else 0 := by
  rw [capB, Matrix.of_apply, capM_apply]

/-- **The trace form is an involution**: it is the permutation matrix of `E_{ab} ↦ E_{ba}`. -/
theorem capB_mul_self (a : Fin S.types) : capB a * capB a = 1 := by
  ext ⟨⟨p, q⟩, u⟩ ⟨⟨p', q'⟩, v⟩
  cases u
  cases v
  rw [Matrix.mul_apply, Finset.sum_eq_single ((q, p), ())]
  · simp only [capB_apply, Matrix.one_apply, Prod.mk.injEq, and_true]
    by_cases h1 : p = p' <;> by_cases h2 : q = q' <;> simp [h1, h2]
  · rintro ⟨⟨r, s⟩, w⟩ _ hrs
    cases w
    rw [capB_apply]
    by_cases h : q = r ∧ p = s
    · exact absurd (by rw [h.1, h.2]) hrs
    · simp only [h, ite_false, zero_mul]
  · simp

/-- A sum over the coordinates of a letter. -/
theorem sum_letter (a : Fin S.types) (f : WordSiteIdx S [a] → ℂ) : ∑ y, f y = ∑ p : SiteIdx S a, f (p, ()) := by
  rw [Fintype.sum_prod_type (α₁ := SiteIdx S a) (α₂ := Unit)]
  simp only [Fintype.univ_punit, Finset.sum_singleton]

/-- A sum over the coordinates of two letters. -/
theorem sum_pair (a c : Fin S.types) (f : WordSiteIdx S [a, c] → ℂ) :
    ∑ z, f z = ∑ p : SiteIdx S a, ∑ q : SiteIdx S c, f (p, (q, ())) := by
  rw [Fintype.sum_prod_type (α₁ := SiteIdx S a) (α₂ := SiteIdx S c × Unit)]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Fintype.sum_prod_type (α₁ := SiteIdx S c) (α₂ := Unit)]
  simp only [Fintype.univ_punit, Finset.sum_singleton]

/-- The entry of a two-letter word matrix is the product of the letter matrix entries. -/
theorem word_pair_apply (g : ∀ a : Fin S.types, SiteMatrix ℂ S [a] [a]) (a c : Fin S.types) (p i : SiteIdx S a)
    (q j : SiteIdx S c) : word g [a, c] (p, (q, ())) (i, (j, ())) = g a (p, ()) (i, ()) * g c (q, ()) (j, ()) := by
  rw [word_cons, kron_single_apply, word_single]

namespace PairFamily

variable (F : PairFamily S)

/-- The pair of caps on a doubled letter belongs to the pair family. -/
theorem cap_mem (a : Fin S.types) : ((capM a, capM a) : MatPair S [a, a] []) ∈ F.V [a, a] [] := by
  have h := F.mul_mem (F.mul_site a) (F.adj_mem (F.unit_site a))
  exact h

/-- **Naturality keeps the trace form**: `B = gᵀ B g` on the coordinates of a letter. -/
theorem cap_natural {g : ∀ a : Fin S.types, SiteMatrix ℂ S [a] [a]}
    (hg : ∀ (U U' : List (Fin S.types)) (x : MatPair S U U'), x ∈ F.V U U' → word g U' * x.1 = x.2 * word g U)
    (a : Fin S.types) : capB a = (g a)ᵀ * capB a * g a := by
  have h := hg _ _ _ (F.cap_mem a)
  rw [word_nil, Matrix.one_mul] at h
  have h' : capM a = capM a * word g [a, a] := h
  ext ⟨i, u⟩ ⟨j, v⟩
  cases u
  cases v
  have e := congrFun (congrFun h' ()) (i, (j, ()))
  show capM a () (i, (j, ())) = _
  rw [e, Matrix.mul_apply, sum_pair, Matrix.mul_apply, sum_letter]
  have hL : ∀ p q : SiteIdx S a, capM a () (p, (q, ())) * word g [a, a] (p, (q, ())) (i, (j, ())) =
      capM a () (p, (q, ())) * (g a (p, ()) (i, ()) * g a (q, ()) (j, ())) := fun p q => by
    rw [word_pair_apply]
  have hR : ∀ q : SiteIdx S a, ((g a)ᵀ * capB a) (i, ()) (q, ()) * g a (q, ()) (j, ()) =
      ∑ p : SiteIdx S a, g a (p, ()) (i, ()) * capM a () (p, (q, ())) * g a (q, ()) (j, ()) := fun q => by
    rw [Matrix.mul_apply, sum_letter, Finset.sum_mul]
    rfl
  rw [Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => hL p q,
    Finset.sum_congr rfl fun q _ => hR q, Finset.sum_comm]
  refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun p _ => ?_
  ring

/-- **A natural tensor transformation has a left inverse on every letter.** -/
theorem natural_leftInverse {g : ∀ a : Fin S.types, SiteMatrix ℂ S [a] [a]}
    (hg : ∀ (U U' : List (Fin S.types)) (x : MatPair S U U'), x ∈ F.V U U' → word g U' * x.1 = x.2 * word g U)
    (a : Fin S.types) : (capB a * (g a)ᵀ * capB a) * g a = 1 := by
  rw [Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc (g a)ᵀ, ← F.cap_natural hg a, capB_mul_self]

/-- A natural gauge acts injectively. -/
theorem natural_mulVec_injective {g : ∀ a : Fin S.types, SiteMatrix ℂ S [a] [a]}
    (hg : ∀ (U U' : List (Fin S.types)) (x : MatPair S U U'), x ∈ F.V U U' → word g U' * x.1 = x.2 * word g U)
    (a : Fin S.types) : Function.Injective (g a).mulVec := by
  intro v w h
  have h' := congrArg (Matrix.mulVec (capB a * (g a)ᵀ * capB a)) h
  simp only [Matrix.mulVec_mulVec, F.natural_leftInverse hg a, Matrix.one_mulVec] at h'
  exact h'

end PairFamily

/-! ### Diagonal matrices along words -/

/-- The product of the diagonal entries along a word. -/
def wordDiag (d : ∀ a : Fin S.types, WordSiteIdx S [a] → ℂ) : ∀ U : List (Fin S.types), WordSiteIdx S U → ℂ
  | [], _ => 1
  | a :: U, z => d a (z.1, ()) * wordDiag d U z.2

/-- The word of diagonal gauges is diagonal. -/
theorem word_diagonal (d : ∀ a : Fin S.types, WordSiteIdx S [a] → ℂ) :
    ∀ U : List (Fin S.types), word (fun a => diagonal (d a)) U = diagonal (wordDiag d U)
  | [] => by
    rw [word_nil, ← Matrix.diagonal_one]
    rfl
  | a :: U => by
    rw [word_cons, word_diagonal d U, kron_diagonal]
    rfl

/-- The product of the real diagonal entries along a word. -/
def wordDiagR (d : ∀ a : Fin S.types, WordSiteIdx S [a] → ℝ) : ∀ U : List (Fin S.types), WordSiteIdx S U → ℝ
  | [], _ => 1
  | a :: U, z => d a (z.1, ()) * wordDiagR d U z.2

/-- Word diagonals of real gauges are real. -/
theorem wordDiag_ofReal (d : ∀ a : Fin S.types, WordSiteIdx S [a] → ℝ) :
    ∀ (U : List (Fin S.types)) (z : WordSiteIdx S U),
      wordDiag (fun a i => (d a i : ℂ)) U z = (wordDiagR d U z : ℂ)
  | [], _ => by simp [wordDiag, wordDiagR]
  | a :: U, z => by
    show (d a (z.1, ()) : ℂ) * wordDiag (fun a i => (d a i : ℂ)) U z.2 = ((d a (z.1, ()) * wordDiagR d U z.2 : ℝ) : ℂ)
    rw [wordDiag_ofReal d U z.2, Complex.ofReal_mul]

/-- The inverse square root is multiplicative along a word. -/
theorem wordDiag_invSqrt {d : ∀ a : Fin S.types, WordSiteIdx S [a] → ℝ} (hd : ∀ a i, 0 < d a i) :
    ∀ (U : List (Fin S.types)) (z : WordSiteIdx S U),
      wordDiag (fun a i => ((Real.sqrt (d a i))⁻¹ : ℂ)) U z = ((Real.sqrt (wordDiagR d U z))⁻¹ : ℂ)
  | [], _ => by simp [wordDiag, wordDiagR]
  | a :: U, z => by
    show ((Real.sqrt (d a (z.1, ())))⁻¹ : ℂ) * wordDiag (fun a i => ((Real.sqrt (d a i))⁻¹ : ℂ)) U z.2 =
      ((Real.sqrt (d a (z.1, ()) * wordDiagR d U z.2))⁻¹ : ℂ)
    rw [wordDiag_invSqrt hd U z.2, Real.sqrt_mul (hd a _).le, Complex.ofReal_mul, mul_inv]

/-! ### Intertwining common functions of two operators -/

/-- **A matrix intertwining two diagonalized self-adjoint operators intertwines every common function of them.** -/
theorem intertwine_diagonal_fun {n n' : Type*} [Fintype n] [Fintype n'] [DecidableEq n] [DecidableEq n']
    (W : Matrix n n ℂ) (W' : Matrix n' n' ℂ) (hW : Wᴴ * W = 1) (hW2 : W * Wᴴ = 1) (hW' : W'ᴴ * W' = 1)
    (hW2' : W' * W'ᴴ = 1) (d : n → ℝ) (d' : n' → ℝ) (f : ℝ → ℂ) (A : Matrix n' n ℂ)
    (h : W' * diagonal (fun i => (d' i : ℂ)) * W'ᴴ * A = A * (W * diagonal (fun i => (d i : ℂ)) * Wᴴ)) :
    W' * diagonal (fun i => f (d' i)) * W'ᴴ * A = A * (W * diagonal (fun i => f (d i)) * Wᴴ) := by
  set At := W'ᴴ * A * W
  have hAt : diagonal (fun i => (d' i : ℂ)) * At = At * diagonal (fun i => (d i : ℂ)) := by
    have e := congrArg (fun M => W'ᴴ * M * W) h
    simp only [Matrix.mul_assoc] at e
    rw [← Matrix.mul_assoc W'ᴴ W', hW', Matrix.one_mul, hW, Matrix.mul_one] at e
    simp only [At, Matrix.mul_assoc]
    exact e
  have hf : diagonal (fun i => f (d' i)) * At = At * diagonal (fun i => f (d i)) := by
    ext i j
    have e := congrFun (congrFun hAt i) j
    rw [Matrix.diagonal_mul, Matrix.mul_diagonal] at e
    rw [Matrix.diagonal_mul, Matrix.mul_diagonal]
    by_cases h0 : At i j = 0
    · rw [h0, mul_zero, zero_mul]
    · have hd : d' i = d j := by
        have e' : ((d' i : ℂ) - d j) * At i j = 0 := by rw [sub_mul, e, mul_comm, sub_self]
        rcases mul_eq_zero.mp e' with h1 | h1
        · exact_mod_cast sub_eq_zero.mp h1
        · exact absurd h1 h0
      rw [hd, mul_comm]
  have hA : A = W' * At * Wᴴ := by
    simp only [At, ← Matrix.mul_assoc]
    rw [hW2', Matrix.one_mul, Matrix.mul_assoc, hW2, Matrix.mul_one]
  calc W' * diagonal (fun i => f (d' i)) * W'ᴴ * A = W' * (diagonal (fun i => f (d' i)) * At) * Wᴴ := by
        rw [hA]
        simp only [Matrix.mul_assoc]
        rw [← Matrix.mul_assoc W'ᴴ W', hW', Matrix.one_mul]
    _ = W' * (At * diagonal (fun i => f (d i))) * Wᴴ := by rw [hf]
    _ = A * (W * diagonal (fun i => f (d i)) * Wᴴ) := by
        rw [hA]
        simp only [Matrix.mul_assoc]
        rw [← Matrix.mul_assoc Wᴴ W, hW, Matrix.one_mul]

/-! ### The unitary even gauge -/

/-- **A gauge of the sites**: for each letter an even unitary of its site carrying the product and the unit of the site
algebra to themselves. -/
structure IsGauge (u : ∀ a : Fin S.types, SiteMatrix ℂ S [a] [a]) : Prop where
  unitary_left : ∀ a, (u a)ᴴ * u a = 1
  unitary_right : ∀ a, u a * (u a)ᴴ = 1
  even : ∀ a, u a * parityOp (𝕜 := ℂ) [a] = parityOp (𝕜 := ℂ) [a] * u a
  mul : ∀ a, u a * siteMul (𝕜 := ℂ) a = siteMul (𝕜 := ℂ) a * word u [a, a]
  unit : ∀ a, u a * siteUnit (𝕜 := ℂ) a = siteUnit (𝕜 := ℂ) a

namespace PairFamily

variable (F : PairFamily S)

/-- **A pair family has a unitary even gauge natural for it** (Theorem 13.32): the two readings differ by the
conjugation with the tensor products of even unitaries of the sites, automorphisms of the site algebras. -/
theorem exists_gauge : ∃ u : ∀ a : Fin S.types, SiteMatrix ℂ S [a] [a], IsGauge u ∧
    ∀ (U U' : List (Fin S.types)) (x : MatPair S U U'), x ∈ F.V U U' → word u U' * x.1 = x.2 * word u U := by
  obtain ⟨g, hg⟩ := F.exists_natural
  -- the polar part of `g`
  obtain ⟨θ, hθdef⟩ : ∃ θ : ∀ a : Fin S.types, SiteMatrix ℂ S [a] [a], ∀ a, θ a = (g a)ᴴ * g a :=
    ⟨_, fun _ => rfl⟩
  have hθpos : ∀ a, (θ a).PosDef := fun a => by
    rw [hθdef]
    exact Matrix.PosDef.conjTranspose_mul_self _ (F.natural_mulVec_injective hg a)
  have spec : ∀ a, ∃ (W : SiteMatrix ℂ S [a] [a]) (d : WordSiteIdx S [a] → ℝ), Wᴴ * W = 1 ∧ W * Wᴴ = 1 ∧
      (∀ i, 0 < d i) ∧ θ a = W * diagonal (fun i => (d i : ℂ)) * Wᴴ := by
    intro a
    have hH := (hθpos a).isHermitian
    refine ⟨(hH.eigenvectorUnitary : SiteMatrix ℂ S [a] [a]), hH.eigenvalues, ?_, ?_,
      fun i => (hθpos a).eigenvalues_pos i, ?_⟩
    · exact Unitary.coe_star_mul_self _
    · exact Unitary.coe_mul_star_self _
    · conv_lhs => rw [hH.spectral_theorem]
      rw [Unitary.conjStarAlgAut_apply]
      rfl
  choose W d hW hW2 hd hθ using spec
  obtain ⟨r, hrdef⟩ : ∃ r : ∀ a : Fin S.types, SiteMatrix ℂ S [a] [a],
      ∀ a, r a = W a * diagonal (fun i => ((Real.sqrt (d a i))⁻¹ : ℂ)) * (W a)ᴴ := ⟨_, fun _ => rfl⟩
  obtain ⟨u, hudef⟩ : ∃ u : ∀ a : Fin S.types, SiteMatrix ℂ S [a] [a], ∀ a, u a = g a * r a := ⟨_, fun _ => rfl⟩
  have hu_word : ∀ U, word u U = word g U * word r U := fun U => by
    rw [show u = fun a => g a * r a from funext hudef, word_mul]
  have hθ_word : ∀ U, word θ U = (word g U)ᴴ * word g U := fun U => by
    rw [show θ = fun a => (g a)ᴴ * g a from funext hθdef, word_mul, word_conjTranspose]
  -- word identities
  have hWw : ∀ U, (word W U)ᴴ * word W U = 1 ∧ word W U * (word W U)ᴴ = 1 := by
    intro U
    constructor
    · rw [← word_conjTranspose, ← word_mul]
      simp only [hW]
      exact word_one U
    · rw [← word_conjTranspose, ← word_mul]
      simp only [hW2]
      exact word_one U
  have hθw : ∀ U, word θ U = word W U * diagonal (fun i => (wordDiagR d U i : ℂ)) * (word W U)ᴴ := by
    intro U
    have e : θ = fun a => W a * diagonal (fun i => (d a i : ℂ)) * (W a)ᴴ := funext hθ
    rw [e, word_mul, word_mul, word_conjTranspose, word_diagonal]
    congr 3
    funext z
    exact wordDiag_ofReal d U z
  have hrw : ∀ U, word r U = word W U * diagonal (fun i => ((Real.sqrt (wordDiagR d U i))⁻¹ : ℂ)) *
      (word W U)ᴴ := by
    intro U
    rw [show r = fun a => W a * diagonal (fun i => ((Real.sqrt (d a i))⁻¹ : ℂ)) * (W a)ᴴ from funext hrdef,
      word_mul, word_mul, word_conjTranspose, word_diagonal]
    congr 3
    funext z
    exact wordDiag_invSqrt hd U z
  -- naturality of `θ`, then of `r`, then of `u`
  have hθnat : ∀ (U U' : List (Fin S.types)) (x : MatPair S U U'), x ∈ F.V U U' →
      word θ U' * x.1 = x.1 * word θ U := by
    intro U U' x hx
    have h1 := hg U U' x hx
    have h2 : word g U * x.1ᴴ = x.2ᴴ * word g U' := hg U' U _ (F.adj_mem hx)
    rw [hθ_word, hθ_word, Matrix.mul_assoc, h1, ← Matrix.mul_assoc, ← Matrix.conjTranspose_conjTranspose x.2,
      ← Matrix.conjTranspose_mul, ← h2, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      Matrix.mul_assoc]
  have hrnat : ∀ (U U' : List (Fin S.types)) (x : MatPair S U U'), x ∈ F.V U U' →
      word r U' * x.1 = x.1 * word r U := by
    intro U U' x hx
    have h := hθnat U U' x hx
    rw [hθw, hθw] at h
    rw [hrw, hrw]
    exact intertwine_diagonal_fun (word W U) (word W U') (hWw U).1 (hWw U).2 (hWw U').1 (hWw U').2
      (wordDiagR d U) (wordDiagR d U') (fun t => ((Real.sqrt t)⁻¹ : ℂ)) x.1 h
  have hunat : ∀ (U U' : List (Fin S.types)) (x : MatPair S U U'), x ∈ F.V U U' →
      word u U' * x.1 = x.2 * word u U := by
    intro U U' x hx
    rw [hu_word, hu_word, Matrix.mul_assoc, hrnat U U' x hx, ← Matrix.mul_assoc, hg U U' x hx, Matrix.mul_assoc]
  -- the gauge laws
  have hr_herm : ∀ a, (r a)ᴴ = r a := by
    intro a
    have hdiag : (star fun i => ((Real.sqrt (d a i))⁻¹ : ℂ)) = fun i => ((Real.sqrt (d a i))⁻¹ : ℂ) := by
      funext i
      simp [Complex.conj_ofReal]
    rw [hrdef, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      Matrix.diagonal_conjTranspose, hdiag, Matrix.mul_assoc]
  have hrθr : ∀ a, r a * θ a * r a = 1 := by
    intro a
    rw [hθ a, hrdef]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (W a)ᴴ (W a), hW a, Matrix.one_mul, ← Matrix.mul_assoc (W a)ᴴ (W a), hW a,
      Matrix.one_mul, ← Matrix.mul_assoc (diagonal _) (diagonal _), Matrix.diagonal_mul_diagonal,
      ← Matrix.mul_assoc (diagonal _) (diagonal _), Matrix.diagonal_mul_diagonal]
    have e : (fun i => ((Real.sqrt (d a i))⁻¹ : ℂ) * (d a i : ℂ) * ((Real.sqrt (d a i))⁻¹ : ℂ)) = fun _ => 1 := by
      funext i
      have hs : (Real.sqrt (d a i) : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.mpr (hd a i)).ne'
      have hsq : ((Real.sqrt (d a i) : ℂ)) * (Real.sqrt (d a i) : ℂ) = (d a i : ℂ) := by
        exact_mod_cast Real.mul_self_sqrt (hd a i).le
      rw [← hsq]
      field_simp
    rw [e, Matrix.diagonal_one, Matrix.one_mul, hW2 a]
  have hu_left : ∀ a, (u a)ᴴ * u a = 1 := by
    intro a
    rw [hudef, Matrix.conjTranspose_mul, hr_herm, Matrix.mul_assoc, ← Matrix.mul_assoc (g a)ᴴ, ← hθdef,
      ← Matrix.mul_assoc]
    exact hrθr a
  refine ⟨u, ⟨hu_left, fun a => mul_eq_one_comm.mp (hu_left a), fun a => ?_, fun a => ?_, fun a => ?_⟩,
    hunat⟩
  · have h := hunat [a] [a] _ (F.parity_site a)
    rw [word_single] at h
    exact h
  · have h := hunat [a, a] [a] _ (F.mul_site a)
    rw [word_single] at h
    exact h
  · have h := hunat [] [a] _ (F.unit_site a)
    rw [word_single, word_nil, Matrix.mul_one] at h
    exact h

end PairFamily

end SymPlGH.Tensor.Symmetry.SitePair
