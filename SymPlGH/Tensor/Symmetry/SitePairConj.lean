module

public import SymPlGH.Tensor.Symmetry.SitePairGauge

/-!
# Gauges of the sites along words, and the conjugate of a pair family

Theorem 13.32 (a unitary tensor isomorphism between two fibres), Theorem 15.22 (the
graded exchange of two sites).

The tensor product along a word of letter matrices is multiplicative for concatenation (`SitePair.word_append`),
unitary for unitary letters (`SitePair.word_unitary_left`, `SitePair.word_unitary_right`) and commutes with the parity
for even letters (`SitePair.word_even`). The graded exchange of two sites is natural for even letter matrices
(`SitePair.swap_word`): it is the ordinary exchange, natural for all letter matrices (`SitePair.flipM_kron`), times the
sign operator, which commutes with the tensor product of two even matrices (`SitePair.signOp_comm`).

The pairs with equal components form a pair family (`SitePair.PairFamily.diag`), and conjugating the second
component of a pair family by a gauge (`SitePair.IsGauge`) gives a pair family (`SitePair.PairFamily.conj`): the
readings `x ↦ x₁` and `x ↦ u_{U'} x₂ u_U^*`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Tensor.Symmetry.SitePair

open SymPlGH.Evaluation.Odd.Overlap
open Matrix
open scoped BigOperators

variable {S : SiteAlphabet}

/-! ### Words -/

/-- The unit of the empty word tensored on the left is the identity. -/
theorem kron_nil_left {X Y : List (Fin S.types)} (B : SiteMatrix ℂ S X Y) :
    siteKron (1 : SiteMatrix ℂ S [] []) B = B := by
  ext y x
  show (1 : SiteMatrix ℂ S [] []) () () * B y x = B y x
  rw [Matrix.one_apply_eq, one_mul]

/-- The tensor product is associative after a letter. -/
theorem kron_assoc_single {a : Fin S.types} {U U' W W' : List (Fin S.types)} (A : SiteMatrix ℂ S [a] [a])
    (B : SiteMatrix ℂ S U U') (C : SiteMatrix ℂ S W W') :
    siteKron A (siteKron B C) = siteKron (siteKron A B) C := by
  ext ⟨i, I⟩ ⟨j, J⟩
  rw [kron_single_apply]
  show A (i, ()) (j, ()) * siteKron B C I J =
    siteKron A B (i, (siteAppendEquiv S U' W' I).1) (j, (siteAppendEquiv S U W J).1) *
      C (siteAppendEquiv S U' W' I).2 (siteAppendEquiv S U W J).2
  rw [kron_single_apply, mul_assoc]
  rfl

/-- **The tensor product along a concatenation is the tensor product along the two words.** -/
theorem word_append (g : ∀ a : Fin S.types, SiteMatrix ℂ S [a] [a]) :
    ∀ U W : List (Fin S.types), word g (U ++ W) = siteKron (word g U) (word g W)
  | [], W => (kron_nil_left (word g W)).symm
  | a :: U, W => by
    show siteKron (g a) (word g (U ++ W)) = siteKron (siteKron (g a) (word g U)) (word g W)
    rw [word_append g U W, kron_assoc_single]

/-- If every letter matrix is an isometry, so is the word matrix. -/
theorem word_unitary_left {g : ∀ a : Fin S.types, SiteMatrix ℂ S [a] [a]} (hg : ∀ a, (g a)ᴴ * g a = 1)
    (U : List (Fin S.types)) : (word g U)ᴴ * word g U = 1 := by
  rw [← word_conjTranspose, ← word_mul]
  simp only [hg]
  exact word_one U

/-- If every letter matrix is a coisometry, so is the word matrix. -/
theorem word_unitary_right {g : ∀ a : Fin S.types, SiteMatrix ℂ S [a] [a]} (hg : ∀ a, g a * (g a)ᴴ = 1)
    (U : List (Fin S.types)) : word g U * (word g U)ᴴ = 1 := by
  rw [← word_conjTranspose, ← word_mul]
  simp only [hg]
  exact word_one U

/-- **The tensor product along a word of even letter matrices is even.** -/
theorem word_even {g : ∀ a : Fin S.types, SiteMatrix ℂ S [a] [a]}
    (hg : ∀ a, g a * parityOp (𝕜 := ℂ) [a] = parityOp (𝕜 := ℂ) [a] * g a) :
    ∀ U : List (Fin S.types), word g U * parityOp (𝕜 := ℂ) U = parityOp (𝕜 := ℂ) U * word g U
  | [] => by rw [word_nil, Matrix.one_mul, Matrix.mul_one]
  | a :: U => by
    have hP : parityOp (𝕜 := ℂ) (S := S) (a :: U) = siteKron (parityOp [a]) (parityOp U) := parityOp_append [a] U
    rw [hP, word_cons, kron_mul_kron, kron_mul_kron, hg a, word_even hg U]

/-! ### The graded exchange of two sites -/

/-- An even matrix joins coordinates of equal parity. -/
theorem parity_eq_of_even {X Y : List (Fin S.types)} {M : SiteMatrix ℂ S X Y}
    (hM : M * parityOp (𝕜 := ℂ) X = parityOp (𝕜 := ℂ) Y * M) (y : WordSiteIdx S Y) (x : WordSiteIdx S X)
    (hyx : M y x ≠ 0) : wordParity S y = wordParity S x := by
  have e := congrFun (congrFun hM y) x
  rw [parityOp, parityOp, Matrix.mul_diagonal, Matrix.diagonal_mul] at e
  have hs : sgn ℂ (wordParity S x) = sgn ℂ (wordParity S y) := mul_left_cancel₀ hyx (e.trans (mul_comm _ _))
  rcases zmod_two_cases (wordParity S x) with hx | hx <;> rcases zmod_two_cases (wordParity S y) with hy | hy
  · rw [hx, hy]
  · rw [hx, hy, sgn_zero, sgn_one] at hs
    norm_num at hs
  · rw [hx, hy, sgn_zero, sgn_one] at hs
    norm_num at hs
  · rw [hx, hy]

/-- Left multiplication by the flip swaps the first two output factors. -/
theorem flipM_mul_apply {X : List (Fin S.types)} (a c : Fin S.types) (M : SiteMatrix ℂ S X [a, c])
    (y : WordSiteIdx S [c, a]) (x : WordSiteIdx S X) : (flipM a c * M) y x = M (y.2.1, (y.1, ())) x := by
  rw [Matrix.mul_apply, sum_pair, Finset.sum_eq_single y.2.1]
  · rw [Finset.sum_eq_single y.1]
    · simp [flipM]
    · intro q _ hq
      simp [flipM, Ne.symm hq]
    · simp
  · intro p _ hp
    refine Finset.sum_eq_zero fun q _ => ?_
    simp [flipM, Ne.symm hp]
  · simp

/-- Right multiplication by the flip swaps the first two input factors. -/
theorem mul_flipM_apply {X : List (Fin S.types)} (a c : Fin S.types) (M : SiteMatrix ℂ S [c, a] X)
    (y : WordSiteIdx S X) (x : WordSiteIdx S [a, c]) : (M * flipM a c) y x = M y (x.2.1, (x.1, ())) := by
  rw [Matrix.mul_apply, sum_pair, Finset.sum_eq_single x.2.1]
  · rw [Finset.sum_eq_single x.1]
    · simp [flipM]
    · intro q _ hq
      simp [flipM, hq]
    · simp
  · intro p _ hp
    refine Finset.sum_eq_zero fun q _ => ?_
    simp [flipM, hp]
  · simp

/-- **The ordinary exchange is natural for all letter matrices.** -/
theorem flipM_word (g : ∀ a : Fin S.types, SiteMatrix ℂ S [a] [a]) (a c : Fin S.types) :
    flipM (S := S) a c * word g [a, c] = word g [c, a] * flipM a c := by
  ext ⟨k, i, ⟨⟩⟩ ⟨i', k', ⟨⟩⟩
  rw [flipM_mul_apply, mul_flipM_apply, word_pair_apply, word_pair_apply]
  exact mul_comm _ _

/-- **The sign operator commutes with the tensor product of two even letter matrices.** -/
theorem signOp_comm {g : ∀ a : Fin S.types, SiteMatrix ℂ S [a] [a]}
    (hg : ∀ a, g a * parityOp (𝕜 := ℂ) [a] = parityOp (𝕜 := ℂ) [a] * g a) (a c : Fin S.types) :
    signOp (S := S) a c * word g [a, c] = word g [a, c] * signOp a c := by
  ext ⟨i, k, u⟩ ⟨i', k', v⟩
  cases u
  cases v
  rw [signOp, Matrix.diagonal_mul, Matrix.mul_diagonal, word_pair_apply]
  by_cases h1 : g a (i, ()) (i', ()) = 0
  · rw [h1, zero_mul, mul_zero, zero_mul]
  by_cases h2 : g c (k, ()) (k', ()) = 0
  · rw [h2, mul_zero, mul_zero, zero_mul]
  have e1 := parity_eq_of_even (hg a) (i, ()) (i', ()) h1
  have e2 := parity_eq_of_even (hg c) (k, ()) (k', ()) h2
  simp only [wordParity, add_zero] at e1 e2
  show sgn ℂ (siteParity S i * siteParity S k) * _ = _ * sgn ℂ (siteParity S i' * siteParity S k')
  rw [e1, e2, mul_comm]

/-- **The graded exchange is natural for even letter matrices.** -/
theorem swap_word {g : ∀ a : Fin S.types, SiteMatrix ℂ S [a] [a]}
    (hg : ∀ a, g a * parityOp (𝕜 := ℂ) [a] = parityOp (𝕜 := ℂ) [a] * g a) (a c : Fin S.types) :
    siteSwap (𝕜 := ℂ) (S := S) a c * word g [a, c] = word g [c, a] * siteSwap (𝕜 := ℂ) a c := by
  have hs : signOp (S := S) a c * signOp a c = 1 := by
    rw [signOp, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1
    funext x
    exact sgn_mul_self _
  have hsw : siteSwap (𝕜 := ℂ) (S := S) a c = flipM a c * signOp a c := by
    rw [flipM_eq, Matrix.mul_assoc, hs, Matrix.mul_one]
  rw [hsw, Matrix.mul_assoc, signOp_comm hg, ← Matrix.mul_assoc, flipM_word, Matrix.mul_assoc]

/-! ### The diagonal and the conjugate pair families -/

namespace PairFamily

/-- **The diagonal pair family**: the pairs with equal components, two equal readings. -/
def diag (S : SiteAlphabet) : PairFamily S where
  V U U' :=
    { carrier := {x | x.1 = x.2}
      add_mem' := fun {x y} hx hy => by
        show x.1 + y.1 = x.2 + y.2
        rw [show x.1 = x.2 from hx, show y.1 = y.2 from hy]
      zero_mem' := rfl
      smul_mem' := fun c x hx => by
        show c • x.1 = c • x.2
        rw [show x.1 = x.2 from hx] }
  one_mem _ := rfl
  mul_mem {_ _ _ x y} hx hy := by
    show y.1 * x.1 = y.2 * x.2
    rw [show x.1 = x.2 from hx, show y.1 = y.2 from hy]
  kron_mem {_ _ _ _ x y} hx hy := by
    show siteKron x.1 y.1 = siteKron x.2 y.2
    rw [show x.1 = x.2 from hx, show y.1 = y.2 from hy]
  adj_mem {_ _ x} hx := by
    show x.1ᴴ = x.2ᴴ
    rw [show x.1 = x.2 from hx]
  mul_site _ := rfl
  unit_site _ := rfl
  swap_site _ _ := rfl
  parity_site _ := rfl
  scalar _ hx := hx

variable (F : PairFamily S) {u : ∀ a : Fin S.types, SiteMatrix ℂ S [a] [a]}

/-- The conjugation of the second component by a gauge. -/
def conjMap (u : ∀ a : Fin S.types, SiteMatrix ℂ S [a] [a]) (U U' : List (Fin S.types)) :
    MatPair S U U' →ₗ[ℂ] MatPair S U U' where
  toFun x := (x.1, word u U' * x.2 * (word u U)ᴴ)
  map_add' x y := by
    simp only [Prod.fst_add, Prod.snd_add, Matrix.mul_add, Matrix.add_mul, Prod.mk_add_mk]
  map_smul' c x := by
    simp only [Prod.smul_fst, Prod.smul_snd, Matrix.mul_smul, Matrix.smul_mul, RingHom.id_apply, Prod.smul_mk]

/-- **The conjugate of a pair family by a gauge**: the readings `x ↦ x₁` and `x ↦ u_{U'} x₂ u_U^*`. -/
def conj (hu : IsGauge u) : PairFamily S where
  V U U' := (F.V U U').map (conjMap u U U')
  one_mem U := ⟨(1, 1), F.one_mem U, by
    show ((1 : SiteMatrix ℂ S U U), word u U * 1 * (word u U)ᴴ) = (1, 1)
    rw [Matrix.mul_one, word_unitary_right hu.unitary_right]⟩
  mul_mem {U U' U'' x y} hx hy := by
    obtain ⟨x₀, hx₀, rfl⟩ := hx
    obtain ⟨y₀, hy₀, rfl⟩ := hy
    refine ⟨(y₀.1 * x₀.1, y₀.2 * x₀.2), F.mul_mem hx₀ hy₀, ?_⟩
    show ((y₀.1 * x₀.1, word u U'' * (y₀.2 * x₀.2) * (word u U)ᴴ) : MatPair S U U'') =
      (y₀.1 * x₀.1, word u U'' * y₀.2 * (word u U')ᴴ * (word u U' * x₀.2 * (word u U)ᴴ))
    congr 1
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (word u U')ᴴ, word_unitary_left hu.unitary_left, Matrix.one_mul]
  kron_mem {U U' W W' x y} hx hy := by
    obtain ⟨x₀, hx₀, rfl⟩ := hx
    obtain ⟨y₀, hy₀, rfl⟩ := hy
    refine ⟨(siteKron x₀.1 y₀.1, siteKron x₀.2 y₀.2), F.kron_mem hx₀ hy₀, ?_⟩
    show ((siteKron x₀.1 y₀.1, word u (U' ++ W') * siteKron x₀.2 y₀.2 * (word u (U ++ W))ᴴ) :
        MatPair S (U ++ W) (U' ++ W')) =
      (siteKron x₀.1 y₀.1, siteKron (word u U' * x₀.2 * (word u U)ᴴ) (word u W' * y₀.2 * (word u W)ᴴ))
    rw [word_append, word_append, kron_conjTranspose, kron_mul_kron, kron_mul_kron]
  adj_mem {U U' x} hx := by
    obtain ⟨x₀, hx₀, rfl⟩ := hx
    refine ⟨(x₀.1ᴴ, x₀.2ᴴ), F.adj_mem hx₀, ?_⟩
    show ((x₀.1ᴴ, word u U * x₀.2ᴴ * (word u U')ᴴ) : MatPair S U' U) =
      (x₀.1ᴴ, (word u U' * x₀.2 * (word u U)ᴴ)ᴴ)
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
  mul_site a := ⟨_, F.mul_site a, by
    show ((siteMul (𝕜 := ℂ) a, word u [a] * siteMul (𝕜 := ℂ) a * (word u [a, a])ᴴ) : MatPair S [a, a] [a]) =
      (siteMul a, siteMul a)
    rw [word_single, hu.mul a, Matrix.mul_assoc, word_unitary_right hu.unitary_right, Matrix.mul_one]⟩
  unit_site a := ⟨_, F.unit_site a, by
    show ((siteUnit (𝕜 := ℂ) a, word u [a] * siteUnit (𝕜 := ℂ) a * (word u [])ᴴ) : MatPair S [] [a]) =
      (siteUnit a, siteUnit a)
    rw [word_single, hu.unit a, word_nil, Matrix.conjTranspose_one, Matrix.mul_one]⟩
  swap_site a c := ⟨_, F.swap_site a c, by
    show ((siteSwap (𝕜 := ℂ) a c, word u [c, a] * siteSwap (𝕜 := ℂ) a c * (word u [a, c])ᴴ) :
        MatPair S [a, c] [c, a]) = (siteSwap a c, siteSwap a c)
    rw [← swap_word hu.even, Matrix.mul_assoc, word_unitary_right hu.unitary_right, Matrix.mul_one]⟩
  parity_site a := ⟨_, F.parity_site a, by
    show ((parityOp (𝕜 := ℂ) [a], word u [a] * parityOp (𝕜 := ℂ) [a] * (word u [a])ᴴ) : MatPair S [a] [a]) =
      (parityOp [a], parityOp [a])
    rw [word_single, hu.even a, Matrix.mul_assoc, hu.unitary_right a, Matrix.mul_one]⟩
  scalar x hx := by
    obtain ⟨x₀, hx₀, rfl⟩ := hx
    show x₀.1 = word u [] * x₀.2 * (word u [])ᴴ
    rw [word_nil, Matrix.conjTranspose_one, Matrix.one_mul, Matrix.mul_one]
    exact F.scalar x₀ hx₀

end PairFamily

end SymPlGH.Tensor.Symmetry.SitePair
