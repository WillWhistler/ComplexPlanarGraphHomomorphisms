module

public import SymPlGH.Even.Direct.BentCoupons
public import SymPlGH.Even.Direct.TransportedPassages
public import SymPlGH.Even.Direct.Table.TableBlocks

/-!
# A placed map of two letters into one letter, read in the coordinates of the table

See Section 14. A placed map `G`
from the physical word of `[x₁, x₂]` to that of `[x₃]` (three letters on physical words of two ports) whose
table is `κ L₃ R (L₁ ⊗ L₂)ᴴ` for charts `L_k` of the packets and a matrix `R` compresses, by the coordinates
`J_k` of the letters, to `κ (J₃ᴴ L₃) R (J₁ᴴ L₁ ⊗ J₂ᴴ L₂)ᴴ`.

* `passageBlock_mul_of_intertwine`: `Q (I ⊗ M) = (M ⊗ I) P` gives `h^Q_(j i) M = M h^P_(j i)`.
* `compress_pairSingle`: the compressed entry of the placed map.
* `IsBlockTransport.ofNatBlock`: a table letter whose blocks are read from a transported packet passage.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.CopyPartition SymPlGH.TwoSorted
open scoped BigOperators Matrix Kronecker

section Blocks

variable {D X Y : Type} [Fintype D] [DecidableEq D] [Fintype X] [Fintype Y]

/-- **An intertwiner commutes with the blocks** (Theorem 14.1): `Q (I ⊗ M) = (M ⊗ I) P` gives
`h^Q_(j i) M = M h^P_(j i)` for every pair of colours. -/
theorem passageBlock_mul_of_intertwine (Q : Matrix (Y × D) (D × Y) ℂ) (P : Matrix (X × D) (D × X) ℂ)
    (M : Matrix Y X ℂ) (h : Q * ((1 : Matrix D D ℂ) ⊗ₖ M) = (M ⊗ₖ (1 : Matrix D D ℂ)) * P) (j i : D) :
    passageBlock Q j i * M = M * passageBlock P j i := by
  ext y x
  have e := congrFun (congrFun h (y, j)) (i, x)
  simpa [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.one_apply, passageBlock] using e

end Blocks

section Transport

variable {X S : Type} [Fintype X] [DecidableEq X] [Fintype S] {q : ℕ}

/-- **A table letter read from a transported packet passage** (Theorem 14.1): if the blocks of `Q` are
those of the packet passage `P` carried by the unitary comparison `B` of the letter coordinates with the
chart and renumbered by `eX`, then `Q` is the block transport of `P` by the renumbered comparison. -/
theorem IsBlockTransport.ofNatBlock {d n : ℕ} (hd : n = d) (B : Matrix S X ℂ) (iso : Bᴴ * B = 1)
    (eX : S ≃ Fin d) (P : Matrix (X × Fin q) (Fin q × X) ℂ) (Q : Matrix (Fin n × Fin q) (Fin q × Fin n) ℂ)
    (read : ∀ (j i : Fin q) (a b : Fin n), Q (a, j) (i, b) =
      natBlock (reindexPassage eX (Equiv.refl (Fin q)) (transportCodePassage B P)) j i a b) :
    IsBlockTransport Q P (Matrix.of fun (a : Fin n) x => B (eX.symm (Fin.cast hd a)) x) := by
  subst hd
  have t := isBlockTransport_reindex_transport B iso eX P
  have e : Q = reindexPassage eX (Equiv.refl (Fin q)) (transportCodePassage B P) := by
    ext ⟨a, j⟩ ⟨i, b⟩
    rw [read j i a b, natBlock_lt _ j.isLt i.isLt a.isLt b.isLt]
    rfl
  subst e
  have hT : (Matrix.of fun (a : Fin n) x => B (eX.symm (Fin.cast rfl a)) x) = B.submatrix eX.symm id := by
    ext a x; rfl
  rw [hT]
  exact t

end Transport

section Compress

variable {q : ℕ} {P : Presentation q q} {K' : Type} [Field K'] [StarRing K'] {φ : K' →+* ℂ}
  {embedC : P.field.K →+* ℂ} (ι : P.field.K →+* K') (hι : ∀ z, φ (ι z) = embedC z)
  (starMap : ∀ z, φ (star z) = star (φ z))
  (fine : ℕ → List Bool) (embed : ℕ → ℕ → List (Fin q ⊕ Fin q) → K')

local notation "Colour" => Fin q ⊕ Fin q

/-- The word embedding of a one-letter word with fine word of length two is the letter embedding. -/
theorem wordEmbed_single_two {n : ℕ} (h : (fine n).length = 2) (a : ℕ) (y : Fin 2 → Colour) :
    wordEmbed fine embed [(n, false)] [a] (List.ofFn y) = embed n a (List.ofFn y) := by
  have hl : (orFine fine (n, false)).length = 2 := by simp [orFine, h]
  simp only [wordEmbed, orEmbed, Bool.false_eq_true, ite_false, hl]
  rw [List.take_of_length_le (by simp), List.drop_of_length_le (by simp)]
  simp [wordEmbed]

/-- The word embedding of a two-letter word is the product of the letter embeddings. -/
theorem wordEmbed_pair_two {n₁ n₂ : ℕ} (h₁ : (fine n₁).length = 2) (h₂ : (fine n₂).length = 2) (a b : ℕ)
    (x₁ x₂ : Fin 2 → Colour) :
    wordEmbed fine embed [(n₁, false), (n₂, false)] [a, b] (List.ofFn x₁ ++ List.ofFn x₂) =
      embed n₁ a (List.ofFn x₁) * embed n₂ b (List.ofFn x₂) := by
  have hl₁ : (orFine fine (n₁, false)).length = 2 := by simp [orFine, h₁]
  simp only [wordEmbed, orEmbed, Bool.false_eq_true, ite_false, hl₁]
  rw [List.take_append_of_le_length (by simp), List.take_of_length_le (by simp),
    List.drop_append_of_le_length (by simp), List.drop_of_length_le (le_of_eq (by simp)), List.nil_append]
  have hl₂ : (orFine fine (n₂, false)).length = 2 := by simp [orFine, h₂]
  rw [hl₂, List.take_of_length_le (by simp), List.drop_of_length_le (by simp)]
  simp [wordEmbed]

include hι starMap in
/-- **The compressed entry of a placed map of two letters into one letter** (Theorem 14.1): with the
coordinates `J_k` of the letters read in `ℂ`, the entry at the output `n` and the inputs `a`, `b` is
`Σ conj(J₃(y, n)) F(y, x₁ x₂) J₁(x₁, a) J₂(x₂, b)`, `F` the table of the map in `ℂ`. -/
theorem compress_pairSingle {n₁ n₂ n₃ : ℕ} (h₁ : (fine n₁).length = 2) (h₂ : (fine n₂).length = 2)
    (h₃ : (fine n₃).length = 2)
    {S₁ S₂ S₃ : Type} {d₁ d₂ d₃ : ℕ} (J₁ : Matrix (Fin 2 → Colour) S₁ ℂ) (J₂ : Matrix (Fin 2 → Colour) S₂ ℂ)
    (J₃ : Matrix (Fin 2 → Colour) S₃ ℂ) (e₁ : S₁ ≃ Fin d₁) (e₂ : S₂ ≃ Fin d₂) (e₃ : S₃ ≃ Fin d₃)
    (E₁ : ∀ (a : Fin d₁) (y : Fin 2 → Colour), φ (embed n₁ a (List.ofFn y)) = J₁ y (e₁.symm a))
    (E₂ : ∀ (a : Fin d₂) (y : Fin 2 → Colour), φ (embed n₂ a (List.ofFn y)) = J₂ y (e₂.symm a))
    (E₃ : ∀ (a : Fin d₃) (y : Fin 2 → Colour), φ (embed n₃ a (List.ofFn y)) = J₃ y (e₃.symm a))
    (Tab : Matrix (Fin (wordFine fine [(n₃, false)]).length → Colour)
      (Fin (wordFine fine [(n₁, false), (n₂, false)]).length → Colour) P.field.K)
    (F : Matrix (Fin 2 → Colour) (Fin (2 + 2) → Colour) ℂ)
    (l₃ : (wordFine fine [(n₃, false)]).length = 2) (l₁₂ : (wordFine fine [(n₁, false), (n₂, false)]).length = 2 + 2)
    (hTab : ∀ y x, embedC (Tab y x) = F (y ∘ Fin.cast l₃.symm) (x ∘ Fin.cast l₁₂.symm))
    (a b n : ℕ) (ha : a < d₁) (hb : b < d₂) (hn : n < d₃) :
    φ (compress ι fine embed [(n₁, false), (n₂, false)] [(n₃, false)] Tab [n] [a, b]) =
      ∑ y : Fin 2 → Colour, ∑ x₁ : Fin 2 → Colour, ∑ x₂ : Fin 2 → Colour,
        star (J₃ y (e₃.symm ⟨n, hn⟩)) * F y (Fin.append x₁ x₂) * J₁ x₁ (e₁.symm ⟨a, ha⟩) *
          J₂ x₂ (e₂.symm ⟨b, hb⟩) := by
  unfold compress
  rw [map_sum]
  let ey : (Fin 2 → Colour) ≃ (Fin (wordFine fine [(n₃, false)]).length → Colour) :=
    Equiv.arrowCongr (finCongr l₃.symm) (Equiv.refl _)
  let ex : (Fin 2 → Colour) × (Fin 2 → Colour) ≃ (Fin (wordFine fine [(n₁, false), (n₂, false)]).length → Colour) :=
    (Fin.appendEquiv 2 2).trans (Equiv.arrowCongr (finCongr l₁₂.symm) (Equiv.refl _))
  rw [← ey.sum_comp]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [map_sum, ← ex.sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x₁ _ => Finset.sum_congr rfl fun x₂ _ => ?_
  have hy : List.ofFn (ey y) = List.ofFn y := by
    change List.ofFn (y ∘ Fin.cast l₃) = _
    exact ofFn_comp_cast l₃ y
  have hx : List.ofFn (ex (x₁, x₂)) = List.ofFn x₁ ++ List.ofFn x₂ := by
    change List.ofFn (Fin.append x₁ x₂ ∘ Fin.cast l₁₂) = _
    rw [ofFn_comp_cast, List.ofFn_fin_append]
  have hy' : ey y ∘ Fin.cast l₃.symm = y := by funext k; simp [ey, Equiv.arrowCongr_apply]
  have hx' : ex (x₁, x₂) ∘ Fin.cast l₁₂.symm = Fin.append x₁ x₂ := by
    funext k; simp [ex, Equiv.arrowCongr_apply, Fin.appendEquiv]
  rw [map_mul, map_mul, starMap, hy, hx, wordEmbed_single_two fine embed h₃, wordEmbed_pair_two fine embed h₁ h₂,
    map_mul, hι, hTab, hy', hx']
  have e3 := E₃ ⟨n, hn⟩ y
  have e1 := E₁ ⟨a, ha⟩ x₁
  have e2 := E₂ ⟨b, hb⟩ x₂
  simp only at e3 e1 e2
  rw [e3, e1, e2]
  ring

include hι starMap in
/-- **The compressed entry of a placed map of one letter into two letters** (Theorem 14.1): the entry at
the outputs `a`, `b` and the input `n` is `Σ conj(J₁(x₁, a)) conj(J₂(x₂, b)) F(x₁ x₂, y) J₃(y, n)`. -/
theorem compress_singlePair {n₁ n₂ n₃ : ℕ} (h₁ : (fine n₁).length = 2) (h₂ : (fine n₂).length = 2)
    (h₃ : (fine n₃).length = 2)
    {S₁ S₂ S₃ : Type} {d₁ d₂ d₃ : ℕ} (J₁ : Matrix (Fin 2 → Colour) S₁ ℂ) (J₂ : Matrix (Fin 2 → Colour) S₂ ℂ)
    (J₃ : Matrix (Fin 2 → Colour) S₃ ℂ) (e₁ : S₁ ≃ Fin d₁) (e₂ : S₂ ≃ Fin d₂) (e₃ : S₃ ≃ Fin d₃)
    (E₁ : ∀ (a : Fin d₁) (y : Fin 2 → Colour), φ (embed n₁ a (List.ofFn y)) = J₁ y (e₁.symm a))
    (E₂ : ∀ (a : Fin d₂) (y : Fin 2 → Colour), φ (embed n₂ a (List.ofFn y)) = J₂ y (e₂.symm a))
    (E₃ : ∀ (a : Fin d₃) (y : Fin 2 → Colour), φ (embed n₃ a (List.ofFn y)) = J₃ y (e₃.symm a))
    (Tab : Matrix (Fin (wordFine fine [(n₁, false), (n₂, false)]).length → Colour)
      (Fin (wordFine fine [(n₃, false)]).length → Colour) P.field.K)
    (F : Matrix (Fin (2 + 2) → Colour) (Fin 2 → Colour) ℂ)
    (l₃ : (wordFine fine [(n₃, false)]).length = 2) (l₁₂ : (wordFine fine [(n₁, false), (n₂, false)]).length = 2 + 2)
    (hTab : ∀ x y, embedC (Tab x y) = F (x ∘ Fin.cast l₁₂.symm) (y ∘ Fin.cast l₃.symm))
    (a b n : ℕ) (ha : a < d₁) (hb : b < d₂) (hn : n < d₃) :
    φ (compress ι fine embed [(n₃, false)] [(n₁, false), (n₂, false)] Tab [a, b] [n]) =
      ∑ x₁ : Fin 2 → Colour, ∑ x₂ : Fin 2 → Colour, ∑ y : Fin 2 → Colour,
        star (J₁ x₁ (e₁.symm ⟨a, ha⟩)) * star (J₂ x₂ (e₂.symm ⟨b, hb⟩)) * F (Fin.append x₁ x₂) y *
          J₃ y (e₃.symm ⟨n, hn⟩) := by
  unfold compress
  rw [map_sum]
  let ey : (Fin 2 → Colour) ≃ (Fin (wordFine fine [(n₃, false)]).length → Colour) :=
    Equiv.arrowCongr (finCongr l₃.symm) (Equiv.refl _)
  let ex : (Fin 2 → Colour) × (Fin 2 → Colour) ≃ (Fin (wordFine fine [(n₁, false), (n₂, false)]).length → Colour) :=
    (Fin.appendEquiv 2 2).trans (Equiv.arrowCongr (finCongr l₁₂.symm) (Equiv.refl _))
  rw [← ex.sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x₁ _ => Finset.sum_congr rfl fun x₂ _ => ?_
  rw [map_sum, ← ey.sum_comp]
  refine Finset.sum_congr rfl fun y _ => ?_
  have hy : List.ofFn (ey y) = List.ofFn y := by
    change List.ofFn (y ∘ Fin.cast l₃) = _
    exact ofFn_comp_cast l₃ y
  have hx : List.ofFn (ex (x₁, x₂)) = List.ofFn x₁ ++ List.ofFn x₂ := by
    change List.ofFn (Fin.append x₁ x₂ ∘ Fin.cast l₁₂) = _
    rw [ofFn_comp_cast, List.ofFn_fin_append]
  have hy' : ey y ∘ Fin.cast l₃.symm = y := by funext k; simp [ey, Equiv.arrowCongr_apply]
  have hx' : ex (x₁, x₂) ∘ Fin.cast l₁₂.symm = Fin.append x₁ x₂ := by
    funext k; simp [ex, Equiv.arrowCongr_apply, Fin.appendEquiv]
  rw [map_mul, map_mul, starMap, hy, hx, wordEmbed_single_two fine embed h₃, wordEmbed_pair_two fine embed h₁ h₂,
    map_mul, hι, hTab, hy', hx', star_mul']
  have e3 := E₃ ⟨n, hn⟩ y
  have e1 := E₁ ⟨a, ha⟩ x₁
  have e2 := E₂ ⟨b, hb⟩ x₂
  simp only at e3 e1 e2
  rw [e3, e1, e2]

end Compress

section Charts

open SymPlGH.TwoSorted.MarkedRectangularOperator

variable {S₁ S₂ S₃ A₁ A₂ A₃ : Type} {l r : ℕ}

/-- The adjoint of an ordered product chart times another is the Kronecker product of the factor
products. -/
theorem orderedProductChart_conjTranspose_mul [Fintype S₁] [Fintype S₂] [Fintype A₁] [Fintype A₂] {m : ℕ} (L₁ : Matrix (Fin m → Fin l ⊕ Fin r) A₁ ℂ)
    (L₂ : Matrix (Fin m → Fin l ⊕ Fin r) A₂ ℂ) (J₁ : Matrix (Fin m → Fin l ⊕ Fin r) S₁ ℂ)
    (J₂ : Matrix (Fin m → Fin l ⊕ Fin r) S₂ ℂ) :
    (orderedProductChart L₁ L₂)ᴴ * orderedProductChart J₁ J₂ = (L₁ᴴ * J₁) ⊗ₖ (L₂ᴴ * J₂) := by
  unfold orderedProductChart
  rw [Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv, Matrix.submatrix_id_id,
    Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul]

/-- The sum over the colourings of two physical words of two letters is the sum over one colouring of the
joint word, read against the ordered product of the coordinates. -/
theorem orderedProductChart_append_apply (J₁ : Matrix (Fin 2 → Fin l ⊕ Fin r) S₁ ℂ)
    (J₂ : Matrix (Fin 2 → Fin l ⊕ Fin r) S₂ ℂ) (x₁ x₂ : Fin 2 → Fin l ⊕ Fin r) (a : S₁) (b : S₂) :
    orderedProductChart J₁ J₂ (Fin.append x₁ x₂) (a, b) = J₁ x₁ a * J₂ x₂ b := by
  change (J₁ ⊗ₖ J₂) ((Fin.appendEquiv 2 2).symm ((Fin.appendEquiv 2 2) (x₁, x₂))) (a, b) = _
  rw [Equiv.symm_apply_apply]
  rfl

/-- Summing over appended indices with two charts is summing against the ordered product chart. -/
theorem sum_append_pair [Fintype S₁] [Fintype S₂] (F : (Fin (2 + 2) → Fin l ⊕ Fin r) → ℂ) (J₁ : Matrix (Fin 2 → Fin l ⊕ Fin r) S₁ ℂ)
    (J₂ : Matrix (Fin 2 → Fin l ⊕ Fin r) S₂ ℂ) (a : S₁) (b : S₂) :
    ∑ x₁ : Fin 2 → Fin l ⊕ Fin r, ∑ x₂ : Fin 2 → Fin l ⊕ Fin r, F (Fin.append x₁ x₂) * J₁ x₁ a * J₂ x₂ b =
      ∑ x, F x * orderedProductChart J₁ J₂ x (a, b) := by
  rw [← (Fin.appendEquiv 2 2).sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x₁ _ => Finset.sum_congr rfl fun x₂ _ => ?_
  change _ = F (Fin.append x₁ x₂) * orderedProductChart J₁ J₂ (Fin.append x₁ x₂) (a, b)
  rw [orderedProductChart_append_apply, mul_assoc]

/-- **The chart sum of a map of two letters into one**: reading `κ L₃ R (L₁ ⊗ L₂)ᴴ` through coordinates
`J_k` gives `κ (J₃ᴴ L₃) R (J₁ᴴ L₁ ⊗ J₂ᴴ L₂)ᴴ`. -/
theorem pairSingle_chartSum [Fintype S₁] [Fintype S₂] [Fintype S₃] [Fintype A₁] [Fintype A₂] [Fintype A₃] (L₁ : Matrix (Fin 2 → Fin l ⊕ Fin r) A₁ ℂ)
    (L₂ : Matrix (Fin 2 → Fin l ⊕ Fin r) A₂ ℂ) (L₃ : Matrix (Fin 2 → Fin l ⊕ Fin r) A₃ ℂ)
    (J₁ : Matrix (Fin 2 → Fin l ⊕ Fin r) S₁ ℂ) (J₂ : Matrix (Fin 2 → Fin l ⊕ Fin r) S₂ ℂ)
    (J₃ : Matrix (Fin 2 → Fin l ⊕ Fin r) S₃ ℂ) (R : Matrix A₃ (A₁ × A₂) ℂ) (κ : ℂ) (n : S₃) (a : S₁) (b : S₂) :
    ∑ y : Fin 2 → Fin l ⊕ Fin r, ∑ x₁ : Fin 2 → Fin l ⊕ Fin r, ∑ x₂ : Fin 2 → Fin l ⊕ Fin r,
        star (J₃ y n) * (κ • (L₃ * R * (orderedProductChart L₁ L₂)ᴴ)) y (Fin.append x₁ x₂) * J₁ x₁ a * J₂ x₂ b =
      κ * ((J₃ᴴ * L₃) * R * ((J₁ᴴ * L₁) ⊗ₖ (J₂ᴴ * L₂))ᴴ) n (a, b) := by
  have step : ∀ y : Fin 2 → Fin l ⊕ Fin r,
      ∑ x₁ : Fin 2 → Fin l ⊕ Fin r, ∑ x₂ : Fin 2 → Fin l ⊕ Fin r,
        star (J₃ y n) * (κ • (L₃ * R * (orderedProductChart L₁ L₂)ᴴ)) y (Fin.append x₁ x₂) * J₁ x₁ a * J₂ x₂ b =
      star (J₃ y n) * ∑ x, (κ • (L₃ * R * (orderedProductChart L₁ L₂)ᴴ)) y x * orderedProductChart J₁ J₂ x (a, b) := by
    intro y
    rw [← sum_append_pair, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x₁ _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun x₂ _ => by ring
  rw [Finset.sum_congr rfl fun y _ => step y]
  have e : J₃ᴴ * (κ • (L₃ * R * (orderedProductChart L₁ L₂)ᴴ)) * orderedProductChart J₁ J₂ =
      κ • ((J₃ᴴ * L₃) * R * ((J₁ᴴ * L₁) ⊗ₖ (J₂ᴴ * L₂))ᴴ) := by
    rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, Matrix.conjTranspose_conjTranspose,
      ← orderedProductChart_conjTranspose_mul, Matrix.mul_smul, Matrix.smul_mul]
    simp only [Matrix.mul_assoc]
  have lhs : ∀ (F : Matrix (Fin 2 → Fin l ⊕ Fin r) (Fin (2 + 2) → Fin l ⊕ Fin r) ℂ),
      ∑ y, star (J₃ y n) * ∑ x, F y x * orderedProductChart J₁ J₂ x (a, b) =
        (J₃ᴴ * F * orderedProductChart J₁ J₂) n (a, b) := by
    intro F
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring
  rw [lhs, e, Matrix.smul_apply, smul_eq_mul]

/-- **The chart sum of a map of one letter into two**: reading `κ (L₁ ⊗ L₂) R' L₃ᴴ` through coordinates `J_k`
gives `κ (J₁ᴴ L₁ ⊗ J₂ᴴ L₂) R' (J₃ᴴ L₃)ᴴ`. -/
theorem singlePair_chartSum [Fintype S₁] [Fintype S₂] [Fintype S₃] [Fintype A₁] [Fintype A₂] [Fintype A₃]
    (L₁ : Matrix (Fin 2 → Fin l ⊕ Fin r) A₁ ℂ)
    (L₂ : Matrix (Fin 2 → Fin l ⊕ Fin r) A₂ ℂ) (L₃ : Matrix (Fin 2 → Fin l ⊕ Fin r) A₃ ℂ)
    (J₁ : Matrix (Fin 2 → Fin l ⊕ Fin r) S₁ ℂ) (J₂ : Matrix (Fin 2 → Fin l ⊕ Fin r) S₂ ℂ)
    (J₃ : Matrix (Fin 2 → Fin l ⊕ Fin r) S₃ ℂ) (R' : Matrix (A₁ × A₂) A₃ ℂ) (κ : ℂ) (n : S₃) (a : S₁) (b : S₂) :
    ∑ x₁ : Fin 2 → Fin l ⊕ Fin r, ∑ x₂ : Fin 2 → Fin l ⊕ Fin r, ∑ y : Fin 2 → Fin l ⊕ Fin r,
        star (J₁ x₁ a) * star (J₂ x₂ b) * (κ • (orderedProductChart L₁ L₂ * R' * L₃ᴴ)) (Fin.append x₁ x₂) y *
          J₃ y n =
      κ * (((J₁ᴴ * L₁) ⊗ₖ (J₂ᴴ * L₂)) * R' * (J₃ᴴ * L₃)ᴴ) (a, b) n := by
  have e : (orderedProductChart J₁ J₂)ᴴ * (κ • (orderedProductChart L₁ L₂ * R' * L₃ᴴ)) * J₃ =
      κ • (((J₁ᴴ * L₁) ⊗ₖ (J₂ᴴ * L₂)) * R' * (J₃ᴴ * L₃)ᴴ) := by
    rw [← orderedProductChart_conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      Matrix.mul_smul, Matrix.smul_mul]
    simp only [Matrix.mul_assoc]
  have lhs : ∑ x₁ : Fin 2 → Fin l ⊕ Fin r, ∑ x₂ : Fin 2 → Fin l ⊕ Fin r, ∑ y : Fin 2 → Fin l ⊕ Fin r,
        star (J₁ x₁ a) * star (J₂ x₂ b) * (κ • (orderedProductChart L₁ L₂ * R' * L₃ᴴ)) (Fin.append x₁ x₂) y *
          J₃ y n =
      ((orderedProductChart J₁ J₂)ᴴ * (κ • (orderedProductChart L₁ L₂ * R' * L₃ᴴ)) * J₃) (a, b) n := by
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Finset.sum_mul]
    conv_rhs => rw [Finset.sum_comm, ← (Fin.appendEquiv 2 2).sum_comp, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun x₁ _ => Finset.sum_congr rfl fun x₂ _ => ?_
    change _ = ∑ y, (star (orderedProductChart J₁ J₂ (Fin.append x₁ x₂) (a, b)) *
      (κ • (orderedProductChart L₁ L₂ * R' * L₃ᴴ)) (Fin.append x₁ x₂) y) * J₃ y n
    rw [orderedProductChart_append_apply, star_mul']
  rw [lhs, e, Matrix.smul_apply, smul_eq_mul]

/-- **The transports of a word of two letters and of one letter read the chart product**: with the charts
`T_k` of the letters, the entry of `T₃ (κ R) (T₁ ⊗ T₂)ᴴ` at the assignments `(n)`, `(a, b)` is
`κ (T₃ R (T₁ ⊗ T₂)ᴴ)(n, (a, b))`. -/
theorem transport_pairSingle [Fintype A₁] [Fintype A₂] [Fintype A₃] {dim : ℕ → ℕ} (x₁ x₂ x₃ : Letter)
    (T₁ : Matrix (Fin (dim x₁.1)) A₁ ℂ) (T₂ : Matrix (Fin (dim x₂.1)) A₂ ℂ) (T₃ : Matrix (Fin (dim x₃.1)) A₃ ℂ)
    (R : Matrix A₃ (A₁ × A₂) ℂ) (κ : ℂ) (n : Fin (dim x₃.1)) (a : Fin (dim x₁.1)) (b : Fin (dim x₂.1)) :
    ((Matrix.of fun (y : WordAssign dim [x₃]) z => T₃ y.1 z) * (κ • R) *
        (T₁ ⊗ₖ (Matrix.of fun (u : WordAssign dim [x₂]) z => T₂ u.1 z))ᴴ) ((n, ()) : WordAssign dim [x₃])
        ((a, (b, ())) : WordAssign dim [x₁, x₂]) =
      κ * (T₃ * R * (T₁ ⊗ₖ T₂)ᴴ) n (a, b) := by
  change ∑ c, (∑ z, T₃ n z * (κ • R) z c) *
      star ((T₁ ⊗ₖ (Matrix.of fun (u : WordAssign dim [x₂]) z => T₂ u.1 z)) (a, (b, ())) c) =
    κ * ∑ c, (∑ z, T₃ n z * R z c) * star ((T₁ ⊗ₖ T₂) (a, b) c)
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  have e : ∑ z, T₃ n z * (κ • R) z c = κ * ∑ z, T₃ n z * R z c := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [Matrix.smul_apply, smul_eq_mul]
    ring
  rw [e]
  obtain ⟨c₁, c₂⟩ := c
  have hb : (Matrix.of fun (u : WordAssign dim [x₂]) z => T₂ u.1 z) ((b, ()) : WordAssign dim [x₂]) c₂ = T₂ b c₂ :=
    rfl
  simp only [Matrix.kroneckerMap_apply, hb]
  ring

/-- **The transports of a word of one letter and of two letters read the chart product** : the entry of
`(T₁ ⊗ T₂) (κ R') T₃ᴴ` at the assignments `(a, b)`, `(n)` is `κ ((T₁ ⊗ T₂) R' T₃ᴴ)((a, b), n)`. -/
theorem transport_singlePair [Fintype A₁] [Fintype A₂] [Fintype A₃] {dim : ℕ → ℕ} (x₁ x₂ x₃ : Letter)
    (T₁ : Matrix (Fin (dim x₁.1)) A₁ ℂ) (T₂ : Matrix (Fin (dim x₂.1)) A₂ ℂ) (T₃ : Matrix (Fin (dim x₃.1)) A₃ ℂ)
    (R' : Matrix (A₁ × A₂) A₃ ℂ) (κ : ℂ) (n : Fin (dim x₃.1)) (a : Fin (dim x₁.1)) (b : Fin (dim x₂.1)) :
    ((T₁ ⊗ₖ (Matrix.of fun (u : WordAssign dim [x₂]) z => T₂ u.1 z)) * (κ • R') *
        (Matrix.of fun (y : WordAssign dim [x₃]) z => T₃ y.1 z)ᴴ) ((a, (b, ())) : WordAssign dim [x₁, x₂])
        ((n, ()) : WordAssign dim [x₃]) =
      κ * ((T₁ ⊗ₖ T₂) * R' * T₃ᴴ) (a, b) n := by
  change ∑ c, (∑ z : A₁ × A₂, (T₁ ⊗ₖ (Matrix.of fun (u : WordAssign dim [x₂]) z => T₂ u.1 z)) (a, (b, ())) z *
      (κ • R') z c) * star (T₃ n c) =
    κ * ∑ c, (∑ z : A₁ × A₂, (T₁ ⊗ₖ T₂) (a, b) z * R' z c) * star (T₃ n c)
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  have e : ∑ z : A₁ × A₂, (T₁ ⊗ₖ (Matrix.of fun (u : WordAssign dim [x₂]) z => T₂ u.1 z)) (a, (b, ())) z *
      (κ • R') z c = κ * ∑ z : A₁ × A₂, (T₁ ⊗ₖ T₂) (a, b) z * R' z c := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun z _ => ?_
    obtain ⟨c₁, c₂⟩ := z
    have hb : (Matrix.of fun (u : WordAssign dim [x₂]) z => T₂ u.1 z) ((b, ()) : WordAssign dim [x₂]) c₂ = T₂ b c₂ :=
      rfl
    rw [Matrix.smul_apply, smul_eq_mul]
    simp only [Matrix.kroneckerMap_apply, hb]
    ring
  rw [e]
  ring

/-- **The product of the vacua in the letter coordinates** (Section 14): for isometric comparisons `B_k` and
`R (ω ⊗ ω) = ω` (`ω` the root vector), `Σ_(s₁ s₂) (B₃ R (B₁ ⊗ B₂)ᴴ)(n, (s₁, s₂)) B₁(s₁, r) B₂(s₂, r) = B₃(n, r)`. -/
theorem chartProduct_vacuum [Fintype S₁] [Fintype S₂] [Fintype A₁] [Fintype A₂] [Fintype A₃]
    [DecidableEq A₁] [DecidableEq A₂] [DecidableEq A₃]
    (B₁ : Matrix S₁ A₁ ℂ) (B₂ : Matrix S₂ A₂ ℂ) (B₃ : Matrix S₃ A₃ ℂ) (iso₁ : B₁ᴴ * B₁ = 1) (iso₂ : B₂ᴴ * B₂ = 1)
    (R : Matrix A₃ (A₁ × A₂) ℂ) (r₁ : A₁) (r₂ : A₂) (r₃ : A₃)
    (vac : R *ᵥ Pi.single (r₁, r₂) 1 = Pi.single r₃ 1) (n : S₃) :
    ∑ s₁, ∑ s₂, (B₃ * R * (B₁ ⊗ₖ B₂)ᴴ) n (s₁, s₂) * (B₁ s₁ r₁ * B₂ s₂ r₂) = B₃ n r₃ := by
  have e : B₃ * R * (B₁ ⊗ₖ B₂)ᴴ * (B₁ ⊗ₖ B₂) = B₃ * R := by
    rw [Matrix.mul_assoc, Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, iso₁, iso₂,
      Matrix.one_kronecker_one, Matrix.mul_one]
  have e' := congrFun (congrFun e n) (r₁, r₂)
  rw [Matrix.mul_apply, Fintype.sum_prod_type] at e'
  simp only [Matrix.kroneckerMap_apply] at e'
  rw [e', Matrix.mul_apply]
  have col : ∀ z, R z (r₁, r₂) = (Pi.single r₃ 1 : A₃ → ℂ) z := by
    intro z
    rw [← vac, Matrix.mulVec_single_one]
    rfl
  simp only [col, Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- **The adjoint product of the vacuum in the letter coordinates** (Section 14): for an isometric comparison
`B₃` and `Rᴴ ω = ω ⊗ ω`, `Σ_s ((B₁ ⊗ B₂) Rᴴ B₃ᴴ)(p, s) B₃(s, r) = (B₁ ⊗ B₂)(p, (r, r))`. -/
theorem chartAdjoint_vacuum [Fintype S₁] [Fintype S₂] [Fintype S₃] [Fintype A₁] [Fintype A₂] [Fintype A₃]
    [DecidableEq A₁] [DecidableEq A₂] [DecidableEq A₃]
    (B₁ : Matrix S₁ A₁ ℂ) (B₂ : Matrix S₂ A₂ ℂ) (B₃ : Matrix S₃ A₃ ℂ) (iso₃ : B₃ᴴ * B₃ = 1)
    (R : Matrix A₃ (A₁ × A₂) ℂ) (r₁ : A₁) (r₂ : A₂) (r₃ : A₃)
    (vac : Rᴴ *ᵥ Pi.single r₃ 1 = Pi.single (r₁, r₂) 1) (s₁ : S₁) (s₂ : S₂) :
    ∑ s, ((B₁ ⊗ₖ B₂) * Rᴴ * B₃ᴴ) (s₁, s₂) s * B₃ s r₃ = B₁ s₁ r₁ * B₂ s₂ r₂ := by
  have e : (B₁ ⊗ₖ B₂) * Rᴴ * B₃ᴴ * B₃ = (B₁ ⊗ₖ B₂) * Rᴴ := by
    rw [Matrix.mul_assoc, iso₃, Matrix.mul_one]
  have e' := congrFun (congrFun e (s₁, s₂)) r₃
  rw [Matrix.mul_apply] at e'
  rw [e', Matrix.mul_apply]
  have col : ∀ z, Rᴴ z r₃ = (Pi.single (r₁, r₂) 1 : A₁ × A₂ → ℂ) z := by
    intro z
    rw [← vac, Matrix.mulVec_single_one]
    rfl
  simp only [col, Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
    Matrix.kroneckerMap_apply]

end Charts


end SymPlGH.Record.Direct
