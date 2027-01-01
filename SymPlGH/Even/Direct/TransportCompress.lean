module

public import SymPlGH.Even.Direct.ProductCompress
public import SymPlGH.Problem.Marked.MarkedProbeChoiRead

/-!
# A placed map of a letter and a current, read in the coordinates of the table

See Section 14. A placed map `G` from the
physical word of `[y, M]` to that of `[N, y]` (`y` an oriented letter of any length, `M`, `N` letters on physical
words of two ports) compresses, by the coordinates of the three letters read in `ℂ`, to the entry of
`(J_N ⊗ J_y)ᴴ F (J_y ⊗ J_M)`, `F` the table of `G` in `ℂ` (`compress_transport`). For the table
`c (K ⊗ J_y) C (J_y ⊗ K)ᴴ` of a cable `C` with the pin chart `K` of the two ports, this is
`c ((J_Nᴴ K) ⊗ 1) C (1 ⊗ (Kᴴ J_M))` (`orderedProductChart_conj_mul`).

* `wordEmbed_pair_gen`, `compress_transport`, `orderedProductChart_conj_mul`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.CopyPartition SymPlGH.TwoSorted SymPlGH.TwoSorted.MarkedRectangularOperator
open scoped BigOperators Matrix Kronecker

section Compress

variable {q : ℕ} {P : Presentation q q} {K' : Type} [Field K'] [StarRing K'] {φ : K' →+* ℂ}
  {embedC : P.field.K →+* ℂ} (ι : P.field.K →+* K') (hι : ∀ z, φ (ι z) = embedC z)
  (starMap : ∀ z, φ (star z) = star (φ z))
  (fine : ℕ → List Bool) (embed : ℕ → ℕ → List (Fin q ⊕ Fin q) → K')

local notation "Colour" => Fin q ⊕ Fin q

/-- The coordinates of a word of two oriented letters on a concatenated colouring. -/
theorem wordEmbed_pair_gen (x z : Letter) (b a : ℕ) {ℓ m : ℕ} (hx : (orFine fine x).length = ℓ)
    (hz : (orFine fine z).length = m) (w₁ : Fin ℓ → Colour) (w₂ : Fin m → Colour) :
    wordEmbed fine embed [x, z] [b, a] (List.ofFn w₁ ++ List.ofFn w₂) =
      orEmbed embed x b (List.ofFn w₁) * orEmbed embed z a (List.ofFn w₂) := by
  simp only [wordEmbed, hx, hz]
  rw [List.take_append_of_le_length (by simp), List.take_of_length_le (by simp),
    List.drop_append_of_le_length (by simp), List.drop_of_length_le (le_of_eq (by simp)), List.nil_append,
    List.take_of_length_le (by simp), List.drop_of_length_le (by simp)]
  simp [wordEmbed]

include hι starMap in
/-- **The compressed entry of a placed map of a letter and a current** (Theorem 14.1): with the coordinates `J_y`
of the oriented letter `y` and `J_M`, `J_N` of two letters on two ports read in `ℂ`, the entry at the outputs `n, j`
and the inputs `b, a` is the entry of `(J_N ⊗ J_y)ᴴ F (J_y ⊗ J_M)`, `F` the table of the map in `ℂ`. -/
theorem compress_transport {y : Letter} {nM nN ℓ : ℕ} (hy : (orFine fine y).length = ℓ)
    (hM : (fine nM).length = 2) (hN : (fine nN).length = 2)
    {dy dM dN : ℕ} (Jy : Matrix (Fin ℓ → Colour) (Fin dy) ℂ) (JM : Matrix (Fin 2 → Colour) (Fin dM) ℂ)
    (JN : Matrix (Fin 2 → Colour) (Fin dN) ℂ)
    (Ey : ∀ (j : Fin dy) (w : Fin ℓ → Colour), φ (orEmbed embed y j.val (List.ofFn w)) = Jy w j)
    (EM : ∀ (a : Fin dM) (w : Fin 2 → Colour), φ (embed nM a.val (List.ofFn w)) = JM w a)
    (EN : ∀ (n : Fin dN) (w : Fin 2 → Colour), φ (embed nN n.val (List.ofFn w)) = JN w n)
    (Tab : Matrix (Fin (wordFine fine [(nN, false), y]).length → Colour)
      (Fin (wordFine fine [y, (nM, false)]).length → Colour) P.field.K)
    (F : Matrix (Fin (2 + ℓ) → Colour) (Fin (ℓ + 2) → Colour) ℂ)
    (lV : (wordFine fine [(nN, false), y]).length = 2 + ℓ) (lU : (wordFine fine [y, (nM, false)]).length = ℓ + 2)
    (hTab : ∀ Y X, embedC (Tab Y X) = F (Y ∘ Fin.cast lV.symm) (X ∘ Fin.cast lU.symm))
    (n j b a : ℕ) (hn : n < dN) (hj : j < dy) (hb : b < dy) (ha : a < dM) :
    φ (compress ι fine embed [y, (nM, false)] [(nN, false), y] Tab [n, j] [b, a]) =
      ((orderedProductChart JN Jy)ᴴ * F * orderedProductChart Jy JM) (⟨n, hn⟩, ⟨j, hj⟩) (⟨b, hb⟩, ⟨a, ha⟩) := by
  have hMo : (orFine fine (nM, false)).length = 2 := by simpa [orFine] using hM
  have hNo : (orFine fine (nN, false)).length = 2 := by simpa [orFine] using hN
  unfold compress
  rw [map_sum]
  let ey : (Fin (2 + ℓ) → Colour) ≃ (Fin (wordFine fine [(nN, false), y]).length → Colour) :=
    Equiv.arrowCongr (finCongr lV.symm) (Equiv.refl _)
  let ex : (Fin (ℓ + 2) → Colour) ≃ (Fin (wordFine fine [y, (nM, false)]).length → Colour) :=
    Equiv.arrowCongr (finCongr lU.symm) (Equiv.refl _)
  rw [← ey.sum_comp]
  simp only [Matrix.mul_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun Y _ => ?_
  rw [map_sum, ← ex.sum_comp]
  refine Finset.sum_congr rfl fun X _ => ?_
  have hY : List.ofFn (ey Y) = List.ofFn (fun i : Fin 2 => Y (Fin.castAdd ℓ i)) ++
      List.ofFn (fun i : Fin ℓ => Y (Fin.natAdd 2 i)) := by
    change List.ofFn (Y ∘ Fin.cast lV) = _
    rw [ofFn_comp_cast, List.ofFn_add]
    rfl
  have hX : List.ofFn (ex X) = List.ofFn (fun i : Fin ℓ => X (Fin.castAdd 2 i)) ++
      List.ofFn (fun i : Fin 2 => X (Fin.natAdd ℓ i)) := by
    change List.ofFn (X ∘ Fin.cast lU) = _
    rw [ofFn_comp_cast, List.ofFn_add]
    rfl
  have hY' : ey Y ∘ Fin.cast lV.symm = Y := by funext k; simp [ey, Equiv.arrowCongr_apply]
  have hX' : ex X ∘ Fin.cast lU.symm = X := by funext k; simp [ex, Equiv.arrowCongr_apply]
  rw [map_mul, map_mul, starMap, hY, hX, wordEmbed_pair_gen fine embed _ _ _ _ hNo hy,
    wordEmbed_pair_gen fine embed _ _ _ _ hy hMo, hι, hTab, hY', hX']
  have oN : ∀ c, orEmbed embed (nN, false) n c = embed nN n c := fun c => rfl
  have oM : ∀ c, orEmbed embed (nM, false) a c = embed nM a c := fun c => rfl
  have eN := EN ⟨n, hn⟩ (fun i : Fin 2 => Y (Fin.castAdd ℓ i))
  have ej := Ey ⟨j, hj⟩ (fun i : Fin ℓ => Y (Fin.natAdd 2 i))
  have eb := Ey ⟨b, hb⟩ (fun i : Fin ℓ => X (Fin.castAdd 2 i))
  have eM := EM ⟨a, ha⟩ (fun i : Fin 2 => X (Fin.natAdd ℓ i))
  simp only at eN ej eb eM
  rw [oN, oM, map_mul, map_mul, star_mul', eN, ej, eb, eM]
  simp only [orderedProductChart, Matrix.conjTranspose_apply, Matrix.submatrix_apply, id, Matrix.kroneckerMap_apply,
    star_mul']
  simp only [Fin.appendEquiv, Equiv.coe_fn_symm_mk]

end Compress

section Charts

variable {l r : ℕ}

/-- `(A ⊗ B)ᴴ (C ⊗ D) = (Aᴴ C) ⊗ (Bᴴ D)` for ordered product charts. -/
theorem orderedProductChart_conj_mul {n m : ℕ} {X Y U V : Type*} [Fintype X] [Fintype Y] [Fintype U] [Fintype V]
    (A : Matrix (Fin n → Fin l ⊕ Fin r) X ℂ) (B : Matrix (Fin m → Fin l ⊕ Fin r) Y ℂ)
    (C : Matrix (Fin n → Fin l ⊕ Fin r) U ℂ) (D : Matrix (Fin m → Fin l ⊕ Fin r) V ℂ) :
    (orderedProductChart A B)ᴴ * orderedProductChart C D = (Aᴴ * C) ⊗ₖ (Bᴴ * D) := by
  unfold orderedProductChart
  rw [Matrix.conjTranspose_submatrix]
  change ((A ⊗ₖ B)ᴴ).submatrix (Equiv.refl (X × Y)) (Fin.appendEquiv n m).symm *
    (C ⊗ₖ D).submatrix (Fin.appendEquiv n m).symm (Equiv.refl (U × V)) = _
  rw [Matrix.submatrix_mul_equiv]
  simp only [Equiv.coe_refl, Matrix.submatrix_id_id, Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul]

end Charts

end SymPlGH.Record.Direct
