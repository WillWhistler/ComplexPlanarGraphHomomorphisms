module

public import SymPlGH.Evaluation.Symmetric.Passage
public import SymPlGH.Core.ProbeHalfBraidMatrices

/-!
# The half-braid of a passage and its compression to an invariant range

See Section 17 and Lemma 13.19 (the braid relations of a code, Lemma 13.9).

The crossing `c W W` of a word with itself under a passage satisfies the half-braid with itself
(`Passage.probeHalfBraid`), from the reverse hexagon and the naturality of the crossing for the
crossing itself. Compressing a crossing by an isometric chart of a range it preserves keeps the
half-braid (`probeHalfBraid_compress`). The crossings with the empty word are the identity
(`Passage.c_empty_left`, `Passage.c_empty_right`), from the unitors of the braiding.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Decision.Spaces

open Matrix SymPlGH.CopyPartition CategoryTheory MonoidalCategory
open scoped Matrix Kronecker
open OrderedCoordinateMatrix Word

section HexagonEntries
variable {I : Type} [Fintype I] [DecidableEq I] (c : Matrix (I × I) (I × I) ℂ)
  (cX : Matrix (I × (I × I)) ((I × I) × I) ℂ)

/-- The entries of the crossing of a pair word with a word, by the reverse hexagon. -/
theorem hexEntry_of
    (hex : ofEquiv (Equiv.prodAssoc I I I).symm * cX * ofEquiv (Equiv.prodAssoc I I I).symm =
      (c ⊗ₖ (1 : Matrix I I ℂ)) * ofEquiv (Equiv.prodAssoc I I I).symm * ((1 : Matrix I I ℂ) ⊗ₖ c))
    (z x y x0 y0 z0 : I) :
    cX (z, (x, y)) ((x0, y0), z0) = ∑ w, c (z, x) (x0, w) * c (w, y) (y0, z0) := by
  have h := congrFun (congrFun hex ((z, x), y)) (x0, (y0, z0))
  simp [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.one_apply] at h
  rw [← h, Finset.sum_eq_single z (fun b _ hb => by simp [Ne.symm hb]) (by simp),
    Finset.sum_eq_single x (fun b _ hb => by simp [Ne.symm hb]) (by simp),
    Finset.sum_eq_single y (fun b _ hb => by simp [Ne.symm hb]) (by simp)]
  simp

/-- A crossing whose pair crossing is given by the reverse hexagon and is natural for the crossing
itself satisfies the half-braid with itself (the Yang–Baxter equation). -/
theorem probeHalfBraid_of_hexagon
    (hex : ∀ z x y x0 y0 z0 : I, cX (z, (x, y)) ((x0, y0), z0) = ∑ w, c (z, x) (x0, w) * c (w, y) (y0, z0))
    (nat : cX * (c ⊗ₖ (1 : Matrix I I ℂ)) = ((1 : Matrix I I ℂ) ⊗ₖ c) * cX) :
    ProbeHalfBraid c c c := by
  intro p u q v
  ext x y
  have h := congrFun (congrFun nat (x, (v, u))) ((p, q), y)
  simp [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.one_apply, hex] at h
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, passageBlock,
    Fintype.sum_prod_type]
  rw [← h]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_comm _ _
end HexagonEntries

/-- **The crossing of a word with itself satisfies the Yang–Baxter equation**, in the half-braid
form (Section 17: the braiding by a passage). -/
theorem Passage.probeHalfBraid {L : Type} {F : Alphabet L} (T : Passage F) (W : Word L) :
    ProbeHalfBraid (T.c W W) (T.c W W) (T.c W W) :=
  probeHalfBraid_of_hexagon (T.c W W) (T.c (.tensor W W) W)
    (hexEntry_of (T.c W W) (T.c (.tensor W W) W) (T.hexagon_reverse W W W))
    (T.natural_left (T.mem W W) W)


section UnitCrossing
variable {I : Type} [Fintype I] [DecidableEq I]

/-- A passage through the unit that is the unit swap on the left has the identity entries. -/
theorem entry_of_unitLeft (M : Matrix (I × Unit) (Unit × I) ℂ)
    (h : ofEquiv (Equiv.prodUnique I Unit) * M = ofEquiv (Equiv.uniqueProd I Unit)) (x x' : I) :
    M (x, ()) ((), x') = if x = x' then 1 else 0 := by
  have e := congrFun (congrFun h x) ((), x')
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, ofEquiv_apply, Fintype.univ_unit,
    Finset.sum_singleton] at e
  rw [Finset.sum_eq_single x (fun b _ hb => by simp [Ne.symm hb]) (by simp)] at e
  simp only [Equiv.prodUnique_apply, Equiv.uniqueProd_apply, ite_true, one_mul] at e
  convert e using 2
  by_cases hx : x = x' <;> simp [hx]

/-- A passage through the unit that is the unit swap on the right has the identity entries. -/
theorem entry_of_unitRight (M : Matrix (Unit × I) (I × Unit) ℂ)
    (h : ofEquiv (Equiv.uniqueProd I Unit) * M = ofEquiv (Equiv.prodUnique I Unit)) (x x' : I) :
    M ((), x) (x', ()) = if x = x' then 1 else 0 := by
  have e := congrFun (congrFun h x) (x', ())
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, ofEquiv_apply, Fintype.univ_unit,
    Finset.sum_singleton] at e
  rw [Finset.sum_eq_single x (fun b _ hb => by simp [Ne.symm hb]) (by simp)] at e
  simp only [Equiv.prodUnique_apply, Equiv.uniqueProd_apply, ite_true, one_mul] at e
  convert e using 2
  by_cases hx : x = x' <;> simp [hx]

end UnitCrossing

variable {L : Type} {F : Alphabet L}


/-- The crossing of the empty word with a word is the identity (the braiding with the unit is the
unitor). -/
theorem Passage.c_empty_left (T : Passage F) (W : Word L) (x x' : Index F.dim W) :
    T.c .empty W (x, ()) ((), x') = if x = x' then 1 else 0 :=
  let _ := Obj.braidedOfPassage T
  entry_of_unitLeft (T.c .empty W)
    (congrArg Obj.read (braiding_rightUnitor (C := Obj F) (⟨W⟩ : Obj F))) x x'

/-- The crossing of a word with the empty word is the identity. -/
theorem Passage.c_empty_right (T : Passage F) (W : Word L) (x x' : Index F.dim W) :
    T.c W .empty ((), x) (x', ()) = if x = x' then 1 else 0 :=
  let _ := Obj.braidedOfPassage T
  entry_of_unitRight (T.c W .empty)
    (congrArg Obj.read (braiding_leftUnitor (C := Obj F) (⟨W⟩ : Obj F))) x x'

end SymPlGH.Decision.Spaces

namespace SymPlGH.CopyPartition

open Matrix
open scoped Matrix Kronecker

variable {I K : Type} [Fintype I] [DecidableEq I] [Fintype K] [DecidableEq K]

private theorem compress_product {A B : Type} [Fintype A] [Fintype B] (J : Matrix A B ℂ)
    (P : Matrix A A ℂ) (range : J * Jᴴ = P) (fix : P * J = J) (X Y : Matrix A A ℂ)
    (comm : P * Y = Y * P) :
    (Jᴴ * X * J) * (Jᴴ * Y * J) = Jᴴ * (X * Y) * J := by
  calc (Jᴴ * X * J) * (Jᴴ * Y * J) = Jᴴ * X * ((J * Jᴴ) * Y * J) := by
        simp only [Matrix.mul_assoc]
    _ = Jᴴ * (X * Y) * J := by
        rw [range, comm, Matrix.mul_assoc Y P J, fix]; simp only [Matrix.mul_assoc]

/-- Compressing a crossing by an isometric chart of an invariant range keeps the half-braid of the
crossing with itself. -/
theorem probeHalfBraid_compress (c : Matrix (I × I) (I × I) ℂ) (Q : Matrix I I ℂ)
    (ι : Matrix I K ℂ) (iso : ιᴴ * ι = 1) (range : ι * ιᴴ = Q)
    (comm : c * (Q ⊗ₖ Q) = (Q ⊗ₖ Q) * c) (braid : ProbeHalfBraid c c c) :
    let E := (ι ⊗ₖ ι)ᴴ * c * (ι ⊗ₖ ι)
    ProbeHalfBraid E E E := by
  intro E
  have fixQ : Q * ι = ι := by rw [← range, Matrix.mul_assoc, iso, Matrix.mul_one]
  set J : Matrix (I × (I × I)) (K × (K × K)) ℂ := ι ⊗ₖ (ι ⊗ₖ ι) with hJ
  set P : Matrix (I × (I × I)) (I × (I × I)) ℂ := Q ⊗ₖ (Q ⊗ₖ Q) with hP
  have rangeJ : J * Jᴴ = P := by
    simp only [hJ, hP, Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, range]
  have fixJ : P * J = J := by
    simp only [hJ, hP, ← Matrix.mul_kronecker_mul, fixQ]
  -- the two kinds of factors as compressions
  have one : (1 : Matrix K K ℂ) ⊗ₖ E = Jᴴ * ((1 : Matrix I I ℂ) ⊗ₖ c) * J := by
    simp only [hJ, E, Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, Matrix.mul_one,
      iso]
  have Jsub : J = ((ι ⊗ₖ ι) ⊗ₖ ι).submatrix (Equiv.prodAssoc I I I).symm
      (Equiv.prodAssoc K K K).symm := by
    ext ⟨a, b, d⟩ ⟨a', b', d'⟩
    simp [hJ, mul_assoc]
  have Psub : P = ((Q ⊗ₖ Q) ⊗ₖ Q).submatrix (Equiv.prodAssoc I I I).symm
      (Equiv.prodAssoc I I I).symm := by
    ext ⟨a, b, d⟩ ⟨a', b', d'⟩
    simp [hP, mul_assoc]
  have first : firstTwoProbeMatrix K E = Jᴴ * firstTwoProbeMatrix I c * J := by
    rw [Jsub, Matrix.conjTranspose_submatrix, firstTwoProbeMatrix, firstTwoProbeMatrix,
      Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv, Matrix.conjTranspose_kronecker,
      ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.mul_one, iso]
  have commOne : P * ((1 : Matrix I I ℂ) ⊗ₖ c) = ((1 : Matrix I I ℂ) ⊗ₖ c) * P := by
    simp only [hP, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one, comm]
  have commFirst : P * firstTwoProbeMatrix I c = firstTwoProbeMatrix I c * P := by
    rw [Psub, firstTwoProbeMatrix, Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv,
      ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, ← comm, Matrix.mul_one, Matrix.one_mul]
  rw [probeHalfBraid_iff_matrices] at braid ⊢
  rw [one, first, compress_product J P rangeJ fixJ _ _ commFirst,
    compress_product J P rangeJ fixJ _ _ commOne,
    compress_product J P rangeJ fixJ _ _ commOne, compress_product J P rangeJ fixJ _ _ commFirst,
    braid]

end SymPlGH.CopyPartition
