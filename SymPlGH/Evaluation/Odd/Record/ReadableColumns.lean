module

public import SymPlGH.Core.Matrix.MatrixCablePassage
public import SymPlGH.Core.Matrix.MatrixPassageNaturality

/-!
# Readable columns of a code are closed under sums and products (Lemma 13.19)

Lemma 13.19 (the passage of a code through a letter is natural for its product), Lemma 15.17 (the
transported columns at a head).

For a code with coordinates `H` and product `m`, passing a letter `Y` by a unitary `S` natural for the product, put
`V(v)_h = Σ_k v_k S_(k,h)ᴴ` (the inverse passage with `v` inserted, `readCol`). Inverting the multiplication square
on its two unitary sides gives `V(vw)_h = Σ_(i,j) m_(h,ij) V(w)_j V(v)_i` (`readCol_mul`). Call `v` readable on a
matrix `D` with image `v'` if `V(v)_h D = v'_h D` for every `h` (`ColReadsOn`). Readable columns are closed under
sums, scalar multiples and products, and the images multiply (`ColReadsOn.add`, `ColReadsOn.smul`, `ColReadsOn.mul`): no
extension to an automorphism of the whole code is needed.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix SymPlGH.CopyPartition
open scoped Kronecker

variable {H Y : Type} [Fintype H] [DecidableEq H] [Fintype Y] [DecidableEq Y]

/-- **The inverse passage with a column inserted**: `V(v)_h = Σ_k v_k S_(k,h)ᴴ`. -/
def readCol (S : Matrix (Y × H) (H × Y) ℂ) (v : H → ℂ) (h : H) : Matrix Y Y ℂ :=
  ∑ k, v k • (passageBlock S k h)ᴴ

/-- The product of two columns of a code. -/
def colProd (m : Matrix H (H × H) ℂ) (v w : H → ℂ) : H → ℂ :=
  fun h => ∑ i, ∑ j, m h (i, j) * v i * w j

/-- **The inverse multiplication square** (from the multiplication square on its two unitary sides):
`Σ_k m_(k,ab) S_(k,h)ᴴ = Σ_(i,j) m_(h,ij) S_(b,j)ᴴ S_(a,i)ᴴ`. -/
theorem passage_inv_mul (m : Matrix H (H × H) ℂ) (S : Matrix (Y × H) (H × Y) ℂ)
    (hnat : MatrixPassNatural (successiveCablePassage S S) S m) (hu : Sᴴ * S = 1)
    (hSS : successiveCablePassage S S * (successiveCablePassage S S)ᴴ = 1) (h a b : H) :
    ∑ k, m k (a, b) • (passageBlock S k h)ᴴ =
      ∑ i, ∑ j, m h (i, j) • ((passageBlock S b j)ᴴ * (passageBlock S a i)ᴴ) := by
  have key : Sᴴ * ((1 : Matrix Y Y ℂ) ⊗ₖ m) = (m ⊗ₖ (1 : Matrix Y Y ℂ)) * (successiveCablePassage S S)ᴴ := by
    calc Sᴴ * ((1 : Matrix Y Y ℂ) ⊗ₖ m)
        = Sᴴ * ((1 : Matrix Y Y ℂ) ⊗ₖ m) * (successiveCablePassage S S * (successiveCablePassage S S)ᴴ) := by
          rw [hSS, Matrix.mul_one]
      _ = Sᴴ * (S * (m ⊗ₖ (1 : Matrix Y Y ℂ))) * (successiveCablePassage S S)ᴴ := by
          unfold MatrixPassNatural at hnat
          rw [hnat]; simp only [Matrix.mul_assoc]
      _ = _ := by rw [← Matrix.mul_assoc, hu, Matrix.one_mul]
  ext y' y
  have e := congrFun (congrFun key (h, y')) (y, (a, b))
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, kroneckerMap_apply, Matrix.one_apply, ite_mul, one_mul, zero_mul,
    mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true,
    conjTranspose_apply, successiveCablePassage, passageBlock] at e
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, conjTranspose_apply,
    passageBlock]
  rw [Finset.sum_eq_single y (fun z _ hz => by simp [hz]) (by simp)] at e
  simp only [↓reduceIte] at e
  rw [show (∑ k, m k (a, b) * star (S (y, k) (h, y'))) = ∑ k, star (S (y, k) (h, y')) * m k (a, b) from
    Finset.sum_congr rfl fun _ _ => mul_comm _ _, e]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  simp only [star_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun y₁ _ => by rw [star_mul']; ring

/-- **The inverse passage of a product**: `V(vw)_h = Σ_(i,j) m_(h,ij) V(w)_j V(v)_i`. -/
theorem readCol_mul (m : Matrix H (H × H) ℂ) (S : Matrix (Y × H) (H × Y) ℂ)
    (hnat : MatrixPassNatural (successiveCablePassage S S) S m) (hu : Sᴴ * S = 1)
    (hSS : successiveCablePassage S S * (successiveCablePassage S S)ᴴ = 1) (v w : H → ℂ) (h : H) :
    readCol S (colProd m v w) h = ∑ i, ∑ j, m h (i, j) • (readCol S w j * readCol S v i) := by
  have e := passage_inv_mul m S hnat hu hSS h
  calc readCol S (colProd m v w) h
      = ∑ a, ∑ b, (v a * w b) • ∑ k, m k (a, b) • (passageBlock S k h)ᴴ := by
        simp only [readCol, colProd, Finset.sum_smul, Finset.smul_sum, smul_smul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun k _ => by ring_nf
    _ = ∑ a, ∑ b, (v a * w b) • ∑ i, ∑ j, m h (i, j) • ((passageBlock S b j)ᴴ * (passageBlock S a i)ᴴ) := by
        simp only [e]
    _ = _ := by
        simp only [readCol, Finset.smul_sum, Finset.sum_mul, Finset.mul_sum, smul_smul, Matrix.smul_mul,
          Matrix.mul_smul]
        simp only [← Fintype.sum_prod_type']
        exact Fintype.sum_equiv ⟨fun x => (x.2.2.1, x.2.2.2, x.1, x.2.1), fun r => (r.2.2.1, r.2.2.2, r.1, r.2.1),
          fun _ => rfl, fun _ => rfl⟩ _ _ (fun _ => by simp only [Equiv.coe_fn_mk]; congr 1; ring)

/-- **A column readable on `D` with image `v'`**: `V(v)_h D = v'_h D` for every `h`. -/
def ColReadsOn (S : Matrix (Y × H) (H × Y) ℂ) (D : Matrix Y Y ℂ) (v v' : H → ℂ) : Prop :=
  ∀ h, readCol S v h * D = v' h • D

/-- Column readings are closed under addition. -/
theorem ColReadsOn.add {S : Matrix (Y × H) (H × Y) ℂ} {D : Matrix Y Y ℂ} {v v' w w' : H → ℂ}
    (hv : ColReadsOn S D v v') (hw : ColReadsOn S D w w') : ColReadsOn S D (v + w) (v' + w') := fun h => by
  have e : readCol S (v + w) h = readCol S v h + readCol S w h := by
    simp only [readCol, Pi.add_apply, add_smul, Finset.sum_add_distrib]
  rw [e, Matrix.add_mul, hv h, hw h, Pi.add_apply, add_smul]

/-- Column readings are closed under scalar multiplication. -/
theorem ColReadsOn.smul {S : Matrix (Y × H) (H × Y) ℂ} {D : Matrix Y Y ℂ} {v v' : H → ℂ} (c : ℂ)
    (hv : ColReadsOn S D v v') : ColReadsOn S D (c • v) (c • v') := fun h => by
  have e : readCol S (c • v) h = c • readCol S v h := by
    simp only [readCol, Pi.smul_apply, smul_eq_mul, Finset.smul_sum, smul_smul]
  rw [e, Matrix.smul_mul, hv h, smul_smul, Pi.smul_apply, smul_eq_mul]

/-- **Readable columns are closed under products and the images multiply**. -/
theorem ColReadsOn.mul (m : Matrix H (H × H) ℂ) (S : Matrix (Y × H) (H × Y) ℂ)
    (hnat : MatrixPassNatural (successiveCablePassage S S) S m) (hu : Sᴴ * S = 1)
    (hSS : successiveCablePassage S S * (successiveCablePassage S S)ᴴ = 1) {D : Matrix Y Y ℂ}
    {v v' w w' : H → ℂ} (hv : ColReadsOn S D v v') (hw : ColReadsOn S D w w') :
    ColReadsOn S D (colProd m v w) (colProd m v' w') := fun h => by
  rw [readCol_mul m S hnat hu hSS, Finset.sum_mul]
  calc ∑ i, (∑ j, m h (i, j) • (readCol S w j * readCol S v i)) * D
      = ∑ i, ∑ j, (m h (i, j) * v' i * w' j) • D := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Matrix.smul_mul, Matrix.mul_assoc, hv i, Matrix.mul_smul, hw j, smul_smul, smul_smul]
    _ = colProd m v' w' h • D := by
        simp only [colProd, Finset.sum_smul]

/-- **The image of a readable column is unique** on a nonzero `D`. -/
theorem ColReadsOn.unique {S : Matrix (Y × H) (H × Y) ℂ} {D : Matrix Y Y ℂ} (hD : D ≠ 0) {v v' v'' : H → ℂ}
    (h₁ : ColReadsOn S D v v') (h₂ : ColReadsOn S D v v'') : v' = v'' := funext fun h => by
  have e : (v' h - v'' h) • D = 0 := by rw [sub_smul, ← h₁ h, ← h₂ h, sub_self]
  rcases smul_eq_zero.1 e with h0 | h0
  · exact sub_eq_zero.1 h0
  · exact absurd h0 hD

/-- **A readable idempotent column reads as an idempotent** on a nonzero `D`. -/
theorem ColReadsOn.idem (m : Matrix H (H × H) ℂ) (S : Matrix (Y × H) (H × Y) ℂ)
    (hnat : MatrixPassNatural (successiveCablePassage S S) S m) (hu : Sᴴ * S = 1)
    (hSS : successiveCablePassage S S * (successiveCablePassage S S)ᴴ = 1) {D : Matrix Y Y ℂ} (hD : D ≠ 0)
    {v v' : H → ℂ} (hv : ColReadsOn S D v v') (hidem : colProd m v v = v) : colProd m v' v' = v' := by
  have h2 := ColReadsOn.mul m S hnat hu hSS hv hv
  rw [hidem] at h2
  exact (ColReadsOn.unique hD hv h2).symm

end SymPlGH.Evaluation.Odd.Record
