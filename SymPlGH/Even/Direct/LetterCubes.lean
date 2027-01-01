module

public import SymPlGH.Even.Direct.HostCube
public import SymPlGH.Even.Direct.EntranceLetter

/-!
# The source cube of a letter in the coordinates of the table

See Theorem 14.1. A packet carries the source cube
`(Q) s_a → s_b` of its two passages (`NativeSourceCube`). The letter of the table reads the
passages in algebraic orthonormal coordinates of the range of the packet (an isometry `B` from the
coordinates of the cut) and numbers them; the cube is preserved by this change of coordinates, and
it holds in the field of the table when the crossings have field coefficients mapping to the
complex crossings.

* `NativeSourceCube.blocks`: the cube in blocks,
  `Σ_{f,c} S((f,c),(y,x)) L_{z f} R_{w c} = Σ_{v,k} T((z,w),(v,k)) R_{v y} L_{k x}`.
* `natBlock_transport_mul`: the product of two blocks of transported and renumbered passages.
* `letterCube_of_sourceCube`: the letter has the cube in the field of the table.
* `crossingEntry_map`: the four-cycle coefficient of a field matrix reads the complex source
  crossing of its complex matrix.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.CopyPartition SymPlGH.TwoSorted
open scoped BigOperators Matrix Kronecker

variable {q : ℕ} {X : Type} [Fintype X] [DecidableEq X]

/-- **The source cube in blocks** (Theorem 14.1): the cube `(p_L ⊗ I)(I ⊗ p_R)(s_a ⊗ I) =
(I ⊗ s_b)(p_R ⊗ I)(I ⊗ p_L)` read at the colours `(y, x)` entering and `(z, w)` leaving. -/
theorem NativeSourceCube.blocks {S T : Matrix (Fin q × Fin q) (Fin q × Fin q) ℂ}
    {L W : Matrix (X × Fin q) (Fin q × X) ℂ} (cube : NativeSourceCube S T L W) (z w y x : Fin q) :
    ∑ f : Fin q, ∑ c : Fin q, S (f, c) (y, x) • (passageBlock L z f * passageBlock W w c) =
      ∑ v : Fin q, ∑ k : Fin q, T (z, w) (v, k) • (passageBlock W v y * passageBlock L k x) := by
  ext d d'
  have e := congrFun (congrFun cube (d, (z, w))) ((y, x), d')
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.one_apply,
    successiveCablePassage] at e
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  simp only [mul_ite, mul_one, mul_zero, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true] at e
  convert e using 1
  · exact Finset.sum_congr rfl fun f _ => Finset.sum_congr rfl fun c _ => mul_comm _ _
  · rw [Finset.sum_eq_single d (fun b _ hb => by simp [Ne.symm hb]) (by simp)]
    simp only [ite_true, Matrix.mul_apply]

variable {S : Type} [Fintype S] [DecidableEq S] {d : ℕ}

omit [DecidableEq S] in
/-- The product of two blocks of passages transported by an isometry `B` and renumbered. -/
theorem natBlock_transport_mul (B : Matrix S X ℂ) (iso : Bᴴ * B = 1) (eX : S ≃ Fin d)
    (P₁ P₂ : Matrix (X × Fin q) (Fin q × X) ℂ) (k f l c : Fin q) {dimn : ℕ} (hd : dimn = d) (i j : ℕ)
    (hi : i < d) (hj : j < d) :
    ∑ m : Fin dimn, natBlock (reindexPassage eX (Equiv.refl (Fin q)) (transportCodePassage B P₁)) k.val f.val i m.val *
        natBlock (reindexPassage eX (Equiv.refl (Fin q)) (transportCodePassage B P₂)) l.val c.val m.val j =
      (B * (passageBlock P₁ k f * passageBlock P₂ l c) * Bᴴ) (eX.symm ⟨i, hi⟩) (eX.symm ⟨j, hj⟩) := by
  subst hd
  simp only [natBlock_lt _ k.isLt f.isLt hi (Fin.isLt _), natBlock_lt _ l.isLt c.isLt (Fin.isLt _) hj,
    passageBlock_reindexPassage, transportCodePassage_block, Equiv.refl_symm, Equiv.refl_apply,
    Matrix.submatrix_apply, Fin.eta]
  have prod : (B * passageBlock P₁ k f * Bᴴ) * (B * passageBlock P₂ l c * Bᴴ) =
      B * (passageBlock P₁ k f * passageBlock P₂ l c) * Bᴴ := by
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Bᴴ B, iso, Matrix.one_mul]
  rw [← prod, Matrix.mul_apply]
  exact Fintype.sum_equiv eX.symm _ _ fun m => by simp

variable {K' : Type} [Field K'] [StarRing K'] {φ : K' →+* ℂ}

omit [DecidableEq S] [StarRing K'] in
/-- **A letter has the source cube of its packet** (Theorem 14.1): if the blocks of the letter `n`
of the table are the transported and renumbered blocks of the two passages of a packet with the
cube `S → T`, and the crossings `σa`, `σb` of the table map to `S`, `T`, the letter has the cube
`σa → σb` in the field of the table. -/
theorem letterCube_of_sourceCube (inj : Function.Injective φ) {Sa Sb : Matrix (Fin q × Fin q) (Fin q × Fin q) ℂ}
    {L R : Matrix (X × Fin q) (Fin q × X) ℂ} (cube : NativeSourceCube Sa Sb L R)
    (B : Matrix S X ℂ) (iso : Bᴴ * B = 1) (eX : S ≃ Fin d)
    {dim : ℕ → ℕ} {hL hR : Blocks K'} (a : Letter) (hd : dim a.1 = d)
    (hpL : ∀ j i u v, φ (hL a j i u v) = natBlock (reindexPassage eX (Equiv.refl (Fin q)) (transportCodePassage B L)) j i u v)
    (hpR : ∀ j i u v, φ (hR a j i u v) = natBlock (reindexPassage eX (Equiv.refl (Fin q)) (transportCodePassage B R)) j i u v)
    (σa σb : ℕ → ℕ → ℕ → ℕ → K')
    (hσa : ∀ f c y x : Fin q, φ (σa f.val c.val y.val x.val) = Sa (f, c) (y, x))
    (hσb : ∀ f c y x : Fin q, φ (σb f.val c.val y.val x.val) = Sb (f, c) (y, x)) :
    LetterCube dim q hL hR a σa σb := by
  intro y x k l i j hi hj
  rw [hd] at hi hj
  apply inj
  simp only [map_sum, map_mul, hσa, hσb, hpL, hpR]
  rw [Finset.sum_congr rfl fun f _ => Finset.sum_congr rfl fun c _ => by
    rw [natBlock_transport_mul B iso eX L R k f l c hd i j hi hj]]
  conv_rhs => rw [Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun k' _ => by
    rw [natBlock_transport_mul B iso eX R L v y k' x hd i j hi hj]]
  have e := congrArg (fun M : Matrix X X ℂ => (B * M * Bᴴ) (eX.symm ⟨i, hi⟩) (eX.symm ⟨j, hj⟩))
    (NativeSourceCube.blocks cube k l y x)
  simp only [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.sum_apply,
    Matrix.smul_apply, smul_eq_mul] at e
  exact e

/-- **The four-cycle coefficient of a field matrix** reads the source crossing of its complex
matrix: `φ(s(f, c; y, x)) = (checkerboardSourceCrossing M)((f, c), (y, x))` when `φ(H) = M`
entrywise (Lemma 14.7). -/
theorem crossingEntry_map (starMap : ∀ z, φ (star z) = star (φ z)) (Hf : Matrix (Fin q) (Fin q) K')
    (M : Matrix (Fin q) (Fin q) ℂ) (hM : ∀ i j, φ (Hf i j) = M i j) (f c y x : Fin q) :
    φ (crossingEntry Hf f.val c.val y.val x.val) = checkerboardSourceCrossing M (f, c) (y, x) := by
  simp only [crossingEntry, natEntry, f.isLt, c.isLt, y.isLt, x.isLt, and_self, dite_true, Fin.eta,
    map_mul, map_inv₀, map_natCast, starMap, hM, checkerboardSourceCrossing, Matrix.of_apply,
    checkerboardEncoderPhase_apply, star_mul, star_star, Fintype.card_fin]
  ring

end SymPlGH.Record.Direct
