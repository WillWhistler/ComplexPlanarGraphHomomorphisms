module

public import SymPlGH.Decision.Compile.Bal.OddCol.FlatDec

@[expose] public section

attribute [local simp] Function.swap

/-!
# The images of the carrier cups in flat columns

Section 43 (the opened coordinate cups) with Theorem 44.2. A map `c` from the
unit to the product of the realized carriers `b`, `bᵛ` whose value at the unit is an encoded literal cup `t`
(`Σ t_{ij} j(e_i) ⋆ j(e_j)`) takes, adjointly, the encoded basis `j(e_i) ⋆ j(e_j)` to `t_{ij}^* η` (`adj_cup_unit`):
`c` is a map of bimodules, so `⟨c(x), j(e_i) ⋆ j(e_j)⟩ = ⟨c(1)·x, j(e_i) ⋆ j(e_j)⟩`, and the encodings are
orthonormal over the reference from the right. Its flat reading `g = cupF` intertwines the flat unit with the
encoding of `b bᵛ` at the literal cup (`cupF_intw`: `g η̂ = J t`) and its adjoint takes the encoding back to the unit
at the conjugate cup (`cupF_intw'`: `g^† J = η̂ t^†`).
-/

noncomputable section

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Compile.Bal.OddCol

open CategoryTheory MonoidalCategory Matrix
open SymPlGH.Decision.Compile SymPlGH.Decision.Compile.Bal SymPlGH.Decision.Diagram SymPlGH.Decision.Spaces
open SymPlGH.Decision.Spaces.Pair SymPlGH.Evaluation.Odd.Chains SymPlGH.Evaluation.Odd.Chains.BimCat
open SymPlGH.Evaluation.Odd.Structure SymPlGH.Decision.Compile.Bal.OddPal
open scoped Kronecker

/-! ### Flat matrices -/

section FM

/-- The Kronecker product is additive over finite sums in the right factor. -/
theorem fkron_finset_sum_right (r₁ c₁ r₂ c₂ : ℕ) {ι' : Type*} (s : Finset ι') (A : FM) (B : ι' → FM) :
    fkron r₁ c₁ r₂ c₂ A (∑ i ∈ s, B i) = ∑ i ∈ s, fkron r₁ c₁ r₂ c₂ A (B i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [fkron_zero_right]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, fkron_add_right, ih]

/-- **Matrices with the same columns are equal.** -/
theorem eq_of_ecol {r c : ℕ} {A B : FM} (hA : Boxed r c A) (hB : Boxed r c B)
    (h : ∀ k < c, fmul r c 1 A (ecol k) = fmul r c 1 B (ecol k)) : A = B := by
  refine Boxed.ext hA hB fun a ha k hk => ?_
  have h1 := fmul_ecol_apply (J := A) hk ha
  have h2 := fmul_ecol_apply (J := B) hk ha
  rw [← h1, ← h2, h k hk]

end FM

section Star

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  {d : MonoidalDagger C} (r : FlatCat d)

/-- The star form `starOn` is linear in its last argument over finite sums. -/
theorem starOn_sum_right (l l' : List ℕ) (n n' : ℕ) {ι' : Type*} (s : Finset ι') (J : FM) (c : ι' → ℂ)
    (B : ι' → FM) : starOn r l l' n n' J (∑ i ∈ s, c i • B i) = ∑ i ∈ s, c i • starOn r l l' n n' J (B i) := by
  unfold starOn
  rw [fkron_finset_sum_right, SymPlGH.Decision.Diagram.fmul_sum_right]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [fkron_smul_right, fmul_smul_right]

end Star

/-! ### The cups -/

section Cup

universe u v

variable {Db : BalData} {Cw : Type u} [Category.{v} Cw] [MonoidalCategory Cw] [Preadditive Cw] [Linear ℂ Cw]
  [MonoidalPreadditive Cw] [MonoidalLinear ℂ Cw] {dw : MonoidalDagger Cw} {act : ActualClass dw}
  {D : ChainData dw act} {Gw : BimFunctor dw Db.F} (L : CarrierLetters Db D Gw) {q : ℕ}
  (enc : ∀ b, Fin q → (Gw.obj (D.letter b)).bim.ι → ℂ)

variable (Db) in
/-- The size of the unit code list is the dimension of the unit. -/
theorem szL_unit : szL Db.flatCat.dim [0] = Db.flatCat.dim Db.flatCat.u := by
  show szL Db.dimU [0] = Db.dimU 0
  simp [szL]

/-- **The right action on a balanced class** acts on its second factor. -/
theorem right_balancedVec {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] {F : RefFrobenius K} {M N : BimCat F}
    (v : M.bim.ι → ℂ) (w : N.bim.ι → ℂ) (x : K) :
    (M ⊗ N).bim.right (MulOpposite.op x) *ᵥ balancedVec v w =
      balancedVec v (N.bim.right (MulOpposite.op x) *ᵥ w) := by
  set B := bc M N
  have kr : B.Eᴴ * ((1 : Matrix M.bim.ι M.bim.ι ℂ) ⊗ₖ N.bim.right (MulOpposite.op x)) * B.E * B.Eᴴ =
      B.Eᴴ * ((1 : Matrix M.bim.ι M.bim.ι ℂ) ⊗ₖ N.bim.right (MulOpposite.op x)) := by
    rw [Matrix.mul_assoc _ B.E, B.range, Matrix.mul_assoc, ← M.bim.balancing_right_comm N.bim _ x,
      ← Matrix.mul_assoc, B.adj_balancing]
  change (B.Eᴴ * ((1 : Matrix M.bim.ι M.bim.ι ℂ) ⊗ₖ N.bim.right (MulOpposite.op x)) * B.E) *ᵥ
      (B.Eᴴ *ᵥ fun p => v p.1 * w p.2) = B.Eᴴ *ᵥ fun p => v p.1 * (N.bim.right (MulOpposite.op x) *ᵥ w) p.2
  rw [Matrix.mulVec_mulVec, kr, ← Matrix.mulVec_mulVec, kronecker_mulVec_prod, Matrix.one_mulVec]

/-- The right translates of the unit by the basis are the coordinate vectors. -/
theorem rightMat_b_unitVec {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] {F : RefFrobenius K} (m : Fin F.k) :
    F.rightMat (MulOpposite.op (F.b m)) *ᵥ unitVec F = Pi.single m 1 := by
  rw [rightMat_unitVec]
  funext i
  rw [F.orthonormal]
  by_cases h : i = m
  · subst h
    simp
  · simp [h]

variable {b : Bool} {c : 𝟙_ (BimCat Db.F) ⟶ Gw.obj (D.letter b) ⊗ Gw.obj (D.letter (!b))} {t : FM}

/-- **The adjoint of a cup on the encoded basis** is the conjugate literal cup at the unit. -/
theorem adj_cup_unit (hr : ROrth enc)
    (hc : mat c *ᵥ unitVec Db.F = ∑ i : Fin q, ∑ j : Fin q, t (i * q + j) 0 •
      balancedVec (enc b i) (enc (!b) j)) (i j : Fin q) :
    mat (adj c) *ᵥ balancedVec (enc b i) (enc (!b) j) = star (t (i * q + j) 0) • unitVec Db.F := by
  funext m
  have dot_adj : ∀ {m n : Type} [Fintype m] [Fintype n] (A : Matrix m n ℂ) (y : n → ℂ) (w : m → ℂ),
      star y ⬝ᵥ (Aᴴ *ᵥ w) = star (A *ᵥ y) ⬝ᵥ w := fun A y w => by
    rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec]
  have hm : ∀ u : Fin Db.F.k → ℂ, u m = star (Pi.single m (1 : ℂ)) ⬝ᵥ u := fun u => by
    simp [dotProduct, Pi.single_apply]
  rw [hm (mat (adj c) *ᵥ _), hm (star (t (i * q + j) 0) • unitVec Db.F), ← rightMat_b_unitVec, mat_adj,
    dot_adj]
  have hcomm : mat c *ᵥ (Db.F.rightMat (MulOpposite.op (Db.F.b m)) *ᵥ unitVec Db.F) =
      (Gw.obj (D.letter b) ⊗ Gw.obj (D.letter (!b))).bim.right (MulOpposite.op (Db.F.b m)) *ᵥ
        (mat c *ᵥ unitVec Db.F) := by
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
    congr 1
    exact c.right_comm (MulOpposite.op (Db.F.b m))
  rw [hcomm, hc, Matrix.mulVec_sum]
  simp only [Matrix.mulVec_sum, Matrix.mulVec_smul, right_balancedVec, star_sum, star_smul, sum_dotProduct,
    smul_dotProduct, dot_bal_enc hr]
  rw [Fintype.sum_eq_single i (fun x hx => Finset.sum_eq_zero fun x1 _ => by
    rw [ite_eq_right (Ne.symm hx), smul_zero])]
  have hadj : ∀ x1 : Fin q, star ((Gw.obj (D.letter (!b))).bim.right (MulOpposite.op (Db.F.b m)) *ᵥ enc (!b) x1) ⬝ᵥ
      enc (!b) j = if j = x1 then Db.F.τ (Db.F.b m) else 0 := fun x1 => by
    rw [← dot_adj, ← (Gw.obj (D.letter (!b))).bim.right_star, hr (!b) j x1, dot_unit_right, Db.F.sa]
  simp only [ite_true, hadj, smul_ite, smul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ]
  rw [rightMat_b_unitVec, dotProduct_smul, ← hm (unitVec Db.F)]
  rfl

namespace CarrierLetters

variable (b c)

/-- The map of the balanced word category of the image of a cup. -/
def cupHom : (𝟙_ (BalObj Db.A)) ⟶ L.bw [b, !b] :=
  (c ≫ ((L.ι b).inv ⊗ₘ (L.ι (!b)).inv) : 𝟙_ (BimCat Db.F) ⟶ Db.A (L.gC b) ⊗ Db.A (L.gC (!b)))

/-- **The flat reading of the image of a cup.** -/
def cupF : FM := Db.flatCat.read (L.cupHom b c)

variable {b c}

/-- The flat cup of the letter `b` is boxed at the size of the pair word by the unit dimension. -/
theorem boxed_cupF : Boxed (szL Db.flatCat.dim [L.cL b, L.cL (!b)]) (Db.flatCat.dim Db.flatCat.u) (L.cupF b c) :=
  (Db.flatCat.boxed (L.cupHom b c)).mono rfl (szL_unit Db)

/-- The encoding of `b bᵛ` on a literal column: the encoded literal cup. -/
theorem encL_pair (σ : FM) :
    fmul (szL Db.flatCat.dim [L.cL b, L.cL (!b)]) (q * q) 1 (encL Db.flatCat L.cL (L.encF enc) q (etaV Db.F) [b, !b])
      σ = ∑ i : Fin q, ∑ j : Fin q, σ (i * q + j) 0 • starOn Db.flatCat [L.cL b] [L.cL (!b)] 1 1
        (L.letterFlat b (enc b i)) (L.letterFlat (!b) (enc (!b) j)) := by
  show fmul (szL Db.flatCat.dim ([L.cL b] ++ [L.cL (!b)])) (q * q) 1
    (starOn Db.flatCat [L.cL b] [L.cL (!b)] q (q ^ 1) (L.encF enc b) (L.encF enc (!b))) σ = _
  rw [pow_one, starOn_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [fmul_eq_sum_ecol (szL Db.flatCat.dim [L.cL (!b)]) q (L.encF enc (!b)), L.encF_ecol enc b i]
  simp only [L.encF_ecol enc (!b)]
  exact starOn_sum_right Db.flatCat _ _ _ _ _ _ _ _

/-- The flat column of a balanced pair of letter vectors is the star product of their letter
    columns. -/
theorem flat_pair (u : (Gw.obj (D.letter b)).bim.ι → ℂ) (w : (Gw.obj (D.letter (!b))).bim.ι → ℂ) :
    flatX Db (L.bw [b, !b]) (balancedVec (mat (L.ι b).inv *ᵥ u) (mat (L.ι (!b)).inv *ᵥ w)) =
      starOn Db.flatCat [L.cL b] [L.cL (!b)] 1 1 (L.letterFlat b u) (L.letterFlat (!b) w) := by
  have h := flatX_balanced Db ⟨.letter (L.gC b)⟩ ⟨.letter (L.gC (!b))⟩ (mat (L.ι b).inv *ᵥ u)
    (mat (L.ι (!b)).inv *ᵥ w)
  rw [tensorEnc_eq_starOn] at h
  exact h

/-- **The image of a cup intertwines the flat unit with the encoded literal cup** (Rows (I)): `g η̂ = J t`. -/
theorem cupF_intw (hc : mat c *ᵥ unitVec Db.F = ∑ i : Fin q, ∑ j : Fin q, t (i * q + j) 0 •
      balancedVec (enc b i) (enc (!b) j)) :
    fmul (szL Db.flatCat.dim [L.cL b, L.cL (!b)]) (Db.flatCat.dim Db.flatCat.u) 1 (L.cupF b c) (etaV Db.F) =
      fmul (szL Db.flatCat.dim [L.cL b, L.cL (!b)]) (q * q) 1
        (encL Db.flatCat L.cL (L.encF enc) q (etaV Db.F) [b, !b]) t := by
  rw [L.encL_pair enc t, ← flatX_unit Db, ← szL_unit Db]
  refine (read_flatX Db (L.cupHom b c) (unitVec Db.F)).trans ?_
  have hv : mat (BalObj.hom (L.cupHom b c)) *ᵥ unitVec Db.F = ∑ i : Fin q, ∑ j : Fin q, t (i * q + j) 0 •
      balancedVec (mat (L.ι b).inv *ᵥ (enc b i))
        (mat (L.ι (!b)).inv *ᵥ (enc (!b) j)) := by
    show mat (c ≫ ((L.ι b).inv ⊗ₘ (L.ι (!b)).inv)) *ᵥ unitVec Db.F = _
    rw [mat_comp, ← Matrix.mulVec_mulVec, hc, Matrix.mulVec_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Matrix.mulVec_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Matrix.mulVec_smul, mat_tensorHom_balancedVec]
  rw [hv]
  erw [flatX_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  erw [flatX_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  erw [flatX_smul, L.flat_pair]

/-- **The adjoint of the image of a cup takes the encoded literal cup to the unit** (Rows (I)): `g^† J = η̂ t^†`. -/
theorem cupF_intw' (hr : ROrth enc)
    (hc : mat c *ᵥ unitVec Db.F = ∑ i : Fin q, ∑ j : Fin q, t (i * q + j) 0 •
      balancedVec (enc b i) (enc (!b) j)) :
    fmul (Db.flatCat.dim Db.flatCat.u) (szL Db.flatCat.dim [L.cL b, L.cL (!b)]) (q * q)
        (fadj (szL Db.flatCat.dim [L.cL b, L.cL (!b)]) (Db.flatCat.dim Db.flatCat.u) (L.cupF b c))
        (encL Db.flatCat L.cL (L.encF enc) q (etaV Db.F) [b, !b]) =
      fmul (Db.flatCat.dim Db.flatCat.u) 1 (q * q) (etaV Db.F) (fadj (q * q) 1 t) := by
  refine eq_of_ecol (boxed_fmul _ _ _ _ _) (boxed_fmul _ _ _ _ _) fun k hk => ?_
  have hq : 0 < q := Nat.pos_of_ne_zero fun h => by simp [h] at hk
  have hi : k / q < q := Nat.div_lt_of_lt_mul hk
  have hj : k % q < q := Nat.mod_lt _ hq
  have hk' : (⟨k / q, hi⟩ : Fin q).val * q + (⟨k % q, hj⟩ : Fin q).val = k := by
    simp only; rw [Nat.mul_comm]; exact Nat.div_add_mod k q
  rw [fmul_assoc, fmul_assoc, L.encL_pair enc (ecol k)]
  have hs : ∑ i : Fin q, ∑ j : Fin q, ecol k (i * q + j) 0 • starOn Db.flatCat [L.cL b] [L.cL (!b)] 1 1
      (L.letterFlat b (enc b i)) (L.letterFlat (!b) (enc (!b) j)) =
      starOn Db.flatCat [L.cL b] [L.cL (!b)] 1 1 (L.letterFlat b (enc b ⟨k / q, hi⟩))
        (L.letterFlat (!b) (enc (!b) ⟨k % q, hj⟩)) := by
    rw [Finset.sum_eq_single (⟨k / q, hi⟩ : Fin q), Finset.sum_eq_single (⟨k % q, hj⟩ : Fin q)]
    · rw [hk']
      unfold ecol
      rw [ite_eq_left ⟨rfl, rfl⟩, one_smul]
    · intro j _ hj'
      have hne : (⟨k / q, hi⟩ : Fin q).val * q + j.val ≠ k := by
        intro h
        apply hj'
        apply Fin.ext
        have h' : ((⟨k / q, hi⟩ : Fin q).val * q + j.val) % q = k % q := by rw [h]
        rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt j.isLt] at h'
        exact h'
      unfold ecol
      rw [ite_eq_right (fun h : (⟨k / q, hi⟩ : Fin q).val * q + j.val = k ∧ (0 : ℕ) = 0 => hne h.1), zero_smul]
    · intro h; exact absurd (Finset.mem_univ _) h
    · intro i _ hi'
      refine Finset.sum_eq_zero fun j _ => ?_
      have hne : i.val * q + j.val ≠ k := by
        intro h
        apply hi'
        apply Fin.ext
        have h' : (i.val * q + j.val) / q = k / q := by rw [h]
        rw [Nat.add_comm, Nat.add_mul_div_right _ _ hq, Nat.div_eq_of_lt j.isLt, Nat.zero_add] at h'
        exact h'
      unfold ecol
      rw [ite_eq_right (fun h : i.val * q + j.val = k ∧ (0 : ℕ) = 0 => hne h.1), zero_smul]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hadj : fadj (szL Db.flatCat.dim [L.cL b, L.cL (!b)]) (szL Db.flatCat.dim [0]) (L.cupF b c) =
      Db.flatCat.read ((BalObj.monoidalDagger Db.A).adjoint (L.cupHom b c)) := by
    rw [Db.flatCat.read_adjoint]
    rfl
  rw [hs, ← L.flat_pair, ← szL_unit Db, hadj]
  refine (read_flatX Db ((BalObj.monoidalDagger Db.A).adjoint (L.cupHom b c)) _).trans ?_
  have hv : mat (BalObj.hom ((BalObj.monoidalDagger Db.A).adjoint (L.cupHom b c))) *ᵥ
      balancedVec (mat (L.ι b).inv *ᵥ (enc b ⟨k / q, hi⟩))
        (mat (L.ι (!b)).inv *ᵥ (enc (!b) ⟨k % q, hj⟩)) =
      star (t k 0) • unitVec Db.F := by
    show mat (adj (c ≫ ((L.ι b).inv ⊗ₘ (L.ι (!b)).inv))) *ᵥ
      balancedVec (mat (L.ι b).inv *ᵥ (enc b ⟨k / q, hi⟩))
        (mat (L.ι (!b)).inv *ᵥ (enc (!b) ⟨k % q, hj⟩)) = _
    rw [adj_comp_bim', adj_tensorHom_bim, L.adj_ι_inv, L.adj_ι_inv, mat_comp, ← Matrix.mulVec_mulVec,
      mat_tensorHom_balancedVec, Matrix.mulVec_mulVec (enc b ⟨k / q, hi⟩), ← mat_comp,
      Iso.inv_hom_id, mat_id, Matrix.one_mulVec, Matrix.mulVec_mulVec (enc (!b) ⟨k % q, hj⟩),
      ← mat_comp, Iso.inv_hom_id, mat_id, Matrix.one_mulVec, adj_cup_unit enc hr hc, hk']
  rw [hv, flatX_smul, flatX_unit]
  refine Boxed.ext (Boxed.smul _ ?_) (boxed_fmul _ _ _ _ _) fun a ha z hz => ?_
  · have hb := boxed_flatX Db (𝟙_ (BalObj Db.A)) (unitVec Db.F)
    rw [flatX_unit] at hb
    exact hb
  · obtain rfl : z = 0 := by omega
    simp only [Pi.smul_apply, smul_eq_mul, fmul, ite_eq_left (And.intro ha hz), Finset.sum_range_one, fadj, ecol]
    rw [Finset.sum_eq_single k]
    · simp [hk, mul_comm]
    · intro z _ hz'; simp [hz']
    · intro h; exact absurd (Finset.mem_range.2 hk) h

end CarrierLetters

end Cup

end SymPlGH.Decision.Compile.Bal.OddCol
