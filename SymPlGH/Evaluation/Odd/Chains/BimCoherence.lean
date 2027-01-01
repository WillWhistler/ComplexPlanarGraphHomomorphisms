module

public import SymPlGH.Evaluation.Odd.Chains.BimNatural
public import SymPlGH.Evaluation.Odd.Chains.BimUnit

/-!
# The coherence isomorphisms of the balanced product

See Section 43. The associator of the balanced product is the comparison of the two
bracketings of three letters (`BimCat.associatorIso`); it is unitary and natural, and it satisfies
the pentagon because comparisons compose along composed reindexings and the two reindexings of
four letters agree (`BimCat.pentagon`). The unitors are the action maps compressed to the balanced
products (`BimCat.leftUnitorIso`, `BimCat.rightUnitorIso`), unitary and natural.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Chains

open CategoryTheory Matrix MulOpposite OrderedCoordinateMatrix
open scoped Kronecker

variable {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] {F : RefFrobenius K}

section ActStep

variable {A A' Y Y' : Type*} [Fintype A] [Fintype A'] [Fintype Y] {r r' : ℕ}

/-- Compressing a map through action maps: `(Λ' E')(E'^* T E) = Z (Λ E)` when `T` carries the
range projection `Π = E E^*` to `Π' = E' E'^*` and `Λ' T = Z Λ`. -/
theorem bim_act_comp (L' : Matrix Y' A' ℂ) (L : Matrix Y A ℂ) (E' : Matrix A' (Fin r') ℂ)
    (E : Matrix A (Fin r) ℂ) (T : Matrix A' A ℂ) (Z : Matrix Y' Y ℂ) (Pi : Matrix A A ℂ)
    (Pi' : Matrix A' A' ℂ) (hE' : E' * E'ᴴ = Pi') (hE : E * Eᴴ = Pi) (iE : Eᴴ * E = 1)
    (hT : Pi' * T = T * Pi) (hL : L' * T = Z * L) :
    L' * E' * (E'ᴴ * T * E) = Z * (L * E) := by
  have hPE : Pi * E = E := by rw [← hE, Matrix.mul_assoc, iE, Matrix.mul_one]
  calc L' * E' * (E'ᴴ * T * E) = L' * ((E' * E'ᴴ) * T) * E := by simp only [Matrix.mul_assoc]
    _ = L' * T * (Pi * E) := by rw [hE', hT]; simp only [Matrix.mul_assoc]
    _ = _ := by rw [hPE, hL, Matrix.mul_assoc]

variable {m n u : Type*} [Fintype m] [Fintype n] [Fintype u] [DecidableEq m] [DecidableEq n]
  [DecidableEq u] {r1 r2 r3 r4 r5 : ℕ}

/-- Matrix step for the triangle identity of the balanced product. -/
theorem bim_triangle_step (EMN : Matrix (m × n) (Fin r1) ℂ) (Lam : Matrix n (u × n) ℂ)
    (Rho : Matrix m (m × u) ℂ) (EMU : Matrix (m × u) (Fin r2) ℂ) (EUN : Matrix (u × n) (Fin r3) ℂ)
    (E2L : Matrix (Fin r2 × n) (Fin r4) ℂ) (E2R : Matrix (m × Fin r3) (Fin r5) ℂ)
    (PL : Matrix ((m × u) × n) ((m × u) × n) ℂ) (PR : Matrix (m × (u × n)) (m × (u × n)) ℂ)
    (h1 : ((1 : Matrix m m ℂ) ⊗ₖ (((1 : Matrix u u ℂ) ⊗ₖ (1 : Matrix n n ℂ)) * EUN)) * E2R *
      (((1 : Matrix m m ℂ) ⊗ₖ (((1 : Matrix u u ℂ) ⊗ₖ (1 : Matrix n n ℂ)) * EUN)) * E2R)ᴴ = PR)
    (h2 : ofEquiv (Equiv.prodAssoc m u n) * PL = PR * ofEquiv (Equiv.prodAssoc m u n))
    (h3 : PL * (((((1 : Matrix m m ℂ) ⊗ₖ (1 : Matrix u u ℂ)) * EMU) ⊗ₖ (1 : Matrix n n ℂ)) * E2L) =
      (((((1 : Matrix m m ℂ) ⊗ₖ (1 : Matrix u u ℂ)) * EMU) ⊗ₖ (1 : Matrix n n ℂ)) * E2L))
    (h4 : EMNᴴ * (((1 : Matrix m m ℂ) ⊗ₖ Lam) * ofEquiv (Equiv.prodAssoc m u n)) =
      EMNᴴ * (Rho ⊗ₖ (1 : Matrix n n ℂ))) :
    EMNᴴ * ((1 : Matrix m m ℂ) ⊗ₖ (Lam * EUN)) * E2R *
        ((((1 : Matrix m m ℂ) ⊗ₖ (((1 : Matrix u u ℂ) ⊗ₖ (1 : Matrix n n ℂ)) * EUN)) * E2R)ᴴ *
          ofEquiv (Equiv.prodAssoc m u n) *
          (((((1 : Matrix m m ℂ) ⊗ₖ (1 : Matrix u u ℂ)) * EMU) ⊗ₖ (1 : Matrix n n ℂ)) * E2L)) =
      EMNᴴ * ((Rho * EMU) ⊗ₖ (1 : Matrix n n ℂ)) * E2L := by
  set QR := ((1 : Matrix m m ℂ) ⊗ₖ (((1 : Matrix u u ℂ) ⊗ₖ (1 : Matrix n n ℂ)) * EUN)) * E2R with hQR
  set QL := ((((1 : Matrix m m ℂ) ⊗ₖ (1 : Matrix u u ℂ)) * EMU) ⊗ₖ (1 : Matrix n n ℂ)) * E2L with hQL
  have eR : EMNᴴ * ((1 : Matrix m m ℂ) ⊗ₖ (Lam * EUN)) * E2R =
      EMNᴴ * ((1 : Matrix m m ℂ) ⊗ₖ Lam) * QR := by
    rw [hQR, one_kronecker_one, Matrix.one_mul,
      show (1 : Matrix m m ℂ) ⊗ₖ (Lam * EUN) = ((1 : Matrix m m ℂ) ⊗ₖ Lam) * (1 ⊗ₖ EUN) by
        rw [← mul_kronecker_mul, Matrix.one_mul]]
    simp only [Matrix.mul_assoc]
  have eL : EMNᴴ * ((Rho * EMU) ⊗ₖ (1 : Matrix n n ℂ)) * E2L =
      EMNᴴ * (Rho ⊗ₖ (1 : Matrix n n ℂ)) * QL := by
    rw [hQL, one_kronecker_one, Matrix.one_mul,
      show (Rho * EMU) ⊗ₖ (1 : Matrix n n ℂ) = (Rho ⊗ₖ (1 : Matrix n n ℂ)) * (EMU ⊗ₖ 1) by
        rw [← mul_kronecker_mul, Matrix.one_mul]]
    simp only [Matrix.mul_assoc]
  rw [eR, eL]
  calc EMNᴴ * ((1 : Matrix m m ℂ) ⊗ₖ Lam) * QR * (QRᴴ * ofEquiv (Equiv.prodAssoc m u n) * QL)
      = EMNᴴ * ((1 : Matrix m m ℂ) ⊗ₖ Lam) * ((QR * QRᴴ) * ofEquiv (Equiv.prodAssoc m u n)) * QL := by
        simp only [Matrix.mul_assoc]
    _ = EMNᴴ * (((1 : Matrix m m ℂ) ⊗ₖ Lam) * ofEquiv (Equiv.prodAssoc m u n)) * (PL * QL) := by
        rw [h1, ← h2]; simp only [Matrix.mul_assoc]
    _ = _ := by rw [h3, h4]

end ActStep

namespace BimTree.Shift

variable {w w' : BimTree F}

/-- The comparison of a reindexing is a coisometry. -/
theorem cmp_mul_adj (S : Shift w w') : S.cmp * (S.cmp)ᴴ = 1 := by
  unfold cmp
  simp only [conjTranspose_mul, conjTranspose_conjTranspose, ofEquiv_adj]
  calc (Q w')ᴴ * ofEquiv S.σ * Q w * ((Q w)ᴴ * (ofEquiv S.σ.symm * Q w'))
      = (Q w')ᴴ * ofEquiv S.σ * (Q w * (Q w)ᴴ) * ofEquiv S.σ.symm * Q w' := by
        simp only [Matrix.mul_assoc]
    _ = (Q w')ᴴ * P w' * (ofEquiv S.σ * ofEquiv S.σ.symm) * Q w' := by
        rw [Q_range, Matrix.mul_assoc _ (ofEquiv S.σ), S.P_comm]; simp only [Matrix.mul_assoc]
    _ = 1 := by
        rw [Qadj_P, ofEquiv_trans, Equiv.symm_trans_self, ofEquiv_refl, Matrix.mul_one, Q_iso]

/-- The comparison of a reindexing depends only on the permutation. -/
theorem cmp_congr {S S' : Shift w w'} (h : S.σ = S'.σ) : S.cmp = S'.cmp := by
  unfold cmp; rw [h]

end BimTree.Shift

namespace BimCat

open BimTree

/-- The isomorphism of a shift, with its adjoint as inverse. -/
def shiftIso {w w' : BimTree F} (S : Shift w w') : obj w ≅ obj w' where
  hom := S.hom
  inv := adj S.hom
  hom_inv_id := BimHom.ext S.cmp_adj_cmp
  inv_hom_id := BimHom.ext S.cmp_mul_adj

/-- **The associator** of the balanced product. -/
def associatorIso (M N P : BimCat F) :
    tensorObj (tensorObj M N) P ≅ tensorObj M (tensorObj N P) :=
  shiftIso (Shift.assoc (.leaf M) (.leaf N) (.leaf P))

/-- The matrix of the associator of the balanced product is the comparison between the two
    bracketings. -/
theorem mat_associator (M N P : BimCat F) :
    mat (associatorIso M N P).hom = (Shift.assoc (.leaf M) (.leaf N) (.leaf P)).cmp := rfl

/-- The associator of the balanced product is natural. -/
theorem associator_naturality {M M' N N' P P' : BimCat F} (f : M ⟶ M') (g : N ⟶ N')
    (h : P ⟶ P') :
    tensorHom (tensorHom f g) h ≫ (associatorIso M' N' P').hom =
      (associatorIso M N P).hom ≫ tensorHom f (tensorHom g h) := by
  apply BimHom.ext
  exact Shift.cmp_natural (Shift.assoc (.leaf M) (.leaf N) (.leaf P))
    (Shift.assoc (.leaf M') (.leaf N') (.leaf P'))
    (.node (.node (.leaf f) (.leaf g)) (.leaf h)) (.node (.leaf f) (.node (.leaf g) (.leaf h)))
    (bim_ofEquiv_assoc_kron (mat f) (mat g) (mat h))

/-- The associator of the balanced product satisfies the pentagon identity. -/
theorem pentagon (M N P Q : BimCat F) :
    tensorHom (associatorIso M N P).hom (𝟙 Q) ≫ (associatorIso M (tensorObj N P) Q).hom ≫
        tensorHom (𝟙 M) (associatorIso N P Q).hom =
      (associatorIso (tensorObj M N) P Q).hom ≫ (associatorIso M N (tensorObj P Q)).hom := by
  apply BimHom.ext
  have e1 : mat (tensorHom (associatorIso M N P).hom (𝟙 Q)) =
      ((Shift.assoc (.leaf M) (.leaf N) (.leaf P)).whiskerRight (.leaf Q)).cmp :=
    (Shift.cmp_whiskerRight (Shift.assoc (.leaf M) (.leaf N) (.leaf P)) (.leaf Q)).symm
  have e2 : mat (associatorIso M (tensorObj N P) Q).hom =
      (Shift.assoc (.leaf M) (.node (.leaf N) (.leaf P)) (.leaf Q)).cmp :=
    (Shift.cmp_assoc (.leaf M) (.node (.leaf N) (.leaf P)) (.leaf Q)).symm
  have e3 : mat (tensorHom (𝟙 M) (associatorIso N P Q).hom) =
      ((Shift.assoc (.leaf N) (.leaf P) (.leaf Q)).whiskerLeft (.leaf M)).cmp :=
    (Shift.cmp_whiskerLeft (.leaf M) (Shift.assoc (.leaf N) (.leaf P) (.leaf Q))).symm
  have e4 : mat (associatorIso (tensorObj M N) P Q).hom =
      (Shift.assoc (.node (.leaf M) (.leaf N)) (.leaf P) (.leaf Q)).cmp :=
    (Shift.cmp_assoc (.node (.leaf M) (.leaf N)) (.leaf P) (.leaf Q)).symm
  have e5 : mat (associatorIso M N (tensorObj P Q)).hom =
      (Shift.assoc (.leaf M) (.leaf N) (.node (.leaf P) (.leaf Q))).cmp :=
    (Shift.cmp_assoc (.leaf M) (.leaf N) (.node (.leaf P) (.leaf Q))).symm
  change mat (tensorHom (𝟙 M) (associatorIso N P Q).hom) *
      mat (associatorIso M (tensorObj N P) Q).hom *
        mat (tensorHom (associatorIso M N P).hom (𝟙 Q)) =
    mat (associatorIso M N (tensorObj P Q)).hom * mat (associatorIso (tensorObj M N) P Q).hom
  rw [e1, e2, e3, e4, e5, Matrix.mul_assoc, Shift.cmp_comp, Shift.cmp_comp, Shift.cmp_comp]
  apply Shift.cmp_congr
  ext ⟨⟨⟨m, n⟩, p⟩, q⟩ <;> rfl

/-- The left unitor as a map. -/
def leftUnitorHom (M : BimCat F) : tensorObj (unitObj F) M ⟶ M :=
  ⟨actL M * (bc (unitObj F) M).E,
    fun a => bim_act_comp (actL M) (actL M) _ _ _ _ _ _ (bc (unitObj F) M).range
      (bc (unitObj F) M).range (bc (unitObj F) M).iso
      (F.regular.balancing_left_comm M.bim F.toSeparability a) (actL_left M a),
    fun b => bim_act_comp (actL M) (actL M) _ _ _ _ _ _ (bc (unitObj F) M).range
      (bc (unitObj F) M).range (bc (unitObj F) M).iso
      (by simpa using F.regular.balancing_right_comm M.bim F.toSeparability (unop b))
      (actL_right M b)⟩

/-- The right unitor as a map. -/
def rightUnitorHom (M : BimCat F) : tensorObj M (unitObj F) ⟶ M :=
  ⟨actR M * (bc M (unitObj F)).E,
    fun a => bim_act_comp (actR M) (actR M) _ _ _ _ _ _ (bc M (unitObj F)).range
      (bc M (unitObj F)).range (bc M (unitObj F)).iso
      (M.bim.balancing_left_comm F.regular F.toSeparability a) (actR_left M a),
    fun b => bim_act_comp (actR M) (actR M) _ _ _ _ _ _ (bc M (unitObj F)).range
      (bc M (unitObj F)).range (bc M (unitObj F)).iso
      (by simpa using M.bim.balancing_right_comm F.regular F.toSeparability (unop b))
      (actR_right M b)⟩

/-- Matrix step: a coisometry `L` with range `Pi` composed with an isometry onto `Pi` is unitary. -/
theorem unitor_iso_step {Y A : Type*} [Fintype Y] [Fintype A] [DecidableEq Y] {r : ℕ}
    (L : Matrix Y A ℂ) (E : Matrix A (Fin r) ℂ) (Pi : Matrix A A ℂ) (h1 : L * Lᴴ = 1)
    (h2 : Lᴴ * L = Pi) (hE : E * Eᴴ = Pi) (iE : Eᴴ * E = 1) :
    (L * E)ᴴ * (L * E) = 1 ∧ (L * E) * (L * E)ᴴ = 1 := by
  constructor
  · rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Lᴴ, h2, ← hE]
    simp only [← Matrix.mul_assoc]; rw [iE, Matrix.one_mul, iE]
  · rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc E, hE, ← h2, ← Matrix.mul_assoc,
      ← Matrix.mul_assoc, h1, Matrix.one_mul, h1]

/-- **The left unitor** of the balanced product. -/
def leftUnitorIso (M : BimCat F) : tensorObj (unitObj F) M ≅ M where
  hom := leftUnitorHom M
  inv := adj (leftUnitorHom M)
  hom_inv_id := BimHom.ext (unitor_iso_step (actL M) _ _ (actL_mul_adj M) (actL_adj_mul M)
    (bc (unitObj F) M).range (bc (unitObj F) M).iso).1
  inv_hom_id := BimHom.ext (unitor_iso_step (actL M) _ _ (actL_mul_adj M) (actL_adj_mul M)
    (bc (unitObj F) M).range (bc (unitObj F) M).iso).2

/-- **The right unitor** of the balanced product. -/
def rightUnitorIso (M : BimCat F) : tensorObj M (unitObj F) ≅ M where
  hom := rightUnitorHom M
  inv := adj (rightUnitorHom M)
  hom_inv_id := BimHom.ext (unitor_iso_step (actR M) _ _ (actR_mul_adj M) (actR_adj_mul M)
    (bc M (unitObj F)).range (bc M (unitObj F)).iso).1
  inv_hom_id := BimHom.ext (unitor_iso_step (actR M) _ _ (actR_mul_adj M) (actR_adj_mul M)
    (bc M (unitObj F)).range (bc M (unitObj F)).iso).2

/-- The left unitor of the balanced product is natural. -/
theorem leftUnitor_naturality {M N : BimCat F} (f : M ⟶ N) :
    tensorHom (𝟙 (unitObj F)) f ≫ (leftUnitorIso N).hom = (leftUnitorIso M).hom ≫ f :=
  BimHom.ext (bim_act_comp (actL N) (actL M) _ _ _ (mat f) _ _ (bc (unitObj F) N).range
    (bc (unitObj F) M).range (bc (unitObj F) M).iso
    (RefBimodule.balancing_tensor_comm F.toSeparability (𝟙 (unitObj F)) f)
    (actL_natural f).symm)

/-- The right unitor of the balanced product is natural. -/
theorem rightUnitor_naturality {M N : BimCat F} (f : M ⟶ N) :
    tensorHom f (𝟙 (unitObj F)) ≫ (rightUnitorIso N).hom = (rightUnitorIso M).hom ≫ f :=
  BimHom.ext (bim_act_comp (actR N) (actR M) _ _ _ (mat f) _ _ (bc N (unitObj F)).range
    (bc M (unitObj F)).range (bc M (unitObj F)).iso
    (RefBimodule.balancing_tensor_comm F.toSeparability f (𝟙 (unitObj F)))
    (actR_natural f).symm)

/-- The two ways of absorbing the unit agree on the balanced range (`m·k ⊗ n = m ⊗ k·n`). -/
theorem triangle_key (M N : BimCat F) :
    M.bim.balancing N.bim F.toSeparability *
        (((1 : Matrix M.bim.ι M.bim.ι ℂ) ⊗ₖ actL N) *
          ofEquiv (Equiv.prodAssoc M.bim.ι (Fin F.k) N.bim.ι)) =
      M.bim.balancing N.bim F.toSeparability * (actR M ⊗ₖ (1 : Matrix N.bim.ι N.bim.ι ℂ)) := by
  ext ⟨m, n⟩ ⟨⟨m', i⟩, n'⟩
  have l1 : (M.bim.balancing N.bim F.toSeparability *
      (((1 : Matrix M.bim.ι M.bim.ι ℂ) ⊗ₖ actL N) *
        ofEquiv (Equiv.prodAssoc M.bim.ι (Fin F.k) N.bim.ι))) (m, n) ((m', i), n') =
      (M.bim.balancing N.bim F.toSeparability *
        ((1 : Matrix M.bim.ι M.bim.ι ℂ) ⊗ₖ N.bim.left (F.b i))) (m, n) (m', n') := by
    rw [mul_ofEquiv, Matrix.mul_apply, Matrix.mul_apply]
    rfl
  have l2 : (M.bim.balancing N.bim F.toSeparability * (actR M ⊗ₖ (1 : Matrix N.bim.ι N.bim.ι ℂ)))
      (m, n) ((m', i), n') = (M.bim.balancing N.bim F.toSeparability *
        (M.bim.right (op (F.b i)) ⊗ₖ (1 : Matrix N.bim.ι N.bim.ι ℂ))) (m, n) (m', n') := by
    rw [Matrix.mul_apply, Matrix.mul_apply]
    rfl
  rw [l1, l2]
  exact (congrArg (fun A => A (m, n) (m', n'))
    (M.bim.balancing_right_eq_left N.bim F.toSeparability (F.b i))).symm

/-- The associator and unitors of the balanced product satisfy the triangle identity. -/
theorem triangle (M N : BimCat F) :
    (associatorIso M (unitObj F) N).hom ≫ tensorHom (𝟙 M) (leftUnitorIso N).hom =
      tensorHom (rightUnitorIso M).hom (𝟙 N) := by
  apply BimHom.ext
  have h4 : (bc M N).Eᴴ * (((1 : Matrix M.bim.ι M.bim.ι ℂ) ⊗ₖ actL N) *
      ofEquiv (Equiv.prodAssoc M.bim.ι (Fin F.k) N.bim.ι)) =
      (bc M N).Eᴴ * (actR M ⊗ₖ (1 : Matrix N.bim.ι N.bim.ι ℂ)) := by
    rw [← (bc M N).adj_balancing, Matrix.mul_assoc, triangle_key, ← Matrix.mul_assoc]
  exact bim_triangle_step (bc M N).E (actL N) (actR M) (bc M (unitObj F)).E (bc (unitObj F) N).E
    (bc (tensorObj M (unitObj F)) N).E (bc M (tensorObj (unitObj F) N)).E
    (BimTree.P (.node (.node (.leaf M) (.leaf (unitObj F))) (.leaf N)))
    (BimTree.P (.node (.leaf M) (.node (.leaf (unitObj F)) (.leaf N))))
    (BimTree.Q_range (.node (.leaf M) (.node (.leaf (unitObj F)) (.leaf N))))
    (BimTree.Shift.assoc (.leaf M) (.leaf (unitObj F)) (.leaf N)).P_comm
    (BimTree.P_Q (.node (.node (.leaf M) (.leaf (unitObj F))) (.leaf N))) h4

end BimCat

end SymPlGH.Evaluation.Odd.Chains
