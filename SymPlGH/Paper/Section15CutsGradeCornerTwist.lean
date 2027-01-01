module

public import SymPlGH.Evaluation.Odd.Fine.HostFrobenius
public import SymPlGH.Evaluation.Odd.Codes.FrobFrameCode
public import SymPlGH.Evaluation.Odd.Codes.FrobDiagFibre

@[expose] public section

/-!
# The twisted product of two codes of a family (Lemma 15.67(a), the grade labels taken together)

In the code diagrams of a family of codes of Section 13, each code is a special dagger Frobenius algebra
(`codeAlg`), and the crossing `σ_{s t}` of the code `s` through the code `t` twists the two: it is unitary, passes the
product and the unit of `t`, and its adjoint passes those of `s` (`twistPassage_sym`). So the twisted product
`(m_t ⊗ m_s)(1 ⊗ σ_{s t} ⊗ 1)` with the unit `u_t ⊗ u_s` is a special dagger Frobenius algebra on the word `t s`
(`twisted_diagFrob`), whose matrices satisfy the laws of a code of Section 13 (`twistedCode`).

Paper: Lemma 15.67(a); Lemma 15.27(iii); Section 13 (the codes and their crossings).
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false

namespace SymPlGH.Evaluation.Odd.Codes.FrobCodeFamily

open CategoryTheory MonoidalCategory SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Fine
open SymPlGH.Record.Direct (copyProduct unitColumn)
open scoped Kronecker Matrix
open SymPlGH.CopyPartition

variable {σ : Type} [Fintype σ] [DecidableEq σ] (F : FrobCodeFamily σ)

/-- **A code as a special dagger Frobenius algebra in the code diagrams.** -/
def codeAlg (t : σ) : FrobeniusAlgebra (Diag.monoidalDagger F) where
  obj := F.letter t
  mul := F.mul t
  unit := F.unit t
  mul_assoc := by
    rw [show (α_ (F.letter t) (F.letter t) (F.letter t)).hom = 𝟙 _ from rfl, Category.id_comp]
    exact F.mul_assoc' t
  unit_mul := by
    rw [show (λ_ (F.letter t)).inv = 𝟙 _ from rfl, Category.id_comp]
    exact F.unit_mul t
  mul_unit := by
    rw [show (ρ_ (F.letter t)).inv = 𝟙 _ from rfl, Category.id_comp]
    exact F.mul_unit t
  special := F.mul_special t
  frobenius := F.frob t

/-- The adjoint of the crossing of two codes is the opposite crossing. -/
theorem adjoint_sym (s t : σ) : (Diag.monoidalDagger F).adjoint (F.sym s t) = F.sym t s := by
  calc (Diag.monoidalDagger F).adjoint (F.sym s t)
      = (Diag.monoidalDagger F).adjoint (F.sym s t) ≫ (F.sym s t ≫ F.sym t s) := by
        rw [F.sym_inv, Category.comp_id]
    _ = F.sym t s := by rw [← Category.assoc, F.sym_unitary, Category.id_comp]

/-- The crossing of `s` through `t` passes the product of `t`. -/
theorem sym_natural_mul (s t : σ) :
    (F.letter s ◁ F.mul t) ≫ F.sym s t =
      ((α_ (F.letter s) (F.letter t) (F.letter t)).inv ≫ (F.sym s t ▷ F.letter t) ≫
        (α_ (F.letter t) (F.letter s) (F.letter t)).hom ≫ (F.letter t ◁ F.sym s t) ≫
          (α_ (F.letter t) (F.letter t) (F.letter s)).inv) ≫ (F.mul t ▷ F.letter s) := by
  have h := F.hb_natural_mul s t
  rw [hb_letter, hb_cons, hb_letter] at h
  rw [h, show (α_ (F.letter t) (F.letter t) (F.letter s)).inv = 𝟙 _ from rfl, Category.comp_id]

/-- The crossing of `s` through `t` passes the unit of `t`. -/
theorem sym_natural_unit (s t : σ) :
    (F.letter s ◁ F.unit t) ≫ F.sym s t = ((ρ_ (F.letter s)).hom ≫ (λ_ (F.letter s)).inv) ≫ (F.unit t ▷ F.letter s) := by
  have h := F.hb_natural_unit s t
  rw [hb_letter, hb_unit] at h
  exact h

/-- **The crossing of two codes twists them** (Section 13): `σ_{s t}` is unitary, passes the product and the unit of
`t`, and its adjoint `σ_{t s}` passes those of `s`. -/
theorem twistPassage_sym (s t : σ) : TwistPassage (F.codeAlg t) (F.codeAlg s) (F.sym s t) where
  unitary := F.sym_unitary s t
  unitary' := F.sym_unitary' s t
  natR := F.sym_natural_mul s t
  natL' := by
    have h := F.sym_natural_mul t s
    rw [← F.adjoint_sym s t] at h
    exact h
  unitR := F.sym_natural_unit s t
  unitL' := by
    have h := F.sym_natural_unit t s
    rw [← F.adjoint_sym s t] at h
    exact h

/-- **The twisted product of two codes** `(m_t ⊗ m_s)(1 ⊗ σ_{s t} ⊗ 1)` on the word `t s`. -/
abbrev twistedPairMul (s t : σ) : (⟨[t, s] ++ [t, s]⟩ : F.Diag) ⟶ ⟨[t, s]⟩ :=
  twistedMul (F.codeAlg t) (F.codeAlg s) (F.sym s t)

/-- **The unit of the twisted product** `u_t ⊗ u_s`. -/
abbrev twistedPairUnit (s t : σ) : (⟨[]⟩ : F.Diag) ⟶ ⟨[t, s]⟩ :=
  twistedUnit (F.codeAlg t) (F.codeAlg s)

/-- **The twisted product of two codes is a special dagger Frobenius algebra on the word `t s`** in the code
diagrams, with the identity as its support. -/
theorem twisted_diagFrob (s t : σ) :
    F.DiagFrob [t, s] (𝟙 _) (F.twistedPairMul s t) (F.twistedPairUnit s t) := by
  obtain ⟨hA, hL, hR, hS, hF⟩ := TwistPassage.laws _ _ _ (F.twistPassage_sym s t)
  have hadj : (Diag.monoidalDagger F).adjoint (𝟙 (⟨[t, s]⟩ : F.Diag)) = 𝟙 _ := by
    apply Subtype.ext
    rw [Diag.monoidalDagger_adjoint_val, Diag.id_val, F.wordProj_conjTranspose]
  have hid : ∀ (u v : List σ), (𝟙 (⟨u⟩ : F.Diag) ⊗ₘ 𝟙 (⟨v⟩ : F.Diag)) = 𝟙 _ := fun u v =>
    MonoidalCategory.id_tensorHom_id _ _
  refine ⟨Category.comp_id _, hadj, Category.comp_id _, ?_, ?_, Category.comp_id _, ?_, ?_, ?_, hS, ?_⟩
  · show (𝟙 _ ⊗ₘ 𝟙 _) ≫ _ = _
    rw [hid, Category.id_comp]
  · show (𝟙 _ ⊗ₘ 𝟙 _) ≫ _ = _
    rw [hid, Category.id_comp]
  · rw [show (λ_ ((F.codeAlg t).obj ⊗ (F.codeAlg s).obj)).inv = 𝟙 _ from rfl, Category.id_comp] at hL
    exact hL
  · exact hR
  · exact hA
  · exact hF.symm

theorem twistedPairMul_eq (F : FrobCodeFamily σ) (s t : σ) :
    F.twistedPairMul s t = (show (⟨[t, s] ++ [t, s]⟩ : F.Diag) ⟶ ⟨[t, s]⟩ from
      (F.letter t ◁ (F.sym s t ▷ F.letter s)) ≫ (F.mul t ⊗ₘ F.mul s)) := by
  simp only [twistedPairMul, twistedMul, twist, codeAlg]
  rw [show (α_ (F.letter t) (F.letter s) (F.letter t ⊗ F.letter s)).hom = 𝟙 _ from rfl,
    show (α_ (F.letter t) (F.letter t) (F.letter s ⊗ F.letter s)).inv = 𝟙 _ from rfl,
    show (α_ (F.letter s) (F.letter t) (F.letter s)).inv = 𝟙 _ from rfl,
    show (α_ (F.letter t) (F.letter s) (F.letter s)).hom = 𝟙 _ from rfl]
  simp only [Category.id_comp, Category.comp_id, MonoidalCategory.id_tensorHom, MonoidalCategory.tensorHom_id]


section Reindex

variable {H K : Type} [Fintype H] [DecidableEq H] [Fintype K] [DecidableEq K]

theorem sdf_reindex (e : H ≃ K) {m : Matrix H (H × H) ℂ} {η : Matrix H Unit ℂ} {P : Matrix H H ℂ}
    (h : SpecialDaggerFrobeniusMatrix m η P) :
    SpecialDaggerFrobeniusMatrix (m.submatrix e.symm (Prod.map e.symm e.symm)) (η.submatrix e.symm id)
      (P.submatrix e.symm e.symm) := by
  have hpm : ⇑(e.symm.prodCongr e.symm) = Prod.map e.symm e.symm := rfl
  have hL : insertLeftUnit (η.submatrix e.symm id) =
      (insertLeftUnit η).submatrix (e.symm.prodCongr e.symm) e.symm := by
    ext ⟨i, j⟩ k
    simp [insertLeftUnit, Matrix.one_apply]
  have hR : insertRightUnit (η.submatrix e.symm id) =
      (insertRightUnit η).submatrix (e.symm.prodCongr e.symm) e.symm := by
    ext ⟨i, j⟩ k
    simp [insertRightUnit, Matrix.one_apply]
  have hM : multiplyFirstPair (m.submatrix e.symm (Prod.map e.symm e.symm)) =
      (multiplyFirstPair m).submatrix (e.symm.prodCongr e.symm) (e.symm.prodCongr (e.symm.prodCongr e.symm)) := by
    ext ⟨i, j⟩ ⟨k, l, n⟩
    simp [multiplyFirstPair, Matrix.one_apply]
  have hI : ((1 : Matrix K K ℂ) ⊗ₖ m.submatrix e.symm (Prod.map e.symm e.symm)) =
      ((1 : Matrix H H ℂ) ⊗ₖ m).submatrix (e.symm.prodCongr e.symm) (e.symm.prodCongr (e.symm.prodCongr e.symm)) := by
    ext ⟨i, j⟩ ⟨k, l, n⟩
    simp [Matrix.one_apply]
  have hA : (m.submatrix e.symm (Prod.map e.symm e.symm))ᴴ = mᴴ.submatrix (e.symm.prodCongr e.symm) e.symm := by
    rw [Matrix.conjTranspose_submatrix]; rfl
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [hL, ← hpm, Matrix.submatrix_mul_equiv, h.leftUnit]
  · rw [hR, ← hpm, Matrix.submatrix_mul_equiv, h.rightUnit]
  · rw [hM, hI, ← hpm, Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv, h.assoc]
  · rw [hA, ← hpm, Matrix.submatrix_mul_equiv, h.special]
  · rw [hA, hM, hI, Matrix.conjTranspose_submatrix, ← hpm, Matrix.submatrix_mul_equiv,
      Matrix.submatrix_mul_equiv, h.frobenius]

end Reindex


/-! ### The twisted product of two COPY codes in their coordinates -/

section Copy

variable {σ : Type} [Fintype σ] [DecidableEq σ] (G : SymPlGH.Evaluation.Frames.CodeFamily σ)

theorem toFrob_P (s : σ) : (G.toFrob.code s).P = 1 := rfl
theorem toFrob_m (s : σ) : (G.toFrob.code s).m = copyProduct (G.X s) := rfl
theorem toFrob_T (s t : σ) : G.toFrob.T s t = G.cross s t := rfl

theorem mul_val_apply (t : σ) (x a a' : G.X t) :
    (G.toFrob.mul t).1 (x, ()) (a, (a', ())) = if a = x ∧ a' = x then 1 else 0 := by
  show G.toFrob.mulGen t _ _ = _
  rw [mulGen_eq]
  rfl

variable {G} in
/-- The two-letter coordinates. -/
abbrev eTS (s t : σ) : wordOf (fun u => (G.toFrob.code u).H) [t, s] ≃ G.X t × G.X s :=
  wordTwo (fun u => (G.toFrob.code u).H) t s

/-- The four-letter middle coordinates. -/
def eMid (s t : σ) : wordOf (fun u => (G.toFrob.code u).H) [t, t, s, s] ≃ (G.X t × G.X t) × (G.X s × G.X s) where
  toFun q := ((q.1, q.2.1), (q.2.2.1, q.2.2.2.1))
  invFun p := (p.1.1, p.1.2, p.2.1, p.2.2, ())
  left_inv q := by obtain ⟨a, b, c, e, ⟨⟩⟩ := q; rfl
  right_inv p := by obtain ⟨⟨a, b⟩, c, e⟩ := p; rfl

/-- The four-letter input coordinates. -/
def eIn (s t : σ) : wordOf (fun u => (G.toFrob.code u).H) [t, s, t, s] ≃ G.X t × ((G.X s × G.X t) × G.X s) where
  toFun q := (q.1, ((q.2.1, q.2.2.1), q.2.2.2.1))
  invFun p := (p.1, p.2.1.1, p.2.1.2, p.2.2, ())
  left_inv q := by obtain ⟨a, b, c, e, ⟨⟩⟩ := q; rfl
  right_inv p := by obtain ⟨a, ⟨b, c⟩, e⟩ := p; rfl

/-- The middle coordinates regrouped. -/
def eReg (s t : σ) : (G.X t × G.X t) × (G.X s × G.X s) ≃ G.X t × ((G.X t × G.X s) × G.X s) where
  toFun p := (p.1.1, ((p.1.2, p.2.1), p.2.2))
  invFun p := ((p.1, p.2.1.1), (p.2.1.2, p.2.2))
  left_inv _ := rfl
  right_inv _ := rfl

theorem mulmul_val (s t : σ) :
    (G.toFrob.mul t ⊗ₘ G.toFrob.mul s).1 = (show Matrix (G.toFrob.word [t, s]) (G.toFrob.word [t, t, s, s]) ℂ from
      ((copyProduct (G.X t)) ⊗ₖ (copyProduct (G.X s))).submatrix (eTS s t) (eMid G s t)) := by
  rw [Diag.tensorHom_val]
  show wordKron (G.toFrob.mulGen t) (G.toFrob.mulGen s) = _
  rw [mulGen_eq, mulGen_eq]
  ext ⟨x, y, ⟨⟩⟩ ⟨a, b, c, e, ⟨⟩⟩
  rfl

theorem whisk_val (s t : σ) :
    (G.toFrob.letter t ◁ (G.toFrob.sym s t ▷ G.toFrob.letter s)).1 =
      (show Matrix (G.toFrob.word [t, t, s, s]) (G.toFrob.word [t, s, t, s]) ℂ from
        (((1 : Matrix (G.X t) (G.X t) ℂ) ⊗ₖ ((G.cross s t) ⊗ₖ (1 : Matrix (G.X s) (G.X s) ℂ))).submatrix
          (eReg G s t) id).submatrix (eMid G s t) (eIn G s t)) := by
  rw [Diag.whiskerLeft_val, Diag.whiskerRight_val, sym_val]
  dsimp only [letter]
  rw [wordProj_single, wordProj_single, toFrob_P, toFrob_P, toFrob_T, Matrix.one_kronecker_one, Matrix.mul_one]
  ext ⟨a, b, c, e, ⟨⟩⟩ ⟨a', b', c', e', ⟨⟩⟩
  rfl

theorem twistedPairMul_val (s t : σ) :
    (G.toFrob.twistedPairMul s t).1 = (show Matrix (G.toFrob.word [t, s]) (G.toFrob.word [t, s, t, s]) ℂ from
      ((((copyProduct (G.X t)) ⊗ₖ (copyProduct (G.X s))) *
        ((1 : Matrix (G.X t) (G.X t) ℂ) ⊗ₖ ((G.cross s t) ⊗ₖ (1 : Matrix (G.X s) (G.X s) ℂ))).submatrix
          (eReg G s t) id).submatrix (eTS s t) (eIn G s t))) := by
  rw [twistedPairMul_eq]
  erw [Diag.comp_val, mulmul_val, whisk_val]
  exact Matrix.submatrix_mul_equiv _ _ _ _ _



/-- The pairs of the two input points, regrouped for the middle exchange. -/
def ePair (s t : σ) : (G.X t × G.X s) × (G.X t × G.X s) ≃ G.X t × ((G.X s × G.X t) × G.X s) where
  toFun p := (p.1.1, ((p.1.2, p.2.1), p.2.2))
  invFun p := ((p.1, p.2.1.1), (p.2.1.2, p.2.2))
  left_inv _ := rfl
  right_inv _ := rfl

/-- **The twisted product of two COPY codes on the pairs of their points**: `(m_t ⊗ m_s)(1 ⊗ σ_{s t} ⊗ 1)`. -/
def pairMulMat (s t : σ) : Matrix (G.X t × G.X s) ((G.X t × G.X s) × (G.X t × G.X s)) ℂ :=
  (((copyProduct (G.X t)) ⊗ₖ (copyProduct (G.X s))) *
    ((1 : Matrix (G.X t) (G.X t) ℂ) ⊗ₖ ((G.cross s t) ⊗ₖ (1 : Matrix (G.X s) (G.X s) ℂ))).submatrix
      (eReg G s t) id).submatrix id (ePair G s t)

/-- **The unit of the twisted product of two COPY codes**: `u_t ⊗ u_s`. -/
def pairUnitMat (s t : σ) : Matrix (G.X t × G.X s) Unit ℂ :=
  (unitColumn (G.X t) ⊗ₖ unitColumn (G.X s)).submatrix id (fun _ => ((), ()))

/-- The entries of the twisted product of two COPY codes: `e_a e_b ⊗ e_{a'} e_{b'} ↦ [x = a] [y = b'] σ_{s t}(x y, b a')`. -/
theorem pairMulMat_apply (s t : σ) (x a a' : G.X t) (y b b' : G.X s) :
    pairMulMat G s t (x, y) ((a, b), (a', b')) = if x = a ∧ y = b' then G.cross s t (x, y) (b, a') else 0 := by
  simp only [pairMulMat, Matrix.submatrix_apply, id, ePair, Equiv.coe_fn_mk, Matrix.mul_apply, eReg,
    Matrix.kroneckerMap_apply, Fintype.sum_prod_type, copyProduct, Matrix.one_apply]
  by_cases hxa : x = a
  · subst hxa
    by_cases hyb : y = b'
    · subst hyb
      simp [Finset.sum_ite_eq', ite_and]
    · simp [hyb, Ne.symm hyb, ite_and]
  · simp [hxa, Ne.symm hxa, ite_and]

/-- The unit of the twisted product is the constant column. -/
theorem pairUnitMat_apply (s t : σ) (x : G.X t) (y : G.X s) : pairUnitMat G s t (x, y) () = 1 := by
  simp only [pairUnitMat, Matrix.submatrix_apply, Matrix.kroneckerMap_apply, id, SymPlGH.Record.Direct.unitColumn,
    Matrix.of_apply, mul_one]

theorem twistedPairUnit_val (s t : σ) :
    (G.toFrob.twistedPairUnit s t).1 = (show Matrix (G.toFrob.word [t, s]) (G.toFrob.word []) ℂ from
      (pairUnitMat G s t).submatrix (eTS s t) id) := by
  show ((λ_ (𝟙_ G.toFrob.Diag)).inv ≫ (G.toFrob.unit t ⊗ₘ G.toFrob.unit s)).1 = _
  rw [show (λ_ (𝟙_ G.toFrob.Diag)).inv = 𝟙 _ from rfl, Category.id_comp, Diag.tensorHom_val]
  show wordKron (G.toFrob.unitGen t) (G.toFrob.unitGen s) = _
  rw [unitGen_eq, unitGen_eq]
  ext ⟨x, y, ⟨⟩⟩ ⟨⟩
  rfl

/-- **The twisted product of two COPY codes through their crossing is a special dagger Frobenius algebra** on the
pairs of their points. -/
theorem pairMulMat_laws (s t : σ) : SpecialDaggerFrobeniusMatrix (pairMulMat G s t) (pairUnitMat G s t) 1 := by
  have h := sdf_reindex (eTS (G := G) s t) (G.toFrob.twisted_diagFrob s t).word_frob.toFrobCode.frob
  have hm : (wordPairMul (mat (G.toFrob.twistedPairMul s t))).submatrix (eTS (G := G) s t).symm
      (Prod.map (eTS (G := G) s t).symm (eTS (G := G) s t).symm) = pairMulMat G s t := by
    show ((G.toFrob.twistedPairMul s t).1.submatrix id _).submatrix _ _ = _
    rw [twistedPairMul_val]
    ext ⟨x, y⟩ ⟨⟨a, b⟩, ⟨a', b'⟩⟩
    rfl
  have hu : (mat (G.toFrob.twistedPairUnit s t)).submatrix (eTS (G := G) s t).symm id = pairUnitMat G s t := by
    show (G.toFrob.twistedPairUnit s t).1.submatrix _ _ = _
    rw [twistedPairUnit_val]
    ext ⟨x, y⟩ ⟨⟩
    rfl
  have hp : (mat (𝟙 (⟨[t, s]⟩ : G.toFrob.Diag))).submatrix (eTS (G := G) s t).symm (eTS (G := G) s t).symm = 1 := by
    show (G.toFrob.wordProj [t, s]).submatrix _ _ = 1
    rw [wordProj_pair]
    ext ⟨x, y⟩ ⟨a, b⟩
    simp [toFrob_P, Matrix.one_apply, Prod.ext_iff]
  convert h using 1
  · exact hm.symm
  · exact hu.symm
  · exact hp.symm

end Copy

end SymPlGH.Evaluation.Odd.Codes.FrobCodeFamily
