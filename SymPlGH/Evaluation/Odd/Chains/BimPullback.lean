module

public import SymPlGH.Evaluation.Odd.Chains.BimRecast

@[expose] public section

attribute [local simp] Function.swap

/-!
# Bimodules pulled back along a surjective star homomorphism of references

See Section 44 and Lemma 15.17
(the opening by the old regular reference restricted to one position summand), (Lemma 15.16). For a
unital star homomorphism `π : K → K'` of references, a bimodule over `K'` is a
bimodule over `K` on the same space, `a` acting as `π a` (`RefBimodule.pull`). Maps of bimodules
over `K'` are maps over `K` with the same matrix (`BimCat.pullHom`); this is linear, faithful and
preserves adjoints, and for surjective `π` it is full (`BimCat.pullHomInv`).

For surjective `π` the balancing projection of the pulled bimodules over `K` is the balancing
projection over `K'` (`BimCat.pull_balancing`): each kills the balancing differences of the
other, since the actions of `K` on the pulled bimodules are those of the image `π K = K'`. Hence
the balanced products agree up to the change of their chosen isometric coordinates
(`BimCat.pullTensor`), naturally (`pullTensor_natural`) and compatibly with the associators
(`pullTensor_assoc`).
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Chains

open CategoryTheory MonoidalCategory Matrix MulOpposite
open scoped Kronecker

variable {K K' : Type} [Ring K] [Algebra ℂ K] [StarRing K] [Ring K'] [Algebra ℂ K'] [StarRing K']

namespace RefBimodule

/-- The right action of `K` through `π`. -/
def pullRight (π : K →⋆ₐ[ℂ] K') (M : RefBimodule K') : Kᵐᵒᵖ →ₐ[ℂ] Matrix M.ι M.ι ℂ where
  toFun b := M.right (op (π (unop b)))
  map_one' := by simp
  map_mul' x y := by
    change M.right (op (π (unop y * unop x))) = M.right (op (π (unop x))) * M.right (op (π (unop y)))
    rw [map_mul, op_mul, map_mul]
  map_zero' := by simp
  map_add' x y := by
    change M.right (op (π (unop x + unop y))) = M.right (op (π (unop x))) + M.right (op (π (unop y)))
    rw [map_add, show op (π (unop x) + π (unop y)) = op (π (unop x)) + op (π (unop y)) from rfl,
      map_add]
  commutes' c := by
    change M.right (op (π (algebraMap ℂ K c))) = algebraMap ℂ (Matrix M.ι M.ι ℂ) c
    rw [AlgHomClass.commutes, ← MulOpposite.algebraMap_apply, AlgHomClass.commutes]

/-- **A bimodule over `K'` pulled back to `K` along `π`**: the same space, `a` acting as `π a`. -/
abbrev pull (π : K →⋆ₐ[ℂ] K') (M : RefBimodule K') : RefBimodule K where
  ι := M.ι
  left := M.left.comp π.toAlgHom
  right := pullRight π M
  left_star a := by
    change M.left (π (star a)) = (M.left (π a))ᴴ
    rw [map_star, M.left_star]
  right_star a := by
    change M.right (op (π (star a))) = (M.right (op (π a)))ᴴ
    rw [map_star, M.right_star]
  commute a b := M.commute (π a) (π b)

end RefBimodule

namespace BimCat

variable {F : RefFrobenius K} {F' : RefFrobenius K'} (π : K →⋆ₐ[ℂ] K')

/-- **A bimodule over `K'` as a bimodule over `K`.** -/
abbrev pullObj (M : BimCat F') : BimCat F := ⟨M.bim.pull π⟩

variable {π}

/-- **A map over `K'` as a map over `K`**: the same matrix. -/
def pullHom {M N : BimCat F'} (f : M ⟶ N) : pullObj (F := F) π M ⟶ pullObj π N :=
  ⟨f.mat, fun a => f.left_comm (π a), fun b => f.right_comm (op (π (unop b)))⟩

/-- The pulled-back map has the same matrix. -/
@[simp] theorem mat_pullHom {M N : BimCat F'} (f : M ⟶ N) :
    mat (pullHom (F := F) (π := π) f) = mat f := rfl

/-- Pulling back preserves identities. -/
theorem pullHom_id (M : BimCat F') : pullHom (F := F) (π := π) (𝟙 M) = 𝟙 _ := rfl

/-- Pulling back preserves composites. -/
theorem pullHom_comp {M N P : BimCat F'} (f : M ⟶ N) (g : N ⟶ P) :
    pullHom (F := F) (π := π) (f ≫ g) = pullHom f ≫ pullHom g := rfl

/-- Pulling back commutes with adjoints. -/
theorem pullHom_adj {M N : BimCat F'} (f : M ⟶ N) :
    pullHom (F := F) (π := π) (adj f) = adj (pullHom f) := rfl

/-- Pulling back commutes with scalar multiplication. -/
theorem pullHom_smul {M N : BimCat F'} (c : ℂ) (f : M ⟶ N) :
    pullHom (F := F) (π := π) (c • f) = c • pullHom f := rfl

/-- Pulling back maps along the star homomorphism is injective. -/
theorem pullHom_injective {M N : BimCat F'} :
    Function.Injective (pullHom (F := F) (π := π) (M := M) (N := N)) :=
  fun _ _ h => BimHom.ext (congrArg (fun k : pullObj π M ⟶ pullObj π N => k.mat) h)

/-- **For surjective `π` every map over `K` between pulled bimodules is a map over `K'`.** -/
def pullHomInv (hπ : Function.Surjective π) {M N : BimCat F'} (g : pullObj (F := F) π M ⟶ pullObj π N) :
    M ⟶ N :=
  ⟨g.mat, fun a => by
      obtain ⟨b, rfl⟩ := hπ a
      exact g.left_comm b,
    fun b => by
      obtain ⟨c, hc⟩ := hπ (unop b)
      have h := g.right_comm (op c)
      change (g.mat : Matrix N.bim.ι M.bim.ι ℂ) * M.bim.right (op (π c)) =
        N.bim.right (op (π c)) * (g.mat : Matrix N.bim.ι M.bim.ι ℂ) at h
      rw [hc, op_unop] at h
      exact h⟩

/-- For a surjective star homomorphism, every map between pulled-back bimodules is a pulled-back
    map. -/
theorem pullHom_pullHomInv (hπ : Function.Surjective π) {M N : BimCat F'}
    (g : pullObj (F := F) π M ⟶ pullObj π N) : pullHom (pullHomInv hπ g) = g := rfl

variable (π) in
/-- **The balancing projections agree** on pulled bimodules, for surjective `π`. -/
theorem pull_balancing (hπ : Function.Surjective π) (M N : BimCat F') :
    (pullObj (F := F) π M).bim.balancing (pullObj (F := F) π N).bim F.toSeparability =
      M.bim.balancing N.bim F'.toSeparability := by
  refine proj_eq_of_absorb ((pullObj π M).bim.balancing_conjTranspose (pullObj π N).bim _)
    (M.bim.balancing_conjTranspose N.bim _) ?_ ?_
  · refine mul_one_sub_balancing F' M.bim N.bim _ fun a => ?_
    obtain ⟨b, rfl⟩ := hπ a
    exact RefBimodule.balancing_right_eq_left (pullObj π M).bim (pullObj π N).bim F.toSeparability b
  · refine mul_one_sub_balancing F (pullObj π M).bim (pullObj π N).bim _ fun a => ?_
    exact RefBimodule.balancing_right_eq_left M.bim N.bim F'.toSeparability (π a)

variable (hπ : Function.Surjective π)

/-- **The balanced products over `K` and over `K'` agree** on pulled bimodules, up to the change of
their chosen coordinates. -/
def pullTensor (M N : BimCat F') :
    pullObj (F := F) π M ⊗ pullObj π N ≅ pullObj π (tensorObj M N) where
  hom := ⟨(bc M N).Eᴴ * ((bc (pullObj (F := F) π M) (pullObj π N)).E :
      Matrix (M.bim.ι × N.bim.ι) _ ℂ), fun x => by
      have h := bim_compress_intertwine (E := (bc (pullObj (F := F) π M) (pullObj π N)).E)
        (E' := (bc M N).E) (T := 1) (X := M.bim.left (π x) ⊗ₖ (1 : Matrix N.bim.ι N.bim.ι ℂ))
        (X' := M.bim.left (π x) ⊗ₖ (1 : Matrix N.bim.ι N.bim.ι ℂ))
        (bc _ _).range (bc M N).range (bc _ _).iso (bc M N).iso
        (by rw [Matrix.mul_one, Matrix.one_mul, pull_balancing π hπ M N])
        ((pullObj (F := F) π M).bim.balancing_left_comm (pullObj π N).bim F.toSeparability x)
        (by rw [Matrix.mul_one, Matrix.one_mul])
      simp only [Matrix.mul_one] at h
      exact h,
    fun b => by
      have h := bim_compress_intertwine (E := (bc (pullObj (F := F) π M) (pullObj π N)).E)
        (E' := (bc M N).E) (T := 1)
        (X := (1 : Matrix M.bim.ι M.bim.ι ℂ) ⊗ₖ N.bim.right (op (π (unop b))))
        (X' := (1 : Matrix M.bim.ι M.bim.ι ℂ) ⊗ₖ N.bim.right (op (π (unop b))))
        (bc _ _).range (bc M N).range (bc _ _).iso (bc M N).iso
        (by rw [Matrix.mul_one, Matrix.one_mul, pull_balancing π hπ M N])
        ((pullObj (F := F) π M).bim.balancing_right_comm (pullObj π N).bim F.toSeparability (unop b))
        (by rw [Matrix.mul_one, Matrix.one_mul])
      simp only [Matrix.mul_one] at h
      exact h⟩
  inv := ⟨((bc (pullObj (F := F) π M) (pullObj π N)).E : Matrix (M.bim.ι × N.bim.ι) _ ℂ)ᴴ *
      (bc M N).E, fun x => by
      have h := bim_compress_intertwine (E := (bc M N).E)
        (E' := (bc (pullObj (F := F) π M) (pullObj π N)).E) (T := 1)
        (X := M.bim.left (π x) ⊗ₖ (1 : Matrix N.bim.ι N.bim.ι ℂ))
        (X' := M.bim.left (π x) ⊗ₖ (1 : Matrix N.bim.ι N.bim.ι ℂ))
        (bc M N).range (bc _ _).range (bc M N).iso (bc _ _).iso
        (by rw [Matrix.mul_one, Matrix.one_mul, pull_balancing π hπ M N])
        (M.bim.balancing_left_comm N.bim F'.toSeparability (π x))
        (by rw [Matrix.mul_one, Matrix.one_mul])
      simp only [Matrix.mul_one] at h
      exact h,
    fun b => by
      have h := bim_compress_intertwine (E := (bc M N).E)
        (E' := (bc (pullObj (F := F) π M) (pullObj π N)).E) (T := 1)
        (X := (1 : Matrix M.bim.ι M.bim.ι ℂ) ⊗ₖ N.bim.right (op (π (unop b))))
        (X' := (1 : Matrix M.bim.ι M.bim.ι ℂ) ⊗ₖ N.bim.right (op (π (unop b))))
        (bc M N).range (bc _ _).range (bc M N).iso (bc _ _).iso
        (by rw [Matrix.mul_one, Matrix.one_mul, pull_balancing π hπ M N])
        (M.bim.balancing_right_comm N.bim F'.toSeparability (π (unop b)))
        (by rw [Matrix.mul_one, Matrix.one_mul])
      simp only [Matrix.mul_one] at h
      exact h⟩
  hom_inv_id := BimHom.ext (rc_iso_step _ _ _ (bc M N).range
    ((bc (pullObj (F := F) π M) (pullObj π N)).range.trans (pull_balancing π hπ M N))
    (bc (pullObj (F := F) π M) (pullObj π N)).iso)
  inv_hom_id := BimHom.ext (rc_iso_step _ _ _
    ((bc (pullObj (F := F) π M) (pullObj π N)).range.trans (pull_balancing π hπ M N))
    (bc M N).range (bc M N).iso)

/-- **The tensorators are unitary.** -/
theorem pullTensor_unitary (M N : BimCat F') :
    adj (pullTensor (F := F) hπ M N).hom = (pullTensor hπ M N).inv := by
  apply BimHom.ext
  change ((bc M N).Eᴴ * ((bc (pullObj (F := F) π M) (pullObj π N)).E :
      Matrix (M.bim.ι × N.bim.ι) _ ℂ))ᴴ = _
  rw [conjTranspose_mul, conjTranspose_conjTranspose]
  rfl

/-- **The tensorators are natural.** -/
theorem pullTensor_natural {M N M' N' : BimCat F'} (f : M ⟶ M') (g : N ⟶ N') :
    pullHom (F := F) (π := π) (tensorHom f g) =
      (pullTensor hπ M N).inv ≫ (pullHom f ⊗ₘ pullHom g) ≫ (pullTensor hπ M' N').hom :=
  BimHom.ext (rc_nat_step (bc M' N').E
    ((bc (pullObj (F := F) π M') (pullObj π N')).E : Matrix (M'.bim.ι × N'.bim.ι) _ ℂ)
    (mat f ⊗ₖ mat g)
    ((bc (pullObj (F := F) π M) (pullObj π N)).E : Matrix (M.bim.ι × N.bim.ι) _ ℂ)
    (bc M N).E (M.bim.balancing N.bim F'.toSeparability) (M'.bim.balancing N'.bim F'.toSeparability)
    ((bc (pullObj (F := F) π M') (pullObj π N')).range.trans (pull_balancing π hπ M' N'))
    ((bc (pullObj (F := F) π M) (pullObj π N)).range.trans (pull_balancing π hπ M N))
    (bc M' N').adj_balancing (bc M N).balancing_E).symm

/-- **The tensorators are compatible with the associators.** -/
theorem pullTensor_assoc (M N P : BimCat F') :
    pullHom (F := F) (π := π) (α_ M N P).hom =
      (pullTensor hπ (tensorObj M N) P).inv ≫
        ((pullTensor hπ M N).inv ▷ pullObj π P) ≫
        (α_ (pullObj π M) (pullObj π N) (pullObj π P)).hom ≫
        (pullObj π M ◁ (pullTensor hπ N P).hom) ≫
        (pullTensor hπ M (tensorObj N P)).hom := by
  apply BimHom.ext
  refine (rc_assoc_step (bc M (tensorObj N P)).E
    ((bc (pullObj (F := F) π M) (pullObj π (tensorObj N P))).E :
      Matrix (M.bim.ι × (tensorObj N P).bim.ι) _ ℂ)
    ((bc (pullObj (F := F) π M) (pullObj π N ⊗ pullObj π P)).E :
      Matrix (M.bim.ι × (pullObj (F := F) π N ⊗ pullObj π P).bim.ι) _ ℂ)
    (bc N P).E
    ((bc (pullObj (F := F) π N) (pullObj π P)).E : Matrix (N.bim.ι × P.bim.ι) _ ℂ)
    ((1 : Matrix (M.bim.ι × (N.bim.ι × P.bim.ι)) (M.bim.ι × (N.bim.ι × P.bim.ι)) ℂ).submatrix id
      (Equiv.prodAssoc M.bim.ι N.bim.ι P.bim.ι))
    ((bc (pullObj (F := F) π M) (pullObj π N)).E : Matrix (M.bim.ι × N.bim.ι) _ ℂ)
    ((bc (pullObj (F := F) π M ⊗ pullObj π N) (pullObj π P)).E :
      Matrix ((pullObj (F := F) π M ⊗ pullObj π N).bim.ι × P.bim.ι) _ ℂ)
    (bc M N).E
    ((bc (pullObj (F := F) π (tensorObj M N)) (pullObj π P)).E :
      Matrix ((tensorObj M N).bim.ι × P.bim.ι) _ ℂ)
    (bc (tensorObj M N) P).E
    (M.bim.balancing (tensorObj N P).bim F'.toSeparability)
    ((pullObj (F := F) π M).bim.balancing (pullObj π N ⊗ pullObj π P).bim F.toSeparability)
    ((pullObj (F := F) π M ⊗ pullObj π N).bim.balancing (pullObj π P).bim F.toSeparability)
    ((tensorObj M N).bim.balancing P.bim F'.toSeparability) _ _
    (bim_assoc_real_step (bc M N).E (bc (tensorObj M N) P).E (bc N P).E (bc M (tensorObj N P)).E)
    (bim_assoc_real_step (bc (pullObj (F := F) π M) (pullObj π N)).E
      (bc (pullObj (F := F) π M ⊗ pullObj π N) (pullObj π P)).E
      (bc (pullObj (F := F) π N) (pullObj π P)).E
      (bc (pullObj (F := F) π M) (pullObj π N ⊗ pullObj π P)).E)
    ((bc _ _).range.trans (pull_balancing π hπ M (tensorObj N P)))
    (bc M (tensorObj N P)).adj_balancing (bc _ _).range ?_ ?_ (bc _ _).range ?_
    ((bc _ _).range.trans (pull_balancing π hπ (tensorObj M N) P))
    (bc (tensorObj M N) P).balancing_E ?_).symm
  · rw [← pull_balancing (F := F) π hπ M (tensorObj N P)]
    exact RefBimodule.balancing_tensor_comm F.toSeparability (𝟙 (pullObj (F := F) π M))
      (pullTensor (F := F) hπ N P).hom
  · have h := (bc (pullObj (F := F) π N) (pullObj π P)).range.trans (pull_balancing π hπ N P)
    exact (congrArg (fun Q : Matrix (N.bim.ι × P.bim.ι) (N.bim.ι × P.bim.ι) ℂ => (bc N P).Eᴴ * Q)
      h).trans (bc N P).adj_balancing
  · rw [← pull_balancing (F := F) π hπ (tensorObj M N) P]
    exact RefBimodule.balancing_tensor_comm F.toSeparability (pullTensor (F := F) hπ M N).inv
      (𝟙 (pullObj (F := F) π P))
  · have h := (bc (pullObj (F := F) π M) (pullObj π N)).range.trans (pull_balancing π hπ M N)
    exact (congrArg (fun Q : Matrix (M.bim.ι × N.bim.ι) (M.bim.ι × N.bim.ι) ℂ => Q * (bc M N).E)
      h).trans (bc M N).balancing_E

end BimCat

end SymPlGH.Evaluation.Odd.Chains
