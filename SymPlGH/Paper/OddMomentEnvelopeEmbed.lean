module

public import SymPlGH.Paper.OddMomentEnvelope
public import SymPlGH.Core.MonoidalFunctorPairing

/-!
# The strings as one-term direct sums

A word of the alphabet is the direct sum with one summand (`Env.single`); a generated map between words is the
matrix with one block. This is a monoidal functor from the family of maps between strings to the direct sums
(`Env.singleFunctor`, with the unitary comparisons `Env.singleμ`), so the cups of a wire dual to itself are cups of
its direct sum (`Env.singlePairing`).
-/

@[expose] public section

noncomputable section

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.OddMoment

open CategoryTheory MonoidalCategory
open scoped Matrix Kronecker
open OrderedCoordinateMatrix SymPlGH.Decision.Spaces SymPlGH.Decision.Spaces.Word

variable {L : Type} {F : Alphabet L}

namespace Env

/-- A word as the direct sum with one summand. -/
abbrev single (X : Obj F) : Env F := ⟨Unit, fun _ => X.word⟩

/-- A generated matrix as the matrix with one block. -/
def singleMat {X Y : Obj F} (m : Mat F.dim X.word Y.word) : Matrix (single Y).Idx (single X).Idx ℂ :=
  fun y x => m y.2 x.2

theorem singleMat_mem {X Y : Obj F} {m : Mat F.dim X.word Y.word} (h : m ∈ F.homSpan X.word Y.word) :
    singleMat m ∈ homE F (single X) (single Y) := fun _ _ => h

theorem singleMat_one (X : Obj F) : singleMat (1 : Mat F.dim X.word X.word) = 1 := by
  ext ⟨⟨⟩, a⟩ ⟨⟨⟩, b⟩
  show (1 : Mat F.dim X.word X.word) a b = (1 : Matrix (single X).Idx (single X).Idx ℂ) ⟨(), a⟩ ⟨(), b⟩
  simp only [Matrix.one_apply]
  exact if_congr (by simp) rfl rfl

theorem one_single (X : Obj F) (a b : Index F.dim X.word) :
    (1 : Matrix (single X).Idx (single X).Idx ℂ) ⟨(), a⟩ ⟨(), b⟩ = (1 : Mat F.dim X.word X.word) a b :=
  (congrFun (congrFun (singleMat_one X) ⟨(), a⟩) ⟨(), b⟩).symm

theorem singleMat_mul {X Y Z : Obj F} (m : Mat F.dim X.word Y.word) (n : Mat F.dim Y.word Z.word) :
    singleMat (n * m) = singleMat n * singleMat m := by
  ext ⟨⟨⟩, a⟩ ⟨⟨⟩, b⟩
  simp only [singleMat, Matrix.mul_apply]
  rw [Fintype.sum_sigma]
  simp

/-- The one-block map of a generated map. -/
def singleMap {X Y : Obj F} (f : X ⟶ Y) : single X ⟶ single Y := ⟨singleMat (Obj.read f), singleMat_mem f.2⟩

variable (F) in
/-- **The strings as one-term direct sums.** -/
def singleFunctor : Obj F ⥤ Env F where
  obj := single
  map := singleMap
  map_id X := read_injective (singleMat_one X)
  map_comp f g := read_injective (singleMat_mul (Obj.read f) (Obj.read g))

/-- The coordinates of a product of two one-term sums. -/
def μE (X Y : Obj F) : (tensorObj (single X) (single Y)).Idx ≃ (single (X ⊗ Y)).Idx where
  toFun x := ⟨(), x.2⟩
  invFun y := ⟨((), ()), y.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem μE_mem (X Y : Obj F) : ofEquiv (μE X Y) ∈ homE F (single X ⊗ single Y) (single (X ⊗ Y)) :=
  ofEquiv_mem _ (fun _ => ()) (fun _ => (Equiv.refl (Index F.dim (X ⊗ Y).word))) (fun _ _ => rfl)
    (fun _ => by
      show ofEquiv (Equiv.refl (Index F.dim (X ⊗ Y).word)) ∈ F.homSpan (X ⊗ Y).word (X ⊗ Y).word
      rw [ofEquiv_refl]; exact F.one_mem _)

/-- **The comparison of products**, unitary by construction. -/
def singleμ (X Y : Obj F) : single X ⊗ single Y ≅ single (X ⊗ Y) := isoOfEquiv _ (μE_mem X Y)

theorem singleμ_inv (X Y : Obj F) : (singleμ X Y).inv = (monoidalDagger F).adjoint (singleμ X Y).hom := rfl

/-- The coordinates of a one-term sum carried by a permutation. -/
def sE {X Y : Obj F} (e : Index F.dim X.word ≃ Index F.dim Y.word) : (single X).Idx ≃ (single Y).Idx where
  toFun x := ⟨(), e x.2⟩
  invFun y := ⟨(), e.symm y.2⟩
  left_inv x := by rcases x with ⟨⟨⟩, a⟩; simp
  right_inv y := by rcases y with ⟨⟨⟩, a⟩; simp

theorem singleMat_ofEquiv {X Y : Obj F} (e : Index F.dim X.word ≃ Index F.dim Y.word) :
    singleMat (ofEquiv e) = ofEquiv (sE e) := by
  ext ⟨⟨⟩, a⟩ ⟨⟨⟩, b⟩
  show ofEquiv e a b = ofEquiv (sE e) ⟨(), a⟩ ⟨(), b⟩
  rw [ofEquiv_apply, ofEquiv_apply]
  exact if_congr (by simp [sE]) rfl rfl

instance singleMonoidal : (singleFunctor F).Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := Iso.refl _
      μIso := singleμ
      μIso_hom_natural_left := fun {X Y} f X' => by
        apply read_injective
        change ofEquiv (μE Y X') * kron (singleMat (Obj.read f)) 1 =
          singleMat (Obj.read f ⊗ₖ (1 : Mat F.dim X'.word X'.word)) * ofEquiv (μE X X')
        rw [ofEquiv_mul, mul_ofEquiv]
        ext ⟨⟨⟩, a, a'⟩ ⟨⟨⟨⟩, ⟨⟩⟩, b, b'⟩
        show Obj.read f a b * (1 : Matrix (single X').Idx (single X').Idx ℂ) ⟨(), a'⟩ ⟨(), b'⟩ =
          Obj.read f a b * (1 : Mat F.dim X'.word X'.word) a' b'
        rw [one_single]
      μIso_hom_natural_right := fun {X Y} X' f => by
        apply read_injective
        change ofEquiv (μE X' Y) * kron 1 (singleMat (Obj.read f)) =
          singleMat ((1 : Mat F.dim X'.word X'.word) ⊗ₖ Obj.read f) * ofEquiv (μE X' X)
        rw [ofEquiv_mul, mul_ofEquiv]
        ext ⟨⟨⟩, a, a'⟩ ⟨⟨⟨⟩, ⟨⟩⟩, b, b'⟩
        show (1 : Matrix (single X').Idx (single X').Idx ℂ) ⟨(), a⟩ ⟨(), b⟩ * Obj.read f a' b' =
          (1 : Mat F.dim X'.word X'.word) a b * Obj.read f a' b'
        rw [one_single]
      associativity := fun X Y Z => by
        apply read_injective
        change singleMat (ofEquiv (Equiv.prodAssoc _ _ _)) * ofEquiv (μE (X ⊗ Y) Z) *
            kron (ofEquiv (μE X Y)) (1 : Matrix (single Z).Idx (single Z).Idx ℂ) =
          ofEquiv (μE X (Y ⊗ Z)) * kron (1 : Matrix (single X).Idx (single X).Idx ℂ) (ofEquiv (μE Y Z)) *
            ofEquiv (assocE _ _ _)
        erw [singleMat_ofEquiv]
        rw [one_eq_ofEquiv, one_eq_ofEquiv, kron_ofEquiv, kron_ofEquiv, ofEquiv_trans,
          ofEquiv_trans, ofEquiv_trans, ofEquiv_trans]
        exact congrArg ofEquiv (Equiv.ext fun _ => rfl)
      left_unitality := fun X => by
        apply read_injective
        change ofEquiv (leftE (single X)) = singleMat (ofEquiv (Equiv.uniqueProd _ Unit)) *
          ofEquiv (μE (𝟙_ (Obj F)) X) * kron (1 : Matrix (single (𝟙_ (Obj F))).Idx (single (𝟙_ (Obj F))).Idx ℂ)
            (1 : Matrix (single X).Idx (single X).Idx ℂ)
        erw [singleMat_ofEquiv]
        rw [one_eq_ofEquiv, one_eq_ofEquiv, kron_ofEquiv, ofEquiv_trans]
        erw [ofEquiv_trans]
        exact congrArg ofEquiv (Equiv.ext fun _ => rfl)
      right_unitality := fun X => by
        apply read_injective
        change ofEquiv (rightE (single X)) = singleMat (ofEquiv (Equiv.prodUnique _ Unit)) *
          ofEquiv (μE X (𝟙_ (Obj F))) * kron (1 : Matrix (single X).Idx (single X).Idx ℂ)
            (1 : Matrix (single (𝟙_ (Obj F))).Idx (single (𝟙_ (Obj F))).Idx ℂ)
        erw [singleMat_ofEquiv]
        rw [one_eq_ofEquiv, one_eq_ofEquiv, kron_ofEquiv, ofEquiv_trans]
        erw [ofEquiv_trans]
        exact congrArg ofEquiv (Equiv.ext fun _ => rfl) }

/-- **The cups of a wire dual to itself are cups of its one-term sum.** -/
@[instance_reducible]
def singlePairing (X Y : Obj F) [ExactPairing X Y] : ExactPairing (single X) (single Y) :=
  monoidalImagePairing (singleFunctor F) X Y

end Env

end SymPlGH.Paper.OddMoment
