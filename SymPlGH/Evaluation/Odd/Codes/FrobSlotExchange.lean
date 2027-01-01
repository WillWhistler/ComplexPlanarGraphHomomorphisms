module

public import SymPlGH.Evaluation.Odd.Codes.FrobPermDiagrams

/-!
# The slot exchanges of the regular frame

Lemma 13.27 (the slot permutations act on the frame by unitary algebra automorphisms `α_g`: at each
type, `α_g` moving factor `i` to `g_s(i)` is a unitary algebra automorphism).

A slot permutation permutes the points of each code (`Coords.SlotPerm`). It moves the places of the frame word and keeps
their sorts (`Coords.slotPlaces`). Its slot exchange is the permutation diagram that carries the factor at each place to
the place of its image (`Coords.slotExch`), read as the literal permutation of the entries (`Coords.read_slotExch`).
The slot exchanges compose as the slot permutations (`Coords.slotExch_one`, `Coords.slotExch_mul`). Their adjoints are
the exchanges of the inverses (`Coords.adjoint_slotExch`). They keep the regular points (`Coords.slotExch_injProj`), the
slotwise product (`Coords.wordMul_slotExch`) and the unit (`Coords.wordUnit_slotExch`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Codes

open CategoryTheory MonoidalCategory Matrix SymPlGH.CopyPartition
open SymPlGH.Record.Direct (copyProduct unitColumn)
open SymPlGH.OrderedCoordinateMatrix (ofEquiv ofEquiv_apply)
open scoped Matrix Kronecker

section Words

variable {σ : Type} (X : σ → Type)

/-- **Two permutations by places compose to the permutation by the composite places.** -/
theorem permEquiv_trans (u v w : List σ) (π : Fin v.length ≃ Fin u.length) (h : ∀ i, u.get (π i) = v.get i)
    (π' : Fin w.length ≃ Fin v.length) (h' : ∀ i, v.get (π' i) = w.get i)
    (h'' : ∀ i, u.get ((π'.trans π) i) = w.get i) :
    (permEquiv X u v π h).trans (permEquiv X v w π' h') = permEquiv X u w (π'.trans π) h'' :=
  Equiv.ext fun x => entry_injective X w (funext fun i => by
    simp only [Equiv.trans_apply, entry_permEquiv])

/-- **A permutation by places keeps the regular points.** -/
theorem regular_permEquiv (u v : List σ) (π : Fin v.length ≃ Fin u.length) (h : ∀ i, u.get (π i) = v.get i)
    (x : wordOf X u) : Regular X v (permEquiv X u v π h x) ↔ Regular X u x := by
  have he : entry X v (permEquiv X u v π h x) = entry X u x ∘ π := funext (entry_permEquiv X u v π h x)
  rw [Regular, Regular, he]
  exact ⟨fun hi a b hab => by
      have := @hi (π.symm a) (π.symm b) (by simp only [Function.comp_apply, Equiv.apply_symm_apply]; exact hab)
      simpa using this,
    fun hi => hi.comp π.injective⟩

end Words

section Fibers

variable {σ : Type} {X : σ → Type}

/-- **The permutation of the points of each code** of a permutation of all the points that keeps their sorts. -/
def fiberPerm (φ : (Σ s, X s) ≃ Σ s, X s) (h : ∀ a, (φ a).1 = a.1) (s : σ) : Equiv.Perm (X s) :=
  (Equiv.sigmaSubtype s).symm.trans ((φ.subtypeEquiv fun a => by rw [h a]).trans (Equiv.sigmaSubtype s))

/-- **A permutation of the points keeping their sorts permutes the points of each code.** -/
theorem sigmaCongrRight_fiberPerm (φ : (Σ s, X s) ≃ Σ s, X s) (h : ∀ a, (φ a).1 = a.1) :
    Equiv.sigmaCongrRight (fiberPerm φ h) = φ :=
  Equiv.ext fun ⟨s, x⟩ => congrArg Subtype.val ((Equiv.sigmaSubtype s).symm_apply_apply
    ((φ.subtypeEquiv fun a => by rw [h a]) ((Equiv.sigmaSubtype s).symm x)))

end Fibers

namespace FrobCodeFamily

variable {σ : Type} [Fintype σ] [DecidableEq σ] {F : FrobCodeFamily σ} (C : F.Coords)

namespace Coords

/-- **A diagram read as a permutation of the points keeps the slotwise product**: multiplying and permuting is
permuting both factors and multiplying. -/
theorem wordMul_comp_of_read {w : List σ} (f : (⟨w⟩ : F.Diag) ⟶ ⟨w⟩) (e : wordOf C.X w ≃ wordOf C.X w)
    (hf : C.read w w f = ofEquiv e) : F.wordMul w ≫ f = (f ⊗ₘ f) ≫ F.wordMul w :=
  C.read_injective _ _ (by
    rw [C.read_comp, C.read_comp]
    show C.read w w f * C.read (w ++ w) w (F.wordMul w) =
      C.read (w ++ w) w (F.wordMul w) * C.read (w ++ w) (w ++ w) (f ⊗ₘ f)
    rw [C.read_kron, hf, read_wordMul, SymPlGH.OrderedCoordinateMatrix.ofEquiv_prod, submatrix_ofEquiv,
      SymPlGH.OrderedCoordinateMatrix.ofEquiv_mul, SymPlGH.OrderedCoordinateMatrix.mul_ofEquiv]
    ext y z
    simp only [submatrix_apply, id, Equiv.trans_apply, Equiv.apply_symm_apply, Equiv.prodCongr_apply, Prod.map,
      copyProduct, Equiv.eq_symm_apply])

/-- **A diagram read as a permutation of the points keeps the unit.** -/
theorem wordUnit_comp_of_read {w : List σ} (f : (⟨w⟩ : F.Diag) ⟶ ⟨w⟩) (e : wordOf C.X w ≃ wordOf C.X w)
    (hf : C.read w w f = ofEquiv e) : F.wordUnit w ≫ f = F.wordUnit w :=
  C.read_injective _ _ (by
    rw [C.read_comp, hf, read_wordUnit]
    exact (SymPlGH.OrderedCoordinateMatrix.ofEquiv_mul e _).trans rfl)

/-- **The slot permutations** (Lemma 13.27): a permutation of the points of each code. -/
abbrev SlotPerm : Type := (s : σ) → Equiv.Perm (C.X s)

/-- **The places of the frame word moved by a slot permutation**: the place of a point goes to the place of its
image. -/
def slotPlaces (g : C.SlotPerm) : Fin C.frameWord.length ≃ Fin C.frameWord.length :=
  C.framePos.symm.trans ((Equiv.sigmaCongrRight g).trans C.framePos)

/-- A slot permutation keeps the sorts of the places. -/
theorem frameWord_get_slotPlaces_symm (g : C.SlotPerm) (i : Fin C.frameWord.length) :
    C.frameWord.get ((C.slotPlaces g).symm i) = C.frameWord.get i := by
  simp only [slotPlaces, Equiv.symm_trans_apply, Equiv.symm_symm]
  rw [frameWord_get]
  show (C.framePos.symm i).1 = _
  rw [← frameWord_get C (C.framePos.symm i), Equiv.apply_symm_apply]

/-- The slot places of the identity are the identity. -/
theorem slotPlaces_one : C.slotPlaces 1 = Equiv.refl _ :=
  Equiv.ext fun i => by simp [slotPlaces]

/-- The slot places of a product are the composite. -/
theorem slotPlaces_mul (g h : C.SlotPerm) : C.slotPlaces (g * h) = (C.slotPlaces h).trans (C.slotPlaces g) :=
  Equiv.ext fun i => by simp [slotPlaces]

variable {C} in
/-- **The slot exchange of a slot permutation** (Lemma 13.27): the permutation diagram carrying the factor at each place
of the frame word to the place of its image. -/
def slotExch (C : F.Coords) (g : C.SlotPerm) : (⟨C.frameWord⟩ : F.Diag) ⟶ ⟨C.frameWord⟩ :=
  F.permDiag C.frameWord C.frameWord (C.slotPlaces g).symm (C.frameWord_get_slotPlaces_symm g)

/-- The points of the frame word moved by a slot permutation. -/
def slotEquiv (g : C.SlotPerm) : wordOf C.X C.frameWord ≃ wordOf C.X C.frameWord :=
  permEquiv C.X C.frameWord C.frameWord (C.slotPlaces g).symm (C.frameWord_get_slotPlaces_symm g)

/-- The reading of the slot exchange of `g` is the permutation matrix of the slot equivalence. -/
theorem read_slotExch (g : C.SlotPerm) :
    C.read C.frameWord C.frameWord (slotExch C g) = ofEquiv (C.slotEquiv g) :=
  C.read_permDiag _ _ _ _

/-- The slot equivalence of the identity is the identity. -/
theorem slotEquiv_one : C.slotEquiv 1 = Equiv.refl _ :=
  Equiv.ext fun x => entry_injective C.X C.frameWord (funext fun i => by
    rw [slotEquiv, entry_permEquiv, slotPlaces_one]
    rfl)

/-- The slot equivalence of a product is the composite. -/
theorem slotEquiv_mul (g h : C.SlotPerm) : C.slotEquiv (g * h) = (C.slotEquiv h).trans (C.slotEquiv g) :=
  Equiv.ext fun x => entry_injective C.X C.frameWord (funext fun i => by
    simp only [slotEquiv, Equiv.trans_apply, entry_permEquiv, slotPlaces_mul, Equiv.symm_trans_apply])

/-- **The slot exchange of the identity is the identity.** -/
theorem slotExch_one : slotExch C 1 = 𝟙 _ :=
  C.read_injective _ _ (by rw [read_slotExch, slotEquiv_one, SymPlGH.OrderedCoordinateMatrix.ofEquiv_refl, C.read_id])

/-- **The slot exchanges compose as the slot permutations**: the exchange of `g * h` is that of `h`, then that of
`g`. -/
theorem slotExch_mul (g h : C.SlotPerm) : slotExch C (g * h) = slotExch C h ≫ slotExch C g :=
  C.read_injective _ _ (by
    rw [read_slotExch, C.read_comp, read_slotExch, read_slotExch, slotEquiv_mul,
      SymPlGH.OrderedCoordinateMatrix.ofEquiv_trans])

/-- **The adjoint of a slot exchange is the exchange of the inverse.** -/
theorem adjoint_slotExch (g : C.SlotPerm) : (Diag.monoidalDagger F).adjoint (slotExch C g) = slotExch C g⁻¹ :=
  C.read_injective _ _ (by
    rw [C.read_adjoint, read_slotExch, read_slotExch, SymPlGH.OrderedCoordinateMatrix.ofEquiv_adj]
    congr 1)

/-- **The slot exchanges keep the regular points.** -/
theorem slotExch_injProj (g : C.SlotPerm) :
    slotExch C g ≫ F.injProj C.frameWord = F.injProj C.frameWord ≫ slotExch C g :=
  C.read_injective _ _ (by
    rw [C.read_comp, C.read_comp, read_slotExch, read_injProj]
    have hR : (dInd fun x => Regular C.X C.frameWord (C.slotEquiv g x)) = dInd (Regular C.X C.frameWord) :=
      dInd_congr fun x => regular_permEquiv C.X _ _ _ _ x
    have key := ofEquiv_symm_mul_dInd_mul (Regular C.X C.frameWord) (C.slotEquiv g)
    rw [hR] at key
    calc dInd (Regular C.X C.frameWord) * ofEquiv (C.slotEquiv g)
        = (ofEquiv (C.slotEquiv g) * ofEquiv (C.slotEquiv g).symm) * dInd (Regular C.X C.frameWord) *
            ofEquiv (C.slotEquiv g) := by
          rw [SymPlGH.OrderedCoordinateMatrix.ofEquiv_trans, Equiv.symm_trans_self,
            SymPlGH.OrderedCoordinateMatrix.ofEquiv_refl, Matrix.one_mul]
      _ = ofEquiv (C.slotEquiv g) *
            (ofEquiv (C.slotEquiv g).symm * dInd (Regular C.X C.frameWord) * ofEquiv (C.slotEquiv g)) := by
          simp only [Matrix.mul_assoc]
      _ = ofEquiv (C.slotEquiv g) * dInd (Regular C.X C.frameWord) := by rw [key])

/-- **The slot exchanges keep the slotwise product.** -/
theorem wordMul_slotExch (g : C.SlotPerm) :
    F.wordMul C.frameWord ≫ slotExch C g = (slotExch C g ⊗ₘ slotExch C g) ≫ F.wordMul C.frameWord :=
  C.wordMul_comp_of_read _ _ (C.read_slotExch g)

/-- **The slot exchanges keep the unit.** -/
theorem wordUnit_slotExch (g : C.SlotPerm) : F.wordUnit C.frameWord ≫ slotExch C g = F.wordUnit C.frameWord :=
  C.wordUnit_comp_of_read _ _ (C.read_slotExch g)

/-- **A slot permutation moving no place is the identity.** -/
theorem eq_one_of_slotPlaces {c : C.SlotPerm} (h : C.slotPlaces c = Equiv.refl _) : c = 1 := by
  have hs : Equiv.sigmaCongrRight c = Equiv.refl _ := Equiv.ext fun a => by
    have e := congrArg (· (C.framePos a)) h
    simp only [slotPlaces, Equiv.trans_apply, Equiv.symm_apply_apply, Equiv.refl_apply] at e
    exact C.framePos.injective e
  exact Equiv.Perm.sigmaCongrRightHom_injective (by rw [map_one]; exact hs)

/-- **The slot permutations act freely on the regular points** (Lemma 13.27): only the identity
fixes a regular point. -/
theorem eq_one_of_slotEquiv_eq {c : C.SlotPerm} {x : wordOf C.X C.frameWord} (hx : Regular C.X C.frameWord x)
    (h : C.slotEquiv c x = x) : c = 1 := by
  refine C.eq_one_of_slotPlaces (Equiv.ext fun i => ?_)
  have e : entry C.X C.frameWord x ((C.slotPlaces c).symm i) = entry C.X C.frameWord x i :=
    (entry_permEquiv C.X _ _ _ _ x i).symm.trans (congrArg (fun z => entry C.X C.frameWord z i) h)
  have hi := hx e
  rw [Equiv.refl_apply]
  calc C.slotPlaces c i = C.slotPlaces c ((C.slotPlaces c).symm i) := by rw [hi]
    _ = i := Equiv.apply_symm_apply _ _

/-- The entries of a regular point of the frame word are a bijection of its places with the points. -/
theorem bijective_entry {x : wordOf C.X C.frameWord} (hx : Regular C.X C.frameWord x) :
    Function.Bijective (entry C.X C.frameWord x) :=
  (Fintype.bijective_iff_injective_and_card _).mpr ⟨hx, by rw [Fintype.card_fin, List.length_ofFn]⟩

/-- **The slot permutations act transitively on the regular points** (Lemma 13.27): every regular point is the image of
any other. -/
theorem exists_slotEquiv_eq {x y : wordOf C.X C.frameWord} (hx : Regular C.X C.frameWord x)
    (hy : Regular C.X C.frameWord y) : ∃ c : C.SlotPerm, C.slotEquiv c x = y := by
  set ex := Equiv.ofBijective _ (C.bijective_entry hx)
  set ey := Equiv.ofBijective _ (C.bijective_entry hy)
  set φ : (Σ s, C.X s) ≃ Σ s, C.X s := C.framePos.trans ((ex.trans ey.symm).trans C.framePos.symm) with hφdef
  have hsort : ∀ i, (ex i).1 = C.frameWord.get i := fun i => entry_fst C.X _ x i
  have hsort' : ∀ i, (ey i).1 = C.frameWord.get i := fun i => entry_fst C.X _ y i
  have hφ : ∀ a, (φ a).1 = a.1 := fun a => by
    have h1 := hsort' (ey.symm (ex (C.framePos a)))
    rw [Equiv.apply_symm_apply, hsort, frameWord_get] at h1
    rw [hφdef, Equiv.trans_apply, Equiv.trans_apply, Equiv.trans_apply, h1, ← frameWord_get C
      (C.framePos.symm (ey.symm (ex (C.framePos a)))), Equiv.apply_symm_apply]
  refine ⟨fiberPerm φ hφ, entry_injective C.X C.frameWord (funext fun i => ?_)⟩
  have hp : C.slotPlaces (fiberPerm φ hφ) = ex.trans ey.symm := by
    rw [slotPlaces, sigmaCongrRight_fiberPerm, hφdef]
    ext j
    simp
  show entry C.X C.frameWord (permEquiv C.X _ _ _ _ x) i = _
  rw [entry_permEquiv, hp]
  simp only [Equiv.symm_trans_apply, Equiv.symm_symm]
  exact ex.apply_symm_apply (ey i) |>.trans rfl

end Coords

end FrobCodeFamily

end SymPlGH.Evaluation.Odd.Codes
