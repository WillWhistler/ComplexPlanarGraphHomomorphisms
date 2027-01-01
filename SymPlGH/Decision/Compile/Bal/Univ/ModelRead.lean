module

public import SymPlGH.Decision.Compile.Bal.Univ.SymData
public import SymPlGH.Decision.Compile.Bal.Univ.Family
public import SymPlGH.Decision.Compile.Bal.Univ.Notation

@[expose] public section

attribute [local simp] Function.swap

/-!
# The ordinary reading of the generated maps at one corner

Lemma 43.1, ordinary fibres and their sizes. The words of the model are compared
with the words in `D, D̄` (`Model.eU`); a generated map between words of the model becomes a map
of the generated words in `D, D̄` (`Model.gB`), then a map of the corner of a simple unit `o`
(`Pair.cnMap`), and is read as a matrix by an ordinary fibre of the corner (`Model.rd`). The
reading is linear (`Model.rdL`) and compatible with composition, tensor products, adjoints,
identities, the coherence maps, the cups and the swaps. Hence the flat ordinary value of every
diagram expression, with the given maps read in the same way, is the flat matrix of the reading of
its value in the model (`Model.ov_rd`).
-/

noncomputable section

set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Compile.Bal

open CategoryTheory MonoidalCategory SymPlGH.Decision.Spaces SymPlGH.Decision.Spaces.Words
open SymPlGH.Decision.Compile SymPlGH.Decision.Spaces.Sharp SymPlGH.Decision.Spaces.Fibres
open SymPlGH.Decision.Spaces.Pair Univ OrderedCoordinateMatrix
open scoped Matrix Kronecker

attribute [local instance] SymPlGH.karoubiLinear
attribute [local instance] SymPlGH.IdempotentCompletion.monoidal
attribute [local instance] SymPlGH.CompactOpening.karoubi_monoidal_preadditive
attribute [local instance] SymPlGH.CompactOpening.karoubi_monoidal_linear
attribute [local instance] Corner.monoidal

/-- The adjoint of an identification between equal objects is the reversed identification. -/
theorem adjoint_eqToHom {C : Type*} [Category C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
    (d : SymPlGH.MonoidalDagger C) {X Y : C} (h : X = Y) : d.adjoint (eqToHom h) = eqToHom h.symm := by
  subst h; exact d.adjoint_id _

section CnLin

variable {K : Type*} [Category K] [MonoidalCategory K] [Preadditive K] [Linear ℂ K]
  [MonoidalPreadditive K] [MonoidalLinear ℂ K] {dK : SymPlGH.MonoidalDagger K} {Dk : Bool → K}
  (Zk : CentralLetters Dk dK) {o : 𝟙_ K ⟶ 𝟙_ K} [Fact (UnitProj dK o)]

/-- The corner map is additive. -/
theorem cnMap_add {B B' : Word Bool} (g h : real Dk B ⟶ real Dk B') :
    cnMap (dK := dK) (o := o) (Zk := Zk) (g + h) = cnMap (dK := dK) (o := o) (Zk := Zk) g + cnMap (dK := dK) (o := o) (Zk := Zk) h := by
  apply Corner.hom_ext'
  change cnU dK Dk o (g + h) = cnU dK Dk o g + cnU dK Dk o h
  simp only [cnU, Preadditive.add_comp, Preadditive.comp_add]

/-- The corner map commutes with scalars. -/
theorem cnMap_smul {B B' : Word Bool} (c : ℂ) (g : real Dk B ⟶ real Dk B') :
    cnMap (dK := dK) (o := o) (Zk := Zk) (c • g) = c • cnMap (dK := dK) (o := o) (Zk := Zk) g := by
  apply Corner.hom_ext'
  change cnU dK Dk o (c • g) = c • cnU dK Dk o g
  simp only [cnU, Linear.smul_comp, Linear.comp_smul]

/-- The corner map sends associators to associators. -/
theorem cnMap_assoc' (B₁ B₂ B₃ : Word Bool) :
    cnMap (dK := dK) (o := o) (Zk := Zk) (B := .tensor (.tensor B₁ B₂) B₃) (B' := .tensor B₁ (.tensor B₂ B₃))
      (α_ (real Dk B₁) (real Dk B₂) (real Dk B₃)).hom =
      (α_ (real (cnL dK Dk o) B₁) (real (cnL dK Dk o) B₂) (real (cnL dK Dk o) B₃)).hom :=
  cnMap_assoc Zk B₁ B₂ B₃

/-- The corner map sends inverse associators to inverse associators. -/
theorem cnMap_assoc_inv' (B₁ B₂ B₃ : Word Bool) :
    cnMap (dK := dK) (o := o) (Zk := Zk) (B := .tensor B₁ (.tensor B₂ B₃)) (B' := .tensor (.tensor B₁ B₂) B₃)
      (α_ (real Dk B₁) (real Dk B₂) (real Dk B₃)).inv =
      (α_ (real (cnL dK Dk o) B₁) (real (cnL dK Dk o) B₂) (real (cnL dK Dk o) B₃)).inv :=
  cnMap_assoc_inv Zk B₁ B₂ B₃

/-- The corner map sends left unitors to left unitors. -/
theorem cnMap_leftUnitor' (B : Word Bool) :
    cnMap (dK := dK) (o := o) (Zk := Zk) (B := .tensor .empty B) (B' := B) (λ_ (real Dk B)).hom =
      (λ_ (real (cnL dK Dk o) B)).hom :=
  cnMap_leftUnitor Zk B

/-- The corner map sends inverse left unitors to inverse left unitors. -/
theorem cnMap_leftUnitor_inv' (B : Word Bool) :
    cnMap (dK := dK) (o := o) (Zk := Zk) (B := B) (B' := .tensor .empty B) (λ_ (real Dk B)).inv =
      (λ_ (real (cnL dK Dk o) B)).inv :=
  cnMap_leftUnitor_inv Zk B

/-- The corner map sends right unitors to right unitors. -/
theorem cnMap_rightUnitor' (B : Word Bool) :
    cnMap (dK := dK) (o := o) (Zk := Zk) (B := .tensor B .empty) (B' := B) (ρ_ (real Dk B)).hom =
      (ρ_ (real (cnL dK Dk o) B)).hom :=
  cnMap_rightUnitor Zk B

/-- The corner map sends inverse right unitors to inverse right unitors. -/
theorem cnMap_rightUnitor_inv' (B : Word Bool) :
    cnMap (dK := dK) (o := o) (Zk := Zk) (B := B) (B' := .tensor B .empty) (ρ_ (real Dk B)).inv =
      (ρ_ (real (cnL dK Dk o) B)).inv :=
  cnMap_rightUnitor_inv Zk B

/-- The corner map sends a state on a pair of letters to the cup of its range state. -/
theorem cnMap_state' {a b : Bool} (t : 𝟙_ K ⟶ Dk a ⊗ Dk b) :
    cnMap (dK := dK) (o := o) (Zk := Zk) (B := .empty) (B' := .tensor (.letter a) (.letter b)) t =
      ccup o (rngState dK t) :=
  cnMap_state Zk t

/-- The corner map sends the swap of two letters to the composite of the corner letters with the
    swap of the ranges. -/
theorem cnMap_hb' (a b : Bool) :
    cnMap (dK := dK) (o := o) (Zk := Zk) (B := .tensor (.letter a) (.letter b))
      (B' := .tensor (.letter b) (.letter a)) (Zk.hb a (Dk b)) =
      (cmpLetters o (rangeLetters dK Zk)).hb a (cnL dK Dk o b) :=
  cnMap_hb Zk a b

end CnLin

namespace Model

variable {s : Shape} {A : ℕ → FM} {M : Model s A} {Dt : M.WData}

open scoped Notation.W

set_option hygiene false in
local notation "DkB" => (fun b : Bool => W⟨.letter (Shape.sB hn b)⟩)

open scoped Notation.dG

variable (hn : s.nsym = 2)

/-- The comparison of a word of the model with its word in `D, D̄`. -/
def eU : (U : Word s.Sym) → (real DkB (wordB U) ≅ W⟨U⟩)
  | .empty => Iso.refl _
  | .letter a => eqToIso (by
      rw [wordB_letter hn]
      change W⟨.letter (Shape.sB hn (decide (a.val = 0)))⟩ = _
      rw [Shape.sB_decide])
  | .tensor X Y => eU X ⊗ᵢ eU Y

/-- The adjoint of the word identification is its inverse. -/
theorem eU_adjoint : ∀ U : Word s.Sym, (dG).adjoint (eU hn U).hom = (eU hn U).inv
  | .empty => (dG).adjoint_id _
  | .letter a => by
    simp only [eU, eqToIso.hom, eqToIso.inv]
    exact adjoint_eqToHom _ _
  | .tensor X Y => by
    change (dG).adjoint ((eU hn X).hom ⊗ₘ (eU hn Y).hom) = (eU hn X).inv ⊗ₘ (eU hn Y).inv
    rw [ComplexDagger.DaggerKaroubi.adjoint_tensor, eU_adjoint X, eU_adjoint Y]

/-- The adjoint of the inverse word identification is the identification. -/
theorem eU_adjoint_inv (U : Word s.Sym) : (dG).adjoint (eU hn U).inv = (eU hn U).hom := by
  rw [← eU_adjoint, (dG).adjoint_adjoint]

/-- The word identification of the first letter is the identity. -/
theorem eU_true_hom : (eU (M := M) (Dt := Dt) hn (.letter (Shape.sB hn true))).hom = 𝟙 _ :=
  rfl
/-- The inverse word identification of the first letter is the identity. -/
theorem eU_true_inv : (eU (M := M) (Dt := Dt) hn (.letter (Shape.sB hn true))).inv = 𝟙 _ :=
  rfl
/-- The word identification of the second letter is the identity. -/
theorem eU_false_hom : (eU (M := M) (Dt := Dt) hn (.letter (Shape.sB hn false))).hom = 𝟙 _ :=
  rfl
/-- The inverse word identification of the second letter is the identity. -/
theorem eU_false_inv : (eU (M := M) (Dt := Dt) hn (.letter (Shape.sB hn false))).inv = 𝟙 _ :=
  rfl

/-- **A map of words of the model as a map of words in `D, D̄`.** -/
def gB {U V : Word s.Sym} : (W⟨U⟩ ⟶ W⟨V⟩) →ₗ[ℂ] (real DkB (wordB U) ⟶ real DkB (wordB V)) :=
  (Linear.homCongr ℂ (eU hn U).symm (eU hn V).symm).toLinearMap

/-- The map `gB` is `g` conjugated by the identifications `eU`. -/
theorem gB_apply {U V : Word s.Sym} (g : W⟨U⟩ ⟶ W⟨V⟩) :
    gB hn g = (eU hn U).hom ≫ g ≫ (eU hn V).inv := by
  simp [gB, Linear.homCongr]

/-- Transferring generated maps to the corner preserves composition. -/
theorem gB_comp {U V W : Word s.Sym} (g : W⟨U⟩ ⟶ W⟨V⟩) (h : W⟨V⟩ ⟶ W⟨W⟩) :
    gB hn (g ≫ h) = gB hn g ≫ gB hn h := by
  simp [gB_apply]

/-- Transferring generated maps to the corner preserves identities. -/
theorem gB_id (U : Word s.Sym) : gB hn (𝟙 W⟨U⟩) = 𝟙 _ := by
  simp [gB_apply]

/-- Transferring generated maps to the corner preserves tensor products. -/
theorem gB_tensor {U V U' V' : Word s.Sym} (g : W⟨U⟩ ⟶ W⟨V⟩) (h : W⟨U'⟩ ⟶ W⟨V'⟩) :
    gB hn (U := .tensor U U') (V := .tensor V V') (g ⊗ₘ h) = gB hn g ⊗ₘ gB hn h := by
  rw [gB_apply, gB_apply, gB_apply]
  change ((eU hn U).hom ⊗ₘ (eU hn U').hom) ≫ (g ⊗ₘ h) ≫ ((eU hn V).inv ⊗ₘ (eU hn V').inv) = _
  rw [tensorHom_comp_tensorHom, tensorHom_comp_tensorHom]

/-- Transferring generated maps to the corner commutes with adjoints. -/
theorem gB_adjoint {U V : Word s.Sym} (g : W⟨U⟩ ⟶ W⟨V⟩) :
    gB hn ((dG).adjoint g) = (dG).adjoint (gB hn g) := by
  rw [gB_apply, gB_apply]
  simp only [(dG).adjoint_comp, eU_adjoint, eU_adjoint_inv, Category.assoc]

/-- Transferring generated maps to the corner sends associators to associators. -/
theorem gB_assoc (U V W : Word s.Sym) :
    gB hn (U := .tensor (.tensor U V) W) (V := .tensor U (.tensor V W)) (α_ W⟨U⟩ W⟨V⟩ W⟨W⟩).hom =
      (α_ (real DkB (wordB U)) (real DkB (wordB V)) (real DkB (wordB W))).hom := by
  rw [gB_apply]
  exact conj_associator (eU hn U) (eU hn V) (eU hn W)

/-- Transferring generated maps to the corner sends inverse associators to inverse associators. -/
theorem gB_assoc_inv (U V W : Word s.Sym) :
    gB hn (U := .tensor U (.tensor V W)) (V := .tensor (.tensor U V) W) (α_ W⟨U⟩ W⟨V⟩ W⟨W⟩).inv =
      (α_ (real DkB (wordB U)) (real DkB (wordB V)) (real DkB (wordB W))).inv := by
  rw [← (dG).adjoint_associator, gB_adjoint, gB_assoc]
  exact (dG).adjoint_associator _ _ _

/-- Transferring generated maps to the corner sends left unitors to left unitors. -/
theorem gB_leftUnitor (U : Word s.Sym) :
    gB hn (U := .tensor .empty U) (V := U) (λ_ W⟨U⟩).hom = (λ_ (real DkB (wordB U))).hom := by
  rw [gB_apply]
  exact conj_leftUnitor (eU hn U)

/-- Transferring generated maps to the corner sends inverse left unitors to inverse left unitors. -/
theorem gB_leftUnitor_inv (U : Word s.Sym) :
    gB hn (U := U) (V := .tensor .empty U) (λ_ W⟨U⟩).inv = (λ_ (real DkB (wordB U))).inv := by
  rw [← (dG).adjoint_leftUnitor, gB_adjoint, gB_leftUnitor]
  exact (dG).adjoint_leftUnitor _

/-- Transferring generated maps to the corner sends right unitors to right unitors. -/
theorem gB_rightUnitor (U : Word s.Sym) :
    gB hn (U := .tensor U .empty) (V := U) (ρ_ W⟨U⟩).hom = (ρ_ (real DkB (wordB U))).hom := by
  rw [gB_apply]
  exact conj_rightUnitor (eU hn U)

/-- Transferring generated maps to the corner sends inverse right unitors to inverse right unitors. -/
theorem gB_rightUnitor_inv (U : Word s.Sym) :
    gB hn (U := U) (V := .tensor U .empty) (ρ_ W⟨U⟩).inv = (ρ_ (real DkB (wordB U))).inv := by
  rw [← (dG).adjoint_rightUnitor, gB_adjoint, gB_rightUnitor]
  exact (dG).adjoint_rightUnitor _

/-! ### The reading at a corner -/

section Corner

variable (hD : Dt.Matches) (hS : M.SlotsRead) (hsym : s.SymChecks A) (hok : s.SymShapeOK)
variable {o : 𝟙_ (GenCat M.d Dt.gens) ⟶ 𝟙_ (GenCat M.d Dt.gens)} [Fact (UnitProj (dG) o)] {p : ℕ}
variable (φ : SymFibre (cmpLetters o (rangeLetters (dG) (genZ hD hS hsym hok)))
  (ccup o (rngState (dG) (Dk := fun b : Bool => W⟨.letter (Shape.sB hok.nsym b)⟩) (a := false) (b := true)
    (genR hD hS hok)))
  (ccup o (rngState (dG) (Dk := fun b : Bool => W⟨.letter (Shape.sB hok.nsym b)⟩) (a := true) (b := false)
    (genS hD hS hok))) p)

/-- The reading of a generated map of the model at the corner. -/
def rdM {U V : Word s.Sym} (g : W⟨U⟩ ⟶ W⟨V⟩) :
    Word.Mat (fun _ => symDim φ) (wordB U) (wordB V) :=
  wordRead φ (wordB U) (wordB V) (cnMap (dK := dG) (o := o) (Zk := genZ hD hS hsym hok) (gB hok.nsym g))

/-- **The flat reading of a generated map of the model at the corner.** -/
def rdL {U V : Word s.Sym} : (W⟨U⟩ ⟶ W⟨V⟩) →ₗ[ℂ] FM where
  toFun g := matFM (rdM hD hS hsym hok φ g)
  map_add' g h := by
    simp only [rdM, map_add, cnMap_add, matFM_add]
  map_smul' c g := by
    simp only [rdM, map_smul, cnMap_smul, matFM_smul, RingHom.id_apply]

/-- The reading `rdL` of a map is the flat matrix of its matrix `rdM`. -/
theorem rdL_apply {U V : Word s.Sym} (g : W⟨U⟩ ⟶ W⟨V⟩) :
    rdL hD hS hsym hok φ g = matFM (rdM hD hS hsym hok φ g) := rfl

/-- The ordinary reading of a composite is the product of the readings in reverse order. -/
theorem rdM_comp {U V W : Word s.Sym} (g : W⟨U⟩ ⟶ W⟨V⟩) (h : W⟨V⟩ ⟶ W⟨W⟩) :
    rdM hD hS hsym hok φ (g ≫ h) = rdM hD hS hsym hok φ h * rdM hD hS hsym hok φ g := by
  simp only [rdM, gB_comp, cnMap_comp, wordRead_comp]

/-- The ordinary reading of a tensor product is the Kronecker product of the readings. -/
theorem rdM_tensor {U V U' V' : Word s.Sym} (g : W⟨U⟩ ⟶ W⟨V⟩) (h : W⟨U'⟩ ⟶ W⟨V'⟩) :
    rdM hD hS hsym hok φ (U := .tensor U U') (V := .tensor V V') (g ⊗ₘ h) =
      rdM hD hS hsym hok φ g ⊗ₖ rdM hD hS hsym hok φ h := by
  simp only [rdM]
  rw [gB_tensor]
  erw [cnMap_tensor]
  exact wordRead_tensor φ _ _

/-- The ordinary reading of an adjoint is the adjoint of the reading. -/
theorem rdM_adjoint {U V : Word s.Sym} (g : W⟨U⟩ ⟶ W⟨V⟩) :
    rdM hD hS hsym hok φ ((dG).adjoint g) = (rdM hD hS hsym hok φ g)ᴴ := by
  simp only [rdM, gB_adjoint, cnMap_adjoint, wordRead_adjoint]

/-- The ordinary reading of an identity is the identity. -/
theorem rdM_id (U : Word s.Sym) : rdM hD hS hsym hok φ (𝟙 W⟨U⟩) = 1 := by
  simp only [rdM, gB_id, cnMap_id, wordRead_id]

set_option hygiene false in
local notation "nφ" => symDim φ

/-- The listed reading of an identity is the identity. -/
theorem rdL_id (U : Word s.Sym) :
    rdL hD hS hsym hok φ (𝟙 W⟨U⟩) = gid (sz nφ (wordB U)) := by
  rw [rdL_apply, rdM_id, matFM_one]; rfl

/-- The listed reading of a composite is the product of the readings. -/
theorem rdL_comp {U V W : Word s.Sym} (g : W⟨U⟩ ⟶ W⟨V⟩) (h : W⟨V⟩ ⟶ W⟨W⟩) :
    rdL hD hS hsym hok φ (g ≫ h) = gmul (sz nφ (wordB W)) (sz nφ (wordB V)) (sz nφ (wordB U))
      (rdL hD hS hsym hok φ h) (rdL hD hS hsym hok φ g) := by
  rw [rdL_apply, rdM_comp, matFM_mul]; rfl

/-- The listed reading of a tensor product is the Kronecker product of the readings. -/
theorem rdL_tensor {U V U' V' : Word s.Sym} (g : W⟨U⟩ ⟶ W⟨V⟩) (h : W⟨U'⟩ ⟶ W⟨V'⟩) :
    rdL hD hS hsym hok φ (U := .tensor U U') (V := .tensor V V') (g ⊗ₘ h) =
      gkron (sz nφ (wordB V)) (sz nφ (wordB U)) (sz nφ (wordB V')) (sz nφ (wordB U'))
        (rdL hD hS hsym hok φ g) (rdL hD hS hsym hok φ h) := by
  rw [rdL_apply, rdM_tensor]
  exact matFM_kron _ _

/-- The listed reading of an adjoint is the adjoint of the reading. -/
theorem rdL_adjoint {U V : Word s.Sym} (g : W⟨U⟩ ⟶ W⟨V⟩) :
    rdL hD hS hsym hok φ ((dG).adjoint g) =
      gadj star (sz nφ (wordB V)) (sz nφ (wordB U)) (rdL hD hS hsym hok φ g) := by
  rw [rdL_apply, rdM_adjoint, matFM_conjTranspose]; rfl

/-- The listed reading of an associator is the identity. -/
theorem rdL_assoc (U V W : Word s.Sym) :
    rdL hD hS hsym hok φ (α_ W⟨U⟩ W⟨V⟩ W⟨W⟩).hom =
      gid (sz nφ (wordB U) * (sz nφ (wordB V) * sz nφ (wordB W))) := by
  rw [rdL_apply]
  unfold rdM
  rw [gB_assoc]
  exact (congrArg matFM ((congrArg (wordRead φ _ _) (cnMap_assoc' (dK := dG) (o := o)
    (genZ hD hS hsym hok) (wordB U) (wordB V) (wordB W))).trans (wordRead_assoc φ _ _ _))).trans
    (matFM_assoc _ _ _)

/-- The listed reading of an inverse associator is the identity. -/
theorem rdL_assoc_inv (U V W : Word s.Sym) :
    rdL hD hS hsym hok φ (α_ W⟨U⟩ W⟨V⟩ W⟨W⟩).inv =
      gid (sz nφ (wordB U) * (sz nφ (wordB V) * sz nφ (wordB W))) := by
  rw [rdL_apply]
  unfold rdM
  rw [gB_assoc_inv]
  refine (congrArg matFM ((congrArg (wordRead φ _ _) ((cnMap_assoc_inv' (dK := dG) (o := o)
    (genZ hD hS hsym hok) (wordB U) (wordB V) (wordB W)).trans
      ((Corner.dagger (d := dG) (o := o)).adjoint_associator _ _ _).symm)).trans
    ((wordRead_adjoint φ _).trans (congrArg Matrix.conjTranspose (wordRead_assoc φ _ _ _))))).trans ?_
  rw [matFM_conjTranspose, matFM_assoc]
  simp only [wsize_tensor, Nat.mul_assoc]
  exact fadj_fid _

/-- The listed reading of a left unitor is the identity. -/
theorem rdL_leftUnitor (U : Word s.Sym) :
    rdL hD hS hsym hok φ (λ_ W⟨U⟩).hom = gid (sz nφ (wordB U)) := by
  rw [rdL_apply]
  unfold rdM
  rw [gB_leftUnitor]
  exact (congrArg matFM ((congrArg (wordRead φ _ _) (cnMap_leftUnitor' (dK := dG) (o := o)
    (genZ hD hS hsym hok) (wordB U))).trans (wordRead_leftUnitor φ _))).trans (matFM_unitL _)

/-- The listed reading of an inverse left unitor is the identity. -/
theorem rdL_leftUnitor_inv (U : Word s.Sym) :
    rdL hD hS hsym hok φ (λ_ W⟨U⟩).inv = gid (sz nφ (wordB U)) := by
  rw [rdL_apply]
  unfold rdM
  rw [gB_leftUnitor_inv]
  refine (congrArg matFM ((congrArg (wordRead φ _ _) ((cnMap_leftUnitor_inv' (dK := dG) (o := o)
    (genZ hD hS hsym hok) (wordB U)).trans
      ((Corner.dagger (d := dG) (o := o)).adjoint_leftUnitor _).symm)).trans
    ((wordRead_adjoint φ _).trans (congrArg Matrix.conjTranspose (wordRead_leftUnitor φ _))))).trans ?_
  rw [matFM_conjTranspose, matFM_unitL]
  simp only [wsize_tensor, wsize_empty, one_mul]
  exact fadj_fid _

/-- The listed reading of a right unitor is the identity. -/
theorem rdL_rightUnitor (U : Word s.Sym) :
    rdL hD hS hsym hok φ (ρ_ W⟨U⟩).hom = gid (sz nφ (wordB U)) := by
  rw [rdL_apply]
  unfold rdM
  rw [gB_rightUnitor]
  exact (congrArg matFM ((congrArg (wordRead φ _ _) (cnMap_rightUnitor' (dK := dG) (o := o)
    (genZ hD hS hsym hok) (wordB U))).trans (wordRead_rightUnitor φ _))).trans (matFM_unitR _)

/-- The listed reading of an inverse right unitor is the identity. -/
theorem rdL_rightUnitor_inv (U : Word s.Sym) :
    rdL hD hS hsym hok φ (ρ_ W⟨U⟩).inv = gid (sz nφ (wordB U)) := by
  rw [rdL_apply]
  unfold rdM
  rw [gB_rightUnitor_inv]
  refine (congrArg matFM ((congrArg (wordRead φ _ _) ((cnMap_rightUnitor_inv' (dK := dG) (o := o)
    (genZ hD hS hsym hok) (wordB U)).trans
      ((Corner.dagger (d := dG) (o := o)).adjoint_rightUnitor _).symm)).trans
    ((wordRead_adjoint φ _).trans (congrArg Matrix.conjTranspose (wordRead_rightUnitor φ _))))).trans ?_
  rw [matFM_conjTranspose, matFM_unitR]
  simp only [wsize_tensor, wsize_empty, mul_one]
  exact fadj_fid _

/-- The listed reading of the first cup is the generic cup. -/
theorem rdL_cupS :
    rdL hD hS hsym hok φ (U := .empty)
      (V := .tensor (.letter (Shape.sB hok.nsym true)) (.letter (Shape.sB hok.nsym false)))
      (genS hD hS hok) = gcup nφ := by
  rw [rdL_apply]
  unfold rdM
  have hg : (gB hok.nsym (U := .empty)
      (V := .tensor (.letter (Shape.sB hok.nsym true)) (.letter (Shape.sB hok.nsym false)))
      (genS hD hS hok) : 𝟙_ (GenCat M.d Dt.gens) ⟶ W⟨.letter (Shape.sB hok.nsym true)⟩ ⊗
        W⟨.letter (Shape.sB hok.nsym false)⟩) = genS hD hS hok := by
    rw [gB_apply]
    change 𝟙 _ ≫ genS hD hS hok ≫ ((eU hok.nsym (.letter (Shape.sB hok.nsym true))).inv ⊗ₘ
      (eU hok.nsym (.letter (Shape.sB hok.nsym false))).inv) = _
    rw [eU_true_inv, eU_false_inv]
    apply Subtype.ext
    change 𝟙 _ ≫ M.cupS hok.nsym ≫ (𝟙 _ ⊗ₘ 𝟙 _) = M.cupS hok.nsym
    simp
  exact (congrArg matFM ((congrArg (wordRead φ _ _) ((congrArg (cnMap (dK := dG) (o := o)
    (Zk := genZ hD hS hsym hok) (B := .empty) (B' := .tensor (.letter true) (.letter false))) hg).trans
      (cnMap_state' (genZ hD hS hsym hok) (genS hD hS hok)))).trans (wordRead_s φ))).trans
    (matFM_coev true)

/-- The listed reading of the second cup is the generic cup. -/
theorem rdL_cupR :
    rdL hD hS hsym hok φ (U := .empty)
      (V := .tensor (.letter (Shape.sB hok.nsym false)) (.letter (Shape.sB hok.nsym true)))
      (genR hD hS hok) = gcup nφ := by
  rw [rdL_apply]
  unfold rdM
  have hg : (gB hok.nsym (U := .empty)
      (V := .tensor (.letter (Shape.sB hok.nsym false)) (.letter (Shape.sB hok.nsym true)))
      (genR hD hS hok) : 𝟙_ (GenCat M.d Dt.gens) ⟶ W⟨.letter (Shape.sB hok.nsym false)⟩ ⊗
        W⟨.letter (Shape.sB hok.nsym true)⟩) = genR hD hS hok := by
    rw [gB_apply]
    change 𝟙 _ ≫ genR hD hS hok ≫ ((eU hok.nsym (.letter (Shape.sB hok.nsym false))).inv ⊗ₘ
      (eU hok.nsym (.letter (Shape.sB hok.nsym true))).inv) = _
    rw [eU_true_inv, eU_false_inv]
    apply Subtype.ext
    change 𝟙 _ ≫ M.cupR hok.nsym ≫ (𝟙 _ ⊗ₘ 𝟙 _) = M.cupR hok.nsym
    simp
  exact (congrArg matFM ((congrArg (wordRead φ _ _) ((congrArg (cnMap (dK := dG) (o := o)
    (Zk := genZ hD hS hsym hok) (B := .empty) (B' := .tensor (.letter false) (.letter true))) hg).trans
      (cnMap_state' (genZ hD hS hsym hok) (genR hD hS hok)))).trans (wordRead_r φ))).trans
    (matFM_coev false)

/-- The listed reading of the swap of the first letter with itself is the generic flip. -/
theorem rdL_swap_tt :
    rdL hD hS hsym hok φ (swG hD (Shape.sB hok.nsym true) (Shape.sB hok.nsym true)) = gflip nφ := by
  rw [rdL_apply]
  unfold rdM
  have hg : (gB hok.nsym (swG hD (Shape.sB hok.nsym true) (Shape.sB hok.nsym true)) :
      W⟨.letter (Shape.sB hok.nsym true)⟩ ⊗ W⟨.letter (Shape.sB hok.nsym true)⟩ ⟶
        W⟨.letter (Shape.sB hok.nsym true)⟩ ⊗ W⟨.letter (Shape.sB hok.nsym true)⟩) =
      (genZ hD hS hsym hok).hb true W⟨.letter (Shape.sB hok.nsym true)⟩ := by
    rw [gB_apply]
    change ((eU hok.nsym (.letter (Shape.sB hok.nsym true))).hom ⊗ₘ
      (eU hok.nsym (.letter (Shape.sB hok.nsym true))).hom) ≫ swG hD _ _ ≫
      ((eU hok.nsym (.letter (Shape.sB hok.nsym true))).inv ⊗ₘ
      (eU hok.nsym (.letter (Shape.sB hok.nsym true))).inv) = _
    simp only [eU_true_hom, eU_true_inv]
    apply Subtype.ext
    change (𝟙 _ ⊗ₘ 𝟙 _) ≫ Dt.P.swap _ _ ≫ (𝟙 _ ⊗ₘ 𝟙 _) = Dt.P.swap _ _
    simp
  exact (congrArg matFM ((congrArg (wordRead φ _ _) ((congrArg (cnMap (dK := dG) (o := o)
    (Zk := genZ hD hS hsym hok) (B := .tensor (.letter true) (.letter true))
    (B' := .tensor (.letter true) (.letter true))) hg).trans
      (cnMap_hb' (genZ hD hS hsym hok) true true))).trans (wordRead_hb φ true true))).trans (matFM_flip true true)

/-- The listed reading of the swap of the first and second letter is the generic flip. -/
theorem rdL_swap_tf :
    rdL hD hS hsym hok φ (swG hD (Shape.sB hok.nsym true) (Shape.sB hok.nsym false)) = gflip nφ := by
  rw [rdL_apply]
  unfold rdM
  have hg : (gB hok.nsym (swG hD (Shape.sB hok.nsym true) (Shape.sB hok.nsym false)) :
      W⟨.letter (Shape.sB hok.nsym true)⟩ ⊗ W⟨.letter (Shape.sB hok.nsym false)⟩ ⟶
        W⟨.letter (Shape.sB hok.nsym false)⟩ ⊗ W⟨.letter (Shape.sB hok.nsym true)⟩) =
      (genZ hD hS hsym hok).hb true W⟨.letter (Shape.sB hok.nsym false)⟩ := by
    rw [gB_apply]
    change ((eU hok.nsym (.letter (Shape.sB hok.nsym true))).hom ⊗ₘ
      (eU hok.nsym (.letter (Shape.sB hok.nsym false))).hom) ≫ swG hD _ _ ≫
      ((eU hok.nsym (.letter (Shape.sB hok.nsym false))).inv ⊗ₘ
      (eU hok.nsym (.letter (Shape.sB hok.nsym true))).inv) = _
    simp only [eU_false_hom, eU_false_inv, eU_true_hom, eU_true_inv]
    apply Subtype.ext
    change (𝟙 _ ⊗ₘ 𝟙 _) ≫ Dt.P.swap _ _ ≫ (𝟙 _ ⊗ₘ 𝟙 _) = Dt.P.swap _ _
    simp
  exact (congrArg matFM ((congrArg (wordRead φ _ _) ((congrArg (cnMap (dK := dG) (o := o)
    (Zk := genZ hD hS hsym hok) (B := .tensor (.letter true) (.letter false))
    (B' := .tensor (.letter false) (.letter true))) hg).trans
      (cnMap_hb' (genZ hD hS hsym hok) true false))).trans (wordRead_hb φ true false))).trans (matFM_flip true false)

/-- The listed reading of the swap of the second and first letter is the generic flip. -/
theorem rdL_swap_ft :
    rdL hD hS hsym hok φ (swG hD (Shape.sB hok.nsym false) (Shape.sB hok.nsym true)) = gflip nφ := by
  rw [rdL_apply]
  unfold rdM
  have hg : (gB hok.nsym (swG hD (Shape.sB hok.nsym false) (Shape.sB hok.nsym true)) :
      W⟨.letter (Shape.sB hok.nsym false)⟩ ⊗ W⟨.letter (Shape.sB hok.nsym true)⟩ ⟶
        W⟨.letter (Shape.sB hok.nsym true)⟩ ⊗ W⟨.letter (Shape.sB hok.nsym false)⟩) =
      (genZ hD hS hsym hok).hb false W⟨.letter (Shape.sB hok.nsym true)⟩ := by
    rw [gB_apply]
    change ((eU hok.nsym (.letter (Shape.sB hok.nsym false))).hom ⊗ₘ
      (eU hok.nsym (.letter (Shape.sB hok.nsym true))).hom) ≫ swG hD _ _ ≫
      ((eU hok.nsym (.letter (Shape.sB hok.nsym true))).inv ⊗ₘ
      (eU hok.nsym (.letter (Shape.sB hok.nsym false))).inv) = _
    simp only [eU_false_hom, eU_false_inv, eU_true_hom, eU_true_inv]
    apply Subtype.ext
    change (𝟙 _ ⊗ₘ 𝟙 _) ≫ Dt.P.swap _ _ ≫ (𝟙 _ ⊗ₘ 𝟙 _) = Dt.P.swap _ _
    simp
  exact (congrArg matFM ((congrArg (wordRead φ _ _) ((congrArg (cnMap (dK := dG) (o := o)
    (Zk := genZ hD hS hsym hok) (B := .tensor (.letter false) (.letter true))
    (B' := .tensor (.letter true) (.letter false))) hg).trans
      (cnMap_hb' (genZ hD hS hsym hok) false true))).trans (wordRead_hb φ false true))).trans (matFM_flip false true)

/-- The listed reading of the swap of the second letter with itself is the generic flip. -/
theorem rdL_swap_ff :
    rdL hD hS hsym hok φ (swG hD (Shape.sB hok.nsym false) (Shape.sB hok.nsym false)) = gflip nφ := by
  rw [rdL_apply]
  unfold rdM
  have hg : (gB hok.nsym (swG hD (Shape.sB hok.nsym false) (Shape.sB hok.nsym false)) :
      W⟨.letter (Shape.sB hok.nsym false)⟩ ⊗ W⟨.letter (Shape.sB hok.nsym false)⟩ ⟶
        W⟨.letter (Shape.sB hok.nsym false)⟩ ⊗ W⟨.letter (Shape.sB hok.nsym false)⟩) =
      (genZ hD hS hsym hok).hb false W⟨.letter (Shape.sB hok.nsym false)⟩ := by
    rw [gB_apply]
    change ((eU hok.nsym (.letter (Shape.sB hok.nsym false))).hom ⊗ₘ
      (eU hok.nsym (.letter (Shape.sB hok.nsym false))).hom) ≫ swG hD _ _ ≫
      ((eU hok.nsym (.letter (Shape.sB hok.nsym false))).inv ⊗ₘ
      (eU hok.nsym (.letter (Shape.sB hok.nsym false))).inv) = _
    simp only [eU_false_hom, eU_false_inv]
    apply Subtype.ext
    change (𝟙 _ ⊗ₘ 𝟙 _) ≫ Dt.P.swap _ _ ≫ (𝟙 _ ⊗ₘ 𝟙 _) = Dt.P.swap _ _
    simp
  exact (congrArg matFM ((congrArg (wordRead φ _ _) ((congrArg (cnMap (dK := dG) (o := o)
    (Zk := genZ hD hS hsym hok) (B := .tensor (.letter false) (.letter false))
    (B' := .tensor (.letter false) (.letter false))) hg).trans
      (cnMap_hb' (genZ hD hS hsym hok) false false))).trans (wordRead_hb φ false false))).trans (matFM_flip false false)

/-- The listed reading of every swap is the generic flip. -/
theorem rdL_swap (a b : Bool) :
    rdL hD hS hsym hok φ (swG hD (Shape.sB hok.nsym a) (Shape.sB hok.nsym b)) = gflip nφ := by
  cases a <;> cases b
  · exact rdL_swap_ff hD hS hsym hok φ
  · exact rdL_swap_ft hD hS hsym hok φ
  · exact rdL_swap_tf hD hS hsym hok φ
  · exact rdL_swap_tt hD hS hsym hok φ

/-! ### The flat ordinary values -/

include hD hS in
/-- The base map of every symmetric generator lies in the symmetric spaces. -/
theorem base_mem_s {k : ℕ} (hk : k < s.allSym.length) :
    M.base (s.gen k) ∈ Dt.sym.S (s.canonS (s.gen k).1) (s.canonS (s.gen k).2.1) :=
  gen_mem_genSpaces _ _ ((hD.gens _ _ _).2 ⟨s.gen k, Shape.gen_mem s hk, rfl, rfl, M.read_base hS hk⟩)

/-- **The given maps read at the corner.** -/
def Ttab (k : ℕ) : FM :=
  if h : k < s.allSym.length then
    rdL hD hS hsym hok φ (⟨M.base (s.gen k), base_mem_s hD hS h⟩ :
      W⟨s.canonS (s.gen k).1⟩ ⟶ W⟨s.canonS (s.gen k).2.1⟩)
  else 0

/-- Two symmetric maps with equal readings between equal words have equal listed readings. -/
theorem rdL_transport {U V U' V' : Word s.Sym} (hU : U = U') (hV : V = V')
    (f : real M.D U ⟶ real M.D V) (f' : real M.D U' ⟶ real M.D V') (hf : f ∈ Dt.sym.S U V)
    (hf' : f' ∈ Dt.sym.S U' V') (h : M.r.read f = M.r.read f') :
    rdL hD hS hsym hok φ (⟨f, hf⟩ : W⟨U⟩ ⟶ W⟨V⟩) = rdL hD hS hsym hok φ (⟨f', hf'⟩ : W⟨U'⟩ ⟶ W⟨V'⟩) := by
  subst hU hV
  obtain rfl := M.r.read_injective h
  rfl

/-- Every symmetric generator index past the listed generators is the index of a swap. -/
theorem exists_swap_index {k : ℕ} (hk : k < s.allSym.length) (h2 : s.symGens.length ≤ k) :
    ∃ a b : Bool, k = s.symGens.length + 2 * (Shape.sB hok.nsym a).val + (Shape.sB hok.nsym b).val := by
  have hn := hok.nsym
  have hl : s.allSym.length = s.symGens.length + 4 := by
    simp [Shape.allSym, Shape.swapGens, hn]
  obtain ⟨j, rfl⟩ : ∃ j, k = s.symGens.length + j := ⟨k - s.symGens.length, by omega⟩
  have hj : j < 4 := by omega
  interval_cases j
  exacts [⟨true, true, rfl⟩, ⟨true, false, rfl⟩, ⟨false, true, rfl⟩, ⟨false, false, rfl⟩]

/-- The ordinary table at a generator is the listed reading of its base map. -/
theorem otab_gen {k : ℕ} (hk : k < s.allSym.length) :
    otab nφ s.ugens (Ttab hD hS hsym hok φ) k =
      rdL hD hS hsym hok φ (⟨M.base (s.gen k), base_mem_s hD hS hk⟩ :
        W⟨s.canonS (s.gen k).1⟩ ⟶ W⟨s.canonS (s.gen k).2.1⟩) := by
  have hn := hok.nsym
  have hkind : gkind s.ugens k = s.ukind k := by rw [gkind, ugens_getD s hk]
  rw [otab, hkind]
  by_cases h0 : k = 0
  · subst h0
    rw [rdL_transport hD hS hsym hok φ (canonS_cups hok).1 (canonS_cups hok).2.1 _ (M.cupS hok.nsym) _
      (gen_mem_genSpaces _ _ (cupS_mem hD hS hok)) ((M.read_base hS hk).trans (read_cupS hS hok).symm)]
    exact (rdL_cupS hD hS hsym hok φ).symm
  by_cases h1 : k = 1
  · subst h1
    rw [rdL_transport hD hS hsym hok φ (canonS_cups hok).2.2.1 (canonS_cups hok).2.2.2 _ (M.cupR hok.nsym) _
      (gen_mem_genSpaces _ _ (cupR_mem hD hS hok)) ((M.read_base hS hk).trans (read_cupR hS hok).symm)]
    exact (rdL_cupR hD hS hsym hok φ).symm
  by_cases h2 : s.symGens.length ≤ k
  · have hu : s.ukind k = 5 := by simp [Shape.ukind, h0, h1, h2]
    rw [hu]
    obtain ⟨a, b, rfl⟩ := exists_swap_index hok hk h2
    obtain ⟨-, hg⟩ := Shape.allSym_swap hn (Shape.sB hn a) (Shape.sB hn b)
    have hU : s.canonS (s.gen (s.symGens.length + 2 * (Shape.sB hn a).val + (Shape.sB hn b).val)).1 =
        .tensor (.letter (Shape.sB hn a)) (.letter (Shape.sB hn b)) := by
      rw [hg]; exact canonS_pair _ _
    have hV : s.canonS (s.gen (s.symGens.length + 2 * (Shape.sB hn a).val + (Shape.sB hn b).val)).2.1 =
        .tensor (.letter (Shape.sB hn b)) (.letter (Shape.sB hn a)) := by
      rw [hg]; exact canonS_pair _ _
    have hr : M.r.read (M.base (s.gen (s.symGens.length + 2 * (Shape.sB hn a).val + (Shape.sB hn b).val))) =
        M.r.read (Dt.P.swap (Shape.sB hn a) (Shape.sB hn b)) := by
      rw [M.read_base hS hk, hD.swap, hg]
    rw [rdL_transport hD hS hsym hok φ hU hV _ (Dt.P.swap (Shape.sB hn a) (Shape.sB hn b)) _
      (swap_mem_sym hD _ _) hr]
    exact (rdL_swap hD hS hsym hok φ a b).symm
  · have hu : s.ukind k = 0 := by simp [Shape.ukind, h0, h1, h2]
    rw [hu]
    change Ttab hD hS hsym hok φ k = _
    simp only [Ttab, hk, ↓reduceDIte]

/-- Every term that evaluates in the model to a symmetric map is read by the generator values of
    the universal generators. -/
theorem ov_rd : ∀ (u : UTm) (x : Σ U V : Word s.Sym, real M.D U ⟶ real M.D V), M.tv u = some x →
    ∃ hx : x.2.2 ∈ Dt.sym.S x.1 x.2.1,
      ov nφ s.ugens (otab nφ s.ugens (Ttab hD hS hsym hok φ)) u =
        some (wordB x.1, wordB x.2.1, rdL hD hS hsym hok φ (⟨x.2.2, hx⟩ : W⟨x.1⟩ ⟶ W⟨x.2.1⟩))
  | .id W, x, h => by
    simp only [tv, Option.some.injEq] at h
    subst h
    refine ⟨Dt.sym.id_mem _, ?_⟩
    simp only [ov, ovG]
    rw [wB_wS hok.nsym W]
    exact congrArg some (Prod.ext rfl (Prod.ext rfl (rdL_id hD hS hsym hok φ (s.wS W)).symm))
  | .comp f g, ⟨U, W, F⟩, h => by
    obtain ⟨V, φ', ψ, hf, hg, rfl⟩ := tv_comp_inv h
    obtain ⟨hφ, eφ⟩ := ov_rd f _ hf
    obtain ⟨hψ, eψ⟩ := ov_rd g _ hg
    refine ⟨Dt.sym.comp_mem hφ hψ, ?_⟩
    simp only [ov] at eφ eψ ⊢
    simp only [ovG, eφ, eψ, ↓reduceIte]
    exact congrArg some (Prod.ext rfl (Prod.ext rfl (rdL_comp hD hS hsym hok φ
      (⟨φ', hφ⟩ : W⟨U⟩ ⟶ W⟨V⟩) (⟨ψ, hψ⟩ : W⟨V⟩ ⟶ W⟨W⟩)).symm))
  | .tensor f g, ⟨X, Y, F⟩, h => by
    obtain ⟨U, V, U', V', φ', ψ, hf, hg, hs⟩ := tv_tensor_inv h
    cases hs
    obtain ⟨hφ, eφ⟩ := ov_rd f _ hf
    obtain ⟨hψ, eψ⟩ := ov_rd g _ hg
    refine ⟨Dt.sym.tensor_mem hφ hψ, ?_⟩
    simp only [ov] at eφ eψ ⊢
    simp only [ovG, eφ, eψ]
    exact congrArg some (Prod.ext rfl (Prod.ext rfl (rdL_tensor hD hS hsym hok φ
      (⟨φ', hφ⟩ : W⟨U⟩ ⟶ W⟨V⟩) (⟨ψ, hψ⟩ : W⟨U'⟩ ⟶ W⟨V'⟩)).symm))
  | .adj f, ⟨X, Y, F⟩, h => by
    obtain ⟨φ', hf, rfl⟩ := tv_adj_inv h
    obtain ⟨hφ, eφ⟩ := ov_rd f _ hf
    refine ⟨Dt.sym.adjoint_mem hφ, ?_⟩
    simp only [ov] at eφ ⊢
    simp only [ovG, eφ, Option.map_some]
    exact congrArg some (Prod.ext rfl (Prod.ext rfl (rdL_adjoint hD hS hsym hok φ
      (⟨φ', hφ⟩ : W⟨Y⟩ ⟶ W⟨X⟩)).symm))
  | .assoc U V W, x, h => by
    simp only [tv, Option.some.injEq] at h
    subst h
    refine ⟨Dt.sym.assoc_mem _ _ _, ?_⟩
    simp only [ov, ovG]
    rw [wB_wS hok.nsym U, wB_wS hok.nsym V, wB_wS hok.nsym W]
    exact congrArg some (Prod.ext rfl (Prod.ext rfl (rdL_assoc hD hS hsym hok φ _ _ _).symm))
  | .assocI U V W, x, h => by
    simp only [tv, Option.some.injEq] at h
    subst h
    refine ⟨Dt.sym.assoc_inv_mem _ _ _, ?_⟩
    simp only [ov, ovG]
    rw [wB_wS hok.nsym U, wB_wS hok.nsym V, wB_wS hok.nsym W]
    exact congrArg some (Prod.ext rfl (Prod.ext rfl (rdL_assoc_inv hD hS hsym hok φ _ _ _).symm))
  | .lu U, x, h => by
    simp only [tv, Option.some.injEq] at h
    subst h
    refine ⟨Dt.sym.leftUnitor_mem _, ?_⟩
    simp only [ov, ovG]
    rw [wB_wS hok.nsym U]
    exact congrArg some (Prod.ext rfl (Prod.ext rfl (rdL_leftUnitor hD hS hsym hok φ _).symm))
  | .luI U, x, h => by
    simp only [tv, Option.some.injEq] at h
    subst h
    refine ⟨Dt.sym.leftUnitor_inv_mem _, ?_⟩
    simp only [ov, ovG]
    rw [wB_wS hok.nsym U]
    exact congrArg some (Prod.ext rfl (Prod.ext rfl (rdL_leftUnitor_inv hD hS hsym hok φ _).symm))
  | .ru U, x, h => by
    simp only [tv, Option.some.injEq] at h
    subst h
    refine ⟨Dt.sym.rightUnitor_mem _, ?_⟩
    simp only [ov, ovG]
    rw [wB_wS hok.nsym U]
    exact congrArg some (Prod.ext rfl (Prod.ext rfl (rdL_rightUnitor hD hS hsym hok φ _).symm))
  | .ruI U, x, h => by
    simp only [tv, Option.some.injEq] at h
    subst h
    refine ⟨Dt.sym.rightUnitor_inv_mem _, ?_⟩
    simp only [ov, ovG]
    rw [wB_wS hok.nsym U]
    exact congrArg some (Prod.ext rfl (Prod.ext rfl (rdL_rightUnitor_inv hD hS hsym hok φ _).symm))
  | .gen k, x, h => by
    by_cases hk : k < s.allSym.length
    · rw [M.tv_gen hk, Option.some.injEq] at h
      subst h
      refine ⟨base_mem_s hD hS hk, ?_⟩
      simp only [ov, ovG]
      have hk' : k < s.ugens.length := by rw [ugens_length]; exact hk
      simp only [hk', ↓reduceIte]
      rw [gsrc_ugens hok.nsym hk, gtgt_ugens hok.nsym hk, otab_gen hD hS hsym hok φ hk]
    · simp [tv, hk] at h

end Corner


end Model


end SymPlGH.Decision.Compile.Bal
