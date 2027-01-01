module

public import SymPlGH.Paper.Section15PiecesT2_1572Core

/-!
# Lemma 15.75 (T2e): signed coordinates at a cut, and the coordinates carried by a transport

A frame of matrices (`MatFrame`): objects with coordinate spaces and the products of objects and of matrices; a
calculus at a cut on it (`CutCalc`): the maps of the calculus (a subspace of matrices between any two objects), the
identities (the cuts of the identity) and the crossings.

* `CutSignedCoords`: **signed coordinates** of a calculus at a cut (Theorem 13.32): super spaces `S_X` with
  parities and splittings coherent with the associativity and the unit of the product, and a linear reading `ω`
  of the maps as matrices of the super spaces, faithful on the maps, even,
  respecting composition, identities, adjoints and products (the Kronecker product, through a fixed splitting of
  `S_{X ⊗ Y}`), and reading the crossings as the signed exchanges.
* `CalcReading`: a reading of one calculus in another, respecting composition, identities, adjoints, products and
  crossings (at the printed family, the transport along the dual string; Lemma 15.75 (T2b), (T2c)).
* `CutSignedCoords.carried`, `carried_omega`: **the coordinates carried by a transport are signed coordinates**
  (Lemma 15.75 (T2e), first assertion): `ω ∘ τ` at the cut reached.

Paper: Lemma 15.75 (T2e); the proof, *the carried coordinates*; Theorem 13.32.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section15Steps

universe u

open Matrix
open scoped Kronecker BigOperators

/-- **The frame of a calculus of matrices**: objects `X` with coordinate spaces `L X`, the product `X ⊗ Y` of objects
and the product of matrices between them (at the printed family: the lifts `𝒩 ⊗ X̲` and their products over `𝒩`). -/
structure MatFrame where
  Obj : Type u
  L : Obj → Type
  [fin : ∀ X, Fintype (L X)]
  [dec : ∀ X, DecidableEq (L X)]
  prod : Obj → Obj → Obj
  prodMap : ∀ {X X' Y Y' : Obj}, Matrix (L X') (L X) ℂ → Matrix (L Y') (L Y) ℂ →
    Matrix (L (prod X' Y')) (L (prod X Y)) ℂ

attribute [instance] MatFrame.fin MatFrame.dec

/-- **A calculus of matrices on a frame, at a cut**: the maps of the calculus from `X` to `X′` (a subspace of the
matrices), the identity `1_X` of the calculus (the cut of the identity), the crossings `c_{X,Y}`, and the trace of the
cut (at the printed family `tr L_e`, the lift at `e` being `e𝒩 ⊗ S_X`). -/
structure CutCalc (F : MatFrame.{u}) where
  maps : ∀ X X' : F.Obj, Submodule ℂ (Matrix (F.L X') (F.L X) ℂ)
  idm : ∀ X, Matrix (F.L X) (F.L X) ℂ
  cross : ∀ X Y : F.Obj, Matrix (F.L (F.prod Y X)) (F.L (F.prod X Y)) ℂ
  cutTrace : ℂ

/-- The signed exchange of two super spaces: `s ⊗ s′ ↦ (-1)^{|s||s′|} s′ ⊗ s`. -/
def superSwap {a b : Type} [Fintype a] [Fintype b] [DecidableEq a] [DecidableEq b] (pa : a → ZMod 2)
    (pb : b → ZMod 2) : Matrix (b × a) (a × b) ℂ :=
  Matrix.of fun p r => if p.2 = r.1 ∧ p.1 = r.2 then (-1 : ℂ) ^ (pa r.1 * pb r.2).val else 0

/-- The parity operator of a super space: `(-1)^{|s|}` on the diagonal. -/
def parityOpS {a : Type} [Fintype a] [DecidableEq a] (pa : a → ZMod 2) : Matrix a a ℂ :=
  Matrix.diagonal fun s => (-1 : ℂ) ^ (pa s).val

/-- **Signed coordinates** of a calculus at a cut (Theorem 13.32): super spaces `S_X` with a parity, a
splitting `S_{X ⊗ Y} ≃ S_X × S_Y` adding the parities and coherent with the associativity and the unit of the
product (where the objects `(X ⊗ Y) ⊗ Z` and `X ⊗ (Y ⊗ Z)`, or `I ⊗ X`, `X ⊗ I` and `X`, agree, the two splittings
agree), and a linear reading `ω` of the matrices as matrices of the
super spaces which on the maps of the calculus is faithful and even, and respects composition, the identities, the
adjoints and the products (the Kronecker product through the splittings), reads the crossings as the signed
exchanges, and reads the closures as the traces: `tr f = tr(cut) · tr ω(f)` (the closures are traces; the lift at the
cut is `e𝒩 ⊗ S_X`). -/
structure CutSignedCoords {F : MatFrame.{u}} (K : CutCalc F) where
  S : F.Obj → Type
  [finS : ∀ X, Fintype (S X)]
  [decS : ∀ X, DecidableEq (S X)]
  par : ∀ X, S X → ZMod 2
  split : ∀ X Y, S (F.prod X Y) ≃ S X × S Y
  par_split : ∀ X Y s, par (F.prod X Y) s = par X (split X Y s).1 + par Y (split X Y s).2
  split_assoc : ∀ X Y Z (h : F.prod (F.prod X Y) Z = F.prod X (F.prod Y Z)) (s : S (F.prod (F.prod X Y) Z)),
    ((split X (F.prod Y Z) (cast (congrArg S h) s)).1, split Y Z (split X (F.prod Y Z) (cast (congrArg S h) s)).2) =
      ((split X Y (split (F.prod X Y) Z s).1).1, (split X Y (split (F.prod X Y) Z s).1).2, (split (F.prod X Y) Z s).2)
  split_unitL : ∀ I X (h : F.prod I X = X) (s : S (F.prod I X)), (split I X s).2 = cast (congrArg S h) s
  split_unitR : ∀ X I (h : F.prod X I = X) (s : S (F.prod X I)), (split X I s).1 = cast (congrArg S h) s
  ω : ∀ X X', Matrix (F.L X') (F.L X) ℂ →ₗ[ℂ] Matrix (S X') (S X) ℂ
  faithful : ∀ {X X'} (f : Matrix (F.L X') (F.L X) ℂ), f ∈ K.maps X X' → ω X X' f = 0 → f = 0
  even : ∀ {X X'} (f : Matrix (F.L X') (F.L X) ℂ), f ∈ K.maps X X' →
    ω X X' f * parityOpS (par X) = parityOpS (par X') * ω X X' f
  comp : ∀ {X X' X''} (f : Matrix (F.L X') (F.L X) ℂ) (g : Matrix (F.L X'') (F.L X') ℂ), f ∈ K.maps X X' →
    g ∈ K.maps X' X'' → ω X X'' (g * f) = ω X' X'' g * ω X X' f
  id : ∀ X, ω X X (K.idm X) = 1
  adj : ∀ {X X'} (f : Matrix (F.L X') (F.L X) ℂ), f ∈ K.maps X X' → ω X' X fᴴ = (ω X X' f)ᴴ
  prod : ∀ {X X' Y Y'} (f : Matrix (F.L X') (F.L X) ℂ) (g : Matrix (F.L Y') (F.L Y) ℂ), f ∈ K.maps X X' →
    g ∈ K.maps Y Y' → ω (F.prod X Y) (F.prod X' Y') (F.prodMap f g) =
      (ω X X' f ⊗ₖ ω Y Y' g).submatrix (split X' Y') (split X Y)
  cross : ∀ X Y, ω (F.prod X Y) (F.prod Y X) (K.cross X Y) =
    (superSwap (par X) (par Y)).submatrix (split Y X) (split X Y)
  cutTrace_ne : K.cutTrace ≠ 0
  trace : ∀ {X} (f : Matrix (F.L X) (F.L X) ℂ), f ∈ K.maps X X →
    Matrix.trace f = K.cutTrace * Matrix.trace (ω X X f)

attribute [instance] CutSignedCoords.finS CutSignedCoords.decS

/-- **A reading of one calculus in another** (Lemma 15.75 (T2b), (T2c)): a linear map `τ` of the matrices, carrying
the maps of `K′` into the maps of `K`, injective on them, respecting composition, the identities, the adjoints and
the products, and keeping the crossings. At the printed family `τ` is the transport along the dual string, from the
cut `ẽ` reached back to `e`. -/
structure CalcReading {F : MatFrame.{u}} (K K' : CutCalc F) where
  τ : ∀ X X', Matrix (F.L X') (F.L X) ℂ →ₗ[ℂ] Matrix (F.L X') (F.L X) ℂ
  maps : ∀ {X X'} (f : Matrix (F.L X') (F.L X) ℂ), f ∈ K'.maps X X' → τ X X' f ∈ K.maps X X'
  inj : ∀ {X X'} (f : Matrix (F.L X') (F.L X) ℂ), f ∈ K'.maps X X' → τ X X' f = 0 → f = 0
  comp : ∀ {X X' X''} (f : Matrix (F.L X') (F.L X) ℂ) (g : Matrix (F.L X'') (F.L X') ℂ), f ∈ K'.maps X X' →
    g ∈ K'.maps X' X'' → τ X X'' (g * f) = τ X' X'' g * τ X X' f
  id : ∀ X, τ X X (K'.idm X) = K.idm X
  adj : ∀ {X X'} (f : Matrix (F.L X') (F.L X) ℂ), f ∈ K'.maps X X' → τ X' X fᴴ = (τ X X' f)ᴴ
  prod : ∀ {X X' Y Y'} (f : Matrix (F.L X') (F.L X) ℂ) (g : Matrix (F.L Y') (F.L Y) ℂ), f ∈ K'.maps X X' →
    g ∈ K'.maps Y Y' → τ (F.prod X Y) (F.prod X' Y') (F.prodMap f g) = F.prodMap (τ X X' f) (τ Y Y' g)
  cross : ∀ X Y, τ (F.prod X Y) (F.prod Y X) (K'.cross X Y) = K.cross X Y
  cutTrace_ne : K'.cutTrace ≠ 0
  trace : ∀ {X} (f : Matrix (F.L X) (F.L X) ℂ), f ∈ K'.maps X X →
    K.cutTrace * Matrix.trace f = K'.cutTrace * Matrix.trace (τ X X f)

variable {F : MatFrame.{u}} {K K' : CutCalc F}

/-- **The carried coordinates** (Lemma 15.75 (T2e); the proof, *the carried coordinates*): signed coordinates `ω` of
`K` read through a reading `τ` of `K′` in `K` are signed coordinates of `K′`: `ω′ = ω ∘ τ`. -/
def CutSignedCoords.carried (ω : CutSignedCoords K) (τ : CalcReading K K') : CutSignedCoords K' where
  S := ω.S
  par := ω.par
  split := ω.split
  par_split := ω.par_split
  split_assoc := ω.split_assoc
  split_unitL := ω.split_unitL
  split_unitR := ω.split_unitR
  ω X X' := ω.ω X X' ∘ₗ τ.τ X X'
  faithful f hf h0 := τ.inj f hf (ω.faithful _ (τ.maps f hf) h0)
  even f hf := ω.even _ (τ.maps f hf)
  comp f g hf hg := by
    simp only [LinearMap.comp_apply]
    rw [τ.comp f g hf hg, ω.comp _ _ (τ.maps f hf) (τ.maps g hg)]
  id X := by simp only [LinearMap.comp_apply]; rw [τ.id, ω.id]
  adj f hf := by simp only [LinearMap.comp_apply]; rw [τ.adj f hf, ω.adj _ (τ.maps f hf)]
  prod f g hf hg := by
    simp only [LinearMap.comp_apply]
    rw [τ.prod f g hf hg, ω.prod _ _ (τ.maps f hf) (τ.maps g hg)]
  cross X Y := by simp only [LinearMap.comp_apply]; rw [τ.cross, ω.cross]
  cutTrace_ne := τ.cutTrace_ne
  trace f hf := by
    simp only [LinearMap.comp_apply]
    have h1 := τ.trace f hf
    rw [ω.trace _ (τ.maps f hf)] at h1
    apply mul_left_cancel₀ ω.cutTrace_ne
    rw [h1]; ring

/-- The reading of the carried coordinates: `ω′(f) = ω(τ f)`. -/
theorem carried_omega (ω : CutSignedCoords K) (τ : CalcReading K K') {X X' : F.Obj}
    (f : Matrix (F.L X') (F.L X) ℂ) : (ω.carried τ).ω X X' f = ω.ω X X' (τ.τ X X' f) := rfl

end SymPlGH.Paper.Section15Steps
