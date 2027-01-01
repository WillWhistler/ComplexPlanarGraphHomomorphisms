module

public import SymPlGH.Evaluation.Ordinary.StructuralFiniteType

/-!
# The alphabet of all placed class tensors

Lemmas 17.2 and 17.7 (the even palette has whole finite type because its coupons are diagrams of the
parity calculus of `{B; w}` up to known scalars, and the parity calculus has finite raw type at every typed
boundary), Lemma 17.16.

For an ordered tensor library on `n` colours, `libAlphabet Lib` has one letter of dimension `n` and as
specified maps between two words every matrix whose flat rectangle is placed in the library (a nonzero
multiple of an actual table). Every diagram of it is placed (`exists_placed_libRead`), so finitely many
rays of the library at every arity give whole finite type of the alphabet (`libAlphabet_finiteType`).
For the class library of an ordinary sheet this is finite raw type of the physical table
(`classLibAlphabet_finiteType`). The alphabet contains the structural alphabet (COPY, its unit, the
four-cycle) and every map of the even library that is a diagram of the parity calculus.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Evaluation.Ordinary

open PlanarHom SymPlGH SymPlGH.FiniteType SymPlGH.Evaluation.Parity SymPlGH.Assembly
open SymPlGH.Decision.Spaces Word OrderedCoordinateMatrix Matrix
open scoped BigOperators Matrix Kronecker

set_option linter.unusedSectionVars false

section Library

variable {n : ℕ} (Lib : OrderedTensorLibrary (Fin n) ℂ)

/-- The specified maps of the library alphabet: the matrices whose flat rectangle is placed. -/
def LibGen (X Y : Word Unit) : Type :=
  {M : Matrix (Index (fun _ : Unit => n) Y) (Index (fun _ : Unit => n) X) ℂ //
    Nonempty (PlacedRectangular Lib (RingHom.id ℂ) (rectOf n M))}

/-- **The alphabet of all placed class tensors.** -/
def libAlphabet : Alphabet Unit where
  dim _ := n
  Gen := LibGen Lib
  read g := g.1

variable {Lib}

/-- **Every diagram of the library alphabet is placed.** -/
theorem exists_placed_libRead (hn : 0 < n)
    (hstar : ∀ m f, f ∈ Lib.values m → (fun y => star (f y)) ∈ Lib.values m)
    (hunit : (fun _ : Fin 1 → Fin n => (1 : ℂ)) ∈ Lib.values 1)
    (hwire : (fun y : Fin 2 → Fin n => if y 1 = y 0 then (1 : ℂ) else 0) ∈ Lib.values 2)
    {X Y : Word Unit} (d : Diagram (libAlphabet Lib).Gen X Y) :
    Nonempty (PlacedRectangular Lib (RingHom.id ℂ) (rectOf n ((libAlphabet Lib).read' d))) := by
  induction d with
  | gen g => exact g.2
  | id X =>
    exact ⟨(idPlace hunit hwire hn (wlen X)).congr (rectOf_one n X).symm⟩
  | assoc X Y Z =>
    exact ⟨(castPlace hunit hwire hn (Nat.add_assoc (wlen X) (wlen Y) (wlen Z))).congr
      (rectOf_ofEquiv n _ _ (flat_assoc n X Y Z)).symm⟩
  | unitL X =>
    exact ⟨(castPlace hunit hwire hn (Nat.zero_add (wlen X))).congr
      (rectOf_ofEquiv n _ _ (flat_unitL n X)).symm⟩
  | unitR X =>
    exact ⟨(castPlace hunit hwire hn (Nat.add_zero (wlen X))).congr
      (rectOf_ofEquiv n _ _ (flat_unitR n X)).symm⟩
  | comp g h ihg ihh =>
    obtain ⟨Fg⟩ := ihg
    obtain ⟨Fh⟩ := ihh
    exact ⟨(Fg.series Fh).congr (rectOf_mul n _ _).symm⟩
  | tensor g h ihg ihh =>
    obtain ⟨Fg⟩ := ihg
    obtain ⟨Fh⟩ := ihh
    exact ⟨(Fg.parallel Fh).congr (rectOf_kronecker n _ _).symm⟩
  | adjoint g ih =>
    obtain ⟨F⟩ := ih
    exact ⟨(conjPlace hstar F).transpose.congr (rectOf_conjTranspose n _).symm⟩

/-- **Whole finite type of the library alphabet** from finitely many rays of the library at every
arity Lemmas 17.2 and 17.7. -/
theorem libAlphabet_finiteType (hn : 0 < n)
    (hstar : ∀ m f, f ∈ Lib.values m → (fun y => star (f y)) ∈ Lib.values m)
    (hunit : (fun _ : Fin 1 → Fin n => (1 : ℂ)) ∈ Lib.values 1)
    (hwire : (fun y : Fin 2 → Fin n => if y 1 = y 0 then (1 : ℂ) else 0) ∈ Lib.values 2)
    (finite : ∀ m, (projectiveRay ℂ '' Lib.values m).Finite) (X Y : Word Unit) :
    (projectiveRay ℂ '' Set.range
      ((libAlphabet Lib).read' : Diagram (libAlphabet Lib).Gen X Y → _)).Finite := by
  refine SymPlGH.finite_projectiveRay_of_injective_linear_image ℂ (flatTensor n X Y)
    (flatTensor_injective n X Y) _ ((finite (wlen X + wlen Y)).subset ?_)
  rintro r ⟨_, ⟨_, ⟨d, rfl⟩, rfl⟩, rfl⟩
  obtain ⟨P⟩ := exists_placed_libRead hn hstar hunit hwire d
  refine ⟨ordinaryRectangularTensor P.table, P.actual, ?_⟩
  have hread : P.table = P.scale • rectOf n ((libAlphabet Lib).read' d) := by
    rw [← P.read]
    ext y x
    rfl
  rw [hread]
  change projectiveRay ℂ (P.scale • flatTensor n X Y ((libAlphabet Lib).read' d)) = _
  rw [SymPlGH.projectiveRay_smul_nonzero ℂ P.scale P.nonzero]

end Library

section ClassLibrary

variable {q : ℕ} {K : Type} [Field K] {ι : K →+* ℂ} {M : Matrix (Fin q) (Fin q) K}
  (L : OrdinaryLift fun x y => ι (M x y))

/-- **Whole finite type of the placed class tensors of an ordinary sheet**: at unit scale with
diagonal one, finite raw type of the physical table gives finitely many rays of the diagrams of the
library alphabet of the class library between any two words. -/
theorem classLibAlphabet_finiteType (scale : L.scale = 1) (frt : OrdinaryFRT M) (X Y : Word Unit) :
    (projectiveRay ℂ '' Set.range
      ((libAlphabet (classLibrary L)).read' : Diagram (libAlphabet (classLibrary L)).Gen X Y → _)).Finite :=
  libAlphabet_finiteType L.order_pos (fun _ _ hf => classLibrary_star L scale hf) (unit_mem L) (wire_mem L)
    (pullLibrary_finite (M.map ι) L.row_card L.rowSize_pos ((ordinaryFRT_map_iff M ι).mpr frt)) X Y

end ClassLibrary

end SymPlGH.Evaluation.Ordinary
