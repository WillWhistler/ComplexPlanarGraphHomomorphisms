module

public import SymPlGH.Evaluation.Frames.KinRealization
public import SymPlGH.Evaluation.Symmetric.CodeRangeCurl
public import SymPlGH.Evaluation.Symmetric.CodeCurl
public import SymPlGH.Evaluation.Symmetric.RangeCurl
public import SymPlGH.Evaluation.Symmetric.CodeSectors
public import SymPlGH.Evaluation.Symmetric.CodeData

/-!
# The curl of every sector image is the identity

See Lemmas 17.6 and 17.15. For the physical realization of the literal
code category, the right curl of every realized range, with its native cup, the adjoint cap and
the passage, is the identity (`PhysicalRule.sectorCurl`).

The curl of the ranges is natural and balanced (`TypedFamily.range_curl_natural`,
`TypedFamily.range_curl_balanced`). Hence it is the identity on a retract or an isomorphic copy
of a range where it is the identity (`rangeCurl_retract`, `rangeCurl_iso`), and on a tensor
product of two mutually transparent ranges where it is the identity on both factors
(`rangeCurl_tensor`). The realized code letters are copies of the code, whose curl is the
identity (`code_curl`); the realized ranges are transparent to every range
(`PhysicalRule.obj_transparent`); the realized unit is the unit, whose curl is read directly.
Induction on words and the retraction of a range onto its word give the claim.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Frames

open CategoryTheory MonoidalCategory Idempotents
open SymPlGH.Decision.Spaces OrderedCoordinateMatrix SymPlGH.Evaluation.Symmetric
open SymPlGH.Evaluation.Structural SymPlGH.CompactOpening
open scoped Matrix Kronecker

variable {F₁ : Alphabet Unit} {Φ : TypedFamily F₁}

open SymPlGH.Evaluation.Symmetric.CodeOpeningData (rangeCurl SectorCurl)

/-- A retract of a range with trivial curl has trivial curl. -/
theorem rangeCurl_retract {X Y : Φ.Ranges} (i : X ⟶ Y) (r : Y ⟶ X) (ir : i ≫ r = 𝟙 X)
    (hY : rangeCurl Y = 𝟙 Y) : rangeCurl X = 𝟙 X := by
  have n := Φ.range_curl_natural i
  simp only [rangeCurl] at hY ⊢
  rw [hY, Category.comp_id] at n
  calc _ = rightTensorCurl (η_ X Xᘁ) (Φ.rangeDagger.adjoint (η_ X Xᘁ)) (β_ X X).hom ≫ i ≫ r := by rw [ir, Category.comp_id]
    _ = 𝟙 X := by rw [← Category.assoc, ← n, ir]

/-- Trivial curl is invariant under isomorphism. -/
theorem rangeCurl_iso {X Y : Φ.Ranges} (e : X ≅ Y) (hY : rangeCurl Y = 𝟙 Y) :
    rangeCurl X = 𝟙 X :=
  rangeCurl_retract e.hom e.inv e.hom_inv_id hY

/-- A tensor product of transparent ranges with trivial curl has trivial curl. -/
theorem rangeCurl_tensor {X Y : Φ.Ranges} (hX : rangeCurl X = 𝟙 X) (hY : rangeCurl Y = 𝟙 Y)
    (transparent : Transparent X Y) : rangeCurl (X ⊗ Y) = 𝟙 (X ⊗ Y) := by
  have b := Φ.range_curl_balanced X Y
  simp only [rangeCurl] at hX hY ⊢
  rw [b, hX, hY, transparent, id_tensorHom_id, Category.comp_id]

/-- The unit range has trivial curl. -/
theorem rangeCurl_unit : rangeCurl (𝟙_ Φ.Ranges) = 𝟙 _ := by
  apply TypedFamily.rread_injective
  rw [TypedFamily.rread_rangeCurl, braiding_tensorUnit_left, unitors_equal, Iso.hom_inv_id]
  ext ⟨⟩ ⟨⟩
  change ∑ _x : Unit, ((1 : Matrix Unit Unit ℂ) ⊗ₖ (1 : Matrix Unit Unit ℂ)) ((), ()) ((), ()) =
    (1 : Matrix Unit Unit ℂ) () ()
  simp

namespace CodeOpeningCoordinates

variable {Kin : CodeOpeningInput Φ.passage} {k : ℕ} {x₀ : Fin k}

/-- A realized code letter is a copy of the code. -/
def PhysicalRule.letterIso (D : PhysicalRule Kin k x₀) (b : Bool) :
    D.rangeFunctor.obj (codeWordObject (x₀ := x₀) (.letter b)) ≅ codeRange Φ Kin where
  hom := rangeHom _ (codeRange Φ Kin) Kin.code Kin.code_mem (by
    change Kin.code * Kin.code * D.phys (1 : Word.Mat (fun _ => k) (.letter b) (.letter b))
      ((ordinary k (CodeGen k) (codeGenRead x₀)).one_mem _) = Kin.code
    rw [D.phys_one, CopyCoordinates.codeWord, Kin.code_idem, Kin.code_idem])
  inv := rangeHom (codeRange Φ Kin) _ Kin.code Kin.code_mem (by
    change D.phys (1 : Word.Mat (fun _ => k) (.letter b) (.letter b))
      ((ordinary k (CodeGen k) (codeGenRead x₀)).one_mem _) * Kin.code * Kin.code = Kin.code
    rw [D.phys_one, CopyCoordinates.codeWord, Kin.code_idem, Kin.code_idem])
  hom_inv_id := by
    apply ObjectProperty.hom_ext
    apply Karoubi.hom_ext
    apply Obj.read_injective
    change Kin.code * Kin.code = D.phys (1 : Word.Mat (fun _ => k) (.letter b) (.letter b))
      ((ordinary k (CodeGen k) (codeGenRead x₀)).one_mem _)
    rw [D.phys_one, CopyCoordinates.codeWord, Kin.code_idem]
  inv_hom_id := by
    apply ObjectProperty.hom_ext
    apply Karoubi.hom_ext
    apply Obj.read_injective
    exact Kin.code_idem

/-- The curl of every realized word is the identity. -/
theorem PhysicalRule.word_curl (D : PhysicalRule Kin k x₀) :
    ∀ w : Word Bool, rangeCurl (D.rangeFunctor.obj (codeWordObject (x₀ := x₀) w)) = 𝟙 _
  | .empty => rangeCurl_iso D.eps.symm rangeCurl_unit
  | .letter b => rangeCurl_iso (D.letterIso b) code_curl
  | .tensor X Y =>
    letI := D.coreMonoidal.toMonoidal
    rangeCurl_iso (D.rangeFunctor.mapIso (codeWordTensorIso X Y) ≪≫ (D.mu _ _).symm)
      (rangeCurl_tensor (D.word_curl X) (D.word_curl Y) (D.obj_transparent _ _))

/-- **The curl of every realized range is the identity** (for Lemma 17.16): for every range `A` of the
literal code category, the right curl of its realization with the native cup, the adjoint cap and
the passage. -/
theorem PhysicalRule.sectorCurl (D : PhysicalRule Kin k x₀) (A : CodeCategory k x₀) :
    rangeCurl (D.rangeFunctor.obj A) = 𝟙 _ :=
  rangeCurl_retract (D.rangeFunctor.map (toCodeWord A)) (D.rangeFunctor.map (fromCodeWord A))
    (by rw [← Functor.map_comp, toCodeWord_fromCodeWord, CategoryTheory.Functor.map_id]) (D.word_curl _)

/-- **The sector curl of the first opening from a physical realization** (for Lemma 17.16): the curl of
every sector image is the identity. -/
theorem PhysicalRule.realization_sectorCurl (D : PhysicalRule Kin k x₀) :
    D.realization.toData.SectorCurl :=
  fun A => D.sectorCurl A

end CodeOpeningCoordinates

end SymPlGH.Evaluation.Frames
