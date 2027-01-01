module

public import SymPlGH.Evaluation.Odd.Codes.CutCheck
public import SymPlGH.Evaluation.Odd.Detectors.Symmetric
public import SymPlGH.Evaluation.Odd.Codes.CutCopy

/-!
# Passages and the symmetric neutral family from their blocks (Lemma 15.16 and Section 15)

Lemma 15.16 (the symmetric neutral family), Section 15 (every structural map at the matching cut lifts to
the transported objects, and an equation between such lifted maps holds when it holds at the matching cut),
Lemma 13.19 (the merges on the two words identify the opening of any such map with a matrix of endomorphisms of the
regular bimodule).

In a category read faithfully and fully by blocks over the points of the reference (`BlockReading`, `Full`), a
family of unitary blocks is the reading of a unitary passage (`Passage.ofBlocks`, `read_ofBlocks`). A family of
neutral objects with unitary block families for their passages through the letters and their crossings, whose
crossings and letter passages satisfy the block identity of the passage square, and whose crossing blocks are
inverse in the two orders at the points of the cut, is a symmetric neutral family when every map is actual and a
letter reaches every point from the cut (`SymmetricNeutralFamily.ofBlocks`): the double crossing and the identity
both intertwine the passages through that letter and agree at the cut, so they agree by the checking rule
`BlockReading.eq_of_cut`. Products and units of codes on members of the family given by their blocks, COPY at the
points of the cut, with the block identities of the passage squares through the letters, are COPY readings at the
cut (`CutCopyReading.ofBlocks`), hence a lifted code family (`CutCopyReading.family`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Codes

open CategoryTheory MonoidalCategory Matrix SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Chains
  SymPlGH.Evaluation.Odd.Detectors SymPlGH SymPlGH.CopyPartition

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C]
variable {d : MonoidalDagger C} (B : BlockReading d) (hB : B.Full)

/-- The map whose blocks are given (fullness). -/
def liftMap {X Y : C} (T : ∀ α β, Matrix (B.idx Y α β) (B.idx X α β) ℂ) : X ⟶ Y :=
  Classical.choose (hB T)

/-- The block reading of the map lifted from blocks `T` returns `T`. -/
theorem read_liftMap {X Y : C} (T : ∀ α β, Matrix (B.idx Y α β) (B.idx X α β) ℂ) (α β : B.Pt) :
    B.read (liftMap B hB T) α β = T α β :=
  Classical.choose_spec (hB T) α β

/-- **A passage from unitary blocks.** -/
def Passage.ofBlocks (X Y : C) (T : ∀ α β, Matrix (B.idx (Y ⊗ X) α β) (B.idx (X ⊗ Y) α β) ℂ)
    (hiso : ∀ α β, (T α β)ᴴ * T α β = 1) (hco : ∀ α β, T α β * (T α β)ᴴ = 1) : Passage d X Y where
  map := liftMap B hB T
  unitary_left := B.faithful _ _ fun α β => by
    rw [B.read_comp, B.read_adjoint, read_liftMap, B.read_id, hiso]
  unitary_right := B.faithful _ _ fun α β => by
    rw [B.read_comp, B.read_adjoint, read_liftMap, B.read_id, hco]

/-- The block reading of the passage built from unitary blocks `T` returns `T`. -/
theorem read_ofBlocks (X Y : C) (T : ∀ α β, Matrix (B.idx (Y ⊗ X) α β) (B.idx (X ⊗ Y) α β) ℂ)
    (hiso : ∀ α β, (T α β)ᴴ * T α β = 1) (hco : ∀ α β, T α β * (T α β)ᴴ = 1) (α β : B.Pt) :
    B.read (Passage.ofBlocks B hB X Y T hiso hco).map α β = T α β :=
  read_liftMap B hB T α β

variable {act : ActualClass d} {Λ : Type}

/-- **The symmetric neutral family from its blocks** (Lemma 15.16 and Section 15): neutral objects, unitary blocks
of their passages through the letters and of their crossings, the block identity of the passage square, and
crossing blocks inverse in the two orders at the points of a cut from which a letter reaches every point, when
every map is actual. -/
def SymmetricNeutralFamily.ofBlocks (hact : ∀ {X Y : C} (f : X ⟶ Y), f ∈ act.actual) (letter : Λ → C)
    (ι : Type) (obj : ι → C)
    (Tl : ∀ i b α β, Matrix (B.idx (letter b ⊗ obj i) α β) (B.idx (obj i ⊗ letter b) α β) ℂ)
    (Tl_iso : ∀ i b α β, (Tl i b α β)ᴴ * Tl i b α β = 1) (Tl_co : ∀ i b α β, Tl i b α β * (Tl i b α β)ᴴ = 1)
    (Tc : ∀ i j α β, Matrix (B.idx (obj j ⊗ obj i) α β) (B.idx (obj i ⊗ obj j) α β) ℂ)
    (Tc_iso : ∀ i j α β, (Tc i j α β)ᴴ * Tc i j α β = 1) (Tc_co : ∀ i j α β, Tc i j α β * (Tc i j α β)ᴴ = 1)
    (hpass : ∀ i j b α β,
      B.read (((Passage.ofBlocks B hB _ _ (Tc i j) (Tc_iso i j) (Tc_co i j)).map ▷ letter b) ≫
        ((Passage.ofBlocks B hB _ _ (Tl j b) (Tl_iso j b) (Tl_co j b)).tensorLeft
          (Passage.ofBlocks B hB _ _ (Tl i b) (Tl_iso i b) (Tl_co i b))).map) α β =
      B.read (((Passage.ofBlocks B hB _ _ (Tl i b) (Tl_iso i b) (Tl_co i b)).tensorLeft
          (Passage.ofBlocks B hB _ _ (Tl j b) (Tl_iso j b) (Tl_co j b))).map ≫
        (letter b ◁ (Passage.ofBlocks B hB _ _ (Tc i j) (Tc_iso i j) (Tc_co i j)).map)) α β)
    (neutral : ∀ i, B.neutral (obj i)) (wire : Λ) (E : Set B.Pt) (reaches : B.CutReaches (letter wire) E)
    (hsymm : ∀ i j, ∀ α ∈ E, Tc j i α α * Tc i j α α = 1) :
    SymmetricNeutralFamily act letter where
  ι := ι
  obj := obj
  letterPassage i b := Passage.ofBlocks B hB _ _ (Tl i b) (Tl_iso i b) (Tl_co i b)
  cross i j := Passage.ofBlocks B hB _ _ (Tc i j) (Tc_iso i j) (Tc_co i j)
  cross_actual _ _ := hact _
  cross_symm i j := by
    have hc : ∀ i j, Intertwines
        ((Passage.ofBlocks B hB _ _ (Tl i wire) (Tl_iso i wire) (Tl_co i wire)).tensorLeft
          (Passage.ofBlocks B hB _ _ (Tl j wire) (Tl_iso j wire) (Tl_co j wire)))
        ((Passage.ofBlocks B hB _ _ (Tl j wire) (Tl_iso j wire) (Tl_co j wire)).tensorLeft
          (Passage.ofBlocks B hB _ _ (Tl i wire) (Tl_iso i wire) (Tl_co i wire)))
        (Passage.ofBlocks B hB _ _ (Tc i j) (Tc_iso i j) (Tc_co i j)).map := fun i j =>
      B.faithful _ _ fun α β => hpass i j wire α β
    have hij := B.neutral_tensor (neutral i) (neutral j)
    refine B.eq_of_cut hij hij ((hc i j).comp (hc j i)) (Intertwines.id _) reaches fun α hα => ?_
    rw [B.read_comp, read_ofBlocks, read_ofBlocks, B.read_id, hsymm i j α hα]
  cross_passage i j b := B.faithful _ _ fun α β => hpass i j b α β

/-- **COPY readings at the cut from blocks** (Section 15 and Lemma 15.17): products and units of codes on
members of a symmetric neutral family, given by their blocks, which read at the points of the cut as the COPY
product and the vector of ones, with the block identities of the passage squares through the letters, when every
map is actual. -/
def CutCopyReading.ofBlocks (hact : ∀ {X Y : C} (f : X ⟶ Y), f ∈ act.actual) {letter : Λ → C}
    (N : SymmetricNeutralFamily act letter) (σ : Type) (E : Set B.Pt) (mem : σ → N.ι)
    (Tm : ∀ s α β, Matrix (B.idx (N.obj (mem s)) α β) (B.idx (N.obj (mem s) ⊗ N.obj (mem s)) α β) ℂ)
    (Tu : ∀ s α β, Matrix (B.idx (N.obj (mem s)) α β) (B.idx (𝟙_ C) α β) ℂ)
    (letter_mul : ∀ s b α β, B.read ((liftMap B hB (Tm s) ▷ letter b) ≫ (N.letterPassage (mem s) b).map) α β =
      B.read ((α_ _ _ _).hom ≫ (_ ◁ (N.letterPassage (mem s) b).map) ≫ (α_ _ _ _).inv ≫
        ((N.letterPassage (mem s) b).map ▷ _) ≫ (α_ _ _ _).hom ≫ (_ ◁ liftMap B hB (Tm s))) α β)
    (letter_unit : ∀ s b α β, B.read ((λ_ _).inv ≫ (liftMap B hB (Tu s) ▷ letter b) ≫
        (N.letterPassage (mem s) b).map) α β = B.read ((ρ_ _).inv ≫ (_ ◁ liftMap B hB (Tu s))) α β)
    (size : σ → ℕ) (neutral : ∀ s, B.neutral (N.obj (mem s))) (wire : Λ)
    (reaches : B.CutReaches (letter wire) E)
    (mul_copy : ∀ s, ∀ α ∈ E, Tm s α α * B.cmpL _ _ α α =
      (coordinateCopy (C := B.idx (N.obj (mem s)) α α))ᴴ)
    (unit_copy : ∀ s, ∀ α ∈ E, Tu s α α * Matrix.of (fun (_ : B.idx (𝟙_ C) α α) (_ : Unit) => (1 : ℂ)) =
      onesVec (B.idx (N.obj (mem s)) α α))
    (cross_literal : ∀ s t, ∀ α ∈ E, B.crossAt (N.cross (mem s) (mem t)).map α =
      coordinateCodeExchange (D := B.idx (N.obj (mem s)) α α) (X := B.idx (N.obj (mem t)) α α))
    (size_card : ∀ s, ∀ α ∈ E, size s = Fintype.card (B.idx (N.obj (mem s)) α α)) :
    CutCopyReading N B σ E where
  mem := mem
  mul s := liftMap B hB (Tm s)
  unit s := liftMap B hB (Tu s)
  mul_actual _ := hact _
  unit_actual _ := hact _
  letter_mul s b := B.faithful _ _ fun α β => letter_mul s b α β
  letter_unit s b := B.faithful _ _ fun α β => letter_unit s b α β
  size := size
  neutral := neutral
  wire := wire
  reaches := reaches
  mul_copy s α hα := by
    unfold BlockReading.mulAt
    rw [read_liftMap]
    exact mul_copy s α hα
  unit_copy s α hα := by
    unfold BlockReading.unitAt
    rw [read_liftMap]
    exact unit_copy s α hα
  cross_literal := cross_literal
  size_card := size_card

end SymPlGH.Evaluation.Odd.Codes
