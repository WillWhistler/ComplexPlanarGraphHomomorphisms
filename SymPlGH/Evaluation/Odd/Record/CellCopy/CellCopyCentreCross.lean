module

public import SymPlGH.Evaluation.Odd.Record.CellCopy.CellCopyLiftBase
public import SymPlGH.Evaluation.Odd.Detectors.Alpha.LiftPairCrossRealized
public import SymPlGH.Util.WithoutInfoTrees
public import SymPlGH.Util.KernelRefl
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation
public import SymPlGH.Evaluation.Odd.Record.CellCopy.Notation

/-!
# The strand of a vacuum lift of the cell at the word of the two vacuum lifts carried to any pair (Section 15)

Section 15 (`c_(Y,X) c_(X,Y) = 1` for the lifts, cabled over tensor products),
Lemmas 15.16 and 15.17 (the word of the centre is the host, the word of the two vacuum lifts).

At the cell of a support pair (`RNatCell`), for the vacuum lift `x` of the cell and a position pair `c`, let `V_c` be
the word of the two vacuum lifts of the shores of `c` (the host word of the cell carried to `c`):

* `copyPairWord_host`: `V_c` is the host word of the cell carried to `c`;
* `copyPairCross`: **the crossing of `V_c` through `x`**, the cable of the crossings of the two lifts through `x`
  (`copyLiftCross`);
* `copyPairCross_eq`: **it is the adjoint of the passage of the strand of `x` through `V_c`**, at every pair `c`
  (the crossings of each lift are inverse to the passages, `copyLiftCross_hom`, and the passage is unitary).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency.types false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed
open scoped Kronecker

section Generic

without_info_trees
/-- **The cable of two left inverses is a left inverse of the cable**: crossing `U ⊗ V` through `X` factor by factor
inverts the passage of `X` through `U ⊗ V` factor by factor. -/
theorem cable_left_inv {𝒞 : Type*} [Category 𝒞] [MonoidalCategory 𝒞] {X U V : 𝒞} (p : X ⊗ U ⟶ U ⊗ X)
    (p' : X ⊗ V ⟶ V ⊗ X) (q : U ⊗ X ⟶ X ⊗ U) (q' : V ⊗ X ⟶ X ⊗ V) (h : q ≫ p = 𝟙 _) (h' : q' ≫ p' = 𝟙 _) :
    ((α_ U V X).hom ≫ (U ◁ q') ≫ (α_ U X V).inv ≫ (q ▷ V) ≫ (α_ X U V).hom) ≫
      ((α_ X U V).inv ≫ (p ▷ V) ≫ (α_ U X V).hom ≫ (U ◁ p') ≫ (α_ U V X).inv) = 𝟙 _ := by
  simp only [Category.assoc, Iso.hom_inv_id_assoc]
  rw [← comp_whiskerRight_assoc, h, id_whiskerRight, Category.id_comp, Iso.inv_hom_id_assoc,
    ← MonoidalCategory.whiskerLeft_comp_assoc, h', MonoidalCategory.whiskerLeft_id, Category.id_comp,
    Iso.hom_inv_id]

end Generic

namespace RNatCell
without_info_trees
variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)

without_info_trees
open scoped Notation.FExtY_2

without_info_trees
open scoped Notation.FSidesY_2

without_info_trees
open scoped Notation.FUnitY

without_info_trees
open scoped Notation.FVacY_2

without_info_trees
open scoped Notation.FAlphY

without_info_trees
open scoped Notation.FFixY

without_info_trees
open scoped Notation.FHutY

without_info_trees
open scoped Notation.FLawY

without_info_trees
open scoped Notation.HostY_3

without_info_trees
variable (c : Fin (Y.M.outerFamily.slotCount Y.O.sort false) × Fin (Y.M.outerFamily.slotCount Y.O.sort true))

without_info_trees
/-- The letter of the vacuum lift `b` of the shores of `c`, among the letters of all the shores. -/
abbrev copyPairLetter (b : Bool) : CopyWords Y :=
  cellWordAtPair Y.M Y.O c (FreeMonoidalCategory.of (Sum.inr (Sum.inr b)))

without_info_trees
/-- **The word of the two vacuum lifts of the shores of `c`**, `V_c = Y_true ⊗ Y_false`. -/
abbrev copyPairWord : CopyWords Y := copyPairLetter Y c true ⊗ copyPairLetter Y c false

without_info_trees
/-- **The crossing of the word of the two vacuum lifts of the shores of `c` through the vacuum lift `x` of the
cell**: the cable of the crossings of the two lifts through `x`. -/
def copyPairCross (x : Bool) : copyPairWord Y c ⊗ copyLiftLetter Y x ⟶ copyLiftLetter Y x ⊗ copyPairWord Y c :=
  (α_ (copyPairLetter Y c true) (copyPairLetter Y c false) (copyLiftLetter Y x)).hom ≫
    (copyPairLetter Y c true ◁ copyLiftCross Y c x false) ≫
    (α_ (copyPairLetter Y c true) (copyLiftLetter Y x) (copyPairLetter Y c false)).inv ≫
    (copyLiftCross Y c x true ▷ copyPairLetter Y c false) ≫
    (α_ (copyLiftLetter Y x) (copyPairLetter Y c true) (copyPairLetter Y c false)).hom

without_info_trees
/-- The crossing of a vacuum lift of the shores of `c` through `x` is the adjoint of the passage of the strand. -/
theorem copyLiftCross_eq (x b : Bool) : copyLiftCross Y c x b = copyStrandPassFAdj Y x (copyPairLetter Y c b) :=
  InducedCategory.hom_ext (copyLiftCross_hom Y c x b)

without_info_trees
/-- **The crossing of the word of the two vacuum lifts of the shores of `c` through `x` is the adjoint of the passage
of the strand of `x` through it** (Section 15), at every pair `c`. -/
theorem copyPairCross_eq (x : Bool) : copyPairCross Y c x = copyStrandPassFAdj Y x (copyPairWord Y c) := by
  have h1 := (congrArg (· ≫ copyStrandPassF Y x (copyPairLetter Y c true)) (copyLiftCross_eq Y c x true)).trans
    (copyStrandPassF_unitary Y x (copyPairLetter Y c true))
  have h2 := (congrArg (· ≫ copyStrandPassF Y x (copyPairLetter Y c false)) (copyLiftCross_eq Y c x false)).trans
    (copyStrandPassF_unitary Y x (copyPairLetter Y c false))
  have k := cable_left_inv (copyStrandPassF Y x (copyPairLetter Y c true))
    (copyStrandPassF Y x (copyPairLetter Y c false)) (copyLiftCross Y c x true) (copyLiftCross Y c x false) h1 h2
  have hq : copyPairCross Y c x ≫ copyStrandPassF Y x (copyPairWord Y c) = 𝟙 _ :=
    (congrArg (copyPairCross Y c x ≫ ·) (copyStrandPassF_tensor Y x (copyPairLetter Y c true)
      (copyPairLetter Y c false))).trans k
  exact eq_of_left_inv_of_right_inv hq (copyStrandPassF_unitary' Y x (copyPairWord Y c))

without_info_trees
open scoped Notation.FmY_2
without_info_trees
open scoped Notation.FEDagY_2

without_info_trees
set_option hygiene false in
local macro "FVF" : term => `(Detectors.Alpha.liftFamily (D := FExtY) (S := FSidesY) (side := id)
  (fun k => ((FUnitY) k).toReal) (fun k => ((FUnitY) k).retract) (FVacY) (fun k => ((FUnitY) k).unit_retract)
  (FFixY) (FHutY) (FLawY))

without_info_trees
set_option hygiene false in
local macro "TX" x:term:max : term => `((FAlphY).rword (copyLiftLetter Y $x))

without_info_trees
set_option hygiene false in
local macro "uX" x:term:max : term => `((FAlphY).rincl (copyLiftLetter Y $x))

without_info_trees
/-- **The realized crossing of the word of the two vacuum lifts of the shores of `c` through the vacuum lift `x` of
the cell is the realized passage of the word through the realization word of `x`, on the range of the word and the
range of the realization of `x`** (Section 15, at independent positions): the range projection of each
realization passes the cabled passages of the lifts (the rule of the family of vacuum lifts). -/
theorem copyPairCross_realize (x : Bool) :
    (FAlphY).realize (U := copyPairWord Y c ⊗ copyLiftLetter Y x) (V := copyLiftLetter Y x ⊗ copyPairWord Y c)
        (copyPairCross Y c x).hom =
      ((FExtY).appendIso _ _).hom ≫
        ((FVF).pairRange (cellLiftSide Y.M Y.O c true) (cellLiftSide Y.M Y.O c false) ⊗ₘ
          ((FEDagY).adjoint (uX x) ≫ (uX x))) ≫
        (FVF).pairRealPass (cellLiftSide Y.M Y.O c true) (cellLiftSide Y.M Y.O c false) (TX x) ≫
        ((FExtY).appendIso _ _).inv := by
  kernel_exact Detectors.Alpha.liftFamily_realize_tensorCross (D := FExtY) (S := FSidesY) (side := id)
    (fun k => ((FUnitY) k).toReal) (fun k => ((FUnitY) k).retract) (FVacY) (fun k => ((FUnitY) k).unit_retract)
    (FFixY) (FHutY) (FLawY) (cellLiftSide Y.M Y.O c true) (cellLiftSide Y.M Y.O c false)
    (cellLiftSide Y.M Y.O (cellPair₀ Y) x)

end RNatCell

end SymPlGH.Evaluation.Odd.Record
