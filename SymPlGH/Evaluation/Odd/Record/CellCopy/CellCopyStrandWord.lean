module

public import SymPlGH.Evaluation.Odd.Record.CellCopy.CellCopyStrandChain
public import SymPlGH.Evaluation.Odd.Record.CellC2.CellC2CopyPassage
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation
public import SymPlGH.Evaluation.Odd.Record.CellCopy.Notation
public import SymPlGH.Evaluation.Odd.Record.CellHost.Notation

/-!
# The passage of the strand of a vacuum lift through a word at any position pair: the range projection of the word
and the physical cable (Lemmas 15.16 and 15.17)

Lemma 15.16 (the passage of a lift through a word is the cable of its passages through the
wires of the realization word, compressed to the realization), Lemma 15.17 (the crossing at
independent slots is the restriction to the realization of the second object of the passage of the first through the
physical word).

* `passage_relates_adjoint`: a passage relation along an isometry gives the relation of the adjoint;
* `realize_rLetters_word_right`: **the realized passage of a letter through a word is the realized cable of the
  letter through the realization word, followed by the range projection of the word beside the letter**;
* `copyStrandCore`: the transported realized cable of the vacuum lift `x` through the realization word of a word of
  all the shores; it depends on the word only through its realization word, which is the same at every position
  pair (`copy_rword_atPair`);
* `copyTransport_strandRange`, `copyTransport_strandRange_adj`: the transport of the adjoint passage followed by the
  passage is the transported realized range projection of `U` beside the lift, and is self-adjoint;
* `copyTransport_strandPass_core`, `copyTransport_strandPassAdj_core`: **the transported passage of the strand
  through any word `U` of all the shores is the transported range projection of `U` beside the lift after the core,
  and its adjoint is the adjoint core after that projection**.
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

section RealizedWord

open SymPlGH.Evaluation.Odd.Detectors.Alpha SymPlGH.Evaluation.Odd.Detectors.LiftDagger

variable {Cg : Type*} [Category Cg] [MonoidalCategory Cg] [Preadditive Cg] [Linear ℂ Cg]
  [MonoidalPreadditive Cg] [MonoidalLinear ℂ Cg] {dg : MonoidalDagger Cg}

/-- **A passage relation along a map gives the relation of its adjoint, the other way round**: if `g` carries the
passage `p` of `X` to `r`, then the adjoint of `g` carries `r` back to `p`. -/
theorem passage_relates_adjoint {X Z Z' : Cg} {p : Passage dg X Z} {r : Passage dg X Z'} {g : Z ⟶ Z'}
    (h : p.Relates r g) : (X ◁ dg.adjoint g) ≫ p.map = r.map ≫ (dg.adjoint g ▷ X) := by
  unfold Passage.Relates at h
  have e := congrArg dg.adjoint h
  rw [adjoint_comp', adjoint_comp', adjoint_whiskerLeft', adjoint_whiskerRight'] at e
  calc (X ◁ dg.adjoint g) ≫ p.map = (r.map ≫ dg.adjoint r.map) ≫ (X ◁ dg.adjoint g) ≫ p.map := by
        rw [r.unitary_left, Category.id_comp]
    _ = r.map ≫ (dg.adjoint g ▷ X) ≫ dg.adjoint p.map ≫ p.map := by
        rw [Category.assoc, reassoc_of% e]
    _ = r.map ≫ (dg.adjoint g ▷ X) := by rw [p.unitary_right, Category.comp_id]

variable {actg : ActualClass dg} {Dg : ChainData dg actg} {Lg : Type} (A : Realized Dg Lg) (lx : Lg)
  (q : ∀ b, Passage dg (A.obj lx) (Dg.letter b))

/-- **The realized passage of a letter through a word** (Lemma 15.16): the realization of the passage of the letter `lx`
through the word `w` is the realized cable of `lx` through the realization word of `w`, followed by the range
projection of `w` beside `lx`. -/
theorem realize_rLetters_word_right (rule : A.Rule q) (w : FreeMonoidalCategory Lg) :
    A.realize (U := .tensor (.of lx) w) (V := .tensor w (.of lx)) ((A.rLetters rule).word w).map =
      RNatCell.letterCore A lx q (A.rword w) ≫ A.rproj (.tensor w (.of lx)) := by
  have hadj := passage_relates_adjoint (A.relates_rincl rule w)
  have hι := A.ι_iso lx
  change dg.adjoint ((A.ι lx ⊗ₘ A.rincl w) ≫ (Dg.appendIso _ _).inv) ≫ ((A.rLetters rule).word w).map ≫
      ((A.rincl w ⊗ₘ A.ι lx) ≫ (Dg.appendIso _ _).inv) =
    ((Dg.appendIso _ _).hom ≫ RNatCell.realizedLetterCable A lx q (A.rword w) ≫ (Dg.appendIso _ _).inv) ≫
      dg.adjoint ((A.rincl w ⊗ₘ A.ι lx) ≫ (Dg.appendIso _ _).inv) ≫ ((A.rincl w ⊗ₘ A.ι lx) ≫ (Dg.appendIso _ _).inv)
  rw [dg.adjoint_comp, Dg.appendIso_adjoint_inv, SymPlGH.Tensor.Symmetry.adjoint_tensorHom', dg.adjoint_comp,
    Dg.appendIso_adjoint_inv, SymPlGH.Tensor.Symmetry.adjoint_tensorHom']
  simp only [RNatCell.realizedLetterCable, Category.assoc, Iso.inv_hom_id_assoc]
  congr 1
  rw [MonoidalCategory.tensorHom_def, Category.assoc, reassoc_of% hadj]
  congr 2
  simp only [← MonoidalCategory.tensorHom_id, ← MonoidalCategory.id_tensorHom, tensorHom_comp_tensorHom_assoc,
    Category.id_comp, Category.comp_id, Category.assoc, reassoc_of% hι, hι]

end RealizedWord

namespace RNatCell

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)

open scoped Notation.YB Notation.PcY Notation.FExtY Notation.FSidesY Notation.FUnitY Notation.FVacY Notation.FRngY
  Notation.FAlphY Notation.FObjY Notation.FFixY Notation.FHutY Notation.FLawY Notation.AlphY Notation.ExtCY_2
  Notation.RngY Notation.CBaseY Notation.LObjY Notation.CTY Notation.FBWY Notation.BWY Notation.FWAY Notation.WAY
  Notation.UcY Notation.FmY Notation.ULY Notation.BTY Notation.LiftsY_2 Notation.URealY_2 Notation.FixY_2
  Notation.HutY_2 Notation.StrandY_2 Notation.FFamY Notation.CFamY Notation.KX Notation.EF Notation.EC Notation.crWord
  Notation.crLetter Notation.LFX Notation.QFX Notation.LCX Notation.QCX Notation.PFL
set_option hygiene false in


/-- **The transported realized cable of the vacuum lift `x` of the cell through the realization word of a word `U`
of all the shores** (the physical cable of Lemma 15.16): it depends on `U` only through its
realization word, which for a
word of the cell carried to a position pair is that of the cell word (`copy_rword_atPair`). -/
def copyStrandCore (x : Bool) (U : CopyWords Y) :
    Matrix (Fin Y.O.k × Fine.wordTy (YB) (copyBase Y (U ⊗ copyLiftLetter Y x)))
      (Fin Y.O.k × Fine.wordTy (YB) (copyBase Y (copyLiftLetter Y x ⊗ U))) ℂ :=
  copyTransportE Y (letterCore (FAlphY) (LFX[x]) (QFX[x]) ((FAlphY).rword U))

set_option maxHeartbeats 1600000 in
/-- **The transported range projection of `U` beside the lift is the realized range projection**: the adjoint
passage of the strand followed by the passage is the identity of `U` beside the lift, whose realization is the range
projection of the realization. -/
theorem copyTransport_strandRange (x : Bool) (U : CopyWords Y) :
    copyTransport Y (copyStrandPassFAdj Y x U ≫ copyStrandPassF Y x U) =
      copyTransportE Y ((FAlphY).rproj (U.tensor (FreeMonoidalCategory.of (LFX[x])))) := by
  have e : (copyStrandPassFAdj Y x U ≫ copyStrandPassF Y x U).hom =
      𝟙 (Detectors.Alpha.aread (FObjY) (U.tensor (FreeMonoidalCategory.of (LFX[x])))) :=
    congrArg InducedCategory.Hom.hom (copyStrandPassF_unitary Y x U)
  have i := Detectors.Alpha.Realized.realize_id (FAlphY) (U.tensor (FreeMonoidalCategory.of (LFX[x])))
  have c : copyTransport Y (copyStrandPassFAdj Y x U ≫ copyStrandPassF Y x U) =
      copyTransportE Y ((FAlphY).realize (copyStrandPassFAdj Y x U ≫ copyStrandPassF Y x U).hom) := rfl
  exact c.trans ((congrArg (fun k => copyTransportE Y ((FAlphY).realize k)) e).trans (congrArg (copyTransportE Y) i))

set_option maxHeartbeats 1600000 in
/-- **The transported passage of the strand of the vacuum lift `x` through any word `U` of all the shores**
(Lemmas 15.16 and 15.17): the transported range projection of `U` beside the lift (the adjoint passage followed by the
passage) after the transported physical cable `copyStrandCore` through the realization word of `U`. -/
theorem copyTransport_strandPass_core (x : Bool) (U : CopyWords Y) :
    copyTransport Y (copyStrandPassF Y x U) =
      copyTransport Y (copyStrandPassFAdj Y x U ≫ copyStrandPassF Y x U) * copyStrandCore Y x U := by
  have r := realize_rLetters_word_right (FAlphY) (LFX[x]) (QFX[x]) ((FFamY).rule KX[x]) U
  have c := (congrArg (copyTransportE Y) r).trans (copyTransportE_comp Y _ _)
  have ci := copyTransport_strandRange Y x U
  have e := c.trans (congrArg (· * copyTransportE Y (letterCore (FAlphY) (LFX[x]) (QFX[x]) ((FAlphY).rword U)))
    ci.symm)
  exact e

set_option maxHeartbeats 1600000 in
/-- The transported range projection of `U` beside the lift is self-adjoint. -/
theorem copyTransport_strandRange_adj (x : Bool) (U : CopyWords Y) :
    (copyTransport Y (copyStrandPassFAdj Y x U ≫ copyStrandPassF Y x U))ᴴ =
      copyTransport Y (copyStrandPassFAdj Y x U ≫ copyStrandPassF Y x U) := by
  have r := copyTransport_strandRange Y x U
  have a := copyTransportE_adjoint Y ((FAlphY).rproj (U.tensor (FreeMonoidalCategory.of (LFX[x]))))
  have p : (ReadWords.dagger _ (BimCat.bimMonoidalDagger (F := cornerRefFrobenius (corner_one Y.O.res)))).adjoint
      ((FAlphY).rproj (U.tensor (FreeMonoidalCategory.of (LFX[x])))) =
      (FAlphY).rproj (U.tensor (FreeMonoidalCategory.of (LFX[x]))) := by
    simp only [Detectors.Alpha.Realized.rproj, Detectors.LiftDagger.adjoint_comp',
      Detectors.LiftDagger.adjoint_adjoint']
  exact (congrArg Matrix.conjTranspose r).trans (a.symm.trans ((congrArg (copyTransportE Y) p).trans r.symm))

set_option maxHeartbeats 1600000 in
/-- **The transported adjoint passage of the strand through any word `U` of all the shores** (the `K` of the copy
cut): the adjoint of the transported physical cable after the transported range projection of `U` beside the lift. -/
theorem copyTransport_strandPassAdj_core (x : Bool) (U : CopyWords Y) :
    copyTransport Y (copyStrandPassFAdj Y x U) =
      (copyStrandCore Y x U)ᴴ * copyTransport Y (copyStrandPassFAdj Y x U ≫ copyStrandPassF Y x U) := by
  have a := copyTransport_strandAdj Y x U
  have b := congrArg Matrix.conjTranspose (copyTransport_strandPass_core Y x U)
  have c := Matrix.conjTranspose_mul (copyTransport Y (copyStrandPassFAdj Y x U ≫ copyStrandPassF Y x U))
    (copyStrandCore Y x U)
  have d := congrArg ((copyStrandCore Y x U)ᴴ * ·) (copyTransport_strandRange_adj Y x U)
  exact a.trans (b.trans (c.trans d))

end RNatCell

end SymPlGH.Evaluation.Odd.Record
