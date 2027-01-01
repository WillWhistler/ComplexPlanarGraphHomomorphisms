module

public import SymPlGH.Paper.Section17SlidingColourWire
public import SymPlGH.Paper.Section17StepsTables
public import SymPlGH.Evaluation.Structural.AtomLibrary
public import SymPlGH.Evaluation.Ordinary.ClassWeights

/-!
# Lemma 17.14 at the grades of `H`: the tables

The wires of a diagram at the grades of `H` are strings of the unit, the label wire `𝒢` of the grades and the
colour wire. Each is charted in a word of the code alphabet (`GradeChart`): the label wire by the isometry `ι` onto the
code on the pair, the colour wire by the identity of the strand, and tensor products by tensor products. A
*structural map* between charted wires is a map whose image in the words is an actual map of the code alphabet, a
multiple of the read of a diagram (`StructH`). The structural maps contain the maps of the label wire that lead and
join legs (the copy product, the row of ones and the self-passage of `𝒢`), the associators and unitors, and the
grade map (Section 17.3, `gradeMap_structH`); they are natural for the passages of the grades (`structH_hom`), and
they are closed under composition, tensor products, adjoints and scalars.

The *closed diagrams of structural maps* (`ValuedH`) are built from the maps `1 ⊗ f`, `f` structural, by composition,
`⊗_𝒩` and closures of strings of colour wires. Every such diagram is `1 ⊗ f` with `f` structural
(`valuedH_lift`): composition and `⊗_𝒩` of the maps `1 ⊗ f` give `1 ⊗` the composite and the tensor product, and the
closure of `1 ⊗ f` on a string of colour wires is `1 ⊗ tr f`, the trace of an actual map of strands being an actual
scalar (`actual_trace`). So the diagrams with `k` label legs lie on finitely many lines, by the finite raw type of
the code alphabet, and their tables form a scheme of label tables (`tableSchemeH`).

`tables_H` (Lemma 17.14 at the grades of `H`): the tables of these diagrams, for all `k`, belong to one closed family
on the grades whose members with `k` positions lie on finitely many lines, for every `k`, and any two nonzero entries
of a member differ by a root of unity; `tablesC_H` gives the same for the complex tables.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section17GradeWire

open SymPlGH.Evaluation.Ordinary SymPlGH.Evaluation.Structural SymPlGH.Evaluation.Frames
open SymPlGH.Evaluation.Frames.CodeOpeningCoordinates SymPlGH.Evaluation.Frames.CodeOpeningCoordinates.CopyCoordinates
open SymPlGH.FiniteType SymPlGH.Evaluation.Parity SymPlGH.Assembly SymPlGH.Decision.Spaces Word
open SymPlGH.Paper.Section17Steps SymPlGH.Paper.StepsNumbering
open Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Odd.Structure OrderedCoordinateMatrix
open scoped Matrix Kronecker

variable {q : ℕ} {K : Type} [Field K] {ι : K →+* ℂ} {M : Matrix (Fin q) (Fin q) K}
  (L : OrdinaryLift fun x y => ι (M x y)) (hdiag : ∀ a, L.core a a = 1) (scale : L.scale = 1)
  (frt : OrdinaryFRT M)

local notation "Fc" => codeAlphabet (triangleDataOfLift L hdiag) (codePK (liftGrades L frt))
local notation "TP" => gradePassageT L hdiag scale frt
local notation "BC" => gradeCoords L hdiag scale frt
local notation "GF" => gradeFamily L hdiag scale frt
local notation "KI" => codeOpeningInput_of (triangleDataOfLift L hdiag) (liftGrades L frt)
  (gradePassageT L hdiag scale frt) (gradeLaws L hdiag scale frt)

/-! ### Charts of the wires in the words of the code alphabet -/

/-- **A chart of a wire in a word**: an isometry `J` of the wire into the coordinates of the word, whose range
projection `J Jᴴ` is actual, and which carries the passages of the grades through the wire to their passages through
the word. -/
def GradeChart (A : Wire GF) (X : Word Unit) (J : Matrix (Index (Fc).dim X) A.Y ℂ) : Prop :=
  Jᴴ * J = 1 ∧ (Fc).Actual (X := X) (Y := X) (J * Jᴴ) ∧
    CodeFamily.Carrier.Hom A.P ((BC).wordCarrier X) J

/-- The passage of the grades through the empty word is the literal exchange. -/
theorem wordPass_empty_apply (a b : Fin (BC).k) :
    (BC).wordPass .empty ((), a) (b, ()) = if a = b then 1 else 0 := by
  have iso := congrFun (congrFun (BC).iota_isometry a) b
  rw [Matrix.mul_apply] at iso
  simp only [Matrix.conjTranspose_apply, Matrix.one_apply] at iso
  have hc : (TP).c pair .empty = ofEquiv (Equiv.prodComm (Index (Fc).dim pair) Unit) := by
    ext ⟨u, x⟩ ⟨x', u'⟩
    cases u
    cases u'
    rw [Passage.c_empty_right, ofEquiv_apply]
    simp [eq_comm]
  rw [← iso]
  unfold CopyCoordinates.wordPass
  rw [hc]
  simp [Matrix.mul_apply, Fintype.sum_prod_type, ite_and]

theorem gradeChart_unit : GradeChart L hdiag scale frt (Wire.unit GF) .empty (1 : Matrix Unit Unit ℂ) := by
  refine ⟨by simp, ?_, ?_⟩
  · rw [Matrix.conjTranspose_one, Matrix.mul_one]
    exact Alphabet.actual_one (F := Fc) .empty
  · intro s a b
    ext u v
    cases u
    cases v
    simp only [Matrix.mul_apply, Matrix.one_apply, passageBlock, CodeFamily.Carrier.unitC_block,
      Fintype.univ_unit, Finset.sum_singleton, ite_true, mul_one, one_mul]
    show (BC).wordPass .empty ((), a) (b, ()) = _
    refine (wordPass_empty_apply L hdiag scale frt a b).trans ?_
    by_cases h : a = b <;> simp [h] <;> first | rfl | exact h

theorem gradeChart_label : GradeChart L hdiag scale frt (Wire.label GF ()) pair (BC).iota := by
  refine ⟨(BC).iota_isometry, ?_, ?_⟩
  · have h := atom_actual_code (triangleDataOfLift L hdiag) (liftGrades L frt)
    have e : (BC).iota * (BC).iotaᴴ = codePK (liftGrades L frt) := (BC).iota_range
    convert h using 1
    exact e
  · refine CodeFamily.Carrier.hom_of_pass fun _ => ?_
    show (BC).wordPass pair * ((1 : Matrix (Fin (BC).k) (Fin (BC).k) ℂ) ⊗ₖ (BC).iota) =
      ((BC).iota ⊗ₖ (1 : Matrix (Fin (BC).k) (Fin (BC).k) ℂ)) * (BC).selfPassage
    unfold CopyCoordinates.wordPass
    rw [Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one, Matrix.mul_assoc,
      (BC).cross_iotaiota,
      ← Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, Matrix.one_mul, (BC).iota_isometry]

theorem gradeChart_colour : GradeChart L hdiag scale frt (colourWireH L hdiag scale frt) strand
    (1 : Matrix (ColourIdx L hdiag frt) (ColourIdx L hdiag frt) ℂ) := by
  refine ⟨by simp, ?_, CodeFamily.Carrier.Hom.id _⟩
  rw [Matrix.conjTranspose_one, Matrix.mul_one]
  exact Alphabet.actual_one (F := Fc) strand

/-- The passage of the grades through a tensor product of words is the successive passage. -/
theorem wordPass_tensor (X Y : Word Unit) :
    (BC).wordPass (.tensor X Y) = successiveCarrierPassage ((BC).wordPass X) ((BC).wordPass Y) := by
  rw [← (BC).compress_successive_words X Y]
  unfold CopyCoordinates.wordPass
  rw [successiveCarrier_of_hexForward _ _ _ ((TP).hexagon_forward pair X Y)]

theorem gradeChart_tensor {A A' : Wire GF} {X X' : Word Unit} {J : Matrix (Index (Fc).dim X) A.Y ℂ}
    {J' : Matrix (Index (Fc).dim X') A'.Y ℂ} (h : GradeChart L hdiag scale frt A X J)
    (h' : GradeChart L hdiag scale frt A' X' J') :
    GradeChart L hdiag scale frt (A.tensor A') (.tensor X X') (J ⊗ₖ J') := by
  refine ⟨?_, ?_, ?_⟩
  · rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, h.1, h'.1, Matrix.one_kronecker_one]
  · rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul]
    exact h.2.1.tensor h'.2.1
  · have hk := h.2.2.kron h'.2.2
    intro s a b
    have e := hk s a b
    simp only [CodeFamily.Carrier.tensor_pass] at e
    have ep : ((BC).wordCarrier (.tensor X X')).pass s =
        (((BC).wordCarrier X).tensor ((BC).wordCarrier X')).pass s := wordPass_tensor L hdiag scale frt X X'
    rw [ep]
    exact e


/-! ### Structural maps -/

/-- An actual map lies in the span of the generated maps. -/
theorem actual_mem {X Y : Word Unit} {N : Mat (Fc).dim X Y} (h : (Fc).Actual N) : N ∈ (Fc).homSpan X Y := by
  obtain ⟨c, d, rfl⟩ := h
  exact Submodule.smul_mem _ c ((Fc).read_mem d)

/-- **A generated map of words is natural for the passages of the grades through the words.** -/
theorem wordCarrier_hom {X Y : Word Unit} {N : Mat (Fc).dim X Y} (hN : N ∈ (Fc).homSpan X Y) :
    CodeFamily.Carrier.Hom ((BC).wordCarrier X) ((BC).wordCarrier Y) N := by
  refine CodeFamily.Carrier.hom_of_pass fun _ => ?_
  show (BC).wordPass Y * ((1 : Matrix (Fin (BC).k) (Fin (BC).k) ℂ) ⊗ₖ N) =
    (N ⊗ₖ (1 : Matrix (Fin (BC).k) (Fin (BC).k) ℂ)) * (BC).wordPass X
  have nat := (TP).natural_right pair hN
  unfold CopyCoordinates.wordPass
  calc ((1 : Matrix (Index (Fc).dim Y) (Index (Fc).dim Y) ℂ) ⊗ₖ (BC).iotaᴴ) * (TP).c pair Y *
        ((BC).iota ⊗ₖ (1 : Matrix (Index (Fc).dim Y) (Index (Fc).dim Y) ℂ)) *
        ((1 : Matrix (Fin (BC).k) (Fin (BC).k) ℂ) ⊗ₖ N)
      = ((1 : Matrix (Index (Fc).dim Y) (Index (Fc).dim Y) ℂ) ⊗ₖ (BC).iotaᴴ) *
          ((TP).c pair Y * ((1 : Matrix (Index (Fc).dim pair) (Index (Fc).dim pair) ℂ) ⊗ₖ N)) *
          ((BC).iota ⊗ₖ (1 : Matrix (Index (Fc).dim X) (Index (Fc).dim X) ℂ)) := by
        simp only [Matrix.mul_assoc]
        congr 2
        rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul,
          Matrix.one_mul, Matrix.mul_one]
    _ = ((1 : Matrix (Index (Fc).dim Y) (Index (Fc).dim Y) ℂ) ⊗ₖ (BC).iotaᴴ) *
          ((N ⊗ₖ (1 : Matrix (Index (Fc).dim pair) (Index (Fc).dim pair) ℂ)) * (TP).c pair X) *
          ((BC).iota ⊗ₖ (1 : Matrix (Index (Fc).dim X) (Index (Fc).dim X) ℂ)) := by rw [nat]
    _ = _ := by
        simp only [← Matrix.mul_assoc]
        congr 2
        rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul,
          Matrix.one_mul, Matrix.mul_one]

/-- **A structural map** from the wire `A`, charted by `JA` in the word `X`, to the wire `B`, charted by `JB` in
`Y`: its image `JB f JAᴴ` in the words is an actual map of the code alphabet. -/
def StructH (A : Wire GF) (X : Word Unit) (JA : Matrix (Index (Fc).dim X) A.Y ℂ) (B : Wire GF) (Y : Word Unit)
    (JB : Matrix (Index (Fc).dim Y) B.Y ℂ) (f : Matrix B.Y A.Y ℂ) : Prop :=
  GradeChart L hdiag scale frt A X JA ∧ GradeChart L hdiag scale frt B Y JB ∧
    (Fc).Actual (X := X) (Y := Y) (JB * f * JAᴴ)

theorem structH_eq {A B : Wire GF} {X Y : Word Unit} {JA : Matrix (Index (Fc).dim X) A.Y ℂ} {JB : Matrix (Index (Fc).dim Y) B.Y ℂ}
    {f : Matrix B.Y A.Y ℂ} (h : StructH L hdiag scale frt A X JA B Y JB f) :
    f = JBᴴ * (JB * f * JAᴴ) * JA := by
  rw [Matrix.mul_assoc, Matrix.mul_assoc, h.1.1, Matrix.mul_one, ← Matrix.mul_assoc, h.2.1.1, Matrix.one_mul]

/-- **Structural maps are natural for the passages of the grades.** -/
theorem structH_hom {A B : Wire GF} {X Y : Word Unit} {JA : Matrix (Index (Fc).dim X) A.Y ℂ} {JB : Matrix (Index (Fc).dim Y) B.Y ℂ}
    {f : Matrix B.Y A.Y ℂ} (h : StructH L hdiag scale frt A X JA B Y JB f) :
    CodeFamily.Carrier.Hom A.P B.P f := by
  rw [structH_eq L hdiag scale frt h]
  have e := (h.1.2.2.comp (wordCarrier_hom L hdiag scale frt (actual_mem L hdiag frt h.2.2))).comp h.2.1.2.2.adjoint
  simpa only [Matrix.mul_assoc] using e

theorem structH_comp {A B C : Wire GF} {X Y Z : Word Unit} {JA : Matrix (Index (Fc).dim X) A.Y ℂ} {JB : Matrix (Index (Fc).dim Y) B.Y ℂ}
    {JC : Matrix (Index (Fc).dim Z) C.Y ℂ}
    {f : Matrix B.Y A.Y ℂ} {g : Matrix C.Y B.Y ℂ}
    (hf : StructH L hdiag scale frt A X JA B Y JB f) (hg : StructH L hdiag scale frt B Y JB C Z JC g) :
    StructH L hdiag scale frt A X JA C Z JC (g * f) := by
  refine ⟨hf.1, hg.2.1, ?_⟩
  have e : JC * (g * f) * JAᴴ = JC * g * JBᴴ * (JB * f * JAᴴ) := by
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc JBᴴ JB, hf.2.1.1, Matrix.one_mul]
  rw [e]
  exact hf.2.2.comp hg.2.2

theorem structH_kron {A B A' B' : Wire GF} {X Y X' Y' : Word Unit} {JA : Matrix (Index (Fc).dim X) A.Y ℂ}
    {JB : Matrix (Index (Fc).dim Y) B.Y ℂ} {JA' : Matrix (Index (Fc).dim X') A'.Y ℂ} {JB' : Matrix (Index (Fc).dim Y') B'.Y ℂ}
    {f : Matrix B.Y A.Y ℂ} {g : Matrix B'.Y A'.Y ℂ}
    (hf : StructH L hdiag scale frt A X JA B Y JB f) (hg : StructH L hdiag scale frt A' X' JA' B' Y' JB' g) :
    StructH L hdiag scale frt (A.tensor A') (.tensor X X') (JA ⊗ₖ JA') (B.tensor B') (.tensor Y Y') (JB ⊗ₖ JB')
      (f ⊗ₖ g) := by
  refine ⟨gradeChart_tensor L hdiag scale frt hf.1 hg.1, gradeChart_tensor L hdiag scale frt hf.2.1 hg.2.1, ?_⟩
  rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul]
  exact hf.2.2.tensor hg.2.2

theorem structH_adj {A B : Wire GF} {X Y : Word Unit} {JA : Matrix (Index (Fc).dim X) A.Y ℂ} {JB : Matrix (Index (Fc).dim Y) B.Y ℂ}
    {f : Matrix B.Y A.Y ℂ} (hf : StructH L hdiag scale frt A X JA B Y JB f) :
    StructH L hdiag scale frt B Y JB A X JA fᴴ := by
  refine ⟨hf.2.1, hf.1, ?_⟩
  have e : JA * fᴴ * JBᴴ = (JB * f * JAᴴ)ᴴ := by
    simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
  rw [e]
  exact hf.2.2.adjoint

theorem structH_smul {A B : Wire GF} {X Y : Word Unit} {JA : Matrix (Index (Fc).dim X) A.Y ℂ} {JB : Matrix (Index (Fc).dim Y) B.Y ℂ} (r : ℂ)
    {f : Matrix B.Y A.Y ℂ} (hf : StructH L hdiag scale frt A X JA B Y JB f) :
    StructH L hdiag scale frt A X JA B Y JB (r • f) := by
  refine ⟨hf.1, hf.2.1, ?_⟩
  rw [Matrix.mul_smul, Matrix.smul_mul]
  exact hf.2.2.smul r

/-- A map carried by the charts to an actual map is structural. -/
theorem structH_of_range {A B : Wire GF} {X Y : Word Unit} {JA : Matrix (Index (Fc).dim X) A.Y ℂ} {JB : Matrix (Index (Fc).dim Y) B.Y ℂ}
    (hA : GradeChart L hdiag scale frt A X JA) (hB : GradeChart L hdiag scale frt B Y JB)
    {f : Matrix B.Y A.Y ℂ} (G : Mat (Fc).dim X Y) (hG : (Fc).Actual G) (h : JB * f = G * JA) :
    StructH L hdiag scale frt A X JA B Y JB f := by
  refine ⟨hA, hB, ?_⟩
  rw [h, Matrix.mul_assoc]
  exact hA.2.1.comp hG

theorem structH_one {A : Wire GF} {X : Word Unit} {JA : Matrix (Index (Fc).dim X) A.Y ℂ}
    (hA : GradeChart L hdiag scale frt A X JA) : StructH L hdiag scale frt A X JA A X JA 1 :=
  structH_of_range L hdiag scale frt hA hA 1 (Alphabet.actual_one X) (by rw [Matrix.mul_one, Matrix.one_mul])

/-! ### The structural maps of the label wire, the associators and the unitors -/

theorem structH_merge : StructH L hdiag scale frt ((Wire.label GF ()).tensor (Wire.label GF ())) (.tensor pair pair)
    ((BC).iota ⊗ₖ (BC).iota) (Wire.label GF ()) pair (BC).iota
    (SymPlGH.Record.Direct.copyProduct ((GF).X ())) := by
  have hc : SymPlGH.Record.Direct.copyProduct ((GF).X ()) = (BC).coordMul := by
    rw [(BC).coordMul_eq]
    ext a ⟨b, c⟩
    show _ = star (coordinateCopy (C := Fin (BC).k) (b, c) a)
    by_cases h1 : b = a <;> by_cases h2 : c = a <;>
      simp [SymPlGH.Record.Direct.copyProduct, coordinateCopy, h1, h2, eq_comm] <;> simp_all [Prod.ext_iff, eq_comm] <;> tauto
  refine structH_of_range L hdiag scale frt (gradeChart_tensor L hdiag scale frt (gradeChart_label L hdiag scale frt)
    (gradeChart_label L hdiag scale frt)) (gradeChart_label L hdiag scale frt) _
    (atom_actual_mul (triangleDataOfLift L hdiag) (liftGrades L frt)) ?_
  rw [hc]
  exact ((BC).mul_iota).symm

theorem structH_ones : StructH L hdiag scale frt (Wire.label GF ()) pair (BC).iota (Wire.unit GF) .empty
    (1 : Matrix Unit Unit ℂ) (CodeFamily.Carrier.onesRow ((GF).X ())) := by
  have hu : (Fc).Actual (X := .empty) (Y := pair) (KI).unit :=
    phys_basisUnit (triangleDataOfLift L hdiag) (liftGrades L frt)
  refine structH_of_range L hdiag scale frt (gradeChart_label L hdiag scale frt) (gradeChart_unit L hdiag scale frt) _
    hu.adjoint ?_
  have c : (KI).unitᴴ * (BC).iota = (BC).coordUnitᴴ :=
    calc (KI).unitᴴ * (BC).iota = ((BC).iota * (BC).coordUnit)ᴴ * (BC).iota := by rw [(BC).unit_eq_iota]
      _ = (BC).coordUnitᴴ * ((BC).iotaᴴ * (BC).iota) := by rw [Matrix.conjTranspose_mul, Matrix.mul_assoc]
      _ = (BC).coordUnitᴴ := by rw [(BC).iota_isometry, Matrix.mul_one]
  refine (Matrix.one_mul _).trans (Eq.trans ?_ c.symm)
  ext u a
  show (1 : ℂ) = star (1 : ℂ)
  simp

theorem structH_cross : StructH L hdiag scale frt ((Wire.label GF ()).tensor (Wire.label GF ())) (.tensor pair pair)
    ((BC).iota ⊗ₖ (BC).iota) ((Wire.label GF ()).tensor (Wire.label GF ())) (.tensor pair pair)
    ((BC).iota ⊗ₖ (BC).iota) ((GF).cross () ()) :=
  structH_of_range L hdiag scale frt (gradeChart_tensor L hdiag scale frt (gradeChart_label L hdiag scale frt) (gradeChart_label L hdiag scale frt))
    (gradeChart_tensor L hdiag scale frt (gradeChart_label L hdiag scale frt) (gradeChart_label L hdiag scale frt)) _
    (atom_actual_crossing (triangleDataOfLift L hdiag) (liftGrades L frt) pair pair) ((BC).cross_iotaiota).symm

theorem structH_assoc {A₁ A₂ A₃ : Wire GF} {X₁ X₂ X₃ : Word Unit} {J₁ : Matrix (Index (Fc).dim X₁) A₁.Y ℂ}
    {J₂ : Matrix (Index (Fc).dim X₂) A₂.Y ℂ} {J₃ : Matrix (Index (Fc).dim X₃) A₃.Y ℂ}
    (h₁ : GradeChart L hdiag scale frt A₁ X₁ J₁) (h₂ : GradeChart L hdiag scale frt A₂ X₂ J₂)
    (h₃ : GradeChart L hdiag scale frt A₃ X₃ J₃) :
    StructH L hdiag scale frt (A₁.tensor (A₂.tensor A₃)) (.tensor X₁ (.tensor X₂ X₃)) (J₁ ⊗ₖ (J₂ ⊗ₖ J₃))
      ((A₁.tensor A₂).tensor A₃) (.tensor (.tensor X₁ X₂) X₃) ((J₁ ⊗ₖ J₂) ⊗ₖ J₃)
      (CodeFamily.Carrier.assocMat A₁.Y A₂.Y A₃.Y) := by
  have hG := (Alphabet.actual_assoc (F := Fc) X₁ X₂ X₃).adjoint
  rw [ofEquiv_adj] at hG
  refine structH_of_range L hdiag scale frt (gradeChart_tensor L hdiag scale frt h₁ (gradeChart_tensor L hdiag scale frt h₂ h₃))
    (gradeChart_tensor L hdiag scale frt (gradeChart_tensor L hdiag scale frt h₁ h₂) h₃) _ hG ?_
  ext ⟨⟨a, b⟩, c⟩ ⟨x, ⟨y, z⟩⟩
  rw [CodeFamily.Carrier.mul_assocMat_apply, ofEquiv_mul]
  simp [kroneckerMap_apply, mul_assoc]

theorem structH_lunit {A₁ : Wire GF} {X₁ : Word Unit} {J₁ : Matrix (Index (Fc).dim X₁) A₁.Y ℂ}
    (h : GradeChart L hdiag scale frt A₁ X₁ J₁) :
    StructH L hdiag scale frt ((Wire.unit GF).tensor A₁) (.tensor .empty X₁) ((1 : Matrix Unit Unit ℂ) ⊗ₖ J₁)
      A₁ X₁ J₁ (CodeFamily.Carrier.leftUnitorMat A₁.Y) := by
  refine structH_of_range L hdiag scale frt (gradeChart_tensor L hdiag scale frt (gradeChart_unit L hdiag scale frt) h) h _
    (Alphabet.actual_unitL (F := Fc) X₁) ?_
  ext a ⟨u, b⟩
  rw [ofEquiv_mul]
  simp [Matrix.mul_apply, CodeFamily.Carrier.leftUnitorMat, kroneckerMap_apply]

theorem structH_runit {A₁ : Wire GF} {X₁ : Word Unit} {J₁ : Matrix (Index (Fc).dim X₁) A₁.Y ℂ}
    (h : GradeChart L hdiag scale frt A₁ X₁ J₁) :
    StructH L hdiag scale frt (A₁.tensor (Wire.unit GF)) (.tensor X₁ .empty) (J₁ ⊗ₖ (1 : Matrix Unit Unit ℂ))
      A₁ X₁ J₁ (CodeFamily.Carrier.rightUnitorMat A₁.Y) := by
  refine structH_of_range L hdiag scale frt (gradeChart_tensor L hdiag scale frt h (gradeChart_unit L hdiag scale frt)) h _
    (Alphabet.actual_unitR (F := Fc) X₁) ?_
  ext a ⟨b, u⟩
  rw [ofEquiv_mul]
  simp [Matrix.mul_apply, CodeFamily.Carrier.rightUnitorMat, kroneckerMap_apply]



/-! ### The wires of label legs -/

/-- The word of `k` label legs. -/
def lpowWord : ℕ → Word Unit
  | 0 => .empty
  | k + 1 => .tensor (lpowWord k) pair

/-- The chart of `k` label legs, `ι` on every leg. -/
def lpowJ : (k : ℕ) → Matrix (Index (Fc).dim (lpowWord k)) (Lpow GF () k).Y ℂ
  | 0 => (1 : Matrix Unit Unit ℂ)
  | k + 1 => lpowJ k ⊗ₖ (BC).iota

theorem gradeChart_lpow : ∀ k : ℕ, GradeChart L hdiag scale frt (Lpow GF () k) (lpowWord k) (lpowJ L hdiag scale frt k)
  | 0 => gradeChart_unit L hdiag scale frt
  | k + 1 => gradeChart_tensor L hdiag scale frt (gradeChart_lpow k) (gradeChart_label L hdiag scale frt)

theorem structH_onesM : ∀ k : ℕ, StructH L hdiag scale frt (Lpow GF () k) (lpowWord k) (lpowJ L hdiag scale frt k)
    (Wire.unit GF) .empty (1 : Matrix Unit Unit ℂ) (onesM GF () k)
  | 0 => structH_one L hdiag scale frt (gradeChart_unit L hdiag scale frt)
  | k + 1 => by
    have h1 := structH_kron L hdiag scale frt (structH_onesM k) (structH_ones L hdiag scale frt)
    have h2 := structH_lunit L hdiag scale frt (gradeChart_unit L hdiag scale frt)
    have h3 := structH_comp L hdiag scale frt h1 h2
    exact h3

theorem structH_closeM (k : ℕ) : StructH L hdiag scale frt (Lpow GF () k) (lpowWord k) (lpowJ L hdiag scale frt k)
    (Lpow GF () (k + 1)) (lpowWord (k + 1)) (lpowJ L hdiag scale frt (k + 1)) (closeM GF () k) := by
  have h1 := structH_adj L hdiag scale frt (structH_runit L hdiag scale frt (gradeChart_lpow L hdiag scale frt k))
  have h2 := structH_kron L hdiag scale frt (structH_one L hdiag scale frt (gradeChart_lpow L hdiag scale frt k))
    (structH_adj L hdiag scale frt (structH_ones L hdiag scale frt))
  have h3 := structH_comp L hdiag scale frt h1 h2
  exact h3

theorem structH_extLast (q : ℕ) : StructH L hdiag scale frt (Lpow GF () (q + 1)) (lpowWord (q + 1))
    (lpowJ L hdiag scale frt (q + 1)) (Lpow GF () (q + 2)) (lpowWord (q + 2)) (lpowJ L hdiag scale frt (q + 2))
    (extLast GF () q) := by
  have h1 := structH_kron L hdiag scale frt (structH_one L hdiag scale frt (gradeChart_lpow L hdiag scale frt q))
    (structH_adj L hdiag scale frt (structH_merge L hdiag scale frt))
  have h2 := structH_assoc L hdiag scale frt (gradeChart_lpow L hdiag scale frt q) (gradeChart_label L hdiag scale frt)
    (gradeChart_label L hdiag scale frt)
  have h3 := structH_comp L hdiag scale frt h1 h2
  exact h3

theorem structH_swapM (q : ℕ) : StructH L hdiag scale frt (Lpow GF () (q + 2)) (lpowWord (q + 2))
    (lpowJ L hdiag scale frt (q + 2)) (Lpow GF () (q + 2)) (lpowWord (q + 2)) (lpowJ L hdiag scale frt (q + 2))
    (swapM GF () q) := by
  have ha := structH_assoc L hdiag scale frt (gradeChart_lpow L hdiag scale frt q) (gradeChart_label L hdiag scale frt)
    (gradeChart_label L hdiag scale frt)
  have hc := structH_kron L hdiag scale frt (structH_one L hdiag scale frt (gradeChart_lpow L hdiag scale frt q))
    (structH_cross L hdiag scale frt)
  have h1 := structH_comp L hdiag scale frt hc ha
  have h2 := structH_comp L hdiag scale frt (structH_adj L hdiag scale frt ha) h1
  exact h2

theorem structH_extM : ∀ (q : ℕ) (p : Fin q), StructH L hdiag scale frt (Lpow GF () q) (lpowWord q)
    (lpowJ L hdiag scale frt q) (Lpow GF () (q + 1)) (lpowWord (q + 1)) (lpowJ L hdiag scale frt (q + 1))
    (extM GF () q p)
  | 0, p => p.elim0
  | q + 1, p => by
    unfold extM
    split_ifs with h
    · exact structH_extLast L hdiag scale frt q
    · have h1 := structH_kron L hdiag scale frt (structH_extM q (p.castPred h))
        (structH_one L hdiag scale frt (gradeChart_label L hdiag scale frt))
      have h2 := structH_comp L hdiag scale frt h1 (structH_swapM L hdiag scale frt q)
      exact h2

theorem structH_relabelM (q : ℕ) : ∀ (k : ℕ) (idx : Fin k → Fin q), StructH L hdiag scale frt (Lpow GF () q)
    (lpowWord q) (lpowJ L hdiag scale frt q) (Lpow GF () k) (lpowWord k) (lpowJ L hdiag scale frt k)
    (relabelM GF () q k idx)
  | 0, _ => structH_onesM L hdiag scale frt q
  | k + 1, idx => by
    have h1 := structH_kron L hdiag scale frt (structH_relabelM q k (Fin.init idx))
      (structH_one L hdiag scale frt (gradeChart_label L hdiag scale frt))
    have h2 := structH_comp L hdiag scale frt (structH_extM L hdiag scale frt q (idx (Fin.last k))) h1
    exact h2

theorem structH_reassocM (b : ℕ) : ∀ a : ℕ, StructH L hdiag scale frt (Lpow GF () (b + a)) (lpowWord (b + a))
    (lpowJ L hdiag scale frt (b + a)) ((Lpow GF () b).tensor (Lpow GF () a)) (.tensor (lpowWord b) (lpowWord a))
    (lpowJ L hdiag scale frt b ⊗ₖ lpowJ L hdiag scale frt a) (reassocM GF () b a)
  | 0 => by
    have h := structH_adj L hdiag scale frt (structH_runit L hdiag scale frt (gradeChart_lpow L hdiag scale frt b))
    exact h
  | a + 1 => by
    have h1 := structH_kron L hdiag scale frt (structH_reassocM b a)
      (structH_one L hdiag scale frt (gradeChart_label L hdiag scale frt))
    have h2 := structH_adj L hdiag scale frt (structH_assoc L hdiag scale frt (gradeChart_lpow L hdiag scale frt b)
      (gradeChart_lpow L hdiag scale frt a) (gradeChart_label L hdiag scale frt))
    have h3 := structH_comp L hdiag scale frt h1 h2
    exact h3


/-! ### Closing strings of strands: the trace of an actual map is an actual scalar -/

/-- A string of strands. -/
inductive StrandStr : Word Unit → Prop
  | strand : StrandStr strand
  | tensor {X Y : Word Unit} : StrandStr X → StrandStr Y → StrandStr (.tensor X Y)

/-- The partial trace over the last string `X`: `ptr N (w, w') = ∑_x N((w, x), (w', x))`. -/
def ptrM {W X : Word Unit} (N : Mat (Fc).dim (.tensor W X) (.tensor W X)) : Mat (Fc).dim W W :=
  Matrix.of fun w w' => ∑ x : Index (Fc).dim X, N (w, x) (w', x)

/-- The cup of the strand. -/
def strandCupH : Mat (Fc).dim .empty (.tensor strand strand) := Matrix.of fun p _ => if p.1 = p.2 then 1 else 0

theorem actual_strandCupH : (Fc).Actual (strandCupH L hdiag frt) :=
  atom_actual_cup (triangleDataOfLift L hdiag) (liftGrades L frt)

theorem ptr_strand {W : Word Unit} (N : Mat (Fc).dim (.tensor W strand) (.tensor W strand)) :
    ptrM L hdiag frt N = ofEquiv (Equiv.prodUnique (Index (Fc).dim W) Unit) *
      ((1 : Mat (Fc).dim W W) ⊗ₖ (strandCupH L hdiag frt)ᴴ) *
      ofEquiv (Equiv.prodAssoc (Index (Fc).dim W) (Index (Fc).dim strand) (Index (Fc).dim strand)) *
      (N ⊗ₖ (1 : Mat (Fc).dim strand strand)) *
      ofEquiv (Equiv.prodAssoc (Index (Fc).dim W) (Index (Fc).dim strand) (Index (Fc).dim strand)).symm *
      ((1 : Mat (Fc).dim W W) ⊗ₖ strandCupH L hdiag frt) *
      ofEquiv (Equiv.prodUnique (Index (Fc).dim W) Unit).symm := by
  ext w w'
  simp [ptrM, strandCupH, Matrix.mul_apply, kroneckerMap_apply, Fintype.sum_prod_type, Matrix.one_apply,
    Matrix.conjTranspose_apply]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_eq_single w (fun b _ hb => by simp [Ne.symm hb]) (by simp)]
  simp

theorem ptr_tensor {W X₁ X₂ : Word Unit} (N : Mat (Fc).dim (.tensor W (.tensor X₁ X₂)) (.tensor W (.tensor X₁ X₂))) :
    ptrM L hdiag frt N = ptrM L hdiag frt (W := W) (X := X₁) (ptrM L hdiag frt (W := .tensor W X₁) (X := X₂)
      ((ofEquiv (Equiv.prodAssoc (Index (Fc).dim W) (Index (Fc).dim X₁) (Index (Fc).dim X₂)))ᴴ * N *
        ofEquiv (Equiv.prodAssoc (Index (Fc).dim W) (Index (Fc).dim X₁) (Index (Fc).dim X₂)))) := by
  ext w w'
  rw [ofEquiv_adj, ofEquiv_mul, mul_ofEquiv]
  simp [ptrM, Fintype.sum_prod_type, Matrix.submatrix_apply]

theorem actual_ptr : ∀ {X : Word Unit}, StrandStr X → ∀ {W : Word Unit}
    {N : Mat (Fc).dim (.tensor W X) (.tensor W X)}, (Fc).Actual N → (Fc).Actual (ptrM L hdiag frt N)
  | _, .strand, W, N, hN => by
    rw [ptr_strand]
    have hR := (Alphabet.actual_assoc (F := Fc) W strand strand).comp
      (((Alphabet.actual_one (F := Fc) W).tensor (actual_strandCupH L hdiag frt).adjoint).comp
        (Alphabet.actual_unitR (F := Fc) W))
    have hU := (Alphabet.actual_unitR (F := Fc) W).adjoint
    rw [ofEquiv_adj] at hU
    have hA := (Alphabet.actual_assoc (F := Fc) W strand strand).adjoint
    rw [ofEquiv_adj] at hA
    have hL := (hU.comp ((Alphabet.actual_one (F := Fc) W).tensor (actual_strandCupH L hdiag frt))).comp hA
    have h := (hL.comp (hN.tensor (Alphabet.actual_one (F := Fc) strand))).comp hR
    simpa only [Matrix.mul_assoc] using h
  | _, .tensor (X := X₁) (Y := X₂) h₁ h₂, W, N, hN => by
    rw [ptr_tensor]
    have hA := Alphabet.actual_assoc (F := Fc) W X₁ X₂
    have hh : (Fc).Actual (X := .tensor (.tensor W X₁) X₂) (Y := .tensor (.tensor W X₁) X₂) ((ofEquiv (Equiv.prodAssoc (Index (Fc).dim W) (Index (Fc).dim X₁)
        (Index (Fc).dim X₂)))ᴴ * N * ofEquiv (Equiv.prodAssoc (Index (Fc).dim W) (Index (Fc).dim X₁)
        (Index (Fc).dim X₂))) := by
      have := (hA.comp hN).comp hA.adjoint
      simpa only [Matrix.mul_assoc] using this
    exact actual_ptr h₁ (actual_ptr h₂ hh)

/-- **The trace of an actual map of a string of strands is an actual scalar.** -/
theorem actual_trace {X : Word Unit} (hX : StrandStr X) {N : Mat (Fc).dim X X} (hN : (Fc).Actual N) :
    (Fc).Actual (X := .empty) (Y := .empty) (N.trace • (1 : Matrix Unit Unit ℂ)) := by
  have hU := Alphabet.actual_unitL (F := Fc) X
  have h := actual_ptr L hdiag frt hX (W := .empty) ((hU.comp hN).comp hU.adjoint)
  convert h using 1
  ext u u'
  rw [ofEquiv_adj, ofEquiv_mul, mul_ofEquiv]
  simp [ptrM, Matrix.trace, Matrix.submatrix_apply]

/-! ### Closed diagrams of structural maps -/

/-- **A string of colour wires**, charted in a string of strands by the identity. -/
inductive ColourStr : (A : Wire GF) → (X : Word Unit) → Matrix (Index (Fc).dim X) A.Y ℂ → Prop
  | colour : ColourStr (colourWireH L hdiag scale frt) strand (1 : Matrix (ColourIdx L hdiag frt) (ColourIdx L hdiag frt) ℂ)
  | tensor {A A' : Wire GF} {X X' : Word Unit} {J : Matrix (Index (Fc).dim X) A.Y ℂ}
      {J' : Matrix (Index (Fc).dim X') A'.Y ℂ} :
      ColourStr A X J → ColourStr A' X' J' → ColourStr (A.tensor A') (.tensor X X') (J ⊗ₖ J')

theorem colourStr_props {A : Wire GF} {X : Word Unit} {J : Matrix (Index (Fc).dim X) A.Y ℂ}
    (h : ColourStr L hdiag scale frt A X J) : StrandStr X ∧ J * Jᴴ = 1 := by
  induction h with
  | colour => exact ⟨.strand, by simp⟩
  | tensor _ _ ih ih' =>
    refine ⟨.tensor ih.1 ih'.1, ?_⟩
    rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, ih.2, ih'.2, Matrix.one_kronecker_one]

/-- **The closure of a structural map of a string of colour wires is a structural scalar.** -/
theorem structH_closure {A : Wire GF} {X : Word Unit} {J : Matrix (Index (Fc).dim X) A.Y ℂ}
    (hA : ColourStr L hdiag scale frt A X J) {f : Matrix A.Y A.Y ℂ} (hf : StructH L hdiag scale frt A X J A X J f) :
    StructH L hdiag scale frt (Wire.unit GF) .empty (1 : Matrix Unit Unit ℂ) (Wire.unit GF) .empty
      (1 : Matrix Unit Unit ℂ) (f.trace • (1 : Matrix Unit Unit ℂ)) := by
  refine ⟨gradeChart_unit L hdiag scale frt, gradeChart_unit L hdiag scale frt, ?_⟩
  have ht : f.trace = (J * f * Jᴴ).trace := by
    rw [Matrix.mul_assoc, Matrix.trace_mul_comm, Matrix.mul_assoc, hf.1.1, Matrix.mul_one]
  rw [Matrix.conjTranspose_one, Matrix.mul_one, Matrix.one_mul, ht]
  exact actual_trace L hdiag frt (colourStr_props L hdiag scale frt hA).1 hf.2.2

variable (n : ℕ)

local notation "OP" => CodeFamily.regularProjection (gradeFamily L hdiag scale frt) () n

/-- **The closed diagrams of structural maps** at the grades of `H`: built from the maps `1 ⊗ f`, `f` structural,
by composition, `⊗_𝒩` and closures of strings of colour wires. -/
inductive ValuedH : (A : Wire GF) → (X : Word Unit) → Matrix (Index (Fc).dim X) A.Y ℂ → (B : Wire GF) →
    (Y : Word Unit) → Matrix (Index (Fc).dim Y) B.Y ℂ → MapN GF () n A B → Prop
  | lift {A B : Wire GF} {X Y : Word Unit} {JA : Matrix (Index (Fc).dim X) A.Y ℂ}
      {JB : Matrix (Index (Fc).dim Y) B.Y ℂ} (f : Matrix B.Y A.Y ℂ) :
      StructH L hdiag scale frt A X JA B Y JB f → ValuedH A X JA B Y JB (OP ⊗ₖ f)
  | comp {A B C : Wire GF} {X Y Z : Word Unit} {JA : Matrix (Index (Fc).dim X) A.Y ℂ}
      {JB : Matrix (Index (Fc).dim Y) B.Y ℂ} {JC : Matrix (Index (Fc).dim Z) C.Y ℂ}
      {T : MapN GF () n A B} {T' : MapN GF () n B C} :
      ValuedH A X JA B Y JB T → ValuedH B Y JB C Z JC T' → ValuedH A X JA C Z JC (T' * T)
  | tensor {A B A' B' : Wire GF} {X Y X' Y' : Word Unit} {JA : Matrix (Index (Fc).dim X) A.Y ℂ}
      {JB : Matrix (Index (Fc).dim Y) B.Y ℂ} {JA' : Matrix (Index (Fc).dim X') A'.Y ℂ}
      {JB' : Matrix (Index (Fc).dim Y') B'.Y ℂ} {T : MapN GF () n A B} {T' : MapN GF () n A' B'} :
      ValuedH A X JA B Y JB T → ValuedH A' X' JA' B' Y' JB' T' →
      ValuedH (A.tensor A') (.tensor X X') (JA ⊗ₖ JA') (B.tensor B') (.tensor Y Y') (JB ⊗ₖ JB') (tensorN () n T T')
  | closure {A : Wire GF} {X : Word Unit} {J : Matrix (Index (Fc).dim X) A.Y ℂ} {T : MapN GF () n A A} :
      ColourStr L hdiag scale frt A X J → ValuedH A X J A X J T →
      ValuedH (Wire.unit GF) .empty (1 : Matrix Unit Unit ℂ) (Wire.unit GF) .empty (1 : Matrix Unit Unit ℂ)
        (closureM () n T)

theorem liftO_comp {A B C : Wire GF} (f : Matrix B.Y A.Y ℂ) (g : Matrix C.Y B.Y ℂ) :
    (OP ⊗ₖ g) * (OP ⊗ₖ f) = OP ⊗ₖ (g * f) := by
  rw [← Matrix.mul_kronecker_mul, (GF).regularProjection_idem () n]

theorem liftO_tensor {A B A' B' : Wire GF} (f : Matrix B.Y A.Y ℂ) (g : Matrix B'.Y A'.Y ℂ) :
    tensorN () n (A := A) (B := B) (A' := A') (B' := B') (OP ⊗ₖ f) (OP ⊗ₖ g) = OP ⊗ₖ (f ⊗ₖ g) := by
  rw [toMap_lift GF () n f, toMap_lift GF () n g,
    toMap_tensor GF () n (liftT GF () n f) (liftT GF () n g) (fun _ _ => inN_smul GF () n _ (inN_unit GF () n)),
    toMap_lift GF () n (A := A.tensor A') (B := B.tensor B') (f ⊗ₖ g)]
  congr 1
  funext p q
  simp only [tensorT, liftT]
  rw [Finset.sum_eq_single q.1]
  · simp only [pv_smul GF () n, pv_one GF () n, ↓reduceIte]
    rw [prod_smul_l GF () n, prod_smul_r GF () n, prod_unit GF () n _ (inN_unit GF () n), smul_smul, kroneckerMap_apply, mul_comm]
  · intro c _ hc
    simp only [pv_smul GF () n, pv_one GF () n, hc, ↓reduceIte, smul_zero, prod_zero_l GF () n]
  · simp

theorem liftO_closure {A : Wire GF} (f : Matrix A.Y A.Y ℂ) :
    closureM () n (L := A) (OP ⊗ₖ f) = OP ⊗ₖ (f.trace • (1 : Matrix Unit Unit ℂ)) := by
  rw [toMap_lift GF () n f, toMap_closure GF () n,
    toMap_lift GF () n (A := Wire.unit GF) (B := Wire.unit GF) (f.trace • (1 : Matrix Unit Unit ℂ))]
  congr 1
  funext a b
  simp [closureT, liftT, Matrix.trace, Finset.sum_smul]

/-- **Every closed diagram of structural maps is `1 ⊗ f` with `f` structural.** -/
theorem valuedH_lift {A B : Wire GF} {X Y : Word Unit} {JA : Matrix (Index (Fc).dim X) A.Y ℂ}
    {JB : Matrix (Index (Fc).dim Y) B.Y ℂ} {T : MapN GF () n A B} (h : ValuedH L hdiag scale frt n A X JA B Y JB T) :
    ∃ f, StructH L hdiag scale frt A X JA B Y JB f ∧ T = OP ⊗ₖ f := by
  induction h with
  | lift f hf => exact ⟨f, hf, rfl⟩
  | comp _ _ ih ih' =>
    obtain ⟨f, hf, rfl⟩ := ih
    obtain ⟨g, hg, rfl⟩ := ih'
    exact ⟨g * f, structH_comp L hdiag scale frt hf hg, liftO_comp L hdiag scale frt n f g⟩
  | tensor _ _ ih ih' =>
    obtain ⟨f, hf, rfl⟩ := ih
    obtain ⟨g, hg, rfl⟩ := ih'
    exact ⟨f ⊗ₖ g, structH_kron L hdiag scale frt hf hg, liftO_tensor L hdiag scale frt n f g⟩
  | closure hA _ ih =>
    obtain ⟨f, hf, rfl⟩ := ih
    exact ⟨_, structH_closure L hdiag scale frt hA hf, liftO_closure L hdiag scale frt n f⟩


/-! ### The grade map is structural -/

/-- **The grade map `γ ⊗ y ↦ P_γ y` is structural** (Section 17.3): it is `√d` times the reader of the code
restricted to the label wire. -/
theorem gradeMap_structH : StructH L hdiag scale frt ((Wire.label GF ()).tensor (colourWireH L hdiag scale frt))
    (.tensor pair strand) ((BC).iota ⊗ₖ (1 : Matrix (ColourIdx L hdiag frt) (ColourIdx L hdiag frt) ℂ))
    (colourWireH L hdiag scale frt) strand (1 : Matrix (ColourIdx L hdiag frt) (ColourIdx L hdiag frt) ℂ)
    (gradeMap L hdiag scale frt).θ := by
  have hG := (atom_actual_reader (triangleDataOfLift L hdiag) (liftGrades L frt)).smul
    ((Real.sqrt (liftGrades L frt).d : ℂ))
  refine structH_of_range L hdiag scale frt
    (gradeChart_tensor L hdiag scale frt (gradeChart_label L hdiag scale frt) (gradeChart_colour L hdiag scale frt))
    (gradeChart_colour L hdiag scale frt) _ hG ?_
  have hd := sqrt_d_ne_zero (liftGrades L frt)
  have hr := atomReader_eq (triangleDataOfLift L hdiag) (liftGrades L frt) TP (gradeLaws L hdiag scale frt)
  refine (Matrix.one_mul _).trans ?_
  ext y ⟨j, y'⟩
  rw [Matrix.smul_mul]
  show _ = ((Real.sqrt (liftGrades L frt).d : ℂ) • (BC).readerCoord) y (j, y')
  rw [hr]
  show atomAt (triangleDataOfLift L hdiag) (liftGrades L frt) TP (gradeLaws L hdiag scale frt) j y y' =
    (Real.sqrt (liftGrades L frt).d : ℂ) * (((Real.sqrt (liftGrades L frt).d : ℂ))⁻¹ *
      atomAt (triangleDataOfLift L hdiag) (liftGrades L frt) TP (gradeLaws L hdiag scale frt) j y y')
  rw [← mul_assoc, mul_inv_cancel₀ hd, one_mul]

/-! ### The scheme of label tables at the grades of `H` -/

/-- **The closed diagrams of structural maps with `k` label legs**, led to the left side. -/
def TablesDg (k : ℕ) (D : MapN GF () n (Lpow GF () k) (Wire.unit GF)) : Prop :=
  ValuedH L hdiag scale frt n (Lpow GF () k) (lpowWord k) (lpowJ L hdiag scale frt k) (Wire.unit GF) .empty
    (1 : Matrix Unit Unit ℂ) D

include scale in
/-- The actual maps between two words lie on finitely many lines (finite raw type of the code alphabet). -/
theorem actual_rays_finite (X Y : Word Unit) :
    (projectiveRay ℂ '' {G : Mat (Fc).dim X Y | (Fc).Actual G}).Finite := by
  refine ((liftCode_finiteRawType L hdiag scale frt X Y).insert ⊥).subset ?_
  rintro _ ⟨G, ⟨c, d, rfl⟩, rfl⟩
  by_cases hc : c = 0
  · left
    rw [hc, zero_smul, SymPlGH.projectiveRay_zero]
  · right
    rw [SymPlGH.projectiveRay_smul_nonzero ℂ c hc]
    exact ⟨_, ⟨d, rfl⟩, rfl⟩

theorem tablesDg_good (k : ℕ) (D : MapN GF () n (Lpow GF () k) (Wire.unit GF)) (hD : TablesDg L hdiag scale frt n k D) :
    GoodMap GF () n D := by
  obtain ⟨f, hf, rfl⟩ := valuedH_lift L hdiag scale frt n hD
  exact ⟨liftT GF () n f, good_lift GF () n _ _ f (structH_hom L hdiag scale frt hf), toMap_lift GF () n f⟩

theorem tablesDg_ones (k : ℕ) : TablesDg L hdiag scale frt n k (OP ⊗ₖ onesM GF () k) :=
  ValuedH.lift _ (structH_onesM L hdiag scale frt k)

theorem tablesDg_rel (k l : ℕ) (D : MapN GF () n (Lpow GF () k) (Wire.unit GF)) (index : Fin k → Fin l)
    (hD : TablesDg L hdiag scale frt n k D) :
    TablesDg L hdiag scale frt n l (D * (OP ⊗ₖ relabelM GF () l k index)) := by
  have h := ValuedH.comp (ValuedH.lift _ (structH_relabelM L hdiag scale frt l k index)) hD
  exact h

theorem tablesDg_sbs (a b : ℕ) (D : MapN GF () n (Lpow GF () a) (Wire.unit GF))
    (E : MapN GF () n (Lpow GF () b) (Wire.unit GF)) (hD : TablesDg L hdiag scale frt n a D)
    (hE : TablesDg L hdiag scale frt n b E) : TablesDg L hdiag scale frt n (b + a) (sbsM () n D E) := by
  have h1 := ValuedH.lift (n := n) _ (structH_lunit L hdiag scale frt (gradeChart_lpow L hdiag scale frt a))
  have h2 := ValuedH.comp h1 hD
  have h3 := ValuedH.tensor hE
    (ValuedH.lift (n := n) _ (structH_one L hdiag scale frt (gradeChart_lpow L hdiag scale frt a)))
  have h4 := ValuedH.comp h3 h2
  have h5 := ValuedH.comp (ValuedH.lift (n := n) _ (structH_reassocM L hdiag scale frt b a)) h4
  exact h5

theorem tablesDg_close (k : ℕ) (D : MapN GF () n (Lpow GF () (k + 1)) (Wire.unit GF))
    (hD : TablesDg L hdiag scale frt n (k + 1) D) :
    TablesDg L hdiag scale frt n k (D * (OP ⊗ₖ closeM GF () k)) := by
  have h := ValuedH.comp (ValuedH.lift _ (structH_closeM L hdiag scale frt k)) hD
  exact h

/-- **The closed diagrams with `k` label legs lie on finitely many lines**, for every `k`. -/
theorem tablesDg_rays_finite (k : ℕ) :
    (projectiveRay ℂ '' {T | TablesDg L hdiag scale frt n k T}).Finite := by
  let Φ : Mat (Fc).dim (lpowWord k) .empty →ₗ[ℂ] MapN GF () n (Lpow GF () k) (Wire.unit GF) :=
    { toFun := fun G => OP ⊗ₖ ((1 : Matrix Unit Unit ℂ)ᴴ * G * lpowJ L hdiag scale frt k)
      map_add' := fun G G' => by rw [Matrix.mul_add, Matrix.add_mul, Matrix.kronecker_add]
      map_smul' := fun c G => by rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.kronecker_smul]; rfl }
  refine (finite_rays_image Φ (actual_rays_finite L hdiag scale frt (lpowWord k) .empty)).subset ?_
  rintro _ ⟨T, hT, rfl⟩
  obtain ⟨f, hf, rfl⟩ := valuedH_lift L hdiag scale frt n hT
  refine ⟨OP ⊗ₖ f, ⟨_, hf.2.2, ?_⟩, rfl⟩
  show OP ⊗ₖ ((1 : Matrix Unit Unit ℂ)ᴴ * ((1 : Matrix Unit Unit ℂ) * f * (lpowJ L hdiag scale frt k)ᴴ) *
    lpowJ L hdiag scale frt k) = OP ⊗ₖ f
  rw [← structH_eq L hdiag scale frt hf]

/-- **The scheme of label tables at the grades of `H`** (Section 13.8): the closed diagrams of structural maps
with `k` label legs, valued at the boundary of `k` legs, read by their tables at the base point `e`. -/
abbrev tableSchemeH (full : Fintype.card (liftGrades L frt).A = n + 2) (e : (Fin (n + 2) → (GF).X ()) → ℂ)
    (he : BasePoint GF () n e) : SymPlGH.Paper.LabelTables.LabelTableScheme (n + 2) :=
  tableSchemeOf GF () n (by rw [card_grades, full]) e he (TablesDg L hdiag scale frt n)
    (tablesDg_good L hdiag scale frt n) (tablesDg_ones L hdiag scale frt n) (tablesDg_rel L hdiag scale frt n)
    (tablesDg_sbs L hdiag scale frt n) (tablesDg_close L hdiag scale frt n)
    (tablesDg_rays_finite L hdiag scale frt n)

/-- **Lemma 17.14 (tables), at the grades of `H`.** With `|Γ| = n + 2` grades, let `e` be a base point. The tables
at `e` of the closed diagrams of structural maps and grade maps with `k` label legs on the label wire of the grades,
led to the left side, for all `k`, belong to one closed family on the grades (with values in the number field of a
presentation, through `κ`); its members with `k` positions lie on finitely many lines, for every `k`; and any two
nonzero entries of a member differ by a root of unity. -/
theorem tables_H_core (full : Fintype.card (liftGrades L frt).A = n + 2) (e : (Fin (n + 2) → (GF).X ()) → ℂ)
    (he : BasePoint GF () n e) (P : SymPlGH.Statement.Presentation (n + 2)) (κ : P.K →+* ℂ) :
    (∀ (k : ℕ) (D : MapN GF () n (Lpow GF () k) (Wire.unit GF)), TablesDg L hdiag scale frt n k D →
      ∀ f : (Fin k → Fin (n + 2)) → P.K, (∀ t, κ (f t) = table () n e D t) →
        f ∈ ((tableSchemeH L hdiag scale frt n full e he).family P κ).functions k) ∧
    (∀ k, (projectiveRay P.K '' ((tableSchemeH L hdiag scale frt n full e he).family P κ).functions k).Finite) ∧
    (∀ (k : ℕ) (f : (Fin k → Fin (n + 2)) → P.K),
      f ∈ ((tableSchemeH L hdiag scale frt n full e he).family P κ).functions k →
      ∀ a b, f a ≠ 0 → f b ≠ 0 → ∃ j : ℕ, 0 < j ∧ (f b / f a) ^ j = 1) := by
  set S := tableSchemeH L hdiag scale frt n full e he
  refine ⟨fun k D hD f hf => (S.mem_family_iff P κ k f).mpr ⟨⟨D, hD⟩, hf⟩,
    fun k => S.family_rays_finite P κ k, fun k f hf a b ha hb => ?_⟩
  obtain ⟨R, hR⟩ := SymPlGH.Evaluation.Summation.exists_finite_ratios (S.family P κ)
    (S.family_rays_finite P κ ((n + 2) * (n + 2)))
  have pow_mem : ∀ j : ℕ, (fun x => f x ^ j) ∈ (S.family P κ).functions k := by
    intro j
    induction j with
    | zero => simpa using (S.family P κ).one k
    | succ j ih => simpa [pow_succ] using (S.family P κ).mul ih hf
  refine root_of_unity_of_pow_mem R (div_ne_zero hb ha) fun j => ?_
  have := hR k _ (pow_mem j) a b (pow_ne_zero _ ha)
  simpa [div_pow] using this

/-- **Lemma 17.14 at the grades of `H`, for the complex tables.** With `|Γ| = n + 2` grades and a base point `e`,
the tables at `e` of the closed diagrams of structural maps and grade maps with `k` label legs are the complex
tables of the scheme `tableSchemeH`; at every `k` they lie on finitely many lines; and any two nonzero entries of
such a table differ by a root of unity. -/
theorem tablesC_H (full : Fintype.card (liftGrades L frt).A = n + 2) (e : (Fin (n + 2) → (GF).X ()) → ℂ)
    (he : BasePoint GF () n e) :
    (∀ (k : ℕ) (D : MapN GF () n (Lpow GF () k) (Wire.unit GF)), TablesDg L hdiag scale frt n k D →
      table () n e D ∈ Set.range ((tableSchemeH L hdiag scale frt n full e he).tableC k)) ∧
    (∀ k, (projectiveRay ℂ '' Set.range ((tableSchemeH L hdiag scale frt n full e he).tableC k)).Finite) ∧
    (∀ (k : ℕ) (D : MapN GF () n (Lpow GF () k) (Wire.unit GF)), TablesDg L hdiag scale frt n k D →
      ∀ a b, table () n e D a ≠ 0 → table () n e D b ≠ 0 →
        ∃ j : ℕ, 0 < j ∧ (table () n e D a / table () n e D b) ^ j = 1) := by
  set S := tableSchemeH L hdiag scale frt n full e he
  refine ⟨fun k D hD => ⟨⟨D, hD⟩, rfl⟩, fun k => S.tableC_rays_finite k, fun k D hD a b ha hb => ?_⟩
  let T : (Fin k → Fin (n + 2)) → ℂ := S.tableC k ⟨D, hD⟩
  have hpowers : ∀ j : ℕ, T ^ (j + 1) ∈ Set.range (S.tableC k) := by
    intro j
    induction j with
    | zero => exact ⟨⟨D, hD⟩, by simp [T]⟩
    | succ j ih =>
      obtain ⟨D', hD'⟩ := ih
      obtain ⟨F', hF'⟩ := S.product D' ⟨D, hD⟩
      refine ⟨F', ?_⟩
      show S.read k (S.value k F') = _
      rw [hF', pow_succ]
      funext t
      show S.tableC k D' t * T t = _
      rw [hD']
      rfl
  exact SymPlGH.finite_power_tables_nonzero_entry_ratio_has_finite_order (Set.range (S.tableC k))
    (S.tableC_rays_finite k) T id 1 Nat.one_pos (fun j => T ^ (j + 1)) hpowers
    (fun j t => by simp only [id_eq, mul_one, Pi.pow_apply]) ha hb

end SymPlGH.Paper.Section17GradeWire
