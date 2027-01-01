module

public import SymPlGH.Evaluation.Odd.Record.CellJ.CellJFine
public import SymPlGH.Evaluation.Odd.Record.CellJ.CellJCross
public import SymPlGH.Evaluation.Odd.Record.FineCutOpening
public import SymPlGH.Evaluation.Odd.Fine.WordOpening

@[expose] public section

attribute [local simp] Function.swap

/-!
# The comparison code of a fine cut on the carriers (Lemmas 13.19 and 15.17)

Lemma 15.17 (the product, the unit and the range of the comparison code; the vacuum and its loop projection),
Lemma 13.19 (the opening of carriers and of natural maps), Lemmas 15.16 and 15.17 (the opening of `P_DD` is `∑_a Π_a ⊗
Π_(-a)`; the vacuum position `0` is the opening of `P_0`).

At a fine cut every ingredient of the comparison code opens a natural map of the carriers of the fine strands
(`FineCut.Op`, the openings of `Fine.Opens` at the cut):

* the products and units of the opened strands open the COPY product and the column of ones (`opens_mul`,
  `opens_unit`), the opened exchanges open `d.F.exchange` (`opens_exch`), the vacuum readers open the vacuum projections
  (`opens_vac`), and the total-zero pairs of the strands open the total-zero projections `P_DD` (`opens_strandPair`);
* hence the host product and unit, the passages of the strands through every word and the host cables, the
  total-zero projection of two host letters (the twist-conjugate of the two `P_DD`, `CutStrands.totalZero_twist`), the
  vacuum and its loop projection (`CutVacuumCentre.loopProjH_formula`), the range `J′`, the product and the unit of
  the comparison code open the carrier maps `cHostMul`, …, `cJMul`, `cJUnit` built from these five natural matrices by
  the same formulas.

The opening at a fine cut being faithful, **the laws of the comparison code hold on the carriers**: the product is
associative (`cJMul_assoc`), keeps the range (`cJUncutRange_pairMul`), and the unit is a two-sided unit on the range
(`cJUnit_mul`, `mul_cJUnit`), with the unit in the range (`cJUnit_range`).
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Fine

open CategoryTheory MonoidalCategory Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.TwoSorted
  SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Chains
  SymPlGH.Decision.Spaces SymPlGH.Decision.Spaces.Pair SymPlGH.Even.Record
open scoped Kronecker

attribute [local instance] StrandComponent.positionGroup

section AtomCores

variable {C : Type*} [Category C] [MonoidalCategory C]

/-- An equality of maps written as an atom core with identity ends. -/
theorem atomCore_id {X Z : C} {f g : X ⟶ Z} (h : f = g) : f ≫ 𝟙 Z = 𝟙 X ≫ g := by
  rw [h, Category.comp_id, Category.id_comp]

/-- A factorisation `f = u ≫ g` written as an atom core with an identity at the target. -/
theorem atomCore_unit {X W Z : C} {f : X ⟶ Z} {u : X ⟶ W} {g : W ⟶ Z} (h : f = u ≫ g) : f ≫ 𝟙 Z = u ≫ g := by
  rw [h, Category.comp_id]

/-- A factorisation `f = u ≫ g` from a tensor product written as an atom core with the identity of the tensor product
at the source. -/
theorem atomCore_mul {X Y W Z : C} {f : X ⊗ Y ⟶ Z} {u : X ⊗ Y ⟶ W} {g : W ⟶ Z} (h : f = u ≫ g) :
    f ≫ 𝟙 Z = ((𝟙 X ⊗ₘ 𝟙 Y) ≫ u) ≫ g := by
  rw [h, id_tensorHom_id, Category.comp_id, Category.id_comp]

/-- A conjugated factorisation `f = u ≫ g ≫ v⁻¹` written as an atom core with the isomorphisms at the ends. -/
theorem atomCore_conj {X Y X' Y' W W' : C} {f : X ⊗ Y ⟶ X' ⊗ Y'} (u : X ⊗ Y ≅ W) (v : X' ⊗ Y' ≅ W')
    {g : W ⟶ W'} (h : f = u.hom ≫ g ≫ v.inv) : f ≫ ((𝟙 X' ⊗ₘ 𝟙 Y') ≫ v.hom) = ((𝟙 X ⊗ₘ 𝟙 Y) ≫ u.hom) ≫ g := by
  rw [h, id_tensorHom_id, id_tensorHom_id]
  simp

end AtomCores

section Twist

variable {σ : Type} [Fintype σ] [DecidableEq σ] {F : CodeFamily σ} {n : ℕ} {sort : Fin (n + 2) → σ}
  {k : ℕ} {R : F.SlotResolution sort k} {r : ℕ} {V : Matrix (Fin k) (Fin r) ℂ}
  {hV : CornerData R.refAlg V} {hp : V * Vᴴ ∈ R.refAlg}
  {L : Type} {Y : L → Type} [∀ a, Fintype (Y a)] [∀ a, DecidableEq (Y a)] {P : ∀ a, F.Carrier (Y a)}
  {pass : ∀ a, CPass R V (P a)}

/-- **The middle exchange through a map opening a natural map opens the middle exchange through it.** -/
theorem Opens.twist {A B X₁ Y₁ X₂ Y₂ : BalObj (carrierLetters R hV hp P pass)} {φ : X₁ ⊗ Y₁ ⟶ Y₂ ⊗ X₂}
    {ψ : wordPassed R hV hp P pass X₁.word ⊗ wordPassed R hV hp P pass Y₁.word ⟶
      wordPassed R hV hp P pass Y₂.word ⊗ wordPassed R hV hp P pass X₂.word} (h : Opens φ ψ) :
    Opens (Fine.twist A B φ) (Fine.twist (wordPassed R hV hp P pass A.word) (wordPassed R hV hp P pass B.word) ψ) :=
  (Opens.associator _ _ _).comp (((Opens.id A).tensor ((Opens.associator_inv _ _ _).comp
    ((h.tensor (Opens.id B)).comp (Opens.associator _ _ _)))).comp (Opens.associator_inv _ _ _))

end Twist

variable {q : ℕ} {H : Matrix (Fin q) (Fin q) ℂ} {S T : Finset (Fin q)} {X : SupportFinePalette H S T}
  {CR : MaskedHadamardClassNumbering H S} {CL : MaskedHadamardClassNumbering Hᵀ T}

namespace FineCut

variable {d : FineCodeData X CR CL} (c : FineCut d)

/-- The carrier of a word in the two fine strands, passed by the component. -/
abbrev cw (w : Word Bool) : PassedCarrier c.R c.hV c.hp := wordPassed c.R c.hV c.hp d.strandCarrier c.pass w

/-- **The openings at the fine cut**: a map of words in the opened fine strands opens a natural map of their
carriers. -/
abbrev Op {A B : BalObj (carrierLetters c.R c.hV c.hp d.strandCarrier c.pass)} (f : A ⟶ B)
    (g : c.cw A.word ⟶ c.cw B.word) : Prop :=
  Opens f g

/-! ### The five natural matrices -/

/-- The COPY product of a fine strand. -/
def cMul (p : Bool) : c.cw (.tensor (.letter p) (.letter p)) ⟶ c.cw (.letter p) :=
  PassedCarrier.ofMat (coordinateCopy (C := FineProbeLabel S T p))ᴴ (d.strand_hom_copy p)

/-- The column of ones of a fine strand. -/
def cUnit (p : Bool) : c.cw .empty ⟶ c.cw (.letter p) :=
  PassedCarrier.ofMat (onesCol (FineProbeLabel S T p)) (d.strand_hom_unit p)

/-- The exchange `d.F.exchange` of two fine strands. -/
def cExch (p' p : Bool) : c.cw (.tensor (.letter p') (.letter p)) ⟶ c.cw (.tensor (.letter p) (.letter p')) :=
  PassedCarrier.ofMat (d.exch p' p) (d.exch_hom p' p)

/-- The vacuum projection of a fine strand. -/
def cVac (p : Bool) : c.cw (.letter p) ⟶ c.cw (.letter p) :=
  PassedCarrier.ofMat (d.vacuumProj p) (d.vacuumProj_hom p)

/-- The total-zero projection `P_DD` of a fine strand. -/
def cPair (p : Bool) : c.cw (.tensor (.letter p) (.letter p)) ⟶ c.cw (.tensor (.letter p) (.letter p)) :=
  PassedCarrier.ofMat (d.totalZeroPair p) (d.totalZeroPair_hom p)

/-! ### The atoms open the five natural matrices -/

/-- The product of the fine algebra at `p` opens to the carrier map `cMul p`. -/
theorem opens_mul (p : Bool) : c.Op (d.fineAlgebra c.R c.hV c.hp c.pass p).mul (c.cMul p) :=
  atomCore_mul (d.codeMul_eq c.R c.hV c.hp c.pass p)

/-- The unit of the fine algebra at `p` opens to the carrier map `cUnit p`. -/
theorem opens_unit (p : Bool) : c.Op (d.fineAlgebra c.R c.hV c.hp c.pass p).unit (c.cUnit p) :=
  atomCore_unit (d.codeUnit_eq c.R c.hV c.hp c.pass p)

/-- The opened exchange of the letters `p'` and `p` opens to the carrier map `cExch p' p`. -/
theorem opens_exch (p' p : Bool) :
    c.Op (A := ⟨.letter p'⟩ ⊗ ⟨.letter p⟩) (B := ⟨.letter p⟩ ⊗ ⟨.letter p'⟩)
      (d.openedExch c.R c.hV c.hp c.pass p' p) (c.cExch p' p) :=
  atomCore_conj _ _ rfl

/-- The pair opening at `p` opens to the carrier map `cPair p`. -/
theorem opens_pair (p : Bool) : c.Op (d.pairOpening c.R c.hV c.hp c.pass p) (c.cPair p) :=
  atomCore_conj _ _ rfl

/-- The fine projection of the right vacuum opens to the carrier map `cVac true`. -/
theorem opens_vacR : c.Op (d.fineProj c.R c.hV c.hp c.pass true c.vacR) (c.cVac true) :=
  atomCore_id (d.fineProj_vac_eq c.R c.hV c.hp c.pass c.full true c.vacR c.hzR)

/-- The fine projection of the left vacuum opens to the carrier map `cVac false`. -/
theorem opens_vacL : c.Op (d.fineProj c.R c.hV c.hp c.pass false c.vacL) (c.cVac false) :=
  atomCore_id (d.fineProj_vac_eq c.R c.hV c.hp c.pass c.full false c.vacL c.hzL)

/-! ### The ingredients of the comparison code on the carriers -/

/-- The word of the host `D_R D_L`. -/
abbrev hw : Word Bool := .tensor (.letter true) (.letter false)

/-- The carrier of the host. -/
abbrev cHost : PassedCarrier c.R c.hV c.hp := c.cw hw

/-- The middle exchange of two host carriers through `d.F.exchange`. -/
def cTwist : c.cHost ⊗ c.cHost ⟶ c.cw (.tensor (.letter true) (.letter true)) ⊗ c.cw (.tensor (.letter false)
    (.letter false)) :=
  Fine.twist (c.cw (.letter true)) (c.cw (.letter false)) (c.cExch false true)

/-- The host product on the carriers. -/
def cHostMul : c.cHost ⊗ c.cHost ⟶ c.cHost := c.cTwist ≫ (c.cMul true ⊗ₘ c.cMul false)

/-- The host unit on the carriers. -/
def cHostUnit : c.cw .empty ⟶ c.cHost := (λ_ (c.cw .empty)).inv ≫ (c.cUnit true ⊗ₘ c.cUnit false)

/-- The pair of host units on the carriers. -/
def cUnitPair : c.cw .empty ⟶ c.cHost ⊗ c.cHost := (λ_ (c.cw .empty)).inv ≫ (c.cHostUnit ⊗ₘ c.cHostUnit)

/-- The passage of a fine strand through the carrier of a word, cabled from `d.F.exchange`. -/
def cPass (p : Bool) (w : Word Bool) : c.cw (.letter p) ⊗ c.cw w ⟶ c.cw w ⊗ c.cw (.letter p) :=
  cWordPass d.strandCarrier c.pass (.letter p) (fun l => c.cExch p l) w

/-- The host cable on the carriers. -/
def cHostCable : c.cHost ⊗ c.cHost ⟶ c.cHost ⊗ c.cHost :=
  (α_ (c.cw (.letter true)) (c.cw (.letter false)) c.cHost).hom ≫ (c.cw (.letter true) ◁ c.cPass false hw) ≫
    (α_ (c.cw (.letter true)) c.cHost (c.cw (.letter false))).inv ≫ (c.cPass true hw ▷ c.cw (.letter false)) ≫
    (α_ c.cHost (c.cw (.letter true)) (c.cw (.letter false))).hom

/-- The cable of the host through two host letters, on the carriers. -/
def cHostCable3 : (c.cHost ⊗ c.cHost) ⊗ c.cHost ⟶ c.cHost ⊗ (c.cHost ⊗ c.cHost) :=
  (α_ c.cHost c.cHost c.cHost).hom ≫ (c.cHost ◁ c.cHostCable) ≫ (α_ c.cHost c.cHost c.cHost).inv ≫
    (c.cHostCable ▷ c.cHost) ≫ (α_ c.cHost c.cHost c.cHost).hom

/-- The total-zero projection of two host letters on the carriers: the middle exchange of the two `P_DD`. -/
def cTotalZero : c.cHost ⊗ c.cHost ⟶ c.cHost ⊗ c.cHost :=
  c.cTwist ≫ (c.cPair true ⊗ₘ c.cPair false) ≫ PassedCarrier.adj c.cTwist

/-- The vacuum projection of the host on the carriers. -/
def cVacE : c.cHost ⟶ c.cHost := c.cVac true ⊗ₘ c.cVac false

/-- The product of the vacuum on the carriers. -/
def cVMul : c.cHost ⊗ c.cHost ⟶ c.cHost :=
  (c.vacuum.k : ℂ) • ((c.cVacE ⊗ₘ c.cVacE) ≫ c.cHostMul ≫ c.cVacE)

/-- The unit of the vacuum on the carriers. -/
def cVUnit : c.cw .empty ⟶ c.cHost := c.vacuum.k' • c.cHostUnit

/-- The passage of the vacuum through the host on the carriers. -/
def cCutPass : c.cHost ⊗ c.cHost ⟶ c.cHost ⊗ c.cHost := (c.cVacE ⊗ₘ 𝟙 c.cHost) ≫ c.cHostCable

/-- The right action of the vacuum on the carriers. -/
def cCutRight : c.cHost ⊗ c.cHost ⟶ c.cHost := (c.vacuum.k : ℂ) • ((𝟙 c.cHost ⊗ₘ c.cVacE) ≫ c.cHostMul)

/-- The left action of the vacuum on the carriers. -/
def cCutLeft : c.cHost ⊗ c.cHost ⟶ c.cHost := (c.vacuum.k : ℂ) • ((c.cVacE ⊗ₘ 𝟙 c.cHost) ≫ c.cHostMul)

/-- The loop projection of the whole host on the carriers (Lemma 15.17): `x ↦ w₁ · κ(w₂ ⊗ x)`. -/
def cLoop : c.cHost ⟶ c.cHost :=
  (λ_ c.cHost).inv ≫ ((c.cVUnit ≫ PassedCarrier.adj c.cVMul) ▷ c.cHost) ≫ (α_ c.cHost c.cHost c.cHost).hom ≫
    (c.cHost ◁ (c.cCutPass ≫ c.cCutRight)) ≫ c.cCutLeft

/-- The range `J′` of the comparison code before the end cuts, on the carriers. -/
def cJRange : c.cHost ⊗ c.cHost ⟶ c.cHost ⊗ c.cHost := (c.cLoop ⊗ₘ c.cLoop) ≫ c.cTotalZero

/-- The product of the comparison code before scaling, on the carriers. -/
def cPairMulRaw : (c.cHost ⊗ c.cHost) ⊗ (c.cHost ⊗ c.cHost) ⟶ c.cHost ⊗ c.cHost :=
  (α_ (c.cHost ⊗ c.cHost) c.cHost c.cHost).inv ≫ (c.cHostCable3 ▷ c.cHost) ≫
    (α_ c.cHost (c.cHost ⊗ c.cHost) c.cHost).hom ≫ (c.cHost ◁ (α_ c.cHost c.cHost c.cHost).hom) ≫
    (α_ c.cHost c.cHost (c.cHost ⊗ c.cHost)).inv ≫ (c.cHostMul ⊗ₘ c.cHostMul)

/-- **The product of the comparison code on the carriers** (Lemma 15.17). -/
def cJMul : (c.cHost ⊗ c.cHost) ⊗ (c.cHost ⊗ c.cHost) ⟶ c.cHost ⊗ c.cHost :=
  ((c.vacuum.V.dB : ℂ) * (c.vacuum.k : ℂ) ^ 2) • ((c.cJRange ⊗ₘ c.cJRange) ≫ c.cPairMulRaw ≫ c.cJRange)

/-- **The unit of the comparison code on the carriers** (Lemma 15.17). -/
def cJUnit : c.cw .empty ⟶ c.cHost ⊗ c.cHost := (c.vacuum.k' ^ 2 * ((c.vacuum.V.dB : ℂ))⁻¹) • c.cUnitPair

/-! ### The ingredients open their carrier forms -/

/-- The exchange `τ` of the strands opens to the carrier exchange of the left and right letters. -/
theorem opens_tau : c.Op c.strands.τ (c.cExch false true) := c.opens_exch false true

/-- The product of the host opens to the carrier map `cHostMul`. -/
theorem opens_hostMul : c.Op c.strands.hostMul c.cHostMul := by
  unfold CutStrands.hostMul FineCut.cHostMul
  have h1 := Opens.twist (A := ⟨.letter true⟩) (B := ⟨.letter false⟩) c.opens_tau
  have h2 := (c.opens_mul true).tensor (c.opens_mul false)
  have hh := h1.comp h2
  exact hh

/-- The unit point of the host opens to the carrier map `cHostUnit`. -/
theorem opens_hostUnit : c.Op c.strands.hostUnitPt c.cHostUnit := by
  unfold CutStrands.hostUnitPt FineCut.cHostUnit
  have hh := (Opens.leftUnitor_inv _).comp ((c.opens_unit true).tensor (c.opens_unit false))
  exact hh

/-- The unit pair of the strands opens to the carrier map `cUnitPair`. -/
theorem opens_unitPair : c.Op c.strands.unitPair c.cUnitPair := by
  unfold CutStrands.unitPair ptensor FineCut.cUnitPair
  have hh := (Opens.leftUnitor_inv _).comp (c.opens_hostUnit.tensor c.opens_hostUnit)
  exact hh

/-- The passage of the letter `p` through the word `w` opens to the carrier map `cPass p w`. -/
theorem opens_pass (p : Bool) (w : Word Bool) :
    c.Op (wordPass ⟨.letter p⟩ (d.fineLetterPass c.R c.hV c.hp c.pass p) w) (c.cPass p w) :=
  Opens.wordPass (.letter p) (d.fineLetterPass c.R c.hV c.hp c.pass p) (fun l => c.cExch p l)
    (fun l => c.opens_exch p l) w

/-- The cable passage of the two crossings through the host opens to the carrier map `cHostCable`. -/
theorem opens_hostCable :
    c.Op (DetectorPassage.cablePass (c.crossings.Xs true) (c.crossings.Xs false) c.strands.hostObj) c.cHostCable := by
  unfold DetectorPassage.cablePass FineCut.cHostCable
  have hh := (Opens.associator _ _ _).comp (((c.opens_pass false hw).whiskerLeft _).comp
    ((Opens.associator_inv _ _ _).comp (((c.opens_pass true hw).whiskerRight _).comp (Opens.associator _ _ _))))
  exact hh

/-- The threefold host cable opens to the carrier map `cHostCable3`. -/
theorem opens_hostCable3 : c.Op c.crossings.hostCable3 c.cHostCable3 := by
  unfold CutCrossingsCore.hostCable3 FineCut.cHostCable3
  have hh := (Opens.associator _ _ _).comp ((c.opens_hostCable.whiskerLeft _).comp ((Opens.associator_inv _ _ _).comp
    ((c.opens_hostCable.whiskerRight _).comp (Opens.associator _ _ _))))
  exact hh

/-- The right strand pair opens to the carrier map `cPair true`. -/
theorem opens_strandPairR : c.Op (c.strands.strandPair true) (c.cPair true) := by
  have e : c.strands.strandPair true = d.pairOpening c.R c.hV c.hp c.pass true :=
    (d.fineStrandComponent_pairOpening c.R c.hV c.hp c.pass c.full true c.hk c.vacR c.hzR c.hmin).symm
  rw [e]
  exact c.opens_pair true

/-- The left strand pair opens to the carrier map `cPair false`. -/
theorem opens_strandPairL : c.Op (c.strands.strandPair false) (c.cPair false) := by
  have e : c.strands.strandPair false = d.pairOpening c.R c.hV c.hp c.pass false :=
    (d.fineStrandComponent_pairOpening c.R c.hV c.hp c.pass c.full false c.hk c.vacL c.hzL c.hmin).symm
  rw [e]
  exact c.opens_pair false

/-- The middle exchange of two host letters is unitary. -/
theorem twist_unitary :
    Fine.twist c.strands.KR.A.obj c.strands.KL.A.obj c.strands.τ ≫
        (d.fineDagger c.R c.hV c.hp c.pass).adjoint (Fine.twist c.strands.KR.A.obj c.strands.KL.A.obj c.strands.τ) =
      𝟙 _ := by
  rw [twist_adjoint, twist_comp]
  have e : c.strands.τ ≫ (d.fineDagger c.R c.hV c.hp c.pass).adjoint c.strands.τ = 𝟙 _ :=
    (d.openedExch_unitary c.R c.hV c.hp c.pass false true).2
  rw [e, twist_id]

/-- The total-zero projection of two host letters is the middle exchange of the total-zero pairs of the strands. -/
theorem totalZero_eq : c.strands.totalZero = Fine.twist c.strands.KR.A.obj c.strands.KL.A.obj c.strands.τ ≫
    (c.strands.strandPair true ⊗ₘ c.strands.strandPair false) ≫
    (d.fineDagger c.R c.hV c.hp c.pass).adjoint (Fine.twist c.strands.KR.A.obj c.strands.KL.A.obj c.strands.τ) :=
  (Category.comp_id _).symm.trans ((congrArg (c.strands.totalZero ≫ ·) c.twist_unitary).symm.trans
    ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ (d.fineDagger c.R c.hV c.hp c.pass).adjoint
      (Fine.twist c.strands.KR.A.obj c.strands.KL.A.obj c.strands.τ)) c.strands.totalZero_twist).trans
      (Category.assoc _ _ _))))

/-- The total-zero projection opens to the carrier map `cTotalZero`. -/
theorem opens_totalZero : c.Op c.strands.totalZero c.cTotalZero := by
  rw [c.totalZero_eq]
  unfold FineCut.cTotalZero FineCut.cTwist
  have ht := Opens.twist (A := ⟨.letter true⟩) (B := ⟨.letter false⟩) c.opens_tau
  have hh := ht.comp ((c.opens_strandPairR.tensor c.opens_strandPairL).comp ht.adjoint)
  exact hh

/-- The vacuum projection opens to the carrier map `cVacE`. -/
theorem opens_vacE : c.Op c.vacuum.V.e c.cVacE := by
  rw [c.vacuum.e_eq]
  have hh := c.opens_vacR.tensor c.opens_vacL
  exact hh

/-- The product of the vacuum opens to the carrier map `cVMul`. -/
theorem opens_VMul : c.Op c.vacuum.V.mul c.cVMul := by
  rw [c.vacuum.mul_eq]
  have hh := ((c.opens_vacE.tensor c.opens_vacE).comp (c.opens_hostMul.comp c.opens_vacE)).smul (c.vacuum.k : ℂ)
  exact hh

/-- The unit of the vacuum opens to the carrier map `cVUnit`. -/
theorem opens_VUnit : c.Op c.vacuum.V.unit c.cVUnit := by
  rw [c.vacuum.unit_eq]
  have hh := c.opens_hostUnit.smul c.vacuum.k'
  exact hh

/-- The cut passage of the vacuum at the host opens to the carrier map `cCutPass`. -/
theorem opens_cutPass : c.Op (c.vacuum.cutPass (𝟙 c.strands.hostObj)) c.cCutPass := by
  unfold CutVacuumCentre.cutPass FineCut.cCutPass
  have hh := (c.opens_vacE.tensor (Opens.id _)).comp c.opens_hostCable
  exact hh

/-- The right cut of the vacuum at the host opens to the carrier map `cCutRight`. -/
theorem opens_cutRight : c.Op (c.vacuum.cutRight (𝟙 c.strands.hostObj)) c.cCutRight := by
  unfold CutVacuumCentre.cutRight FineCut.cCutRight
  have hh := (((Opens.id _).tensor c.opens_vacE).comp c.opens_hostMul).smul (c.vacuum.k : ℂ)
  exact hh

/-- The left cut of the vacuum at the host opens to the carrier map `cCutLeft`. -/
theorem opens_cutLeft : c.Op (c.vacuum.cutLeft (𝟙 c.strands.hostObj)) c.cCutLeft := by
  unfold CutVacuumCentre.cutLeft FineCut.cCutLeft
  have hh := ((c.opens_vacE.tensor (Opens.id _)).comp c.opens_hostMul).smul (c.vacuum.k : ℂ)
  exact hh

/-- The loop projection of the whole vacuum opens to the carrier map `cLoop`. -/
theorem opens_loop : c.Op c.vacuum.whole.loopProjH c.cLoop := by
  rw [CutVacuumCentre.loopProjH_formula]
  unfold FineCut.cLoop
  have h1 := (c.opens_VUnit.comp c.opens_VMul.adjoint).whiskerRight c.strands.hostObj
  have h2 := (c.opens_cutPass.comp c.opens_cutRight).whiskerLeft c.strands.hostObj
  have hh := (Opens.leftUnitor_inv _).comp (h1.comp ((Opens.associator _ _ _).comp (h2.comp c.opens_cutLeft)))
  exact hh

/-- The uncut range of the comparison code opens to the carrier map `cJRange`. -/
theorem opens_jUncutRange : c.Op c.vacuum.jUncutRange c.cJRange := by
  unfold CutVacuumCentre.jUncutRange FineCut.cJRange
  have hh := (c.opens_loop.tensor c.opens_loop).comp c.opens_totalZero
  exact hh

/-- The raw product of the pairs opens to the carrier map `cPairMulRaw`. -/
theorem opens_pairMulRaw : c.Op c.crossings.pairMulRaw c.cPairMulRaw := by
  unfold CutCrossingsCore.pairMulRaw FineCut.cPairMulRaw
  have hh := (Opens.associator_inv _ _ _).comp ((c.opens_hostCable3.whiskerRight _).comp ((Opens.associator _ _ _).comp
    (((Opens.associator _ _ _).whiskerLeft _).comp ((Opens.associator_inv _ _ _).comp
      (c.opens_hostMul.tensor c.opens_hostMul)))))
  exact hh

/-- The product of the comparison code opens to the carrier map `cJMul`. -/
theorem opens_jMul : c.Op c.vacuum.jMul c.cJMul := by
  unfold CutVacuumCentre.jMul FineCut.cJMul
  have hh := ((c.opens_jUncutRange.tensor c.opens_jUncutRange).comp (c.opens_pairMulRaw.comp c.opens_jUncutRange)).smul
    ((c.vacuum.V.dB : ℂ) * (c.vacuum.k : ℂ) ^ 2)
  exact hh

/-- The unit of the comparison code opens to the carrier map `cJUnit`. -/
theorem opens_jUnit : c.Op c.vacuum.jUnit c.cJUnit := by
  unfold CutVacuumCentre.jUnit FineCut.cJUnit
  have hh := c.opens_unitPair.smul (c.vacuum.k' ^ 2 * ((c.vacuum.V.dB : ℂ))⁻¹)
  exact hh

/-! ### The laws of the comparison code on the carriers -/

/-- **The product of the comparison code is associative on the carriers.** -/
theorem cJMul_assoc :
    (c.cJMul ▷ (c.cHost ⊗ c.cHost)) ≫ c.cJMul =
      (α_ (c.cHost ⊗ c.cHost) (c.cHost ⊗ c.cHost) (c.cHost ⊗ c.cHost)).hom ≫ ((c.cHost ⊗ c.cHost) ◁ c.cJMul) ≫
        c.cJMul := by
  have h1 := (c.opens_jMul.whiskerRight (c.strands.hostObj ⊗ c.strands.hostObj)).comp c.opens_jMul
  have h2 := (Opens.associator (c.strands.hostObj ⊗ c.strands.hostObj) (c.strands.hostObj ⊗ c.strands.hostObj)
    (c.strands.hostObj ⊗ c.strands.hostObj)).comp
      ((c.opens_jMul.whiskerLeft (c.strands.hostObj ⊗ c.strands.hostObj)).comp c.opens_jMul)
  have hh := Opens.eq c.r_pos h1 h2 c.jMul_assoc
  exact hh

/-- **The product keeps the range on the carriers.** -/
theorem cJUncutRange_pairMul :
    (c.cJRange ⊗ₘ c.cJRange) ≫ c.cPairMulRaw ≫ c.cJRange = (c.cJRange ⊗ₘ c.cJRange) ≫ c.cPairMulRaw := by
  have h1 := (c.opens_jUncutRange.tensor c.opens_jUncutRange).comp (c.opens_pairMulRaw.comp c.opens_jUncutRange)
  have h2 := (c.opens_jUncutRange.tensor c.opens_jUncutRange).comp c.opens_pairMulRaw
  have hh := Opens.eq c.r_pos h1 h2 c.jUncutRange_pairMul
  exact hh

/-- **The unit is a left unit of the product on the range, on the carriers.** -/
theorem cJUnit_mul : (λ_ (c.cHost ⊗ c.cHost)).inv ≫ (c.cJUnit ▷ (c.cHost ⊗ c.cHost)) ≫ c.cJMul = c.cJRange := by
  have h1 := (Opens.leftUnitor_inv (c.strands.hostObj ⊗ c.strands.hostObj)).comp
    ((c.opens_jUnit.whiskerRight (c.strands.hostObj ⊗ c.strands.hostObj)).comp c.opens_jMul)
  have hh := Opens.eq c.r_pos h1 c.opens_jUncutRange c.vacuum.jUnit_mul
  exact hh

/-- **The unit is a right unit of the product on the range, on the carriers.** -/
theorem mul_cJUnit : (ρ_ (c.cHost ⊗ c.cHost)).inv ≫ ((c.cHost ⊗ c.cHost) ◁ c.cJUnit) ≫ c.cJMul = c.cJRange := by
  have h1 := (Opens.rightUnitor_inv (c.strands.hostObj ⊗ c.strands.hostObj)).comp
    ((c.opens_jUnit.whiskerLeft (c.strands.hostObj ⊗ c.strands.hostObj)).comp c.opens_jMul)
  have hh := Opens.eq c.r_pos h1 c.opens_jUncutRange c.vacuum.mul_jUnit
  exact hh

/-- **The unit lies in the range, on the carriers.** -/
theorem cJUnit_range : c.cJUnit ≫ c.cJRange = c.cJUnit := by
  have h1 := c.opens_jUnit.comp c.opens_jUncutRange
  have hh := Opens.eq c.r_pos h1 c.opens_jUnit c.vacuum.jUnit_range
  exact hh

end FineCut

end SymPlGH.Evaluation.Odd.Fine
