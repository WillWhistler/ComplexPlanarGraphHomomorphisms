module

public import SymPlGH.Evaluation.Ordinary.Record.Cut.CutLeafField
public import SymPlGH.Evaluation.Ordinary.Record.Cut.CutBlockLaw
public import SymPlGH.Evaluation.Ordinary.Record.Strands.GateImplsKeys
public import SymPlGH.Evaluation.Ordinary.Record.Cut.CutRecordInputs

/-!
# The implementers of the gates at the cut

Lemmas 17.19, 17.20 and 17.27.

At the cut the implementers of the line gates are those of the neutral isomorphisms of the field lines under an
evaluation of the closed scalars at a label (`Palette.lineImpl`): on the left side of an exchange and of a field the
transport of the closed scalars evaluated at the left label, on the right side of an exchange the transport across the
line evaluated at the right label, and the trivial implementer on the right side of a field; at an odd leaf the
implementer of the dual line with its coefficients moved across the line of the leaf and evaluated at the left label.
The implementers of the edge are given (`cutGateImpls`). The implementers depend only on the gate and its labels, not
on the record field. With them the fields of the line gates hold for the left and the right units of the strand
(`cutGateImpls_evenField`, `cutGateImpls_oddField`, `cutGateImpls_exch`, `cutGateImpls_oddLeaf`), and the block needs no
implementer (`cutUnits_block`). With trivial parities of the indices and the blocks every family of implementers is
homogeneous (`gateImpls_deg_zero`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

open CategoryTheory MonoidalCategory
open SymPlGH.Evaluation.Parity SymPlGH.Evaluation.Structural SymPlGH.Decision.Spaces Word
open SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Ordinary LabelProp Strand CodeLegs
open SymPlGH.Evaluation.Symmetric SymPlGH.ComplexDagger SymPlGH.CompactOpening SymPlGH.IdempotentCompletion
open SymPlGH.Evaluation.Ordinary.Palette (PLetter RoleParity statePalette StateMatrixUnits PointsOrth)
open PlanarCounting.Statement SymPlGH.GHStatement

universe u v

section Coeffs

variable {Blk : Type} [Fintype Blk] [DecidableEq Blk] {B : ℕ} {C : Blk → Fin B → Fin B → Blk → Fin B → Fin B → ℂ}
  (hmul : ∀ i p q i' p' q' j r s', ∑ s, C i p q j r s * C i' p' q' j s s' =
      if i = i' ∧ q = p' then C i p q' j r s' else 0)
  (hsum : ∀ j r s, ∑ i, ∑ p, C i p p j r s = if r = s then 1 else 0)
  (hstar : ∀ i p q j r s, C i q p j s r = star (C i p q j r s))
  {C' : Matrix (Blk × Fin B × Fin B) (Blk × Fin B × Fin B) ℂ} (hinv : C' * coeffMat C = 1) (hB : 0 < B)

end Coeffs

namespace Ribbon

attribute [local instance] karoubiLinear IdempotentCompletion.monoidal
  CompactOpening.karoubi_monoidal_preadditive CompactOpening.karoubi_monoidal_linear
attribute [local instance] physChargeComm physChargeFintype physChargeDecEq physBlockFintype

variable {q : ℕ} {P : Presentation q}
  {Lf : SymPlGH.Assembly.OrdinaryLift fun x y => P.field.complexEmbedding (Matrix.of P.interaction.table x y)}
  {hdiag : ∀ a, Lf.core a a = 1} {scale : Lf.scale = 1}
  {frt : SymPlGH.FiniteType.OrdinaryFRT (Matrix.of P.interaction.table)}
  {r₀ : ℕ} {hr₀ : Odd r₀} {hrh₀ : r₀ < Lf.period} {hW₀ : ∃ a, liftMoment Lf a r₀ ≠ 0} [NeZero Lf.period]
  (pd : CutPalData Lf hdiag scale frt hr₀ hrh₀ hW₀)
  {Q : Type u} [Category.{v} Q] [Preadditive Q] [Linear ℂ Q] [MonoidalCategory Q]
  [MonoidalPreadditive Q] [MonoidalLinear ℂ Q] {d : MonoidalDagger Q}
  (Rd : GeneratedReading (DaggerKaroubi.monoidalDagger d)
    (statePalette (physPaletteData Lf hdiag scale frt hr₀ hrh₀ hW₀) (physWords Lf hdiag scale frt hr₀ hrh₀ hW₀)))
  [∀ X Y : DaggerKaroubi d.toComplexDagger, FiniteDimensional ℂ (X ⟶ Y)]
  {Blk : Type} [Fintype Blk] [DecidableEq Blk] {B : ℕ}
  {k : ℕ} {u : Fin k → (𝟙_ (DaggerKaroubi d.toComplexDagger) ⟶
    Rd.w (Word.letter (some CompiledLetter.even : PLetter Lf.period)))}
  {cc : Blk × Fin B × Fin B → Fin k → ℂ} {D : Fin k → Blk × Fin B × Fin B → ℂ}
  (horth : PointsOrth Rd u) (hMD : ∀ t w, ∑ m, cc t m * D m w = if t = w then 1 else 0)
  (hDM : ∀ l m, ∑ t, D l t * cc t m = if l = m then 1 else 0)
  (hf : StateMatrixUnits _ _ Rd fun i p q => coordPt u (cc (i, p, q)))
  {x : (statePalette (physPaletteData Lf hdiag scale frt hr₀ hrh₀ hW₀)
    (physWords Lf hdiag scale frt hr₀ hrh₀ hW₀)).homSpan (.letter (some CompiledLetter.even))
      (.letter (some CompiledLetter.even))}
  {c₀ : ℂ} (hc : c₀ ≠ 0) (hx : ∀ a : 𝟙_ (DaggerKaroubi d.toComplexDagger) ⟶ Rd.w (.letter (some CompiledLetter.even)),
    a ≫ Rd.G x = c₀ • (a ≫ pointsProj (DaggerKaroubi.monoidalDagger d) u)) (hB : 0 < B)
  {Lab : Type} [Fintype Lab] [DecidableEq Lab] (Pl : PointedLabels (DaggerKaroubi.monoidalDagger d) Lab)

/-- **The implementers of the gates at the cut**, from given implementers of the edge: the line implementers under the
evaluations of the closed scalars at the labels of the gate. They do not depend on the record field. -/
def cutGateImpls (edgeΨ edgeΦ : Bool → Lab → Lab → UnitImpl Blk B) : GateImpls Blk B Lf.period Lab where
  edgeΨ := edgeΨ
  edgeΦ := edgeΦ
  exchL ℓ _ a _ := Palette.lineImpl horth hMD hDM hf hc hx (Palette.evLAdd _ Pl a) (Palette.evL_comp _ Pl a)
    (Palette.evL_id _ Pl a) (Palette.evL_adjoint _ Pl a) hB ℓ.1 ℓ.2 false
  exchR ℓ _ _ c := Palette.lineImpl horth hMD hDM hf hc hx (Palette.evRLine Rd Pl ℓ.1 ℓ.2 c)
    (Palette.evRLine_comp Rd Pl ℓ.1 ℓ.2 c) (Palette.evRLine_id Rd Pl ℓ.1 ℓ.2 c)
    (Palette.evRLine_adjoint Rd Pl ℓ.1 ℓ.2 c) hB ℓ.1 ℓ.2 false
  evenFieldL r a _ := Palette.lineImpl horth hMD hDM hf hc hx (Palette.evLAdd _ Pl a) (Palette.evL_comp _ Pl a)
    (Palette.evL_id _ Pl a) (Palette.evL_adjoint _ Pl a) hB r false false
  evenFieldR _ _ _ := UnitImpl.refl Blk B
  oddFieldL r o a _ := Palette.lineImpl horth hMD hDM hf hc hx (Palette.evLAdd _ Pl a) (Palette.evL_comp _ Pl a)
    (Palette.evL_id _ Pl a) (Palette.evL_adjoint _ Pl a) hB r (!o) false
  oddFieldR _ _ _ _ := UnitImpl.refl Blk B
  oddLeaf r o a _ := Palette.lineImpl horth hMD hDM hf hc hx (Palette.evLLine Rd Pl r o a)
    (Palette.evLLine_comp Rd Pl r o a) (Palette.evLLine_id Rd Pl r o a) (Palette.evLLine_adjoint Rd Pl r o a) hB
    (-r) (!o) false

variable (T : PhysTagsC Lf hdiag scale frt hr₀ hrh₀ hW₀) (edgeΨ edgeΦ : Bool → Lab → Lab → UnitImpl Blk B)

set_option hygiene false in
local notation "Im" => cutGateImpls Rd horth hMD hDM hf hc hx hB Pl edgeΨ edgeΦ

set_option hygiene false in
local notation "mLc" => cutUnitL pd Rd Pl fun i p q => coordPt u (cc (i, p, q))

set_option hygiene false in
local notation "mRc" => cutUnitR pd Rd Pl fun i p q => coordPt u (cc (i, p, q))

variable (par : ∀ W a b, (cutFibre pd Rd Pl).Idx W a b → ZMod 2) (hpar : ∀ W a b s, par W a b s = 0)
  (upar : Fin B → ZMod 2)

include hpar in
/-- On a fibre graded by zero every power of the parity operator is the identity. -/
theorem cutParPow_parZero {extra : Finset ℂ} (R : PhysRecordField P (physCover T extra)) (e : ZMod 2)
    (w : List (Fin (physTables T R).letters)) (a c : Lab) : cutParPow T R (cutPlain pd Rd Pl) par e w a c = 1 := by
  simp only [cutParPow, hpar, mul_zero, SymPlGH.Algebra.SuperStar.gradingOp_zero]
  exact shapeAt_one (cutPlain pd Rd Pl).fibre _ w 0 a c

include hpar in
/-- **The field `hmEvenField` at the cut** with the implementers of the gates. -/
theorem cutGateImpls_evenField {extra : Finset ℂ} (R : PhysRecordField P (physCover T extra)) (r : Fin Lf.period)
    (h : RoleParity (physRoleOf T R ((physRoles T R).coupon (.evenField r)))) (i : Blk) (p q : Fin B) (a c : Lab) :
    cutShape T R (cutPlain pd Rd Pl) (unitConjF ((Im).evenFieldL r a c) (mLc)) (cutSigOut T R (.evenField r)) 0 i p q
        a c * cutRoleF T R (cutPlain pd Rd Pl) (.evenField r) h a c =
      cutRoleF T R (cutPlain pd Rd Pl) (.evenField r) h a c *
        (cutParPow T R (cutPlain pd Rd Pl) par (upar p + upar q) (cutSigIn T R (.evenField r)) a c *
          cutShape T R (cutPlain pd Rd Pl) (mLc) (cutSigIn T R (.evenField r)) 1 i p q a c) ∧
    cutShape T R (cutPlain pd Rd Pl) (unitConjF ((Im).evenFieldR r a c) (mRc)) (cutSigOut T R (.evenField r)) 0 i p q
        a c * cutRoleF T R (cutPlain pd Rd Pl) (.evenField r) h a c =
      cutRoleF T R (cutPlain pd Rd Pl) (.evenField r) h a c *
        cutShape T R (cutPlain pd Rd Pl) (mRc) (cutSigIn T R (.evenField r)) 1 i p q a c :=
  ⟨by rw [cutParPow_parZero pd Rd Pl T par hpar, Matrix.one_mul]
      exact cutUnits_evenFieldL pd Rd horth hMD hDM hf hc hx hB Pl T R r h i p q a c,
    cutUnits_evenFieldR pd Rd Pl T _ R r h i p q a c⟩

include hpar in
/-- **The field `hmOddField` at the cut** with the implementers of the gates. -/
theorem cutGateImpls_oddField {extra : Finset ℂ} (R : PhysRecordField P (physCover T extra)) (r : Fin Lf.period)
    (o : Bool) (h : RoleParity (physRoleOf T R ((physRoles T R).coupon (.oddField r o)))) (i : Blk) (p q : Fin B)
    (a c : Lab) :
    cutShape T R (cutPlain pd Rd Pl) (unitConjF ((Im).oddFieldL r o a c) (mLc)) (cutSigOut T R (.oddField r o)) 0 i p
        q a c * cutRoleF T R (cutPlain pd Rd Pl) (.oddField r o) h a c =
      cutRoleF T R (cutPlain pd Rd Pl) (.oddField r o) h a c *
        (cutParPow T R (cutPlain pd Rd Pl) par (upar p + upar q) (cutSigIn T R (.oddField r o)) a c *
          cutShape T R (cutPlain pd Rd Pl) (mLc) (cutSigIn T R (.oddField r o)) 1 i p q a c) ∧
    cutShape T R (cutPlain pd Rd Pl) (unitConjF ((Im).oddFieldR r o a c) (mRc)) (cutSigOut T R (.oddField r o)) 0 i p
        q a c * cutRoleF T R (cutPlain pd Rd Pl) (.oddField r o) h a c =
      cutRoleF T R (cutPlain pd Rd Pl) (.oddField r o) h a c *
        cutShape T R (cutPlain pd Rd Pl) (mRc) (cutSigIn T R (.oddField r o)) 1 i p q a c :=
  ⟨by rw [cutParPow_parZero pd Rd Pl T par hpar, Matrix.one_mul]
      exact cutUnits_oddFieldL pd Rd horth hMD hDM hf hc hx hB Pl T R r o h i p q a c,
    cutUnits_oddFieldR pd Rd Pl T _ R r o h i p q a c⟩

include hpar in
/-- **The field `hmExch` at the cut** with the implementers of the gates. -/
theorem cutGateImpls_exch {extra : Finset ℂ} (R : PhysRecordField P (physCover T extra)) (ℓ : LineLetter Lf.period)
    (o : Bool) (h : RoleParity (physRoleOf T R ((physRoles T R).coupon (.exch ℓ o)))) (i : Blk) (p q : Fin B)
    (a c : Lab) :
    cutShape T R (cutPlain pd Rd Pl) (unitConjF ((Im).exchL ℓ o a c) (mLc)) (cutSigOut T R (.exch ℓ o)) 0 i p q a c *
        cutRoleF T R (cutPlain pd Rd Pl) (.exch ℓ o) h a c =
      cutRoleF T R (cutPlain pd Rd Pl) (.exch ℓ o) h a c *
        (cutParPow T R (cutPlain pd Rd Pl) par (upar p + upar q) (cutSigIn T R (.exch ℓ o)) a c *
          cutShape T R (cutPlain pd Rd Pl) (mLc) (cutSigIn T R (.exch ℓ o)) 1 i p q a c) ∧
    cutShape T R (cutPlain pd Rd Pl) (unitConjF ((Im).exchR ℓ o a c) (mRc)) (cutSigOut T R (.exch ℓ o)) 0 i p q a c *
        cutRoleF T R (cutPlain pd Rd Pl) (.exch ℓ o) h a c =
      cutRoleF T R (cutPlain pd Rd Pl) (.exch ℓ o) h a c *
        (cutParPow T R (cutPlain pd Rd Pl) par (upar p + upar q) (cutSigIn T R (.exch ℓ o)) a c *
          cutShape T R (cutPlain pd Rd Pl) (mRc) (cutSigIn T R (.exch ℓ o)) 1 i p q a c) := by
  rw [cutParPow_parZero pd Rd Pl T par hpar, Matrix.one_mul, Matrix.one_mul]
  exact ⟨cutUnits_exchL pd Rd horth hMD hDM hf hc hx hB Pl T R ℓ o h i p q a c,
    cutUnits_exchR pd Rd horth hMD hDM hf hc hx hB Pl T R ℓ o h i p q a c⟩

include hpar in
/-- **The field `hmOddLeaf` at the cut** with the implementers of the gates. -/
theorem cutGateImpls_oddLeaf {extra : Finset ℂ} (R : PhysRecordField P (physCover T extra)) (r : Fin Lf.period)
    (o : Bool) (h : RoleParity (physRoleOf T R ((physRoles T R).coupon (.oddLeaf r o)))) (i : Blk) (p q : Fin B)
    (a c : Lab) :
    cutRoleF T R (cutPlain pd Rd Pl) (.oddLeaf r o) h a c *
        (cutParPow T R (cutPlain pd Rd Pl) par (upar p + upar q) (cutSigIn T R (.oddLeaf r o)) a c *
          cutShape T R (cutPlain pd Rd Pl) (unitConjF ((Im).oddLeaf r o a c) (mLc)) (cutSigIn T R (.oddLeaf r o)) 1 i
            p q a c) =
      cutRoleF T R (cutPlain pd Rd Pl) (.oddLeaf r o) h a c *
        cutShape T R (cutPlain pd Rd Pl) (mRc) (cutSigIn T R (.oddLeaf r o)) 1 i p q a c := by
  rw [cutParPow_parZero pd Rd Pl T par hpar, Matrix.one_mul]
  exact cutUnits_oddLeaf pd Rd horth hMD hDM hf hc hx hB Pl T R r o h i p q a c

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord
