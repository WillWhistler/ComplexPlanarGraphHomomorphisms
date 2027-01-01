module

public import SymPlGH.Evaluation.Ordinary.Record.Strands.EdgeSourceUnits
public import SymPlGH.Evaluation.Ordinary.Record.Cut.CutCoreFibre
public import SymPlGH.Evaluation.Ordinary.Record.Q.QBitLawsD

@[expose] public section

attribute [local simp] Function.swap

/-!
# The edge at the cut in the plain case

Lemma 17.20 (on each receiving graded-simple block the map is a unital even star homomorphism from one input
block, zero on the others), Lemma 17.27 (in type M the homogeneous implementers of the two super
anti-isomorphisms relative to supertranspose are removed).

On the regular fibre of the plain case at the cut the grading is trivial and the units are even. The edge `E` of an odd
letter on its fibre `X(a, c)` is zero or `E* E = E E* = κ P` for a real `κ ≠ 0`, with `P` the read projection; it
carries the right units of its input into the span of the left units and the left units into the span of the
right units (the edge identities; `CutEdgeSourceP`). Then the units of the two sides correspond
blockwise through implementers
(`exists_edgeImpl` with the trivial grading): the right unit `(i, q, p)` goes to the conjugated left unit `(i, p, q)`
(`cutEdgeImplPR_spec`) and the left unit `(i, q, p)` to the conjugated right unit (`cutEdgeImplPL_spec`). On the words
of the edge coupon these are the unit laws of the edge in the plain case (`cutPlain_hmEdge`), the field `hmEdge` with
the implementers `cutEdgeImplPR`, `cutEdgeImplPL` at the edge.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

namespace Ribbon

open CategoryTheory MonoidalCategory Idempotents
open SymPlGH.Evaluation.Parity SymPlGH.Evaluation.Structural SymPlGH.Decision.Spaces Word
open SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Ordinary LabelProp Strand CodeLegs
open SymPlGH.Evaluation.Symmetric SymPlGH.ComplexDagger SymPlGH.CompactOpening SymPlGH.IdempotentCompletion
open SymPlGH.Evaluation.Ordinary.Palette (statePalette PLetter RoleParity StateMatrixUnits cutReadProj)
open PlanarCounting.Statement SymPlGH.GHStatement
open Matrix

universe u v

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
  (f : Blk → Fin B → Fin B → (𝟙_ (DaggerKaroubi d.toComplexDagger) ⟶
    Rd.w (Word.letter (some CompiledLetter.even : PLetter Lf.period))))
  {Lab : Type} [Fintype Lab] [DecidableEq Lab] (Pl : PointedLabels (DaggerKaroubi.monoidalDagger d) Lab)
  (T : PhysTagsC Lf hdiag scale frt hr₀ hrh₀ hW₀)

/-! ## The edge and the units on the fibre of an odd letter -/

/-- **The edge on the fibre of its letter** in the plain case, at a pair of labels. -/
abbrev cutEdgeP {extra : Finset ℂ} (Rf : PhysRecordField P (physCover T extra)) (o : Bool)
    (h : RoleParity (physRoleOf T Rf ((physRoles T Rf).coupon (.edge o)))) (a c : Lab) :
    Matrix ((cutFibre pd Rd Pl).Idx (.letter (cutL (.odd o))) a c)
      ((cutFibre pd Rd Pl).Idx (.letter (cutL (.odd o))) a c) ℂ :=
  (cutFibre pd Rd Pl).map (edgeLetter (pd := pd) T Rf o h) a c

/-- The read projection of an odd letter on its fibre in the plain case. -/
abbrev cutPXP (o : Bool) (a c : Lab) :
    Matrix ((cutFibre pd Rd Pl).Idx (.letter (cutL (.odd o))) a c)
      ((cutFibre pd Rd Pl).Idx (.letter (cutL (.odd o))) a c) ℂ :=
  (cutFibre pd Rd Pl).map ⟨pd.RP (compiledLetterIdx Lf.period (.odd o)), pd.RP_memB _⟩ a c

/-- The left units on the fibre of an odd letter in the plain case. -/
abbrev cutLuP (o : Bool) (a c : Lab) (i : Blk) (p q : Fin B) :
    Matrix ((cutFibre pd Rd Pl).Idx (.letter (cutL (.odd o))) a c)
      ((cutFibre pd Rd Pl).Idx (.letter (cutL (.odd o))) a c) ℂ :=
  cutUnitL pd Rd Pl f (cutL (.odd o)) i p q a c

/-- The right units on the fibre of an odd letter in the plain case, their matrix indices exchanged. -/
abbrev cutRuP (o : Bool) (a c : Lab) (i : Blk) (p q : Fin B) :
    Matrix ((cutFibre pd Rd Pl).Idx (.letter (cutL (.odd o))) a c)
      ((cutFibre pd Rd Pl).Idx (.letter (cutL (.odd o))) a c) ℂ :=
  cutUnitR pd Rd Pl f (cutL (.odd o)) i q p a c

/-- **The source facts of the edge at the cut in the plain case** (Section 17): on the fibre of
its letter at every pair of labels the edge is zero or `E* E = E E* = κ P` for a real `κ ≠ 0`, and it carries the right
units into the span of the left units and the left units into the span of the right units. -/
structure CutEdgeSourceP : Prop where
  unitary : ∀ {extra : Finset ℂ} (Rf : PhysRecordField P (physCover T extra)) (o : Bool)
    (h : RoleParity (physRoleOf T Rf ((physRoles T Rf).coupon (.edge o)))) (a c : Lab),
    cutEdgeP pd Rd Pl T Rf o h a c = 0 ∨ ∃ κ : ℂ,
      (cutEdgeP pd Rd Pl T Rf o h a c)ᴴ * cutEdgeP pd Rd Pl T Rf o h a c = κ • cutPXP pd Rd Pl o a c ∧
      cutEdgeP pd Rd Pl T Rf o h a c * (cutEdgeP pd Rd Pl T Rf o h a c)ᴴ = κ • cutPXP pd Rd Pl o a c ∧
      κ ≠ 0 ∧ star κ = κ
  right : ∀ {extra : Finset ℂ} (Rf : PhysRecordField P (physCover T extra)) (o : Bool)
    (h : RoleParity (physRoleOf T Rf ((physRoles T Rf).coupon (.edge o)))) (a c : Lab) (i : Blk) (p q : Fin B),
    ∃ K : BlockAlg Blk B, cutEdgeP pd Rd Pl T Rf o h a c * cutRuP pd Rd f Pl o a c i p q =
      repU (cutLuP pd Rd f Pl o a c) K * cutEdgeP pd Rd Pl T Rf o h a c
  left : ∀ {extra : Finset ℂ} (Rf : PhysRecordField P (physCover T extra)) (o : Bool)
    (h : RoleParity (physRoleOf T Rf ((physRoles T Rf).coupon (.edge o)))) (a c : Lab) (i : Blk) (p q : Fin B),
    ∃ K : BlockAlg Blk B, cutEdgeP pd Rd Pl T Rf o h a c * cutLuP pd Rd f Pl o a c i p q =
      repU (cutRuP pd Rd f Pl o a c) K * cutEdgeP pd Rd Pl T Rf o h a c

variable {pd Rd f Pl T}

section Units

variable (hf : StateMatrixUnits _ _ Rd f)
  (hRP : ∀ x, pd.RP x = cutReadProj pd.Z ((compiledLetterIdx Lf.period).symm x))

include hf hRP in
/-- The left units of the edge at the cut form a unit system for the plain odd projection. -/
theorem cutLuP_unitSys (o : Bool) (a c : Lab) : UnitSys (cutPXP pd Rd Pl o a c) (cutLuP pd Rd f Pl o a c) :=
  have h := cutMatrixUnits_X Pl hf hRP o
  ⟨fun i p q i' p' q' => h.mulL a c i p q i' p' q', h.sumL a c, fun i p q => h.adjL a c i p q⟩

include hf hRP in
/-- The right units of the edge at the cut form a unit system for the plain odd projection. -/
theorem cutRuP_unitSys (o : Bool) (a c : Lab) : UnitSys (cutPXP pd Rd Pl o a c) (cutRuP pd Rd f Pl o a c) := by
  have h := cutMatrixUnits_X Pl hf hRP o
  refine ⟨fun i p q i' p' q' => ?_, h.sumR a c, fun i p q => h.adjR a c i q p⟩
  change cutUnitR pd Rd Pl f _ i q p a c * cutUnitR pd Rd Pl f _ i' q' p' a c =
    if i = i' ∧ q = p' then cutUnitR pd Rd Pl f _ i q' p a c else 0
  rw [h.mulR]
  by_cases hc : i = i' ∧ q = p'
  · rw [ite_eq_left ⟨hc.1, hc.2.symm⟩, ite_eq_left hc]
  · rw [ite_eq_right (fun h' => hc ⟨h'.1, h'.2.symm⟩), ite_eq_right hc]

end Units

/-- The trivial grading power is the identity. -/
theorem gpow_one_one {n : Type} [Fintype n] [DecidableEq n] (s : ZMod 2) : gpow (1 : Matrix n n ℂ) s = 1 := by
  unfold gpow
  split_ifs <;> rfl

/-- Every family is graded of degree zero by the trivial grading. -/
theorem gradedFam_one {n : Type} [Fintype n] [DecidableEq n] (F : Blk → Fin B → Fin B → Matrix n n ℂ) :
    GradedFam (1 : Matrix n n ℂ) (fun _ _ => 0) F := fun i p q => by
  simp only [Matrix.one_mul, Matrix.mul_one, add_zero, SymPlGH.Algebra.Super.sgn_zero, one_smul]

/-- **The source data of a unitary edge with the trivial grading.** -/
theorem sourceData_one {n : Type} [Fintype n] [DecidableEq n] {Pm E : Matrix n n ℂ} {κ : ℂ}
    (h₁ : Eᴴ * E = κ • Pm) (h₂ : E * Eᴴ = κ • Pm) (hκ : κ ≠ 0) (hκr : star κ = κ) : SourceData Pm 1 E κ where
  sq := Matrix.one_mul 1
  adj := conjTranspose_one
  comm_P := by rw [Matrix.one_mul, Matrix.mul_one]
  comm_E := by rw [Matrix.one_mul, Matrix.mul_one]
  left := h₁
  right := h₂
  ne := hκ
  real := hκr

/-! ## The implementers of the edge -/

section Impl

variable (hf : StateMatrixUnits _ _ Rd f)
  (hRP : ∀ x, pd.RP x = cutReadProj pd.Z ((compiledLetterIdx Lf.period).symm x)) (hB : 0 < B)
  (S : CutEdgeSourceP pd Rd f Pl T)
  (hsame : ∀ {extra extra' : Finset ℂ} (Rf : PhysRecordField P (physCover T extra))
    (Rf' : PhysRecordField P (physCover T extra')) (o : Bool)
    (h : RoleParity (physRoleOf T Rf ((physRoles T Rf).coupon (.edge o))))
    (h' : RoleParity (physRoleOf T Rf' ((physRoles T Rf').coupon (.edge o)))),
    edgeLetter (pd := pd) T Rf o h = edgeLetter (pd := pd) T Rf' o h')

include hsame in
/-- The plain edge at the cut does not depend on the record field used to read it. -/
theorem cutEdgeP_eq {extra extra' : Finset ℂ} (Rf : PhysRecordField P (physCover T extra))
    (Rf' : PhysRecordField P (physCover T extra')) (o : Bool)
    (h : RoleParity (physRoleOf T Rf ((physRoles T Rf).coupon (.edge o))))
    (h' : RoleParity (physRoleOf T Rf' ((physRoles T Rf').coupon (.edge o)))) (a c : Lab) :
    cutEdgeP pd Rd Pl T Rf o h a c = cutEdgeP pd Rd Pl T Rf' o h' a c := by
  unfold cutEdgeP
  rw [hsame Rf Rf' o h h']

include hf hRP hB S hsame in
/-- **The edge carries the right units to the left units conjugated by an implementer** (Lemmas 17.20 and 17.27), at
a pair of labels and for every record field. -/
theorem exists_cutEdgeImplPR (o : Bool) (a c : Lab) : ∃ I : UnitImpl Blk B,
    ∀ {extra : Finset ℂ} (Rf : PhysRecordField P (physCover T extra))
      (h : RoleParity (physRoleOf T Rf ((physRoles T Rf).coupon (.edge o)))) (i : Blk) (p q : Fin B),
      I.conj (cutLuP pd Rd f Pl o a c) i p q * cutEdgeP pd Rd Pl T Rf o h a c =
        cutEdgeP pd Rd Pl T Rf o h a c * cutRuP pd Rd f Pl o a c i p q := by
  by_cases hex : ∃ (extra : Finset ℂ) (Rf : PhysRecordField P (physCover T extra)),
      RoleParity (physRoleOf T Rf ((physRoles T Rf).coupon (.edge o)))
  · obtain ⟨extra₀, Rf₀, h₀⟩ := hex
    rcases S.unitary Rf₀ o h₀ a c with hz | ⟨κ, h₁, h₂, hκ, hκr⟩
    · refine ⟨UnitImpl.refl Blk B, fun Rf h i p q => ?_⟩
      rw [cutEdgeP_eq hsame Rf Rf₀ o h h₀, hz, Matrix.zero_mul, Matrix.mul_zero]
    · obtain ⟨I, -, hlaw⟩ := exists_edgeImpl (upar := fun _ _ => 0) (sourceData_one h₁ h₂ hκ hκr) hB
        (cutRuP_unitSys hf hRP o a c) (gradedFam_one _) (cutLuP_unitSys hf hRP o a c) (gradedFam_one _)
        (fun i p q => by
          obtain ⟨K, hK⟩ := S.right Rf₀ o h₀ a c i p q
          exact ⟨K, by rw [gpow_one_one, Matrix.mul_one]; exact hK⟩)
        (fun i p q => by
          obtain ⟨K, hK⟩ := S.left Rf₀ o h₀ a c i p q
          exact ⟨K, by rw [gpow_one_one, Matrix.mul_one]; exact hK⟩)
      refine ⟨I, fun Rf h i p q => ?_⟩
      rw [cutEdgeP_eq hsame Rf Rf₀ o h h₀]
      have e := hlaw i p q
      simp only [gpow_one_one, Matrix.mul_one, add_zero, zero_mul, SymPlGH.Algebra.Super.sgn_zero, one_smul] at e
      exact e.symm
  · exact ⟨UnitImpl.refl Blk B, fun Rf h => absurd ⟨_, Rf, h⟩ hex⟩

include hf hRP hB S hsame in
/-- **The edge carries the left units to the right units conjugated by an implementer** (Lemmas 17.20 and 17.27), at
a pair of labels and for every record field. -/
theorem exists_cutEdgeImplPL (o : Bool) (a c : Lab) : ∃ I : UnitImpl Blk B,
    ∀ {extra : Finset ℂ} (Rf : PhysRecordField P (physCover T extra))
      (h : RoleParity (physRoleOf T Rf ((physRoles T Rf).coupon (.edge o)))) (i : Blk) (p q : Fin B),
      I.conj (fun j r s => cutUnitR pd Rd Pl f (cutL (.odd o)) j r s a c) i p q * cutEdgeP pd Rd Pl T Rf o h a c =
        cutEdgeP pd Rd Pl T Rf o h a c * cutLuP pd Rd f Pl o a c i q p := by
  by_cases hex : ∃ (extra : Finset ℂ) (Rf : PhysRecordField P (physCover T extra)),
      RoleParity (physRoleOf T Rf ((physRoles T Rf).coupon (.edge o)))
  · obtain ⟨extra₀, Rf₀, h₀⟩ := hex
    rcases S.unitary Rf₀ o h₀ a c with hz | ⟨κ, h₁, h₂, hκ, hκr⟩
    · refine ⟨UnitImpl.refl Blk B, fun Rf h i p q => ?_⟩
      rw [cutEdgeP_eq hsame Rf Rf₀ o h h₀, hz, Matrix.zero_mul, Matrix.mul_zero]
    · obtain ⟨I, -, hlaw⟩ := exists_edgeImpl (upar := fun _ _ => 0) (sourceData_one h₁ h₂ hκ hκr) hB
        (cutLuP_unitSys hf hRP o a c) (gradedFam_one _) (cutRuP_unitSys hf hRP o a c) (gradedFam_one _)
        (fun i p q => by
          obtain ⟨K, hK⟩ := S.left Rf₀ o h₀ a c i p q
          exact ⟨K, by rw [gpow_one_one, Matrix.mul_one]; exact hK⟩)
        (fun i p q => by
          obtain ⟨K, hK⟩ := S.right Rf₀ o h₀ a c i p q
          exact ⟨K, by rw [gpow_one_one, Matrix.mul_one]; exact hK⟩)
      refine ⟨I.swapT, fun Rf h i p q => ?_⟩
      rw [cutEdgeP_eq hsame Rf Rf₀ o h h₀, UnitImpl.swapT_conj]
      have e := hlaw i q p
      simp only [gpow_one_one, Matrix.mul_one, add_zero, zero_mul, SymPlGH.Algebra.Super.sgn_zero, one_smul] at e
      exact e.symm
  · exact ⟨UnitImpl.refl Blk B, fun Rf h => absurd ⟨_, Rf, h⟩ hex⟩

/-- **The implementer of the edge from the right units to the left units** in the plain case, at a pair of labels. -/
def cutEdgeImplPR (o : Bool) (a c : Lab) : UnitImpl Blk B :=
  Classical.choose (exists_cutEdgeImplPR hf hRP hB S hsame o a c)

/-- **The implementer of the edge from the left units to the right units** in the plain case, at a pair of labels. -/
def cutEdgeImplPL (o : Bool) (a c : Lab) : UnitImpl Blk B :=
  Classical.choose (exists_cutEdgeImplPL hf hRP hB S hsame o a c)

/-- The right implementer of the plain edge at the cut satisfies the right edge law. -/
theorem cutEdgeImplPR_spec (o : Bool) (a c : Lab) {extra : Finset ℂ} (Rf : PhysRecordField P (physCover T extra))
    (h : RoleParity (physRoleOf T Rf ((physRoles T Rf).coupon (.edge o)))) (i : Blk) (p q : Fin B) :
    (cutEdgeImplPR hf hRP hB S hsame o a c).conj (cutLuP pd Rd f Pl o a c) i p q * cutEdgeP pd Rd Pl T Rf o h a c =
      cutEdgeP pd Rd Pl T Rf o h a c * cutRuP pd Rd f Pl o a c i p q :=
  Classical.choose_spec (exists_cutEdgeImplPR hf hRP hB S hsame o a c) Rf h i p q

/-- The left implementer of the plain edge at the cut satisfies the left edge law. -/
theorem cutEdgeImplPL_spec (o : Bool) (a c : Lab) {extra : Finset ℂ} (Rf : PhysRecordField P (physCover T extra))
    (h : RoleParity (physRoleOf T Rf ((physRoles T Rf).coupon (.edge o)))) (i : Blk) (p q : Fin B) :
    (cutEdgeImplPL hf hRP hB S hsame o a c).conj (fun j r s => cutUnitR pd Rd Pl f (cutL (.odd o)) j r s a c) i p q *
        cutEdgeP pd Rd Pl T Rf o h a c =
      cutEdgeP pd Rd Pl T Rf o h a c * cutLuP pd Rd f Pl o a c i q p :=
  Classical.choose_spec (exists_cutEdgeImplPL hf hRP hB S hsame o a c) Rf h i p q

/-- **The unit laws of the edge in the plain case** (the field `hmEdge`; Lemmas 17.20 and 17.27): on the words of
the edge coupon the left units conjugated by `cutEdgeImplPR` pass the edge as the transposed right units, and
the right units conjugated by `cutEdgeImplPL` as the transposed left units. -/
theorem cutPlain_hmEdge {extra : Finset ℂ} (Rf : PhysRecordField P (physCover T extra)) (o : Bool)
    (h : RoleParity (physRoleOf T Rf ((physRoles T Rf).coupon (.edge o)))) (i : Blk) (p q : Fin B) (a c : Lab) :
    cutShape T Rf (cutPlain pd Rd Pl) (unitConjF (cutEdgeImplPR hf hRP hB S hsame o a c) (cutUnitL pd Rd Pl f))
          (cutSigOut T Rf (.edge o)) 0 i p q a c * cutRoleF T Rf (cutPlain pd Rd Pl) (.edge o) h a c =
        cutRoleF T Rf (cutPlain pd Rd Pl) (.edge o) h a c *
          cutShape T Rf (cutPlain pd Rd Pl) (cutUnitR pd Rd Pl f) (cutSigIn T Rf (.edge o)) 0 i q p a c ∧
      cutShape T Rf (cutPlain pd Rd Pl) (unitConjF (cutEdgeImplPL hf hRP hB S hsame o a c) (cutUnitR pd Rd Pl f))
          (cutSigOut T Rf (.edge o)) 0 i p q a c * cutRoleF T Rf (cutPlain pd Rd Pl) (.edge o) h a c =
        cutRoleF T Rf (cutPlain pd Rd Pl) (.edge o) h a c *
          cutShape T Rf (cutPlain pd Rd Pl) (cutUnitL pd Rd Pl f) (cutSigIn T Rf (.edge o)) 0 i q p a c :=
  ⟨RegularFibre.shapeAt_letterMap (cutFibre pd Rd Pl) (someL (physLetterT T Rf)) (cutPlain pd Rd Pl) _ _
      ((physRoles T Rf).letter (.odd o)) (cutSigIn_edge T Rf o) (cutSigOut_edge T Rf o) (cutCoupon T Rf (.edge o) h)
      _ _ a c (cutEdgeImplPR_spec hf hRP hB S hsame o a c Rf h i p q),
    RegularFibre.shapeAt_letterMap (cutFibre pd Rd Pl) (someL (physLetterT T Rf)) (cutPlain pd Rd Pl) _ _
      ((physRoles T Rf).letter (.odd o)) (cutSigIn_edge T Rf o) (cutSigOut_edge T Rf o) (cutCoupon T Rf (.edge o) h)
      _ _ a c (cutEdgeImplPL_spec hf hRP hB S hsame o a c Rf h i p q)⟩

include hf hRP hB S hsame in
/-- **Implementers of the edge with its unit laws exist in the plain case** (Lemmas 17.20 and 17.27): the
implementers `cutEdgeImplPR`, `cutEdgeImplPL` (`cutPlain_hmEdge`). -/
theorem exists_cutPlain_edgeLaws : ∃ edgeΨ edgeΦ : Bool → Lab → Lab → UnitImpl Blk B,
    ∀ {extra : Finset ℂ} (Rf : PhysRecordField P (physCover T extra)) (o : Bool)
      (h : RoleParity (physRoleOf T Rf ((physRoles T Rf).coupon (.edge o)))) (i : Blk) (p q : Fin B) (a c : Lab),
      cutShape T Rf (cutPlain pd Rd Pl) (unitConjF (edgeΨ o a c) (cutUnitL pd Rd Pl f)) (cutSigOut T Rf (.edge o)) 0
            i p q a c * cutRoleF T Rf (cutPlain pd Rd Pl) (.edge o) h a c =
          cutRoleF T Rf (cutPlain pd Rd Pl) (.edge o) h a c *
            cutShape T Rf (cutPlain pd Rd Pl) (cutUnitR pd Rd Pl f) (cutSigIn T Rf (.edge o)) 0 i q p a c ∧
        cutShape T Rf (cutPlain pd Rd Pl) (unitConjF (edgeΦ o a c) (cutUnitR pd Rd Pl f)) (cutSigOut T Rf (.edge o)) 0
            i p q a c * cutRoleF T Rf (cutPlain pd Rd Pl) (.edge o) h a c =
          cutRoleF T Rf (cutPlain pd Rd Pl) (.edge o) h a c *
            cutShape T Rf (cutPlain pd Rd Pl) (cutUnitL pd Rd Pl f) (cutSigIn T Rf (.edge o)) 0 i q p a c :=
  ⟨cutEdgeImplPR hf hRP hB S hsame, cutEdgeImplPL hf hRP hB S hsame,
    fun Rf o h i p q a c => cutPlain_hmEdge hf hRP hB S hsame Rf o h i p q a c⟩

end Impl

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord
