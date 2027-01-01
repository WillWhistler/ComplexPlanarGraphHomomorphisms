module

public import SymPlGH.Evaluation.Ordinary.Record.Cut.CutFermionOddUnits
public import SymPlGH.Evaluation.Ordinary.Record.Cut.CutFermionLeaf
public import SymPlGH.Evaluation.Ordinary.Record.Cut.CutGateImpls
public import SymPlGH.Evaluation.Ordinary.Record.Cut.CutVecUnitLawsC
public import SymPlGH.Evaluation.Ordinary.Record.Cut.CutVecUnitLawsD
public import SymPlGH.Evaluation.Ordinary.Record.Cut.Notation

/-!
# The units of the neutral algebra on the fermionic fibre at the cut from matrix-unit vectors

See Lemmas 17.27 and 17.16.

Matrix-unit vectors `x_{ipq}` of the neutral fibre over the pairs, homogeneous of the degrees `π_p + π_q`, with charts
resolving a neutral part of the fibres kept by the lines, multiply the letters carrying units on the left and on the
right (`cutUnitLF`, `cutUnitRF`). With the field lines having one coordinate at each pair `(a, τ a)`, the tags of the
units (`UnitTagsF`) and the edge with its two super anti-isomorphisms (`UnitEdgeF`), they give the units of the neutral
algebra on the fermionic fibre (`OddUnitsF.ofVecUnits`): the unit laws of the coupon maps from the module laws of the
palette at the cut, the line gates through the implementers of the neutral isomorphisms of the lines (`balancedImpls`),
all homogeneous of their degrees.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

namespace Ribbon

open CategoryTheory MonoidalCategory Idempotents
open SymPlGH.Evaluation.Parity SymPlGH.Decision.Spaces Word
open SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Ordinary LabelProp Strand CodeLegs
open SymPlGH.Evaluation.Symmetric SymPlGH.ComplexDagger SymPlGH.CompactOpening SymPlGH.IdempotentCompletion
open SymPlGH.Evaluation.Ordinary.Palette (statePalette PLetter RoleParity)
open PlanarCounting.Statement SymPlGH.GHStatement
open Matrix
open SymPlGH.Algebra.Super (gradingOp sgn)
open scoped Matrix

universe u v

attribute [local instance] karoubiLinear IdempotentCompletion.monoidal
  CompactOpening.karoubi_monoidal_preadditive CompactOpening.karoubi_monoidal_linear
attribute [local instance] LabelledSuperFibre.idxFintype LabelledSuperFibre.idxDecEq

variable {q : ℕ} {P : Presentation q}
  {Lf : SymPlGH.Assembly.OrdinaryLift fun x y => P.field.complexEmbedding (Matrix.of P.interaction.table x y)}
  {hdiag : ∀ a, Lf.core a a = 1} {scale : Lf.scale = 1}
  {frt : SymPlGH.FiniteType.OrdinaryFRT (Matrix.of P.interaction.table)}
  {r₀ : ℕ} {hr₀ : Odd r₀} {hrh₀ : r₀ < Lf.period} {hW₀ : ∃ a, liftMoment Lf a r₀ ≠ 0} [NeZero Lf.period]
  (pd : CutPalData Lf hdiag scale frt hr₀ hrh₀ hW₀)
  {Q : Type} [Category.{0} Q] [Preadditive Q] [Linear ℂ Q] [MonoidalCategory Q]
  [MonoidalPreadditive Q] [MonoidalLinear ℂ Q] {d : MonoidalDagger Q}
  (R : GeneratedReading (DaggerKaroubi.monoidalDagger d)
    (statePalette (physPaletteData Lf hdiag scale frt hr₀ hrh₀ hW₀) (physWords Lf hdiag scale frt hr₀ hrh₀ hW₀)))
  [∀ X Y : DaggerKaroubi d.toComplexDagger, FiniteDimensional ℂ (X ⟶ Y)]
  {J₀ : Type} [Fintype J₀] [DecidableEq J₀] {Pl : PointedLabels (DaggerKaroubi.monoidalDagger d) (J₀ × Bool)}
  {fo : DaggerKaroubi d.toComplexDagger} {ε : fo ⊗ fo ≅ 𝟙_ (DaggerKaroubi d.toComplexDagger)}
  (Mv : FermionMove Pl fo ε)
  {Dp : ℕ} (O : OpenedPoints (DaggerKaroubi.monoidalDagger d) ((cutReadingB pd R).w (.letter none)) Dp)

open scoped Notation.Tu Notation.RgF Notation.PpF_parF Notation.CF


variable {Gl : Type} [CommGroup Gl] [DecidableEq Gl]
  {Gy : PLetter Lf.period → Type} [∀ y, Fintype (Gy y)] [∀ y, DecidableEq (Gy y)]
  (Tf : ∀ y, Gy y → ∀ a b : J₀, Matrix ((RgF).Idx (.letter y) a b) ((RgF).Idx (.letter y) a b) ℂ)
  (grOf : ∀ y, Gy y → Gl) (μ : ℕ) (ιA : ∀ y, Gy y → Gy y)
  {Blk : Type} [Fintype Blk] [DecidableEq Blk] {B : ℕ}

/-- **The tags of the units** (Lemmas 17.16 and 17.19, Clifford summands): the blocks of the tags of `A`
and of the opened points of the typed `X`, and the
commutation of the grade readers and the controlled projectors with the units `mL`, `mR`. -/
structure UnitTagsF (mL mR : ∀ y : PLetter Lf.period, Blk → Fin B → Fin B → ∀ a b : J₀,
    Matrix ((RgF).Idx (.letter y) a b) ((RgF).Idx (.letter y) a b) ℂ) : Type 1 where
  -- the blocks of the tags of `A`, on the left and on the right; the tag involution reverses them
  blkOf : Gy (cutL .even) → Blk × Blk
  hιblk : ∀ g, blkOf (ιA _ g) = (blkOf g).swap
  -- the centre choices of the opened points on a typed `X` and its dual, a pair of blocks (Lemma 17.27: the
  -- output tags specify the block and k, and a tag specifies a full opened point, including the two centre
  -- choices)
  blkXv : Bool → Fin Dp → Blk × Blk
  -- the component of the controlled projector of a typed `X` at an opened point lies under the block units of the
  -- centre choices of the point
  hRQXblk : ∀ (o : Bool) (v : Fin Dp) (b c : J₀),
    codeCompOf CF ⟨pd.RQ (compiledLetterIdx Lf.period (.odd o)), pd.RQ_memB _⟩ b c v =
      (∑ p, mL (cutL (.odd o)) (blkXv o v).1 p p b c) * (∑ q, mR (cutL (.odd o)) (blkXv o v).2 q q b c) *
        codeCompOf CF ⟨pd.RQ (compiledLetterIdx Lf.period (.odd o)), pd.RQ_memB _⟩ b c v
  -- the tags of `A` are the grade readers between the block units of their two blocks (the `P_g L_i R_j` of
  -- Lemma 17.19), the grade readers of `A` commute with the matrix units, and so do the components of the
  -- controlled projectors of `A`, `X` and its dual at the opened points of the tags
  hTagBlk : ∀ (g : Gy (cutL .even)) (b c : J₀), Tf (cutL .even) g b c =
    tagGradeSum Tf grOf (cutL .even) (grOf _ g) b c *
      (∑ p, mL (cutL .even) (blkOf g).1 p p b c) * (∑ q, mR (cutL .even) (blkOf g).2 q q b c)
  hGRm : ∀ (g : Gl) i p q (b c : J₀),
    tagGradeSum Tf grOf (cutL .even) g b c * mL (cutL .even) i p q b c =
        mL (cutL .even) i p q b c * tagGradeSum Tf grOf (cutL .even) g b c ∧
      tagGradeSum Tf grOf (cutL .even) g b c * mR (cutL .even) i p q b c =
        mR (cutL .even) i p q b c * tagGradeSum Tf grOf (cutL .even) g b c
  hRQm : ∀ x : CompiledLetter Lf.period, ActsOn x → ∀ (v : Fin Dp) i p q (b c : J₀),
    codeCompOf CF ⟨pd.RQ (compiledLetterIdx Lf.period x), pd.RQ_memB _⟩ b c v * mL (cutL x) i p q b c =
        mL (cutL x) i p q b c * codeCompOf CF ⟨pd.RQ (compiledLetterIdx Lf.period x), pd.RQ_memB _⟩ b c v ∧
      codeCompOf CF ⟨pd.RQ (compiledLetterIdx Lf.period x), pd.RQ_memB _⟩ b c v * mR (cutL x) i p q b c =
        mR (cutL x) i p q b c * codeCompOf CF ⟨pd.RQ (compiledLetterIdx Lf.period x), pd.RQ_memB _⟩ b c v

/-- **The edge with its super anti-isomorphisms** (Lemma 17.20): the implementers on the rows
and on the columns of the output, homogeneous, and the unit law of the edge with the sign `(-1)^(π_p (π_p + π_q))` and
the parity of the output to the power `π_p + π_q`. -/
structure UnitEdgeF (upar : Blk → Fin B → ZMod 2) (mL mR : ∀ y : PLetter Lf.period, Blk → Fin B → Fin B → ∀ a b : J₀,
    Matrix ((RgF).Idx (.letter y) a b) ((RgF).Idx (.letter y) a b) ℂ) : Type where
  edgeΨ : Bool → J₀ → J₀ → UnitImpl Blk B
  edgeΦ : Bool → J₀ → J₀ → UnitImpl Blk B
  hΨ : ∀ o a c i r p q s, (edgeΨ o a c).W i r p * (edgeΨ o a c).Wi i q s ≠ 0 →
    upar ((edgeΨ o a c).blk i) r + upar i p = upar ((edgeΨ o a c).blk i) s + upar i q
  hΦ : ∀ o a c i r p q s, (edgeΦ o a c).W i r p * (edgeΦ o a c).Wi i q s ≠ 0 →
    upar ((edgeΦ o a c).blk i) r + upar i p = upar ((edgeΦ o a c).blk i) s + upar i q
  hmEdge : ∀ {extra : Finset ℂ} (Rf : PhysRecordField P (physCover Tu extra)) (o : Bool)
    (h : RoleParity (physRoleOf Tu Rf ((physRoles Tu Rf).coupon (.edge o)))) i p q (a c : J₀),
    cutRoleF Tu Rf (PpF) (.edge o) h a c * cutShape Tu Rf (PpF) mR (cutSigIn Tu Rf (.edge o)) 0 i q p a c =
        sgn (upar i p * (upar i p + upar i q)) •
          (cutShape Tu Rf (PpF) (unitConjF (edgeΨ o a c) mL) (cutSigOut Tu Rf (.edge o)) 0 i p q a c *
            cutParPow Tu Rf (PpF) parF (upar i p + upar i q) (cutSigOut Tu Rf (.edge o)) a c *
              cutRoleF Tu Rf (PpF) (.edge o) h a c) ∧
      cutRoleF Tu Rf (PpF) (.edge o) h a c * cutShape Tu Rf (PpF) mL (cutSigIn Tu Rf (.edge o)) 0 i q p a c =
        sgn (upar i p * (upar i p + upar i q)) •
          (cutShape Tu Rf (PpF) (unitConjF (edgeΦ o a c) mR) (cutSigOut Tu Rf (.edge o)) 0 i p q a c *
            cutParPow Tu Rf (PpF) parF (upar i p + upar i q) (cutSigOut Tu Rf (.edge o)) a c *
              cutRoleF Tu Rf (PpF) (.edge o) h a c)

variable {x : Blk → Fin B → Fin B → ∀ a : J₀, (RgF).Idx (.letter qStrandL) a a → ℂ}
  (τ : LineLetter Lf.period → J₀ ≃ J₀)
  (hτ : ∀ (ℓ : LineLetter Lf.period) (b c : J₀),
    Fintype.card ((RgF).Idx (.letter (cutL (.line ℓ.1 ℓ.2))) b c) = if c = τ ℓ b then 1 else 0)
  (upar : Blk → Fin B → ZMod 2)

/-- **The degree of each implementer of a family at each block for parities by block**, when it is homogeneous there,
and `0` otherwise. -/
def implDegOfB {Blk : Type} {B N : ℕ} {J₀ : Type} (I : GateImpls Blk B N J₀) (upar : Blk → Fin B → ZMod 2)
    (k : GateKey N J₀) (i : Blk) : ZMod 2 := by
  classical
  exact if h : ∃ δ : ZMod 2, ∀ r p, ((I.at k).W i r p ≠ 0 → upar ((I.at k).blk i) r = upar i p + δ) ∧
      ((I.at k).Wi i p r ≠ 0 → upar ((I.at k).blk i) r = upar i p + δ) then Classical.choose h else 0

/-- **Implementers of homogeneous conjugations are homogeneous of their degree**, for parities by block. -/
theorem himplDeg_of_homogB {Blk : Type} {B N : ℕ} {J₀ : Type} (I : GateImpls Blk B N J₀)
    (upar : Blk → Fin B → ZMod 2) (hB : 0 < B)
    (h : ∀ k i r p q s, (I.at k).W i r p * (I.at k).Wi i q s ≠ 0 →
      upar ((I.at k).blk i) r + upar i p = upar ((I.at k).blk i) s + upar i q)
    (k : GateKey N J₀) (i : Blk) (r p : Fin B) (hne : upar ((I.at k).blk i) r ≠ upar i p + implDegOfB I upar k i) :
    (I.at k).W i r p = 0 ∧ (I.at k).Wi i p r = 0 := by
  classical
  have hex := UnitImpl.deg_of_homog (I.at k) (upar ((I.at k).blk i)) (upar i) hB i (h k i)
  have hd : implDegOfB I upar k i = Classical.choose hex := by
    unfold implDegOfB
    split_ifs
    rfl
  rw [hd] at hne
  have hs := Classical.choose_spec hex r p
  exact ⟨by_contra fun hW => hne (hs.1 hW), by_contra fun hW => hne (hs.2 hW)⟩

/-- **The implementers of the gates for the units of matrix-unit vectors** (Lemma 17.27): the edge from
its super anti-isomorphisms, the line exchange, the weights and the odd leaf through the neutral isomorphisms of their
lines, twisted by the sign of the line coordinate at the left label, the right sides of the weights trivial. -/
def balancedImpls (x : Blk → Fin B → Fin B → ∀ a : J₀, (RgF).Idx (.letter qStrandL) a a → ℂ)
    (edgeΨ edgeΦ : Bool → J₀ → J₀ → UnitImpl Blk B) : GateImpls Blk B Lf.period J₀ where
  edgeΨ := edgeΨ
  edgeΦ := edgeΦ
  exchL ℓ _ a _ := lineImplL pd R Mv x τ hτ upar ℓ a
  exchR ℓ _ a c := lineImplR pd R Mv x τ hτ upar ℓ a c
  evenFieldL r a _ := lineImplL pd R Mv x τ hτ upar (r, false) a
  evenFieldR _ _ _ := UnitImpl.refl Blk B
  oddFieldL r o a _ := lineImplL pd R Mv x τ hτ upar (r, !o) a
  oddFieldR _ _ _ _ := UnitImpl.refl Blk B
  oddLeaf r o a _ := lineImplLeaf pd R Mv x τ hτ upar (r, o) a

/-- **The implementers of the gates are homogeneous** when those of the edge are. -/
theorem balancedImpls_homog (x : Blk → Fin B → Fin B → ∀ a : J₀, (RgF).Idx (.letter qStrandL) a a → ℂ)
    (edgeΨ edgeΦ : Bool → J₀ → J₀ → UnitImpl Blk B)
    (hΨ : ∀ o a c i r p q s, (edgeΨ o a c).W i r p * (edgeΨ o a c).Wi i q s ≠ 0 →
    upar ((edgeΨ o a c).blk i) r + upar i p = upar ((edgeΨ o a c).blk i) s + upar i q)
    (hΦ : ∀ o a c i r p q s, (edgeΦ o a c).W i r p * (edgeΦ o a c).Wi i q s ≠ 0 →
    upar ((edgeΦ o a c).blk i) r + upar i p = upar ((edgeΦ o a c).blk i) s + upar i q)
    (k : GateKey Lf.period J₀) (i : Blk) (r p q s : Fin B)
    (h : ((balancedImpls pd R Mv τ hτ upar x edgeΨ edgeΦ).at k).W i r p *
      ((balancedImpls pd R Mv τ hτ upar x edgeΨ edgeΦ).at k).Wi i q s ≠ 0) :
    upar (((balancedImpls pd R Mv τ hτ upar x edgeΨ edgeΦ).at k).blk i) r + upar i p =
      upar (((balancedImpls pd R Mv τ hτ upar x edgeΨ edgeΦ).at k).blk i) s + upar i q := by
  rcases k with ⟨o, a, c⟩ | ⟨o, a, c⟩ | ⟨ℓ, o, a, c⟩ | ⟨ℓ, o, a, c⟩ | ⟨r₁, a, c⟩ | ⟨r₁, a, c⟩ | ⟨r₁, o, a, c⟩ |
    ⟨r₁, o, a, c⟩ | ⟨r₁, o, a, c⟩
  · exact hΨ o a c i r p q s h
  · exact hΦ o a c i r p q s h
  · exact UnitImpl.twist_homog _ upar _ (lineImplF_homog pd R Mv x τ hτ upar ℓ a) i r p q s h
  · exact UnitImpl.twist_homog _ upar _ (lineImplF_homog pd R Mv x τ hτ upar ℓ _) i r p q s h
  · exact UnitImpl.twist_homog _ upar _ (lineImplF_homog pd R Mv x τ hτ upar _ a) i r p q s h
  · exact UnitImpl.refl_homog' Blk B upar i r p q s h
  · exact UnitImpl.twist_homog _ upar _ (lineImplF_homog pd R Mv x τ hτ upar _ a) i r p q s h
  · exact UnitImpl.refl_homog' Blk B upar i r p q s h
  · exact UnitImpl.twist_homog _ upar _ (lineUnpassImplF_homog pd R Mv x τ hτ upar _ a) i r p q s h

/-- **The units of the neutral algebra on the fermionic fibre from matrix-unit vectors** (Lemmas 17.27 and 17.16):
from homogeneous matrix-unit vectors of the neutral fibre over the pairs with charts resolving a neutral part of the
fibres kept by the lines, the read projections of the palette those of the record palette, field lines with one
coordinate at each pair `(a, τ a)`, the tags of the units and the edge. -/
def OddUnitsF.ofVecUnits [NeZero μ] [NeZero B] (tagTr : Fin Dp → Gl) (M : PLetter Lf.period → ℕ)
    (hMA : M (cutL .even) = B * B * μ)
    (hRP : ∀ x, pd.RP x = Palette.cutReadProj pd.Z ((compiledLetterIdx Lf.period).symm x))
    (hx : RegularFibre.VecUnits ((RgF).mulFam (mulF pd)) ((RgF).cupVec (mulF pd) (unitF pd))
      ((RgF).unitVec (unitF pd)) x)
    {Q : ∀ a : J₀, Matrix ((RgF).Idx (.letter qStrandL) a a) ((RgF).Idx (.letter qStrandL) a a) ℂ}
    (hC : NeutralChart pd R Mv x Q) (hL : LinePassesNeutral pd R Mv τ hτ Q)
    (hxpar : ∀ i p q a, gradingOp (parF (.letter qStrandL) a a) *ᵥ x i p q a = sgn (upar i p + upar i q) • x i p q a)
    (hupar2 : μ = 2 → ∀ i p, upar i p = 0)
    (TG : UnitTagsF pd R Mv O Tf grOf ιA (cutUnitLF pd R Mv x) (cutUnitRF pd R Mv x))
    (E : UnitEdgeF pd R Mv upar (cutUnitLF pd R Mv x) (cutUnitRF pd R Mv x)) :
    OddUnitsF pd R Mv O tagTr Tf M grOf μ ιA where
  B := B
  hMA := hMA
  Blk := Blk
  mL := cutUnitLF pd R Mv x
  mR := cutUnitRF pd R Mv x
  hmActA := cutF_matrixUnitActsA (pd := pd) (R := R) (Mv := Mv) (x := x) hx
  hmActX := cutF_matrixUnitActsX (pd := pd) (R := R) (Mv := Mv) (x := x) hx hRP
  upar := upar
  hmPar := cutF_unitPar (pd := pd) (R := R) (Mv := Mv) (x := x) upar hxpar
  blkOf := TG.blkOf
  hιblk := TG.hιblk
  blkXv := TG.blkXv
  hRQXblk := TG.hRQXblk
  hTagBlk := TG.hTagBlk
  hGRm := TG.hGRm
  hRQm := TG.hRQm
  impl := balancedImpls pd R Mv τ hτ upar x E.edgeΨ E.edgeΦ
  hupar2 := hupar2
  implDeg := implDegOfB (balancedImpls pd R Mv τ hτ upar x E.edgeΨ E.edgeΦ) upar
  himplDeg := himplDeg_of_homogB _ upar (Nat.pos_of_ne_zero (NeZero.ne B))
    (balancedImpls_homog pd R Mv τ hτ upar x E.edgeΨ E.edgeΦ E.hΨ E.hΦ)
  hmCopy := (cutF_unitCopySplitCup (pd := pd) (R := R) (Mv := Mv) (T := Tu) (x := x) hRP hx).1
  hmCounit := cutF_unitCounit (pd := pd) (R := R) (Mv := Mv) (T := Tu) (x := x) hx
  hmRoot := cutF_unitRoot (pd := pd) (R := R) (Mv := Mv) (T := Tu) (x := x)
  hmSplit := (cutF_unitCopySplitCup (pd := pd) (R := R) (Mv := Mv) (T := Tu) (x := x) hRP hx).2.1
  hmCup := (cutF_unitCopySplitCup (pd := pd) (R := R) (Mv := Mv) (T := Tu) (x := x) hRP hx).2.2
  hmCap := cutF_unitCap (pd := pd) (R := R) (Mv := Mv) (T := Tu) (x := x) hx
  hmEdge := E.hmEdge
  hmEvenField Rf r h i p q a c := cutF_unitEvenField pd R Mv τ hτ upar hx hC hL hxpar
    (Nat.pos_of_ne_zero (NeZero.ne B)) Tu Rf r h i p q a c
  hmOddField Rf r o h i p q a c := cutF_unitOddField pd R Mv τ hτ upar hx hC hL hxpar
    (Nat.pos_of_ne_zero (NeZero.ne B)) Tu Rf r o h i p q a c
  hmOddLeaf Rf r o h i p q a c := cutF_unitOddLeaf pd R Mv τ hτ upar hx hC hL hxpar
    (Nat.pos_of_ne_zero (NeZero.ne B)) Tu Rf r o h i p q a c
  hmExch Rf ℓ o h i p q a c := cutF_unitExch pd R Mv τ hτ upar hx hC hL hxpar
    (Nat.pos_of_ne_zero (NeZero.ne B)) Tu Rf ℓ o h i p q a c
  hmBlock := cutF_unitBlock (pd := pd) (R := R) (Mv := Mv) (T := Tu) (x := x)
  hmBend := cutF_unitBend (pd := pd) (R := R) (Mv := Mv) (T := Tu) (x := x) hRP hx

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord
