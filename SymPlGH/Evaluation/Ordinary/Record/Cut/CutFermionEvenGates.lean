module

public import SymPlGH.Evaluation.Ordinary.Record.Cut.CutGateImplsPair
public import SymPlGH.Evaluation.Ordinary.Record.Cut.CutFermionShapes
public import SymPlGH.Evaluation.Ordinary.Record.Cut.CutUnitLawsX
public import SymPlGH.Evaluation.Ordinary.Record.Cut.CutUnitLawsCup
public import SymPlGH.Evaluation.Ordinary.Record.Cut.CutUnitLawsBend
public import SymPlGH.Evaluation.Ordinary.Record.Cut.Notation

/-!
# The gate laws of the even matrix units over the pairs at the cut

Lemmas 17.8, 17.16, 17.20 and 17.27 and Theorem 17.23.

For matrix-unit states of the strand with coordinates in orthonormal points, the units on the regular fibre over the
labels `(c, s)` of the pairs satisfy the unit laws of the split, the cups, the caps, the blocks and the bends
(`cutUnitsR_split`, `cutUnitsR_cup`, `cutUnitsR_cap`, `cutUnitsR_block`, `cutUnitsR_bend`). Read block by block on the
fibre over the pairs, an operator at a position of a record word and the fibre of a coupon map are those of the regular
fibre at the labels `(a, false)` and `(c, s)` (`cutShapeF_eq`, `cutRoleF_pair`), and so is the image of the units
under an implementer (`unitConjF_liftPair`). The implementer of each line gate at these labels is the implementer on
the pairs at `(a, c)`, whatever `s` (`pairGateImpls`, `pairGateImpls_at`). So the laws of the line gates at the cut
hold on the fibre over the pairs for the units read block by block (`pairGate_evenField`, `pairGate_oddField`,
`pairGate_exch`, `pairGate_oddLeaf`), and so does the law of the edge for implementers of the edge on the pairs that
implement it at both labels `(c, false)` and `(c, true)` (`pairGate_edge`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.RegularFermionFibre

open SymPlGH.Decision.Spaces Word
open SymPlGH.Evaluation.Ordinary.TypedRecord (UnitImpl unitConjF)

variable {L : Type} {F : Alphabet L} {J₀ : Type} [Fintype J₀] [DecidableEq J₀] (R : RegularFermionFibre F J₀)

/-- **An identity of two products at the labels `(a, false)` and `(c, s)` for both `s` holds for the families read
block by block at `(a, c)`.** -/
theorem liftPair_mul_eq_at {X Y Y' Z : Word L} {H : ∀ a c : J₀ × Bool, Matrix (R.Idx Z a c) (R.Idx Y a c) ℂ}
    {K : ∀ a c : J₀ × Bool, Matrix (R.Idx Y a c) (R.Idx X a c) ℂ}
    {H' : ∀ a c : J₀ × Bool, Matrix (R.Idx Z a c) (R.Idx Y' a c) ℂ}
    {K' : ∀ a c : J₀ × Bool, Matrix (R.Idx Y' a c) (R.Idx X a c) ℂ} (a c : J₀)
    (h : ∀ s : Bool, H (a, false) (c, s) * K (a, false) (c, s) = H' (a, false) (c, s) * K' (a, false) (c, s)) :
    R.liftPair H a c * R.liftPair K a c = R.liftPair H' a c * R.liftPair K' a c := by
  rw [← R.liftPair_mul, ← R.liftPair_mul]
  simp only [liftPair, h]

variable {Blk : Type} {B : ℕ}

/-- **The image of a family under an implementer, read block by block, is the image of the family read block by
block.** -/
theorem unitConjF_liftPair (I : UnitImpl Blk B)
    (mF : ∀ y : L, Blk → Fin B → Fin B → ∀ a b : J₀ × Bool,
      Matrix (R.Idx (.letter y) a b) (R.Idx (.letter y) a b) ℂ) :
    unitConjF (Idx := fun y a b => R.fermionIdx (.letter y) a b) I (fun y i p q => R.liftPair (mF y i p q)) =
      fun y i p q => R.liftPair (unitConjF (Idx := fun y a b => R.Idx (.letter y) a b) I mF y i p q) := by
  funext y i p q a c
  have e : R.liftPair (fun a b => ∑ r, ∑ t, (I.W i r p * I.Wi i q t) • mF y (I.blk i) r t a b) a c =
      ∑ r, ∑ t, (I.W i r p * I.Wi i q t) • R.liftPair (mF y (I.blk i) r t) a c := by
    rw [R.liftPair_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [R.liftPair_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [R.liftPair_smul]
  exact e.symm

/-- **The image of a family commuting with the move under an implementer commutes with the move.** -/
theorem unitConjF_moveEquivariant (I : UnitImpl Blk B)
    (mF : ∀ y : L, Blk → Fin B → Fin B → ∀ a b : J₀ × Bool,
      Matrix (R.Idx (.letter y) a b) (R.Idx (.letter y) a b) ℂ)
    (hmv : ∀ y i p q, R.MoveEquivariant (mF y i p q)) (y : L) (i : Blk) (p q : Fin B) :
    R.MoveEquivariant (unitConjF (Idx := fun y a b => R.Idx (.letter y) a b) I mF y i p q) := fun a c => by
  simp only [unitConjF, UnitImpl.conj, Matrix.sum_mul, Matrix.mul_sum]
  refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun t _ => ?_
  rw [Matrix.smul_mul, Matrix.mul_smul, hmv y _ r t a c]

end SymPlGH.Evaluation.Ordinary.RegularFermionFibre

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

namespace Ribbon

open CategoryTheory MonoidalCategory Idempotents
open SymPlGH.Evaluation.Parity SymPlGH.Decision.Spaces Word
open SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Ordinary LabelProp Strand CodeLegs
open SymPlGH.Evaluation.Symmetric SymPlGH.ComplexDagger SymPlGH.CompactOpening SymPlGH.IdempotentCompletion
open SymPlGH.Evaluation.Ordinary.Palette (statePalette PLetter RoleParity StateMatrixUnits PointsOrth)
open PlanarCounting.Statement SymPlGH.GHStatement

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
  {J₀ : Type} [Fintype J₀] [DecidableEq J₀] {Pl : PointedLabels (DaggerKaroubi.monoidalDagger d) (J₀ × Bool)}
  {fo : DaggerKaroubi d.toComplexDagger} {ε : fo ⊗ fo ≅ 𝟙_ (DaggerKaroubi d.toComplexDagger)}
  (Mv : FermionMove Pl fo ε)
  {Blk : Type} [Fintype Blk] [DecidableEq Blk] {B : ℕ}

/-! ## The unit laws on the regular fibre over the labels of the pairs -/

section Regular

variable (Pl) (T : PhysTagsC Lf hdiag scale frt hr₀ hrh₀ hW₀)
  (f : Blk → Fin B → Fin B → (𝟙_ (DaggerKaroubi d.toComplexDagger) ⟶
    Rd.w (Word.letter (some CompiledLetter.even : PLetter Lf.period))))

/-- **The unit law of the split on the regular fibre over the labels of the pairs** (the field `hmSplit`). -/
theorem cutUnitsR_split (hf : StateMatrixUnits _ _ Rd f) :
    UnitLawSplit T (cutPlainR pd Rd Pl) (cutUnitL pd Rd Pl f) (cutUnitR pd Rd Pl f) :=
  cutUnits_split (pd := pd) (Rd := Rd) (Pl := Pl) (T := T) hf

/-- **The unit law of the cups on the regular fibre over the labels of the pairs** (the field `hmCup`). -/
theorem cutUnitsR_cup (hf : StateMatrixUnits _ _ Rd f) :
    UnitLawCup T (cutPlainR pd Rd Pl) (cutUnitL pd Rd Pl f) (cutUnitR pd Rd Pl f) :=
  cutUnits_cup (pd := pd) (Rd := Rd) (Pl := Pl) (T := T) hf

/-- **The unit law of the caps on the regular fibre over the labels of the pairs** (the field `hmCap`). -/
theorem cutUnitsR_cap (hf : StateMatrixUnits _ _ Rd f) :
    UnitLawCap T (cutPlainR pd Rd Pl) (cutUnitL pd Rd Pl f) (cutUnitR pd Rd Pl f) :=
  cutUnits_cap (pd := pd) (Rd := Rd) (Pl := Pl) (T := T) hf

/-- **The unit law of the blocks on the regular fibre over the labels of the pairs** (the field `hmBlock`). -/
theorem cutUnitsR_block :
    UnitLawBlock T (cutPlainR pd Rd Pl) (cutUnitL pd Rd Pl f) (cutUnitR pd Rd Pl f) :=
  cutUnits_block (pd := pd) (Rd := Rd) (Pl := Pl) (T := T) f

/-- **The unit law of the bends on the regular fibre over the labels of the pairs** (the field `hmBend`). -/
theorem cutUnitsR_bend (hf : StateMatrixUnits _ _ Rd f) :
    UnitLawBend T (cutPlainR pd Rd Pl) (cutUnitL pd Rd Pl f) (cutUnitR pd Rd Pl f) :=
  cutUnits_bend (pd := pd) (Rd := Rd) (Pl := Pl) (T := T) hf

end Regular

/-! ## The laws of the gates on the fibre over the pairs -/

section Gates

variable {k : ℕ} {u : Fin k → (𝟙_ (DaggerKaroubi d.toComplexDagger) ⟶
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
  (T : PhysTagsC Lf hdiag scale frt hr₀ hrh₀ hW₀) (edgeΨ edgeΦ : Bool → J₀ → J₀ → UnitImpl Blk B)

set_option hygiene false in
local notation "Im" => pairGateImpls Rd horth hMD hDM hf hc hx hB Pl edgeΨ edgeΦ
set_option hygiene false in
local notation "Ic" => cutGateImpls Rd horth hMD hDM hf hc hx hB Pl (fun o a c => edgeΨ o a.1 c.1)
  (fun o a c => edgeΦ o a.1 c.1)
open scoped Notation.mLR_mRR
set_option hygiene false in
local notation "mLF" => fun (y : PLetter Lf.period) (i : Blk) (p r : Fin B) =>
  (cutFermionFibre pd Rd Mv).liftPair (cutUnitL pd Rd Pl (fun i p q => coordPt u (cc (i, p, q))) y i p r)
set_option hygiene false in
local notation "mRF" => fun (y : PLetter Lf.period) (i : Blk) (p r : Fin B) =>
  (cutFermionFibre pd Rd Mv).liftPair (cutUnitR pd Rd Pl (fun i p q => coordPt u (cc (i, p, q))) y i p r)
set_option hygiene false in
local notation "PpF" => cutPlainF pd Rd Mv
open scoped Notation.PpR Notation.RF

/-- An operator at a position of a record word of the units read block by block. -/
theorem cutShapeF_unitL {extra : Finset ℂ} (Rf : PhysRecordField P (physCover T extra))
    (w : List (Fin (physTables T Rf).letters)) (n : ℕ) (i : Blk) (p q : Fin B) (a c : J₀) :
    cutShape T Rf PpF mLF w n i p q a c = (RF).liftPair (cutShape T Rf PpR mLR w n i p q) a c :=
  cutShapeF_eq pd Rd Mv Rf mLR (fun y i p q => cutUnitL_moveEquivariant pd Rd Mv _ y i p q) w n i p q a c

/-- The shapes of the right unit gates at the fermionic cut. -/
theorem cutShapeF_unitR {extra : Finset ℂ} (Rf : PhysRecordField P (physCover T extra))
    (w : List (Fin (physTables T Rf).letters)) (n : ℕ) (i : Blk) (p q : Fin B) (a c : J₀) :
    cutShape T Rf PpF mRF w n i p q a c = (RF).liftPair (cutShape T Rf PpR mRR w n i p q) a c :=
  cutShapeF_eq pd Rd Mv Rf mRR (fun y i p q => cutUnitR_moveEquivariant pd Rd Mv _ y i p q) w n i p q a c

/-- An operator at a position of a record word of the images of the units under an implementer, read block by
block. -/
theorem cutShapeF_conjL (I : UnitImpl Blk B) {extra : Finset ℂ} (Rf : PhysRecordField P (physCover T extra))
    (w : List (Fin (physTables T Rf).letters)) (n : ℕ) (i : Blk) (p q : Fin B) (a c : J₀) :
    cutShape T Rf PpF (unitConjF I mLF) w n i p q a c =
      (RF).liftPair (cutShape T Rf PpR (unitConjF I mLR) w n i p q) a c :=
  (congrArg (fun m => cutShape T Rf PpF m w n i p q a c) ((RF).unitConjF_liftPair I mLR)).trans
    (cutShapeF_eq pd Rd Mv Rf (unitConjF I mLR) ((RF).unitConjF_moveEquivariant I mLR
      (fun y i p q => cutUnitL_moveEquivariant pd Rd Mv _ y i p q)) w n i p q a c)

/-- The shapes of the conjugated right gates at the fermionic cut. -/
theorem cutShapeF_conjR (I : UnitImpl Blk B) {extra : Finset ℂ} (Rf : PhysRecordField P (physCover T extra))
    (w : List (Fin (physTables T Rf).letters)) (n : ℕ) (i : Blk) (p q : Fin B) (a c : J₀) :
    cutShape T Rf PpF (unitConjF I mRF) w n i p q a c =
      (RF).liftPair (cutShape T Rf PpR (unitConjF I mRR) w n i p q) a c :=
  (congrArg (fun m => cutShape T Rf PpF m w n i p q a c) ((RF).unitConjF_liftPair I mRR)).trans
    (cutShapeF_eq pd Rd Mv Rf (unitConjF I mRR) ((RF).unitConjF_moveEquivariant I mRR
      (fun y i p q => cutUnitR_moveEquivariant pd Rd Mv _ y i p q)) w n i p q a c)

variable (Pl) in
/-- The trivial parity of the regular fibre. -/
abbrev parZ : ∀ W a b, (cutFibre pd Rd Pl).Idx W a b → ZMod 2 := fun _ _ _ _ => 0

/-- **The law of the even field on the fibre over the pairs** (the field `hmEvenField` of the even units). -/
theorem pairGate_evenField {extra : Finset ℂ} (Rf : PhysRecordField P (physCover T extra)) (r : Fin Lf.period)
    (h : RoleParity (physRoleOf T Rf ((physRoles T Rf).coupon (.evenField r)))) (i : Blk) (p q : Fin B) (a c : J₀) :
    cutShape T Rf PpF (unitConjF ((Im).evenFieldL r a c) mLF) (cutSigOut T Rf (.evenField r)) 0 i p q a c *
        cutRoleF T Rf PpF (.evenField r) h a c =
      cutRoleF T Rf PpF (.evenField r) h a c * cutShape T Rf PpF mLF (cutSigIn T Rf (.evenField r)) 1 i p q a c ∧
    cutShape T Rf PpF (unitConjF ((Im).evenFieldR r a c) mRF) (cutSigOut T Rf (.evenField r)) 0 i p q a c *
        cutRoleF T Rf PpF (.evenField r) h a c =
      cutRoleF T Rf PpF (.evenField r) h a c * cutShape T Rf PpF mRF (cutSigIn T Rf (.evenField r)) 1 i p q a c := by
  rw [cutShapeF_conjL, cutShapeF_conjR, cutShapeF_unitL, cutShapeF_unitR, cutRoleF_pair]
  refine ⟨(RF).liftPair_mul_eq_at a c fun s => ?_, (RF).liftPair_mul_eq_at a c fun s => ?_⟩
  · have e := (cutGateImpls_evenField pd Rd horth hMD hDM hf hc hx hB Pl T
      (fun o a c => edgeΨ o a.1 c.1) (fun o a c => edgeΦ o a.1 c.1) (parZ pd Rd Pl) (fun _ _ _ _ => rfl)
      (fun _ => 0) Rf r h i p q (a, false) (c, s)).1
    rw [cutParPow_parZero pd Rd Pl T (parZ pd Rd Pl) (fun _ _ _ _ => rfl), Matrix.one_mul] at e
    exact e
  · exact (cutGateImpls_evenField pd Rd horth hMD hDM hf hc hx hB Pl T
      (fun o a c => edgeΨ o a.1 c.1) (fun o a c => edgeΦ o a.1 c.1) (parZ pd Rd Pl) (fun _ _ _ _ => rfl)
      (fun _ => 0) Rf r h i p q (a, false) (c, s)).2

/-- **The law of the odd field on the fibre over the pairs** (the field `hmOddField` of the even units). -/
theorem pairGate_oddField {extra : Finset ℂ} (Rf : PhysRecordField P (physCover T extra)) (r : Fin Lf.period)
    (o : Bool) (h : RoleParity (physRoleOf T Rf ((physRoles T Rf).coupon (.oddField r o)))) (i : Blk) (p q : Fin B)
    (a c : J₀) :
    cutShape T Rf PpF (unitConjF ((Im).oddFieldL r o a c) mLF) (cutSigOut T Rf (.oddField r o)) 0 i p q a c *
        cutRoleF T Rf PpF (.oddField r o) h a c =
      cutRoleF T Rf PpF (.oddField r o) h a c * cutShape T Rf PpF mLF (cutSigIn T Rf (.oddField r o)) 1 i p q a c ∧
    cutShape T Rf PpF (unitConjF ((Im).oddFieldR r o a c) mRF) (cutSigOut T Rf (.oddField r o)) 0 i p q a c *
        cutRoleF T Rf PpF (.oddField r o) h a c =
      cutRoleF T Rf PpF (.oddField r o) h a c * cutShape T Rf PpF mRF (cutSigIn T Rf (.oddField r o)) 1 i p q a c := by
  rw [cutShapeF_conjL, cutShapeF_conjR, cutShapeF_unitL, cutShapeF_unitR, cutRoleF_pair]
  refine ⟨(RF).liftPair_mul_eq_at a c fun s => ?_, (RF).liftPair_mul_eq_at a c fun s => ?_⟩
  · have e := (cutGateImpls_oddField pd Rd horth hMD hDM hf hc hx hB Pl T
      (fun o a c => edgeΨ o a.1 c.1) (fun o a c => edgeΦ o a.1 c.1) (parZ pd Rd Pl) (fun _ _ _ _ => rfl)
      (fun _ => 0) Rf r o h i p q (a, false) (c, s)).1
    rw [cutParPow_parZero pd Rd Pl T (parZ pd Rd Pl) (fun _ _ _ _ => rfl), Matrix.one_mul] at e
    exact e
  · exact (cutGateImpls_oddField pd Rd horth hMD hDM hf hc hx hB Pl T
      (fun o a c => edgeΨ o a.1 c.1) (fun o a c => edgeΦ o a.1 c.1) (parZ pd Rd Pl) (fun _ _ _ _ => rfl)
      (fun _ => 0) Rf r o h i p q (a, false) (c, s)).2

/-- **The law of the exchange on the fibre over the pairs** (the field `hmExch` of the even units): the right
implementer at `(c, true)` is the one at `(c, false)` (`pairGateImpls_at`). -/
theorem pairGate_exch {extra : Finset ℂ} (Rf : PhysRecordField P (physCover T extra)) (ℓ : LineLetter Lf.period)
    (o : Bool) (h : RoleParity (physRoleOf T Rf ((physRoles T Rf).coupon (.exch ℓ o)))) (i : Blk) (p q : Fin B)
    (a c : J₀) :
    cutShape T Rf PpF (unitConjF ((Im).exchL ℓ o a c) mLF) (cutSigOut T Rf (.exch ℓ o)) 0 i p q a c *
        cutRoleF T Rf PpF (.exch ℓ o) h a c =
      cutRoleF T Rf PpF (.exch ℓ o) h a c * cutShape T Rf PpF mLF (cutSigIn T Rf (.exch ℓ o)) 1 i p q a c ∧
    cutShape T Rf PpF (unitConjF ((Im).exchR ℓ o a c) mRF) (cutSigOut T Rf (.exch ℓ o)) 0 i p q a c *
        cutRoleF T Rf PpF (.exch ℓ o) h a c =
      cutRoleF T Rf PpF (.exch ℓ o) h a c * cutShape T Rf PpF mRF (cutSigIn T Rf (.exch ℓ o)) 1 i p q a c := by
  rw [cutShapeF_conjL, cutShapeF_conjR, cutShapeF_unitL, cutShapeF_unitR, cutRoleF_pair]
  refine ⟨(RF).liftPair_mul_eq_at a c fun s => ?_, (RF).liftPair_mul_eq_at a c fun s => ?_⟩
  · have e := (cutGateImpls_exch pd Rd horth hMD hDM hf hc hx hB Pl T
      (fun o a c => edgeΨ o a.1 c.1) (fun o a c => edgeΦ o a.1 c.1) (parZ pd Rd Pl) (fun _ _ _ _ => rfl)
      (fun _ => 0) Rf ℓ o h i p q (a, false) (c, s)).1
    rw [cutParPow_parZero pd Rd Pl T (parZ pd Rd Pl) (fun _ _ _ _ => rfl), Matrix.one_mul] at e
    exact e
  · have e := (cutGateImpls_exch pd Rd horth hMD hDM hf hc hx hB Pl T
      (fun o a c => edgeΨ o a.1 c.1) (fun o a c => edgeΦ o a.1 c.1) (parZ pd Rd Pl) (fun _ _ _ _ => rfl)
      (fun _ => 0) Rf ℓ o h i p q (a, false) (c, s)).2
    rw [cutParPow_parZero pd Rd Pl T (parZ pd Rd Pl) (fun _ _ _ _ => rfl), Matrix.one_mul] at e
    have hI : (Ic).exchR ℓ o (a, false) (c, s) = (Im).exchR ℓ o a c :=
      pairGateImpls_at Rd horth hMD hDM hf hc hx hB Mv edgeΨ edgeΦ s (.inr (.inr (.inr (.inl (ℓ, o, a, c)))))
    rw [hI] at e
    exact e

/-- **The law of the odd leaf on the fibre over the pairs** (the field `hmOddLeaf` of the even units). -/
theorem pairGate_oddLeaf {extra : Finset ℂ} (Rf : PhysRecordField P (physCover T extra)) (r : Fin Lf.period)
    (o : Bool) (h : RoleParity (physRoleOf T Rf ((physRoles T Rf).coupon (.oddLeaf r o)))) (i : Blk) (p q : Fin B)
    (a c : J₀) :
    cutRoleF T Rf PpF (.oddLeaf r o) h a c *
        cutShape T Rf PpF (unitConjF ((Im).oddLeaf r o a c) mLF) (cutSigIn T Rf (.oddLeaf r o)) 1 i p q a c =
      cutRoleF T Rf PpF (.oddLeaf r o) h a c * cutShape T Rf PpF mRF (cutSigIn T Rf (.oddLeaf r o)) 1 i p q a c := by
  rw [cutShapeF_conjL, cutShapeF_unitR, cutRoleF_pair]
  refine (RF).liftPair_mul_eq_at a c fun s => ?_
  have e := cutGateImpls_oddLeaf pd Rd horth hMD hDM hf hc hx hB Pl T
      (fun o a c => edgeΨ o a.1 c.1) (fun o a c => edgeΦ o a.1 c.1) (parZ pd Rd Pl) (fun _ _ _ _ => rfl)
    (fun _ => 0) Rf r o h i p q (a, false) (c, s)
  rw [cutParPow_parZero pd Rd Pl T (parZ pd Rd Pl) (fun _ _ _ _ => rfl), Matrix.one_mul] at e
  exact e

/-- **The law of the edge on the fibre over the pairs** (the field `hmEdge` of the even units), for implementers of
the edge on the pairs implementing the edge at the labels `(a, false)` and `(c, s)` for both `s`. -/
theorem pairGate_edge
    (hE : ∀ {extra : Finset ℂ} (Rf : PhysRecordField P (physCover T extra)) (o : Bool)
      (h : RoleParity (physRoleOf T Rf ((physRoles T Rf).coupon (.edge o)))) (i : Blk) (p q : Fin B) (a c : J₀)
      (s : Bool),
      cutShape T Rf PpR (unitConjF (edgeΨ o a c) mLR) (cutSigOut T Rf (.edge o)) 0 i p q (a, false) (c, s) *
          cutRoleF T Rf PpR (.edge o) h (a, false) (c, s) =
        cutRoleF T Rf PpR (.edge o) h (a, false) (c, s) *
          cutShape T Rf PpR mRR (cutSigIn T Rf (.edge o)) 0 i q p (a, false) (c, s) ∧
      cutShape T Rf PpR (unitConjF (edgeΦ o a c) mRR) (cutSigOut T Rf (.edge o)) 0 i p q (a, false) (c, s) *
          cutRoleF T Rf PpR (.edge o) h (a, false) (c, s) =
        cutRoleF T Rf PpR (.edge o) h (a, false) (c, s) *
          cutShape T Rf PpR mLR (cutSigIn T Rf (.edge o)) 0 i q p (a, false) (c, s))
    {extra : Finset ℂ} (Rf : PhysRecordField P (physCover T extra)) (o : Bool)
    (h : RoleParity (physRoleOf T Rf ((physRoles T Rf).coupon (.edge o)))) (i : Blk) (p q : Fin B) (a c : J₀) :
    cutShape T Rf PpF (unitConjF ((Im).edgeΨ o a c) mLF) (cutSigOut T Rf (.edge o)) 0 i p q a c *
        cutRoleF T Rf PpF (.edge o) h a c =
      cutRoleF T Rf PpF (.edge o) h a c * cutShape T Rf PpF mRF (cutSigIn T Rf (.edge o)) 0 i q p a c ∧
    cutShape T Rf PpF (unitConjF ((Im).edgeΦ o a c) mRF) (cutSigOut T Rf (.edge o)) 0 i p q a c *
        cutRoleF T Rf PpF (.edge o) h a c =
      cutRoleF T Rf PpF (.edge o) h a c * cutShape T Rf PpF mLF (cutSigIn T Rf (.edge o)) 0 i q p a c := by
  rw [cutShapeF_conjL, cutShapeF_conjR, cutShapeF_unitL, cutShapeF_unitR, cutRoleF_pair]
  exact ⟨(RF).liftPair_mul_eq_at a c fun s => (hE Rf o h i p q a c s).1,
    (RF).liftPair_mul_eq_at a c fun s => (hE Rf o h i p q a c s).2⟩

end Gates

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord
