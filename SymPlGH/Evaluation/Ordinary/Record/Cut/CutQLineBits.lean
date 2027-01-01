module

public import SymPlGH.Evaluation.Ordinary.Record.Cut.CutRecordInputs
public import SymPlGH.Evaluation.Ordinary.Record.Strands.LabelKeys

/-!
# The bits of the twists of the odd generator at the ports of the roles

Lemma 17.27 (the output tags specify the block).

A central element `s` of the strand at a label is, on each block `i`, a multiple of the block unit: the bit of `s` at
the block (`CutRecordCore.blockBit`) is one when the part of `s` under the left block unit `blkUnitL` is minus the
part of the unit `e`; the bit of an edge twist (`CutRecordCore.edgeBit`) is one when it is `-i` times the part of the
unit.
At a role passing a line or an edge the twisted generator acts at one port: the left twist at the left label of the port
and the left block of its tag, the right twist at its right label and the right block of its tag. The bits of a role at
a configuration of tags and a pair of outer labels (`CutRecordCore.roleUBits`) are read there: the output `A` of an even
field, the odd output of an odd field, of an exchange and of an edge (the tag of the output, the second reference) and
the odd input of an odd leaf (the tag of the input, the first reference). The bits of an atom (`CutRecordCore.cutQUEt`)
are those of its role at the configuration of its references, zero at the readers; they depend on the references only
through their configuration (`cutQUEt_congr`) and on the tuple of tags only at the positions of the references
(`cutQUEt_congr_pos`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

open SymPlGH.Evaluation.Parity SymPlGH.Evaluation.Structural SymPlGH.Decision.Spaces Word
open SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Ordinary LabelProp Strand CodeLegs
open SymPlGH.Evaluation.Ordinary.Palette (PLetter RoleParity)
open PlanarCounting.Statement SymPlGH.GHStatement
open Matrix
open scoped Matrix Kronecker

namespace Ribbon

attribute [local instance] physChargeComm physChargeFintype physChargeDecEq physBlockFintype
attribute [local instance] LabelledSuperFibre.idxFintype LabelledSuperFibre.idxDecEq
attribute [local instance] CutRecordCore.fJ CutRecordCore.dJ CutRecordCore.fGy CutRecordCore.dGy
attribute [local instance] CutRecordCore.gG CutRecordCore.fG CutRecordCore.dG CutRecordCore.aG
attribute [local instance] CutRecordCore.fBlk CutRecordCore.dBlk CutRecordCore.nD

variable {q : ℕ} {P : Presentation q}
  {Lf : SymPlGH.Assembly.OrdinaryLift fun x y => P.field.complexEmbedding (Matrix.of P.interaction.table x y)}
  {hdiag : ∀ a, Lf.core a a = 1} {scale : Lf.scale = 1}
  {frt : SymPlGH.FiniteType.OrdinaryFRT (Matrix.of P.interaction.table)}
  {r₀ : ℕ} {hr₀ : Odd r₀} {hrh₀ : r₀ < Lf.period} {hW₀ : ∃ a, liftMoment Lf a r₀ ≠ 0}
  [NeZero Lf.period] {T : PhysTagsC Lf hdiag scale frt hr₀ hrh₀ hW₀} (I : CutRecordCore T)

/-- **The left unit of a block** on a letter: the sum of the diagonal left matrix units of the block. -/
def blkUnitL (y : PLetter Lf.period) (i : I.Blk) (a b : I.J₀) :
    Matrix (I.Rg.Idx (.letter y) a b) (I.Rg.Idx (.letter y) a b) ℂ :=
  ∑ p, I.mL y i p p a b

/-- **The right unit of a block** on a letter: the sum of the diagonal right matrix units of the block. -/
def blkUnitR (y : PLetter Lf.period) (i : I.Blk) (a b : I.J₀) :
    Matrix (I.Rg.Idx (.letter y) a b) (I.Rg.Idx (.letter y) a b) ℂ :=
  ∑ p, I.mR y i p p a b

variable (e : ∀ a : I.J₀, I.Rg.Idx (.letter (cutL .even)) a a → ℂ)

/-- **The bit of an element of the strand at a block** (Section 17): one when its part under the left unit of
the block is minus the part of the unit `e`. -/
def CutRecordCore.blockBit (s : ∀ a : I.J₀, I.Rg.Idx (.letter (cutL .even)) a a → ℂ) (a : I.J₀) (i : I.Blk) :
    Fin 2 :=
  if blkUnitL I (cutL .even) i a a *ᵥ s a = -(blkUnitL I (cutL .even) i a a *ᵥ e a) then 1 else 0

/-- **The bit of an edge twist at a block** (Lemma 17.20, the scalar `i(-1)^{u'}`): one when its part under the
left unit of the block is `-i` times the part of the unit `e`. -/
def CutRecordCore.edgeBit (φ : ∀ a : I.J₀, I.Rg.Idx (.letter (cutL .even)) a a → ℂ) (a : I.J₀) (i : I.Blk) :
    Fin 2 :=
  if blkUnitL I (cutL .even) i a a *ᵥ φ a = -(Complex.I • (blkUnitL I (cutL .even) i a a *ᵥ e a)) then 1 else 0

variable (s : LineLetter Lf.period → ∀ a : I.J₀, I.Rg.Idx (.letter (cutL .even)) a a → ℂ)
  (φ : Bool → Bool → ∀ a : I.J₀, I.Rg.Idx (.letter (cutL .even)) a a → ℂ)

/-- **The bits of the twists of a role** at a configuration `τ` of tags and outer labels `b`, `d` (Section 17): at an
even field the line sign at the left label and the left block of the tag of `A`; at an odd field and an exchange the
line sign at the left label and the left block of the odd output, at an exchange also at the right label of the odd
output and its right block; at an odd leaf the line sign at the right label and the right block of the odd input; at
an edge one plus the bits of the left and the right twist at the left and the right label and the two blocks of the
output (the scalar `i(-1)^{u'}` of the edge law is the inverse of the action of the twist on the projected output);
zero at the other roles. -/
def CutRecordCore.roleUBits (τ : Config I.D) (b d : I.J₀) :
    CompiledRole Lf.period (PhysBlock Lf hdiag scale frt hr₀ hrh₀ hW₀) → Fin 2 × Fin 2
  | .evenField r =>
    (I.blockBit e (s (r, false)) b (I.blkOf (I.tagIx (compiledLetterIdx Lf.period .even) τ.2.1)).1, 0)
  | .oddField r o => (I.blockBit e (s (r, !o)) b (I.blkXv o τ.2.1).1, 0)
  | .oddLeaf r o => (I.blockBit e (s (r, o)) d (I.blkXv o τ.1).2, 0)
  | .exch ℓ o =>
    (I.blockBit e (s ℓ) b (I.blkXv o τ.2.1).1, I.blockBit e (s ℓ) ((I.lineR ℓ).symm d) (I.blkXv o τ.2.1).2)
  | .edge o =>
    (I.edgeBit e (φ o false) b (I.blkXv o τ.2.1).1 + 1, I.edgeBit e (φ o true) d (I.blkXv o τ.2.1).2 + 1)
  | _ => (0, 0)

variable {extra : Finset ℂ} (R : PhysRecordField P (physCover T extra))

/-- **The bits of the twists of an atom** at a tuple of tags and outer labels: the bits of its role at the
configuration of its references, zero at the readers. -/
def CutRecordCore.cutQUEt {k : ℕ} (z : Fin k → Fin I.D) (a : RefAtom (withReaders (physTables T R).signature))
    (b d : I.J₀) : Fin 2 × Fin 2 :=
  Fin.addCases (motive := fun _ => Fin 2 × Fin 2)
    (fun c => I.roleUBits e s φ (refConfig (List.ofFn z, List.ofFn z) a.2) b d (physRoleOf T R c)) (fun _ => (0, 0))
    a.1

/-- The bits of an atom depend on its references only through their configuration. -/
theorem cutQUEt_congr {k : ℕ} (z : Fin k → Fin I.D) (c : Fin (withReaders (physTables T R).signature).coupons)
    (r r' : TagRefs) (h : refConfig (List.ofFn z, List.ofFn z) r = refConfig (List.ofFn z, List.ofFn z) r')
    (b d : I.J₀) :
    I.cutQUEt e s φ R z (c, r) b d = I.cutQUEt e s φ R z (c, r') b d := by
  simp only [CutRecordCore.cutQUEt, h]

/-- The bits of an atom depend on the tuple of tags only at the positions of its references. -/
theorem cutQUEt_congr_pos {k : ℕ} (z z' : Fin k → Fin I.D) {nC : ℕ}
    (a : RefAtomL (withReaders (physTables T R).signature) nC)
    (h : ∀ p ∈ refPos a, (List.ofFn z).getD p 0 = (List.ofFn z').getD p 0) (b d : I.J₀) :
    I.cutQUEt e s φ R z (forgetL a) b d = I.cutQUEt e s φ R z' (forgetL a) b d := by
  have hc : refConfig (List.ofFn z, List.ofFn z) a.2.1 = refConfig (List.ofFn z', List.ofFn z') a.2.1 := by
    simp only [refConfig, refTag, ite_self, Prod.mk.injEq]
    exact ⟨h _ (by simp [refPos]), h _ (by simp [refPos]), h _ (by simp [refPos])⟩
  simp only [CutRecordCore.cutQUEt, forgetL, hc]

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord
