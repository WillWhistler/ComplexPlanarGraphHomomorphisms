module

public import SymPlGH.Evaluation.Ordinary.Record.PhysReaderTags
public import SymPlGH.Evaluation.Ordinary.Record.Q.QBitLawsD
public import SymPlGH.Evaluation.Ordinary.Record.Strands.QBitGenLaws
public import SymPlGH.Evaluation.Ordinary.Record.Q.Notation

/-!
# The readers commute with the odd generators

See Section 17.

An operator at the only position of a word of one letter is the block of the letter on the word followed by the empty
word (`shapeAt_one_listEndFib`). So the fibre family of a reader atom of the physical record tables, the family of
its letter on the word followed by the empty word, satisfies the commuting port law of a generator with itself at its
only position when the families of the readers commute with the blocks of the generator read through the letter
columns (`gsHolds_physFam_reader`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

open SymPlGH.Evaluation.Parity SymPlGH.Evaluation.Structural SymPlGH.Decision.Spaces Word
open SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Ordinary SymPlGH.Geometry LabelProp Strand CodeLegs
open PlanarCounting.Statement SymPlGH.GHStatement
open SymPlGH.Evaluation.Ordinary.Palette (PLetter RoleParity)
open Matrix
open scoped Matrix

attribute [local instance] LabelledSuperFibre.idxFintype LabelledSuperFibre.idxDecEq

section One

variable {ι : Type} {F : Alphabet (Option ι)} {Lab : Type} [Fintype Lab] [DecidableEq Lab] {R : RegularFibre F Lab}
  {line neutral evenSort : Option ι → Prop} {reader : ∀ W : Word (Option ι), Set (Mat F.dim W W)}
  (Pp : PlainPalette R line neutral evenSort reader) {n : ℕ} (σ : Fin n → Option ι)

/-- **An operator at the only position of a word of one letter** is the block of the letter on the word followed by
the empty word. -/
theorem shapeAt_one_listEndFib
    (H : ∀ x : Fin n, ∀ a b : Lab, Matrix (R.Idx (.letter (σ x)) a b) (R.Idx (.letter (σ x)) a b) ℂ)
    (x : Fin n) (a c : Lab) :
    shapeAt Pp.fibre σ H [x] 0 a c = listEndFib Pp.fibre (Y := .letter (σ x)) a c (H x a c) := by
  have h := RegularFibre.shapeAt_single_unitRInv R σ Pp H x a c
  have e : R.map (RegularFibre.unitRInv (F := F) (.letter (σ x))) a c =
      Pp.fibre.map ⟨_, mem_unitR_symm (.letter (σ x))⟩ a c :=
    congrArg (fun g => R.map g a c) (Subtype.ext (SymPlGH.OrderedCoordinateMatrix.ofEquiv_adj _))
  rw [e] at h
  calc shapeAt Pp.fibre σ H [x] 0 a c =
        shapeAt Pp.fibre σ H [x] 0 a c * (Pp.fibre.map ⟨_, mem_unitR_symm (.letter (σ x))⟩ a c *
          Pp.fibre.map ⟨_, mem_unitR' (.letter (σ x))⟩ a c) := by
        rw [map_unitR_symm_mul, Matrix.mul_one]
    _ = listEndFib Pp.fibre (Y := .letter (σ x)) a c (H x a c) := by
        rw [← Matrix.mul_assoc, h]
        rfl

end One

namespace Ribbon

section AtomRead

variable {Lp : PlanarCounting.Statement.ExactFieldPresentation} {T : TypedRecordTables Lp}
  {ι : Type} {F : Alphabet (Option ι)} {J₀ : Type} [Fintype J₀] [DecidableEq J₀]
  {line neutral evenSort : Option ι → Prop} {reader : ∀ W : Word (Option ι), Set (Mat F.dim W W)}
  {Rg : RegularFibre F J₀} (Pp : PlainPalette Rg line neutral evenSort reader) (σ' : Fin T.letters → ι)
  (Ψc : ∀ a : RefAtom (withReaders T.signature), ∀ b c : J₀,
    Matrix (Pp.fibre.Idx (ofList (someL σ') ((withReaders T.signature).output a.1)) b c)
      (Pp.fibre.Idx (ofList (someL σ') ((withReaders T.signature).input a.1)) b c) ℂ)
  (Q : ∀ x : Fin T.letters, TagRefs → ∀ b c : J₀,
    Matrix (Pp.fibre.Idx (ofList (someL σ') [x]) b c) (Pp.fibre.Idx (ofList (someL σ') [x]) b c) ℂ)

/-- **A reader atom satisfies the commuting port law of a generator with itself** at its only position when its family
on the one-letter word commutes with the operator of the generator there. -/
theorem gsHolds_atomFamOf_reader
    (Ggen : Bool → ∀ x : Fin T.letters, Matrix (Fin (pdim Pp.fibre (someL σ') x)) (Fin (pdim Pp.fibre (someL σ') x)) ℂ)
    (Zpar : ∀ x : Fin T.letters, Matrix (Fin (pdim Pp.fibre (someL σ') x)) (Fin (pdim Pp.fibre (someL σ') x)) ℂ)
    (x : Fin T.letters) (r : TagRefs) (b d : J₀) (P : Bool)
    (h : shapeAt Pp.fibre (someL σ') (colBlocks Pp.fibre (someL σ') (Ggen P)) [x] 0 b d * Q x r b d =
      Q x r b d * shapeAt Pp.fibre (someL σ') (colBlocks Pp.fibre (someL σ') (Ggen P)) [x] 0 b d) :
    GSHolds Pp.fibre (someL σ') Ggen Zpar (atomFamOf Pp.fibre σ' Ψc Q (Fin.natAdd _ x, r) b d)
      (.comm P P 0 false 0 0) := by
  simp only [GSHolds, zShapeG, Bool.false_eq_true, ↓reduceIte, Matrix.mul_one, iPow_zero, one_smul]
  rw [atomFamOf_reader]
  have key : ∀ {u v : List (Fin T.letters)} (hu : u = [x]) (hv : v = [x]),
      shapeAt Pp.fibre (someL σ') (colBlocks Pp.fibre (someL σ') (Ggen P)) v 0 b d *
        listCast (X := fun u v => ∀ b c : J₀, Matrix (Pp.fibre.Idx (ofList (someL σ') v) b c)
          (Pp.fibre.Idx (ofList (someL σ') u) b c) ℂ) hu.symm hv.symm (Q x r) b d =
      listCast (X := fun u v => ∀ b c : J₀, Matrix (Pp.fibre.Idx (ofList (someL σ') v) b c)
          (Pp.fibre.Idx (ofList (someL σ') u) b c) ℂ) hu.symm hv.symm (Q x r) b d *
        shapeAt Pp.fibre (someL σ') (colBlocks Pp.fibre (someL σ') (Ggen P)) u 0 b d := by
    intro u v hu hv
    subst hu hv
    exact h
  exact key (withReaders_input_reader T.signature x) (withReaders_output_reader T.signature x)

end AtomRead

section Reader

variable {q : ℕ} {P : Presentation q}
  {Lf : SymPlGH.Assembly.OrdinaryLift fun x y => P.field.complexEmbedding (Matrix.of P.interaction.table x y)}
  {hdiag : ∀ a, Lf.core a a = 1} {scale : Lf.scale = 1}
  {frt : SymPlGH.FiniteType.OrdinaryFRT (Matrix.of P.interaction.table)}
  {r₀ : ℕ} {hr₀ : Odd r₀} {hrh₀ : r₀ < Lf.period} {hW₀ : ∃ a, liftMoment Lf a r₀ ≠ 0}
  (T : PhysTagsC Lf hdiag scale frt hr₀ hrh₀ hW₀) {extra : Finset ℂ} (R : PhysRecordField P (physCover T extra))

attribute [local instance] physChargeComm physChargeFintype physChargeDecEq physBlockFintype

variable (F : Alphabet (PLetter Lf.period))
  {J₀ : Type} [Fintype J₀] [DecidableEq J₀] {line neutral evenSort : PLetter Lf.period → Prop}
  {reader : ∀ W : Word (PLetter Lf.period), Set (Mat F.dim W W)}
  {Rg : RegularFibre F J₀} (Pp : PlainPalette Rg line neutral evenSort reader)
  (gR : ∀ c : Fin (physTables T R).signature.coupons, RoleParity (physRoleOf T R c) →
    Mat F.dim (ofList (someL (physLetterT T R)) ((physTables T R).signature.input c))
      (ofList (someL (physLetterT T R)) ((physTables T R).signature.output c)))
  (hgR : ∀ c h, RReal (F := F) (gR c h))
  {D : ℕ} [NeZero D] (rdF : ∀ x : Fin (physTables T R).letters, Fin D → ∀ b c : J₀,
    Matrix (Pp.fibre.Idx (.letter (someL (physLetterT T R) x)) b c)
      (Pp.fibre.Idx (.letter (someL (physLetterT T R) x)) b c) ℂ)

open scoped SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.PL_q

/-- **The readers commute with a generator at their only position** (Section 17, Clifford summands; the hypothesis
`hrdG` of the port laws of the readers on the live coordinates): when the families of the readers commute with the
blocks of the generator read through the letter columns. -/
theorem gsHolds_physFam_reader
    (Ggen : Bool → ∀ x : Fin (physTables T R).letters, Matrix (Fin (pdim Pp.fibre PL x)) (Fin (pdim Pp.fibre PL x)) ℂ)
    (Zpar : ∀ x : Fin (physTables T R).letters, Matrix (Fin (pdim Pp.fibre PL x)) (Fin (pdim Pp.fibre PL x)) ℂ)
    (hrc : ∀ Q x v b d, colBlocks Pp.fibre PL (Ggen Q) x b d * rdF x v b d =
      rdF x v b d * colBlocks Pp.fibre PL (Ggen Q) x b d)
    (z : List (Fin D)) (x : Fin (physTables T R).letters) (r : TagRefs) (b d : J₀) (Q : Bool) :
    GSHolds Pp.fibre PL Ggen Zpar
      (physFam T R F gR hgR Pp.fibre rdF z (Fin.natAdd _ x, r) b d) (.comm Q Q 0 false 0 0) := by
  refine gsHolds_atomFamOf_reader Pp (physLetterT T R) _ _ Ggen Zpar x r b d Q ?_
  rw [shapeAt_one_listEndFib, ← listEndFib_mul, ← listEndFib_mul, hrc]

end Reader

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord
