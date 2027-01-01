module

public import SymPlGH.Evaluation.Ordinary.Record.PhysReaderTags
public import SymPlGH.Evaluation.Ordinary.Record.Strands.ConfiguredLegs
public import SymPlGH.Evaluation.Ordinary.Record.Strands.PassOfList

/-!
# The reader projectors and the configured data with code legs of the physical record tables

See Lemmas 17.27, 17.24 and 17.16.

Over a palette `F` on the letters of the state palette (`PhysReaderTags`), the data of every letter of the
physical record tables, on the word of the letter: a reader `rdℓ x` with a code leg whose component at the opened point
of every tag value is the family of label blocks of the letter there (`hcomp`), and a controlled projector `RQℓ x`
whose components keep these families at the sort letters (`hkeepL`, `hkeepR`). On the one-letter words these give the
controlled projectors with a leg on the right (`physRq`, `physQc`, by the passage of the code past the letter), the
reader projectors at a tuple of tags (`physPj`), and the configured data with code legs of the atoms (`physKind`, with
the readers carried to the reader atoms and the maps of the coupons at the atoms, `physGC`).

For these: the reader projectors keep the labels (`phys_h_pl`) and are absorbed by the readers of the fibre family of the
atoms (`physFam`) at every tuple of tags (`phys_h_rabs`), and the fibre family of the configured data at the points of
the tags is the family configured by the reader projectors from the fibre family of the atoms (`physHLeg`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

open SymPlGH.Evaluation.Parity SymPlGH.Evaluation.Structural SymPlGH.Decision.Spaces Word
open SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Ordinary SymPlGH.Geometry LabelProp Strand CodeLegs
open PlanarCounting.Statement SymPlGH.GHStatement
open SymPlGH.Evaluation.Ordinary.Palette (PaletteData PLetter letterWordL rL lineExtAlph RoleParity)
open SymPlGH.OrderedCoordinateMatrix Matrix
open scoped Matrix Kronecker

namespace Ribbon

section Legs

variable {q : ℕ} {P : Presentation q}
  {Lf : SymPlGH.Assembly.OrdinaryLift fun x y => P.field.complexEmbedding (Matrix.of P.interaction.table x y)}
  {hdiag : ∀ a, Lf.core a a = 1} {scale : Lf.scale = 1}
  {frt : SymPlGH.FiniteType.OrdinaryFRT (Matrix.of P.interaction.table)}
  {r₀ : ℕ} {hr₀ : Odd r₀} {hrh₀ : r₀ < Lf.period} {hW₀ : ∃ a, liftMoment Lf a r₀ ≠ 0}
  (T : PhysTagsC Lf hdiag scale frt hr₀ hrh₀ hW₀) {extra : Finset ℂ} (R : PhysRecordField P (physCover T extra))

attribute [local instance] physChargeComm physChargeFintype physChargeDecEq physBlockFintype
attribute [local instance] LabelledSuperFibre.idxFintype LabelledSuperFibre.idxDecEq

variable (F : Alphabet (PLetter Lf.period))

variable {J₀ : Type} [Fintype J₀] [DecidableEq J₀] {line neutral evenSort : PLetter Lf.period → Prop}
  {reader : ∀ W : Word (PLetter Lf.period), Set (Mat F.dim W W)}
  (Φ : LabelledSuperFibre F J₀ line neutral evenSort reader) {Dp : ℕ} (C : CodeFibre Φ Dp)
  (O : CodeOps F)
  (RQℓ : ∀ x : Fin (physTables T R).letters, Mat F.dim (.letter (someL (physLetterT T R) x))
    (.tensor codeLetter (.letter (someL (physLetterT T R) x))))
  (hRQℓ : ∀ x, RReal (F := F) (RQℓ x))

/-! ## The controlled projectors -/

/-- **The controlled projector of a letter with its code leg on the right**, on the one-letter word: the controlled
projector on the word of the letter followed by the empty word, then the passage of the code past the letter. -/
def physRq (x : Fin (physTables T R).letters) :
    Mat F.dim (ofList (someL (physLetterT T R)) [x])
      (.tensor (ofList (someL (physLetterT T R)) [x]) (kWord (ι := CompiledLetter Lf.period) 1)) :=
  ((1 : Mat F.dim (ofList (someL (physLetterT T R)) [x]) (ofList (someL (physLetterT T R)) [x])) ⊗ₖ
      (ofEquiv (Equiv.prodUnique (Index F.dim (codeLetter : Word (PLetter Lf.period))) Unit).symm :
        Mat F.dim codeLetter (.tensor codeLetter .empty))) *
    (passOfList O (physLetterT T R) [x] * listCodeMap (RQℓ x))

include hRQℓ in
/-- The reader projectors of the physical record tables are real. -/
theorem phys_hrq (x : Fin (physTables T R).letters) : RReal (F := F) (physRq T R F O RQℓ x) :=
  ((rReal_listCodeMap (hRQℓ x)).comp (rReal_passOfList O (physLetterT T R) [x])).comp
    ((RReal.one _).kron (rReal_unitR _))

/-- **The components of the controlled projector of a letter** at the opened points. -/
def physQc (x : Fin (physTables T R).letters) (j : PIdx Dp (kWord (ι := CompiledLetter Lf.period) 1)) (b c : J₀) :
    Matrix (Φ.Idx (ofList (someL (physLetterT T R)) [x]) b c) (Φ.Idx (ofList (someL (physLetterT T R)) [x]) b c) ℂ :=
  codeCompOf C ⟨listCodeMap (RQℓ x), (rReal_listCodeMap (hRQℓ x)).mem⟩ b c j.1

/-- The configured reader data of the physical record tables decompose into code legs. -/
theorem phys_h_qc (hO : OpsLiteral C O) (x : Fin (physTables T R).letters) :
    LegDecomp C (physRq T R F O RQℓ x) (phys_hrq T R F O RQℓ hRQℓ x).mem (physQc T R F Φ C RQℓ hRQℓ x) :=
  legDecomp_codeLeft (C := C) (rReal_listCodeMap (hRQℓ x)) (rReal_passOfList O (physLetterT T R) [x])
    (passage_passOfList hO (physLetterT T R) [x])

/-- The first point of the leg of a reader at a tuple of tags is the opened point of its tag. -/
theorem tagPointAt_one_fst {D : ℕ} [NeZero D] (e : Fin D ≃ Fin Dp) {k : ℕ} (z : Fin k → Fin D) (t : ℕ) :
    (tagPointAt (CompiledLetter Lf.period) e z fun _ : Fin 1 => t).1 = e ((List.ofFn z).getD t 0) := by
  rw [tagPointAt, kIdx_succ_symm]

open Classical in
/-- **The reader projectors at a tuple of tags**: at a sort letter the Kronecker operator of the components of its
controlled projector at the opened point of the tag, and the identity at a field line. -/
def physPj {D : ℕ} [NeZero D] (e : Fin D ≃ Fin Dp) {k : ℕ} (z : Fin k → Fin D) (x : Fin (physTables T R).letters)
    (t : ℕ) : Matrix (Fin (pdim Φ (someL (physLetterT T R)) x)) (Fin (pdim Φ (someL (physLetterT T R)) x)) ℂ :=
  if IsSortT (physRoles T R) x then
    readerKron Φ (someL (physLetterT T R)) x
      (physQc T R F Φ C RQℓ hRQℓ x (tagPointAt (CompiledLetter Lf.period) e z fun _ : Fin 1 => t))
  else 1

/-- On sort letters, the configured projectors of the physical record tables are reader Kronecker
    products. -/
theorem phys_h_pj {D : ℕ} [NeZero D] (e : Fin D ≃ Fin Dp) {k : ℕ} (z : Fin k → Fin D) :
    ∀ y t, IsSortT (physRoles T R) y → physPj T R F Φ C RQℓ hRQℓ e z y t =
      readerKron Φ (someL (physLetterT T R)) y
        (physQc T R F Φ C RQℓ hRQℓ y (tagPointAt (CompiledLetter Lf.period) e z fun _ : Fin 1 => t)) := by
  classical
  intro y t hy
  simp only [physPj, hy, ↓reduceIte]

/-- **The reader projectors keep the labels**. -/
theorem phys_h_pl {D : ℕ} [NeZero D] (e : Fin D ≃ Fin Dp) {k : ℕ} (z : Fin k → Fin D)
    (x : Fin (physTables T R).letters) (t : ℕ) (s s' : Fin (pdim Φ (someL (physLetterT T R)) x))
    (h : physPj T R F Φ C RQℓ hRQℓ e z x t s s' ≠ 0) :
    coordLabels Φ (someL (physLetterT T R)) x s = coordLabels Φ (someL (physLetterT T R)) x s' := by
  classical
  exact labels_of_fix_on Φ (someL (physLetterT T R)) (IsSortT (physRoles T R))
    (fun x t => physQc T R F Φ C RQℓ hRQℓ x (tagPointAt (CompiledLetter Lf.period) e z fun _ : Fin 1 => t)) x t s s'
    h

variable (gR : ∀ c : Fin (physTables T R).signature.coupons, RoleParity (physRoleOf T R c) →
    Mat F.dim (ofList (someL (physLetterT T R)) ((physTables T R).signature.input c))
      (ofList (someL (physLetterT T R)) ((physTables T R).signature.output c)))
  (hgR : ∀ c h, RReal (F := F) (gR c h))
  (hzero : ∀ X Y : Word (PLetter Lf.period), RReal (F := F) (0 : Mat F.dim X Y))
  {D : ℕ} (rdF : ∀ x : Fin (physTables T R).letters, Fin D → ∀ b c : J₀,
    Matrix (Φ.Idx (.letter (someL (physLetterT T R) x)) b c) (Φ.Idx (.letter (someL (physLetterT T R) x)) b c) ℂ)

/-- **The readers of the fibre family of the atoms absorb the reader projectors** at every tuple of tags, when at
the sort letters the components of the controlled projectors keep the families of the letters on both sides. -/
theorem phys_h_rabs [NeZero D] (e : Fin D ≃ Fin Dp)
    (hkeepL : ∀ (x : Fin (physTables T R).letters) (v : Fin D) (b c : J₀), IsSortT (physRoles T R) x →
      codeCompOf C ⟨RQℓ x, (hRQℓ x).mem⟩ b c (e v) * rdF x v b c = rdF x v b c)
    (hkeepR : ∀ (x : Fin (physTables T R).letters) (v : Fin D) (b c : J₀), IsSortT (physRoles T R) x →
      rdF x v b c * codeCompOf C ⟨RQℓ x, (hRQℓ x).mem⟩ b c (e v) = rdF x v b c)
    {k : ℕ} (z : Fin k → Fin D) :
    ReaderAbsorbs (physPj T R F Φ C RQℓ hRQℓ e z)
      (fibreBlkΨ Φ (someL (physLetterT T R)) (physFam T R F gR hgR Φ rdF (List.ofFn z))) := by
  classical
  refine readerAbsorbs_of_fix_on Φ (someL (physLetterT T R)) (physFam T R F gR hgR Φ rdF (List.ofFn z))
    (IsSortT (physRoles T R))
    (fun x t => physQc T R F Φ C RQℓ hRQℓ x (tagPointAt (CompiledLetter Lf.period) e z fun _ : Fin 1 => t))
    (fun x t b c hx => ?_) (fun x t b c hx => ?_)
  · rw [phys_reader_fam T R F gR hgR Φ rdF (List.ofFn z) x t b c]
    show codeCompOf C ⟨listCodeMap (RQℓ x), (rReal_listCodeMap (hRQℓ x)).mem⟩ b c
      (tagPointAt (CompiledLetter Lf.period) e z fun _ : Fin 1 => t).1 * _ = _
    rw [tagPointAt_one_fst]
    exact (codeCompOf_listCodeMap_keepFib (hRQℓ x).mem _ b c _ _).1 (hkeepL x _ b c hx)
  · rw [phys_reader_fam T R F gR hgR Φ rdF (List.ofFn z) x t b c]
    show _ * codeCompOf C ⟨listCodeMap (RQℓ x), (rReal_listCodeMap (hRQℓ x)).mem⟩ b c
      (tagPointAt (CompiledLetter Lf.period) e z fun _ : Fin 1 => t).1 = _
    rw [tagPointAt_one_fst]
    exact (codeCompOf_listCodeMap_keepFib (hRQℓ x).mem _ b c _ _).2 (hkeepR x _ b c hx)

/-! ## The configured data with code legs -/

variable (rdℓ : ∀ x : Fin (physTables T R).letters, Mat F.dim (.letter (someL (physLetterT T R) x))
    (.tensor codeLetter (.letter (someL (physLetterT T R) x))))
  (hrdℓ : ∀ x, RReal (F := F) (rdℓ x))

end Legs

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord
