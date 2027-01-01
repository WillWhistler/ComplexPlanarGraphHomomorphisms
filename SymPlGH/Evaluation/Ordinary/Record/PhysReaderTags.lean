module

public import SymPlGH.Evaluation.Ordinary.Record.PhysStateTables
public import SymPlGH.Evaluation.Ordinary.Record.Strands.AtomFibres

/-!
# The maps and the fibre family of the atoms of the physical record tables over a palette

Lemma 17.16 (the fermionic fibre), Lemmas 17.27 and 17.2.

The record is evaluated over any palette `F` on the letters of the state palette, from a map `gR c` of `F` of every
coupon of correct parity. At the coupon atoms these give the maps `physGC` (from `couponAtomMap`): the map of a coupon
of correct parity carried to its atoms, zero at the other atoms; they are ray-realized when zero is (`phys_hg_c`).

The tags of the readers live in the fibre: a reader read at a tag value is a family of label blocks `rdF x v` on the
word of its letter. The fibre family of the atoms at a tuple of tags (`physFam`, from `atomFamOf`) is the fibre of the
maps of the coupons at the coupon atoms (`physFam_coupon`), and at a reader atom the family of its letter at the tag
value read by its reference, on the word of the letter followed by the empty word (`phys_reader_fam`). A reader with a
code leg on the word of each letter (`rdℓ`), whose component at the opened point of every tag value is the family of
its letter there (`hcomp`), has at every reader atom the components that are the fibre family of the atoms
(`phys_hrdc`, the hypothesis `hrdc` of `cfgKind_cfgFamily`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

open SymPlGH.Evaluation.Parity SymPlGH.Evaluation.Structural SymPlGH.Decision.Spaces Word
open SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Ordinary SymPlGH.Geometry LabelProp Strand CodeLegs
open PlanarCounting.Statement SymPlGH.GHStatement
open SymPlGH.Evaluation.Ordinary.Palette (PLetter RoleParity)
open Matrix
open scoped Matrix Kronecker

namespace Ribbon

section Tags

variable {q : ℕ} {P : Presentation q}
  {Lf : SymPlGH.Assembly.OrdinaryLift fun x y => P.field.complexEmbedding (Matrix.of P.interaction.table x y)}
  {hdiag : ∀ a, Lf.core a a = 1} {scale : Lf.scale = 1}
  {frt : SymPlGH.FiniteType.OrdinaryFRT (Matrix.of P.interaction.table)}
  {r₀ : ℕ} {hr₀ : Odd r₀} {hrh₀ : r₀ < Lf.period} {hW₀ : ∃ a, liftMoment Lf a r₀ ≠ 0}
  (T : PhysTagsC Lf hdiag scale frt hr₀ hrh₀ hW₀) {extra : Finset ℂ} (R : PhysRecordField P (physCover T extra))

attribute [local instance] physChargeComm physChargeFintype physChargeDecEq physBlockFintype

/-! ## The maps of the coupons at the atoms -/

variable (F : Alphabet (PLetter Lf.period))

variable (gR : ∀ c : Fin (physTables T R).signature.coupons, RoleParity (physRoleOf T R c) →
    Mat F.dim (ofList (someL (physLetterT T R)) ((physTables T R).signature.input c))
      (ofList (someL (physLetterT T R)) ((physTables T R).signature.output c)))
  (hgR : ∀ c h, RReal (F := F) (gR c h))

/-- **The maps of the coupons at the atoms** (`couponAtomMap`): at an atom of a coupon of correct parity the map of
the coupon carried to the words of the atom; zero at the other coupons and at the readers. -/
abbrev physGC : ∀ a : RefAtom (withReaders (physTables T R).signature),
    Mat F.dim (ofList (someL (physLetterT T R)) ((withReaders (physTables T R).signature).input a.1))
      (ofList (someL (physLetterT T R)) ((withReaders (physTables T R).signature).output a.1)) :=
  couponAtomMap (F := F) (physLetterT T R) (fun c => RoleParity (physRoleOf T R c)) gR

include hgR in
/-- **The maps of the coupons at the atoms are ray-realized** when zero is. -/
theorem phys_hg_c (hzero : ∀ X Y : Word (PLetter Lf.period), RReal (F := F) (0 : Mat F.dim X Y))
    (a : RefAtom (withReaders (physTables T R).signature)) : RReal (F := F) (physGC T R F gR a) :=
  rReal_couponAtomMap (physLetterT T R) _ gR hgR hzero a

/-! ## The fibre family of the atoms -/

variable {J₀ : Type} [Fintype J₀] [DecidableEq J₀] {line neutral evenSort : PLetter Lf.period → Prop}
  {reader : ∀ W : Word (PLetter Lf.period), Set (Mat F.dim W W)}
  (Φ : LabelledSuperFibre F J₀ line neutral evenSort reader) {Dp : ℕ} {C : CodeFibre Φ Dp}
  {D : ℕ} (rdF : ∀ x : Fin (physTables T R).letters, Fin D → ∀ b c : J₀,
    Matrix (Φ.Idx (.letter (someL (physLetterT T R) x)) b c) (Φ.Idx (.letter (someL (physLetterT T R) x)) b c) ℂ)

/-- **The fibre family of the atoms of the physical record tables at a tuple of tags** (`atomFamOf`): at a coupon
atom the fibre of the map of the coupons at the atoms (`physGC`); at a reader atom the family of its letter at the tag
value read by its reference, on the word of the letter followed by the empty word. -/
abbrev physFam [NeZero D] (zs : List (Fin D)) : ∀ a : RefAtom (withReaders (physTables T R).signature), ∀ b c : J₀,
    Matrix (Φ.Idx (ofList (someL (physLetterT T R)) ((withReaders (physTables T R).signature).output a.1)) b c)
      (Φ.Idx (ofList (someL (physLetterT T R)) ((withReaders (physTables T R).signature).input a.1)) b c) ℂ :=
  atomFamOf Φ (physLetterT T R)
    (fun a b c => Φ.map ⟨physGC T R F gR a,
      couponAtomMap_mem (physLetterT T R) _ gR (fun c h => (hgR c h).mem) a⟩ b c)
    (fun x r b c => listEndFib Φ b c (rdF x (zs.getD r.1.2 0) b c))

/-- **At a coupon atom the fibre family is the fibre of the map of the coupons at the atoms.** -/
theorem physFam_coupon (hzero : ∀ X Y : Word (PLetter Lf.period), RReal (F := F) (0 : Mat F.dim X Y))
    [NeZero D] (zs : List (Fin D)) (c : Fin (physTables T R).signature.coupons) (r : TagRefs) (b c' : J₀) :
    physFam T R F gR hgR Φ rdF zs (Fin.castAdd (physTables T R).letters c, r) b c' =
      Φ.map ⟨physGC T R F gR (Fin.castAdd (physTables T R).letters c, r),
        (phys_hg_c T R F gR hgR hzero (Fin.castAdd (physTables T R).letters c, r)).mem⟩ b c' :=
  congrFun (congrFun (atomFamOf_coupon Φ (physLetterT T R) _ _ c r) b) c'

/-- **The family of a reader atom on the one-letter word of its letter is the family of the letter** at the tag value
read there, on the word of the letter followed by the empty word. -/
theorem phys_reader_fam [NeZero D] (zs : List (Fin D)) (x : Fin (physTables T R).letters) (t : ℕ) (b c : J₀) :
    readerFam Φ (someL (physLetterT T R)) (physFam T R F gR hgR Φ rdF zs) x t b c =
      listEndFib Φ b c (rdF x (zs.getD t 0) b c) :=
  readerFam_atomFamOf Φ (physLetterT T R) _ _ x t b c

/-- **The components of the readers at the reader atoms are the fibre family of the atoms** (the hypothesis `hrdc`
of `cfgKind_cfgFamily`): the reader of every letter with a code leg on the word of the letter (`rdℓ`), carried to the
reader atoms, has at the opened point of the entry read by the reference of an atom the block of the fibre family of
the atom, when on the words of the letters its components at the opened points of the tag values are the families of
the letters (`hcomp`). -/
theorem phys_hrdc (hzero : ∀ X Y : Word (PLetter Lf.period), RReal (F := F) (0 : Mat F.dim X Y))
    [NeZero D] (e : Fin D ≃ Fin Dp)
    (rdℓ : ∀ x : Fin (physTables T R).letters, Mat F.dim (.letter (someL (physLetterT T R) x))
      (.tensor codeLetter (.letter (someL (physLetterT T R) x))))
    (hrdℓ : ∀ x, RReal (F := F) (rdℓ x))
    (hcomp : ∀ (x : Fin (physTables T R).letters) (v : Fin D) (b c : J₀),
      codeCompOf C ⟨rdℓ x, (hrdℓ x).mem⟩ b c (e v) = rdF x v b c)
    (zs : List (Fin D)) (x : Fin (physTables T R).letters) (r : TagRefs) (b c : J₀) :
    codeCompOf C ⟨readerAtomMap (physLetterT T R) (fun y => listCodeMap (rdℓ y))
        (Fin.natAdd (physTables T R).signature.coupons x, r),
        (rReal_readerAtomMap (physLetterT T R) (fun y => listCodeMap (rdℓ y)) (fun y => rReal_listCodeMap (hrdℓ y))
          hzero _).mem⟩ b c (e (zs.getD r.1.2 0)) =
      physFam T R F gR hgR Φ rdF zs (Fin.natAdd (physTables T R).signature.coupons x, r) b c :=
  codeCompOf_readerAtomMap_fib Φ (physLetterT T R) _ _ (fun y => listCodeMap (rdℓ y))
    (fun y => (rReal_listCodeMap (hrdℓ y)).mem)
    (fun a => (rReal_readerAtomMap (physLetterT T R) (fun y => listCodeMap (rdℓ y))
      (fun y => rReal_listCodeMap (hrdℓ y)) hzero a).mem)
    (fun r => e (zs.getD r.1.2 0))
    (fun y _ b c => (codeCompOf_listCodeMap_fib (hrdℓ y).mem _ b c _).trans
      (congrArg (listEndFib Φ b c) (hcomp y _ b c)))
    x r b c

end Tags

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord
