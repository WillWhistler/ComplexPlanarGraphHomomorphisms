module

public import SymPlGH.Evaluation.Ordinary.Record.PhysBlockHost
public import SymPlGH.Evaluation.Ordinary.Palette.StateZCompiled
public import SymPlGH.Evaluation.Ordinary.Record.Notation

/-!
# The collected blocks of the physical record tables at refined tags

A neutral block made entirely of such lines has a scalar entry at specified labels
(Lemmas 17.9 and 17.27). The record word realization keeps the compiled
letters on their old words. On words of compiled letters the coordinates of the record at refined tags are those of
the palette with field lines on states, through the reindexing `zIdxS`, which is the identity on every letter.

* Reindexing by `zIdxS` respects products, Kronecker products, identities and the unit constraints (`reindexZ_mul`,
  `reindexZ_kron`, `reindexZ_one`, `reindexZ_unitL`), so it carries `hostMap` of an alphabet with the coordinates of the
  palette with field lines on states to `hostMap` of the record palette at refined tags (`hostMap_reindex`).
* The coupon maps of the physical record tables at refined tags are the maps of the palette with field lines on states
  of their matrices, reindexed (`gRZ`). At a collected block this is `hostMap` of the line vectors in the record palette
  at refined tags (`gRZ_block`), so the coupon satisfies the law of the controlled projectors at its sort ports whatever
  the controlled projectors (`physLegLaw_blockZ`), as at the palette with field lines on states (`physLegLaw_block`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

open SymPlGH.Evaluation.Parity SymPlGH.Evaluation.Structural SymPlGH.Decision.Spaces Word
open SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Ordinary SymPlGH.Geometry LabelProp Strand CodeLegs
open PlanarCounting.Statement SymPlGH.GHStatement
open SymPlGH.Evaluation.Ordinary.Palette (PLetter statePalette RoleParity ZChart zDim zIdxS codeFree codeFree_ofList
  recordZPalette PaletteData)
open SymPlGH.OrderedCoordinateMatrix Matrix
open scoped Matrix Kronecker

/-- **A permutation matrix reindexed by bijections** is the permutation matrix of the conjugated bijection. -/
theorem ofEquiv_submatrix_equiv {X Y X' Y' : Type*} [DecidableEq Y] [DecidableEq Y'] (e : X ≃ Y) (r : Y' ≃ Y)
    (c : X' ≃ X) : (ofEquiv e).submatrix r c = ofEquiv ((c.trans e).trans r.symm) := by
  ext y x
  simp only [Matrix.submatrix_apply, ofEquiv_apply, Equiv.trans_apply]
  exact if_congr r.eq_symm_apply.symm rfl rfl

section Reindex

variable {q : ℕ} {K : Type} [Field K] {ι : K →+* ℂ} {M : Matrix (Fin q) (Fin q) K}
  {L : SymPlGH.Assembly.OrdinaryLift fun x y => ι (M x y)} {P : PaletteData L}
  {W : Type} {words : W → List (LineLetter L.period)} (Z : ZChart P words)

/-- Reindexing respects products. -/
theorem reindexZ_mul {X Y Y' : Word (PLetter L.period)} (hX : codeFree X) (hY : codeFree Y) (hY' : codeFree Y')
    (A : Mat (statePalette P words).dim X Y) (B : Mat (statePalette P words).dim Y Y') :
    (B * A).submatrix (zIdxS Z Y' hY') (zIdxS Z X hX) =
      B.submatrix (zIdxS Z Y' hY') (zIdxS Z Y hY) * A.submatrix (zIdxS Z Y hY) (zIdxS Z X hX) :=
  (Matrix.submatrix_mul_equiv B A _ (zIdxS Z Y hY) _).symm

/-- Reindexing respects identities. -/
theorem reindexZ_one {X : Word (PLetter L.period)} (hX : codeFree X) :
    (1 : Mat (statePalette P words).dim X X).submatrix (zIdxS Z X hX) (zIdxS Z X hX) = 1 :=
  Matrix.submatrix_one_equiv _

/-- Reindexing respects the left unit constraint. -/
theorem reindexZ_unitL {X : Word (PLetter L.period)} (hX : codeFree X) :
    (ofEquiv (Equiv.uniqueProd (Index (statePalette P words).dim X) Unit).symm :
        Mat (statePalette P words).dim X (.tensor .empty X)).submatrix
        (zIdxS Z (.tensor .empty X) ⟨trivial, hX⟩) (zIdxS Z X hX) =
      ofEquiv (Equiv.uniqueProd (Index (zDim Z) X) Unit).symm := by
  rw [ofEquiv_submatrix_equiv]
  congr 1
  apply Equiv.ext
  intro a
  apply Prod.ext
  · rfl
  · exact (zIdxS Z X hX).symm_apply_apply a

variable {Gen : Word (PLetter L.period) → Word (PLetter L.period) → Type}
  (rdG : ∀ {X Y : Word (PLetter L.period)}, Gen X Y → Mat (statePalette P words).dim X Y)
  {n : ℕ} (σ' : Fin n → CompiledLetter L.period)

/-- **Reindexing carries `hostMap`** of an alphabet with the coordinates of the palette with field lines on states to
`hostMap` of the record palette at refined tags, for the reindexed states. -/
theorem hostMap_reindex
    (s : ∀ y : Fin n, Mat (Alphabet.mk (statePalette P words).dim Gen rdG : Alphabet (PLetter L.period)).dim .empty
      (.letter (some (σ' y)))) (x : Fin n) :
    ∀ ls : List (Fin n),
      (hostMap (F := (Alphabet.mk (statePalette P words).dim Gen rdG : Alphabet (PLetter L.period))) σ' s x
          ls).submatrix
          (zIdxS Z (ofList (someL σ') (ls ++ [x])) (codeFree_ofList σ' _))
          (zIdxS Z (ofList (someL σ') [x]) (codeFree_ofList σ' _)) =
        hostMap (F := recordZPalette P words Z) σ'
          (fun y => (s y).submatrix (zIdxS Z (.letter (some (σ' y))) (Option.some_ne_none _))
            (zIdxS Z .empty trivial))
          x ls
  | [] => reindexZ_one Z (codeFree_ofList σ' [x])
  | y :: ls => by
    have ih := hostMap_reindex s x ls
    have hx : codeFree (ofList (someL σ') [x]) := codeFree_ofList σ' [x]
    have hm := reindexZ_mul Z (X := ofList (someL σ') [x]) (Y := .tensor .empty (ofList (someL σ') [x]))
      (Y' := ofList (someL σ') (y :: ls ++ [x])) hx ⟨trivial, hx⟩ (codeFree_ofList σ' _)
      (ofEquiv (Equiv.uniqueProd (Index (statePalette P words).dim (ofList (someL σ') [x])) Unit).symm)
      (s y ⊗ₖ hostMap (F := (Alphabet.mk (statePalette P words).dim Gen rdG : Alphabet (PLetter L.period))) σ' s x ls)
    refine hm.trans ?_
    rw [reindexZ_unitL Z hx]
    exact congrArg (fun A => A * ofEquiv (Equiv.uniqueProd (Index (zDim Z) (ofList (someL σ') [x])) Unit).symm)
      (by rw [← ih]; rfl)

end Reindex

namespace Ribbon

section Physical

variable {q : ℕ} {P : Presentation q}
  {Lf : SymPlGH.Assembly.OrdinaryLift fun x y => P.field.complexEmbedding (Matrix.of P.interaction.table x y)}
  {hdiag : ∀ a, Lf.core a a = 1} {scale : Lf.scale = 1}
  {frt : SymPlGH.FiniteType.OrdinaryFRT (Matrix.of P.interaction.table)}
  {r₀ : ℕ} {hr₀ : Odd r₀} {hrh₀ : r₀ < Lf.period} {hW₀ : ∃ a, liftMoment Lf a r₀ ≠ 0}
  (T : PhysTagsC Lf hdiag scale frt hr₀ hrh₀ hW₀) {extra : Finset ℂ} (R : PhysRecordField P (physCover T extra))
  (Z : ZChart (physPaletteData Lf hdiag scale frt hr₀ hrh₀ hW₀) (physWords Lf hdiag scale frt hr₀ hrh₀ hW₀))

attribute [local instance] physChargeComm physChargeFintype physChargeDecEq physBlockFintype

open scoped Notation.SPal Notation.ZPal

/-- **The coupon maps of the physical record tables at refined tags**: the maps of the palette with field lines on
states of their matrices, reindexed to the coordinates of the record at refined tags. -/
def gRZ (c : Fin (physTables T R).signature.coupons) (_h : RoleParity (physRoleOf T R c)) :
    Mat (ZPal).dim (ofList (someL (physLetterT T R)) ((physTables T R).signature.input c))
      (ofList (someL (physLetterT T R)) ((physTables T R).signature.output c)) :=
  (stateGenMat (physPaletteData Lf hdiag scale frt hr₀ hrh₀ hW₀) (physWords Lf hdiag scale frt hr₀ hrh₀ hW₀)
      (someL (physLetterT T R)) (physTables T R).dim (physLetterIdxT T R) ((physTables T R).signature.input c)
      ((physTables T R).signature.output c) (physMatC T R c)).1.submatrix
    (zIdxS Z (ofList (someL (physLetterT T R)) ((physTables T R).signature.output c))
      (codeFree_ofList (physLetterT T R) _))
    (zIdxS Z (ofList (someL (physLetterT T R)) ((physTables T R).signature.input c))
      (codeFree_ofList (physLetterT T R) _))

/-- Reindexing commutes with carrying a map along equalities of its lists. -/
theorem listCast_reindexZ {u v u' v' : List (Fin (physTables T R).letters)} (hu : u = u') (hv : v = v')
    (A : Mat (SPal).dim (ofList (someL (physLetterT T R)) u) (ofList (someL (physLetterT T R)) v)) :
    (listCast (X := fun u v => Mat (SPal).dim (ofList (someL (physLetterT T R)) u)
        (ofList (someL (physLetterT T R)) v)) hu hv A).submatrix
        (zIdxS Z (ofList (someL (physLetterT T R)) v') (codeFree_ofList (physLetterT T R) v'))
        (zIdxS Z (ofList (someL (physLetterT T R)) u') (codeFree_ofList (physLetterT T R) u')) =
      listCast (X := fun u v => Mat (ZPal).dim (ofList (someL (physLetterT T R)) u)
        (ofList (someL (physLetterT T R)) v)) hu hv
        (A.submatrix (zIdxS Z (ofList (someL (physLetterT T R)) v) (codeFree_ofList (physLetterT T R) v))
          (zIdxS Z (ofList (someL (physLetterT T R)) u) (codeFree_ofList (physLetterT T R) u))) := by
  subst hu hv
  rfl

/-- **The coupon of a collected block at refined tags is `hostMap` of the line vectors** in the record palette at
refined tags. -/
theorem gRZ_block (bw : PhysBlock Lf hdiag scale frt hr₀ hrh₀ hW₀)
    (h : RoleParity (physRoleOf T R ((physRoles T R).coupon (.block bw)))) :
    gRZ T R Z ((physRoles T R).coupon (.block bw)) h =
      listCast (X := fun u v => Mat (ZPal).dim (ofList (someL (physLetterT T R)) u)
          (ofList (someL (physLetterT T R)) v))
        (physBlock_input T R bw) (physBlock_output T R bw)
        (hostMap (F := ZPal) (physLetterT T R)
          (fun y => ((physChart T R y)ᴴ * physLineCol T R y).submatrix
            (zIdxS Z (.letter (some (physLetterT T R y))) (Option.some_ne_none _)) (zIdxS Z .empty trivial))
          ((physRoles T R).letter .even)
          (((physRoles T R).words bw).map fun ℓ => (physRoles T R).letter (CompiledLetter.ofLine ℓ))) := by
  have hB := physStateBlock_hostMap T R (Gen := (SPal).Gen) (fun {X Y} g => (SPal).read (X := X) (Y := Y) g) bw
  refine (congrArg (fun A => Matrix.submatrix A
    (zIdxS Z (ofList (someL (physLetterT T R)) ((physTables T R).signature.output ((physRoles T R).coupon (.block bw))))
      (codeFree_ofList (physLetterT T R) _))
    (zIdxS Z (ofList (someL (physLetterT T R)) ((physTables T R).signature.input ((physRoles T R).coupon (.block bw))))
      (codeFree_ofList (physLetterT T R) _))) hB).trans ?_
  refine (listCast_reindexZ T R Z (physBlock_input T R bw) (physBlock_output T R bw) _).trans ?_
  exact congrArg (listCast (X := fun u v => Mat (ZPal).dim (ofList (someL (physLetterT T R)) u)
      (ofList (someL (physLetterT T R)) v)) (physBlock_input T R bw) (physBlock_output T R bw))
    (hostMap_reindex Z (fun {X Y} g => (SPal).read (X := X) (Y := Y) g) (physLetterT T R) _ _ _)

/-- **The coupon of a collected block at refined tags satisfies the law of the controlled projectors** at its sort
ports, whatever the code maps and the controlled projectors of the record palette at refined tags (the hypothesis
`hBlk` of the records assembly at refined tags). -/
theorem physLegLaw_blockZ (O : CodeOps (ZPal))
    (RQℓ : ∀ x : Fin (physTables T R).letters, Mat (ZPal).dim (.letter (someL (physLetterT T R) x))
      (.tensor codeLetter (.letter (someL (physLetterT T R) x))))
    (bw : PhysBlock Lf hdiag scale frt hr₀ hrh₀ hW₀)
    (h : RoleParity (physRoleOf T R ((physRoles T R).coupon (.block bw)))) :
    (gRZ T R Z ((physRoles T R).coupon (.block bw)) h ⊗ₖ (1 : Mat (ZPal).dim codeLetter codeLetter)) *
        legAt O (physLetterT T R) RQℓ ((physTables T R).signature.input ((physRoles T R).coupon (.block bw))) 0 =
      legAt O (physLetterT T R) RQℓ ((physTables T R).signature.output ((physRoles T R).coupon (.block bw)))
          ((physRoles T R).words bw).length *
        gRZ T R Z ((physRoles T R).coupon (.block bw)) h := by
  rw [gRZ_block T R Z bw h]
  have e := hostMap_legLaw (O := O) (RQ := RQℓ)
    (fun y => ((physChart T R y)ᴴ * physLineCol T R y).submatrix
      (zIdxS Z (.letter (some (physLetterT T R y))) (Option.some_ne_none _)) (zIdxS Z .empty trivial))
    ((physRoles T R).letter .even)
    (((physRoles T R).words bw).map fun ℓ => (physRoles T R).letter (CompiledLetter.ofLine ℓ))
  rw [List.length_map] at e
  exact legLaw_listCast _ _ _ e

end Physical

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord
