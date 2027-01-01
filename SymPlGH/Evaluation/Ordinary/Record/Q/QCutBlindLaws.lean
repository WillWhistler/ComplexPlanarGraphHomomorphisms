module

public import SymPlGH.Evaluation.Ordinary.Record.Q.QPhysLiveLaws
public import SymPlGH.Evaluation.Ordinary.Record.Strands.QBlindGrade
public import SymPlGH.Evaluation.Ordinary.Record.Strands.QBitAtoms
public import SymPlGH.Evaluation.Ordinary.Record.Cut.Notation
public import SymPlGH.Evaluation.Ordinary.Record.Q.Notation
public import SymPlGH.Evaluation.Ordinary.Record.Strands.Notation

/-!
# The unit laws of the sector-blind matrix parts of the physical record tables of type Q

See Lemma 17.27.

A twist read off the sectors of the matrix parts at a hub (`hubSec`) is kept by every operator by position whose
nonzero entries keep the sectors of the matrix parts (`hubSec_keep_out`, `hubSec_keep_in`). In a coherent matrix-unit
gauge of type Q the units of the slots of the matrix parts keep every sector function kept by the moves of the slots.
So when the fibres of the coupon map of a role carry the units of their letters, the sector-blind matrix part of the
restriction of the fibre family of the physical record tables at every atom of the coupon carries the units of the
slots of the matrix parts (`CutGaugeQ.physBlind_comm`, `physBlind_out`, `physBlind_in`): the unit laws of the keyed
roles on the matrix parts. A sector function read off the cores of the matrix parts is kept by the slots
(`CutGaugeQ.sec_set_of_core`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

namespace LabelProp

open SymPlGH.Decision.Spaces Word OrderedCoordinateMatrix
open SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Ordinary
open Matrix

section Keep

variable {n : ℕ} {dim₀ : Fin n → ℕ} (sec : ∀ x, Fin (dim₀ x) → Fin 2)

/-- **The sector at a position is read off the sectors of the letters of a tuple.** -/
theorem posSec_eq_of_keysW : ∀ (w : List (Fin n)) (m : ℕ) (j j' : WordIdx dim₀ w),
    keysW sec w j = keysW sec w j' → posSec sec w m j = posSec sec w m j'
  | [], _, _, _, _ => rfl
  | _ :: _, 0, _, _, h => (List.cons.inj h).1
  | _ :: w, m + 1, j, j', h => posSec_eq_of_keysW w m j.2 j'.2 (List.cons.inj h).2

variable {J₀ : Type} [Fintype J₀] [DecidableEq J₀] {A : Type} {inp out : A → List (Fin n)} {K : KronCoords n J₀}
  (C : QCoordsK K) (sec : ∀ x, Fin (C.dim₀ x) → Fin 2) (hub : ∀ k, Fin (out k).length ⊕ Fin (inp k).length)

/-- **The twist at the hub is kept by an operator on the output keeping the sectors.** -/
theorem hubSec_keep_out (k : A) (a c : J₀) (D : Matrix (WordIdx C.dim₀ (out k)) (WordIdx C.dim₀ (out k)) ℂ)
    (hD : ∀ j j', D j j' ≠ 0 → keysW sec (out k) j = keysW sec (out k) j') (j j' : WordIdx C.dim₀ (out k))
    (i : WordIdx C.dim₀ (inp k)) (hne : D j j' ≠ 0) : hubSec C sec hub k a c j' i = hubSec C sec hub k a c j i := by
  unfold hubSec secAt
  rcases hub k with p | p
  · exact posSec_eq_of_keysW sec _ p j' j (hD j j' hne).symm
  · rfl

/-- **The twist at the hub is kept by an operator on the input keeping the sectors.** -/
theorem hubSec_keep_in (k : A) (a c : J₀) (D : Matrix (WordIdx C.dim₀ (inp k)) (WordIdx C.dim₀ (inp k)) ℂ)
    (hD : ∀ i i', D i i' ≠ 0 → keysW sec (inp k) i = keysW sec (inp k) i') (j : WordIdx C.dim₀ (out k))
    (i' i : WordIdx C.dim₀ (inp k)) (hne : D i' i ≠ 0) : hubSec C sec hub k a c j i' = hubSec C sec hub k a c j i := by
  unfold hubSec secAt
  rcases hub k with p | p
  · rfl
  · exact posSec_eq_of_keysW sec _ p i' i (hD i' i hne)

end Keep

section Grade

variable {𝕜 : Type} [Field 𝕜] {n : ℕ} {dim dim₀ μ : Fin n → ℕ} (sp : ∀ x, Fin (dim x) ≃ Fin (dim₀ x) × Fin (μ x))
  {u v : List (Fin n)}

/-- **Two units on the matrix parts acting alike on the input of a matrix act alike on its sector-blind matrix part**
when they keep the twists of the pairs they move. -/
theorem blindPart_in_eq (B : Fin 2 → Matrix (WordIdx μ v) (WordIdx μ u) 𝕜)
    (τOf : WordIdx dim₀ v → WordIdx dim₀ u → Fin 2) (X : Matrix (WordIdx dim v) (WordIdx dim u) 𝕜)
    (D₁ D₂ : Matrix (WordIdx dim₀ u) (WordIdx dim₀ u) 𝕜) (hX : X * krW sp D₁ 1 = X * krW sp D₂ 1)
    (hR₁ : ∀ j i' i, D₁ i' i ≠ 0 → τOf j i' = τOf j i) (hR₂ : ∀ j i' i, D₂ i' i ≠ 0 → τOf j i' = τOf j i) :
    blindPart sp B τOf X * D₁ = blindPart sp B τOf X * D₂ := by
  have eR : ∀ D : Matrix (WordIdx dim₀ u) (WordIdx dim₀ u) 𝕜, (∀ j i' i, D i' i ≠ 0 → τOf j i' = τOf j i) →
      ∀ j i, (blindPart sp B τOf X * D) j i = bitCoef (B (τOf j i)) (bitBlk sp (X * krW sp D 1) j i) := by
    intro D hR j i
    rw [bitBlk_mul_krW_one, bitCoef_sum, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun i' _ => ?_
    by_cases hD : D i' i = 0
    · simp [hD, bitCoef_zero]
    · rw [bitCoef_smul, blindPart, hR j i' i hD, mul_comm]
  ext j i
  rw [eR D₁ hR₁, eR D₂ hR₂, hX]

end Grade

end LabelProp

open SymPlGH.Evaluation.Parity SymPlGH.Evaluation.Structural SymPlGH.Decision.Spaces Word
open SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Ordinary SymPlGH.Geometry LabelProp Strand CodeLegs
open PlanarCounting.Statement SymPlGH.GHStatement
open SymPlGH.Evaluation.Ordinary.Palette (PLetter RoleParity)
open Matrix
open scoped Matrix Kronecker

namespace Ribbon

section PhysBlind

variable {q : ℕ} {P : Presentation q}
  {Lf : SymPlGH.Assembly.OrdinaryLift fun x y => P.field.complexEmbedding (Matrix.of P.interaction.table x y)}
  {hdiag : ∀ a, Lf.core a a = 1} {scale : Lf.scale = 1}
  {frt : SymPlGH.FiniteType.OrdinaryFRT (Matrix.of P.interaction.table)}
  {r₀ : ℕ} {hr₀ : Odd r₀} {hrh₀ : r₀ < Lf.period} {hW₀ : ∃ a, liftMoment Lf a r₀ ≠ 0} [NeZero Lf.period]
  (T : PhysTagsC Lf hdiag scale frt hr₀ hrh₀ hW₀) {extra : Finset ℂ} (R : PhysRecordField P (physCover T extra))

attribute [local instance] physChargeComm physChargeFintype physChargeDecEq physBlockFintype
attribute [local instance] LabelledSuperFibre.idxFintype LabelledSuperFibre.idxDecEq

open scoped Notation.PCoup Notation.PSig SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.PL_q Notation.PRo
  Notation.LA

variable (F : Alphabet (PLetter Lf.period))
  {J₀ : Type} [Fintype J₀] [DecidableEq J₀] {line neutral evenSort : PLetter Lf.period → Prop}
  {reader : ∀ W : Word (PLetter Lf.period), Set (Mat F.dim W W)}
  {Rg : RegularFibre F J₀} {Pp : PlainPalette Rg line neutral evenSort reader}
  (gR : ∀ c : Fin (physTables T R).signature.coupons, RoleParity (physRoleOf T R c) →
    Mat F.dim (ofList (someL (physLetterT T R)) ((physTables T R).signature.input c))
      (ofList (someL (physLetterT T R)) ((physTables T R).signature.output c)))
  (hgR : ∀ c h, RReal (F := F) (gR c h))
  (hzero : ∀ X Y : Word (PLetter Lf.period), RReal (F := F) (0 : Mat F.dim X Y))
  {D : ℕ} [NeZero D] (rdF : ∀ x : Fin (physTables T R).letters, Fin D → ∀ b c : J₀,
    Matrix (Rg.Idx (.letter (someL (physLetterT T R) x)) b c) (Rg.Idx (.letter (someL (physLetterT T R) x)) b c) ℂ)
  {LB : LetterBends PRo F (physLetterT T R)} {Blk : Type} [Fintype Blk] [DecidableEq Blk] [Nonempty Blk] {B : ℕ}
  [NeZero B]
  {ML MR : ∀ y : PLetter Lf.period, Blk → Fin B → Fin B → ∀ l m : J₀,
    Matrix (Rg.Idx (.letter y) l m) (Rg.Idx (.letter y) l m) ℂ}
  {G' : Type} [Fintype G'] [DecidableEq G']
  {TA : G' → ∀ l m : J₀, Matrix (Rg.Idx (.letter LA) l m) (Rg.Idx (.letter LA) l m) ℂ}
  {ιg : G' → G'} {blkOf : G' → Blk × Blk} {K : ℕ}
  {PX : ∀ (b : Bool) (l m : J₀), Matrix (Rg.Idx (.letter (letterX PRo (physLetterT T R) b)) l m)
    (Rg.Idx (.letter (letterX PRo (physLetterT T R) b)) l m) ℂ}
  {V : ∀ (y : PLetter Lf.period) (l m : J₀), Matrix (Rg.Idx (.letter y) l m) (Rg.Idx (.letter y) l m) ℂ}
  {famA : ∀ l m : J₀, Rg.Idx (.letter LA) l m → G'} {multA : ∀ l m : J₀, Rg.Idx (.letter LA) l m → Fin 2}
  {rowA colA : ∀ l m : J₀, Rg.Idx (.letter LA) l m → Fin B}
  {blkX : ∀ (b : Bool) (l m : J₀), Rg.Idx (.letter (letterX PRo (physLetterT T R) b)) l m → Blk × Blk}
  {rowX colX : ∀ (b : Bool) (l m : J₀), Rg.Idx (.letter (letterX PRo (physLetterT T R) b)) l m → Fin B}
  {multX : ∀ (b : Bool) (l m : J₀), Rg.Idx (.letter (letterX PRo (physLetterT T R) b)) l m → Fin K}
  {liveX : ∀ (b : Bool) (l m : J₀), Rg.Idx (.letter (letterX PRo (physLetterT T R) b)) l m → Bool}
  {πX : ∀ l m : J₀, Rg.Idx (.letter (letterX PRo (physLetterT T R) true)) l m ≃
    Rg.Idx (.letter (letterX PRo (physLetterT T R) false)) m l}
  {lA GrA : ∀ l m : J₀, Matrix (Rg.Idx (.letter LA) l m) (Rg.Idx (.letter LA) l m) ℂ}
  {lX rX GrX : ∀ (b : Bool) (l m : J₀), Matrix (Rg.Idx (.letter (letterX PRo (physLetterT T R) b)) l m)
    (Rg.Idx (.letter (letterX PRo (physLetterT T R) b)) l m) ℂ} {Mq : QMultCoords K}

open scoped Notation.GQ_GG_etc SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.QC

namespace CutGaugeQ

open Classical

variable (hQ : GQ) (hσ : Function.Injective (physLetterT T R)) (hlA2 : ∀ l m, lA l m * lA l m = 1)
  (hlX2 : ∀ b l m, lX b l m * lX b l m = PX b l m)
  (sec : ∀ x, Fin ((hQ.qCoords hlA2 hlX2 hσ).dim₀ x) → Fin 2)
  (hsec : ∀ b x h m r, sec x ((hQ.slotQ hσ hlA2 hlX2 b x h).set m r) = sec x m)
  (Bt : ∀ a : RefAtom (withReaders PSig), J₀ → J₀ → Fin 2 →
    Matrix (WordIdx (hQ.qCoords hlA2 hlX2 hσ).μx ((withReaders PSig).output a.1))
      (WordIdx (hQ.qCoords hlA2 hlX2 hσ).μx ((withReaders PSig).input a.1)) ℂ)
  (hub : ∀ a : RefAtom (withReaders PSig), Fin ((withReaders PSig).output a.1).length ⊕
    Fin ((withReaders PSig).input a.1).length)

set_option hygiene false in
local notation "BM" z:max => blindM (inp := fun a : RefAtom (withReaders PSig) => (withReaders PSig).input a.1)
  (out := fun a : RefAtom (withReaders PSig) => (withReaders PSig).output a.1)
  (liveFam K₀ LK (kronFam PΦ PL (PFam z))) Bt (hubSec QC sec hub)

set_option hygiene false in
local notation "UO" k:max m:max b:max i:max r:max s:max =>
  posOp (WO k) (PosFam.single m (letterOps (ActsT PRo) (hQ.slotQ hσ hlA2 hlX2 b) i r s))

set_option hygiene false in
local notation "UI" k:max m:max b:max i:max r:max s:max =>
  posOp (WI k) (PosFam.single m (letterOps (ActsT PRo) (hQ.slotQ hσ hlA2 hlX2 b) i r s))

end CutGaugeQ

end PhysBlind

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord
