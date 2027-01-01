module

public import SymPlGH.Evaluation.Ordinary.Record.PhysMatrixUnitConds
public import SymPlGH.Evaluation.Ordinary.Record.Cut.Notation
public import SymPlGH.Evaluation.Ordinary.Record.Notation
public import SymPlGH.Evaluation.Ordinary.Record.Strands.Notation

/-!
# The blocks of the tags of a typed `X` at a configuration

Section 17, after ; a component of the controlled projector of a typed `X` at a tag lies under the block units of one
pair of blocks.

When a component of the controlled projector of a typed `X` at a tag is absorbed on both sides by the block units of a
pair of blocks (`hQ`: the left units of the first block and the right units of the second), every coordinate in the
support of the projector of the tag in the gauge is live with that block pair (`physPtX_blk`). The absorption follows
when the component lies under the product of the two block units and commutes with the units
(`codeComp_absorb_of_blk`). This gives one block pair at every position of a typed `X` of a configuration
(`cfgBlk_of_tags`).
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
open SymPlGH.OrderedCoordinateMatrix Matrix
open scoped Matrix Kronecker

/-- **A matrix under the block units of a pair of blocks is absorbed by them on both sides**: when it
is the product of the left block unit of the first block and the right block unit of the second with itself (`hQE`)
and commutes with the units, each block unit absorbs it on either side. -/
theorem codeComp_absorb_of_blk {m : Type} [Fintype m] [DecidableEq m] {Blk : Type} [Fintype Blk] [DecidableEq Blk]
    {B : ℕ} (ML MR : Blk → Fin B → Fin B → Matrix m m ℂ) (Q : Matrix m m ℂ) (β : Blk × Blk)
    (hmulL : ∀ i p q i' p' q', ML i p q * ML i' p' q' = if i = i' ∧ q = p' then ML i p q' else 0)
    (hmulR : ∀ i p q i' p' q', MR i p q * MR i' p' q' = if i = i' ∧ q' = p then MR i p' q else 0)
    (hcomm : ∀ i p q i' p' q', ML i p q * MR i' p' q' = MR i' p' q' * ML i p q)
    (hQE : Q = (∑ p, ML β.1 p p) * (∑ q, MR β.2 q q) * Q)
    (hQL : ∀ i p q, ML i p q * Q = Q * ML i p q) (hQR : ∀ i p q, MR i p q * Q = Q * MR i p q) :
    (∑ p, ML β.1 p p) * Q = Q ∧ (∑ q, MR β.2 q q) * Q = Q ∧ Q * (∑ p, ML β.1 p p) = Q ∧
      Q * (∑ q, MR β.2 q q) = Q := by
  set EL := ∑ p, ML β.1 p p with hEL
  set ER := ∑ q, MR β.2 q q with hER
  have idL : EL * EL = EL := by
    simp only [hEL, Finset.sum_mul, Finset.mul_sum, hmulL]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.sum_eq_single p (fun p' _ hp => ite_eq_right fun h => hp h.2) (by simp)]
    simp
  have idR : ER * ER = ER := by
    simp only [hER, Finset.sum_mul, Finset.mul_sum, hmulR]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.sum_eq_single p (fun p' _ hp => ite_eq_right fun h => hp h.2.symm) (by simp)]
    simp
  have cLR : EL * ER = ER * EL := by
    simp only [hEL, hER, Finset.sum_mul, Finset.mul_sum, hcomm]
    rw [Finset.sum_comm]
  have hL1 : EL * Q = Q := by rw [hQE, ← Matrix.mul_assoc, ← Matrix.mul_assoc, idL]
  have hR1 : ER * Q = Q := by rw [hQE, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← cLR, Matrix.mul_assoc EL, idR]
  have cQL : Q * EL = EL * Q := by
    simp only [hEL, Finset.mul_sum, Finset.sum_mul, hQL]
  have cQR : Q * ER = ER * Q := by
    simp only [hER, Finset.mul_sum, Finset.sum_mul, hQR]
  exact ⟨hL1, hR1, cQL.trans hL1, cQR.trans hR1⟩

namespace Ribbon

section PhysCondsM
variable {q : ℕ} {P : Presentation q}
  {Lf : SymPlGH.Assembly.OrdinaryLift fun x y => P.field.complexEmbedding (Matrix.of P.interaction.table x y)}
  {hdiag : ∀ a, Lf.core a a = 1} {scale : Lf.scale = 1}
  {frt : SymPlGH.FiniteType.OrdinaryFRT (Matrix.of P.interaction.table)}
  {r₀ : ℕ} {hr₀ : Odd r₀} {hrh₀ : r₀ < Lf.period} {hW₀ : ∃ a, liftMoment Lf a r₀ ≠ 0}
  (T : PhysTagsC Lf hdiag scale frt hr₀ hrh₀ hW₀) {extra : Finset ℂ} (R : PhysRecordField P (physCover T extra))

attribute [local instance] physChargeComm physChargeFintype physChargeDecEq physBlockFintype
attribute [local instance] LabelledSuperFibre.idxFintype LabelledSuperFibre.idxDecEq
variable (F : Alphabet (PLetter Lf.period))
  {J₀ : Type} [Fintype J₀] [DecidableEq J₀] {line neutral evenSort : PLetter Lf.period → Prop}
  {reader : ∀ W : Word (PLetter Lf.period), Set (Mat F.dim W W)}
  {Rg : RegularFibre F J₀} (Pp : PlainPalette Rg line neutral evenSort reader) (gg : FibreGauge Rg)
  {Dp : ℕ} (C : CodeFibre (Pp.gauge gg).fibre Dp) (C₀ : CodeFibre Pp.fibre Dp) (O : CodeOps F)
  (RQℓ : ∀ x : Fin (physTables T R).letters, Mat F.dim (.letter (someL (physLetterT T R) x))
    (.tensor codeLetter (.letter (someL (physLetterT T R) x))))
  (hRQℓ : ∀ x, RReal (F := F) (RQℓ x))
  (RGℓ : ∀ x : Fin (physTables T R).letters, Mat F.dim (.letter (someL (physLetterT T R) x))
    (.tensor codeLetter (.letter (someL (physLetterT T R) x))))
  (hRGℓ : ∀ x, RReal (F := F) (RGℓ x))
  (gR : ∀ c : Fin (physTables T R).signature.coupons, RoleParity (physRoleOf T R c) →
    Mat F.dim (ofList (someL (physLetterT T R)) ((physTables T R).signature.input c))
      (ofList (someL (physLetterT T R)) ((physTables T R).signature.output c)))
  (hgR : ∀ c h, RReal (F := F) (gR c h))
  (hzero : ∀ X Y : Word (PLetter Lf.period), RReal (F := F) (0 : Mat F.dim X Y))
  {D : ℕ} [NeZero D] (rdF : ∀ x : Fin (physTables T R).letters, Fin D → ∀ b c : J₀,
    Matrix ((Pp.gauge gg).fibre.Idx (.letter (someL (physLetterT T R) x)) b c)
      ((Pp.gauge gg).fibre.Idx (.letter (someL (physLetterT T R) x)) b c) ℂ)
  (rdℓ : ∀ x : Fin (physTables T R).letters, Mat F.dim (.letter (someL (physLetterT T R) x))
    (.tensor codeLetter (.letter (someL (physLetterT T R) x))))
  (hrdℓ : ∀ x, RReal (F := F) (rdℓ x)) (e : Fin D ≃ Fin Dp)
  {Gl : Type} [CommGroup Gl] [DecidableEq Gl] (tagTr : Fin D → Gl) [MulAction Gl J₀]
  (lineR : LineLetter Lf.period → Equiv.Perm J₀) (trXL : Bool → J₀ → J₀ → Gl)
  {Gy : PLetter Lf.period → Type} [∀ y, Fintype (Gy y)] [∀ y, DecidableEq (Gy y)]
  (Tf : ∀ y, Gy y → ∀ a b, Matrix (Rg.Idx (.letter y) a b) (Rg.Idx (.letter y) a b) ℂ)
  {M : PLetter Lf.period → ℕ} (grOf : ∀ y, Gy y → Gl) (tagged : PLetter Lf.period → Prop)
  (fam : ∀ y (l l' : J₀), Rg.Idx (.letter y) l l' → Gy y)
  (mult : ∀ y (l l' : J₀), Rg.Idx (.letter y) l l' → Fin (M y))
  (tagIx : ∀ x : Fin (physTables T R).letters, Fin D → Gy (someL (physLetterT T R) x))
  {n : ℕ} [NeZero n]
  (enc : ∀ x : Fin (physTables T R).letters,
    J₀ × J₀ × Gy (someL (physLetterT T R) x) × Fin (M (someL (physLetterT T R) x)) ↪ Fin n)
  (ptX : ∀ x : Fin (physTables T R).letters, Fin D →
    Matrix (Fin (pdim (Pp.gauge gg).fibre (someL (physLetterT T R)) x))
      (Fin (pdim (Pp.gauge gg).fibre (someL (physLetterT T R)) x)) ℂ)
  (H : GaugeTags (physRoles T R) tagTr lineR trXL Pp gg (physLetterT T R) Tf grOf tagged fam mult tagIx)
  {sd : ℕ} [NeZero sd] (crd : Gl × Fin n ↪ Fin sd)
  {B K : ℕ} {Blk : Type} [DecidableEq Blk]
  (rowI colI : ∀ y (l l' : J₀), Rg.Idx (.letter y) l l' → Fin B)
  (blkX : ∀ y (l l' : J₀), Rg.Idx (.letter y) l l' → Blk × Blk)
  (multX : ∀ y (l l' : J₀), Rg.Idx (.letter y) l l' → Fin K)
  (liveI : ∀ y (l l' : J₀), Rg.Idx (.letter y) l l' → Bool)
  (encA : ∀ x : Fin (physTables T R).letters, J₀ × Gy (someL (physLetterT T R) x) × Fin B ↪ Fin n)
  (encE : CutXSlot J₀ Blk B ↪ Fin n) (encX : J₀ × J₀ × (Blk × Blk) × Fin K ↪ Fin n)
  (ιA : ∀ y, Gy y → Gy y)
  (ML MR : ∀ y : PLetter Lf.period, Blk → Fin B → Fin B → ∀ a b : J₀,
    Matrix (Rg.Idx (.letter y) a b) (Rg.Idx (.letter y) a b) ℂ)

open scoped Notation.PΦ SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.PL_q Notation.PRo Notation.PSig
  Notation.PPt SymPlGH.Evaluation.Ordinary.TypedRecord.Notation.PFam Notation.PK_2

variable (hexM : ∀ x, ActsT PRo x → ∀ (l l' : J₀) (c : Rg.Idx (.letter (PL x)) l l') (r q : Fin B),
    liveI _ l l' c = true → ∃ c', liveI _ l l' c' = true ∧ fam _ l l' c' = fam _ l l' c ∧
      blkX _ l l' c' = blkX _ l l' c ∧ multX _ l l' c' = multX _ l l' c ∧ rowI _ l l' c' = r ∧ colI _ l l' c' = q)
  (hinjA : ∀ (l l' : J₀) (i j : Rg.Idx (.letter (PL ((PRo).letter .even))) l l'), fam _ l l' i = fam _ l l' j →
    rowI _ l l' i = rowI _ l l' j → colI _ l l' i = colI _ l l' j → i = j)
  (hinjX : ∀ (b : Bool) (l l' : J₀) (i j : Rg.Idx (.letter (PL ((PRo).letter (.odd b)))) l l'),
    blkX _ l l' i = blkX _ l l' j → rowI _ l l' i = rowI _ l l' j → colI _ l l' i = colI _ l l' j →
    multX _ l l' i = multX _ l l' j → i = j)
  (hL : ∀ x, ActsT PRo x → ∀ (i : Blk) (r s : Fin B) (a b : J₀),
    gg.U (.letter (PL x)) a b * ML (PL x) i r s a b * (gg.U (.letter (PL x)) a b)ᴴ =
      Matrix.of fun c' c => if liveI _ a b c = true ∧ (blkX _ a b c).1 = i ∧ rowI _ a b c = s ∧
        liveI _ a b c' = true ∧ fam _ a b c' = fam _ a b c ∧ blkX _ a b c' = blkX _ a b c ∧
        multX _ a b c' = multX _ a b c ∧ colI _ a b c' = colI _ a b c ∧ rowI _ a b c' = r then 1 else 0)
  (hR : ∀ x, ActsT PRo x → ∀ (i : Blk) (r s : Fin B) (a b : J₀),
    gg.U (.letter (PL x)) a b * MR (PL x) i r s a b * (gg.U (.letter (PL x)) a b)ᴴ =
      Matrix.of fun c' c => if liveI _ a b c = true ∧ (blkX _ a b c).2 = i ∧ colI _ a b c = r ∧
        liveI _ a b c' = true ∧ fam _ a b c' = fam _ a b c ∧ blkX _ a b c' = blkX _ a b c ∧
        multX _ a b c' = multX _ a b c ∧ rowI _ a b c' = rowI _ a b c ∧ colI _ a b c' = s then 1 else 0)
  (hliveA : ∀ s : Fin (pdim PΦ PL ((PRo).letter .even)),
    liveT Pp gg (physLetterT T R) liveI ((PRo).letter .even) s = true)
  (hptXlive : ∀ b v s, InSupp (ptX ((PRo).letter (.odd b)) v) s →
    liveT Pp gg (physLetterT T R) liveI ((PRo).letter (.odd b)) s = true)

open scoped Notation.CutRowP_CutColP SymPlGH.Evaluation.Ordinary.TypedRecord.Notation.MFr_MTup

include hL in
/-- A nonzero entry of the left block unit of a block in the gauge sits between live coordinates of that left block. -/
theorem gauge_blkUnitL_entry (x : Fin (physTables T R).letters) (hx : ActsT PRo x) (β₁ : Blk) (a b : J₀)
    (c' c : Rg.Idx (.letter (PL x)) a b)
    (h : (gg.U (.letter (PL x)) a b * (∑ p, ML (PL x) β₁ p p a b) * (gg.U (.letter (PL x)) a b)ᴴ) c' c ≠ 0) :
    (liveI _ a b c' = true ∧ (blkX _ a b c').1 = β₁) ∧ (liveI _ a b c = true ∧ (blkX _ a b c).1 = β₁) := by
  rw [Matrix.mul_sum, Matrix.sum_mul, Matrix.sum_apply] at h
  obtain ⟨p, -, hp⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  rw [hL x hx β₁ p p a b, Matrix.of_apply] at hp
  by_cases hc : liveI _ a b c = true ∧ (blkX _ a b c).1 = β₁ ∧ rowI _ a b c = p ∧ liveI _ a b c' = true ∧
      fam _ a b c' = fam _ a b c ∧ blkX _ a b c' = blkX _ a b c ∧ multX _ a b c' = multX _ a b c ∧
      colI _ a b c' = colI _ a b c ∧ rowI _ a b c' = p
  · obtain ⟨h1, h2, -, h4, -, h6, -⟩ := hc
    exact ⟨⟨h4, by rw [h6]; exact h2⟩, ⟨h1, h2⟩⟩
  · rw [ite_eq_right hc] at hp
    exact absurd rfl hp

include hR in
/-- A nonzero entry of the right block unit of a block in the gauge sits between live coordinates of that right
block. -/
theorem gauge_blkUnitR_entry (x : Fin (physTables T R).letters) (hx : ActsT PRo x) (β₂ : Blk) (a b : J₀)
    (c' c : Rg.Idx (.letter (PL x)) a b)
    (h : (gg.U (.letter (PL x)) a b * (∑ q, MR (PL x) β₂ q q a b) * (gg.U (.letter (PL x)) a b)ᴴ) c' c ≠ 0) :
    (liveI _ a b c' = true ∧ (blkX _ a b c').2 = β₂) ∧ (liveI _ a b c = true ∧ (blkX _ a b c).2 = β₂) := by
  rw [Matrix.mul_sum, Matrix.sum_mul, Matrix.sum_apply] at h
  obtain ⟨p, -, hp⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  rw [hR x hx β₂ p p a b, Matrix.of_apply] at hp
  by_cases hc : liveI _ a b c = true ∧ (blkX _ a b c).2 = β₂ ∧ colI _ a b c = p ∧ liveI _ a b c' = true ∧
      fam _ a b c' = fam _ a b c ∧ blkX _ a b c' = blkX _ a b c ∧ multX _ a b c' = multX _ a b c ∧
      rowI _ a b c' = rowI _ a b c ∧ colI _ a b c' = p
  · obtain ⟨h1, h2, -, h4, -, h6, -⟩ := hc
    exact ⟨⟨h4, by rw [h6]; exact h2⟩, ⟨h1, h2⟩⟩
  · rw [ite_eq_right hc] at hp
    exact absurd rfl hp

/-- **A nonzero entry of the Kronecker operator of blocks of a letter on its word followed by the empty word sits at
coordinates with a property** when the nonzero entries of the blocks do. -/
theorem readerKron_listEndFib_prop (x : Fin (physTables T R).letters)
    (Dm : ∀ b c : J₀, Matrix ((PΦ).Idx (.letter (PL x)) b c) ((PΦ).Idx (.letter (PL x)) b c) ℂ)
    (Pt : Fin (pdim PΦ PL x) → Prop)
    (hD : ∀ b c i j, Dm b c i j ≠ 0 → Pt (totEquiv PΦ PL x ⟨(b, c), i⟩) ∧ Pt (totEquiv PΦ PL x ⟨(b, c), j⟩))
    (s s' : Fin (pdim PΦ PL x)) (h : readerKron PΦ PL x (fun b c => listEndFib PΦ b c (Dm b c)) s s' ≠ 0) :
    Pt s ∧ Pt s' := by
  obtain ⟨a, c, hs, hs', -⟩ := readerKron_ne_zero PΦ PL x _ s s' h
  obtain ⟨⟨⟨b, b'⟩, i⟩, rfl⟩ := (totEquiv PΦ PL x).surjective s
  obtain ⟨⟨⟨d, d'⟩, j⟩, rfl⟩ := (totEquiv PΦ PL x).surjective s'
  rw [coordLabels_totEquiv] at hs hs'
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj hs
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj hs'
  rw [readerKron_eq_entry PΦ PL x _ _ _ _ _ (coordLabels_totEquiv PΦ PL x _ _ i), kronAt_listEndFib,
    letterCol_mul_conj_apply] at h
  exact hD _ _ i j h

include hL hR in
/-- **A matrix of a typed `X` absorbed by the block units of a pair of blocks on both sides has its nonzero entries in
the
gauge between live coordinates of that pair.** -/
theorem gauge_absorb_blk (o : Bool) (β : Blk × Blk) (b c : J₀)
    (Q : Matrix (Rg.Idx (.letter (PL ((PRo).letter (.odd o)))) b c)
      (Rg.Idx (.letter (PL ((PRo).letter (.odd o)))) b c) ℂ)
    (hQ1 : (∑ p, ML (PL ((PRo).letter (.odd o))) β.1 p p b c) * Q = Q)
    (hQ2 : (∑ q, MR (PL ((PRo).letter (.odd o))) β.2 q q b c) * Q = Q)
    (hQ3 : Q * (∑ p, ML (PL ((PRo).letter (.odd o))) β.1 p p b c) = Q)
    (hQ4 : Q * (∑ q, MR (PL ((PRo).letter (.odd o))) β.2 q q b c) = Q)
    (i j : Rg.Idx (.letter (PL ((PRo).letter (.odd o)))) b c)
    (h : (gg.U (.letter (PL ((PRo).letter (.odd o)))) b c * Q *
      (gg.U (.letter (PL ((PRo).letter (.odd o)))) b c)ᴴ) i j ≠ 0) :
    (liveI _ b c i = true ∧ blkX _ b c i = β) ∧ (liveI _ b c j = true ∧ blkX _ b c j = β) := by
  have hx : ActsT PRo ((PRo).letter (.odd o)) := Or.inr ⟨o, rfl⟩
  set U := gg.U (.letter (PL ((PRo).letter (.odd o)))) b c with hU
  have hu := (gg.U_unitary (.letter (PL ((PRo).letter (.odd o)))) b c).1
  have eL : U * Q * Uᴴ = (U * (∑ p, ML (PL ((PRo).letter (.odd o))) β.1 p p b c) * Uᴴ) * (U * Q * Uᴴ) := by
    calc U * Q * Uᴴ = U * ((∑ p, ML (PL ((PRo).letter (.odd o))) β.1 p p b c) * Q) * Uᴴ := by rw [hQ1]
      _ = _ := by
        simp only [Matrix.mul_assoc]
        rw [← Matrix.mul_assoc Uᴴ U, hu, Matrix.one_mul]
  have eR : U * Q * Uᴴ = (U * (∑ q, MR (PL ((PRo).letter (.odd o))) β.2 q q b c) * Uᴴ) * (U * Q * Uᴴ) := by
    calc U * Q * Uᴴ = U * ((∑ q, MR (PL ((PRo).letter (.odd o))) β.2 q q b c) * Q) * Uᴴ := by rw [hQ2]
      _ = _ := by
        simp only [Matrix.mul_assoc]
        rw [← Matrix.mul_assoc Uᴴ U, hu, Matrix.one_mul]
  have eL' : U * Q * Uᴴ = (U * Q * Uᴴ) * (U * (∑ p, ML (PL ((PRo).letter (.odd o))) β.1 p p b c) * Uᴴ) := by
    calc U * Q * Uᴴ = U * (Q * (∑ p, ML (PL ((PRo).letter (.odd o))) β.1 p p b c)) * Uᴴ := by rw [hQ3]
      _ = _ := by
        simp only [Matrix.mul_assoc]
        rw [← Matrix.mul_assoc Uᴴ U, hu, Matrix.one_mul]
  have eR' : U * Q * Uᴴ = (U * Q * Uᴴ) * (U * (∑ q, MR (PL ((PRo).letter (.odd o))) β.2 q q b c) * Uᴴ) := by
    calc U * Q * Uᴴ = U * (Q * (∑ q, MR (PL ((PRo).letter (.odd o))) β.2 q q b c)) * Uᴴ := by rw [hQ4]
      _ = _ := by
        simp only [Matrix.mul_assoc]
        rw [← Matrix.mul_assoc Uᴴ U, hu, Matrix.one_mul]
  have rowL : ∃ k, (U * (∑ p, ML (PL ((PRo).letter (.odd o))) β.1 p p b c) * Uᴴ) i k ≠ 0 := by
    rw [eL, Matrix.mul_apply] at h
    obtain ⟨k, -, hk⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
    exact ⟨k, left_ne_zero_of_mul hk⟩
  have rowR : ∃ k, (U * (∑ q, MR (PL ((PRo).letter (.odd o))) β.2 q q b c) * Uᴴ) i k ≠ 0 := by
    rw [eR, Matrix.mul_apply] at h
    obtain ⟨k, -, hk⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
    exact ⟨k, left_ne_zero_of_mul hk⟩
  have colL : ∃ k, (U * (∑ p, ML (PL ((PRo).letter (.odd o))) β.1 p p b c) * Uᴴ) k j ≠ 0 := by
    rw [eL', Matrix.mul_apply] at h
    obtain ⟨k, -, hk⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
    exact ⟨k, right_ne_zero_of_mul hk⟩
  have colR : ∃ k, (U * (∑ q, MR (PL ((PRo).letter (.odd o))) β.2 q q b c) * Uᴴ) k j ≠ 0 := by
    rw [eR', Matrix.mul_apply] at h
    obtain ⟨k, -, hk⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
    exact ⟨k, right_ne_zero_of_mul hk⟩
  obtain ⟨k₁, h₁⟩ := rowL
  obtain ⟨k₂, h₂⟩ := rowR
  obtain ⟨k₃, h₃⟩ := colL
  obtain ⟨k₄, h₄⟩ := colR
  have a₁ := (gauge_blkUnitL_entry (hL := hL) (x := ((PRo).letter (.odd o))) (hx := hx) (h := h₁)).1
  have a₂ := (gauge_blkUnitR_entry (hR := hR) (x := ((PRo).letter (.odd o))) (hx := hx) (h := h₂)).1
  have a₃ := (gauge_blkUnitL_entry (hL := hL) (x := ((PRo).letter (.odd o))) (hx := hx) (h := h₃)).2
  have a₄ := (gauge_blkUnitR_entry (hR := hR) (x := ((PRo).letter (.odd o))) (hx := hx) (h := h₄)).2
  exact ⟨⟨a₁.1, Prod.ext a₁.2 a₂.2⟩, ⟨a₃.1, Prod.ext a₃.2 a₄.2⟩⟩

include hL hR in
/-- **The coordinates in the support of the projector of a tag of a typed `X` in the gauge are live with the block
pair of the tag**, when the components of its controlled projector at the tag are absorbed by the block units of the
pair on both sides (`hQ`). -/
theorem physPtX_blk (o : Bool) (v : Fin D) (β : Blk × Blk)
    (hQ : ∀ b c,
      (∑ p, ML (PL ((PRo).letter (.odd o))) β.1 p p b c) *
          codeCompOf C₀ ⟨RQℓ ((PRo).letter (.odd o)), (hRQℓ _).mem⟩ b c (e v) =
        codeCompOf C₀ ⟨RQℓ ((PRo).letter (.odd o)), (hRQℓ _).mem⟩ b c (e v) ∧
      (∑ q, MR (PL ((PRo).letter (.odd o))) β.2 q q b c) *
          codeCompOf C₀ ⟨RQℓ ((PRo).letter (.odd o)), (hRQℓ _).mem⟩ b c (e v) =
        codeCompOf C₀ ⟨RQℓ ((PRo).letter (.odd o)), (hRQℓ _).mem⟩ b c (e v) ∧
      codeCompOf C₀ ⟨RQℓ ((PRo).letter (.odd o)), (hRQℓ _).mem⟩ b c (e v) *
          (∑ p, ML (PL ((PRo).letter (.odd o))) β.1 p p b c) =
        codeCompOf C₀ ⟨RQℓ ((PRo).letter (.odd o)), (hRQℓ _).mem⟩ b c (e v) ∧
      codeCompOf C₀ ⟨RQℓ ((PRo).letter (.odd o)), (hRQℓ _).mem⟩ b c (e v) *
          (∑ q, MR (PL ((PRo).letter (.odd o))) β.2 q q b c) =
        codeCompOf C₀ ⟨RQℓ ((PRo).letter (.odd o)), (hRQℓ _).mem⟩ b c (e v))
    (s : Fin (pdim PΦ PL ((PRo).letter (.odd o))))
    (hs : InSupp (physPtX T R F Pp gg C₀ RQℓ hRQℓ e ((PRo).letter (.odd o)) v) s) :
    liveT Pp gg (physLetterT T R) liveI _ s = true ∧
      (coreT Pp gg (physLetterT T R) fam blkX multX _ s).2.2.1 = β := by
  have hx : ActsT PRo ((PRo).letter (.odd o)) := Or.inr ⟨o, rfl⟩
  set X := (PRo).letter (.odd o) with hXdef
  set Pt : Fin (pdim PΦ PL X) → Prop := fun t =>
    liveT Pp gg (physLetterT T R) liveI X t = true ∧ (coreT Pp gg (physLetterT T R) fam blkX multX X t).2.2.1 = β
    with hPt
  have hD : ∀ b c i j, codeCompOf (CodeFibre.gauge Pp gg C₀) ⟨RQℓ X, (hRQℓ X).mem⟩ b c (e v) i j ≠ 0 →
      Pt (totEquiv PΦ PL X ⟨(b, c), i⟩) ∧ Pt (totEquiv PΦ PL X ⟨(b, c), j⟩) := by
    intro b c i j h
    rw [codeCompOf_gauge] at h
    obtain ⟨hQ1, hQ2, hQ3, hQ4⟩ := hQ b c
    obtain ⟨a₁, a₃⟩ := gauge_absorb_blk (hL := hL) (hR := hR) (o := o) (β := β) (hQ1 := hQ1) (hQ2 := hQ2)
      (hQ3 := hQ3) (hQ4 := hQ4) (h := h)
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
    · rw [liveT_totEquiv]
      exact a₁.1
    · rw [coreT_totEquiv]
      exact a₁.2
    · rw [liveT_totEquiv]
      exact a₃.1
    · rw [coreT_totEquiv]
      exact a₃.2
  rw [physPtX_eq T R F Pp gg C₀ RQℓ hRQℓ e _ (isSortT_odd PRo o) v] at hs
  obtain ⟨s', hs'⟩ := hs
  rcases hs' with h | h
  · exact (readerKron_listEndFib_prop (Pt := Pt) (hD := hD) (h := h)).1
  · exact (readerKron_listEndFib_prop (Pt := Pt) (hD := hD) (h := h)).2

include hL hR in
/-- **At every tag the coordinates of a typed `X` in the support of its projector in the gauge are live with the block
pair of the tag** (Section 17: the two fixed block labels select the implementers), when the components of its
controlled projector lie under the block units of the pair (`hblk`) and commute with the units (`hQL`, `hQR`), the
units multiplying as matrix units (`hmulL`, `hmulR`, `hcomm`). -/
theorem cfgBlk_of_tags [Fintype Blk] (blkXv : Bool → Fin D → Blk × Blk)
    (hmulL : ∀ (o : Bool) (b c : J₀) i p q i' p' q', ML (PL ((PRo).letter (.odd o))) i p q b c *
      ML (PL ((PRo).letter (.odd o))) i' p' q' b c =
        if i = i' ∧ q = p' then ML (PL ((PRo).letter (.odd o))) i p q' b c else 0)
    (hmulR : ∀ (o : Bool) (b c : J₀) i p q i' p' q', MR (PL ((PRo).letter (.odd o))) i p q b c *
      MR (PL ((PRo).letter (.odd o))) i' p' q' b c =
        if i = i' ∧ q' = p then MR (PL ((PRo).letter (.odd o))) i p' q b c else 0)
    (hcomm : ∀ (o : Bool) (b c : J₀) i p q i' p' q', ML (PL ((PRo).letter (.odd o))) i p q b c *
      MR (PL ((PRo).letter (.odd o))) i' p' q' b c =
        MR (PL ((PRo).letter (.odd o))) i' p' q' b c * ML (PL ((PRo).letter (.odd o))) i p q b c)
    (hblk : ∀ (o : Bool) (v : Fin D) (b c : J₀),
      codeCompOf C₀ ⟨RQℓ ((PRo).letter (.odd o)), (hRQℓ _).mem⟩ b c (e v) =
        (∑ p, ML (PL ((PRo).letter (.odd o))) (blkXv o v).1 p p b c) *
          (∑ q, MR (PL ((PRo).letter (.odd o))) (blkXv o v).2 q q b c) *
            codeCompOf C₀ ⟨RQℓ ((PRo).letter (.odd o)), (hRQℓ _).mem⟩ b c (e v))
    (hQL : ∀ (o : Bool) (v : Fin D) (i : Blk) (r s : Fin B) (b c : J₀),
      ML (PL ((PRo).letter (.odd o))) i r s b c * codeCompOf C₀ ⟨RQℓ ((PRo).letter (.odd o)), (hRQℓ _).mem⟩ b c (e v) =
        codeCompOf C₀ ⟨RQℓ ((PRo).letter (.odd o)), (hRQℓ _).mem⟩ b c (e v) * ML (PL ((PRo).letter (.odd o))) i r s b c)
    (hQR : ∀ (o : Bool) (v : Fin D) (i : Blk) (r s : Fin B) (b c : J₀),
      MR (PL ((PRo).letter (.odd o))) i r s b c * codeCompOf C₀ ⟨RQℓ ((PRo).letter (.odd o)), (hRQℓ _).mem⟩ b c (e v) =
        codeCompOf C₀ ⟨RQℓ ((PRo).letter (.odd o)), (hRQℓ _).mem⟩ b c (e v) * MR (PL ((PRo).letter (.odd o))) i r s b c)
    (o : Bool) (v : Fin D) (s : Fin (pdim PΦ PL ((PRo).letter (.odd o))))
    (hs : InSupp (physPtX T R F Pp gg C₀ RQℓ hRQℓ e ((PRo).letter (.odd o)) v) s) :
    liveT Pp gg (physLetterT T R) liveI _ s = true ∧
      (coreT Pp gg (physLetterT T R) fam blkX multX _ s).2.2.1 = blkXv o v :=
  physPtX_blk (hL := hL) (hR := hR) (hs := hs) (hQ := fun b c =>
    codeComp_absorb_of_blk (fun i p q => ML _ i p q b c) (fun i p q => MR _ i p q b c) _ (blkXv o v)
      (hmulL o b c) (hmulR o b c) (hcomm o b c) (hblk o v b c) (fun i p q => hQL o v i p q b c)
      (fun i p q => hQR o v i p q b c))

end PhysCondsM

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord
