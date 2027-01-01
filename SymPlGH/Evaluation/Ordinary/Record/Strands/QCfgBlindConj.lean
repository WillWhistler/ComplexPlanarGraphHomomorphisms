module

public import SymPlGH.Evaluation.Ordinary.Record.Strands.QCfgBlindLaws
public import SymPlGH.Evaluation.Ordinary.Record.Strands.QImplKeysLive
public import SymPlGH.Evaluation.Ordinary.Record.Strands.ImplKeyedCore
public import SymPlGH.Evaluation.Ordinary.Record.Strands.Notation

@[expose] public section

attribute [local simp] Function.swap

/-!
# The laws of the sector-blind matrix parts of a configured family of type Q through implementers

See Lemma 17.27.

The images of the units of the slots at the cut under an implementer (`conjOps`) keep the labels, commute with the
projectors of the tags as the units do, split on the live coordinates with the identity on the bits and keep the
sectors of the tuples (`labels_conjQ`, `conjQ_comm`, `posSplit_conjQ`, `keys_conjQ`); read through the letter columns
they are the units of the gauge under the implementer, of the row slots (`colBlocks_conjRow`) and, through the
transposed implementer, of the column slots (`colBlocks_conjCol`). So when the family carries the units of the gauge
through an implementer, its sector-blind matrix part carries the units of the slots of the matrix parts through the
implementer (`cfgBlind_conj`, `cfgBlind_conj_in`, and in the form of the slots of the words `cfgBlind_conj_ws`,
`cfgBlind_conj_in_ws`).
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

namespace Ribbon

open SymPlGH.Decision.Spaces Word SymPlGH.Evaluation.Ordinary SymPlGH.Evaluation.Odd.Record Strand LabelProp CodeLegs
open Matrix
open scoped Matrix BigOperators Kronecker

attribute [local instance] LabelledSuperFibre.idxFintype LabelledSuperFibre.idxDecEq

variable {N : ℕ} [NeZero N] {W : Type} {Lp : PlanarCounting.Statement.ExactFieldPresentation}
  {T : TypedRecordTables Lp} {ρ : CompiledRoles T N W}
  {ι : Type} {F : Alphabet (Option ι)} {J₀ : Type} [Fintype J₀] [DecidableEq J₀]
  {line neutral evenSort : Option ι → Prop} {reader : ∀ W : Word (Option ι), Set (Mat F.dim W W)}
  {R : RegularFibre F J₀} {P : PlainPalette R line neutral evenSort reader} {σ' : Fin T.letters → ι}
  {LB : LetterBends ρ F σ'} {Blk : Type} [Fintype Blk] [DecidableEq Blk] [Nonempty Blk] {B : ℕ} [NeZero B]
  {ML MR : ∀ y : Option ι, Blk → Fin B → Fin B → ∀ l m : J₀, Matrix (R.Idx (.letter y) l m) (R.Idx (.letter y) l m) ℂ}
  {G' : Type} [Fintype G'] [DecidableEq G']
  {TA : G' → ∀ l m : J₀, Matrix (R.Idx (.letter (someL σ' (ρ.letter .even))) l m)
    (R.Idx (.letter (someL σ' (ρ.letter .even))) l m) ℂ}
  {ιg : G' → G'} {blkOf : G' → Blk × Blk} {K : ℕ}
  {PX : ∀ (b : Bool) (l m : J₀), Matrix (R.Idx (.letter (letterX ρ σ' b)) l m)
    (R.Idx (.letter (letterX ρ σ' b)) l m) ℂ}

open scoped Notation.LA_strands

variable {V : ∀ (y : Option ι) (l m : J₀), Matrix (R.Idx (.letter y) l m) (R.Idx (.letter y) l m) ℂ}
  {famA : ∀ l m : J₀, R.Idx (.letter LA) l m → G'} {multA : ∀ l m : J₀, R.Idx (.letter LA) l m → Fin 2}
  {rowA colA : ∀ l m : J₀, R.Idx (.letter LA) l m → Fin B}
  {blkX : ∀ (b : Bool) (l m : J₀), R.Idx (.letter (letterX ρ σ' b)) l m → Blk × Blk}
  {rowX colX : ∀ (b : Bool) (l m : J₀), R.Idx (.letter (letterX ρ σ' b)) l m → Fin B}
  {multX : ∀ (b : Bool) (l m : J₀), R.Idx (.letter (letterX ρ σ' b)) l m → Fin K}
  {liveX : ∀ (b : Bool) (l m : J₀), R.Idx (.letter (letterX ρ σ' b)) l m → Bool}
  {πX : ∀ l m : J₀, R.Idx (.letter (letterX ρ σ' true)) l m ≃ R.Idx (.letter (letterX ρ σ' false)) m l}
  {lA GrA : ∀ l m : J₀, Matrix (R.Idx (.letter LA) l m) (R.Idx (.letter LA) l m) ℂ}
  {lX rX GrX : ∀ (b : Bool) (l m : J₀), Matrix (R.Idx (.letter (letterX ρ σ' b)) l m)
    (R.Idx (.letter (letterX ρ σ' b)) l m) ℂ} {Mq : QMultCoords K}

open scoped Notation.FamQ Notation.RowQ Notation.ColQ Notation.BlkQ Notation.MultQ Notation.LiveQ Notation.GQ
  Notation.GG_2_strands Notation.PΦ_strands Notation.CRow Notation.CCol SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.QC
  Notation.CoreQ Notation.BitK_BitY Notation.K₀ Notation.LK

namespace CutGaugeQ

open Classical
section Blind

variable (hQ : GQ) (hσ : Function.Injective σ') (hlA2 : ∀ l m, lA l m * lA l m = 1)
  (hlX2 : ∀ b l m, lX b l m * lX b l m = PX b l m)
include hQ
variable (roleOf : Fin T.signature.coupons → CompiledRole N W)
  (Pr Pg : ∀ x : Fin T.letters, ℕ → Matrix (Fin (pdim PΦ (someL σ') x)) (Fin (pdim PΦ (someL σ') x)) ℂ)
  (hPl : ∀ x t s s', Pr x t s s' ≠ 0 → coordLabels PΦ (someL σ') x s = coordLabels PΦ (someL σ') x s')
  (hPgl : ∀ x t s s', Pg x t s s' ≠ 0 → coordLabels PΦ (someL σ') x s = coordLabels PΦ (someL σ') x s')
  (hcP : ∀ b i r s x t, letterOps (ActsT ρ) (hQ.cutSlotQ hσ b) i r s x * Pr x t =
    Pr x t * letterOps (ActsT ρ) (hQ.cutSlotQ hσ b) i r s x)
  (hcPg : ∀ b i r s x t, letterOps (ActsT ρ) (hQ.cutSlotQ hσ b) i r s x * Pg x t =
    Pg x t * letterOps (ActsT ρ) (hQ.cutSlotQ hσ b) i r s x)
  (Ψ : ∀ a : RefAtom (withReaders T.signature), ∀ b c : J₀,
    Matrix ((PΦ).Idx (ofList (someL σ') ((withReaders T.signature).output a.1)) b c)
      ((PΦ).Idx (ofList (someL σ') ((withReaders T.signature).input a.1)) b c) ℂ)
  (sec : ∀ x, Fin ((hQ.qCoords hlA2 hlX2 hσ).dim₀ x) → Fin 2)
  (hsec : ∀ b x h m r, sec x ((hQ.slotQ hσ hlA2 hlX2 b x h).set m r) = sec x m)
  (Bt : ∀ a : RefAtom (withReaders T.signature), J₀ → J₀ → Fin 2 →
    Matrix (WordIdx (hQ.qCoords hlA2 hlX2 hσ).μx ((withReaders T.signature).output a.1))
      (WordIdx (hQ.qCoords hlA2 hlX2 hσ).μx ((withReaders T.signature).input a.1)) ℂ)
  (hub : ∀ a : RefAtom (withReaders T.signature), Fin ((withReaders T.signature).output a.1).length ⊕
    Fin ((withReaders T.signature).input a.1).length)

open scoped Notation.CF_WO_etc Notation.BM_US


/-- **The images of the units of the slots at the cut under an implementer keep the labels.** -/
theorem labels_conjQ (bo : Bool) (J : UnitImpl Blk B) (i : Blk) (p q : Fin B) (x : Fin T.letters)
    (t t' : Fin (pdim PΦ (someL σ') x)) (hne : conjOps (ActsT ρ) (hQ.cutSlotQ hσ bo) J i p q x t t' ≠ 0) :
    coordLabels PΦ (someL σ') x t = coordLabels PΦ (someL σ') x t' := by
  unfold conjOps at hne
  rw [Matrix.sum_apply] at hne
  obtain ⟨rs, -, hrs⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
  rw [Matrix.smul_apply, smul_eq_mul] at hrs
  exact hQ.labels_cutSlotQ hσ bo _ _ _ x t t' (right_ne_zero_of_mul hrs)

/-- **The images of the units of the slots under an implementer commute with operators commuting with the units.** -/
theorem conjQ_comm (bo : Bool) (J : UnitImpl Blk B) (i : Blk) (p q : Fin B)
    (Pm : ∀ x : Fin T.letters, ℕ → Matrix (Fin (pdim PΦ (someL σ') x)) (Fin (pdim PΦ (someL σ') x)) ℂ)
    (hc : ∀ i r s x t, letterOps (ActsT ρ) (hQ.cutSlotQ hσ bo) i r s x * Pm x t =
      Pm x t * letterOps (ActsT ρ) (hQ.cutSlotQ hσ bo) i r s x) (x : Fin T.letters) (t : ℕ) :
    conjOps (ActsT ρ) (hQ.cutSlotQ hσ bo) J i p q x * Pm x t =
      Pm x t * conjOps (ActsT ρ) (hQ.cutSlotQ hσ bo) J i p q x := by
  unfold conjOps
  simp only [Matrix.sum_mul, Matrix.mul_sum, Matrix.smul_mul, Matrix.mul_smul, hc]

/-- **Combinations of operators splitting with the identity on the bits split.** -/
theorem letterSplit_sum (x : Fin T.letters) {κ : Type} [Fintype κ] (c : κ → ℂ)
    (Pk : κ → Matrix (Fin ((K₀).dim x)) (Fin ((K₀).dim x)) ℂ)
    (P₀k : κ → Matrix (Fin ((QC).dim₀ x)) (Fin ((QC).dim₀ x)) ℂ)
    (h : ∀ k, LetterSplit K₀ LK (QC) x (Pk k) (P₀k k) 1) :
    LetterSplit K₀ LK (QC) x (∑ k, c k • Pk k) (∑ k, c k • P₀k k) 1 := by
  refine ⟨fun s s' => ?_, fun o s hne => ?_, fun s o hne => ?_⟩
  · simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, (h _).1 s s', Finset.sum_mul, mul_assoc]
  · rw [Matrix.sum_apply] at hne
    obtain ⟨k, -, hk⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
    rw [Matrix.smul_apply, smul_eq_mul] at hk
    exact (h k).2.1 o s (right_ne_zero_of_mul hk)
  · rw [Matrix.sum_apply] at hne
    obtain ⟨k, -, hk⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
    rw [Matrix.smul_apply, smul_eq_mul] at hk
    exact (h k).2.2 s o (right_ne_zero_of_mul hk)

/-- **The images of the units of the slots under an implementer split with the identity on the bits.** -/
theorem posSplit_conjQ (bo : Bool) (m : ℕ) (J : UnitImpl Blk B) (i : Blk) (p q : Fin B) :
    PosSplit (K := K₀) (live := LK) (C := QC) (PosFam.single m (conjOps (ActsT ρ) (hQ.cutSlotQ hσ bo) J i p q))
      (PosFam.single m (conjOps (ActsT ρ) (hQ.slotQ hσ hlA2 hlX2 bo) J i p q)) (PosFam.single m 1) :=
  posSplit_single m fun x => by
    unfold conjOps
    refine letterSplit_sum (hQ := hQ) (hσ := hσ) (hlA2 := hlA2) (hlX2 := hlX2) x _ _ _ fun rs => ?_
    have e := hQ.posSplit_slotQ hσ hlA2 hlX2 bo m (J.blk i) rs.1 rs.2 m x
    simp only [PosFam.single, ↓reduceIte] at e
    exact e

include hsec in
/-- **The images of the units of the slots of the matrix parts under an implementer keep the sectors.** -/
theorem keys_conjQ (bo : Bool) (m : ℕ) (J : UnitImpl Blk B) (i : Blk) (p q : Fin B) :
    ∀ k x t t', PosFam.single m (conjOps (ActsT ρ) (hQ.slotQ hσ hlA2 hlX2 bo) J i p q) k x t t' ≠ 0 →
      sec x t = sec x t' := by
  intro k x t t' hne
  unfold PosFam.single at hne
  split_ifs at hne with hk
  · unfold conjOps at hne
    rw [Matrix.sum_apply] at hne
    obtain ⟨rs, -, hrs⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
    rw [Matrix.smul_apply, smul_eq_mul] at hrs
    refine keys_letterOps (ActsT ρ) (hQ.slotQ hσ hlA2 hlX2 bo) sec (hsec bo) m (J.blk i) rs.1 rs.2 m x t t' ?_
    simp only [PosFam.single, ↓reduceIte]
    exact right_ne_zero_of_mul hrs
  · have e : t = t' := by
      by_contra hn
      exact hne (Matrix.one_apply_ne hn)
    rw [e]

/-- **The images of the units of the row slots under an implementer, read through the letter columns**, are the units
of the gauge under the implementer. -/
theorem colBlocks_conjRow (J : UnitImpl Blk B) (i : Blk) (p q : Fin B) (x : Fin T.letters) (h : ActsT ρ x) :
    colBlocks PΦ (someL σ') (conjOps (ActsT ρ) (hQ.cutSlotQ hσ false) J i p q) x =
      gUnits GG σ' (unitConjF J ML) i p q x := by
  funext a b
  have e : ∀ rs : Fin B × Fin B, colBlocks PΦ (someL σ')
      (letterOps (ActsT ρ) (hQ.cutSlotQ hσ false) (J.blk i) rs.1 rs.2) x a b =
        gUnits GG σ' ML (J.blk i) rs.1 rs.2 x a b := fun rs =>
    congrFun (congrFun (colBlocks_cutRow_eq ρ P GG σ' FamQ RowQ ColQ BlkQ MultQ LiveQ ML (hQ.hex_q hσ) hQ.hinj_aq
      (hQ.hinj_xq hσ) (hQ.h_lq hσ) (J.blk i) rs.1 rs.2 x h) a) b
  simp only [colBlocks] at e ⊢
  simp only [conjOps, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul, e]
  simp only [gUnits, unitConjF, UnitImpl.conj, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul]
  rw [← Finset.univ_product_univ, Finset.sum_product]

/-- **The images of the units of the column slots under the transposed implementer, read through the letter
columns**, are the units of the gauge under the implementer. -/
theorem colBlocks_conjCol (J : UnitImpl Blk B) (i : Blk) (p q : Fin B) (x : Fin T.letters) (h : ActsT ρ x) :
    colBlocks PΦ (someL σ') (conjOps (ActsT ρ) (hQ.cutSlotQ hσ true) J.tr i q p) x =
      gUnits GG σ' (unitConjF J MR) i p q x := by
  funext a b
  have e : ∀ (j : Blk) (rs : Fin B × Fin B), colBlocks PΦ (someL σ')
      (letterOps (ActsT ρ) (hQ.cutSlotQ hσ true) j rs.1 rs.2) x a b = gUnits GG σ' MR j rs.2 rs.1 x a b := fun j rs =>
    congrFun (congrFun (colBlocks_cutCol_eq ρ P GG σ' FamQ RowQ ColQ BlkQ MultQ LiveQ MR (hQ.hex_q hσ) hQ.hinj_aq
      (hQ.hinj_xq hσ) (hQ.h_rq hσ) j rs.1 rs.2 x h) a) b
  have hc : gUnits GG σ' (unitConjF J MR) i p q x a b =
      J.tr.conj (fun j r s => gUnits GG σ' MR j s r x a b) i q p := by
    rw [← UnitImpl.conj_swap]
    simp only [gUnits, unitConjF, UnitImpl.conj, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul]
  rw [hc]
  simp only [colBlocks] at e ⊢
  simp only [conjOps, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul, e]
  unfold UnitImpl.conj
  rw [← Finset.univ_product_univ, Finset.sum_product]

include hPl hPgl hcP hcPg hsec in
/-- **The sector-blind matrix part of a configured family of type Q carries the units of the slots of the matrix
parts through an implementer** when its family carries the units of the gauge through it (the images of the units of a
slot of its output against the units of a slot of its input). -/
theorem cfgBlind_conj (bo bi : Bool) (J : UnitImpl Blk B) (a : RefAtom (withReaders T.signature)) (b c : J₀)
    (m m' : ℕ) (hm : m < (WO).length) (hm' : m' < (WI).length) (_ho : ActsT ρ (WO)[m]) (hi : ActsT ρ (WI)[m'])
    (i i' : Blk) (p q p' q' : Fin B)
    (hF : shapeAt PΦ (someL σ') (colBlocks PΦ (someL σ') (conjOps (ActsT ρ) (hQ.cutSlotQ hσ bo) J i p q)) (WO) m b c *
        Ψ a b c =
      Ψ a b c * shapeAt PΦ (someL σ') (unitQ (ML := ML) (MR := MR) GG bi i' p' q') (WI) m' b c) :
    posOp (WO) (PosFam.single m (conjOps (ActsT ρ) (hQ.slotQ hσ hlA2 hlX2 bo) J i p q)) * (BM) a b c =
      (BM) a b c * (US (WI) m' bi i' p' q') := by
  have hK := cfg_comm ρ roleOf Pr Pg Ψ hPl hPgl a b c (conjOps (ActsT ρ) (hQ.cutSlotQ hσ bo) J i p q)
    (letterOps (ActsT ρ) (hQ.cutSlotQ hσ bi) i' p' q') (hQ.labels_conjQ hσ bo J i p q)
    (hQ.labels_cutSlotQ hσ bi i' p' q')
    (letterComm_outProj ρ roleOf PΦ (someL σ') Pr Pg _ (hQ.conjQ_comm hσ bo J i p q Pr (hcP bo))
      (hQ.conjQ_comm hσ bo J i p q Pg (hcPg bo)) a)
    (letterComm_inProj roleOf PΦ (someL σ') Pr Pg _ (hcP bi i' p' q') (hcPg bi i' p' q') a) m m'
    (by rw [hQ.shapeAt_cutSlotQ hσ bi i' p' q' _ m' hm' hi]; exact hF)
  have e := krW_comm_of_posOp (K := K₀) (live := LK) (C := QC)
    (kronFam PΦ (someL σ') (inp := fun a : RefAtom (withReaders T.signature) => (withReaders T.signature).input a.1)
      (out := fun a : RefAtom (withReaders T.signature) => (withReaders T.signature).output a.1)
      (cfgFamily ρ roleOf PΦ (someL σ') Pr Pg Ψ)) a b c
    (hQ.posSplit_conjQ hσ hlA2 hlX2 bo m J i p q) (hQ.posSplit_slotQ hσ hlA2 hlX2 bi m' i' p' q') hK
  rw [posOp_single_id, posOp_single_id] at e
  have hL := hubSec_keep_out (QC) sec hub a b c _
    (keysW_of_posOp sec _ (hQ.keys_conjQ hσ hlA2 hlX2 sec hsec bo m J i p q) (WO))
  have hR := hubSec_keep_in (QC) sec hub a b c _ (hQ.keysW_sec_slotQ hσ hlA2 hlX2 sec hsec bi m' i' p' q' (WI))
  exact blindM_comm Bt (hubSec (QC) sec hub) a b c _ _ e hL hR

include hPl hPgl hcP hcPg hsec in
/-- **The sector-blind matrix part of a configured family of type Q carries the units of a slot of its input through
an implementer as the units of another**, when its family does so with the units of the gauge. -/
theorem cfgBlind_conj_in (b₁ b₂ : Bool) (J : UnitImpl Blk B) (a : RefAtom (withReaders T.signature)) (b c : J₀)
    (m₁ m₂ : ℕ) (hm₁ : m₁ < (WI).length) (hm₂ : m₂ < (WI).length) (_h₁ : ActsT ρ (WI)[m₁]) (h₂ : ActsT ρ (WI)[m₂])
    (i i' : Blk) (p q p' q' : Fin B)
    (hF : Ψ a b c * shapeAt PΦ (someL σ') (colBlocks PΦ (someL σ') (conjOps (ActsT ρ) (hQ.cutSlotQ hσ b₁) J i p q))
        (WI) m₁ b c =
      Ψ a b c * shapeAt PΦ (someL σ') (unitQ (ML := ML) (MR := MR) GG b₂ i' p' q') (WI) m₂ b c) :
    (BM) a b c * posOp (WI) (PosFam.single m₁ (conjOps (ActsT ρ) (hQ.slotQ hσ hlA2 hlX2 b₁) J i p q)) =
      (BM) a b c * (US (WI) m₂ b₂ i' p' q') := by
  have hK := cfg_in ρ roleOf Pr Pg Ψ hPl hPgl a b c (conjOps (ActsT ρ) (hQ.cutSlotQ hσ b₁) J i p q)
    (letterOps (ActsT ρ) (hQ.cutSlotQ hσ b₂) i' p' q') (hQ.labels_conjQ hσ b₁ J i p q)
    (hQ.labels_cutSlotQ hσ b₂ i' p' q')
    (letterComm_inProj roleOf PΦ (someL σ') Pr Pg _ (hQ.conjQ_comm hσ b₁ J i p q Pr (hcP b₁))
      (hQ.conjQ_comm hσ b₁ J i p q Pg (hcPg b₁)) a)
    (letterComm_inProj roleOf PΦ (someL σ') Pr Pg _ (hcP b₂ i' p' q') (hcPg b₂ i' p' q') a) m₁ m₂
    (by rw [hQ.shapeAt_cutSlotQ hσ b₂ i' p' q' _ m₂ hm₂ h₂]; exact hF)
  have e := krW_in_of_posOp (K := K₀) (live := LK) (C := QC)
    (kronFam PΦ (someL σ') (inp := fun a : RefAtom (withReaders T.signature) => (withReaders T.signature).input a.1)
      (out := fun a : RefAtom (withReaders T.signature) => (withReaders T.signature).output a.1)
      (cfgFamily ρ roleOf PΦ (someL σ') Pr Pg Ψ)) a b c
    (hQ.posSplit_conjQ hσ hlA2 hlX2 b₁ m₁ J i p q) (hQ.posSplit_slotQ hσ hlA2 hlX2 b₂ m₂ i' p' q') hK
  rw [posOp_single_id, posOp_single_id] at e
  have hR₁ := hubSec_keep_in (QC) sec hub a b c _
    (keysW_of_posOp sec _ (hQ.keys_conjQ hσ hlA2 hlX2 sec hsec b₁ m₁ J i p q) (WI))
  have hR₂ := hubSec_keep_in (QC) sec hub a b c _ (hQ.keysW_sec_slotQ hσ hlA2 hlX2 sec hsec b₂ m₂ i' p' q' (WI))
  exact blindPart_in_eq (QC).sp _ _ _ _ _ e hR₁ hR₂

include hPl hPgl hcP hcPg hsec in
/-- **`cfgBlind_conj` in the form of the slots of the words** (the hypotheses `hW`, `hV` of the keyed matrix parts of
the gates through implementers). -/
theorem cfgBlind_conj_ws (bo bi : Bool) (J : UnitImpl Blk B) (a : RefAtom (withReaders T.signature)) (b c : J₀)
    (m m' : ℕ) (hm : m < (WO).length) (hm' : m' < (WI).length) (ho : ActsT ρ (WO)[m]) (hi : ActsT ρ (WI)[m'])
    (i i' : Blk) (p q p' q' : Fin B)
    (hF : shapeAt PΦ (someL σ') (colBlocks PΦ (someL σ') (conjOps (ActsT ρ) (hQ.cutSlotQ hσ bo) J i p q)) (WO) m b c *
        Ψ a b c =
      Ψ a b c * shapeAt PΦ (someL σ') (unitQ (ML := ML) (MR := MR) GG bi i' p' q') (WI) m' b c) :
    J.conj (fun j r s => (wordShift (ActsT ρ) (hQ.slotQ hσ hlA2 hlX2 bo) (WO) m hm ho).op j r s) i p q * (BM) a b c =
      (BM) a b c * (wordShift (ActsT ρ) (hQ.slotQ hσ hlA2 hlX2 bi) (WI) m' hm' hi).op i' p' q' := by
  rw [conj_wordShift_op, ← posOp_single_op]
  exact hQ.cfgBlind_conj hσ hlA2 hlX2 roleOf Pr Pg hPl hPgl hcP hcPg Ψ sec hsec Bt hub bo bi J a b c m m' hm hm' ho hi
    i i' p q p' q' hF

include hPl hPgl hcP hcPg hsec in
/-- **`cfgBlind_conj_in` in the form of the slots of the words** (the hypothesis `hW` of the keyed matrix part of an
odd leaf through its implementer). -/
theorem cfgBlind_conj_in_ws (b₁ b₂ : Bool) (J : UnitImpl Blk B) (a : RefAtom (withReaders T.signature)) (b c : J₀)
    (m₁ m₂ : ℕ) (hm₁ : m₁ < (WI).length) (hm₂ : m₂ < (WI).length) (h₁ : ActsT ρ (WI)[m₁]) (h₂ : ActsT ρ (WI)[m₂])
    (i i' : Blk) (p q p' q' : Fin B)
    (hF : Ψ a b c * shapeAt PΦ (someL σ') (colBlocks PΦ (someL σ') (conjOps (ActsT ρ) (hQ.cutSlotQ hσ b₁) J i p q))
        (WI) m₁ b c =
      Ψ a b c * shapeAt PΦ (someL σ') (unitQ (ML := ML) (MR := MR) GG b₂ i' p' q') (WI) m₂ b c) :
    (BM) a b c * J.conj (fun j r s => (wordShift (ActsT ρ) (hQ.slotQ hσ hlA2 hlX2 b₁) (WI) m₁ hm₁ h₁).op j r s) i p q =
      (BM) a b c * (wordShift (ActsT ρ) (hQ.slotQ hσ hlA2 hlX2 b₂) (WI) m₂ hm₂ h₂).op i' p' q' := by
  rw [conj_wordShift_op, ← posOp_single_op]
  exact hQ.cfgBlind_conj_in hσ hlA2 hlX2 roleOf Pr Pg hPl hPgl hcP hcPg Ψ sec hsec Bt hub b₁ b₂ J a b c m₁ m₂ hm₁
    hm₂ h₁ h₂ i i' p q p' q' hF

end Blind

end CutGaugeQ

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord
