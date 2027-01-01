module

public import SymPlGH.Evaluation.Ordinary.Record.PhysMatrixUnitConds
public import SymPlGH.Evaluation.Ordinary.Record.Q.QPhysReaderGens
public import SymPlGH.Evaluation.Ordinary.Record.Cut.Notation

/-!
# The supports and units of the physical readers of the sort letters

See Lemma 17.27.

When the reader projectors of the physical family are given projectors of the tags (`hPj`) and the components of the
controlled projectors of a sort letter absorb its reader components on both sides (`hkeepL`, `hkeepR`), the Kronecker
operators of the families of its readers are supported on the projectors of the tags (`physReader_supp`: the
hypothesis `hRdS` of the readers at the cut). The families of the readers read only their tags (`physFam_reader_tag`,
the hypothesis `hFr`), and they carry the units of a letter of the gauge when the reader components commute with the
units of the letter (`physReader_shapeAt_comm`: the hypotheses `hF`, `hFR`, `hFC`).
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
open scoped Matrix Kronecker BigOperators

namespace Ribbon

section QReaderLaws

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
  (encE : J₀ × Fin B ↪ Fin n) (encX : J₀ × J₀ × (Blk × Blk) × Fin K ↪ Fin n)
  (ιA : ∀ y, Gy y → Gy y)
  (ML MR : ∀ y : PLetter Lf.period, Blk → Fin B → Fin B → ∀ a b : J₀,
    Matrix (Rg.Idx (.letter y) a b) (Rg.Idx (.letter y) a b) ℂ)

open scoped Notation.PΦ SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.PL_q Notation.PRo Notation.PSig

set_option hygiene false in
local notation "CQℓ" x:max v:max b:max c:max =>
  codeCompOf (CodeFibre.gauge Pp gg C₀) ⟨RQℓ x, (hRQℓ x).mem⟩ b c (e v)

/-- **The Kronecker operators of the families of the readers of a sort letter are supported on the projectors of the
tags** when the reader projectors are the projectors `Pt` (`hPj`) and the components of the controlled projectors of
the letter absorb its reader components on both sides (`hkeepL`, `hkeepR`). -/
theorem physReader_supp (x : Fin (physTables T R).letters) (hx : IsSortT PRo x)
    (Pt : ∀ x : Fin (physTables T R).letters, Fin D → Matrix (Fin (pdim PΦ PL x)) (Fin (pdim PΦ PL x)) ℂ)
    (hPj : ∀ {k : ℕ} (z : Fin k → Fin D),
      physPj T R F PΦ (CodeFibre.gauge Pp gg C₀) RQℓ hRQℓ e z = ptAt PΦ PL Pt (List.ofFn z))
    (hkeepL : ∀ (v : Fin D) (b c : J₀), CQℓ x v b c * rdF x v b c = rdF x v b c)
    (hkeepR : ∀ (v : Fin D) (b c : J₀), rdF x v b c * CQℓ x v b c = rdF x v b c)
    (z : List (Fin D)) (t₀ : ℕ) (s s' : Fin (pdim PΦ PL x))
    (h : readerKron PΦ PL x (readerFam PΦ PL (physFam T R F gR hgR PΦ rdF z) x t₀) s s' ≠ 0) :
    InSupp (Pt x (z.getD t₀ 0)) s ∧ InSupp (Pt x (z.getD t₀ 0)) s' := by
  have hP : Pt x (z.getD t₀ 0) =
      readerKron PΦ PL x (fun b c => listEndFib PΦ b c (CQℓ x (z.getD t₀ 0) b c)) := by
    rw [← physPtX_eq T R F Pp gg C₀ RQℓ hRQℓ e x hx (z.getD t₀ 0)]
    unfold physPtX
    rw [hPj]
    rfl
  have hM : readerFam PΦ PL (physFam T R F gR hgR PΦ rdF z) x t₀ =
      fun b c => listEndFib PΦ b c (rdF x (z.getD t₀ 0) b c) :=
    funext fun b => funext fun c => phys_reader_fam T R F gR hgR PΦ rdF z x t₀ b c
  rw [hM] at h
  have e1 : readerKron PΦ PL x (fun b c => listEndFib PΦ b c (rdF x (z.getD t₀ 0) b c)) =
      Pt x (z.getD t₀ 0) * readerKron PΦ PL x (fun b c => listEndFib PΦ b c (rdF x (z.getD t₀ 0) b c)) := by
    rw [hP, readerKron_mul]
    congr 1
    funext b c
    rw [← listEndFib_mul, hkeepL]
  have e2 : readerKron PΦ PL x (fun b c => listEndFib PΦ b c (rdF x (z.getD t₀ 0) b c)) =
      readerKron PΦ PL x (fun b c => listEndFib PΦ b c (rdF x (z.getD t₀ 0) b c)) * Pt x (z.getD t₀ 0) := by
    rw [hP, readerKron_mul]
    congr 1
    funext b c
    rw [← listEndFib_mul, hkeepR]
  constructor
  · have h1 := h
    rw [e1, Matrix.mul_apply] at h1
    obtain ⟨u, -, hu⟩ := Finset.exists_ne_zero_of_sum_ne_zero h1
    exact ⟨u, Or.inl (left_ne_zero_of_mul hu)⟩
  · have h2 := h
    rw [e2, Matrix.mul_apply] at h2
    obtain ⟨u, -, hu⟩ := Finset.exists_ne_zero_of_sum_ne_zero h2
    exact ⟨u, Or.inr (right_ne_zero_of_mul hu)⟩

/-- **The family of a reader carries an operator at its only position** when the reader components of its letter
commute with the operator (the hypotheses `hF`, `hFR`, `hFC` of the readers at the cut, for the units of the
gauge). -/
theorem physReader_shapeAt_comm
    (H : ∀ x : Fin (physTables T R).letters, ∀ a b : J₀, Matrix (Rg.Idx (.letter (PL x)) a b)
      (Rg.Idx (.letter (PL x)) a b) ℂ)
    (z : List (Fin D)) (x : Fin (physTables T R).letters) (r : TagRefs) (b d : J₀)
    (hrc : H x b d * rdF x (z.getD r.1.2 0) b d = rdF x (z.getD r.1.2 0) b d * H x b d) :
    shapeAt PΦ PL H ((withReaders (physTables T R).signature).output (Fin.natAdd _ x)) 0 b d *
        physFam T R F gR hgR PΦ rdF z (Fin.natAdd _ x, r) b d =
      physFam T R F gR hgR PΦ rdF z (Fin.natAdd _ x, r) b d *
        shapeAt PΦ PL H ((withReaders (physTables T R).signature).input (Fin.natAdd _ x)) 0 b d := by
  unfold physFam
  rw [atomFamOf_reader]
  have key : ∀ {u v : List (Fin (physTables T R).letters)} (hu : u = [x]) (hv : v = [x]),
      shapeAt PΦ PL H v 0 b d *
        listCast (X := fun u v => ∀ b c : J₀, Matrix ((PΦ).Idx (ofList PL v) b c) ((PΦ).Idx (ofList PL u) b c) ℂ)
          hu.symm hv.symm (fun b c => listEndFib PΦ b c (rdF x (z.getD r.1.2 0) b c)) b d =
      listCast (X := fun u v => ∀ b c : J₀, Matrix ((PΦ).Idx (ofList PL v) b c) ((PΦ).Idx (ofList PL u) b c) ℂ)
          hu.symm hv.symm (fun b c => listEndFib PΦ b c (rdF x (z.getD r.1.2 0) b c)) b d *
        shapeAt PΦ PL H u 0 b d := by
    intro u v hu hv
    subst hu hv
    show shapeAt PΦ PL H [x] 0 b d * listEndFib PΦ b d (rdF x (z.getD r.1.2 0) b d) =
      listEndFib PΦ b d (rdF x (z.getD r.1.2 0) b d) * shapeAt PΦ PL H [x] 0 b d
    rw [shapeAt_one_listEndFib, ← listEndFib_mul, ← listEndFib_mul, hrc]
  exact key (withReaders_input_reader _ x) (withReaders_output_reader _ x)

/-- **A reader component in the gauge commutes with a unit of its letter in the gauge** when it commutes with the unit
before the gauge (`hM`). -/
theorem gaugeComp_gUnits_comm
    (RQ : ∀ x : Fin (physTables T R).letters, Mat F.dim (.letter (someL (physLetterT T R) x))
      (.tensor codeLetter (.letter (someL (physLetterT T R) x))))
    (h_rq : ∀ x, RReal (F := F) (RQ x))
    (Mu : ∀ y : PLetter Lf.period, Blk → Fin B → Fin B → ∀ a b : J₀, Matrix (Rg.Idx (.letter y) a b)
      (Rg.Idx (.letter y) a b) ℂ)
    (i : Blk) (p q : Fin B) (x : Fin (physTables T R).letters) (v : Fin D) (b c : J₀)
    (hM : Mu (PL x) i p q b c * codeCompOf C₀ ⟨RQ x, (h_rq x).mem⟩ b c (e v) =
      codeCompOf C₀ ⟨RQ x, (h_rq x).mem⟩ b c (e v) * Mu (PL x) i p q b c) :
    gUnits gg (physLetterT T R) Mu i p q x b c *
        codeCompOf (CodeFibre.gauge Pp gg C₀) ⟨RQ x, (h_rq x).mem⟩ b c (e v) =
      codeCompOf (CodeFibre.gauge Pp gg C₀) ⟨RQ x, (h_rq x).mem⟩ b c (e v) *
        gUnits gg (physLetterT T R) Mu i p q x b c := by
  show _ * codeCompOf (CodeFibre.gauge Pp gg C₀) _ b c (e v) = codeCompOf (CodeFibre.gauge Pp gg C₀) _ b c (e v) * _
  rw [codeCompOf_gauge]
  exact conj_comm_of_comm _ _ _ (gg.U_unitary _ b c).1 hM

end QReaderLaws

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord
