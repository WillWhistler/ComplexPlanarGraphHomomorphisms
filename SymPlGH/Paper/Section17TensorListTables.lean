module

public import SymPlGH.Paper.Section17TensorListLaws
public import SymPlGH.Paper.Section17OneFieldPrinted

/-! # Lemma 17.29 (a), (c), (d) on the actual tables of the cut -/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false

namespace SymPlGH.Paper.Section17

open SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Ordinary.TypedRecord
open SymPlGH.Evaluation.Ordinary.TypedRecord.Strand SymPlGH.Evaluation.Ordinary.TypedRecord.LabelProp
open SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon
open SymPlGH.Evaluation.Parity SymPlGH.Evaluation.Structural SymPlGH.Decision.Spaces Word
open SymPlGH.Evaluation.Ordinary SymPlGH.Geometry SymPlGH.Evaluation.Ordinary.TypedRecord.CodeLegs
open PlanarCounting.Statement SymPlGH.GHStatement SymPlGH.Record
open SymPlGH SymPlGH.Core SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Problem.CaiChen
open SymPlGH.Evaluation.Ordinary.Palette (PLetter RoleParity)
open Matrix
open scoped Matrix Kronecker BigOperators

attribute [local instance] physChargeComm physChargeFintype physChargeDecEq physBlockFintype
attribute [local instance] LabelledSuperFibre.idxFintype LabelledSuperFibre.idxDecEq
attribute [local instance] CutRecordCore.fJ CutRecordCore.dJ CutRecordCore.fGy CutRecordCore.dGy
attribute [local instance] CutRecordCore.gG CutRecordCore.fG CutRecordCore.dG CutRecordCore.aG
attribute [local instance] CutRecordCore.fBlk CutRecordCore.dBlk CutRecordCore.nB CutRecordCore.nD
variable {q : ℕ} {P : Presentation q}
  {Lf : SymPlGH.Assembly.OrdinaryLift fun x y => P.field.complexEmbedding (Matrix.of P.interaction.table x y)}
  {hdiag : ∀ a, Lf.core a a = 1} {scale : Lf.scale = 1}
  {frt : SymPlGH.FiniteType.OrdinaryFRT (Matrix.of P.interaction.table)}
  {r₀ : ℕ} {hr₀ : Odd r₀} {hrh₀ : r₀ < Lf.period} {hW₀ : ∃ a, liftMoment Lf a r₀ ≠ 0} [NeZero Lf.period]

section Recovery

variable {n : ℕ} {S : CouponSignature n} {dim : Fin n → ℕ} {D : ℕ}

set_option hygiene false in
local notation "CT" => TableCoord S dim D

/-- Exact recovery is stronger than the permitted projective rescaling. It also
preserves arbitrary polynomial means in the entries and their complex conjugates. -/
structure ListTableRecovery (old new : CT → ℂ) : Prop where
  alg : ∀ s, IsAlgebraic ℚ (new s)
  exact_entries : new = old
  complete : ∀ a, (∑ v, vecTag new a v) = 1
  hermitian : ∀ a v, (vecTag old a v)ᴴ = vecTag old a v → (vecTag new a v)ᴴ = vecTag new a v
  scheme : ∀ {X : Type} (p : X → MvPolynomial (CT ⊕ CT) ℂ), ∃ μ : ℂ, μ ≠ 0 ∧
    ∀ t, evc new (p t) = μ * evc old (p t)
  means : ∀ {L : Type} [Fintype L] (p : L → MvPolynomial (CT ⊕ CT) ℂ),
    evc new (meanPoly p) = (Fintype.card L : ℂ)⁻¹ * ∑ l, evc old (p l)
  record : ∀ (E : Expr S [] []) d, recordTable dim D (vecMat new) (vecTag new) E d =
    recordTable dim D (vecMat old) (vecTag old) E d
  closed : ∀ (E : Expr S [] []) (κ₁ κ₂ : ℂ),
    κ₁ * Expr.value dim (vecMat old) E () () = κ₂ → κ₁ * Expr.value dim (vecMat new) E () () = κ₂

theorem listTableRecovery_of_embedding (L : ExactFieldPresentation) (f : ℂ → L.K)
    (w : CT → ℂ) (hf : ∀ s, L.complexEmbedding (f (w s)) = w s) (hc : ∀ a, (∑ v, vecTag w a v) = 1) :
    ListTableRecovery w (fun s => L.complexEmbedding (f (w s))) := by
  have ha : ∀ s, IsAlgebraic ℚ (w s) := fun s =>
    (hf s) ▸ isAlgebraic_complexEmbedding_record L (f (w s))
  rw [show (fun s => L.complexEmbedding (f (w s))) = w from funext hf]
  exact ⟨ha, rfl, hc, fun _ _ h => h, fun p => ⟨1, one_ne_zero, fun t => (one_mul _).symm⟩,
    fun p => meanPoly_eval p w, fun _ _ => rfl, fun _ _ _ h => h⟩

end Recovery

set_option hygiene false in
local notation "PL" => (someL (physLetterT T R))
set_option hygiene false in
local notation "KR" => (RingHom.fieldRange R.L.complexEmbedding)
set_option hygiene false in
local notation "QB" => (RQ_rRealB I.toCutPalData)

set_option hygiene false in
local notation "GB" => (gRZ_rRealB I.toCutPalData T R)

set_option hygiene false in
local notation "gΦ" => (PlainPalette.fibre (I.Pp.gauge gg))

set_option hygiene false in
local notation "gMat" =>
  (recMat (PlainPalette.fibre (I.Pp.gauge gg)) (physLetterT T R)
    (couponGen (F := cutPalB I.toCutPalData) (physLetterT T R) (fun c => RoleParity (physRoleOf T R c)) (gRZ T R I.Z)
      fun c h => (GB c h).mem)
    (rootScale I.J₀ (physRoles T R)))

set_option hygiene false in
local notation "gRd" =>
  (fun (x : Fin (physTables T R).letters) (v : Fin I.D) (b c : I.J₀) =>
    codeCompOf (CodeFibre.gauge I.Pp gg I.C) ⟨I.RQ x, (QB x).mem⟩ b c (I.e v))

set_option hygiene false in
local notation "gPG" =>
  (fun (x : Fin (physTables T R).letters) (b c : I.J₀) =>
    (PlainPalette.fibre (I.Pp.gauge gg)).map ⟨I.RP x, I.toCutPalData.RP_memB x⟩ b c)

set_option hygiene false in
local notation "gW" => (tableVec gMat (recTagA (PlainPalette.fibre (I.Pp.gauge gg)) (physLetterT T R) gRd gPG t₀))

variable (T : PhysTagsC Lf hdiag scale frt hr₀ hrh₀ hW₀) (I : CutRecordInputs T)
  {extra : Finset ℂ} (R : PhysRecordField P (physCover T extra))

set_option maxHeartbeats 3000000 in
/-- The table of the gauged fibre used for both matrix and Clifford blocks.
The default tag holds exactly the complement of the read projection. -/
def ListTablesAtCut (gg : FibreGauge I.Rg) (t₀ : Fin I.D) : Prop :=
  let w := fun s => R.L.complexEmbedding (R.f (gW s))
  ListTableRecovery gW w ∧
    ∀ (E : Expr (physTables T R).signature [] []) {d : ℕ} (t : Fin (tagCount E) → Fin d) (c : ℂ),
      IsAlgebraic ℚ c → recordTable (pdim (gΦ) PL) I.D gMat (recTag (gΦ) (physLetterT T R) gRd) E d t = c →
      recordTable (pdim (gΦ) PL) I.D (vecMat w) (vecTag w) E d t = c

set_option maxHeartbeats 6000000 in
/-- Simultaneous recovery of all tables with the actual gauge, at every default tag. -/
theorem listTablesAtCut
    (V : ∀ (y : PLetter Lf.period) (l m : I.J₀), Matrix (I.Rg.Idx (.letter y) l m) (I.Rg.Idx (.letter y) l m) ℂ)
    (hU : ∀ y l m, (V y l m)ᴴ * V y l m = 1 ∧ V y l m * (V y l m)ᴴ = 1)
    (h : CutTensorField T I R V) (t₀ : Fin I.D) :
    ListTablesAtCut T I R (FibreGauge.ofLetters I.Rg V hU) t₀ := by
  let gg := FibreGauge.ofLetters I.Rg V hU
  have hK : ∀ z ∈ KR, star z ∈ KR := fun z hz => PhysRecordField.star_mem_range R hz
  have hVK := h.entries.hVK
  have hQK := h.entries.hQK
  have hGK := h.entries.hGK
  have hPK := h.entries.hPK
  have hJK := h.entries.hJK
  have hQ : ∀ x b c i, EntriesIn KR (codeCompOf (CodeFibre.gauge I.Pp gg I.C) ⟨I.RQ x, (QB x).mem⟩ b c i) := fun x b c i =>
    codeCompOf_gauge_entriesIn I.C hK V hU hVK _ b c i
      ((congrArg (fun j => EntriesIn KR (codeCompOf I.C ⟨I.RQ x, (QB x).mem⟩ b c j))
        (I.e.apply_symm_apply i)).mp (hQK x b c (I.e.symm i)))
  have hgPGe : ∀ x b c, EntriesIn KR (gPG x b c) := fun x b c =>
    gauge_map_entriesIn I.Rg V hU hK hVK _ b c (hPK x b c)
  have hGe : ∀ c h b d, EntriesIn KR ((gΦ).map ⟨gRZ T R I.Z c h, (GB c h).mem⟩ b d) := fun c h b d =>
    gauge_map_entriesIn I.Rg V hU hK hVK _ b d (hGK c h b d)
  have hJLc : ∀ (k : Fin (physTables T R).signature.coupons) (x : Fin (physTables T R).letters)
      (w : List (Fin (physTables T R).letters)),
      ((x :: w) <:+ (physTables T R).signature.input k ∨ (x :: w) <:+ (physTables T R).signature.output k) →
      ∀ b c : I.J₀, EntriesIn KR ((gΦ).J (.letter (PL x)) (ofList PL w) b c) := fun k x w h b c =>
    gauge_J_entriesIn I.Rg V hU hK hVK _ _ b c (hJK (Fin.castAdd _ k) x w
      (h.imp (fun h' => (congrArg (fun u => (x :: w) <:+ u) (withReaders_input_coupon _ k)).mpr h')
        (fun h' => (congrArg (fun u => (x :: w) <:+ u) (withReaders_output_coupon _ k)).mpr h')) b c).1
  have hf := cutRecord_tables_entries T I R h.entries.hRf gg hK hGe hJLc hQ hgPGe t₀
  have hc := cutRecord_tables_complete T I R gg t₀
  have hr := listTableRecovery_of_embedding R.L R.f gW hf hc
  refine ⟨hr, ?_⟩
  intro E d t c hc ht
  rw [hr.record E d]
  exact cutRecord_tables_closed T I R gg t₀ E t c hc ht

end SymPlGH.Paper.Section17
