module

public import SymPlGH.Evaluation.Ordinary.Record.PhysGaugeTags
public import SymPlGH.Evaluation.Ordinary.Record.Strands.MatrixUnitCutRoles
public import SymPlGH.Evaluation.Ordinary.Record.Strands.CodeGauge
public import SymPlGH.Evaluation.Ordinary.Record.Strands.QGaugeGens
public import SymPlGH.Evaluation.Ordinary.Record.Strands.QBitGenLaws
public import SymPlGH.Evaluation.Ordinary.Record.Q.Notation
public import SymPlGH.Evaluation.Ordinary.Record.Strands.Notation

/-!
# The reader projectors commute with the odd generators in a gauge

See Lemma 17.27.

Assembled letter operators multiply blockwise (`letterBlocksOp_mul`), so they commute when their blocks do
(`letterBlocksOp_comm`). In a gauge the reader projectors of the physical record tables at a sort letter are the
assembled components of the controlled projector conjugated by the gauge (`physPj_gauge_blocks`). So the reader
projectors commute with the letter operators of the generators and the grading assembled from blocks conjugated by the
gauge (`gLetterComm_physPj`, the hypothesis of `gHolds_cfgFamily`) when the components of the controlled projectors of
the sort letters commute with the blocks of the generators and of the grading. On `A` the components are the tag
families of the gauge, diagonal in the gauge, and so commute with a toggle keeping the tag and with a diagonal grading
(`tag_comm_of_gauge`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

open SymPlGH.Evaluation.Parity SymPlGH.Evaluation.Structural SymPlGH.Decision.Spaces Word
open SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Ordinary SymPlGH.Geometry LabelProp Strand CodeLegs
open PlanarCounting.Statement SymPlGH.GHStatement
open SymPlGH.Evaluation.Ordinary.Palette (PLetter)
open Matrix
open scoped Matrix BigOperators

attribute [local instance] LabelledSuperFibre.idxFintype LabelledSuperFibre.idxDecEq

section Mul

variable {L : Type} {F : Alphabet L} {J₀ : Type} [Fintype J₀] [DecidableEq J₀]
  {line neutral evenSort : L → Prop} {reader : ∀ W : Word L, Set (Mat F.dim W W)}
  {Φ : LabelledSuperFibre F J₀ line neutral evenSort reader} {n : ℕ} {σ : Fin n → L}
  (H H' : ∀ x : Fin n, ∀ a b : J₀, Matrix (Φ.Idx (.letter (σ x)) a b) (Φ.Idx (.letter (σ x)) a b) ℂ)

/-- **Assembled letter operators multiply blockwise.** -/
theorem letterBlocksOp_mul (x : Fin n) :
    letterBlocksOp Φ σ H x * letterBlocksOp Φ σ H' x = letterBlocksOp Φ σ (fun x a b => H x a b * H' x a b) x := by
  classical
  ext s s'
  obtain ⟨⟨p, c⟩, rfl⟩ := (totEquiv Φ σ x).surjective s
  rw [Matrix.mul_apply]
  simp_rw [letterBlocksOp_apply_tot H x p c, Finset.sum_mul]
  rw [Finset.sum_comm]
  have e1 : ∀ k, ∑ r, H x p.1 p.2 c k * (if r = totEquiv Φ σ x ⟨p, k⟩ then 1 else 0) *
      letterBlocksOp Φ σ H' x r s' = H x p.1 p.2 c k * letterBlocksOp Φ σ H' x (totEquiv Φ σ x ⟨p, k⟩) s' := by
    intro k
    simp only [mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  simp_rw [e1, letterBlocksOp_apply_tot H' x p, letterBlocksOp_apply_tot (fun x a b => H x a b * H' x a b) x p c,
    Finset.mul_sum, Matrix.mul_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

/-- **Assembled letter operators commute when their blocks do.** -/
theorem letterBlocksOp_comm (x : Fin n) (h : ∀ a b, H x a b * H' x a b = H' x a b * H x a b) :
    letterBlocksOp Φ σ H x * letterBlocksOp Φ σ H' x = letterBlocksOp Φ σ H' x * letterBlocksOp Φ σ H x := by
  rw [letterBlocksOp_mul, letterBlocksOp_mul]
  refine Finset.sum_congr rfl fun p _ => ?_
  show letterCol Φ σ x p.1 p.2 * (H x p.1 p.2 * H' x p.1 p.2) * _ =
    letterCol Φ σ x p.1 p.2 * (H' x p.1 p.2 * H x p.1 p.2) * _
  rw [h p.1 p.2]

end Mul


namespace Ribbon

section Gauge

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
  {Rg : RegularFibre F J₀} (Pp : PlainPalette Rg line neutral evenSort reader) (gg : FibreGauge Rg)
  {Dp : ℕ} (C₀ : CodeFibre Pp.fibre Dp)
  (RQℓ : ∀ x : Fin (physTables T R).letters, Mat F.dim (.letter (someL (physLetterT T R) x))
    (.tensor codeLetter (.letter (someL (physLetterT T R) x))))
  (hRQℓ : ∀ x, RReal (F := F) (RQℓ x))
  {D : ℕ} [NeZero D] (e : Fin D ≃ Fin Dp)

open scoped SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.PL_q Notation.PΦ_q

/-- **The reader projectors at a sort letter in a gauge are the assembled components of its controlled projector**
at the tag, conjugated by the gauge. -/
theorem physPj_gauge_blocks {k : ℕ} (z : Fin k → Fin D) (x : Fin (physTables T R).letters)
    (hx : IsSortT (physRoles T R) x) (t : ℕ) :
    physPj T R F PΦ (CodeFibre.gauge Pp gg C₀) RQℓ hRQℓ e z x t =
      letterBlocksOp PΦ PL (fun x b c => gg.U (.letter (PL x)) b c *
        codeCompOf C₀ ⟨RQℓ x, (hRQℓ x).mem⟩ b c (e ((List.ofFn z).getD t 0)) * (gg.U (.letter (PL x)) b c)ᴴ) x := by
  rw [phys_h_pj T R F _ _ RQℓ hRQℓ e z x t hx]
  have hq : physQc T R F PΦ (CodeFibre.gauge Pp gg C₀) RQℓ hRQℓ x
      (tagPointAt (CompiledLetter Lf.period) e z fun _ : Fin 1 => t) = fun b c =>
      listEndFib PΦ b c (gg.U (.letter (PL x)) b c *
        codeCompOf C₀ ⟨RQℓ x, (hRQℓ x).mem⟩ b c (e ((List.ofFn z).getD t 0)) * (gg.U (.letter (PL x)) b c)ᴴ) := by
    funext b c
    rw [physQc_eq, tagPointAt_one_fst, codeCompOf_gauge]
  rw [hq, readerKron_listEndFib, letterBlocksOp, ← Finset.univ_product_univ, Finset.sum_product]

/-- **The reader projectors commute with the letter operators of the generators and of the grading** assembled from
blocks `Gb`, `Zb` conjugated by the gauge (Section 17, Clifford summands: the reader is a matrix on multiplicities,
identical on the two copies of the bit), when the components of the controlled projectors of the sort letters commute
with the blocks: the hypothesis of `gHolds_cfgFamily`. -/
theorem gLetterComm_physPj
    (Gb : Bool → ∀ x : Fin (physTables T R).letters, ∀ a b : J₀,
      Matrix (Rg.Idx (.letter (PL x)) a b) (Rg.Idx (.letter (PL x)) a b) ℂ)
    (Zb : ∀ x : Fin (physTables T R).letters, ∀ a b : J₀,
      Matrix (Rg.Idx (.letter (PL x)) a b) (Rg.Idx (.letter (PL x)) a b) ℂ)
    (hc : ∀ x (v : Fin D) (b c : J₀), IsSortT (physRoles T R) x →
      (∀ Q, codeCompOf C₀ ⟨RQℓ x, (hRQℓ x).mem⟩ b c (e v) * Gb Q x b c =
        Gb Q x b c * codeCompOf C₀ ⟨RQℓ x, (hRQℓ x).mem⟩ b c (e v)) ∧
      codeCompOf C₀ ⟨RQℓ x, (hRQℓ x).mem⟩ b c (e v) * Zb x b c =
        Zb x b c * codeCompOf C₀ ⟨RQℓ x, (hRQℓ x).mem⟩ b c (e v))
    {k : ℕ} (z : Fin k → Fin D) (t : ℕ) :
    GLetterComm (fullCoords PΦ PL)
      (fun Q => letterBlocksOp PΦ PL fun x a b => gg.U (.letter (PL x)) a b * Gb Q x a b * (gg.U (.letter (PL x)) a b)ᴴ)
      (letterBlocksOp PΦ PL fun x a b => gg.U (.letter (PL x)) a b * Zb x a b * (gg.U (.letter (PL x)) a b)ᴴ)
      (fun x => physPj T R F PΦ (CodeFibre.gauge Pp gg C₀) RQℓ hRQℓ e z x t) := by
  classical
  intro x
  beta_reduce
  by_cases hx : IsSortT (physRoles T R) x
  · rw [physPj_gauge_blocks T R F Pp gg C₀ RQℓ hRQℓ e z x hx t]
    refine ⟨fun Q => letterBlocksOp_comm _ _ x fun a b => conj_comm_of_comm _ _ _ (gg.U_unitary _ a b).1
      ((hc x _ a b hx).1 Q), letterBlocksOp_comm _ _ x fun a b => conj_comm_of_comm _ _ _ (gg.U_unitary _ a b).1
      (hc x _ a b hx).2⟩
  · have h1 : physPj T R F PΦ (CodeFibre.gauge Pp gg C₀) RQℓ hRQℓ e z x t = 1 := by
      simp only [physPj, hx, ↓reduceIte]
    rw [h1]
    exact ⟨fun _ => by rw [Matrix.one_mul, Matrix.mul_one], by rw [Matrix.one_mul, Matrix.mul_one]⟩

end Gauge

end Ribbon


namespace Ribbon

section Tags


variable {N : ℕ} [NeZero N] {W : Type} {Lp : PlanarCounting.Statement.ExactFieldPresentation}
  {T : TypedRecordTables Lp} {ρ : CompiledRoles T N W}
  {ι : Type} {F : Alphabet (Option ι)} {J₀ : Type} [Fintype J₀] [DecidableEq J₀]
  {line neutral evenSort : Option ι → Prop} {reader : ∀ W : Word (Option ι), Set (Mat F.dim W W)}
  {R : RegularFibre F J₀} {P : PlainPalette R line neutral evenSort reader} {σ' : Fin T.letters → ι}
  {LB : LetterBends ρ F σ'} {Blk : Type} [Fintype Blk] [DecidableEq Blk] {B : ℕ}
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


namespace CutGaugeQ

variable (hQ : CutGaugeQ ρ P σ' LB ML MR TA ιg blkOf PX V famA multA rowA colA blkX rowX colX multX liveX πX lA GrA
    lX rX GrX Mq)

omit [NeZero N] in
/-- Conjugation by an isometry is injective. -/
theorem conj_injective {α : Type} [Fintype α] [DecidableEq α] (U X Y : Matrix α α ℂ) (hU : Uᴴ * U = 1)
    (h : U * X * Uᴴ = U * Y * Uᴴ) : X = Y := by
  have e : ∀ M : Matrix α α ℂ, Uᴴ * (U * M * Uᴴ) * U = M := fun M => by
    simp only [Matrix.mul_assoc]
    rw [hU, Matrix.mul_one, ← Matrix.mul_assoc, hU, Matrix.one_mul]
  rw [← e X, h, e]

end CutGaugeQ

end Tags

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord
