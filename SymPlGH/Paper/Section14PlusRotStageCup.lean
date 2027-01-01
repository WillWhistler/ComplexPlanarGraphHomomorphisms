module

public import SymPlGH.Paper.Section14PlusWrapRawStageRoot
public import SymPlGH.Paper.Section14PlusWrapCrossNilTop
public import SymPlGH.Paper.Section14PlusWrapRotNilVal
public import SymPlGH.Paper.Section14PlusWrapCrossKindDrops

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace SymPlGH.Paper.StepsDiscs

open Matrix SymPlGH.Evaluation.Odd.Record RecordDatum
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Paper.Section14Record (LabOne LabOne.top idOnly_idsE)

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {n : ℕ} {H : Type} [Group H]
  {T : LiftedLetters R n H} {S : CouponSignature n}
  {mat : ∀ k, Matrix (WordIdx T.dim (S.output k)) (WordIdx T.dim (S.input k)) L.K}
  {A : H → Matrix R.Reg R.Reg L.K} {act : H → R.Perms → R.Perms} {readers : Fin n → ℕ}

private theorem rotLabOne_ids (hone : ∀ l, act l 1 = 1) :
    ∀ {ρ : H} {u v : List (Fin n)} (e : Expr S u v), Expr.IdOnly e → ∀ (ℓ : Expr.Labels R.Perms readers e),
      R.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat A act readers ρ e ℓ → LabOne e ℓ
  | _, _, _, .coupon _, h, _, _ => h.elim
  | _, _, _, .id _, _, _, hc => hc
  | _, _, _, .read _, h, _, _ => h.elim
  | _, _, _, .comp f g, h, ℓ, hc => by
    have hf := rotLabOne_ids hone f h.1 ℓ.2.1 hc.1
    have hg := rotLabOne_ids hone g h.2 ℓ.2.2 hc.2.1
    refine ⟨?_, hf, hg⟩
    rw [hc.2.2, hf.top, hg.top, hone, one_mul]
  | _, _, _, .tensor f g, h, ℓ, hc => by
    have hf := rotLabOne_ids hone f h.1 ℓ.2.1 hc.1
    have hg := rotLabOne_ids hone g h.2 ℓ.2.2 hc.2.1
    refine ⟨?_, hf, hg⟩
    rw [hc.2.2, hf.top, hg.top, hone, one_mul]

/-- With consistent labels, the lists at the identities are forced.
Only the list labels of the cups need to be checked. -/
theorem bandStageOne_of_cups {ι : Type} {fa fb : ι → Fin n}
    (rc : ∀ x, Expr S [] [fa x, fb x]) (Xs : List ι) {w : List (Fin n)} (Y : Expr S [] w)
    (hone : ∀ l, act l 1 = 1) {ρ : H} (μ : Expr.Labels R.Perms readers (bandX rc Xs Y))
    (hc : R.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat A act readers ρ (bandX rc Xs Y) μ)
    (hcup : LabOne (bandCupE rc Xs) μ.2.1.2.2) : BandStageOne rc Xs Y μ := by
  have hi : LabOne (Expr.id (S := S) []) μ.2.1.2.1 := hc.1.1
  refine ⟨⟨?_, hi, hcup⟩, ?_⟩
  · change μ.2.1.1 = 1
    rw [hc.1.2.2, hi.top, hcup.top, hone, one_mul]
  · have h := consistent_castSource_inv (T := T) ρ (bandW_eq fa fb Xs) _ _ hc.2.1
    exact rotLabOne_ids (T := T) hone
      (Expr.tensor (idsE (S := S) (bandLeftW fa Xs)) (idsE (bandRightW fb Xs)))
      ⟨idOnly_idsE _, idOnly_idsE _⟩ _ h.1

end SymPlGH.Paper.StepsDiscs
