module

public import SymPlGH.Paper.Section14PlusCrossDualDrop
public import SymPlGH.Paper.Section14PlusCrossDualWordAt
public import SymPlGH.Paper.Section14PlusCrossDualWordLayers

/-! # Plain typed crossings and the bent law at all lifts -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record
open SymPlGH.Paper.StepsDiscs
open SymPlGH.Record.Direct SymPlGH SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

variable {L : ExactFieldPresentation} {R : RecordDatum L} {n : ℕ} {S : CouponSignature n} {H : Type} [Group H]
  {T : LiftedLetters R n H} {mat : ∀ k, Matrix (WordIdx T.dim (S.output k)) (WordIdx T.dim (S.input k)) L.K}
  (I : T.CouponImage mat)
  (conj : L.K →+* L.K)


local notation "𝐓" => (fun _ : ℕ => true)

theorem plainBentDrop_sigma {u v u' v' : List (Fin n)} {e : OExpr S u v} {e' : OExpr S u' v'}
    (he : (⟨u, v, e⟩ : Σ u v, OExpr S u v) = ⟨u', v', e'⟩)
    (hp : PlainBentAt I conj (dropReads 𝐓 e)) :
    PlainBentAt I conj (dropReads 𝐓 e') := by
  cases he
  exact hp

theorem plainBentDrop_comp {u v w : List (Fin n)} (f : OExpr S u v) (g : OExpr S v w)
    (hf : PlainBentAt I conj (dropReads 𝐓 f)) (hg : Expr.CouponFree g) :
    PlainBentAt I conj (dropReads 𝐓 (SymPlGH.Evaluation.Odd.Record.Expr.comp f g)) := by
  intro κ h
  exact plainBent_comp_idOnly_right conj _ _
    (idOnly_typedImage I κ _ h.2 (idOnly_dropReads_true g hg)) (hf κ h.1)

theorem plainBentDrop_nil_tensor {u v : List (Fin n)} (f : OExpr S u v)
    (hf : PlainBentAt I conj (dropReads 𝐓 f)) :
    PlainBentAt I conj (dropReads 𝐓 (SymPlGH.Evaluation.Odd.Record.Expr.tensor (Expr.id []) f)) := by
  intro κ h
  have ht := sigma_typedImage_tensor I κ (Expr.id []) (dropReads 𝐓 f) h
  refine transfer_sigma (fun _ _ E => Expr.PlainPass R E ∧ BentShape R.letterDim conj R.signatureMat E)
    ht.symm ?_
  exact plainBent_tensor_idNil_left conj _ (hf κ h.2)

end SymPlGH.Paper.Section14Record
