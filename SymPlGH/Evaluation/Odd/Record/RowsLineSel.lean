module

public import SymPlGH.Evaluation.Odd.Record.RowsEval
public import SymPlGH.Evaluation.Odd.Record.RowsSummed

/-!
# The carrying coupons with line outputs keep the selected parts

Lemmas 14.24, 14.34 and 14.37 (the physical rails are
summed, never selected, and are not reader-line letters).

A coupon carrying positions keeps the selected parts exactly where its output letters are line letters
(`CouponSelL`). At a coupon whose output has a summed letter only the law off the summed letters holds
(`CouponSelS`); no line letter being summed, that law gives the exact one at the coupons with line outputs
(`couponSelL_of_couponSelS`). An expression of line letters all of whose coupons carry positions or are read at their
output keeps the selected parts at every node (`keepsSel_of_selNodesL`), as it does under the law at every carrying
coupon (`keepsSel_of_selNodes`, `couponSelL_of_couponSel`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open PlanarCounting.Statement (ExactFieldPresentation)

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}
  {couponOut : Fin R.signature.coupons → R.Perms → SelWord R → SelWord R}

variable (laws couponOut) in
/-- **The coupons carrying positions with line outputs keep the selected parts** (Lemmas 14.24 and 14.37): at a
consistent label, from the positions of the input selected word to those of `couponOut`, at every coupon carrying
positions whose output letters are line letters. -/
def CouponSelL (carries : Fin R.signature.coupons → Bool) (isLine : Fin R.letters → Prop) : Prop :=
  ∀ k, carries k = true → (∀ a ∈ R.signature.output k, isLine a) → ∀ (g : R.Perms) (su : SelWord R),
    su.letters = R.signature.input k → R.ConsistentNode laws (Expr.coupon k) g →
    R.SelMap laws (R.unitOf laws (Expr.coupon k) g) (R.posOf su) (R.posOf (couponOut k g su))

variable {carries : Fin R.signature.coupons → Bool} {isLine : Fin R.letters → Prop}

/-- **The law off the summed letters gives the law at the carrying coupons with line outputs** when no line letter
is summed. -/
theorem couponSelL_of_couponSelS {sm : Fin R.letters → Bool} (hline : ∀ a, isLine a → sm a = false)
    (h : CouponSelS laws sm couponOut carries) : CouponSelL laws couponOut carries isLine :=
  fun k hk hl g su hsu hc => selMap_of_selMapS (fun a ha => hline a (hl a ha)) (h k hk g su hsu hc)

/-- **Every node of an expression of line letters with `Expr.SelNodes` keeps the selected parts** when the carrying
coupons with line outputs do. -/
theorem keepsSel_of_selNodesL (couponLetters : ∀ k g (su : SelWord R), su.letters = R.signature.input k →
      (couponOut k g su).letters = R.signature.output k)
    {M : MoritaLines R laws} (couponSel : CouponSelL laws couponOut carries M.isLine) :
    ∀ {u v : List (Fin R.letters)} (e : Expr R.signature u v), Expr.SelNodes carries e → LineExpr M e →
      KeepsSel laws couponOut e
  | _, _, .coupon k, hs, hl => fun g su h hc =>
      couponSel k hs (fun a ha => hl a (List.mem_append_right _ ha)) g su h hc
  | _, _, .id w, _, _ => keepsSel_id w
  | _, _, .read a, _, _ => fun ℓ su _ hc => by
      rw [R.unitOf_read laws a ℓ hc]
      exact R.selMap_wordReader laws a ℓ.2 _ _ (by simp [outSel, RecordDatum.posOf])
  | _, _, .comp f g, hs, hl => by
      rcases hs with ⟨_, hr⟩ | ⟨hf, hg⟩
      · exact keepsSel_comp_reads couponLetters f g hr
      · exact keepsSel_comp couponLetters (keepsSel_of_selNodesL couponLetters couponSel f hf hl.1)
          (keepsSel_of_selNodesL couponLetters couponSel g hg hl.2)
  | _, _, .tensor f g, hs, hl => keepsSel_tensor couponLetters
      (keepsSel_of_selNodesL couponLetters couponSel f hs.1 hl.1)
      (keepsSel_of_selNodesL couponLetters couponSel g hs.2 hl.2)

end SymPlGH.Evaluation.Odd.Record
