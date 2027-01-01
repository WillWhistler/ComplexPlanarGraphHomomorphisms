module

public import SymPlGH.Evaluation.Odd.Record.CompatSumBlind

/-!
# Maps and coupons with summed outputs

Lemma 14.37 (the physical rails of an island core are summed, never
selected).

A map whose output word has only summed letters keeps the selected parts off the summed letters, whatever it is
(`selMapS_of_summed`): any two selections of its output agree off the summed letters. So does every node with summed
outputs (`keepsSelS_of_summed`). The selection laws off the summed letters hold at every coupon when they hold at the
coupons with an output letter that is not summed (`couponSelS_of_unsummed`, `couponFlowS_of_unsummed`).

An entry is blind to the summed letters (`Expr.SumBlind`) when its readers read letters that are not summed and its
occurrences, the coupons carrying no positions, have input letters that are not summed (`sumBlind_of_letters`, with
the letters `Expr.readLetters` and `Expr.occInputs`); the inputs of a bounded read after occurrences are inputs of its
occurrences.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Record.Direct (OExpr castSource castTarget)

/-! ## The read letters and the inputs of the occurrences -/

section Letters

variable {n : ℕ} {S : CouponSignature n}

/-- The letters read by the readers of an expression. -/
def Expr.readLetters : ∀ {u v : List (Fin n)}, Expr S u v → List (Fin n)
  | _, _, .coupon _ => []
  | _, _, .id _ => []
  | _, _, .read a => [a]
  | _, _, .comp f g => Expr.readLetters f ++ Expr.readLetters g
  | _, _, .tensor f g => Expr.readLetters f ++ Expr.readLetters g

/-- Casting the source keeps the read letters. -/
theorem readLetters_castSource {u u' v : List (Fin n)} (h : u = u') (e : OExpr S u v) :
    Expr.readLetters (castSource h e) = Expr.readLetters e := by
  subst h; rfl

/-- Casting the target keeps the read letters. -/
theorem readLetters_castTarget {u v v' : List (Fin n)} (h : v = v') (e : OExpr S u v) :
    Expr.readLetters (castTarget h e) = Expr.readLetters e := by
  subst h; rfl

/-- Casting the source keeps the occupied inputs. -/
theorem occInputs_castSource (carries : Fin S.coupons → Bool) {u u' v : List (Fin n)} (h : u = u')
    (e : OExpr S u v) : Expr.occInputs carries (castSource h e) = Expr.occInputs carries e := by
  subst h; rfl

/-- Casting the target keeps the occupied inputs. -/
theorem occInputs_castTarget (carries : Fin S.coupons → Bool) {u v v' : List (Fin n)} (h : v = v')
    (e : OExpr S u v) : Expr.occInputs carries (castTarget h e) = Expr.occInputs carries e := by
  subst h; rfl

/-- Every input letter of a reader layer is read. -/
theorem mem_readLetters_of_isReads : ∀ {u v : List (Fin n)} (e : Expr S u v), Expr.IsReads e →
    ∀ a ∈ u, a ∈ Expr.readLetters e
  | _, _, .coupon _, h, _, _ => h.elim
  | _, _, .comp _ _, h, _, _ => h.elim
  | _, _, .id w, h, a, ha => by
      have hw : w = [] := h
      subst hw
      cases ha
  | _, _, .read b, _, a, ha => by
      rw [List.mem_singleton.mp ha]
      exact List.mem_singleton_self b
  | _, _, .tensor f g, h, a, ha => by
      rcases List.mem_append.mp ha with ha | ha
      · exact List.mem_append_left _ (mem_readLetters_of_isReads f h.1 a ha)
      · exact List.mem_append_right _ (mem_readLetters_of_isReads g h.2 a ha)

/-- Every input letter of an occurrence at the head is an input letter of an occurrence. -/
theorem mem_occInputs_of_occHead (carries : Fin S.coupons → Bool) : ∀ {u v : List (Fin n)} (e : Expr S u v),
    Expr.occHead carries e = true → ∀ a ∈ u, a ∈ Expr.occInputs carries e
  | _, _, .coupon k, h, a, ha => by
      have hk : carries k = false := by simpa [Expr.occHead] using h
      simpa [Expr.occInputs, hk] using ha
  | _, _, .id _, h, _, _ => by simp [Expr.occHead] at h
  | _, _, .read _, h, _, _ => by simp [Expr.occHead] at h
  | _, _, .comp _ _, h, _, _ => by simp [Expr.occHead] at h
  | _, _, .tensor _ _, h, _, _ => by simp [Expr.occHead] at h

end Letters

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {sm : Fin R.letters → Bool}
  {couponOut : Fin R.signature.coupons → R.Perms → SelWord R → SelWord R}

/-- Sum blindness is preserved by casting the source. -/
theorem sumBlind_castSource (carries : Fin R.signature.coupons → Bool) {u u' v : List (Fin R.letters)} (h : u = u')
    (e : OExpr R.signature u v) : Expr.SumBlind sm carries (castSource h e) ↔ Expr.SumBlind sm carries e := by
  subst h; rfl

/-- Sum blindness is preserved by casting the target. -/
theorem sumBlind_castTarget (carries : Fin R.signature.coupons → Bool) {u v v' : List (Fin R.letters)} (h : v = v')
    (e : OExpr R.signature u v) : Expr.SumBlind sm carries (castTarget h e) ↔ Expr.SumBlind sm carries e := by
  subst h; rfl

/-- **An entry whose readers and occurrences read and take no summed letter is blind to the summed letters.** -/
theorem sumBlind_of_letters (carries : Fin R.signature.coupons → Bool) :
    ∀ {u v : List (Fin R.letters)} (e : OExpr R.signature u v), (∀ a ∈ Expr.readLetters e, sm a = false) →
      (∀ a ∈ Expr.occInputs carries e, sm a = false) → Expr.SumBlind sm carries e
  | _, _, .coupon _, _, _ => trivial
  | _, _, .id _, _, _ => trivial
  | _, _, .read a, hr, _ => hr a (List.mem_singleton_self a)
  | _, _, .comp (u := u) f g, hr, ho => by
      by_cases hocc : Expr.occHead carries f = true ∧ Expr.IsReads g
      · simp only [Expr.SumBlind, hocc, and_self, ↓reduceIte]
        exact fun a ha => ho a (List.mem_append_left _ (mem_occInputs_of_occHead carries f hocc.1 a ha))
      by_cases hcap : Expr.IsReads f ∧ Expr.IsCoupon g
      · simp only [Expr.SumBlind, hocc, hcap, and_self, ↓reduceIte]
        exact fun a ha => hr a (List.mem_append_left _ (mem_readLetters_of_isReads f hcap.1 a ha))
      by_cases hgate : readSlots f = [] ∧ Expr.IsGateReads g
      · simp only [Expr.SumBlind, hocc, hcap, hgate, and_self, ↓reduceIte]
      by_cases hbd : Expr.BoundedAfter carries f g
      · simp only [Expr.SumBlind, hocc, hcap, hgate, hbd, ↓reduceIte]
        exact fun a ha => ho a (List.mem_append_left _ (hbd.2 a ha))
      · simp only [Expr.SumBlind, hocc, hcap, hgate, hbd, ↓reduceIte]
        exact ⟨sumBlind_of_letters carries f (fun a ha => hr a (List.mem_append_left _ ha))
            (fun a ha => ho a (List.mem_append_left _ ha)),
          sumBlind_of_letters carries g (fun a ha => hr a (List.mem_append_right _ ha))
            (fun a ha => ho a (List.mem_append_right _ ha))⟩
  | _, _, .tensor f g, hr, ho =>
      ⟨sumBlind_of_letters carries f (fun a ha => hr a (List.mem_append_left _ ha))
          (fun a ha => ho a (List.mem_append_left _ ha)),
        sumBlind_of_letters carries g (fun a ha => hr a (List.mem_append_right _ ha))
          (fun a ha => ho a (List.mem_append_right _ ha))⟩

/-- **A map whose outputs are summed keeps the selected parts off the summed letters.** -/
theorem selMapS_of_summed {u v : List (Fin R.letters)} (hs : ∀ a ∈ v, sm a = true)
    (X : Matrix (R.Reg × WordIdx R.letterDim v) (R.Reg × WordIdx R.letterDim u) L.K) (p q : ℕ → ℕ) :
    SelMapS laws sm X p q :=
  fun r hr => absurd (agreeS_of_summed hs q r) hr

/-- **A node whose outputs are summed keeps the selected parts off the summed letters.** -/
theorem keepsSelS_of_summed {u v : List (Fin R.letters)} (hs : ∀ a ∈ v, sm a = true) (e : Expr R.signature u v) :
    KeepsSelS laws sm couponOut e :=
  fun _ _ _ _ => selMapS_of_summed hs _ _ _

/-- A word with no letter outside the summed ones has only summed letters. -/
theorem summed_of_not_exists {v : List (Fin R.letters)} (h : ¬ ∃ a ∈ v, sm a = false) : ∀ a ∈ v, sm a = true :=
  fun a ha => by
    cases hsa : sm a with
    | false => exact absurd ⟨a, ha, hsa⟩ h
    | true => rfl

/-- **The carrying coupons keep the selected parts off the summed letters** when those with an output letter that is
not summed do. -/
theorem couponSelS_of_unsummed {carries : Fin R.signature.coupons → Bool}
    (h : ∀ k, carries k = true → (∃ a ∈ R.signature.output k, sm a = false) → ∀ (g : R.Perms) (su : SelWord R),
      su.letters = R.signature.input k → R.ConsistentNode laws (Expr.coupon k) g →
      SelMapS laws sm (R.unitOf laws (Expr.coupon k) g) (R.posOf su) (R.posOf (couponOut k g su))) :
    CouponSelS laws sm couponOut carries := by
  intro k hk g su hsu hc
  by_cases hex : ∃ a ∈ R.signature.output k, sm a = false
  · exact h k hk hex g su hsu hc
  · exact selMapS_of_summed (summed_of_not_exists hex) _ _ _

end SymPlGH.Evaluation.Odd.Record
