module

public import SymPlGH.Paper.Section14PlusWrapBandCupsTop
public import SymPlGH.Paper.Section14PlusFacReadsKey
public import SymPlGH.Paper.Section14PlusWrapCrossGateCup
public import SymPlGH.Paper.Section14PlusDiscFamilyWrapTopTyped
public import SymPlGH.Paper.Section14PlusWrapBandInnerKeyOn

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH SymPlGH.Record.Direct SymPlGH.Evaluation.Odd.Record SymPlGH.Paper.StepsDiscs

variable {n : ℕ} {S : CouponSignature n} {G : Type} {readers : Fin n → ℕ}

theorem rot_readDropKLab_heq (P : Fin n → Bool) :
    ∀ {u v : List (Fin n)} (e : Expr S u v) (ℓ : Expr.Labels G readers e),
      (∀ a ∈ readLettersOf e, P a = false) → HEq (readDropKLab P e ℓ) ℓ
  | _, _, .coupon _, _, _ => HEq.rfl
  | _, _, .id _, _, _ => HEq.rfl
  | _, _, .read a, ℓ, h => by
      change HEq (readOrIdLab (P a) a ℓ) ℓ
      rw [h a (List.mem_singleton_self _)]
      rfl
  | _, _, .comp f g, ℓ, h =>
      heq_triple_mk ℓ.1 (rot_readDropKLab_heq P f ℓ.2.1 (fun a ha => h a (List.mem_append_left _ ha)))
        (rot_readDropKLab_heq P g ℓ.2.2 (fun a ha => h a (List.mem_append_right _ ha)))
  | _, _, .tensor f g, ℓ, h =>
      heq_triple_mk ℓ.1 (rot_readDropKLab_heq P f ℓ.2.1 (fun a ha => h a (List.mem_append_left _ ha)))
        (rot_readDropKLab_heq P g ℓ.2.2 (fun a ha => h a (List.mem_append_right _ ha)))

theorem rot_cupLayerReads_of_drop {Q : ℕ → Bool} {P : Fin n → Bool} {ns : ℕ → ℕ}
    {u v : List (Fin n)} {e : Expr S u v} {ℓ : Expr.Labels G readers e}
    (h : KindDrops Q P e) (hp : ∀ a ∈ readLettersOf e, P a = false)
    (hr : CupLayerReads ns (dropReads Q e) (dropLab Q e ℓ)) :
    CupLayerReads ns e ℓ :=
  layerReads_of_eq_heq ((dropReads_eq_readDropK Q P e h).trans (readDropK_eq_self P e hp))
    ((dropLab_heq_readDropKLab Q P e ℓ h).trans (rot_readDropKLab_heq P e ℓ hp)) hr

theorem rot_bandCupLetterVals {ι : Type} {fa fb : ι → Fin n} (rc : ∀ x, Expr S [] [fa x, fb x])
    (hrc : ∀ x, readSlots (rc x) = [10,13]) :
    ∀ (Xs : List ι) (ns : ℕ → ℕ) (ν : Expr.Labels G readers (bandCupE rc Xs)),
    BandCupsReads rc Xs ns ν → ∀ i < Xs.length,
    (bandCupLetterVals rc Xs ν i).getD 10 0 = ns i ∧ (bandCupLetterVals rc Xs ν i).getD 13 0 = ns i
  | [], _, _, _, i, hi => by simp at hi
  | [x], ns, ν, h, i, hi => by
      have hi' : i = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hi)
      subst i
      change CrossAllReads (ns 0) (rc x) ν at h
      exact ⟨h 10 (by simp [hrc]), h 13 (by simp [hrc])⟩
  | x :: y :: Y, ns, ν, h, 0, _ => by
      exact ⟨h.1 10 (by simp [hrc]), h.1 13 (by simp [hrc])⟩
  | x :: y :: Y, ns, ν, h, i+1, hi =>
      rot_bandCupLetterVals rc hrc (y :: Y) (fun m => ns (m+1)) ν.2.2.2.2.2.1 h.2 i
        (Nat.lt_of_succ_lt_succ hi)


end SymPlGH.Paper.Section14Record
