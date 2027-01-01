module

public import SymPlGH.Even.Direct.RouteEntry.RouteEntryTD
public import SymPlGH.Evaluation.Summation.TupleRecoding

/-!
# The support of the record of the text at its live labellings

Lemmas 14.34 and 14.36.

* `blockRecord_ne_zero_iff_of_eq`: the block record of a coded record that is a function of the list of the codes does
  not vanish exactly at the tuples of a domain containing its support where that function does not vanish at the list
  of their codes, when the decoders are injective and every tuple of the domain decodes;
* `marginal_support_iff_live`: **the block record of the marginal of the record of the text does not vanish exactly at
  the tuples of such a domain whose list of codes lies in the domain of the entry and whose live labelling has a
  nonzero record**, the marginal being the record of the live labelling on the domain of the entry and `0` off it
  (`routeMarginal_eq_live`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Record.Direct (CExpr CompressedExpansion OExpr)
open SymPlGH.Evaluation.Summation (marginal blockRecord Decodes)

section Blocks

variable {K : Type} [Zero K]

/-- **The support of a block record of a function of the list of the codes**: where the coded record at a tuple of
codes is `G` at their list, the decoders are injective, every tuple of `Dt` decodes, the support lies in `Dt`, and
`decL` lists the codes of every decoded tuple. -/
theorem blockRecord_ne_zero_iff_of_eq {m D' d : ℕ} (s : Fin m → ℕ) (β : ∀ j, Fin D' → Option (Fin (s j) → Fin d))
    (inj : ∀ j a a' x, β j a = some x → β j a' = some x → a = a') (F : (Fin m → Fin D') → K)
    (G : List (Fin D') → K) (hF : ∀ y, F y = G (List.ofFn y)) (Dt : (Fin (∑ j, s j) → Fin d) → Prop)
    (hdec : ∀ t, Dt t → ∃ y, Decodes s β y t) (hsupp : ∀ t, blockRecord s β F t ≠ 0 → Dt t)
    (decL : (Fin (∑ j, s j) → Fin d) → List (Fin D')) (hdecL : ∀ t y, Decodes s β y t → decL t = List.ofFn y)
    (t : Fin (∑ j, s j) → Fin d) : blockRecord s β F t ≠ 0 ↔ Dt t ∧ G (decL t) ≠ 0 := by
  have key : ∀ y, Decodes s β y t → blockRecord s β F t = F y := by
    intro y hy
    have ex : ∃ y', Decodes s β y' t := ⟨y, hy⟩
    unfold blockRecord
    rw [dite_eq_left ex]
    congr 1
    exact (Classical.choose_spec ex).unique inj hy
  constructor
  · intro h
    have hD := hsupp t h
    obtain ⟨y, hy⟩ := hdec t hD
    rw [key y hy, hF y, ← hdecL t y hy] at h
    exact ⟨hD, h⟩
  · rintro ⟨hD, hg⟩
    obtain ⟨y, hy⟩ := hdec t hD
    rw [key y hy, hF y, ← hdecL t y hy]
    exact hg

end Blocks

section Marginal

variable {L : ExactFieldPresentation} {R : RecordDatum L} {n : ℕ} {S : CouponSignature n} {readers : Fin n → ℕ}
  {d : ℕ} (code : R.Perms ↪ Fin d) (ws : SymPlGH.Record.Direct.WordProgram) (hrL : ∀ a, readers a ≤ d)
  {X : CompressedExpansion S}

open Classical in
/-- **The support of the block record of the marginal of the record of the text** (Lemmas 14.34 and 14.36):
the tuples of a domain `Dt` containing the support, every tuple of which decodes, whose list of codes lies in the domain
`Dom` of the entry and whose live labelling `ℓL` has a nonzero record; the marginal is the record of the live labelling
on `Dom` and `0` off it (`routeMarginal_eq_live`, every hypothesis read at the list of the codes). -/
theorem marginal_support_iff_live {c : CExpr S} {e : OExpr S [] []} {ps : List ℕ}
    (hE : CExpr.expandVars X ws c = some (⟨[], [], e⟩, ps)) (rec : Expr.Labels R.Perms readers e → L.K)
    (cons : Expr.Labels R.Perms readers e → Prop) (qs : List ℕ) (Dom : List (Fin d) → Prop)
    (ℓL : List (Fin d) → Expr.Labels R.Perms readers e) (τL : List (Fin d) → List (Fin d))
    (hcons : ∀ ℓ, rec ℓ ≠ 0 → cons ℓ)
    (huniq : ∀ (z : Fin ps.length → Fin d) (ℓ ℓ' : Expr.Labels R.Perms readers e), cons ℓ → cons ℓ' →
      Agrees code hrL e ℓ ps (List.ofFn z) → Agrees code hrL e ℓ' ps (List.ofFn z) →
      Agrees code hrL e ℓ qs (τL (List.ofFn z)) → Agrees code hrL e ℓ' qs (τL (List.ofFn z)) → ℓ = ℓ')
    (hoff : ∀ z : Fin ps.length → Fin d, ¬ Dom (List.ofFn z) →
      ∑ ℓ, (if Agrees code hrL e ℓ ps (List.ofFn z) then rec ℓ else 0) = 0)
    (hdef : ∀ z : Fin ps.length → Fin d, Dom (List.ofFn z) → cons (ℓL (List.ofFn z)) ∧
      Agrees code hrL e (ℓL (List.ofFn z)) ps (List.ofFn z) ∧
        Agrees code hrL e (ℓL (List.ofFn z)) qs (τL (List.ofFn z)))
    (hlive : ∀ z : Fin ps.length → Fin d, Dom (List.ofFn z) → ∀ ℓ, cons ℓ → Agrees code hrL e ℓ ps (List.ofFn z) →
      rec ℓ ≠ 0 → Agrees code hrL e ℓ qs (τL (List.ofFn z)))
    {s : Fin ps.length → ℕ} {q : ℕ} (β : ∀ j, Fin d → Option (Fin (s j) → Fin q))
    (inj : ∀ j a a' x, β j a = some x → β j a' = some x → a = a') (Dt : (Fin (∑ j, s j) → Fin q) → Prop)
    (hdec : ∀ t, Dt t → ∃ y, Decodes s β y t)
    (hsupp : ∀ t, blockRecord s β (marginal (CExpr.selectOf X ws hE) (Expr.tupleRecord code rec)) t ≠ 0 → Dt t)
    (decL : (Fin (∑ j, s j) → Fin q) → List (Fin d)) (hdecL : ∀ t y, Decodes s β y t → decL t = List.ofFn y)
    (t : Fin (∑ j, s j) → Fin q) :
    blockRecord s β (marginal (CExpr.selectOf X ws hE) (Expr.tupleRecord code rec)) t ≠ 0 ↔
      Dt t ∧ Dom (decL t) ∧ rec (ℓL (decL t)) ≠ 0 := by
  rw [blockRecord_ne_zero_iff_of_eq s β inj _ (fun l => if Dom l then rec (ℓL l) else 0)
    (fun y => routeMarginal_eq_live code ws hrL hE rec cons qs (τL (List.ofFn y)) y (ℓL (List.ofFn y)) hcons
      (huniq y) (Dom (List.ofFn y)) (hoff y) (hdef y) (hlive y)) Dt hdec hsupp decL hdecL t]
  by_cases hD : Dom (decL t)
  · simp only [hD, ite_true, true_and]
  · simp only [hD, ite_false, ne_eq, not_true_eq_false, and_false, false_and]

end Marginal

end SymPlGH.Evaluation.Odd.Record
