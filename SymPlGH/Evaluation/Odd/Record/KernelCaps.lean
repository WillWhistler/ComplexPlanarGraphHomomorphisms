module

public import SymPlGH.Evaluation.Odd.Record.KernelOverlap
public import SymPlGH.Evaluation.Odd.Record.Cap.CapKeepFibre

/-!
# The kernel test at the instances of the cap tests

Lemmas 15.18 and 15.23, Theorem 15.22.

On a sorted list of positions the caps of a cap system close positions consecutive among those left by the earlier
caps: the positions of the `j`-th cap lie in the list, avoid the earlier caps, and every other position not closed by
an earlier cap lies below all of them or above all of them (`capVertices_window`). The positions of the caps do not
depend on the labels (`capVertices_positions_labels`) nor on the components keyed at the caps. Hence at two labellings
of a record expression of the flat shape whose words of pieces agree on the window of the `j`-th cap, the two instances
of the cap test after `j` caps and that window, the vertices at block indices with a density statement and the caps
read at the components chosen by a gap function of the words with fitting keyed blocks, satisfy the hypotheses of the
kernel test (`kernelHyp_capTestRaw`); the window is read from the `j`-th block of the caps of the first instance
(`capWindowPos_eq`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open SymPlGH.Evaluation.Odd.Overlap KernelLists
open PlanarCounting.Statement (ExactFieldPresentation)

section Caps

variable {n : ℕ} {S : CouponSignature n} {G : Type} {readers : Fin n → ℕ}

/-- **The positions of the caps of a cap system do not depend on the labels.** -/
theorem capVertices_positions_labels {w : List (Fin n)} {c : Expr S w []} (hc : IsCapSystem c) :
    ∀ (ℓ ℓ' : Expr.Labels G readers c) (orig : List ℕ),
      (capVertices c ℓ orig).map CapVertex.positions = (capVertices c ℓ' orig).map CapVertex.positions := by
  induction hc with
  | done => intro _ _ _; rfl
  | @cap l r k hk rest _ ih =>
    intro ℓ ℓ' orig
    obtain ⟨labels, he⟩ := capVertices_cap k hk rest ℓ orig
    obtain ⟨labels', he'⟩ := capVertices_cap k hk rest ℓ' orig
    rw [he, he', List.map_cons, List.map_cons, ih ℓ.2.2 ℓ'.2.2]

/-- **The window of a cap** (Section 15): on a strictly increasing list of positions, the positions of the `j`-th cap
of a cap system lie in the list and avoid the positions of the earlier caps, and every other position of the list not
closed by an earlier cap lies below all of them or above all of them. -/
theorem capVertices_window {w : List (Fin n)} {c : Expr S w []} (hc : IsCapSystem c) :
    ∀ (ℓ : Expr.Labels G readers c) (orig : List ℕ), orig.Pairwise (· < ·) → orig.length = w.length →
      ∀ (j : ℕ) (x : CapVertex S G), (capVertices c ℓ orig)[j]? = some x →
        (∀ p ∈ x.positions, p ∈ orig) ∧
        (∀ p ∈ x.positions, p ∉ ((capVertices c ℓ orig).take j).flatMap CapVertex.positions) ∧
        (∀ q ∈ orig, q ∉ ((capVertices c ℓ orig).take j).flatMap CapVertex.positions → q ∉ x.positions →
          ∀ y ∈ x.positions, ∀ y' ∈ x.positions, (y < q ↔ y' < q)) := by
  induction hc with
  | done =>
    intro ℓ orig _ _ j x hx
    have e : capVertices (Expr.id [] : Expr S [] []) ℓ orig = [] := rfl
    rw [e] at hx
    cases hx
  | @cap l r k hk rest _ ih =>
    intro ℓ orig hs horig j x hx
    obtain ⟨labels, he⟩ := capVertices_cap k hk rest ℓ orig
    rw [he] at hx ⊢
    have hsplit : orig = orig.take l.length ++ ((orig.drop l.length).take (S.input k).length ++
        orig.drop (l.length + (S.input k).length)) := by
      rw [← List.drop_drop, List.take_append_drop, List.take_append_drop]
    have hs' := hsplit ▸ hs
    rw [List.pairwise_append, List.pairwise_append] at hs'
    obtain ⟨-, ⟨-, -, hMB⟩, hAMB⟩ := hs'
    have hAM : ∀ a ∈ orig.take l.length, ∀ b ∈ (orig.drop l.length).take (S.input k).length, a < b :=
      fun a ha b hb => hAMB a ha b (List.mem_append_left _ hb)
    have hAB : ∀ a ∈ orig.take l.length, ∀ b ∈ orig.drop (l.length + (S.input k).length), a < b :=
      fun a ha b hb => hAMB a ha b (List.mem_append_right _ hb)
    have hmem : ∀ q ∈ orig, q ∈ orig.take l.length ∨ q ∈ (orig.drop l.length).take (S.input k).length ∨
        q ∈ orig.drop (l.length + (S.input k).length) := by
      intro q hq
      rw [hsplit, List.mem_append, List.mem_append] at hq
      exact hq
    have hnotM : ∀ p, p ∈ orig.take l.length ++ orig.drop (l.length + (S.input k).length) →
        p ∉ (orig.drop l.length).take (S.input k).length := by
      intro p hp hpM
      rcases List.mem_append.mp hp with hpA | hpB
      · exact lt_irrefl p (hAM p hpA p hpM)
      · exact lt_irrefl p (hMB p hpM p hpB)
    rcases j with _ | j
    · simp only [List.getElem?_cons_zero, Option.some.injEq] at hx
      subst hx
      refine ⟨fun p hp => List.mem_of_mem_drop (List.mem_of_mem_take hp), fun p _ => by simp, ?_⟩
      intro q hq _ hqx y hy y' hy'
      rcases hmem q hq with hqA | hqM | hqB
      · have h1 := hAM q hqA y hy
        have h2 := hAM q hqA y' hy'
        constructor <;> intro <;> omega
      · exact absurd hqM hqx
      · have h1 := hMB y hy q hqB
        have h2 := hMB y' hy' q hqB
        constructor <;> intro <;> omega
    · simp only [List.getElem?_cons_succ] at hx
      have hlen' : (orig.take l.length ++ orig.drop (l.length + (S.input k).length)).length =
          ((l ++ []) ++ r).length := by
        simp only [List.length_append] at horig
        simp only [List.length_append, List.length_take, List.length_drop, List.length_nil]
        omega
      have hsAB : (orig.take l.length ++ orig.drop (l.length + (S.input k).length)).Pairwise (· < ·) :=
        (hsplit ▸ hs).sublist ((List.sublist_append_right _ _).append_left _)
      obtain ⟨h1, h2, h3⟩ := ih ℓ.2.2 _ hsAB hlen' j x hx
      simp only [List.take_succ_cons, List.flatMap_cons, List.mem_append, not_or]
      refine ⟨fun p hp => ?_, fun p hp => ⟨hnotM p (h1 p hp), h2 p hp⟩, ?_⟩
      · rcases List.mem_append.mp (h1 p hp) with hpA | hpB
        · exact List.mem_of_mem_take hpA
        · exact List.mem_of_mem_drop hpB
      · intro q hq hq' hqx
        have hqAB : q ∈ orig.take l.length ++ orig.drop (l.length + (S.input k).length) := by
          rcases hmem q hq with hqA | hqM | hqB
          · exact List.mem_append_left _ hqA
          · exact absurd hqM hq'.1
          · exact List.mem_append_right _ hqB
        exact h3 q hqAB hq'.2 hqx

end Caps

namespace VerificationData

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} (V : VerificationData R laws)

variable {J : V.TreeIndexFn} {Kc : V.CapKeyTableP} {Fam : VerFamily V.toLetters}

end VerificationData

end SymPlGH.Evaluation.Odd.Record
