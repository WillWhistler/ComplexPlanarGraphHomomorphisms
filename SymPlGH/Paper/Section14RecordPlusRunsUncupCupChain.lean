module

public import SymPlGH.Paper.Section14RecordPlusRunsUncupColour

/-!
# The colouring along the chain of cups of `fa` (Lemma 14.40, the chains)

Along a chain of cups placed on the pieces `Ys` between the ports `P1` and `P2` of an expression `X₀` (`cupSeq`), the
predicate of `UncupInv` extends cup by cup (`uncupInv_cupSeq`): after the first `k` cups the labels are those of `X₀`
with the first labels of `U`, as many as the letters of the first `k` pieces, and the same reversed, inserted at the
cut. For `Record.UncupHyps`, starting from the chaining in `r'` on the content of `fa` before the cups, labelled by its
own places, this gives a predicate on the occurrences of the content of `fa` of `r` with the labels `uncupLab`
(`Record.UncupHyps.colourA`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item

variable {P : PlusData} {Cat : PlusCatalogue P} {K : RecordKit}

/-- **The labels after one more cup**: the next labels of `U` and the same reversed are inserted in the middle. -/
theorem insL_cup_step {α : Type} (A m d : ℕ) (U V₀ : List α) (hA : A ≤ V₀.length) (hm : m + d ≤ U.length) :
    (insL A (U.take m ++ (U.take m).reverse) V₀).take (A + m) ++ (U.drop m).take d ++ ((U.drop m).take d).reverse ++
      (insL A (U.take m ++ (U.take m).reverse) V₀).drop (A + m) =
    insL A (U.take (m + d) ++ (U.take (m + d)).reverse) V₀ := by
  unfold insL
  have hM : (U.take m).length = m := by simp; omega
  have h0 : (V₀.take A).length = A := by simp; omega
  rw [List.take_add (l := U) (i := m) (j := d), List.reverse_append]
  have e : V₀.take A ++ (U.take m ++ (U.take m).reverse) ++ V₀.drop A =
      (V₀.take A ++ U.take m) ++ ((U.take m).reverse ++ V₀.drop A) := by simp
  rw [e, List.take_left' (by simp [h0, hM]), List.drop_left' (by simp [h0, hM])]
  simp only [List.append_assoc]

theorem pLen_take_succ {ws : WordProgram} {Ys : List (ℕ × Bool)} {k : ℕ} (hk : k < Ys.length) :
    Cat.pLen ws (Ys.take (k + 1)) = Cat.pLen ws (Ys.take k) + (portWordAt (Cat.plusProgram ws) (Ys.getD k (0, false))).length := by
  rw [take_succ_getD' Ys k (0, false) hk, pLen_append]
  simp [PlusCatalogue.pLen, PlusCatalogue.plen]

theorem uncup_pLen_take_le {ws : WordProgram} (Ys : List (ℕ × Bool)) (k : ℕ) :
    Cat.pLen ws (Ys.take k) ≤ Cat.pLen ws Ys := by
  conv_rhs => rw [← List.take_append_drop k Ys]
  rw [pLen_append]; omega

section Seq

variable {ws : WordProgram} {Q n : ℕ} {X₀ : CExpr P.R.signature} {Base : OccBlock → Prop}
  {colour : (ℕ → ℕ × ℕ) → Prop}

/-- **The predicate extends along a chain of cups.** -/
theorem uncupInv_cupSeq (hcol : ∀ J J', (∀ p < n, J p = J' p) → (colour J ↔ colour J'))
    (hn : Cat.qLen ws Q = n) (hn0 : 0 < n) {P1 Ys P2 : List (ℕ × Bool)} {U V₀ : List (ℕ × ℕ)}
    (hU : U.length = Cat.pLen ws Ys) (hV₀ : V₀.length = Cat.pLen ws P1 + Cat.pLen ws P2) {χ₀ : OccBlock → Prop}
    (I₀ : UncupInv Cat ws Q n X₀ Base colour X₀ V₀ χ₀) :
    ∀ k ≤ Ys.length, ∃ χ, UncupInv Cat ws Q n X₀ Base colour (Cat.chainE ws X₀ (cupSeq P1 Ys P2 k))
      (insL (Cat.pLen ws P1) (U.take (Cat.pLen ws (Ys.take k)) ++ (U.take (Cat.pLen ws (Ys.take k))).reverse) V₀) χ := by
  intro k
  induction k with
  | zero =>
    intro _
    refine ⟨χ₀, ?_⟩
    have e1 : Cat.chainE ws X₀ (cupSeq P1 Ys P2 0) = X₀ := by simp [cupSeq, PlusCatalogue.chainE]
    have e2 : insL (Cat.pLen ws P1) (U.take (Cat.pLen ws (Ys.take 0)) ++ (U.take (Cat.pLen ws (Ys.take 0))).reverse)
        V₀ = V₀ := by simp [insL, PlusCatalogue.pLen]
    rw [e1, e2]; exact I₀
  | succ k ih =>
    intro hk
    obtain ⟨χ, I⟩ := ih (by omega)
    have hm := pLen_take_succ (Cat := Cat) (ws := ws) (Ys := Ys) (k := k) (by omega)
    have hle := uncup_pLen_take_le (Cat := Cat) (ws := ws) Ys (k + 1)
    have hle' := uncup_pLen_take_le (Cat := Cat) (ws := ws) Ys k
    obtain ⟨χ', I'⟩ := uncupInv_cupStep hcol hn hn0 I
      (PlusCatalogue.leafCount_le_chainE X₀ _) (P1 ++ Ys.take k) (dualPorts (Ys.take k) ++ P2) (Ys.getD k (0, false))
      (by
        rw [length_insL (by omega), List.length_append, List.length_reverse, List.length_take, pLen_append,
          pLen_append, pLen_dualPorts, hV₀]
        omega)
      ((U.drop (Cat.pLen ws (Ys.take k))).take (portWordAt (Cat.plusProgram ws) (Ys.getD k (0, false))).length)
      (by simp only [List.length_take, List.length_drop]; omega)
    refine ⟨χ', ?_⟩
    rw [chainE_cupSeq_succ, hm, ← insL_cup_step _ _ _ U V₀ (by omega) (by omega), ← pLen_append]
    exact I'

end Seq

namespace Record.UncupHyps

variable {r r' : Record} {fa fW : ℕ} {lo : Bool} {Pre Mv Rest Pw Qw : List RItem} {Ks : List (ℕ × ℕ × Bool)}
  {s : List Item × List Item} {pn : List ℕ}
  (H : Record.UncupHyps Cat K r r' fa fW lo Pre Mv Rest Pw Qw Ks s pn)
include H

/-- **The colouring of the content of `fa` of `r`**: a predicate on its occurrences of `q` that is the chaining to
`B₀` in `r'` at the occurrences of the content before the cups, the same at the two ends of every step, and the colour
of the labels at every occurrence standing at the target. -/
theorem colourA {q : ℕ} (hq : q < r'.program.length) (hpos : 0 < Record.itemLen Cat r' q) (B₀ : WBlock) :
    ∃ χ, UncupInv Cat r.program (Cat.flatAddr r.program q) (Record.itemLen Cat r' q) (Record.tagF Cat K r' fa)
      (fun B => Record.WChainLinked Cat K r' q B₀ (.content fa B)) (uncupColour Cat K r' q B₀)
      (Record.tagF Cat K r fa) (uncupLab Cat r fa fW lo Pre Mv Rest Pw) χ := by
  have hn : Cat.qLen r.program (Cat.flatAddr r.program q) = Record.itemLen Cat r' q := by
    rw [itemLen_eq_qLen hq, H.prog]
  have hcol : ∀ J J', (∀ p < Record.itemLen Cat r' q, J p = J' p) →
      (uncupColour Cat K r' q B₀ J ↔ uncupColour Cat K r' q B₀ J') := fun J J' h => uncupColour_congr h
  -- the base: the content of `fa` before the cups, labelled by its own places
  set V₀ := (List.range ((Record.itemSlots Cat r Pre).length + (Record.itemSlots Cat r Rest).length)).map
    fun j => (fa, j) with hV₀
  have I₀ : UncupInv Cat r.program (Cat.flatAddr r.program q) (Record.itemLen Cat r' q) (Record.tagF Cat K r' fa)
      (fun B => Record.WChainLinked Cat K r' q B₀ (.content fa B)) (uncupColour Cat K r' q B₀)
      (Record.tagF Cat K r' fa) V₀ (fun B => Record.WChainLinked Cat K r' q B₀ (.content fa B)) := by
    refine ⟨fun B _ => Iff.rfl, fun B B' hB hB' hs => ?_, fun B j J hB hJ => ?_⟩
    · have hst : Record.WChainLinked Cat K r' q (.content fa B) (.content fa B') := by
        refine Relation.EqvGen.rel _ _ ⟨⟨H.hfa', ?_⟩, ⟨H.hfa', ?_⟩, rfl, ?_⟩
        · rw [H.prog]; exact hB
        · rw [H.prog]; exact hB'
        · rw [H.prog]; exact hs
      exact ⟨fun h => Relation.EqvGen.trans _ _ _ h hst, fun h => Relation.EqvGen.trans _ _ _ h
        (Relation.EqvGen.symm _ _ hst)⟩
    · have hhit : uncupHits Cat K r' q J (.content fa B) := by
        refine ⟨⟨H.hfa', by rw [H.prog]; exact hB⟩, fun p hp => ?_⟩
        obtain ⟨e1, e2⟩ := hJ p hp
        rw [hV₀, List.getElem?_map] at e2
        cases hjp : (List.range ((Record.itemSlots Cat r Pre).length + (Record.itemSlots Cat r Rest).length))[j p]? with
        | none => rw [hjp] at e2; cases e2
        | some i =>
          rw [hjp] at e2
          obtain ⟨hlt, hget⟩ := List.getElem?_eq_some_iff.mp hjp
          rw [List.getElem_range] at hget
          simp only [Option.map_some, Option.some.injEq] at e2
          have hJp : J p = (fa, j p) := by rw [← e2, hget]
          refine ⟨by rw [hJp]; exact H.hfa', ?_⟩
          show fa = (J p).1 ∧ (Record.tgtF Cat K r' (J p).1)[(J p).2]? = some _
          rw [hJp]
          refine ⟨rfl, ?_⟩
          unfold Record.tgtF
          rw [H.prog]
          exact e1
      exact (uncupColour_iff hq hpos H.keyNode hhit).symm
  have hU : (uncupU lo fW (Record.itemSlots Cat r Pw).length (Record.itemSlots Cat r Mv).length).length =
      Cat.pLen r.program (Cat.ports r.program (fwdItems pn)) := by rw [length_uncupU, H.hL]
  have hV₀l : V₀.length = Cat.pLen r.program (Cat.ports r.program s.1) +
      Cat.pLen r.program (Cat.ports r.program s.2) := by
    rw [hV₀, List.length_map, List.length_range, H.hA, H.hRest]
  obtain ⟨χ, I⟩ := uncupInv_cupSeq hcol hn hpos hU hV₀l I₀ _ le_rfl
  refine ⟨χ, ?_⟩
  rw [List.take_length, ← hU, List.take_length, H.hA, ← cupDatas_eq_cupSeq, ← H.tagA] at I
  exact I

end Record.UncupHyps

end SymPlGH.Paper.Section14Record
