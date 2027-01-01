module

public import SymPlGH.Even.Direct.RecipeAnchorsRecipe
public import SymPlGH.Even.Direct.StemBundle
public import SymPlGH.Even.Direct.CompletedRecipe
public import SymPlGH.Even.Direct.RetireOwnerTyped

/-!
# The anchored base owners

Lemma 14.34 (the strands of a recipe; Section 12) and
Lemma 14.23 (the grouping junctions are genuine cups of a concatenated word).

A recipe of occurrences, identities and caps (`Expr.OccTreeShape`) is fed (`Expr.fedRecipe_occTree`): every strand from
the end inside an occurrence of an input letter or from a place of its target reaches the start of an occurrence or a
place of its source; in particular the owner of a completed coupon (`Expr.anchoredRecipe_completedOwner`). A junction,
the genuine cup of a word beside two identities of the empty word, joins the two places of each letter of its target
(`Expr.anchoredRecipe_junction`). A table whose outputs all continue inputs is fed (`Expr.fed_coupon_inputs`), and an
enlarged strip joins the letters of its far word to those of its dual by its bends (`Expr.anchoredOn_sl`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner

namespace Expr

variable {ws : WordProgram} {listOne : ℕ → Bool} {tsrc : ℕ → ℕ → ℕ → ℕ → Option ℕ} {rail : Letter → Bool} {tl : ℕ}

/-- **A recipe of occurrences, identities and caps** (Lemma 14.34, the completed owners of the entrance): no table, no
decoder and no cup. -/
def OccTreeShape (listOne decoder : ℕ → Bool) : SymPlGH.Record.Direct.Expr → Prop
  | .coupon l _ _ => listOne l = false ∧ decoder l = false
  | .identity _ => True
  | .cup _ => False
  | .cap _ => True
  | .comp f g => OccTreeShape listOne decoder f ∧ OccTreeShape listOne decoder g
  | .tensor f g => OccTreeShape listOne decoder f ∧ OccTreeShape listOne decoder g

/-- **A recipe of occurrences, identities and caps is fed.** -/
theorem fedRecipe_occTree {decoder : ℕ → Bool} :
    ∀ r : SymPlGH.Record.Direct.Expr, OccTreeShape listOne decoder r → FedRecipe ws listOne tsrc rail tl r
  | .coupon _ _ _, h => fedRecipe_coupon_occ h.1
  | .identity w, _ => fedRecipe_identity w
  | .cup _, h => absurd h id
  | .cap w, _ => fedRecipe_cap w
  | .comp f g, h => fedRecipe_comp (fedRecipe_occTree f h.1) (fedRecipe_occTree g h.2)
  | .tensor f g, h => fedRecipe_tensor (fedRecipe_occTree f h.1) (fedRecipe_occTree g h.2)

/-- **The owner of a completed coupon is anchored** (Section 14): its two vacua and its coupon are occurrences. -/
theorem anchoredRecipe_completedOwner {lb la lc e₀ xB xA xc xIn xV w : ℕ} (hb : listOne lb = false)
    (ha : listOne la = false) (hc : listOne lc = false) :
    AnchoredRecipe ws listOne tsrc rail tl (completedOwner lb la lc e₀ xB xA xc xIn xV w) :=
  (fedRecipe_occTree (decoder := fun _ => false) _
    (by simp [completedOwner, completedMap, OccTreeShape, hb, ha, hc])).anchored_recipe

/-- **A junction is anchored** (Lemma 14.23): the two places of each letter of its cup are joined. -/
theorem anchoredRecipe_junction (e₀ w : ℕ) : AnchoredRecipe ws listOne tsrc rail tl (junctionRecipe e₀ w) :=
  anchoredRecipe_comp (fedRecipe_tensor (fedRecipe_identity e₀) (fedRecipe_identity e₀)) (anchoredRecipe_cup w)

/-! ## Tables -/

/-- **The partners of the output letters of a table.** -/
theorem joinPartner_table_in {l s t : ℕ} (hl : listOne l = true) {j i : ℕ} (hj : j < (ws.word t).length)
    (hsrc : tsrc l (ws.word s).length (ws.word t).length j = some i) (hi : i < (ws.word s).length) :
    joinPartner ws listOne tsrc (.coupon l s t) ((t, j), false) = some ((s, i), true) := by
  simp [joinPartner, hl, hj, hsrc, hi]

/-- The join partner of an output of a list-one table is its source input. -/
theorem joinPartner_table_bend {l s t : ℕ} (hl : listOne l = true) {j i : ℕ} (hj : j < (ws.word t).length)
    (hsrc : tsrc l (ws.word s).length (ws.word t).length j = some i) (hi₁ : (ws.word s).length ≤ i)
    (hi₂ : i - (ws.word s).length < (ws.word t).length) :
    joinPartner ws listOne tsrc (.coupon l s t) ((t, j), false) = some ((t, i - (ws.word s).length), false) := by
  simp [joinPartner, hl, hj, hsrc, show ¬ i < (ws.word s).length by omega, hi₂]

/-- **A table whose outputs all continue inputs is fed**: every output letter reaches the source. -/
theorem fed_coupon_inputs {l s t : ℕ} (hnd : (Expr.coupon l s t).addresses.Nodup) (hl : listOne l = true)
    (hin : ∀ j < (ws.word t).length, ∃ i < (ws.word s).length, tsrc l (ws.word s).length (ws.word t).length j = some i)
    (hT : (Expr.coupon l s t).TablesOnce ws listOne tsrc) (hC : TablesContinue ws listOne tsrc (.coupon l s t)) :
    Fed ws listOne tsrc rail tl (.coupon l s t) := by
  have hst : s ≠ t := by simpa [addresses] using hnd
  refine fed_of_other hnd hT hC fun e he _ => ?_
  rcases he with ⟨c, hc, hc1, -⟩ | he
  · simp only [recipeTriples, List.mem_singleton] at hc
    subst hc
    simp [hl] at hc1
  · obtain ⟨h1, h2, h3⟩ := mem_tgtEnds_coupon.mp he
    obtain ⟨⟨a, j⟩, b⟩ := e
    simp only at h1 h2 h3
    subst h1 h3
    obtain ⟨i, hi, hsrc⟩ := hin j h2
    refine ⟨((s, i), false), by simp [joinPartner, hl, hst], ?_, by simp,
      Or.inr (mem_srcEnds_coupon.mpr ⟨rfl, hi, rfl⟩)⟩
    exact (endLinked_flip ((a, j), true)).trans'
      ((endLinked_of_joinPartner (joinPartner_table_in hl h2 hsrc hi)).trans'
        (endLinked_flip ((s, i), true)))

/-- A list-one coupon whose outputs all have sources has its inputs fed. -/
theorem fedRecipe_coupon_inputs {l s t : ℕ} (hl : listOne l = true)
    (hin : ∀ j < (ws.word t).length, ∃ i < (ws.word s).length,
      tsrc l (ws.word s).length (ws.word t).length j = some i) :
    FedRecipe ws listOne tsrc rail tl (.coupon l s t) := by
  intro ws' r' hr hnd hT _ hC
  obtain ⟨s', t', rfl, hs, ht⟩ := wordsRel_coupon hr
  exact fed_coupon_inputs hnd hl (by rw [hs, ht]; exact hin) hT hC

/-- **An enlarged strip `Aᵛ Aᵛ A → Y Aᵛ Aᵛ A Yᵛ` is anchored** (Lemma 14.37): the letters of the far word and of its
dual are joined by the bends of the strip, and the rails continue the input letters. -/
theorem anchoredOn_sl {l s t p : ℕ} (hnd : (Expr.coupon l s t).addresses.Nodup) (hl : listOne l = true)
    (hs : (ws.word s).length = 3) (ht : (ws.word t).length = 2 * p + 3)
    (hsl : ∀ j, tsrc l 3 (2 * p + 3) j = slLetterSrc 3 (2 * p + 3) j)
    (hT : (Expr.coupon l s t).TablesOnce ws listOne tsrc) (hC : TablesContinue ws listOne tsrc (.coupon l s t)) :
    AnchoredOn ws listOne tsrc rail tl (.coupon l s t) := by
  have hst : s ≠ t := by simpa [addresses] using hnd
  refine anchoredOn_of_other hnd hT hC fun e he _ => ?_
  rcases he with ⟨c, hc, hc1, -⟩ | he
  · simp only [recipeTriples, List.mem_singleton] at hc
    subst hc
    simp [hl] at hc1
  · obtain ⟨h1, h2, h3⟩ := mem_tgtEnds_coupon.mp he
    obtain ⟨⟨a, j⟩, b⟩ := e
    simp only at h1 h2 h3
    subst h1 h3
    rw [ht] at h2
    have hsrc : tsrc l (ws.word s).length (ws.word a).length j = slLetterSrc 3 (2 * p + 3) j := by
      rw [hs, ht]; exact hsl j
    by_cases hj1 : j < p
    · -- a letter of the far word: by the bend to the letter of its dual
      have hb := joinPartner_table_bend (s := s) (t := a) hl (by rw [ht]; omega)
        (hsrc.trans (slLetterSrc_far hj1)) (by rw [hs]; omega) (by rw [hs, ht]; omega)
      rw [hs] at hb
      refine ⟨((a, 3 + (2 * p + 2 - j) - 3), true), by simp [joinPartner, hl, Ne.symm hst],
        (endLinked_flip ((a, j), true)).trans' ((endLinked_of_joinPartner hb).trans' (endLinked_flip _)), ?_,
        Or.inr (Or.inr ⟨mem_tgtEnds_coupon.mpr ⟨rfl, by rw [ht]; omega, rfl⟩,
          mem_tgtEnds_coupon.mpr ⟨rfl, by simp only; rw [ht]; omega, rfl⟩⟩)⟩
      intro h
      simp only [Prod.mk.injEq] at h
      omega
    · by_cases hj2 : j < p + 3
      · -- a rail letter: it continues an input letter
        have hb := joinPartner_table_in (s := s) (t := a) hl (by rw [ht]; omega)
          (hsrc.trans (slLetterSrc_rails (by omega) hj2)) (by rw [hs]; omega)
        refine ⟨((s, j - p), false), by simp [joinPartner, hl, hst],
          (endLinked_flip ((a, j), true)).trans' ((endLinked_of_joinPartner hb).trans' (endLinked_flip _)), by simp,
          Or.inr (Or.inl (mem_srcEnds_coupon.mpr ⟨rfl, show j - p < (ws.word s).length by rw [hs]; omega, rfl⟩))⟩
      · -- a letter of the dual far word: by the bend to the letter of the far word
        have hb := joinPartner_table_bend (s := s) (t := a) hl (by rw [ht]; omega)
          (hsrc.trans (slLetterSrc_dual (by omega) h2)) (by rw [hs]; omega) (by rw [hs, ht]; omega)
        rw [hs] at hb
        refine ⟨((a, 3 + (2 * p + 2 - j) - 3), true), by simp [joinPartner, hl, Ne.symm hst],
          (endLinked_flip ((a, j), true)).trans' ((endLinked_of_joinPartner hb).trans' (endLinked_flip _)), ?_,
          Or.inr (Or.inr ⟨mem_tgtEnds_coupon.mpr ⟨rfl, by rw [ht]; omega, rfl⟩,
            mem_tgtEnds_coupon.mpr ⟨rfl, by simp only; rw [ht]; omega, rfl⟩⟩)⟩
        intro h
        simp only [Prod.mk.injEq] at h
        omega

/-- A coupon with the strip source map is anchored. -/
theorem anchoredRecipe_sl {l s t p : ℕ} (hl : listOne l = true) (hs : (ws.word s).length = 3)
    (ht : (ws.word t).length = 2 * p + 3) (hsl : ∀ j, tsrc l 3 (2 * p + 3) j = slLetterSrc 3 (2 * p + 3) j) :
    AnchoredRecipe ws listOne tsrc rail tl (.coupon l s t) := by
  intro ws' r' hr hnd hT _ hC
  obtain ⟨s', t', rfl, hs', ht'⟩ := wordsRel_coupon hr
  exact anchoredOn_sl hnd hl (by rw [hs', hs]) (by rw [ht', ht]) hsl hT hC

/-! ## The strands from the places of the source -/

/-- No occurrence of a recipe whose occurrences read the empty word reads an input letter. -/
theorem not_occIn_of_empty {r : SymPlGH.Record.Direct.Expr}
    (h : ∀ c ∈ recipeTriples r, listOne c.1 = false → ws.word c.2.1 = []) (e : (ℕ × ℕ) × Bool) :
    ¬ OccIn ws listOne r e := by
  rintro ⟨c, hc, hl, -, hlt, -⟩
  rw [h c hc hl] at hlt
  exact Nat.not_lt_zero _ hlt

/-- Flipping an end changes it. -/
theorem flip_ne (e : (ℕ × ℕ) × Bool) : (e.1, !e.2) ≠ e := by
  intro h
  have := congrArg Prod.snd h
  cases hb : e.2 <;> simp_all

/-- **The strands from the places of the source of an identity reach its target**: the strand of a letter of an
identity is its two ends. -/
theorem srcOK_identity (w : ℕ) : SrcOK ws listOne tsrc rail tl (.identity w) := by
  refine ⟨not_occIn_of_triples rfl, fun s hs _ x hx hl hne => ?_⟩
  obtain ⟨h1, h2, h3⟩ := mem_srcEnds_identity.mp hs
  have hx' := eq_of_otherEnd (r := .identity w) (ws := ws) (listOne := listOne) (tsrc := tsrc)
    (by simp [addresses]) trivial trivial (joinPartner_identity w s) (mem_positions_of_srcEnds ws hs)
    (joinPartner_identity w _) (endLinked_flip s) (flip_ne s) hx hl hne
  rw [hx']
  exact Or.inr (Or.inr (mem_tgtEnds_identity.mpr ⟨h1, h2, by simp [h3]⟩))

/-- **A recipe all of whose source letters lie on the rails passes the strands from its source** when its
occurrences read the empty word: no strand off the rails meets its source. -/
theorem srcOK_of_rails {r : SymPlGH.Record.Direct.Expr}
    (hocc : ∀ c ∈ recipeTriples r, listOne c.1 = false → ws.word c.2.1 = [])
    (hrail : ∀ s ∈ srcEnds ws r, rail (letterOf ws s.1) = true) : SrcOK ws listOne tsrc rail tl r := by
  refine ⟨not_occIn_of_empty hocc, fun s hs hoff => ?_⟩
  have := hoff s (EndLinked.refl' s)
  rw [hrail s hs] at this
  exact absurd this (by decide)

/-- **The strands from the source of a tensor product reach starts or its boundary** when those of its factors do. -/
theorem srcOK_tensor {f g : SymPlGH.Record.Direct.Expr} (hnd : (Expr.tensor f g).addresses.Nodup)
    (hT : (Expr.tensor f g).TablesOnce ws listOne tsrc) (hC : TablesContinue ws listOne tsrc (.tensor f g))
    (hf : SrcOK ws listOne tsrc rail tl f) (hg : SrcOK ws listOne tsrc rail tl g) :
    SrcOK ws listOne tsrc rail tl (.tensor f g) := by
  have hnf := (List.nodup_append.mp hnd).1
  have hng := (List.nodup_append.mp hnd).2.1
  refine ⟨fun e he => (occIn_tensor he).elim (hf.1 e) (hg.1 e), fun s hs hoff x hx hl hne => ?_⟩
  rw [srcEnds_tensor] at hs
  rcases List.mem_append.mp hs with hsf | hsg
  · -- the other end in the first factor
    have hps := mem_positions_of_srcEnds ws hsf
    obtain ⟨b, L, hw, hbs, hb, -⟩ := exists_otherEnd hnf hT.1 hC.1
      (joinPartner_boundary ws listOne tsrc f hnf s (Or.inl hsf)) hps
    have hbl : EndLinked ws listOne tsrc f s b := endLinked_of_pairSeq L hw
    have hpb := mem_positions_of_endLinked hbl hps
    have hbc : joinPartner ws listOne tsrc (.tensor f g) b = none := by
      rw [joinPartner_tensor_of_left hnd hpb, hb]
    have hsT : s ∈ srcEnds ws (.tensor f g) := hs
    rw [eq_of_otherEnd hnd hT hC (joinPartner_boundary ws listOne tsrc _ hnd s (Or.inl hsT))
      (positions_tensor_left ws hps) hbc hbl.tensor_left hbs hx hl hne]
    rcases hf.2 s hsf (hoff.mono fun _ _ h => h.tensor_left) b hb hbl hbs with h | h | h
    · exact Or.inl (anchorEnd_of_sub (sub_tensor_left f g) h)
    · exact Or.inr (Or.inl (by rw [srcEnds_tensor]; exact List.mem_append_left _ h))
    · exact Or.inr (Or.inr (by rw [tgtEnds_tensor]; exact List.mem_append_left _ h))
  · have hps := mem_positions_of_srcEnds ws hsg
    obtain ⟨b, L, hw, hbs, hb, -⟩ := exists_otherEnd hng hT.2 hC.2
      (joinPartner_boundary ws listOne tsrc g hng s (Or.inl hsg)) hps
    have hbl : EndLinked ws listOne tsrc g s b := endLinked_of_pairSeq L hw
    have hpb := mem_positions_of_endLinked hbl hps
    have hbc : joinPartner ws listOne tsrc (.tensor f g) b = none := by
      rw [joinPartner_tensor_of_right hnd hpb, hb]
    have hsT : s ∈ srcEnds ws (.tensor f g) := hs
    rw [eq_of_otherEnd hnd hT hC (joinPartner_boundary ws listOne tsrc _ hnd s (Or.inl hsT))
      (positions_tensor_right ws hps) hbc (hbl.tensor_right hnd) hbs hx hl hne]
    rcases hg.2 s hsg (hoff.mono fun _ _ h => h.tensor_right hnd) b hb hbl hbs with h | h | h
    · exact Or.inl (anchorEnd_of_sub (sub_tensor_right f g) h)
    · exact Or.inr (Or.inl (by rw [srcEnds_tensor]; exact List.mem_append_right _ h))
    · exact Or.inr (Or.inr (by rw [tgtEnds_tensor]; exact List.mem_append_right _ h))

/-- An identity has sources in order. -/
theorem srcOKRecipe_identity (w : ℕ) : SrcOKRecipe ws listOne tsrc rail tl (.identity w) := by
  intro ws' r' hr _ _ _ _
  obtain ⟨w', rfl, -⟩ := wordsRel_identity hr
  exact srcOK_identity w'

/-- A tensor of recipes with sources in order has sources in order. -/
theorem srcOKRecipe_tensor {f g : SymPlGH.Record.Direct.Expr} (hf : SrcOKRecipe ws listOne tsrc rail tl f)
    (hg : SrcOKRecipe ws listOne tsrc rail tl g) : SrcOKRecipe ws listOne tsrc rail tl (.tensor f g) := by
  intro ws' r' hr hnd hT hTy hC
  obtain ⟨f', g', rfl, hf', hg'⟩ := wordsRel_tensor hr
  exact srcOK_tensor hnd hT hC (hf ws' f' hf' (List.nodup_append.mp hnd).1 hT.1 hTy.1 hC.1)
    (hg ws' g' hg' (List.nodup_append.mp hnd).2.1 hT.2 hTy.2 hC.2)

end Expr

end SymPlGH.Record.Direct
