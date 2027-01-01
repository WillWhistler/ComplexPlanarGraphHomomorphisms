module

public import SymPlGH.Even.Direct.RecipeAnchorsBase

/-!
# Composites whose first arm turns strands back

Lemmas 14.20 and 14.23 (the rotation of a port snakes its word around the map) and
Lemma 14.34.

A composite of two anchored recipes is anchored when the second arm has no occurrence of an input letter and its
strands off the rails from those places of its source that the first arm turns back to another place of its target
reach starts or places of its boundary (`Expr.anchoredOn_comp_bounce`): a strand from any other place of its source
crosses into the first arm and ends there, at a start or a place of the source, and meets no needy end. The strands of a
composite from the places of its source reach starts or places of its boundary when those of both arms do and the first
arm is fed (`Expr.srcOK_comp`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner

namespace Expr

variable {ws : WordProgram} {listOne : ℕ → Bool} {tsrc : ℕ → ℕ → ℕ → ℕ → Option ℕ} {rail : Letter → Bool} {tl : ℕ}

/-- **The strands from the places of the source reach starts or places of the boundary**, read off one other end. -/
theorem srcOK_of_other {r : SymPlGH.Record.Direct.Expr} (hnd : r.addresses.Nodup)
    (hT : r.TablesOnce ws listOne tsrc) (hC : TablesContinue ws listOne tsrc r) (hocc : ∀ e, ¬ OccIn ws listOne r e)
    (h : ∀ s ∈ srcEnds ws r, OffRails ws listOne tsrc rail r s →
      ∃ x, joinPartner ws listOne tsrc r x = none ∧ EndLinked ws listOne tsrc r s x ∧ x ≠ s ∧
        (AnchorEnd ws listOne tl r x ∨ x ∈ srcEnds ws r ∨ x ∈ tgtEnds ws r)) :
    SrcOK ws listOne tsrc rail tl r := by
  refine ⟨hocc, fun s hs hoff y hy hl hne => ?_⟩
  obtain ⟨x, hx, hxl, hxs, hxa⟩ := h s hs hoff
  rw [eq_of_otherEnd hnd hT hC (joinPartner_boundary ws listOne tsrc r hnd s (Or.inl hs))
    (mem_positions_of_srcEnds ws hs) hx hxl hxs hy hl hne]
  exact hxa

/-- **The places of the source of the second arm the first arm turns back**: such a place faces a place of the target
of the first arm whose strand there reaches another place of its target; from it every strand of the second arm off
the rails reaches a start or a place of the boundary. -/
def BounceOK (ws : WordProgram) (listOne : ℕ → Bool) (tsrc : ℕ → ℕ → ℕ → ℕ → Option ℕ) (rail : Letter → Bool)
    (tl : ℕ) (f g : SymPlGH.Record.Direct.Expr) : Prop :=
  ∀ s ∈ srcEnds ws g, ∀ t ∈ tgtEnds ws f, joinPartner ws listOne tsrc (.comp f g) t = some s →
    (∃ t' ∈ tgtEnds ws f, t' ≠ t ∧ EndLinked ws listOne tsrc f t t') →
    OffRails ws listOne tsrc rail g s → ∀ x, joinPartner ws listOne tsrc g x = none →
      EndLinked ws listOne tsrc g s x → x ≠ s → AnchorEnd ws listOne tl g x ∨ x ∈ srcEnds ws g ∨ x ∈ tgtEnds ws g

section Compose

variable {f g : SymPlGH.Record.Direct.Expr} (hnd : (Expr.comp f g).addresses.Nodup)
  (hT : (Expr.comp f g).TablesOnce ws listOne tsrc) (hTy : (Expr.comp f g).Typed ws)
  (hC : TablesContinue ws listOne tsrc (.comp f g))

include hnd hT hTy hC in
/-- **A composite with an anchored first arm is anchored** when its second arm is anchored, has no occurrence of an
input letter, and its strands off the rails from the places of its source turned back by the first arm reach starts or
places of its boundary. -/
theorem anchoredOn_comp_bounce (hf : AnchoredOn ws listOne tsrc rail tl f) (hg : AnchoredOn ws listOne tsrc rail tl g)
    (hocc : ∀ e, ¬ OccIn ws listOne g e) (hb : BounceOK ws listOne tsrc rail tl f g) :
    AnchoredOn ws listOne tsrc rail tl (.comp f g) := by
  have hnf := (List.nodup_append.mp hnd).1
  have hng := (List.nodup_append.mp hnd).2.1
  intro e he hoff e' he' hl hne
  have hpe := positions_of_needy he
  have hpe' : e'.1 ∈ positions ws (.comp f g) := mem_positions_of_endLinked hl hpe
  have hoffR : OffRails ws listOne tsrc rail (.comp f g) e := hoff
  have huniq : ∀ c, joinPartner ws listOne tsrc (.comp f g) c = none → EndLinked ws listOne tsrc (.comp f g) e c →
      c = e ∨ c = e' := by
    intro c hc hec
    obtain ⟨b, -, -, -, -, hu⟩ := exists_otherEnd hnd hT hC (joinPartner_of_needy hnd he) hpe
    rcases hu e' he' hl with h | h
    · exact absurd h hne
    · rw [h]
      exact hu c hc hec
  rcases he with he | he
  · rcases occIn_comp he with hef | heg
    · obtain ⟨x, hx, hxl, hxe, hxa⟩ := AnchoredOn.other hf hnf hT.1 hC.1 (Or.inl hef)
        (hoffR.mono fun _ _ h => h.comp_left)
      have hpx := mem_positions_of_endLinked hxl (positions_of_occIn hef)
      rcases hxa with hxa | hxs | ⟨het, -⟩
      · have hxc : joinPartner ws listOne tsrc (.comp f g) x = none :=
          free_comp_left hnd hpx (anchorEnd_not_boundary hnf hxa).2 hx
        rcases huniq x hxc hxl.comp_left with h | h
        · exact absurd h hxe
        · rw [← h]
          exact Or.inl (anchorEnd_of_sub (sub_comp_left f g) hxa)
      · have hxc : joinPartner ws listOne tsrc (.comp f g) x = none :=
          free_comp_left hnd hpx (srcEnds_tgtEnds_disjoint ws f hnf x hxs) hx
        rcases huniq x hxc hxl.comp_left with h | h
        · exact absurd h hxe
        · rw [← h]
          exact Or.inr (Or.inl hxs)
      · exact absurd het (occIn_not_boundary hnf hef).2
    · exact absurd heg (hocc e)
  · have heg : e ∈ tgtEnds ws g := he
    have hpeg : e.1 ∈ positions ws g := mem_positions_of_tgtEnds ws heg
    rcases positions_comp hpe' with hpf | hpg
    · have hnt : e' ∉ tgtEnds ws f := fun h => not_free_of_tgt (listOne := listOne) (tsrc := tsrc) hnd hTy h he'
      have hef' : joinPartner ws listOne tsrc f e' = none := by
        rw [← joinPartner_comp_of_left hnd hpf hnt]
        exact he'
      obtain ⟨c, L, hw, hce', hc, -⟩ := exists_otherEnd hnf hT.1 hC.1 hef' hpf
      have hcl : EndLinked ws listOne tsrc f e' c := endLinked_of_pairSeq L hw
      have hpc : c.1 ∈ positions ws f := mem_positions_of_endLinked hcl hpf
      by_cases hct : c ∈ tgtEnds ws f
      · have hoffc : OffRails ws listOne tsrc rail f c :=
          (hoffR.of_linked (hl.trans' hcl.comp_left)).mono fun _ _ h => h.comp_left
        rcases hf c (Or.inr hct) hoffc e' hef' hcl.symm' (Ne.symm hce') with h | h | ⟨-, h⟩
        · exact Or.inl (anchorEnd_of_sub (sub_comp_left f g) h)
        · exact Or.inr (Or.inl h)
        · exact absurd h hnt
      · have hcc : joinPartner ws listOne tsrc (.comp f g) c = none := free_comp_left hnd hpc hct hc
        rcases huniq c hcc (hl.trans' hcl.comp_left) with h | h
        · rw [h] at hpc
          exact absurd (disjoint_positions_append ws hnd hpc hpeg) id
        · exact absurd h hce'
    · have hns : e' ∉ srcEnds ws g := fun h => not_free_of_src (listOne := listOne) (tsrc := tsrc) hnd hT hTy h he'
      have heg' : joinPartner ws listOne tsrc g e' = none := by
        rw [← joinPartner_comp_of_right hnd hpg hns]
        exact he'
      obtain ⟨c, L, hw, hce', hc, -⟩ := exists_otherEnd hng hT.2 hC.2 heg' hpg
      have hcl : EndLinked ws listOne tsrc g e' c := endLinked_of_pairSeq L hw
      have hpc : c.1 ∈ positions ws g := mem_positions_of_endLinked hcl hpg
      by_cases hcs : c ∈ srcEnds ws g
      · have hoffc : OffRails ws listOne tsrc rail g c :=
          (hoffR.of_linked (hl.trans' (hcl.comp_right hnd))).mono fun _ _ h => h.comp_right hnd
        obtain ⟨t, htm, ht⟩ := exists_mid_of_src (listOne := listOne) (tsrc := tsrc) hnd hTy hcs
        by_cases hbounce : ∃ t' ∈ tgtEnds ws f, t' ≠ t ∧ EndLinked ws listOne tsrc f t t'
        · rcases hb c hcs t htm ht hbounce hoffc e' heg' hcl.symm' (Ne.symm hce') with h | h | h
          · exact Or.inl (anchorEnd_of_sub (sub_comp_right f g) h)
          · exact absurd h hns
          · exact Or.inr (Or.inr ⟨heg, h⟩)
        · -- the strand of the first arm from the facing place ends off its target, so the strand meets no needy end
          exfalso
          have htf : joinPartner ws listOne tsrc f t = none :=
            joinPartner_boundary ws listOne tsrc f hnf t (Or.inr htm)
          have hpt : t.1 ∈ positions ws f := mem_positions_of_tgtEnds ws htm
          obtain ⟨d, L', hw', hdt, hd, -⟩ := exists_otherEnd hnf hT.1 hC.1 htf hpt
          have hdl : EndLinked ws listOne tsrc f t d := endLinked_of_pairSeq L' hw'
          have hpd : d.1 ∈ positions ws f := mem_positions_of_endLinked hdl hpt
          by_cases hdt' : d ∈ tgtEnds ws f
          · exact hbounce ⟨d, hdt', hdt, hdl⟩
          · have hdc : joinPartner ws listOne tsrc (.comp f g) d = none := free_comp_left hnd hpd hdt' hd
            have hed : EndLinked ws listOne tsrc (.comp f g) e d :=
              ((hl.trans' (hcl.comp_right hnd)).trans' (endLinked_of_joinPartner ht).symm').trans' hdl.comp_left
            rcases huniq d hdc hed with h | h
            · rw [h] at hpd
              exact disjoint_positions_append ws hnd hpd hpeg
            · rw [h] at hpd
              exact disjoint_positions_append ws hnd hpd hpg
      · have hcc : joinPartner ws listOne tsrc (.comp f g) c = none := free_comp_right hnd hpc hcs hc
        rcases huniq c hcc (hl.trans' (hcl.comp_right hnd)) with h | h
        · subst h
          rcases hg c (Or.inr heg) (hoffR.mono fun _ _ h => h.comp_right hnd) e' heg' hcl.symm' hne with
            h | h | ⟨-, h⟩
          · exact Or.inl (anchorEnd_of_sub (sub_comp_right f g) h)
          · exact absurd h hns
          · exact Or.inr (Or.inr ⟨heg, h⟩)
        · exact absurd h hce'

include hnd hT hTy hC in
/-- **The strands of a composite from the places of its source reach starts or places of its boundary** when those of
both arms do and the first arm is fed. -/
theorem srcOK_comp (hf : SrcOK ws listOne tsrc rail tl f) (hg : SrcOK ws listOne tsrc rail tl g)
    (hfed : Fed ws listOne tsrc rail tl f) : SrcOK ws listOne tsrc rail tl (.comp f g) := by
  have hnf := (List.nodup_append.mp hnd).1
  have hng := (List.nodup_append.mp hnd).2.1
  refine ⟨fun e he => ?_, fun s hs hoff e' he' hl hne => ?_⟩
  · rcases occIn_comp he with h | h
    · exact hf.1 e h
    · exact hg.1 e h
  have hsf : s ∈ srcEnds ws f := hs
  have hps : s.1 ∈ positions ws f := mem_positions_of_srcEnds ws hsf
  have hps' : s.1 ∈ positions ws (.comp f g) := mem_positions_of_srcEnds ws hs
  have hpe' : e'.1 ∈ positions ws (.comp f g) := mem_positions_of_endLinked hl hps'
  have hsfree : joinPartner ws listOne tsrc (.comp f g) s = none :=
    joinPartner_boundary ws listOne tsrc _ hnd s (Or.inl hs)
  have hoffR : OffRails ws listOne tsrc rail (.comp f g) s := hoff
  have huniq : ∀ c, joinPartner ws listOne tsrc (.comp f g) c = none → EndLinked ws listOne tsrc (.comp f g) s c →
      c = s ∨ c = e' := by
    intro c hc hsc
    obtain ⟨b, -, -, -, -, hu⟩ := exists_otherEnd hnd hT hC hsfree hps'
    rcases hu e' he' hl with h | h
    · exact absurd h hne
    · rw [h]
      exact hu c hc hsc
  rcases positions_comp hpe' with hpf | hpg
  · have hnt : e' ∉ tgtEnds ws f := fun h => not_free_of_tgt (listOne := listOne) (tsrc := tsrc) hnd hTy h he'
    have hef' : joinPartner ws listOne tsrc f e' = none := by
      rw [← joinPartner_comp_of_left hnd hpf hnt]
      exact he'
    obtain ⟨c, L, hw, hce', hc, -⟩ := exists_otherEnd hnf hT.1 hC.1 hef' hpf
    have hcl : EndLinked ws listOne tsrc f e' c := endLinked_of_pairSeq L hw
    have hpc : c.1 ∈ positions ws f := mem_positions_of_endLinked hcl hpf
    by_cases hct : c ∈ tgtEnds ws f
    · have hoffc : OffRails ws listOne tsrc rail f c :=
        (hoffR.of_linked (hl.trans' hcl.comp_left)).mono fun _ _ h => h.comp_left
      rcases hfed c (Or.inr hct) hoffc e' hef' hcl.symm' (Ne.symm hce') with h | h
      · exact Or.inl (anchorEnd_of_sub (sub_comp_left f g) h)
      · exact Or.inr (Or.inl h)
    · have hcc : joinPartner ws listOne tsrc (.comp f g) c = none := free_comp_left hnd hpc hct hc
      rcases huniq c hcc (hl.trans' hcl.comp_left) with h | h
      · -- the strand of the first arm from the place of the source ends at the other end
        subst h
        rcases hf.2 c hsf (hoffR.mono fun _ _ h => h.comp_left) e' hef' hcl.symm' hne with h | h | h
        · exact Or.inl (anchorEnd_of_sub (sub_comp_left f g) h)
        · exact Or.inr (Or.inl h)
        · exact absurd h hnt
      · exact absurd h hce'
  · have hns : e' ∉ srcEnds ws g := fun h => not_free_of_src (listOne := listOne) (tsrc := tsrc) hnd hT hTy h he'
    have heg' : joinPartner ws listOne tsrc g e' = none := by
      rw [← joinPartner_comp_of_right hnd hpg hns]
      exact he'
    obtain ⟨c, L, hw, hce', hc, -⟩ := exists_otherEnd hng hT.2 hC.2 heg' hpg
    have hcl : EndLinked ws listOne tsrc g e' c := endLinked_of_pairSeq L hw
    have hpc : c.1 ∈ positions ws g := mem_positions_of_endLinked hcl hpg
    by_cases hcs : c ∈ srcEnds ws g
    · have hoffc : OffRails ws listOne tsrc rail g c :=
        (hoffR.of_linked (hl.trans' (hcl.comp_right hnd))).mono fun _ _ h => h.comp_right hnd
      rcases hg.2 c hcs hoffc e' heg' hcl.symm' (Ne.symm hce') with h | h | h
      · exact Or.inl (anchorEnd_of_sub (sub_comp_right f g) h)
      · exact absurd h hns
      · exact Or.inr (Or.inr h)
    · have hcc : joinPartner ws listOne tsrc (.comp f g) c = none := free_comp_right hnd hpc hcs hc
      rcases huniq c hcc (hl.trans' (hcl.comp_right hnd)) with h | h
      · rw [h] at hpc
        exact absurd (disjoint_positions_append ws hnd hps hpc) id
      · exact absurd h hce'

end Compose

/-- A composite of recipes with sources in order, with a fed left factor, has sources in order. -/
theorem srcOKRecipe_comp {f g : SymPlGH.Record.Direct.Expr} (hf : SrcOKRecipe ws listOne tsrc rail tl f)
    (hg : SrcOKRecipe ws listOne tsrc rail tl g) (hfed : FedRecipe ws listOne tsrc rail tl f) :
    SrcOKRecipe ws listOne tsrc rail tl (.comp f g) := by
  intro ws' r' hr hnd hT hTy hC
  obtain ⟨f', g', rfl, hf', hg'⟩ := wordsRel_comp hr
  have hnf := (List.nodup_append.mp hnd).1
  have hng := (List.nodup_append.mp hnd).2.1
  exact srcOK_comp hnd hT hTy hC (hf ws' f' hf' hnf hT.1 hTy.1 hC.1) (hg ws' g' hg' hng hT.2 hTy.2.1 hC.2)
    (hfed ws' f' hf' hnf hT.1 hTy.1 hC.1)

end Expr

end SymPlGH.Record.Direct
