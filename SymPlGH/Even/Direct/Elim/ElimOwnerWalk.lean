module

public import SymPlGH.Even.Direct.Elim.ElimOwnerJoins
public import SymPlGH.Even.Direct.Elim.ElimTyped

/-!
# The typed strands of an owner recipe

Lemmas 14.34 and 14.37 (the position of a strand at a piece is its start carried along the strand, unchanged through
the continuations of Lemma 14.23 and moved by the list of each branch of the reference that it crosses; of several
starts one is chosen and its slot transported), at the typed datum (Lemma 14.37: every key so generated is typed by the
propagation rules).

An end of a letter of an owner recipe carries the port of the segment of its letter, its orientation flipped at an end
reading the letter dualized (`endPort`). Read at the right lift `ρ` with a value `v` in `H`, the end is typed when its
port is typed at its lift times the value (`EndTyped`). Along a step of a strand, the values carried by the factors of
the steps (one across a letter, the factor of the join otherwise), the typing passes from an end to its partner
(`endTyped_step`): across a letter read forward at both ends the lift is unchanged, across a letter of a cup or a cap
the dual end is read at the lift after the letter and its port is flipped (`typesPort_flip`), inside a table the
joined ends are read together, at one port and one lift or at the port flipped across its letters (`TabJoined`,
`typesPort_of_tabJoined`), and across a composite the lift of an end is that of its partner times the factor of the
join (`endLift_join`). So every end of a cut strand is
typed when its anchor is (`endTyped_of_anchor`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Record.EvenProg
open PlanarCounting.Statement (ExactFieldPresentation)

local notation "Recipe" => SymPlGH.Record.Direct.Expr

section Walk

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H]
  (T : LiftedLetters RT R₀.letters H) (X : CompressedExpansion R₀.signature) (ws : WordProgram)
  (NT : NodeTables R₀.signature) (ra : ℕ → ℕ) (cutsAt : ℕ → List (ℕ × ℕ × ℕ × ℕ))
  (st : ℕ × ℕ → H × Fin R₀.letters) (tw : ℕ → H) (P : DecoProgram) (segs : ℕ → List (ℕ × Bool × Bool × ℕ))

/-- **The port of an end of a letter of a recipe**: the piece and the orientation of the segment of its letter, the
orientation flipped at an end reading the letter dualized. -/
def endPort (r : Recipe) (e : (ℕ × ℕ) × Bool) : ℕ × Bool :=
  (((segs (ra e.1.1)).getD e.1.2 (0, false, false, 0)).1,
    if endDual r e then !((segs (ra e.1.1)).getD e.1.2 (0, false, false, 0)).2.1
    else ((segs (ra e.1.1)).getD e.1.2 (0, false, false, 0)).2.1)

/-- **An end of a recipe typed** at the right lift `ρ` with the value `v` Lemma 14.37: the port of the end is
typed at the lift of the end times the value. -/
def EndTyped (r : Recipe) (ρ v : H) (e : (ℕ × ℕ) × Bool) : Prop :=
  TypesPort T X.letterOf st tw P (endPort ra segs r e) (endLift T X ws NT ra cutsAt r ρ e * v)

/-- **The joined ends of a table are read together** (Lemma 14.37: at a turn the order is reversed and the change of
type inverted): either at one port and one lift, or at the port flipped and the lift moved across the letters of the
port. -/
def TabJoined (c : ℕ × ℕ × ℕ) (e e' : (ℕ × ℕ) × Bool) : Prop :=
  (endPort ra segs (.coupon c.1 c.2.1 c.2.2) e' = endPort ra segs (.coupon c.1 c.2.1 c.2.2) e ∧
      ∀ ρ : H, endLift T X ws NT ra cutsAt (.coupon c.1 c.2.1 c.2.2) ρ e' =
        endLift T X ws NT ra cutsAt (.coupon c.1 c.2.1 c.2.2) ρ e) ∨
    ((endPort ra segs (.coupon c.1 c.2.1 c.2.2) e').1 = (endPort ra segs (.coupon c.1 c.2.1 c.2.2) e).1 ∧
      (endPort ra segs (.coupon c.1 c.2.1 c.2.2) e').2 = !(endPort ra segs (.coupon c.1 c.2.1 c.2.2) e).2 ∧
      ∀ ρ : H, endLift T X ws NT ra cutsAt (.coupon c.1 c.2.1 c.2.2) ρ e' =
        (if (endPort ra segs (.coupon c.1 c.2.1 c.2.2) e).2 then
          wordPerm T.σ (((P.word (endPort ra segs (.coupon c.1 c.2.1 c.2.2) e).1).map Prod.fst).map X.letterOf)
        else (wordPerm T.σ
          (((P.word (endPort ra segs (.coupon c.1 c.2.1 c.2.2) e).1).map Prod.fst).map X.letterOf))⁻¹) *
          endLift T X ws NT ra cutsAt (.coupon c.1 c.2.1 c.2.2) ρ e)

/-- **The joined ends of a table are typed together** at every lift of the coupon and every value. -/
theorem typesPort_of_tabJoined {c : ℕ × ℕ × ℕ} {e e' : (ℕ × ℕ) × Bool}
    (h : TabJoined T X ws NT ra cutsAt P segs c e e') (ρ w : H) :
    TypesPort T X.letterOf st tw P (endPort ra segs (.coupon c.1 c.2.1 c.2.2) e')
        (endLift T X ws NT ra cutsAt (.coupon c.1 c.2.1 c.2.2) ρ e' * w) ↔
      TypesPort T X.letterOf st tw P (endPort ra segs (.coupon c.1 c.2.1 c.2.2) e)
        (endLift T X ws NT ra cutsAt (.coupon c.1 c.2.1 c.2.2) ρ e * w) := by
  rcases h with ⟨hp, hl⟩ | ⟨h1, h2, hl⟩
  · rw [hp, hl]
  · rw [hl]
    generalize endPort ra segs (.coupon c.1 c.2.1 c.2.2) e = pe at h1 h2 ⊢
    generalize endPort ra segs (.coupon c.1 c.2.1 c.2.2) e' = pe' at h1 h2 ⊢
    generalize endLift T X ws NT ra cutsAt (.coupon c.1 c.2.1 c.2.2) ρ e = u
    obtain ⟨n, o⟩ := pe
    obtain ⟨n', o'⟩ := pe'
    simp only at h1 h2
    subst h1 h2
    cases o <;> simp [TypesPort, mul_assoc]

/-- **No letter is read dualized at both ends.** -/
theorem endDual_not_both : ∀ (r : Recipe) (x : ℕ × ℕ), endDual r (x, true) = false ∨ endDual r (x, false) = false
  | .coupon _ _ _, _ => Or.inl rfl
  | .identity _, _ => Or.inl rfl
  | .cup _, _ => Or.inl rfl
  | .cap _, _ => Or.inr rfl
  | .comp f g, x => by
      by_cases hx : x.1 ∈ f.addresses
      · simp only [endDual, hx, ↓reduceIte]
        exact endDual_not_both f x
      · simp only [endDual, hx, ↓reduceIte]
        exact endDual_not_both g x
  | .tensor f g, x => by
      by_cases hx : x.1 ∈ f.addresses
      · simp only [endDual, hx, ↓reduceIte]
        exact endDual_not_both f x
      · simp only [endDual, hx, ↓reduceIte]
        exact endDual_not_both g x

omit [Group H] in
/-- The target segments of a recipe are as many as the letters of its target, when every word has as many segments as
letters. -/
theorem length_segTgt_eq (ws0 : WordProgram) : ∀ r : Recipe,
    (∀ a ∈ r.addresses, (segs (ra a)).length = (ws0.word a).length) →
    (r.segTgt segs ra).length = (Expr.tgtPos ws0 r).length
  | .coupon _ _ t, h => by
      simp [Expr.segTgt, Expr.tgtPos, Expr.length_posWord, h t (by simp [Expr.addresses])]
  | .identity w, h => by
      simp [Expr.segTgt, Expr.tgtPos, Expr.length_posWord, h w (by simp [Expr.addresses])]
  | .cup w, h => by
      simp [Expr.segTgt, Expr.tgtPos, Expr.length_posWord, dualSegs, h w (by simp [Expr.addresses])]
  | .cap _, _ => rfl
  | .comp _ g, h => length_segTgt_eq ws0 g fun a ha => h a (List.mem_append_right _ ha)
  | .tensor f g, h => by
      simp only [Expr.segTgt, Expr.tgtPos, List.length_append]
      rw [length_segTgt_eq ws0 f fun a ha => h a (List.mem_append_left _ ha),
        length_segTgt_eq ws0 g fun a ha => h a (List.mem_append_right _ ha)]

omit [Group H] in
/-- The port of a segment of a list read dualized is the flipped port of the segment at the mirror place. -/
theorem getD_dualSegs (l : List (ℕ × Bool × Bool × ℕ)) {k : ℕ} (hk : k < l.length) :
    (dualSegs l).getD k (0, false, false, 0) =
      ((l.getD (l.length - 1 - k) (0, false, false, 0)).1, !(l.getD (l.length - 1 - k) (0, false, false, 0)).2.1,
        !(l.getD (l.length - 1 - k) (0, false, false, 0)).2.2.1,
        (l.getD (l.length - 1 - k) (0, false, false, 0)).2.2.2) := by
  unfold dualSegs
  rw [List.getD_eq_getElem?_getD, List.getElem?_reverse (by simpa using hk), List.getElem?_map,
    List.getD_eq_getElem?_getD]
  simp only [List.length_map]
  rw [List.getElem?_eq_getElem (by omega)]
  rfl

omit [Group H] in
/-- **The port of a target end of a recipe is the port of its target segment** (piece and orientation). -/
theorem endPort_tgtEnds (ws0 : WordProgram) : ∀ r : Recipe, r.addresses.Nodup →
    (∀ a ∈ r.addresses, (segs (ra a)).length = (ws0.word a).length) →
    ∀ k < (Expr.tgtPos ws0 r).length, endPort ra segs r ((Expr.tgtEnds ws0 r).getD k ((0, 0), false)) =
      (((r.segTgt segs ra).getD k (0, false, false, 0)).1, ((r.segTgt segs ra).getD k (0, false, false, 0)).2.1)
  | .coupon l s t, _, _, k, hk => by
      have hk' : k < (ws0.word t).length := by simpa [Expr.tgtPos, Expr.length_posWord] using hk
      rw [tgtEnds_coupon_getD ws0 l s t k hk']
      rfl
  | .identity w, _, _, k, hk => by
      have hk' : k < (ws0.word w).length := by simpa [Expr.tgtPos, Expr.length_posWord] using hk
      have he : (Expr.tgtEnds ws0 (.identity w)).getD k ((0, 0), false) = ((w, k), true) := by
        simp [Expr.tgtEnds, Expr.tgtPos, Expr.posWord, List.getD_eq_getElem?_getD, hk']
      rw [he]
      rfl
  | .cup w, _, hseg, k, hk => by
      have hn := hseg w (by simp [Expr.addresses])
      have hk' : k < 2 * (ws0.word w).length := by
        simp only [Expr.tgtPos, List.length_append, List.length_map, List.length_reverse,
          Expr.length_posWord] at hk
        omega
      rw [tgtEnds_cup_getD ws0 hk']
      by_cases h1 : k < (ws0.word w).length
      · simp only [h1, ↓reduceIte, endPort, endDual, Bool.not_true, Bool.false_eq_true, Expr.segTgt]
        rw [List.getD_append _ _ _ _ (by rw [hn]; exact h1)]
      · simp only [h1, ↓reduceIte, endPort, endDual, Bool.not_false, Expr.segTgt]
        rw [List.getD_append_right _ _ _ _ (by rw [hn]; omega), getD_dualSegs _ (by rw [hn]; omega)]
        have e : (segs (ra w)).length - 1 - (k - (segs (ra w)).length) = 2 * (ws0.word w).length - 1 - k := by
          rw [hn]; omega
        rw [e]
  | .cap _, _, _, k, hk => by simp [Expr.tgtPos] at hk
  | .comp f g, hnd, hseg, k, hk => by
      have hk' : k < (Expr.tgtEnds ws0 g).length := by simpa [Expr.tgtEnds, Expr.tgtPos] using hk
      have hmem : ((Expr.tgtEnds ws0 g).getD k ((0, 0), false)).1.1 ∈ g.addresses := by
        refine addr_of_tgtEnds (ws0 := ws0) ?_
        rw [List.getD_eq_getElem _ _ hk']
        exact List.getElem_mem hk'
      have hnf : ((Expr.tgtEnds ws0 g).getD k ((0, 0), false)).1.1 ∉ f.addresses := fun hf =>
        List.disjoint_of_nodup_append hnd hf hmem
      have ih := endPort_tgtEnds ws0 g (List.nodup_append.mp hnd).2.1
        (fun a ha => hseg a (List.mem_append_right _ ha)) k hk
      rw [show Expr.tgtEnds ws0 (.comp f g) = Expr.tgtEnds ws0 g from rfl]
      unfold endPort at ih ⊢
      simp only [endDual, hnf, ↓reduceIte, Expr.segTgt]
      exact ih
  | .tensor f g, hnd, hseg, k, hk => by
      have ht : Expr.tgtEnds ws0 (.tensor f g) = Expr.tgtEnds ws0 f ++ Expr.tgtEnds ws0 g := by
        simp [Expr.tgtEnds, Expr.tgtPos]
      have hlt : (Expr.tgtEnds ws0 f).length = (Expr.tgtPos ws0 f).length := by simp [Expr.tgtEnds]
      have hsf : (f.segTgt segs ra).length = (Expr.tgtPos ws0 f).length :=
        length_segTgt_eq ra segs ws0 f (fun a ha => hseg a (List.mem_append_left _ ha))
      rw [ht]
      by_cases h1 : k < (Expr.tgtPos ws0 f).length
      · rw [List.getD_append _ _ _ _ (by rw [hlt]; exact h1)]
        have hmem : ((Expr.tgtEnds ws0 f).getD k ((0, 0), false)).1.1 ∈ f.addresses := by
          refine addr_of_tgtEnds (ws0 := ws0) ?_
          rw [List.getD_eq_getElem _ _ (by rw [hlt]; exact h1)]
          exact List.getElem_mem _
        have ih := endPort_tgtEnds ws0 f (List.nodup_append.mp hnd).1
          (fun a ha => hseg a (List.mem_append_left _ ha)) k h1
        unfold endPort at ih ⊢
        simp only [endDual, hmem, ↓reduceIte, Expr.segTgt] at ih ⊢
        rw [List.getD_append _ _ _ _ (by rw [hsf]; exact h1)]
        exact ih
      · have hk2 : k - (Expr.tgtPos ws0 f).length < (Expr.tgtPos ws0 g).length := by
          simp only [Expr.tgtPos, List.length_append] at hk
          omega
        rw [List.getD_append_right _ _ _ _ (by rw [hlt]; omega), hlt]
        have hk3 : k - (Expr.tgtPos ws0 f).length < (Expr.tgtEnds ws0 g).length := by
          simpa [Expr.tgtEnds] using hk2
        have hmem : ((Expr.tgtEnds ws0 g).getD (k - (Expr.tgtPos ws0 f).length) ((0, 0), false)).1.1 ∈
            g.addresses := by
          refine addr_of_tgtEnds (ws0 := ws0) ?_
          rw [List.getD_eq_getElem _ _ hk3]
          exact List.getElem_mem _
        have hnf : ((Expr.tgtEnds ws0 g).getD (k - (Expr.tgtPos ws0 f).length) ((0, 0), false)).1.1 ∉
            f.addresses := fun hf => List.disjoint_of_nodup_append hnd hf hmem
        have ih := endPort_tgtEnds ws0 g (List.nodup_append.mp hnd).2.1
          (fun a ha => hseg a (List.mem_append_right _ ha)) _ hk2
        unfold endPort at ih ⊢
        simp only [endDual, hnf, ↓reduceIte, Expr.segTgt] at ih ⊢
        rw [List.getD_append_right _ _ _ _ (by rw [hsf]; omega), hsf]
        exact ih

omit [Group H] in
/-- **The port of a source end of a recipe is the port of its source segment** (piece and orientation). -/
theorem endPort_srcEnds (ws0 : WordProgram) : ∀ r : Recipe, r.addresses.Nodup →
    (∀ a ∈ r.addresses, (segs (ra a)).length = (ws0.word a).length) →
    ∀ k < (Expr.srcPos ws0 r).length, endPort ra segs r ((Expr.srcEnds ws0 r).getD k ((0, 0), false)) =
      (((r.segSrc segs ra).getD k (0, false, false, 0)).1, ((r.segSrc segs ra).getD k (0, false, false, 0)).2.1)
  | .coupon l s t, _, _, k, hk => by
      have hk' : k < (ws0.word s).length := by simpa [Expr.srcPos, Expr.length_posWord] using hk
      rw [srcEnds_coupon_getD ws0 l s t k hk']
      rfl
  | .identity w, _, _, k, hk => by
      have hk' : k < (ws0.word w).length := by simpa [Expr.srcPos, Expr.length_posWord] using hk
      rw [srcEnds_identity_getD ws0 w k hk']
      rfl
  | .cup _, _, _, k, hk => by simp [Expr.srcPos] at hk
  | .cap w, _, hseg, k, hk => by
      have hn := hseg w (by simp [Expr.addresses])
      have hk' : k < 2 * (ws0.word w).length := by
        simp only [Expr.srcPos, List.length_append, List.length_map, List.length_reverse,
          Expr.length_posWord] at hk
        omega
      rw [srcEnds_cap_getD ws0 hk']
      by_cases h1 : k < (ws0.word w).length
      · simp only [h1, ↓reduceIte, endPort, endDual, Expr.segSrc]
        have hd : (dualSegs (segs (ra w))).length = (segs (ra w)).length := by simp [dualSegs]
        rw [List.getD_append _ _ _ _ (by rw [hd, hn]; exact h1), getD_dualSegs _ (by rw [hn]; exact h1), hn]
      · simp only [h1, ↓reduceIte, endPort, endDual, Bool.false_eq_true, Expr.segSrc]
        have hd : (dualSegs (segs (ra w))).length = (ws0.word w).length := by simp [dualSegs, hn]
        rw [List.getD_append_right _ _ _ _ (by rw [hd]; omega), hd]
  | .comp f g, hnd, hseg, k, hk => by
      have hk' : k < (Expr.srcEnds ws0 f).length := by simpa [Expr.srcEnds, Expr.srcPos] using hk
      have hmem : ((Expr.srcEnds ws0 f).getD k ((0, 0), false)).1.1 ∈ f.addresses := by
        refine addr_of_srcEnds (ws0 := ws0) ?_
        rw [List.getD_eq_getElem _ _ hk']
        exact List.getElem_mem hk'
      have ih := endPort_srcEnds ws0 f (List.nodup_append.mp hnd).1
        (fun a ha => hseg a (List.mem_append_left _ ha)) k hk
      rw [show Expr.srcEnds ws0 (.comp f g) = Expr.srcEnds ws0 f from rfl]
      unfold endPort at ih ⊢
      simp only [endDual, hmem, ↓reduceIte, Expr.segSrc]
      exact ih
  | .tensor f g, hnd, hseg, k, hk => by
      have hs : Expr.srcEnds ws0 (.tensor f g) = Expr.srcEnds ws0 f ++ Expr.srcEnds ws0 g := rfl
      have hlt : (Expr.srcEnds ws0 f).length = (Expr.srcPos ws0 f).length := rfl
      have hsf : (f.segSrc segs ra).length = (Expr.srcPos ws0 f).length :=
        length_segSrc ra segs ws0 f (fun a ha => hseg a (List.mem_append_left _ ha))
      rw [hs]
      by_cases h1 : k < (Expr.srcPos ws0 f).length
      · rw [List.getD_append _ _ _ _ (by rw [hlt]; exact h1)]
        have hmem : ((Expr.srcEnds ws0 f).getD k ((0, 0), false)).1.1 ∈ f.addresses := by
          refine addr_of_srcEnds (ws0 := ws0) ?_
          rw [List.getD_eq_getElem _ _ (by rw [hlt]; exact h1)]
          exact List.getElem_mem _
        have ih := endPort_srcEnds ws0 f (List.nodup_append.mp hnd).1
          (fun a ha => hseg a (List.mem_append_left _ ha)) k h1
        unfold endPort at ih ⊢
        simp only [endDual, hmem, ↓reduceIte, Expr.segSrc]
        rw [List.getD_append _ _ _ _ (by rw [hsf]; exact h1)]
        exact ih
      · have hk2 : k - (Expr.srcPos ws0 f).length < (Expr.srcPos ws0 g).length := by
          simp only [Expr.srcPos, List.length_append] at hk
          omega
        rw [List.getD_append_right _ _ _ _ (by rw [hlt]; omega), hlt]
        have hk3 : k - (Expr.srcPos ws0 f).length < (Expr.srcEnds ws0 g).length := hk2
        have hmem : ((Expr.srcEnds ws0 g).getD (k - (Expr.srcPos ws0 f).length) ((0, 0), false)).1.1 ∈
            g.addresses := by
          refine addr_of_srcEnds (ws0 := ws0) ?_
          rw [List.getD_eq_getElem _ _ hk3]
          exact List.getElem_mem _
        have hnf : ((Expr.srcEnds ws0 g).getD (k - (Expr.srcPos ws0 f).length) ((0, 0), false)).1.1 ∉
            f.addresses := fun hf => List.disjoint_of_nodup_append hnd hf hmem
        have ih := endPort_srcEnds ws0 g (List.nodup_append.mp hnd).2.1
          (fun a ha => hseg a (List.mem_append_right _ ha)) _ hk2
        unfold endPort at ih ⊢
        simp only [endDual, hnf, ↓reduceIte, Expr.segSrc]
        rw [List.getD_append_right _ _ _ _ (by rw [hsf]; omega), hsf]
        exact ih

omit [Group H] in
/-- **Ends joined across a composite have one port** when the recipe is typed by segments: across the middle word of a
composite the target segment of the first arm is the source segment of the second. -/
theorem endPort_join (ws0 : WordProgram) (listOne : ℕ → Bool) (tsrc : ℕ → ℕ → ℕ → ℕ → Option ℕ) : ∀ r : Recipe,
    r.addresses.Nodup → (∀ a ∈ r.addresses, (segs (ra a)).length = (ws0.word a).length) → Expr.SegsTyped segs ra r →
    ∀ e e', Expr.joinPartner ws0 listOne tsrc r e = some e' →
      (∀ c ∈ recipeTriples r, Expr.joinPartner ws0 listOne tsrc (.coupon c.1 c.2.1 c.2.2) e ≠ some e') →
      endPort ra segs r e' = endPort ra segs r e
  | .coupon l s t, _, _, _, e, e', h, hnot => absurd h (hnot (l, s, t) (by simp [recipeTriples]))
  | .identity _, _, _, _, _, _, h, _ => by simp [Expr.joinPartner] at h
  | .cup _, _, _, _, _, _, h, _ => by simp [Expr.joinPartner] at h
  | .cap _, _, _, _, _, _, h, _ => by simp [Expr.joinPartner] at h
  | .comp f g, hnd, hseg, hT, e, e', hj, hnot => by
      have hf := (List.nodup_append.mp hnd).1
      have hg := (List.nodup_append.mp hnd).2.1
      have haddr : ∀ {x x' : (ℕ × ℕ) × Bool} {q : Recipe}, Expr.joinPartner ws0 listOne tsrc q x = some x' →
          x.1.1 ∈ q.addresses ∧ x'.1.1 ∈ q.addresses := by
        intro x x' q hx
        obtain ⟨h1, h2⟩ := Expr.joinPartner_mem ws0 listOne tsrc q hx
        obtain ⟨w1, hw1, hx1⟩ := List.mem_flatMap.mp h1
        obtain ⟨w2, hw2, hx2⟩ := List.mem_flatMap.mp h2
        exact ⟨((Expr.mem_posWord ws0).mp hx1).1 ▸ hw1, ((Expr.mem_posWord ws0).mp hx2).1 ▸ hw2⟩
      rw [Expr.joinPartner_comp] at hj
      cases hjf : Expr.joinPartner ws0 listOne tsrc f e with
      | some x =>
          rw [hjf, Option.orElse_some] at hj
          obtain rfl := Option.some.inj hj
          obtain ⟨he, he'⟩ := haddr hjf
          have ih := endPort_join ws0 listOne tsrc f hf (fun a ha => hseg a (List.mem_append_left _ ha)) hT.1
            e x hjf (fun c hc => hnot c (List.mem_append_left _ hc))
          unfold endPort at ih ⊢
          simp only [endDual, he, he', ↓reduceIte]
          exact ih
      | none =>
          rw [hjf, Option.orElse_none] at hj
          cases hjg : Expr.joinPartner ws0 listOne tsrc g e with
          | some x =>
              rw [hjg, Option.orElse_some] at hj
              obtain rfl := Option.some.inj hj
              obtain ⟨he, he'⟩ := haddr hjg
              have hnf : e.1.1 ∉ f.addresses := fun h' => List.disjoint_of_nodup_append hnd h' he
              have hnf' : x.1.1 ∉ f.addresses := fun h' => List.disjoint_of_nodup_append hnd h' he'
              have ih := endPort_join ws0 listOne tsrc g hg (fun a ha => hseg a (List.mem_append_right _ ha)) hT.2.1
                e x hjg (fun c hc => hnot c (List.mem_append_right _ hc))
              unfold endPort at ih ⊢
              simp only [endDual, hnf, hnf', ↓reduceIte]
              exact ih
          | none =>
              rw [hjg, Option.orElse_none] at hj
              have hkey := hT.2.2
              have hlf : (f.segTgt segs ra).length = (Expr.tgtPos ws0 f).length :=
                length_segTgt_eq ra segs ws0 f (fun a ha => hseg a (List.mem_append_left _ ha))
              have hlg : (g.segSrc segs ra).length = (Expr.srcPos ws0 g).length :=
                length_segSrc ra segs ws0 g (fun a ha => hseg a (List.mem_append_right _ ha))
              -- the segments facing each other across the middle word have one port
              have hface : ∀ k, k < (Expr.tgtPos ws0 f).length → k < (Expr.srcPos ws0 g).length →
                  (((f.segTgt segs ra).getD k (0, false, false, 0)).1,
                    ((f.segTgt segs ra).getD k (0, false, false, 0)).2.1) =
                  (((g.segSrc segs ra).getD k (0, false, false, 0)).1,
                    ((g.segSrc segs ra).getD k (0, false, false, 0)).2.1) := by
                intro k hk1 hk2
                have h := congrArg (fun l => l[k]?) hkey
                simp only [List.getElem?_map, List.getElem?_eq_getElem (hlf ▸ hk1),
                  List.getElem?_eq_getElem (hlg ▸ hk2), Option.map_some, Option.some.injEq, segKey,
                  Prod.mk.injEq] at h
                rw [List.getD_eq_getElem _ _ (hlf ▸ hk1), List.getD_eq_getElem _ _ (hlg ▸ hk2), h.1, h.2.1]
              by_cases hTe : e ∈ Expr.tgtEnds ws0 f
              · simp only [hTe, ↓reduceIte] at hj
                set k := (Expr.tgtEnds ws0 f).idxOf e
                have hkf : k < (Expr.tgtEnds ws0 f).length := List.idxOf_lt_length_of_mem hTe
                have hkf' : k < (Expr.tgtPos ws0 f).length := by simpa [Expr.tgtEnds] using hkf
                have hkg : k < (Expr.srcPos ws0 g).length := by
                  have := (List.getElem?_eq_some_iff.mp hj).1
                  exact this
                have he : (Expr.tgtEnds ws0 f).getD k ((0, 0), false) = e := by
                  rw [List.getD_eq_getElem _ _ hkf]
                  exact List.getElem_idxOf hkf
                have he' : (Expr.srcEnds ws0 g).getD k ((0, 0), false) = e' := by
                  rw [List.getD_eq_getElem?_getD, hj]
                  rfl
                have hmf : e.1.1 ∈ f.addresses := addr_of_tgtEnds (ws0 := ws0) hTe
                have hmg : e'.1.1 ∈ g.addresses := by
                  refine addr_of_srcEnds (ws0 := ws0) ?_
                  rw [← he', List.getD_eq_getElem _ _ (show k < (Expr.srcEnds ws0 g).length from hkg)]
                  exact List.getElem_mem _
                have hnf' : e'.1.1 ∉ f.addresses := fun h' => List.disjoint_of_nodup_append hnd h' hmg
                have h1 := endPort_tgtEnds ra segs ws0 f hf (fun a ha => hseg a (List.mem_append_left _ ha)) k hkf'
                have h2 := endPort_srcEnds ra segs ws0 g hg (fun a ha => hseg a (List.mem_append_right _ ha)) k hkg
                rw [he] at h1
                rw [he'] at h2
                have e1 : endPort ra segs (.comp f g) e = endPort ra segs f e := by
                  unfold endPort; simp only [endDual, hmf, ↓reduceIte]
                have e2 : endPort ra segs (.comp f g) e' = endPort ra segs g e' := by
                  unfold endPort; simp only [endDual, hnf', ↓reduceIte]
                rw [e1, e2, h1, h2, hface k hkf' hkg]
              · simp only [hTe, ↓reduceIte] at hj
                by_cases hS : e ∈ Expr.srcEnds ws0 g
                · simp only [hS, ↓reduceIte] at hj
                  set k := (Expr.srcEnds ws0 g).idxOf e
                  have hkg : k < (Expr.srcEnds ws0 g).length := List.idxOf_lt_length_of_mem hS
                  have hkf' : k < (Expr.tgtPos ws0 f).length := by
                    have := (List.getElem?_eq_some_iff.mp hj).1
                    simpa [Expr.tgtEnds] using this
                  have he : (Expr.srcEnds ws0 g).getD k ((0, 0), false) = e := by
                    rw [List.getD_eq_getElem _ _ hkg]
                    exact List.getElem_idxOf hkg
                  have he' : (Expr.tgtEnds ws0 f).getD k ((0, 0), false) = e' := by
                    rw [List.getD_eq_getElem?_getD, hj]
                    rfl
                  have hmg : e.1.1 ∈ g.addresses := addr_of_srcEnds (ws0 := ws0) hS
                  have hmf : e'.1.1 ∈ f.addresses := by
                    refine addr_of_tgtEnds (ws0 := ws0) ?_
                    rw [← he', List.getD_eq_getElem _ _ (by simpa [Expr.tgtEnds] using hkf')]
                    exact List.getElem_mem _
                  have hnf : e.1.1 ∉ f.addresses := fun h' => List.disjoint_of_nodup_append hnd h' hmg
                  have h1 := endPort_tgtEnds ra segs ws0 f hf (fun a ha => hseg a (List.mem_append_left _ ha)) k
                    hkf'
                  have h2 := endPort_srcEnds ra segs ws0 g hg (fun a ha => hseg a (List.mem_append_right _ ha)) k hkg
                  rw [he'] at h1
                  rw [he] at h2
                  have e1 : endPort ra segs (.comp f g) e' = endPort ra segs f e' := by
                    unfold endPort; simp only [endDual, hmf, ↓reduceIte]
                  have e2 : endPort ra segs (.comp f g) e = endPort ra segs g e := by
                    unfold endPort; simp only [endDual, hnf, ↓reduceIte]
                  rw [e1, e2, h1, h2, hface k hkf' hkg]
                · simp [hS] at hj
  | .tensor f g, hnd, hseg, hT, e, e', hj, hnot => by
      have hf := (List.nodup_append.mp hnd).1
      have hg := (List.nodup_append.mp hnd).2.1
      have haddr : ∀ {x x' : (ℕ × ℕ) × Bool} {q : Recipe}, Expr.joinPartner ws0 listOne tsrc q x = some x' →
          x.1.1 ∈ q.addresses ∧ x'.1.1 ∈ q.addresses := by
        intro x x' q hx
        obtain ⟨h1, h2⟩ := Expr.joinPartner_mem ws0 listOne tsrc q hx
        obtain ⟨w1, hw1, hx1⟩ := List.mem_flatMap.mp h1
        obtain ⟨w2, hw2, hx2⟩ := List.mem_flatMap.mp h2
        exact ⟨((Expr.mem_posWord ws0).mp hx1).1 ▸ hw1, ((Expr.mem_posWord ws0).mp hx2).1 ▸ hw2⟩
      rw [Expr.joinPartner_tensor] at hj
      cases hjf : Expr.joinPartner ws0 listOne tsrc f e with
      | some x =>
          rw [hjf, Option.orElse_some] at hj
          obtain rfl := Option.some.inj hj
          obtain ⟨he, he'⟩ := haddr hjf
          have ih := endPort_join ws0 listOne tsrc f hf (fun a ha => hseg a (List.mem_append_left _ ha)) hT.1
            e x hjf (fun c hc => hnot c (List.mem_append_left _ hc))
          unfold endPort at ih ⊢
          simp only [endDual, he, he', ↓reduceIte]
          exact ih
      | none =>
          rw [hjf, Option.orElse_none] at hj
          obtain ⟨he, he'⟩ := haddr hj
          have hnf : e.1.1 ∉ f.addresses := fun h' => List.disjoint_of_nodup_append hnd h' he
          have hnf' : e'.1.1 ∉ f.addresses := fun h' => List.disjoint_of_nodup_append hnd h' he'
          have ih := endPort_join ws0 listOne tsrc g hg (fun a ha => hseg a (List.mem_append_right _ ha)) hT.2
            e e' hj (fun c hc => hnot c (List.mem_append_right _ hc))
          unfold endPort at ih ⊢
          simp only [endDual, hnf, hnf', ↓reduceIte]
          exact ih

variable {T X ws NT ra cutsAt st tw P segs}

/-- **The typing passes across a letter read dualized at one end** (Lemma 14.37: at a turn the order is reversed and
the change of type inverted): the dual end is read at the lift after the letter, with its port flipped, when the
segment of the letter is the letter. -/
theorem endTyped_letter_dual (hmate : ∀ x, T.σ (X.letterOf (dualLetter x)) = (T.σ (X.letterOf x))⁻¹)
    {r : Recipe} {x : ℕ × ℕ} (hm : x.1 ∈ r.addresses) (hx : x.2 < (ws.word (ra x.1)).length)
    (hpiece : segLetters X.letterOf P (((segs (ra x.1)).getD x.2 (0, false, false, 0)).1,
      ((segs (ra x.1)).getD x.2 (0, false, false, 0)).2.1) = [X.letterOf ((ws.word (ra x.1)).getD x.2 (0, false))])
    {b : Bool} (h1 : endDual r (x, b) = true) (h2 : endDual r (x, !b) = false) (ρ v : H) :
    EndTyped T X ws NT ra cutsAt st tw P segs r ρ v (x, b) ↔
      EndTyped T X ws NT ra cutsAt st tw P segs r ρ v (x, !b) := by
  unfold EndTyped endPort
  simp only [h1, h2, ↓reduceIte, Bool.false_eq_true]
  rw [endLift_letter_dual T hmate r ρ x b hm hx h1 h2, mul_assoc]
  have hw : wordPerm T.σ (segLetters X.letterOf P (((segs (ra x.1)).getD x.2 (0, false, false, 0)).1,
      ((segs (ra x.1)).getD x.2 (0, false, false, 0)).2.1)) = T.σ (X.letterOf (ws.word (ra x.1))[x.2]) := by
    rw [hpiece, List.getD_eq_getElem _ _ hx]
    simp
  rw [← hw]
  exact typesPort_flip T X.letterOf st tw P hmate (((segs (ra x.1)).getD x.2 (0, false, false, 0)).1,
    ((segs (ra x.1)).getD x.2 (0, false, false, 0)).2.1) _

/-- **The typing passes across a letter read forward at both ends**: both ends are read at one lift. -/
theorem endTyped_letter_plain {r : Recipe} {x : ℕ × ℕ} (h1 : endDual r (x, true) = false)
    (h2 : endDual r (x, false) = false) (b : Bool) (ρ v : H) :
    EndTyped T X ws NT ra cutsAt st tw P segs r ρ v (x, b) ↔
      EndTyped T X ws NT ra cutsAt st tw P segs r ρ v (x, !b) := by
  have hb : endDual r (x, b) = false := by cases b <;> assumption
  have hb' : endDual r (x, !b) = false := by cases b <;> assumption
  unfold EndTyped endPort
  simp only [hb, hb', Bool.false_eq_true, ↓reduceIte]
  have e := endLift_letter_plain T (X := X) (ws := ws) (NT := NT) (ra := ra) (cutsAt := cutsAt) r ρ x h1 h2
  cases b
  · simp only [Bool.not_false]
    rw [e]
  · simp only [Bool.not_true]
    rw [e]

omit [Group H] in
/-- **A step of a cut strand keeps the rail status of its letter** when the joins do. -/
theorem rail_cutPartner (ws0 : WordProgram) (listOne : ℕ → Bool) (tsrc : ℕ → ℕ → ℕ → ℕ → Option ℕ)
    (Cut : ℕ × ℕ → Prop) (rail : Letter → Bool) {r : Recipe}
    (hrj : ∀ e e', Expr.joinPartner ws0 listOne tsrc r e = some e' →
      rail ((ws.word (ra e'.1.1)).getD e'.1.2 (0, false)) = rail ((ws.word (ra e.1.1)).getD e.1.2 (0, false)))
    {u : Bool} {x y : (ℕ × ℕ) × Bool} (h : Expr.cutPartner ws0 listOne tsrc Cut r u x = some y) :
    rail ((ws.word (ra y.1.1)).getD y.1.2 (0, false)) = rail ((ws.word (ra x.1.1)).getD x.1.2 (0, false)) := by
  cases u
  · simp only [Expr.cutPartner, Bool.false_eq_true, ↓reduceIte] at h
    exact hrj x y h
  · simp only [Expr.cutPartner, ↓reduceIte] at h
    split_ifs at h
    obtain rfl := Option.some.inj h
    rfl

omit [Group H] in
/-- **The ends of a cut strand have letters of one rail status** when the joins keep it. -/
theorem rail_of_cutLinked (ws0 : WordProgram) (listOne : ℕ → Bool) (tsrc : ℕ → ℕ → ℕ → ℕ → Option ℕ)
    (Cut : ℕ × ℕ → Prop) (rail : Letter → Bool) {r : Recipe}
    (hrj : ∀ e e', Expr.joinPartner ws0 listOne tsrc r e = some e' →
      rail ((ws.word (ra e'.1.1)).getD e'.1.2 (0, false)) = rail ((ws.word (ra e.1.1)).getD e.1.2 (0, false)))
    {a z : (ℕ × ℕ) × Bool} (h : Expr.CutLinked ws0 listOne tsrc Cut r a z) :
    rail ((ws.word (ra a.1.1)).getD a.1.2 (0, false)) = rail ((ws.word (ra z.1.1)).getD z.1.2 (0, false)) := by
  induction h with
  | rel x y hxy =>
      obtain ⟨u, hu⟩ := hxy
      exact (rail_cutPartner ws0 listOne tsrc Cut rail hrj hu).symm
  | refl => rfl
  | symm x y _ ih => exact ih.symm
  | trans x y z _ _ ih1 ih2 => exact ih1.trans ih2

/-- **The typing passes along every step of a cut strand** Lemma 14.37, the leaves read at the twists of
their occurrences and the values carried by the factors of the steps: one across a letter, the factor of the join
otherwise. The tables of the recipe read their joined letters at one lift, the segments of the letters are the
letters, and the joined ends have one port. -/
theorem endTyped_step (hmate : ∀ x, T.σ (X.letterOf (dualLetter x)) = (T.σ (X.letterOf x))⁻¹)
    (ws0 : WordProgram) (listOne : ℕ → Bool) (tsrc : ℕ → ℕ → ℕ → ℕ → Option ℕ) (Cut : ℕ × ℕ → Prop)
    {r : Recipe} (hnd : r.addresses.Nodup) (hlen : ∀ a ∈ r.addresses, (ws.word (ra a)).length = (ws0.word a).length)
    (hseg : ∀ a ∈ r.addresses, (segs (ra a)).length = (ws0.word a).length) (hw : RecipeWordsC X ws NT ra cutsAt r)
    (rail : Letter → Bool)
    (hTab : ∀ c ∈ recipeTriples r, ∀ e e', Expr.joinPartner ws0 listOne tsrc (.coupon c.1 c.2.1 c.2.2) e = some e' →
      rail ((ws.word (ra e.1.1)).getD e.1.2 (0, false)) = false → TabJoined T X ws NT ra cutsAt P segs c e e')
    {ρ : H} {offV : ℕ} {leaf fr : ℕ → H}
    (hleaf : ∀ j < (CExpr.varKinds (recipeC NT ws ra cutsAt r)).length,
      leaf (offV + j) = varTwist T ((CExpr.occLifts (outPC T X ws) ρ (recipeC NT ws ra cutsAt r)).getD j none))
    (hlet : LetTyped X ws (recipeC NT ws ra cutsAt r)) (hu : LeavesUntwisted T X ws (recipeC NT ws ra cutsAt r))
    (hpiece : ∀ x ∈ Expr.positions ws0 r, segLetters X.letterOf P (((segs (ra x.1)).getD x.2 (0, false, false, 0)).1,
      ((segs (ra x.1)).getD x.2 (0, false, false, 0)).2.1) = [X.letterOf ((ws.word (ra x.1)).getD x.2 (0, false))])
    (hport : ∀ e e', Expr.joinPartner ws0 listOne tsrc r e = some e' →
      (∀ c ∈ recipeTriples r, Expr.joinPartner ws0 listOne tsrc (.coupon c.1 c.2.1 c.2.2) e ≠ some e') →
      endPort ra segs r e' = endPort ra segs r e)
    (val : (ℕ × ℕ) × Bool → H)
    (hval : ∀ u x y, Expr.cutPartner ws0 listOne tsrc Cut r u x = some y →
      val y = (if u then 1 else (joinFactor NT ws ra cutsAt segs ws0 listOne tsrc r offV x).eval leaf fr) * val x)
    {u : Bool} {x y : (ℕ × ℕ) × Bool} (hx : x.1 ∈ Expr.positions ws0 r)
    (hoff : rail ((ws.word (ra x.1.1)).getD x.1.2 (0, false)) = false)
    (hxy : Expr.cutPartner ws0 listOne tsrc Cut r u x = some y)
    (hT : EndTyped T X ws NT ra cutsAt st tw P segs r ρ (val x) x) :
    EndTyped T X ws NT ra cutsAt st tw P segs r ρ (val y) y := by
  have hv := hval u x y hxy
  cases u
  · -- a join
    simp only [Expr.cutPartner, Bool.false_eq_true, ↓reduceIte] at hxy
    simp only [Bool.false_eq_true, ↓reduceIte] at hv
    by_cases hin : ∃ c ∈ recipeTriples r, Expr.joinPartner ws0 listOne tsrc (.coupon c.1 c.2.1 c.2.2) x = some y
    · -- inside a table: the joined ends are read together
      obtain ⟨c, hc, hcj⟩ := hin
      obtain ⟨hxc, hyc⟩ := coupon_join_addr ws0 listOne tsrc hcj
      rw [joinFactor_coupon_join NT ws ra cutsAt segs ws0 listOne tsrc r hnd c hc offV hcj] at hv
      simp only [AccTerm.eval, one_mul] at hv
      have hport' : ∀ e : (ℕ × ℕ) × Bool, (e.1.1 = c.2.1 ∨ e.1.1 = c.2.2) →
          endPort ra segs r e = endPort ra segs (.coupon c.1 c.2.1 c.2.2) e := by
        intro e he
        unfold endPort
        rw [endDual_coupon_atom r hnd c hc e he]
        rfl
      have hatom : ∀ e : (ℕ × ℕ) × Bool, (e.1.1 = c.2.1 ∨ e.1.1 = c.2.2) →
          atomLift T X ws NT ra cutsAt r ρ e.1.1 = atomLift T X ws NT ra cutsAt r ρ c.2.2 := by
        intro e he
        rcases he with he | he <;> rw [he]
        exact atomLift_src_eq r hnd c hc ρ
      unfold EndTyped at hT ⊢
      rw [hport' y hyc, endLift_coupon_atom r hnd c hc ρ y hyc, hatom y hyc, hv]
      rw [hport' x hxc, endLift_coupon_atom r hnd c hc ρ x hxc, hatom x hxc] at hT
      exact (typesPort_of_tabJoined T X ws NT ra cutsAt st tw P segs (hTab c hc x y hcj hoff) _ _).mpr hT
    · -- across a composite: one port, the lift moved by the factor of the join
      have hin' : ∀ c ∈ recipeTriples r, Expr.joinPartner ws0 listOne tsrc (.coupon c.1 c.2.1 c.2.2) x ≠ some y :=
        fun c hc h => hin ⟨c, hc, h⟩
      have hj := endLift_join T ws0 listOne tsrc segs r hnd hlen hseg hw ρ offV leaf fr hleaf hlet hu x y hxy hin'
      unfold EndTyped at hT ⊢
      rw [hport x y hxy hin', hv, ← mul_assoc, hj]
      exact hT
  · -- across a letter
    simp only [Expr.cutPartner, ↓reduceIte] at hxy
    split_ifs at hxy
    obtain rfl := Option.some.inj hxy
    simp only [↓reduceIte, one_mul] at hv
    rw [hv]
    obtain ⟨w, hwm, hxw⟩ := List.mem_flatMap.mp hx
    obtain ⟨hw1, hw2⟩ := (Expr.mem_posWord ws0).mp hxw
    have hm : x.1.1 ∈ r.addresses := hw1 ▸ hwm
    have hl : x.1.2 < (ws.word (ra x.1.1)).length := by rw [hlen _ hm, hw1]; exact hw2
    have hp := hpiece x.1 hx
    obtain ⟨x1, b⟩ := x
    rcases endDual_not_both r x1 with h1 | h1
    · cases h2 : endDual r (x1, false)
      · exact (endTyped_letter_plain h1 h2 b ρ (val (x1, b))).mp hT
      · cases b
        · exact (endTyped_letter_dual hmate hm hl hp h2 h1 ρ (val (x1, false))).mp hT
        · exact (endTyped_letter_dual hmate hm hl hp h2 h1 ρ (val (x1, true))).mpr hT
    · cases h2 : endDual r (x1, true)
      · exact (endTyped_letter_plain h2 h1 b ρ (val (x1, b))).mp hT
      · cases b
        · exact (endTyped_letter_dual hmate hm hl hp h2 h1 ρ (val (x1, false))).mpr hT
        · exact (endTyped_letter_dual hmate hm hl hp h2 h1 ρ (val (x1, true))).mp hT

/-- **Every end of a cut strand is typed when its anchor is** (Lemma 14.34: of several starts of a strand one is chosen
and its slot transported; Lemma 14.37): the walk from an end without a partner visits every end of its cut strand, and
the typing passes along each of its steps. -/
theorem endTyped_of_anchor (hmate : ∀ x, T.σ (X.letterOf (dualLetter x)) = (T.σ (X.letterOf x))⁻¹)
    (ws0 : WordProgram) (listOne : ℕ → Bool) (tsrc : ℕ → ℕ → ℕ → ℕ → Option ℕ) (Cut : ℕ × ℕ → Prop)
    {r : Recipe} (hnd : r.addresses.Nodup) (hOnce : r.TablesOnce ws0 listOne tsrc)
    (hlen : ∀ a ∈ r.addresses, (ws.word (ra a)).length = (ws0.word a).length)
    (hseg : ∀ a ∈ r.addresses, (segs (ra a)).length = (ws0.word a).length) (hw : RecipeWordsC X ws NT ra cutsAt r)
    (rail : Letter → Bool)
    (hTab : ∀ c ∈ recipeTriples r, ∀ e e', Expr.joinPartner ws0 listOne tsrc (.coupon c.1 c.2.1 c.2.2) e = some e' →
      rail ((ws.word (ra e.1.1)).getD e.1.2 (0, false)) = false → TabJoined T X ws NT ra cutsAt P segs c e e')
    {ρ : H} {offV : ℕ} {leaf fr : ℕ → H}
    (hleaf : ∀ j < (CExpr.varKinds (recipeC NT ws ra cutsAt r)).length,
      leaf (offV + j) = varTwist T ((CExpr.occLifts (outPC T X ws) ρ (recipeC NT ws ra cutsAt r)).getD j none))
    (hlet : LetTyped X ws (recipeC NT ws ra cutsAt r)) (hu : LeavesUntwisted T X ws (recipeC NT ws ra cutsAt r))
    (hpiece : ∀ x ∈ Expr.positions ws0 r, segLetters X.letterOf P (((segs (ra x.1)).getD x.2 (0, false, false, 0)).1,
      ((segs (ra x.1)).getD x.2 (0, false, false, 0)).2.1) = [X.letterOf ((ws.word (ra x.1)).getD x.2 (0, false))])
    (hport : ∀ e e', Expr.joinPartner ws0 listOne tsrc r e = some e' →
      (∀ c ∈ recipeTriples r, Expr.joinPartner ws0 listOne tsrc (.coupon c.1 c.2.1 c.2.2) e ≠ some e') →
      endPort ra segs r e' = endPort ra segs r e)
    (hrj : ∀ e e', Expr.joinPartner ws0 listOne tsrc r e = some e' →
      rail ((ws.word (ra e'.1.1)).getD e'.1.2 (0, false)) = rail ((ws.word (ra e.1.1)).getD e.1.2 (0, false)))
    (val : (ℕ × ℕ) × Bool → H)
    (hval : ∀ u x y, Expr.cutPartner ws0 listOne tsrc Cut r u x = some y →
      val y = (if u then 1 else (joinFactor NT ws ra cutsAt segs ws0 listOne tsrc r offV x).eval leaf fr) * val x)
    {a : (ℕ × ℕ) × Bool} (ha : Expr.CutFree ws0 listOne tsrc Cut r a) (hapos : a.1 ∈ Expr.positions ws0 r)
    (hTa : EndTyped T X ws NT ra cutsAt st tw P segs r ρ (val a) a)
    {z : (ℕ × ℕ) × Bool} (hz : Expr.CutLinked ws0 listOne tsrc Cut r a z)
    (hoff : rail ((ws.word (ra z.1.1)).getD z.1.2 (0, false)) = false) :
    EndTyped T X ws NT ra cutsAt st tw P segs r ρ (val z) z := by
  obtain ⟨k, w, hk⟩ := Expr.cut_visit hnd hOnce ha hz
  have key : ∀ (k : ℕ) (s : ((ℕ × ℕ) × Bool) × Bool), s.1.1 ∈ Expr.positions ws0 r →
      rail ((ws.word (ra s.1.1.1)).getD s.1.1.2 (0, false)) = false →
      EndTyped T X ws NT ra cutsAt st tw P segs r ρ (val s.1) s.1 →
      ∀ q, pairSeq (Expr.cutPartner ws0 listOne tsrc Cut r) k s = some q →
        EndTyped T X ws NT ra cutsAt st tw P segs r ρ (val q.1) q.1 := by
    intro k
    induction k with
    | zero =>
        intro s _ _ hs q hq
        simp only [pairSeq, Option.some.injEq] at hq
        subst hq
        exact hs
    | succ k ih =>
        intro s hpos hoffs hs q hq
        simp only [pairSeq, pairStep] at hq
        cases hy : Expr.cutPartner ws0 listOne tsrc Cut r s.2 s.1 with
        | none => simp [hy] at hq
        | some y =>
            rw [hy] at hq
            simp only [Option.map_some, Option.bind_some] at hq
            have hypos : y.1 ∈ Expr.positions ws0 r := by
              cases hu' : s.2
              · rw [hu'] at hy
                simp only [Expr.cutPartner, Bool.false_eq_true, ↓reduceIte] at hy
                exact (Expr.joinPartner_mem ws0 listOne tsrc r hy).2
              · rw [hu'] at hy
                simp only [Expr.cutPartner, ↓reduceIte] at hy
                split_ifs at hy
                obtain rfl := Option.some.inj hy
                exact hpos
            exact ih (y, !s.2) hypos ((rail_cutPartner ws0 listOne tsrc Cut rail hrj hy).trans hoffs)
              (endTyped_step hmate ws0 listOne tsrc Cut hnd hlen hseg hw rail hTab hleaf hlet hu hpiece hport val hval
                hpos hoffs hy hs) q hq
  exact key k (a, Expr.startKind Cut a) hapos ((rail_of_cutLinked ws0 listOne tsrc Cut rail hrj hz).trans hoff) hTa
    (z, w) hk

end Walk

end SymPlGH.Record.Direct
