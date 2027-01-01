module

public import SymPlGH.Paper.Section14RecordPlusRunsUncupCupChain

/-!
# Taking away a chain of cups and a block of crossings keeps the runs (Lemma 14.40)

For `Record.UncupHyps` (from the record `r` with the cups of `fa` and the block of crossings to the record `r'`
without them), the chains of `r'` come from those of `r` by the colouring (`Record.UncupHyps.chains`): fix two
occurrences `B₁`, `B₂` of `r'` and colour every occurrence of `r`: one in the content of `fa` by the predicate of
`Record.UncupHyps.colourA`, one at a side of the block by the colour of the labels of its letters, any other by its
chaining to `B₁` in `r'`. Every step of `r` keeps the colour, since the two ends of a step stand at one vector of
labels; the occurrences of `r'` are coloured by their chaining to `B₁`; so the chain of `r` from `B₁` to `B₂` gives
one of `r'`.

With the runs of `Section14RecordPlusRunsUncupLinks`, the operation transfers the runs, with no new runs
(`Record.UncupHyps.runTransfer`), so it is a link of the row of operations (`Record.UncupHyps.runLink`) and keeps the
runs of the diagram (`Record.UncupHyps.plusRunInvW`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item

variable {P : PlusData} {Cat : PlusCatalogue P} {K : RecordKit}

namespace Record.UncupHyps

variable {r r' : Record} {fa fW : ℕ} {lo : Bool} {Pre Mv Rest Pw Qw : List RItem} {Ks : List (ℕ × ℕ × Bool)}
  {s : List Item × List Item} {pn : List ℕ}
  (H : Record.UncupHyps Cat K r r' fa fW lo Pre Mv Rest Pw Qw Ks s pn)
include H

/-! ## Occurrences in the two records -/

theorem sideOcc_up {q κ c : ℕ} {kd : ℕ × Bool} (h : Record.SideOcc Cat r' q κ c kd) : Record.SideOcc Cat r q κ c kd := by
  obtain ⟨h1, p', h2, hk⟩ := h
  have hκ : κ ∉ Ks.map Prod.fst := H.key_old h2
  refine ⟨?_, p', ?_, ?_⟩
  · rcases h1 with ⟨p'', hp, hc⟩ | ⟨p'', d, hp, hc⟩
    · exact .inl ⟨p'', (H.cross κ p'').mpr (.inl hp), hc⟩
    · exact .inr ⟨p'', d, (H.reads κ p'' d).mpr hp, hc⟩
  · rcases h2 with hp | ⟨d, hp⟩
    · exact .inl ((H.cross κ p').mpr (.inl hp))
    · exact .inr ⟨d, (H.reads κ p' d).mpr hp⟩
  · rw [← H.dual κ c hκ, ← H.prog]; exact hk

theorem cross_down {κ p : ℕ} (h : (κ, p) ∈ Record.crossingItems r) (hκ : κ ∉ Ks.map Prod.fst) :
    (κ, p) ∈ Record.crossingItems r' := by
  rcases (H.cross κ p).mp h with h | h
  · exact h
  · obtain ⟨k, hk, e⟩ := List.mem_map.mp h
    simp only [Prod.mk.injEq] at e
    exact absurd (List.mem_map.mpr ⟨k, hk, e.1⟩) hκ

theorem sideOcc_down {q κ c : ℕ} {kd : ℕ × Bool} (h : Record.SideOcc Cat r q κ c kd) (hκ : κ ∉ Ks.map Prod.fst) :
    Record.SideOcc Cat r' q κ c kd := by
  obtain ⟨h1, p', h2, hk⟩ := h
  refine ⟨?_, p', ?_, ?_⟩
  · rcases h1 with ⟨p'', hp, hc⟩ | ⟨p'', d, hp, hc⟩
    · exact .inl ⟨p'', H.cross_down hp hκ, hc⟩
    · exact .inr ⟨p'', d, (H.reads κ p'' d).mp hp, hc⟩
  · rcases h2 with hp | ⟨d, hp⟩
    · exact .inl (H.cross_down hp hκ)
    · exact .inr ⟨d, (H.reads κ p' d).mp hp⟩
  · rw [H.dual κ c hκ, H.prog]; exact hk

theorem occAt_up {f q : ℕ} {X : OccBlock}
    (h : OccAt (Cat.plusProgram r'.program) (Record.tagF Cat K r' f) (Cat.flatAddr r'.program q) X) :
    OccAt (Cat.plusProgram r.program) (Record.tagF Cat K r f) (Cat.flatAddr r.program q) X := by
  rw [H.prog] at h
  by_cases hfa : f = fa
  · subst hfa
    rw [H.tagA]
    exact occAtO_chainE_lift (Cat := Cat) (ws := r.program) _ _ h
  · rw [← H.tagO hfa]; exact h

/-- **An occurrence of `r'` is an occurrence of `r`.** -/
theorem block_up {q : ℕ} {B : WBlock} (h : Record.WBlockAt Cat K r' q B) : Record.WBlockAt Cat K r q B := by
  cases B with
  | content f X =>
    obtain ⟨hf, hX⟩ := h
    exact ⟨by rw [← H.len]; exact hf, H.occAt_up hX⟩
  | side κ c off rev => exact H.sideOcc_up h

theorem block_down_O {q f : ℕ} {X : OccBlock} (hfa : f ≠ fa) (h : Record.WBlockAt Cat K r q (.content f X)) :
    Record.WBlockAt Cat K r' q (.content f X) := by
  obtain ⟨hf, hX⟩ := h
  refine ⟨by rw [H.len]; exact hf, ?_⟩
  show OccAt (Cat.plusProgram r'.program) (Record.tagF Cat K r' f) (Cat.flatAddr r'.program q) X
  rw [H.prog, H.tagO hfa]; exact hX

/-- **An occurrence letter of `r'` is one of `r`.** -/
theorem occ_up {q p : ℕ} {x : WPos} (h : Record.WOcc Cat K r' q p x) : Record.WOcc Cat K r q p x := by
  cases x with
  | content f y =>
    obtain ⟨hf, hy⟩ := h
    refine ⟨by rw [← H.len]; exact hf, ?_⟩
    obtain ⟨hp, B, hB, rfl⟩ := (occLetter_iff _ _ _ _ _).mp hy
    rw [H.prog] at hp ⊢
    exact (occLetter_iff _ _ _ _ _).mpr ⟨hp, B, H.occAt_up hB, rfl⟩
  | side κ c k =>
    obtain ⟨hp, kd, hs, rfl⟩ := (wOcc_side_iff Cat K r' q p κ c k).mp h
    exact (wOcc_side_iff Cat K r q p κ c _).mpr
      ⟨by rw [← itemLen_prog (Cat := Cat) H.prog]; exact hp, kd, H.sideOcc_up hs, by rw [itemLen_prog H.prog]⟩

theorem joinSS_down {κ c k κ' c' k' : ℕ} (hκ : κ ∉ Ks.map Prod.fst)
    (h : Record.WJoin Cat K r (.side κ c k) (.side κ' c' k')) : Record.WJoin Cat K r' (.side κ c k) (.side κ' c' k') := by
  obtain ⟨rfl, ⟨p, hp, rfl, rfl, hk, rfl⟩ | ⟨p, d, hp, rfl, rfl, hpr⟩⟩ := h
  · refine ⟨rfl, .inl ⟨p, H.cross_down hp hκ, rfl, rfl, ?_, ?_⟩⟩
    · rw [itemLen_prog H.prog]; exact hk
    · rw [itemLen_prog H.prog]
  · exact ⟨rfl, .inr ⟨p, d, (H.reads κ p d).mp hp, rfl, rfl, by rw [readoutPairs_congr Cat H.prog]; exact hpr⟩⟩

/-! ## The chains -/

/-- **The chains of `r'` come from those of `r`** (see the head of the file). -/
theorem chains (hr : PlusRunInvW Cat K r) : Record.WRibbonsChain Cat K r' := by
  intro q hq hsh hex B₁ B₂ hB₁ hB₂
  obtain ⟨p₀, x₀, hx₀⟩ := hex
  have hqr : q < r.program.length := by rw [← H.prog]; exact hq
  have hpos : 0 < Record.itemLen Cat r' q := by
    cases x₀ with
    | side κ c k => exact Nat.lt_of_le_of_lt (Nat.zero_le _) hx₀.1
    | content f z =>
      obtain ⟨hp, -⟩ := hx₀.2
      rw [itemLen_eq_qLen hq]; exact Nat.lt_of_le_of_lt (Nat.zero_le _) hp
  have hL : Record.itemLen Cat r q = Record.itemLen Cat r' q := by rw [itemLen_prog H.prog]
  obtain ⟨χA, I1, I2, I3⟩ := H.colourA hq hpos B₁
  let good : WBlock → Prop := fun B => Record.WChainLinked Cat K r' q B₁ B
  let FV : ℕ → ℕ → ℕ → Bool → ℕ → ℕ × ℕ := fun κ c off rev p =>
    uncupFresh Cat r fW Mv Pw Ks (κ, c, occPos (Record.itemLen Cat r' q) (off, rev) p)
  let χ : WBlock → Prop := fun B => match B with
    | .content f X => if f = fa then χA X else good (.content f X)
    | .side κ c off rev => if κ ∈ Ks.map Prod.fst then uncupColour Cat K r' q B₁ (FV κ c off rev) else
        good (.side κ c off rev)
  have hstepG : ∀ {B B' : WBlock}, Record.WBlockAt Cat K r' q B → Record.WBlockAt Cat K r' q B' →
      Record.WStep Cat K r' q B B' → (good B ↔ good B') := by
    intro B B' hB hB' hs
    have hst : Record.WChainLinked Cat K r' q B B' := Relation.EqvGen.rel _ _ ⟨hB, hB', hs⟩
    exact ⟨fun h => Relation.EqvGen.trans _ _ _ h hst,
      fun h => Relation.EqvGen.trans _ _ _ h (Relation.EqvGen.symm _ _ hst)⟩
  -- a step of `r` keeps the colour
  have hstep : ∀ B B', Record.WBlockAt Cat K r q B → Record.WBlockAt Cat K r q B' → Record.WStep Cat K r q B B' →
      (χ B ↔ χ B') := by
    intro B B' hB hB' hs
    cases B with
    | content f X =>
      cases B' with
      | content f' X' =>
        obtain ⟨rfl, hst⟩ := hs
        by_cases hfa : f = fa
        · subst hfa
          simp only [χ, if_pos rfl]
          exact I2 X X' hB.2 hB'.2 hst
        · simp only [χ, if_neg hfa]
          refine hstepG (H.block_down_O hfa hB) (H.block_down_O hfa hB') ⟨rfl, ?_⟩
          show ChainStep (Cat.plusProgram r'.program) (Record.tagF Cat K r' f) (Cat.flatAddr r'.program q) X X'
          rw [H.prog, H.tagO hfa]; exact hst
      | side κ c off rev =>
        have hj : ∀ p < Record.itemLen Cat r' q, ∃ (j : ℕ) (b : Bool),
            (runTgt (Cat.plusProgram r.program) (Record.tagF Cat K r f) 0)[j]? =
              some (blockLetter (Cat.plusProgram r.program) (Cat.flatAddr r.program q) X p, b) ∧
            (Record.readingSlots Cat r f)[j]? = some (κ, c, occPos (Record.itemLen Cat r' q) (off, rev) p) := by
          intro p hp
          obtain ⟨-, j, b, h1, h2⟩ := hs p (by rw [hL]; exact hp)
          refine ⟨j, b, h1, ?_⟩
          rw [h2, hL]; rfl
        choose j b hj1 hj2 using hj
        let jj : ℕ → ℕ := fun p => if h : p < Record.itemLen Cat r' q then j p h else 0
        have hjj1 : ∀ p (hp : p < Record.itemLen Cat r' q),
            (runTgt (Cat.plusProgram r.program) (Record.tagF Cat K r f) 0)[jj p]? =
              some (blockLetter (Cat.plusProgram r.program) (Cat.flatAddr r.program q) X p, b p hp) := by
          intro p hp; simp only [jj, dif_pos hp]; exact hj1 p hp
        have hjj2 : ∀ p (hp : p < Record.itemLen Cat r' q),
            (Record.readingSlots Cat r f)[jj p]? = some (κ, c, occPos (Record.itemLen Cat r' q) (off, rev) p) := by
          intro p hp; simp only [jj, dif_pos hp]; exact hj2 p hp
        by_cases hfa : f = fa
        · subst hfa
          simp only [χ, if_pos rfl]
          set J : ℕ → ℕ × ℕ := fun p => (uncupLab Cat r f fW lo Pre Mv Rest Pw).getD (jj p) (0, 0) with hJ
          have hVJ : ∀ p (hp : p < Record.itemLen Cat r' q), (uncupLab Cat r f fW lo Pre Mv Rest Pw)[jj p]? = some (J p) := by
            intro p hp
            rcases H.slotA (hjj2 p hp) with ⟨-, hV⟩ | ⟨-, f', j', hV, -⟩
            · rw [hV]; simp only [hJ, List.getD_eq_getElem?_getD, hV, Option.getD_some]
            · rw [hV]; simp only [hJ, List.getD_eq_getElem?_getD, hV, Option.getD_some]
          have e3 := I3 X jj J hB.2 fun p hp => ⟨by
            simp only [tgtL, List.getElem?_map, hjj1 p hp, Option.map_some], hVJ p hp⟩
          rw [e3]
          by_cases hκ : κ ∈ Ks.map Prod.fst
          · simp only [if_pos hκ]
            refine uncupColour_congr fun p hp => ?_
            rcases H.slotA (hjj2 p hp) with ⟨-, hV⟩ | ⟨hk, -⟩
            · rw [hVJ p hp] at hV; exact Option.some.inj hV
            · exact absurd hκ hk
          · simp only [if_neg hκ]
            have hhit : uncupHits Cat K r' q J (.side κ c off rev) := by
              refine ⟨H.sideOcc_down hB' hκ, fun p hp => ?_⟩
              rcases H.slotA (hjj2 p hp) with ⟨hk, -⟩ | ⟨-, f', j', hV, hf', hs'⟩
              · exact absurd hk hκ
              · rw [hVJ p hp] at hV
                have e := Option.some.inj hV
                show (J p).1 < r'.faces.length ∧ (Record.readingSlots Cat r' (J p).1)[(J p).2]? = some _
                rw [e]
                exact ⟨by rw [H.len]; exact hf', hs'⟩
            exact uncupColour_iff hq hpos H.keyNode hhit
        · simp only [χ, if_neg hfa]
          have hf : f < r.faces.length := hB.1
          let J : ℕ → ℕ × ℕ := fun p => (f, jj p)
          have hcont : uncupHits Cat K r' q J (.content f X) := by
            refine ⟨H.block_down_O hfa hB, fun p hp => ⟨by rw [H.len]; exact hf, rfl, ?_⟩⟩
            show (Record.tgtF Cat K r' f)[jj p]? = _
            unfold Record.tgtF
            rw [H.tgt_eq_O hfa, List.getElem?_map, hjj1 p hp, H.prog]; rfl
          refine (uncupColour_iff hq hpos H.keyNode hcont).symm.trans ?_
          by_cases hκ : κ ∈ Ks.map Prod.fst
          · simp only [if_pos hκ]
            refine uncupColour_congr fun p hp => ?_
            rcases H.slotO hf hfa (hjj2 p hp) with ⟨-, -, he⟩ | ⟨hk, -⟩
            · exact he.symm
            · exact absurd hκ hk
          · simp only [if_neg hκ]
            have hhit : uncupHits Cat K r' q J (.side κ c off rev) := by
              refine ⟨H.sideOcc_down hB' hκ, fun p hp => ⟨by rw [H.len]; exact hf, ?_⟩⟩
              rcases H.slotO hf hfa (hjj2 p hp) with ⟨hk, -⟩ | ⟨-, hs'⟩
              · exact absurd hk hκ
              · exact hs'
            exact uncupColour_iff hq hpos H.keyNode hhit
    | side κ c off rev =>
      cases B' with
      | content f X => exact hs.elim
      | side κ' c' off' rev' =>
        obtain ⟨rfl, -⟩ := hs 0 (by rw [hL]; exact hpos)
        by_cases hκ : κ ∈ Ks.map Prod.fst
        · simp only [χ, if_pos hκ]
          refine uncupColour_congr fun p hp => ?_
          have hj := hs p (by rw [hL]; exact hp)
          simp only [wLetter_side, hL] at hj
          obtain ⟨-, ⟨p', hp', rfl, rfl, hk, he⟩ | ⟨p', d, hp', -⟩⟩ := hj
          · obtain ⟨k₀, hk₀, rfl, rfl⟩ := H.cross_fresh hp' hκ
            have e := H.fresh_cross hk₀ hk
            simp only [nearSide, farSide] at e
            simp only [FV]
            rw [he]; exact e
          · exact absurd hκ (H.readout_old hp')
        · simp only [χ, if_neg hκ]
          refine hstepG (H.sideOcc_down hB hκ) (H.sideOcc_down hB' hκ) fun p hp => ?_
          have hj := hs p (by rw [hL]; exact hp)
          simp only [wLetter_side, hL] at hj ⊢
          exact H.joinSS_down hκ hj
  -- the occurrences of `r'` are coloured by their chaining to `B₁`
  have hold : ∀ B, Record.WBlockAt Cat K r' q B → (χ B ↔ good B) := by
    intro B hB
    cases B with
    | content f X =>
      by_cases hfa : f = fa
      · subst hfa
        simp only [χ, if_pos rfl]
        refine I1 X ?_
        have := hB.2; rw [H.prog] at this; exact this
      · simp only [χ, if_neg hfa]
    | side κ c off rev =>
      obtain ⟨-, p', h2, -⟩ := hB
      simp only [χ, if_neg (H.key_old h2)]
  -- the chain of `r`
  have hch := hr.chains q hqr (fun h => hsh ((H.shared q hqr).mpr h)) ⟨p₀, x₀, H.occ_up hx₀⟩ B₁ B₂ (H.block_up hB₁)
    (H.block_up hB₂)
  have htr' : ∀ X Y, Record.WChainLinked Cat K r q X Y → (χ X ↔ χ Y) := by
    intro X Y h
    induction h with
    | rel a b hab => exact hstep a b hab.1 hab.2.1 hab.2.2
    | refl => exact Iff.rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  have htr := htr' B₁ B₂ hch
  exact (hold B₂ hB₂).mp (htr.mp ((hold B₁ hB₁).mpr (Relation.EqvGen.refl _)))

/-! ## The transfer of the runs -/

/-- **Taking away a chain of cups and a block of crossings transfers the runs**, with no new runs. -/
theorem runTransfer (hr : PlusRunInvW Cat K r) :
    Record.RunTransfer Cat K r r' id id (fun _ => False) (fun q => q < r.program.length) where
  newClosed := fun _ _ _ h => h.elim
  newArcs := fun _ _ h => h.elim
  newStarts := fun _ _ h => h.elim
  letter := fun x hx _ => H.letter x hx
  linkBack := fun x y h => by
    induction h with
    | rel a b hab => exact H.joinFwd a b hab
    | refl => exact Relation.EqvGen.refl _
    | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
    | trans _ _ _ _ _ ih₁ ih₂ => exact Relation.EqvGen.trans _ _ _ ih₁ ih₂
  linkEnd := fun x a hx _ ha _ h => by
    have := H.linkedBack h
    simp only [id] at this
    rw [H.back_letter hx, H.back_end ha] at this
    exact this
  wend := fun a ha => ⟨(H.wend_iff a).mp ha, id⟩
  wend' := fun a ha _ => (H.wend_iff a).mpr ha
  fbEnd := fun _ _ => rfl
  bfEnd := fun _ _ _ => rfl
  aux := fun a _ _ => (H.aux_iff a).symm
  start := fun a _ _ => (H.start_iff a).symm
  codes := H.codes hr
  chains := H.chains hr
  oldLeaf := fun q ⟨c, o, h⟩ => by
    by_contra hq
    rw [List.getD_eq_default _ _ (by rw [H.prog]; omega)] at h
    cases h
  oldLt := fun _ hq _ => hq
  oldNode := fun q _ => by rw [H.prog]
  shared := fun q hq => H.shared q hq
  leafOcc := fun _ _ p x hx => ⟨x, H.occ_up hx, Relation.EqvGen.refl _⟩
  newOcc := fun _ _ _ _ _ h => h

/-- **Taking away a chain of cups and a block of crossings is a link of the row of operations.** -/
theorem runLink : Record.RunLink Cat K r r' :=
  Record.RunLink.transfer fun hr => ⟨id, id, _, _, H.runTransfer hr⟩

/-- **Taking away a chain of cups and a block of crossings keeps the runs of the diagram.** -/
theorem plusRunInvW (hr : PlusRunInvW Cat K r) : PlusRunInvW Cat K r' :=
  plusRunInvW_of_runTransfer (H.runTransfer hr) hr

end Record.UncupHyps

end SymPlGH.Paper.Section14Record
