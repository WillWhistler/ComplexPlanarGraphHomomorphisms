module

public import SymPlGH.Paper.Section14RecordPlusRunsUncupLinks
public import SymPlGH.Paper.Section14RecordPlusRunsFormChain

/-!
# Colouring the occurrences through a chain of cups (Lemma 14.40, the chains)

The chains of the record `r'` without the cups and the crossings come from those of `r` by a colouring. Fix a node
`q` and an occurrence `B₀` of `r'`. A vector `J` of places of the readings of `r'` (one for each letter of `q`) is
**coloured** when an occurrence of `r'` stands at its places (a hit: at the letters of a target, or at the letters of a
side read there) and is chained to `B₀` (`uncupColour`). Two hits of one vector are chained, since a content hit and a
side hit are one step apart (`Record.UncupHyps.hits_linked`); so the colour of a vector is the chaining of any of its
hits (`Record.UncupHyps.colour_iff`).

Through a chain of placed cups on an expression `X₀` whose target letters are labelled by places (`UncupInv`), a
predicate on the occurrences that agrees with a given one on `X₀`, is the same at the two ends of every step, and is the
colour of the labels at every occurrence standing at the target, extends over a placed cup with the labels of the cup
inserted (`uncupInv_cupStep`): an occurrence of the new leaves gets the colour of the labels of its letters, which the
identities and the two halves of the cup copy. Along the chain of cups of `fa` with the labels `uncupLab`, there is
such a predicate on the content of `fa` of `r` (`Record.UncupHyps.colourA`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item

variable {P : PlusData} {Cat : PlusCatalogue P} {K : RecordKit}

/-! ## The colour of a vector of places -/

variable (Cat K) in
/-- **An occurrence stands at the place `J p` at its letter `p`**: at the letter of the target of the face there, or at
the letter of the reading there. -/
def uncupHitAt (r' : Record) (q : ℕ) (J : ℕ → ℕ × ℕ) : WBlock → ℕ → Prop
  | .content g X, p => g = (J p).1 ∧ (Record.tgtF Cat K r' (J p).1)[(J p).2]? =
      some (blockLetter (Cat.plusProgram r'.program) (Cat.flatAddr r'.program q) X p)
  | .side κ c off rev, p => (Record.readingSlots Cat r' (J p).1)[(J p).2]? =
      some (κ, c, occPos (Record.itemLen Cat r' q) (off, rev) p)

variable (Cat K) in
/-- **An occurrence of `q` in `r'` standing at the places `J`.** -/
def uncupHits (r' : Record) (q : ℕ) (J : ℕ → ℕ × ℕ) (B : WBlock) : Prop :=
  Record.WBlockAt Cat K r' q B ∧ ∀ p < Record.itemLen Cat r' q, (J p).1 < r'.faces.length ∧ uncupHitAt Cat K r' q J B p

variable (Cat K) in
/-- **A coloured vector of places**: an occurrence standing there is chained to `B₀`. -/
def uncupColour (r' : Record) (q : ℕ) (B₀ : WBlock) (J : ℕ → ℕ × ℕ) : Prop :=
  ∃ B, uncupHits Cat K r' q J B ∧ Record.WChainLinked Cat K r' q B₀ B

theorem uncupColour_congr {r' : Record} {q : ℕ} {B₀ : WBlock} {J J' : ℕ → ℕ × ℕ}
    (h : ∀ p < Record.itemLen Cat r' q, J p = J' p) : uncupColour Cat K r' q B₀ J ↔ uncupColour Cat K r' q B₀ J' := by
  have key : ∀ {J J' : ℕ → ℕ × ℕ}, (∀ p < Record.itemLen Cat r' q, J p = J' p) →
      ∀ B, uncupHits Cat K r' q J B → uncupHits Cat K r' q J' B := by
    intro J J' h B ⟨hB, hp⟩
    refine ⟨hB, fun p hp' => ?_⟩
    obtain ⟨h1, h2⟩ := hp p hp'
    have e := h p hp'
    refine ⟨by rw [← e]; exact h1, ?_⟩
    cases B <;> simp only [uncupHitAt] at h2 ⊢ <;> rw [← e] <;> exact h2
  constructor
  · rintro ⟨B, hB, hl⟩; exact ⟨B, key h B hB, hl⟩
  · rintro ⟨B, hB, hl⟩; exact ⟨B, key (fun p hp => (h p hp).symm) B hB, hl⟩

/-- **Two occurrences standing at one vector of places are chained** (in a record whose keys have one node each). -/
theorem uncupHits_linked {r' : Record} {q : ℕ} (hq : q < r'.program.length) (hpos : 0 < Record.itemLen Cat r' q)
    (hkey : ∀ {κ p p' : ℕ}, ((κ, p) ∈ Record.crossingItems r' ∨ ∃ d, (κ, p, d) ∈ Record.readoutItems r') →
      ((κ, p') ∈ Record.crossingItems r' ∨ ∃ d, (κ, p', d) ∈ Record.readoutItems r') → p = p')
    {J : ℕ → ℕ × ℕ} {B B' : WBlock} (h₁ : uncupHits Cat K r' q J B) (h₂ : uncupHits Cat K r' q J B') :
    Record.WChainLinked Cat K r' q B B' := by
  have hQ : 0 < ((Cat.plusProgram r'.program).word (Cat.flatAddr r'.program q)).length := by
    rw [← itemLen_eq_qLen hq]; exact hpos
  -- a content hit and a side hit are one step apart
  have cs : ∀ {g : ℕ} {X : OccBlock} {κ c off : ℕ} {rev : Bool}, uncupHits Cat K r' q J (.content g X) →
      uncupHits Cat K r' q J (.side κ c off rev) → Record.WChainLinked Cat K r' q (.content g X) (.side κ c off rev) := by
    intro g X κ c off rev ⟨hX, hXp⟩ ⟨hS, hSp⟩
    refine Relation.EqvGen.rel _ _ ⟨hX, hS, ?_⟩
    have hg : g < r'.faces.length := hX.1
    refine wStep_content_side hg fun p hp => ?_
    obtain ⟨-, rfl, ht⟩ := hXp p hp
    obtain ⟨-, hs⟩ := hSp p hp
    unfold Record.tgtF at ht
    rw [List.getElem?_map] at ht
    cases hr : (runTgt (Cat.plusProgram r'.program) (Record.tagF Cat K r' (J p).1) 0)[(J p).2]? with
    | none => rw [hr] at ht; cases ht
    | some vb =>
      rw [hr] at ht
      simp only [Option.map_some, Option.some.injEq] at ht
      exact ⟨(J p).2, vb.2, by rw [hr, ← ht], hs⟩
  cases B with
  | content g X =>
    cases B' with
    | content g' X' =>
      obtain ⟨hX, hXp⟩ := h₁
      obtain ⟨hX', hXp'⟩ := h₂
      obtain ⟨-, rfl, h1⟩ := hXp 0 hpos
      obtain ⟨-, e, h2⟩ := hXp' 0 hpos
      subst e
      rw [h1] at h2
      have := blockLetter_zero_inj (ws := Cat.plusProgram r'.program) hQ hX.2 hX'.2 (Option.some.inj h2)
      subst this; exact Relation.EqvGen.refl _
    | side κ c off rev => exact cs h₁ h₂
  | side κ c off rev =>
    cases B' with
    | content g X => exact Relation.EqvGen.symm _ _ (cs h₂ h₁)
    | side κ' c' off' rev' =>
      obtain ⟨⟨-, p, hp, hk⟩, hSp⟩ := h₁
      obtain ⟨⟨-, p', hp', hk'⟩, hSp'⟩ := h₂
      obtain ⟨-, h1⟩ := hSp 0 hpos
      obtain ⟨-, h2⟩ := hSp' 0 hpos
      simp only [uncupHitAt] at h1 h2
      rw [h1] at h2
      simp only [Option.some.injEq, Prod.mk.injEq] at h2
      obtain ⟨rfl, rfl, h0⟩ := h2
      obtain rfl := hkey hp hp'
      have e := portOccs_eq_first hQ hk hk' (by rw [← itemLen_eq_qLen hq]; exact h0)
      simp only [Prod.mk.injEq] at e
      obtain ⟨rfl, rfl⟩ := e
      exact Relation.EqvGen.refl _

/-- **The colour of a vector is the chaining of any occurrence standing there.** -/
theorem uncupColour_iff {r' : Record} {q : ℕ} (hq : q < r'.program.length) (hpos : 0 < Record.itemLen Cat r' q)
    (hkey : ∀ {κ p p' : ℕ}, ((κ, p) ∈ Record.crossingItems r' ∨ ∃ d, (κ, p, d) ∈ Record.readoutItems r') →
      ((κ, p') ∈ Record.crossingItems r' ∨ ∃ d, (κ, p', d) ∈ Record.readoutItems r') → p = p')
    {B₀ : WBlock} {J : ℕ → ℕ × ℕ} {B : WBlock} (hB : uncupHits Cat K r' q J B) :
    uncupColour Cat K r' q B₀ J ↔ Record.WChainLinked Cat K r' q B₀ B := by
  constructor
  · rintro ⟨B', hB', hl⟩
    exact Relation.EqvGen.trans _ _ _ hl (uncupHits_linked hq hpos hkey hB' hB)
  · intro hl; exact ⟨B, hB, hl⟩

/-! ## Through a placed cup -/

variable (Cat) in
/-- **A predicate on the occurrences of an expression with labelled target** (see the head of the file): it agrees
with `Base` on the occurrences of `X₀`, is the same at the two ends of every step, and is the colour of the labels at
an occurrence standing at the target. -/
def UncupInv (ws : WordProgram) (Q n : ℕ) (X₀ : CExpr P.R.signature) (Base : OccBlock → Prop)
    (colour : (ℕ → ℕ × ℕ) → Prop) (E : CExpr P.R.signature) (V : List (ℕ × ℕ)) (χ : OccBlock → Prop) : Prop :=
  (∀ B, OccAtO Cat ws X₀ 0 Q B → (χ B ↔ Base B)) ∧
  (∀ B B', OccAtO Cat ws E 0 Q B → OccAtO Cat ws E 0 Q B' → ChainStep (Cat.plusProgram ws) E Q B B' → (χ B ↔ χ B')) ∧
  (∀ B (j : ℕ → ℕ) (J : ℕ → ℕ × ℕ), OccAtO Cat ws E 0 Q B →
    (∀ p < n, (tgtL (Cat.plusProgram ws) E 0)[j p]? = some (blockLetter (Cat.plusProgram ws) Q B p) ∧
      V[j p]? = some (J p)) → (χ B ↔ colour J))

theorem occAtO_leaf_lt {ws : WordProgram} {c : CExpr P.R.signature} {Q : ℕ} {B : OccBlock}
    (h : OccAtO Cat ws c 0 Q B) : B.leaf < leafCount c := by
  obtain ⟨e, he, h1, -⟩ := h
  have := leavesFrom_lt c 0 e he
  omega

theorem occAtO_comp_left {ws : WordProgram} {E G : CExpr P.R.signature} {Q : ℕ} {B : OccBlock}
    (h : OccAtO Cat ws (.comp E G) 0 Q B) (hl : B.leaf < leafCount E) : OccAtO Cat ws E 0 Q B := by
  rcases h.of_comp with h | h
  · exact h
  · exfalso
    obtain ⟨e, he, h1, -⟩ := h
    have := (leavesFrom_fst_bounds G _ he).1
    omega

section Step

variable {ws : WordProgram} {Q n : ℕ} {X₀ : CExpr P.R.signature} {Base : OccBlock → Prop}
  {colour : (ℕ → ℕ × ℕ) → Prop}

/-- **The predicate extends over a placed cup**, with the labels of the cup inserted at the cut. -/
theorem uncupInv_cupStep (hcol : ∀ J J', (∀ p < n, J p = J' p) → (colour J ↔ colour J'))
    (hn : Cat.qLen ws Q = n) (hn0 : 0 < n)
    {E : CExpr P.R.signature} {V : List (ℕ × ℕ)} {χ : OccBlock → Prop}
    (I : UncupInv Cat ws Q n X₀ Base colour E V χ) (hX : leafCount X₀ ≤ leafCount E)
    (A' D' : List (ℕ × Bool)) (y : ℕ × Bool) (hV : V.length = Cat.pLen ws A' + Cat.pLen ws D')
    (Uk : List (ℕ × ℕ)) (hU : Uk.length = (portWordAt (Cat.plusProgram ws) y).length) :
    ∃ χ', UncupInv Cat ws Q n X₀ Base colour (.comp E (Cat.cupStepM ws A' y D'))
      (V.take (Cat.pLen ws A') ++ Uk ++ Uk.reverse ++ V.drop (Cat.pLen ws A')) χ' := by
  obtain ⟨I1, I2, I3⟩ := I
  set off := leafCount E with hoff
  set cl := off + leafCount (Cat.idPorts ws A') with hcl
  set tA := (runTgt (Cat.plusProgram ws) (Cat.idPorts ws A') off).map Prod.fst with htA
  set tD := (runTgt (Cat.plusProgram ws) (Cat.idPorts ws D') (cl + 1)).map Prod.fst with htD
  set d := (portWordAt (Cat.plusProgram ws) y).length with hd
  have hsrc : srcLs (Cat.plusProgram ws) (Cat.cupStepM ws A' y D') off = tA ++ tD := by
    simp only [srcLs, PlusCatalogue.runSrc_cupStepM, List.map_append, htA, htD, hcl]
  have htgt : tgtL (Cat.plusProgram ws) (Cat.cupStepM ws A' y D') off = tA ++ (lts cl d ++ (lts cl d).reverse) ++ tD := by
    simp only [tgtL, PlusCatalogue.runTgt_cupStepM, List.map_append, List.map_reverse, lettersAt_fst_lts, htA, htD,
      hcl, hd]
  have hlA : tA.length = Cat.pLen ws A' := by rw [htA, List.length_map, PlusCatalogue.length_runTgt_idPorts]
  have hlD : tD.length = Cat.pLen ws D' := by rw [htD, List.length_map, PlusCatalogue.length_runTgt_idPorts]
  obtain ⟨hnd, hge⟩ := PlusCatalogue.cupSrcLetters_spec (Cat := Cat) (ws := ws) (Cat.plusProgram ws) E (A', y, D')
  have hnd' : (tA ++ tD).Nodup := by rw [← hsrc]; exact hnd
  obtain ⟨-, hAl⟩ := PlusCatalogue.idPorts_letters (Cat := Cat) (ws := ws) (Cat.plusProgram ws) A' off
  obtain ⟨-, hDl⟩ := PlusCatalogue.idPorts_letters (Cat := Cat) (ws := ws) (Cat.plusProgram ws) D' (cl + 1)
  let lam : ℕ × ℕ → ℕ × ℕ := fun x => if x.1 = cl then Uk.getD x.2 (0, 0) else V.getD ((tA ++ tD).idxOf x) (0, 0)
  have eq1 : (tA ++ tD).map lam = V := by
    have e : (tA ++ tD).map lam = (tA ++ tD).map fun x => V.getD ((tA ++ tD).idxOf x) (0, 0) := by
      refine List.map_congr_left fun x hx => ?_
      have hne : x.1 ≠ cl := by
        rcases List.mem_append.mp hx with hx | hx
        · have := (hAl x hx).2; omega
        · have := (hDl x hx).1; omega
      simp only [lam, if_neg hne]
    rw [e, map_idxOf_getD hnd' (by rw [List.length_append, hlA, hlD, hV])]
  have eqA : tA.map lam = V.take (Cat.pLen ws A') := by
    rw [← eq1, List.map_append, List.take_append_of_le_length (by rw [List.length_map, hlA]),
      List.take_of_length_le (by rw [List.length_map, hlA])]
  have eqD : tD.map lam = V.drop (Cat.pLen ws A') := by
    rw [← eq1, List.map_append, List.drop_append_of_le_length (by rw [List.length_map, hlA]),
      List.drop_of_length_le (by rw [List.length_map, hlA]), List.nil_append]
  have eqC : (lts cl d).map lam = Uk := by
    refine List.ext_getElem (by rw [List.length_map, length_lts, hU]) fun i h1 h2 => ?_
    simp [lts, lam, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2]
  have eq2 : (tgtL (Cat.plusProgram ws) (Cat.cupStepM ws A' y D') off).map lam =
      V.take (Cat.pLen ws A') ++ Uk ++ Uk.reverse ++ V.drop (Cat.pLen ws A') := by
    rw [htgt, List.map_append, List.map_append, List.map_append, List.map_reverse, eqA, eqC, eqD]
    simp only [List.append_assoc]
  have hgeT : ∀ x ∈ tgtL (Cat.plusProgram ws) (Cat.cupStepM ws A' y D') off, off ≤ x.1 := by
    intro x hx
    rw [htgt] at hx
    simp only [List.mem_append, List.mem_reverse] at hx
    rcases hx with (hx | hx | hx) | hx
    · exact (hAl x hx).1
    · obtain ⟨i, -, rfl⟩ := List.mem_map.mp hx; simp only [hcl]; omega
    · obtain ⟨i, -, rfl⟩ := List.mem_map.mp hx; simp only [hcl]; omega
    · have := (hDl x hx).1; omega
  have htgtE : tgtL (Cat.plusProgram ws) (.comp E (Cat.cupStepM ws A' y D')) 0 =
      tgtL (Cat.plusProgram ws) (Cat.cupStepM ws A' y D') off := by
    simp only [tgtL, runTgt, Nat.zero_add, hoff]
  refine ⟨fun B => if B.leaf < off then χ B else colour (fun p => lam (blockLetter (Cat.plusProgram ws) Q B p)),
    fun B hB => ?_, fun B B' hB hB' hs => ?_, fun B j J hB hJ => ?_⟩
  · -- the occurrences of `X₀`
    have := occAtO_leaf_lt hB
    dsimp only
    rw [if_pos (by omega)]; exact I1 B hB
  · -- the steps
    have hQn : ∀ p, p < ((Cat.plusProgram ws).word Q).length ↔ p < n := by intro p; rw [← hn]
    dsimp only
    rcases hs with ⟨l, s', t, hl, h1, h2, h3, h4⟩ | ⟨T, Sr, hT, hk⟩
    · -- a crossing: a leaf of `E`
      have hlE : (B.leaf, CExpr.table l s' t) ∈ leavesFrom E 0 := by
        simp only [leavesFrom, List.mem_append] at hl
        rcases hl with hl | hl
        · exact hl
        · exfalso
          rcases PlusCatalogue.leaves_cupStepM (Cat := Cat) (ws := ws) A' y D' _ _ hl with ⟨w, hw⟩ | hw
          · cases hw
          · simp only [Prod.mk.injEq] at hw; obtain ⟨-, hw⟩ := hw; cases hw
      have hlt : B.leaf < off := by have := leavesFrom_lt E 0 _ hlE; simpa using this
      have hlt' : B'.leaf < off := by rw [h1]; exact hlt
      rw [if_pos hlt, if_pos hlt']
      exact I2 B B' (occAtO_comp_left hB hlt) (occAtO_comp_left hB' hlt') (.inl ⟨l, s', t, hlE, h1, h2, h3, h4⟩)
    · simp only [compPairs, List.mem_cons, List.mem_append, Nat.zero_add] at hT
      rw [compPairs_cupStepM_nil Cat ws (Cat.plusProgram ws), List.mem_nil_iff, or_false] at hT
      rcases hT with hT | hT
      · -- the seam
        simp only [Prod.mk.injEq] at hT
        obtain ⟨rfl, rfl⟩ := hT
        obtain ⟨k0, hk0, hk0'⟩ := hk 0 ((hQn 0).mpr hn0)
        have hlt : B.leaf < off := by
          have hm := List.mem_of_getElem? hk0
          simp only [tgtL, List.mem_map] at hm
          obtain ⟨vb, hvb, hvb'⟩ := hm
          have := PlusCatalogue.runTgt_lt (Cat.plusProgram ws) E 0 vb hvb
          rw [hvb'] at this; simpa [blockLetter] using this
        have hge' : off ≤ B'.leaf := by
          have := hge _ (List.mem_of_getElem? hk0')
          simpa [blockLetter] using this
        rw [if_pos hlt, if_neg (by omega)]
        refine I3 B (fun p => if h : p < n then Classical.choose (hk p ((hQn p).mpr h)) else 0)
          (fun p => lam (blockLetter (Cat.plusProgram ws) Q B' p)) (occAtO_comp_left hB hlt) fun p hp => ?_
        rw [dif_pos hp]
        obtain ⟨e1, e2⟩ := Classical.choose_spec (hk p ((hQn p).mpr hp))
        refine ⟨e1, ?_⟩
        rw [← eq1, List.getElem?_map, ← hsrc]; exact congrArg (Option.map lam) e2
      · -- inside `E`
        obtain ⟨k0, hk0, hk0'⟩ := hk 0 ((hQn 0).mpr hn0)
        obtain ⟨hTb, hSb⟩ := compPairs_bound (Cat.plusProgram ws) E 0 hT
        have hlt : B.leaf < off := by
          have := hTb _ (List.mem_of_getElem? hk0); simpa [blockLetter] using this
        have hlt' : B'.leaf < off := by
          have := hSb _ (List.mem_of_getElem? hk0'); simpa [blockLetter] using this
        rw [if_pos hlt, if_pos hlt']
        exact I2 B B' (occAtO_comp_left hB hlt) (occAtO_comp_left hB' hlt') (.inr ⟨T, Sr, hT, hk⟩)
  · -- an occurrence at the target
    obtain ⟨h0, -⟩ := hJ 0 hn0
    rw [htgtE] at h0
    have hge' : off ≤ B.leaf := by
      have := hgeT _ (List.mem_of_getElem? h0); simpa [blockLetter] using this
    dsimp only
    rw [if_neg (show ¬ B.leaf < off by omega)]
    refine hcol _ _ fun p hp => ?_
    obtain ⟨e1, e2⟩ := hJ p hp
    rw [htgtE] at e1
    rw [← eq2, List.getElem?_map, e1] at e2
    exact Option.some.inj e2

end Step

end SymPlGH.Paper.Section14Record
