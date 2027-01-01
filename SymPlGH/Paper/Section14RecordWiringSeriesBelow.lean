module

public import SymPlGH.Paper.Section14RecordPlusRunsSeries

/-!
# Operations in series below a bound on the program (Lemma 14.39 (d))

`Record.RunSeriesBelow N r r'`: the operations from `r` to `r'` act on the runs in series, the nodes of the program
below `N` being the old ones. The letters of `r'` are placed over those of `r` by a relation `place` (`place x y`: the
letter `x` of `r'` stands where the letter `y` of `r` stood); two placed letters lie on one run of `r'` exactly when
their places lie on one run of `r`; every letter of `r'` lies on the run of a placed letter, or on a run that the
operations add; the run of a placed letter has two ends when the run of its place has; an occurrence of an old node
lies on the run of a placed letter whose place lies on the run of an occurrence of the same letter of the node; the new nodes occur
along one run for each letter and form chains; the chains of an old node come from its chains in `r`.

Two such rows compose at one bound (`Record.RunSeriesBelow.trans`), so a node written by one operation and used by a
later one is new for the whole row; an operation in series (`Record.RunSeries`) is one at the length of the program
(`Record.RunSeries.below`); the clauses on `r'` alone come from the runs of its diagram
(`Record.RunSeriesBelow.of_plusRunInvW`); and at the length of the program of `r` the runs of the diagram are kept
(`plusRunInvW_of_seriesBelow`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record

variable {P : PlusData} (Cat : PlusCatalogue P) (K : RecordKit)

/-- **The placing of the letters of an operation in series below `N`**: the place relation with its clauses on the
runs and on the occurrences of the old nodes. -/
def Record.SeriesPlace (N : ℕ) (r r' : Record) : Prop :=
  ∃ place : WPos → WPos → Prop,
    (∀ x y, place x y → Record.WLetter Cat K r y) ∧
    (∀ x x' y y', place x y → place x' y' →
      (Record.WLinked Cat K r' x x' ↔ Record.WLinked Cat K r y y')) ∧
    (∀ x, Record.WLetter Cat K r' x → (∃ x' y, place x' y ∧ Record.WLinked Cat K r' x x') ∨
      (Record.TwoEnds Cat K r' x ∧ ∀ x', Record.WLinked Cat K r' x x' → ∀ y, ¬ place x' y)) ∧
    (∀ x y, place x y → Record.TwoEnds Cat K r y → Record.TwoEnds Cat K r' x) ∧
    (∀ q < N, ∀ p x, Record.WOcc Cat K r' q p x →
      ∃ x' y u, Record.WLinked Cat K r' x x' ∧ place x' y ∧ Record.WLinked Cat K r y u ∧ Record.WOcc Cat K r q p u)

/-- **The chains of an old node of an operation**: blocks of `r'` sent back to blocks of `r`, chains of `r` carried
forward, every block of `r'` on the chain of the image of its image. -/
def Record.SeriesChainsOld (N : ℕ) (r r' : Record) : Prop :=
  ∀ q < N, ¬ Record.SharedLeaf K r' q → (∃ p x, Record.WOcc Cat K r' q p x) →
    ∃ back fwd : WBlock → WBlock,
    (∀ B, Record.WBlockAt Cat K r' q B → Record.WBlockAt Cat K r q (back B)) ∧
    (∀ B B', Record.WBlockAt Cat K r q B → Record.WBlockAt Cat K r q B' → Record.WStep Cat K r q B B' →
      Record.WChainLinked Cat K r' q (fwd B) (fwd B')) ∧
    (∀ B, Record.WBlockAt Cat K r' q B → Record.WChainLinked Cat K r' q B (fwd (back B)))

/-- **Operations in series with the runs, below the bound `N` on the old nodes of the program** (Lemma
14.39(d)), from `r` to `r'`. -/
structure Record.RunSeriesBelow (N : ℕ) (r r' : Record) : Prop where
  series : Record.SeriesPlace Cat K N r r'
  codes : ∀ f f' e e', e ∈ markers (Record.nodeTagged Cat K r' (Record.faceContent r' f)) →
    e' ∈ markers (Record.nodeTagged Cat K r' (Record.faceContent r' f')) → f < r'.faces.length →
    f' < r'.faces.length → e.2.1 = e'.2.1 → f = f' ∧ e = e'
  starts : ∀ x, Record.WLetter Cat K r' x →
    ((∃ f y, f < r'.faces.length ∧ Record.WAuxEnd Cat K r' f y ∧ Record.WLinked Cat K r' x (.content f y)) ∨
     (∃ κ k, Record.WSideAux Cat r' κ k ∧ Record.WLinked Cat K r' x (.side κ 2 k))) →
    ∃! a, ((∃ f y, a = .content f y ∧ f < r'.faces.length ∧ Record.WStart Cat K r' f y) ∨
           (∃ κ k, a = .side κ 2 k ∧ Record.WSideStart Cat r' κ k)) ∧ Record.WLinked Cat K r' x a
  sharedNoOcc : ∀ q < r'.program.length, Record.SharedLeaf K r' q → ∀ p x, ¬ Record.WOcc Cat K r' q p x
  occNew : ∀ q < r'.program.length, N ≤ q → ¬ Record.SharedLeaf K r' q → ∀ p x y, Record.WOcc Cat K r' q p x →
    Record.WOcc Cat K r' q p y → Record.WLinked Cat K r' x y
  leafNew : ∀ q, IsProgLeaf r'.program q → ∀ q', IsProgLeaf r'.program q' →
    (N ≤ q ∨ N ≤ q') → ¬ Record.SharedLeaf K r' q → ¬ Record.SharedLeaf K r' q' →
      ∀ p p' x y, Record.WOcc Cat K r' q p x →
      Record.WOcc Cat K r' q' p' y → Record.WLinked Cat K r' x y → q = q' ∧ p = p'
  chainsNew : ∀ q < r'.program.length, N ≤ q → ¬ Record.SharedLeaf K r' q → (∃ p x, Record.WOcc Cat K r' q p x) →
    ∀ B B', Record.WBlockAt Cat K r' q B → Record.WBlockAt Cat K r' q B' → Record.WChainLinked Cat K r' q B B'
  chainsOld : Record.SeriesChainsOld Cat K N r r'
  progLeaf : ∀ q < N, (IsProgLeaf r'.program q ↔ IsProgLeaf r.program q)
  sharedOld : ∀ q < N, Record.SharedLeaf K r q → ∀ p x, ¬ Record.WOcc Cat K r' q p x

variable {Cat K}

/-- **The clauses on `r'` alone come from the runs of its diagram**: an operation keeping the runs of the diagram
is in series below `N` once its letters are placed, the chains of the old nodes carried, the old nodes kept
leaves, and a leaf shared before used by no wire after. -/
theorem Record.RunSeriesBelow.of_plusRunInvW {N : ℕ} {r r' : Record} (hr' : PlusRunInvW Cat K r')
    (hplace : Record.SeriesPlace Cat K N r r') (hchO : Record.SeriesChainsOld Cat K N r r')
    (hprog : ∀ q < N, (IsProgLeaf r'.program q ↔ IsProgLeaf r.program q))
    (hshared : ∀ q < N, Record.SharedLeaf K r q → ∀ p x, ¬ Record.WOcc Cat K r' q p x) :
    Record.RunSeriesBelow Cat K N r r' :=
  ⟨hplace, hr'.codes, hr'.starts, hr'.sharedNoOcc, fun q hq _ hsh p x y hx hy => hr'.ribbons q hq hsh p x y hx hy,
    fun q hl q' hl' _ hs hs' p p' x y hx hy hxy => hr'.leafWires q hl.1 q' hl'.1 hl.2 hl'.2 hs hs' p p' x y hx hy hxy,
    fun q hq _ hsh hex B B' hB hB' => hr'.chains q hq hsh hex B B' hB hB', hchO, hprog, hshared⟩

/-- **An operation in series is in series below the length of its program.** -/
theorem Record.RunSeries.below {r r' : Record} (h : Record.RunSeries Cat K r r') :
    Record.RunSeriesBelow Cat K r.program.length r r' := by
  obtain ⟨⟨place, hlet, hlink, hcover, hends, hocc⟩, hcodes, hstarts, hshno, hnew, hleafNew, hchN, hchO, hprog,
    hshared⟩ := h
  refine ⟨⟨fun x y => place x = some y, hlet, hlink, fun x hx => ?_, hends, fun q hq p x hx => ?_⟩,
    hcodes, hstarts, hshno, hnew, hleafNew, hchN, hchO, hprog, fun q hq hsr p x hx => ?_⟩
  · rcases hcover x hx with ⟨x', y, hp, hxx⟩ | ⟨h2, hn⟩
    · exact Or.inl ⟨x', y, hp, hxx⟩
    · exact Or.inr ⟨h2, fun x' hx' y (hy : place x' = some y) => by rw [hn x' hx'] at hy; simp at hy⟩
  · obtain ⟨x', y, hxx, hp, hy⟩ := hocc q hq p x hx
    exact ⟨x', y, y, hxx, hp, Relation.EqvGen.refl _, hy⟩
  · have hsr' := hshared q hq hsr
    have hlt : q < r'.program.length := by
      obtain ⟨⟨c, o, hco, -⟩, -⟩ := hsr'
      by_contra hn
      rw [List.getD_eq_default _ _ (by omega)] at hco
      cases hco
    exact hshno q hlt hsr' p x hx

/-- A map of blocks taking every step of `s` into a chain of `r'` takes every chain of `s` into a chain of `r'`. -/
theorem wChainLinked_map {s r' : Record} {q : ℕ} (fwd : WBlock → WBlock)
    (hf : ∀ B B', Record.WBlockAt Cat K s q B → Record.WBlockAt Cat K s q B' → Record.WStep Cat K s q B B' →
      Record.WChainLinked Cat K r' q (fwd B) (fwd B'))
    {A A' : WBlock} (h : Record.WChainLinked Cat K s q A A') : Record.WChainLinked Cat K r' q (fwd A) (fwd A') := by
  induction h with
  | rel A A' hs => exact hf A A' hs.1 hs.2.1 hs.2.2
  | refl => exact Relation.EqvGen.refl _
  | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
  | trans _ _ _ _ _ ih₁ ih₂ => exact Relation.EqvGen.trans _ _ _ ih₁ ih₂

/-- **Two rows in series below one bound compose.** -/
theorem Record.RunSeriesBelow.trans {N : ℕ} {r s r' : Record} (h₁ : Record.RunSeriesBelow Cat K N r s)
    (h₂ : Record.RunSeriesBelow Cat K N s r') : Record.RunSeriesBelow Cat K N r r' := by
  obtain ⟨⟨pl₁, hlet₁, hlink₁, hcover₁, hends₁, hocc₁⟩, -, -, -, -, -, -, hchO₁, hprog₁, hshared₁⟩ := h₁
  obtain ⟨⟨pl₂, hlet₂, hlink₂, hcover₂, hends₂, hocc₂⟩, hcodes, hstarts, hshno, hnew, hleafNew, hchN, hchO₂, hprog₂,
    hshared₂⟩ := h₂
  have hsymm : ∀ {t : Record} {a b : WPos}, Record.WLinked Cat K t a b → Record.WLinked Cat K t b a :=
    fun hab => Relation.EqvGen.symm _ _ hab
  have htrans : ∀ {t : Record} {a b c : WPos}, Record.WLinked Cat K t a b → Record.WLinked Cat K t b c →
      Record.WLinked Cat K t a c := fun hab hbc => Relation.EqvGen.trans _ _ _ hab hbc
  refine ⟨⟨fun x z => ∃ y y', pl₂ x y ∧ Record.WLinked Cat K s y y' ∧ pl₁ y' z, ?_, ?_, ?_, ?_, ?_⟩,
    hcodes, hstarts, hshno, hnew, hleafNew, hchN, ?_, fun q hq => (hprog₂ q hq).trans (hprog₁ q hq),
    fun q hq hsr p x hx => ?_⟩
  · rintro x z ⟨y, y', -, -, hz⟩
    exact hlet₁ y' z hz
  · rintro x x' z z' ⟨y₁, y₁', hp₁, hl₁, hz₁⟩ ⟨y₂, y₂', hp₂, hl₂, hz₂⟩
    rw [hlink₂ x x' y₁ y₂ hp₁ hp₂, ← hlink₁ y₁' y₂' z z' hz₁ hz₂]
    constructor
    · intro h; exact htrans (hsymm hl₁) (htrans h hl₂)
    · intro h; exact htrans hl₁ (htrans h (hsymm hl₂))
  · intro x hx
    rcases hcover₂ x hx with ⟨x', y, hp, hxx⟩ | ⟨h2, hn⟩
    · rcases hcover₁ y (hlet₂ x' y hp) with ⟨y'', z, hz, hyy⟩ | ⟨h2', hn'⟩
      · exact Or.inl ⟨x', z, ⟨y, y'', hp, hyy, hz⟩, hxx⟩
      · refine Or.inr ⟨twoEnds_of_linked Cat K hxx (hends₂ x' y hp h2'), ?_⟩
        rintro x'' hx'' z ⟨u, u', hu, huu, hz⟩
        have hyu : Record.WLinked Cat K s y u := (hlink₂ x' x'' y u hp hu).mp (htrans (hsymm hxx) hx'')
        exact hn' u' (htrans hyu huu) z hz
    · refine Or.inr ⟨h2, ?_⟩
      rintro x'' hx'' z ⟨u, u', hu, -, -⟩
      exact hn x'' hx'' u hu
  · rintro x z ⟨y, y', hp, hyy, hz⟩ h2
    exact hends₂ x y hp (twoEnds_of_linked Cat K hyy (hends₁ y' z hz h2))
  · intro q hq p x hx
    obtain ⟨x', y, u, hxx, hp, hyu, hou⟩ := hocc₂ q hq p x hx
    obtain ⟨y'', z, w, huy, hz, hzw, how⟩ := hocc₁ q hq p u hou
    exact ⟨x', z, w, hxx, ⟨y, y'', hp, htrans hyu huy, hz⟩, hzw, how⟩
  · intro q hq hsh hex
    obtain ⟨back₂, fwd₂, hb₂, hf₂, hbf₂⟩ := hchO₂ q hq hsh hex
    obtain ⟨p, x, hx⟩ := hex
    obtain ⟨-, -, u, -, -, -, hou⟩ := hocc₂ q hq p x hx
    obtain ⟨back₁, fwd₁, hb₁, hf₁, hbf₁⟩ :=
      hchO₁ q hq (fun h' => hshared₂ q hq h' p x hx) ⟨p, u, hou⟩
    refine ⟨fun B => back₁ (back₂ B), fun B => fwd₂ (fwd₁ B), fun B hB => hb₁ _ (hb₂ B hB),
      fun B B' hB hB' hst => wChainLinked_map fwd₂ hf₂ (hf₁ B B' hB hB' hst), fun B hB => ?_⟩
    exact Relation.EqvGen.trans _ _ _ (hbf₂ B hB) (wChainLinked_map fwd₂ hf₂ (hbf₁ _ (hb₂ B hB)))
  · obtain ⟨-, -, u, -, -, -, hou⟩ := hocc₂ q hq p x hx
    exact hshared₁ q hq hsr p u hou

/-- **Operations in series below the length of the program keep the runs of the diagram** (Lemma 14.40: "(R1)
holds after every operation, and (R2), (R3) have been verified in each of the four cases"). -/
theorem plusRunInvW_of_seriesBelow {r r' : Record} (h : PlusRunInvW Cat K r)
    (hs : Record.RunSeriesBelow Cat K r.program.length r r') : PlusRunInvW Cat K r' := by
  obtain ⟨⟨place, hlet, hlink, hcover, hends, hocc⟩, hcodes, hstarts, hshno, hnew, hleafNew, hchN, hchO, hprog,
    hshared⟩ := hs
  have hsymm : ∀ {a b : WPos}, Record.WLinked Cat K r' a b → Record.WLinked Cat K r' b a :=
    fun hab => Relation.EqvGen.symm _ _ hab
  have htrans : ∀ {a b c : WPos}, Record.WLinked Cat K r' a b → Record.WLinked Cat K r' b c →
      Record.WLinked Cat K r' a c := fun hab hbc => Relation.EqvGen.trans _ _ _ hab hbc
  have hchains : Record.WRibbonsChain Cat K r' := by
    intro q hq hsh hex B B' hB hB'
    by_cases hold : q < r.program.length
    · obtain ⟨back, fwd, hback, hf, hbf⟩ := hchO q hold hsh hex
      obtain ⟨p, x, hx⟩ := hex
      obtain ⟨-, -, y₀, -, -, -, hy₀⟩ := hocc q hold p x hx
      exact wChainLinked_of_maps Cat K back fwd hf hbf hB hB'
        (h.chains q hold (fun h' => hshared q hold h' p x hx) ⟨p, y₀, hy₀⟩ _ _ (hback B hB) (hback B' hB'))
    · exact hchN q hq (by omega) hsh hex B B' hB hB'
  refine ⟨hcodes, fun x hx => ?_, hstarts, hshno, hchains, fun q hq hsh p x y hx hy => ?_,
    fun q hq q' hq' hl hl' hs hs' p p' x y hx hy hxy => ?_⟩
  · rcases hcover x hx with ⟨x', y, hp, hxx⟩ | ⟨h2, -⟩
    · exact twoEnds_of_linked Cat K hxx (hends x' y hp (h.arcs y (hlet x' y hp)))
    · exact h2
  · by_cases hold : q < r.program.length
    · obtain ⟨x₁, y₁, u₁, hx₁, hp₁, hu₁, ho₁⟩ := hocc q hold p x hx
      obtain ⟨x₂, y₂, u₂, hx₂, hp₂, hu₂, ho₂⟩ := hocc q hold p y hy
      have hr := h.ribbons q hold (fun h' => hshared q hold h' p x hx) p u₁ u₂ ho₁ ho₂
      have h12 := (hlink x₁ x₂ y₁ y₂ hp₁ hp₂).mpr
        (Relation.EqvGen.trans _ _ _ hu₁ (Relation.EqvGen.trans _ _ _ hr (Relation.EqvGen.symm _ _ hu₂)))
      exact htrans hx₁ (htrans h12 (hsymm hx₂))
    · exact hnew q hq (by omega) hsh p x y hx hy
  · by_cases hold : q < r.program.length ∧ q' < r.program.length
    · obtain ⟨hqo, hqo'⟩ := hold
      obtain ⟨x₁, y₁, u₁, hx₁, hp₁, hu₁, ho₁⟩ := hocc q hqo p x hx
      obtain ⟨x₂, y₂, u₂, hx₂, hp₂, hu₂, ho₂⟩ := hocc q' hqo' p' y hy
      have hy12 := (hlink x₁ x₂ y₁ y₂ hp₁ hp₂).mp (htrans (hsymm hx₁) (htrans hxy hx₂))
      have h12 : Record.WLinked Cat K r u₁ u₂ :=
        Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ hu₁) (Relation.EqvGen.trans _ _ _ hy12 hu₂)
      have hlq := (hprog q hqo).mp ⟨hq, hl⟩
      have hlq' := (hprog q' hqo').mp ⟨hq', hl'⟩
      exact h.leafWires q hqo q' hqo' hlq.2 hlq'.2 (fun h' => hshared q hqo h' p x hx)
        (fun h' => hshared q' hqo' h' p' y hy) p p' u₁ u₂ ho₁ ho₂ h12
    · exact hleafNew q ⟨hq, hl⟩ q' ⟨hq', hl'⟩ (by omega) hs hs' p p' x y hx hy hxy

end SymPlGH.Paper.Section14Record
