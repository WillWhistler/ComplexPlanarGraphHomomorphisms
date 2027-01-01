module

public import SymPlGH.Paper.Section14RecordPlusRunsChainExtraStarts
public import SymPlGH.Paper.Section14RecordPlusRunsTransRead

/-!
# The starts of the chains of `D⁺` are readers (Section 14.10, Lemma 14.47; Lemma 14.23)

A cut start of an auxiliary run is the first letter of the target of a transport, not of a colour crossing (whose
target starts with a colour letter, `cutStart_transport`); and every transport of `D⁺` is read at once
(`TransRead.read_after`), so the reader after it is found (`Record.bankWalk_isSome`). The letters of a chain from a
start lie on one run of the expansion with markers when its ribbon steps are those of letter nodes
(`Record.startChain_linked`), so a start found for a letter of an auxiliary run is auxiliary, and its normalisation
succeeds (`Record.normStart_isSome`).

**The specifications in the reader form**: the start of the ribbon of a letter node (`Record.startSteps_spec`) and the
start of the leaf of its own of a word node (`Record.extraSteps_spec`) carry a variable, their label
(`Record.startLabel`), with a chain to the letter.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record

variable {P : PlusData} {Cat : PlusCatalogue P} {K : RecordKit} {r : Record}

section Bank

variable (htr : Cat.TransColour) (hcov : r.Covered Cat K)
include htr hcov

/-- **The reader after a transport is found.** -/
theorem Record.bankWalk_isSome {o l : ℕ} {s t : ℕ × Bool}
    (hD : (o, CExpr.table l s t) ∈ leavesFrom (Record.plusD Cat K r) 0) (hs2 : s.2 = false) (hev : s.1 % 2 = 0) :
    (Record.bankWalk Cat K r o (portWordAt (Record.tws Cat K r) s).length).isSome := by
  have hTR : TransRead (Record.plusD Cat K r) :=
    Record.plusWith_transRead Cat (Record.fwdOut Cat K r) (Record.runStarts Cat K r) K r
  obtain ⟨Y, A, B, hsY, htY, -⟩ := goodTable_cutShape (table_plusD_good htr hcov hD)
  have ht : 0 < (portWordAt (Record.tws Cat K r) t).length := by
    show 0 < (portWordAt (Cat.plusProgram r.program) t).length
    rw [htY]; simp
  obtain ⟨⟨a, ha⟩, hj⟩ := TransRead.read_after (Record.tws Cat K r) 0 hTR hD hs2 hev ht
  have hread : Record.isReadAt Cat K r (o + 1) = true := by
    unfold Record.isReadAt
    rw [show (fun e : ℕ × CExpr P.R.signature => e.1 == o + 1) = (fun e' => e'.1 == (o + 1, CExpr.read a).1) from rfl,
      find?_of_mem ha]
  have hlist : ∃ lab, ((o, (portWordAt (Record.tws Cat K r) s).length), lab) ∈
      walkNbrs (Record.tws Cat K r) (Record.plusD Cat K r) (o + 1, 0) := by
    rcases runJoins_cases (Record.tws Cat K r) _ 0 hj with ⟨i, T, Sr, k, hi, hT, hS⟩ | ⟨o', e, he, hj'⟩
    · have hst : StepJoins (Record.tws Cat K r) (plusPasses (Record.tws Cat K r)) (Record.plusD Cat K r) (.band i k)
          (o, (portWordAt (Record.tws Cat K r) s).length) (o + 1, 0) := ⟨T, Sr, hi, hT, hS⟩
      exact ⟨_, List.mem_map.mpr ⟨_, (spanNbrs_band (Record.tws Cat K r) hst).2, rfl⟩⟩
    · have := leaf_join_fst (Record.tws Cat K r) (leavesFrom_isLeaf _ 0 _ he) hj'
      simp only at this; omega
  unfold Record.bankWalk
  simp only [hread, ↓reduceIte]
  obtain ⟨lab, hl⟩ := hlist
  have : ((walkNbrs (Record.tws Cat K r) (Record.plusD Cat K r) (o + 1, 0)).find?
      (fun p => p.1 == (o, (portWordAt (Record.tws Cat K r) s).length))).isSome := by
    rw [List.find?_isSome]
    exact ⟨_, hl, by simp⟩
  obtain ⟨p, hp⟩ := Option.isSome_iff_exists.mp this
  rw [hp]; rfl

/-- **A cut start of a letter without colour is the first letter of the target of a transport.** -/
theorem cutStart_transport (hinj : Cat.LettersApart) {x : ℕ × ℕ} (hx : CutStartAt Cat r (Record.plusD Cat K r) x)
    (hcol : colAt Cat r.program (leavesFrom (Record.plusTagged Cat K r).2 0) x = false) :
    ∃ o l s t, (o, CExpr.table l s t) ∈ leavesFrom (Record.plusD Cat K r) 0 ∧ s.2 = false ∧ s.1 % 2 = 0 ∧
      x = (o, (portWordAt (Record.tws Cat K r) s).length) := by
  obtain ⟨o, l, s, t, hD, hs2, rfl⟩ := hx
  refine ⟨o, l, s, t, hD, hs2, ?_, rfl⟩
  obtain ⟨-, ht2, q, hq, b, hst⟩ := table_plusD_good htr hcov hD
  rcases hst with ⟨sc, cc, hs1, ht1⟩ | ⟨M, N, hM, -, -, -, -, hs1, -⟩
  · exfalso
    have hT := (table_plusD_tagged htr hcov hD).1
    rw [colAt_of_leaf (leavesFrom_nodup _ 0) hT] at hcol
    have hw : portWordAt (Cat.plusProgram r.program) t =
        Cat.colourLetter sc cc :: (Cat.plusProgram r.program).word (Cat.portNode r.program q b) := by
      obtain ⟨t1, t2⟩ := t
      simp only at ht1 ht2
      subst ht1 ht2
      simp [portWordAt, Cat.word_catAddr r.program q hq]
    simp only [leafLetterF, Nat.lt_irrefl, ↓reduceIte, Nat.sub_self, hw, List.getElem?_cons_zero,
      Option.map_some, Option.getD_some] at hcol
    rw [colF_letter hinj (Cat.colourLetter_mem sc cc)] at hcol
    cases sc <;> cases cc <;> simp [PlusCatalogue.isColour, PlusCatalogue.colourLetter] at hcol
  · rw [hs1]; exact PlusCatalogue.transAddr_even Cat r.program q b M

end Bank

/-! ## The ribbon steps of the chains -/

variable (Cat K r) in
/-- **The ribbon steps of a chain are those of letter nodes** of the flattened prefix. -/
def Record.LetterRibbons (steps : List StartStep) : Prop :=
  ∀ s ∈ steps, ∀ X p d, s = .ribbon X p d → X < Cat.n0 r.program ∧ Record.isLetterNode Cat K r X = true

theorem Record.letterRibbons_append {a b : List StartStep} (ha : Record.LetterRibbons Cat K r a)
    (hb : Record.LetterRibbons Cat K r b) : Record.LetterRibbons Cat K r (a ++ b) := by
  intro s hs X p d he
  rcases List.mem_append.mp hs with h | h
  · exact ha s h X p d he
  · exact hb s h X p d he

theorem Record.letterRibbons_listed : ∀ {x y : ℕ × ℕ} {ls : List StartStep},
    ListedChain (walkNbrs (Record.tws Cat K r) (Record.plusD Cat K r)) x ls y → Record.LetterRibbons Cat K r ls
  | _, _, [], _ => fun s hs => absurd hs List.not_mem_nil
  | x, y, a :: ls, ⟨z, hz, h⟩ => by
      intro s hs X p d he
      rcases List.mem_cons.mp hs with rfl | hs
      · obtain ⟨⟨z', st⟩, -, hz'⟩ := List.mem_map.mp hz
        simp only [Prod.mk.injEq] at hz'
        obtain ⟨-, hz'⟩ := hz'
        rcases st with _ | ⟨st, d'⟩ <;> rw [← hz'] at he <;> cases he
      · exact Record.letterRibbons_listed h s hs X p d he

theorem Record.letterRibbons_nbr {x : ℕ × ℕ} {va : (ℕ × ℕ) × StartStep}
    (h : va ∈ walkNbrs (Record.tws Cat K r) (Record.plusD Cat K r) x) : ∀ X p d, va.2 ≠ .ribbon X p d := by
  intro X p d he
  obtain ⟨⟨z', st⟩, -, hz'⟩ := List.mem_map.mp h
  rw [← hz'] at he
  rcases st with _ | ⟨st, d'⟩ <;> cases he

theorem seed_pre {sd : (ℕ × ℕ) × (ℕ × ℕ) × (ℕ × ℕ) × List StartStep}
    (h : sd ∈ seedsOf (Record.tws Cat K r) (Record.plusD Cat K r)) : sd.2.2.2 = [] ∨ ∃ o, sd.2.2.2 = [.read o] := by
  obtain ⟨⟨o, e⟩, -, hs⟩ := List.mem_flatMap.mp h
  cases e with
  | read a =>
      simp only [leafSeeds, List.mem_cons, List.not_mem_nil, or_false] at hs
      rcases hs with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr ⟨o, rfl⟩
  | select ls =>
      rcases ls with _ | ⟨a, _ | _⟩
      · simp [leafSeeds] at hs
      · simp only [leafSeeds, List.mem_cons] at hs
        rcases hs with rfl | hs
        · exact Or.inl rfl
        · split at hs
          · simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
            subst hs; exact Or.inr ⟨o, rfl⟩
          · simp at hs
      · simp [leafSeeds] at hs
  | table l s t =>
      simp only [leafSeeds] at hs
      split at hs
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
        subst hs; exact Or.inl rfl
      · simp at hs
  | _ => simp [leafSeeds] at hs

/-- **The chains of the search** have the ribbon steps of the answers of the stopping test only. -/
theorem Record.seedWalk_letterRibbons {stop : ℕ × ℕ → Option (List StartStep)} {fuel : ℕ}
    (hstop : ∀ v tail, stop v = some tail → Record.LetterRibbons Cat K r tail) {x₀ : ℕ × ℕ} {steps : List StartStep}
    (h : seedWalk (Record.tws Cat K r) (Record.plusD Cat K r) stop fuel = some (x₀, steps)) :
    Record.LetterRibbons Cat K r steps := by
  obtain ⟨sd, hsd, hf⟩ := List.exists_of_findSome?_eq_some h
  obtain ⟨ls, hw, he⟩ := Option.map_eq_some_iff.mp hf
  simp only [Prod.mk.injEq] at he
  obtain ⟨-, rfl⟩ := he
  obtain ⟨ls₁, v, tail, rfl, hc, hv⟩ := degWalk_sound stop fuel _ _ ls hw
  refine Record.letterRibbons_append ?_ (Record.letterRibbons_append (Record.letterRibbons_listed hc) (hstop v tail hv))
  rcases seed_pre hsd with h0 | ⟨o, h0⟩ <;> rw [h0]
  · intro s hs; simp at hs
  · intro s hs X p d he; simp only [List.mem_singleton] at hs; subst hs; cases he

theorem Record.startWalk_letterRibbons {ℓ : ℕ} (hℓ : ℓ < Cat.n0 r.program) (hlet : Record.isLetterNode Cat K r ℓ = true)
    {x₀ : ℕ × ℕ} {steps : List StartStep} (h : Record.startWalk Cat K r ℓ = some (x₀, steps)) :
    Record.LetterRibbons Cat K r steps := by
  unfold Record.startWalk at h
  cases hC : Record.chainOfF Cat K r ℓ with
  | none => rw [hC] at h; cases h
  | some C =>
      rw [hC, Option.bind_some] at h
      refine Record.seedWalk_letterRibbons (fun v tail hv => ?_) h
      unfold Record.startStop at hv
      split_ifs at hv
      · cases hv; intro s hs; simp at hs
      · cases hv
        intro s hs X p d he
        simp only [List.mem_singleton] at hs
        subst hs
        cases he
        exact ⟨hℓ, hlet⟩

theorem Record.letterWalk_letterRibbons {x x₀ : ℕ × ℕ} {steps : List StartStep}
    (h : Record.letterWalk Cat K r x = some (x₀, steps)) : Record.LetterRibbons Cat K r steps := by
  unfold Record.letterWalk at h
  cases hs : seedWalk (Record.tws Cat K r) (Record.plusD Cat K r) (stopAt x) (Record.startFuel Cat K r) with
  | some w =>
      rw [hs, Option.orElse_some] at h
      cases h
      refine Record.seedWalk_letterRibbons (fun v tail hv => ?_) hs
      unfold stopAt at hv
      split_ifs at hv
      · cases hv; intro s hs; simp at hs
  | none =>
      rw [hs, Option.orElse_none] at h
      obtain ⟨cd, hcd, hf⟩ := List.exists_of_findSome?_eq_some h
      have hcd' : Record.LetterRibbons Cat K r cd.2.2 := by
        obtain ⟨ℓ, hℓ, hc⟩ := List.mem_flatMap.mp hcd
        rw [List.mem_range] at hℓ
        split at hc
        · rename_i hlet
          unfold Record.ribbonCands at hc
          split at hc
          · rename_i C s₀ p hC hW
            have hp := Record.startWalk_letterRibbons hℓ hlet hW
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
            rcases hc with rfl | rfl
            · exact hp
            · refine Record.letterRibbons_append hp ?_
              intro s hs X q d he
              simp only [List.mem_singleton] at hs
              subst hs; cases he; exact ⟨hℓ, hlet⟩
          · simp at hc
        · simp at hc
      unfold Record.fromCand at hf
      split at hf
      · cases hf; exact hcd'
      · obtain ⟨va, hva, hw⟩ := List.exists_of_findSome?_eq_some hf
        obtain ⟨ls, hls, he⟩ := Option.map_eq_some_iff.mp hw
        cases he
        obtain ⟨ls₁, w, tail, rfl, hc, hstop⟩ := degWalk_sound (stopAt x) _ _ _ ls hls
        refine Record.letterRibbons_append hcd' ?_
        intro s hs X q d he
        rcases List.mem_cons.mp hs with rfl | hs
        · exact absurd he (Record.letterRibbons_nbr hva X q d)
        · rcases List.mem_append.mp hs with hs | hs
          · exact Record.letterRibbons_listed hc s hs X q d he
          · unfold stopAt at hstop
            split_ifs at hstop
            cases hstop; simp at hs

/-! ## Chains lie on runs -/

section Linked

variable {wl : ℕ → Word}
  (hinj : Cat.LettersApart) (htr : Cat.TransColour) (hl : Cat.WordsListed r.program)
  (hold : Cat.OldWords r.program) (hwt : r.WellTyped K) (hcov : r.Covered Cat K)
  (hroot : r.rootNode < r.exprs.length)
  (hwords : (nodeValue K r r.rootNode).src = [] ∧ (nodeValue K r r.rootNode).tgt = [])
  (hLW : Record.LeafWires Cat K r) (hLC : Record.LegWiresC Cat K r) (hR : Record.Ribbons Cat K r)
  {root : ℕ} (hc : r.IsClosed root) (hinv : PlusRunInvW Cat K r) (hflatT : Cat.FlatTops r.program)
  (hf : ∀ ws, Cat.flat ws = flatD wl ws) (ha : ∀ ws, Cat.flatAddr ws = flatAddrD wl ws)

include htr hcov hLC hR hc hinv hflatT hf ha in
/-- **A chain from a start lies on one run** of the expansion with markers, when its ribbon steps are those of letter
nodes. -/
theorem Record.startChain_linked : ∀ {x y : ℕ × ℕ} {steps : List StartStep}, Record.LetterRibbons Cat K r steps →
    Record.StartChainOK Cat K r (Record.plusD Cat K r) (plusPasses (Record.tws Cat K r)) x steps y →
    RunLinked (Record.tws Cat K r) (Record.plusTagged Cat K r).2 x y
  | x, y, [], _, h => by rw [show x = y from h]; exact Relation.EqvGen.refl _
  | x, y, .step st true :: rest, hr, ⟨z, h1, h2⟩ => by
      obtain ⟨φ, hj⟩ := stepJoins_adjD h1
      have hxz : RunLinked (Record.tws Cat K r) (Record.plusTagged Cat K r).2 x z := by
        rcases hj with hj | hj
        · exact runLinked_of_joinD htr hcov hj
        · exact Relation.EqvGen.symm _ _ (runLinked_of_joinD htr hcov hj)
      exact Relation.EqvGen.trans _ _ _ hxz
        (Record.startChain_linked (fun s hs => hr s (List.mem_cons_of_mem _ hs)) h2)
  | x, y, .step st false :: rest, hr, ⟨z, h1, h2⟩ => by
      obtain ⟨φ, hj⟩ := stepJoins_adjD h1
      have hxz : RunLinked (Record.tws Cat K r) (Record.plusTagged Cat K r).2 x z := by
        rcases hj with hj | hj
        · exact Relation.EqvGen.symm _ _ (runLinked_of_joinD htr hcov hj)
        · exact runLinked_of_joinD htr hcov hj
      exact Relation.EqvGen.trans _ _ _ hxz
        (Record.startChain_linked (fun s hs => hr s (List.mem_cons_of_mem _ hs)) h2)
  | x, y, .read o :: rest, hr, ⟨⟨a, ha'⟩, hx, h2⟩ => by
      subst hx
      have hj : RunJoins (Record.tws Cat K r) (Record.plusD Cat K r) 0 (o, 1) (o, 0) false := by
        rcases ha' with ha' | ha'
        · exact runJoins_of_mem_leaf _ _ 0 ha' ⟨rfl, rfl, rfl⟩
        · exact runJoins_of_mem_leaf _ _ 0 (freeSelects_sub _ 0 _ ha') ⟨0, by simp, rfl, rfl, rfl⟩
      exact Relation.EqvGen.trans _ _ _ (runLinked_of_joinD htr hcov hj)
        (Record.startChain_linked (fun s hs => hr s (List.mem_cons_of_mem _ hs)) h2)
  | x, y, .ribbon X p dir :: rest, hr, h => by
      obtain ⟨hX, hlet⟩ := hr _ (List.mem_cons_self ..) X p dir rfl
      have hw1 := Record.flen_letter hlet
      have hL0 : 0 < Record.flen Cat K r X := by omega
      have hrest := fun s (hs : s ∈ rest) => hr s (List.mem_cons_of_mem _ hs)
      -- the two ends of the ribbon lie on one run
      have hends : ∀ C, Record.chainOfF Cat K r X = some C →
          RunLinked (Record.tws Cat K r) (Record.plusTagged Cat K r).2 (blockLetter (Record.tws Cat K r) X C.2.1 0)
            (blockLetter (Record.tws Cat K r) X C.2.2 0) := by
        intro C hC
        have hspec := (Record.chainOfF_spec htr hcov hc hinv hflatT hX hL0).1 C hC
        have hB1 := (hspec.cover _).mpr (List.mem_of_mem_head? hspec.path.1)
        have hB2 := (hspec.cover _).mpr (List.mem_of_mem_getLast? hspec.path.2.1)
        obtain ⟨i, hi, c, o, hgi, m, hm, hXe⟩ := Record.letterNode_spell hf hX hlet
        rw [hXe] at hB1 hB2 ⊢
        have h1 := Record.spellOcc_top hf ha hcov hi hgi hm hB1
        have h2 := Record.spellOcc_top hf ha hcov hi hgi hm hB2
        have hsh : ¬ Record.SharedLeaf K r i := fun hs => hLC i hi hs _ _ h1
        exact hR i hi hsh _ _ _ h1 h2
      cases dir with
      | true =>
          obtain ⟨C, -, hp, hC, rfl, h2⟩ := h
          have hp0 : p = 0 := by omega
          subst hp0
          exact Relation.EqvGen.trans _ _ _ (hends C hC) (Record.startChain_linked hrest h2)
      | false =>
          obtain ⟨C, -, hp, hC, rfl, h2⟩ := h
          have hp0 : p = 0 := by omega
          subst hp0
          exact Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ (hends C hC)) (Record.startChain_linked hrest h2)

include htr hcov in
/-- **The normalisation of an auxiliary start succeeds.** -/
theorem Record.normStart_isSome (hinj : Cat.LettersApart) {w : (ℕ × ℕ) × List StartStep}
    (hseed : Record.StartSeedAt Cat r (Record.plusD Cat K r) w.1)
    (hcol : colAt Cat r.program (leavesFrom (Record.plusTagged Cat K r).2 0) w.1 = false) :
    (Record.normStart Cat K r w).isSome := by
  unfold Record.normStart
  split
  · rfl
  · rename_i hv
    rcases hseed with ⟨v, hv'⟩ | hcut
    · exact absurd (List.any_eq_true.mpr ⟨_, hv', by simp⟩) hv
    · obtain ⟨o, l, s, t, hD, hs2, hev, he⟩ := cutStart_transport htr hcov hinj hcut hcol
      rw [he]
      have := Record.bankWalk_isSome htr hcov hD hs2 hev
      obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp this
      simp only [hb, Option.map_some, Option.isSome_some]

/-! ## The specifications in the reader form -/

include hinj htr hl hold hwt hcov hroot hwords hLW hLC hR hc hinv hflatT hf ha in
/-- **The start of the ribbon of a letter node** (Lemma 14.23, Lemma 14.47): for a flattened letter node `ℓ`
of `D⁺` with the chain `C`, when the run of the letter `t₁` of the first end of its ribbon has an auxiliary end, the
start of the ribbon is found; it carries a variable, its label, with a chain from it to `t₁`. -/
theorem Record.startSteps_spec {ℓ : ℕ} (hℓ : ℓ < Cat.n0 r.program) (hlet : Record.isLetterNode Cat K r ℓ = true)
    {C : Chain} (hC : Record.chainOfF Cat K r ℓ = some C)
    (haux : ∃ a, Record.AuxEnd Cat K r a ∧ RunLinked (Record.plusTagged Cat K r).1 (Record.plusTagged Cat K r).2
      (blockLetter (Record.tws Cat K r) ℓ C.2.1 0) a) :
    ∃ x₀, Record.startSeed Cat K r ℓ = some x₀ ∧
      (x₀, Record.startLabel Cat K r x₀) ∈ varLetters (Record.plusD Cat K r) 0 0 ∧
      Record.StartChainOK Cat K r (Record.plusD Cat K r) (plusPasses (Record.tws Cat K r)) x₀
        (Record.startSteps Cat K r ℓ) (blockLetter (Record.tws Cat K r) ℓ C.2.1 0) := by
  obtain ⟨x₁, steps, hw, hseed, hchain⟩ :=
    Record.startWalk_spec hinj htr hl hold hwt hcov hroot hwords hLW hLC hc hinv hflatT hf ha hℓ hlet hC haux
  obtain ⟨a, hA, hlink⟩ := haux
  have hlk := Record.startChain_linked htr hcov hLC hR hc hinv hflatT hf ha
    (Record.startWalk_letterRibbons hℓ hlet hw) hchain
  have hcol : colAt Cat r.program (leavesFrom (Record.plusTagged Cat K r).2 0) x₁ = false := by
    rw [Record.colAt_runLinked hinj htr hl hold hwt hcov hroot hwords (Relation.EqvGen.trans _ _ _ hlk hlink)]
    exact colAt_auxEnd htr hcov hinj hA
  obtain ⟨⟨x₀, st⟩, hn⟩ := Option.isSome_iff_exists.mp
    (Record.normStart_isSome htr hcov hinj (w := (x₁, steps)) hseed hcol)
  have hN : Record.startWalkN Cat K r ℓ = some (x₀, st) := by
    unfold Record.startWalkN; rw [hw, Option.bind_some]; exact hn
  obtain ⟨h1, h2⟩ := Record.startWalkN_sound hℓ hlet hC hN
  refine ⟨x₀, by simp [Record.startSeed, hN], h1, ?_⟩
  have : Record.startSteps Cat K r ℓ = st := by simp [Record.startSteps, hN]
  rw [this]; exact h2

include hinj htr hl hold hwt hcov hroot hwords hLW hLC hR hc hinv hflatT hf ha in
/-- **The start of the leaf of its own of a word node** (Lemma 14.23): for a bend on a port of a literal letter of the
catalogue, or a table, of `D⁺`, when the run of its letter has an auxiliary end, the start is found; it carries a
variable, its label, with a chain from it to the letter. -/
theorem Record.extraSteps_spec {e : ℕ × ℕ × CExpr P.R.signature}
    (he : e ∈ wordNodesFrom (Record.plusD Cat K r) 0 0)
    (hJ : (∃ q, (e.2.2 = .cup q ∨ e.2.2 = .cap q) ∧ isLitNode (Cat.plusProgram r.program) q.1 = true ∧
      Cat.n0 r.program ≤ q.1) ∨ ∃ l s t, e.2.2 = .table l s t)
    (haux : ∃ a, Record.AuxEnd Cat K r a ∧
      RunLinked (Record.plusTagged Cat K r).1 (Record.plusTagged Cat K r).2 (Record.extraTarget Cat K r e) a) :
    ∃ x₀, Record.extraSeed Cat K r e = some x₀ ∧
      (x₀, Record.startLabel Cat K r x₀) ∈ varLetters (Record.plusD Cat K r) 0 0 ∧
      Record.StartChainOK Cat K r (Record.plusD Cat K r) (plusPasses (Record.tws Cat K r)) x₀
        (Record.extraSteps Cat K r e) (Record.extraTarget Cat K r e) := by
  suffices hs : (Record.extraWalk Cat K r e).isSome by
    obtain ⟨⟨x₀, steps⟩, h⟩ := Option.isSome_iff_exists.mp hs
    obtain ⟨h1, h2⟩ := Record.extraWalk_sound h
    refine ⟨x₀, by simp [Record.extraSeed, h], h1, ?_⟩
    have : Record.extraSteps Cat K r e = steps := by simp [Record.extraSteps, h]
    rw [this]; exact h2
  obtain ⟨a, hA, hlink⟩ := haux
  have hmem := mem_leaves_of_wordNodes _ 0 0 e he
  rcases hJ with ⟨⟨q1, q2⟩, hq, hlit, hn0⟩ | ⟨l, s, t, hJ⟩
  · have htgt : Record.extraTarget Cat K r e = (e.2.1, 0) := by
      rcases hq with hq | hq <;> simp [Record.extraTarget, hq]
    rw [htgt] at hlink
    obtain ⟨c0, o0, hg⟩ : ∃ c0 o0, (Record.tws Cat K r).getD q1 .empty = .letter c0 o0 := by
      unfold isLitNode at hlit
      split at hlit
      · rename_i c0 o0 h; exact ⟨c0, o0, h⟩
      · cases hlit
    have hlen : ((Record.tws Cat K r).word q1).length = 1 := word_letter_len _ hg
    have hp1 : (portWordAt (Record.tws Cat K r) (q1, q2)).length = 1 := by rw [length_portWordAt]; exact hlen
    have hx : RunLetter (Record.tws Cat K r) (Record.plusD Cat K r) (e.2.1, 0) := by
      refine ⟨_, hmem, rfl, ?_⟩
      rcases hq with hq | hq <;> rw [hq] <;> simp [runSrc, runTgt, lettersAt, hp1]
    have hnports : ∀ d, (e.2.1, d) ∈ leavesFrom (Record.plusD Cat K r) 0 → d = e.2.2 := fun d hd => by
      have := leaf_unique_of hd hmem rfl; simp only [Prod.mk.injEq, true_and] at this; exact this
    have hsel : ∀ o ls, (o, CExpr.select ls) ∈ leavesFrom (Record.plusD Cat K r) 0 →
        ((e.2.1, 0) : ℕ × ℕ) ≠ (o, 0) ∧ ((¬ ∃ k, (((e.2.1, 0) : ℕ × ℕ).1, CExpr.occ k) ∈
          leavesFrom (Record.plusD Cat K r) 0) ∨
          ∀ φ, ¬ RunJoins (Record.tws Cat K r) (Record.plusD Cat K r) 0 (e.2.1, 0) (o, 0) φ) := by
      intro o ls hs
      refine ⟨fun h => ?_, Or.inl fun ⟨k, hk⟩ => ?_⟩
      · simp only [Prod.mk.injEq] at h
        rw [← h.1] at hs
        have := hnports _ hs
        rcases hq with hq | hq <;> rw [hq] at this <;> cases this
      · have := hnports _ hk
        rcases hq with hq | hq <;> rw [hq] at this <;> cases this
    have hxres : ∀ L B, L < Cat.n0 r.program → Record.isLetterNode Cat K r L = true →
        OccAt (Record.tws Cat K r) (Record.plusTagged Cat K r).2 L B →
        ((e.2.1, 0) : ℕ × ℕ) ≠ blockLetter (Record.tws Cat K r) L B 0 := by
      intro L B hL _ hB hEq
      have hleaf : B.leaf = e.2.1 := (congrArg Prod.fst hEq).symm
      have hpl := plain_of_occAt Cat K r htr hcov hL hB
      obtain ⟨e', he', hel, bp, hbp, -, hocc⟩ := hB
      have hD' := mem_plusD_of_plain Cat K r htr hcov he' (hpl e' he' hel)
      have hee := leaf_unique_of hD' hmem (by rw [hel, hleaf])
      rw [hee] at hbp
      have hbp' : bp = (0, (q1, q2)) := by
        rcases hq with hq | hq <;> simpa [hq, leafPorts] using hbp
      rw [hbp'] at hocc
      have h0 : portOccs (Record.tws Cat K r) L (q1, q2) = [] := by
        unfold portOccs
        simp only
        rw [subOcc_letter _ hg]
        simp only [show q1 ≠ L by omega, ↓reduceIte]
        rfl
      rw [h0] at hocc
      simp at hocc
    obtain ⟨⟨x₁, steps⟩, hw⟩ := Option.isSome_iff_exists.mp
      (Record.letterWalk_isSome hinj htr hl hold hwt hcov hroot hwords hLW hLC hR hc hinv hflatT hf ha hx
        ⟨a, hA, hlink⟩ hsel hxres)
    obtain ⟨hseed, hchain⟩ := Record.letterWalk_sound hw
    have hlk := Record.startChain_linked htr hcov hLC hR hc hinv hflatT hf ha
      (Record.letterWalk_letterRibbons hw) hchain
    have hcol : colAt Cat r.program (leavesFrom (Record.plusTagged Cat K r).2 0) x₁ = false := by
      rw [Record.colAt_runLinked hinj htr hl hold hwt hcov hroot hwords (Relation.EqvGen.trans _ _ _ hlk hlink)]
      exact colAt_auxEnd htr hcov hinj hA
    obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp
      (Record.normStart_isSome htr hcov hinj (w := (x₁, steps)) hseed hcol)
    unfold Record.extraWalk
    split
    · rename_i l s t h'
      rcases hq with hq | hq <;> rw [hq] at h' <;> cases h'
    · rw [hw, Option.bind_some, hb]; rfl
  · have hD : (e.2.1, CExpr.table l s t) ∈ leavesFrom (Record.plusD Cat K r) 0 := by rw [← hJ]; exact hmem
    have htgt : Record.extraTarget Cat K r e = (e.2.1, (portWordAt (Record.tws Cat K r) s).length) := by
      simp [Record.extraTarget, hJ]
    have hcolT : colAt Cat r.program (leavesFrom (Record.plusTagged Cat K r).2 0) (Record.extraTarget Cat K r e) =
        false := by
      rw [Record.colAt_runLinked hinj htr hl hold hwt hcov hroot hwords hlink]
      exact colAt_auxEnd htr hcov hinj hA
    have hcut : CutStartAt Cat r (Record.plusD Cat K r) (Record.extraTarget Cat K r e) :=
      ⟨e.2.1, l, s, t, hD, (table_plusD_tagged htr hcov hD).2, htgt⟩
    obtain ⟨o', l', s', t', hD', hs2, hev, hx⟩ := cutStart_transport htr hcov hinj hcut hcolT
    rw [htgt] at hx
    simp only [Prod.mk.injEq] at hx
    obtain ⟨rfl, -⟩ := hx
    have hee := leaf_unique_of hD hD' rfl
    simp only [Prod.mk.injEq, CExpr.table.injEq, true_and] at hee
    obtain ⟨-, rfl, -⟩ := hee
    unfold Record.extraWalk
    rw [hJ]
    exact Record.bankWalk_isSome htr hcov hD hs2 hev

end Linked

end SymPlGH.Paper.Section14Record
