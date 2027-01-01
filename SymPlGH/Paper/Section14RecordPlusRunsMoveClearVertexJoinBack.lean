module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveClearVertexRegSide
public import SymPlGH.Paper.Section14RecordPlusRunsCompRight

/-!
# The joins of the cleared diagram go to runs of the diagram before it (Theorem 14.10, Lemma 14.23)

Two places joined on the cleared diagram go back (`Record.cvBack`) to places on one run of the diagram with the program
of the clearing written first (`cvJoinBack`): inside a content an old join, or a join at a placed cup between two
letters tracing to one; a letter of a target and the letter read at its place, an old pair or the two halves of one cup
(`cupGapPair_back`); the two sides of a crossing and the bends of a readout leaf, of the chains or of the other trees.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open Classical

variable {Pd : PlusData} (Cat : PlusCatalogue Pd) (K : RecordKit)

theorem crossingsKN_key {t : RTree} {κ p : ℕ} (h : (κ, p) ∈ t.crossingsKN) : κ ∈ t.keys :=
  RTree.ritems_keys t _ ((RTree.near_mem_ritems_iff t κ p).mpr h)

theorem readoutsKND_key {t : RTree} {κ p d : ℕ} (h : (κ, p, d) ∈ t.readoutsKND) : κ ∈ t.keys :=
  RTree.ritems_keys t _ ((RTree.readout_mem_ritems t κ p).mpr ⟨d, h⟩)

/-- **The readout leaves of the cleared record**, as triples: those of the other trees, and those of the chains. -/
theorem clearVertex_readout_cases {r : Record} {x ρ : ℕ} {ch : List RTree} {gp : List (Option ℕ)}
    {ws : WordProgram} (hd : r.clearData x = some (ρ, ch, gp, ws)) (hi : r.hubIndex x < r.vertexTrees.length)
    {e : ℕ × ℕ × ℕ} (he : e ∈ Record.readoutItems (r.clearVertex x)) :
    e ∈ (r.otherTrees x).flatMap RTree.readoutsKND ∨ e ∈ ch.flatMap RTree.readoutsKND := by
  unfold Record.readoutItems at he
  change _ ∈ List.flatMap _ (r.clearVertex x).rtrees at he
  rw [Record.clearVertex_rtrees hd] at he
  have hp := (clearBase_rtrees_perm (ch := ch) (gp := gp) (ws := ws) hi).flatMap_right RTree.readoutsKND
  rw [hp.mem_iff, List.flatMap_append, List.flatMap_cons, List.mem_append, List.mem_append,
    RTree.readoutsKND_collapse] at he
  rcases he with he | he | he
  · exact .inl he
  · obtain ⟨c, hc, h⟩ := List.mem_flatMap.mp he
    exact .inr (List.mem_flatMap.mpr ⟨c, (List.dropWhile_sublist _).subset hc, h⟩)
  · obtain ⟨c, hc, h⟩ := List.mem_flatMap.mp he
    exact .inr (List.mem_flatMap.mpr ⟨c, (List.takeWhile_sublist _).subset hc, h⟩)

section Hub

variable {letters : List ℕ} {r : Record} {x ρ : ℕ} {ch : List RTree} {gp : List (Option ℕ)} {ws : WordProgram}
  (hs : ClearSpot r x) (hS : StageInv K letters r) (hd : r.clearData x = some (ρ, ch, gp, ws))
include hs hS hd

/-- **The two halves of the cup at a gap go back to one old letter.** -/
theorem cupGapPair_back {tA tB : ℕ × ℕ × ℕ} (h : r.CupGapPair Cat x ws tA tB) :
    r.cvBackSide' Cat x ws tA.1 tA.2.1 tA.2.2 = r.cvBackSide' Cat x ws tB.1 tB.2.1 tB.2.2 := by
  obtain ⟨pre, post, itA, itB, A, B, P, S, o, e, ho, rfl, rfl⟩ := h
  have hA : (CTok.item itA, A ++ [PAtom.cupA P S]) ∈ r.hubTok x := by rw [e]; simp
  have hB : (CTok.item itB, PAtom.cupB P S :: B) ∈ r.hubTok x := by rw [e]; simp
  have cA := cvChunk_eq hs hS hd hA
  have cB := cvChunk_eq hs hS hd hB
  set n := (Cat.flatW (ws.word P)).length
  have gA := hubTok_good K hs hS hd hA (.cupA P S) (by simp)
  rcases gA with ⟨_, _, h⟩ | ⟨P', S', hPS, wS, hSo⟩
  · cases h
  have hPS' : P' = P ∧ S' = S := by rcases hPS with h | h <;> simp_all
  obtain ⟨rfl, rfl⟩ := hPS'
  have hn : atomsFlen Cat ws S' = n := by rw [atomsFlen, wS, flatW_dualWord_length]
  obtain ⟨v, hv⟩ := locateA_some Cat ws S' hSo (n - 1 - o) (by omega)
  have bA : backL Cat ws (A ++ [PAtom.cupA P' S']) (patomsFlen Cat ws A + o) = some v := by
    rw [backL_at Cat ws A [] _ (by simpa [PAtom.flen, PAtom.erase, CAtom.flen, CAtom.word] using ho)]
    exact hv
  have bB : backL Cat ws (PAtom.cupB P' S' :: B) (n - 1 - o) = some v := by
    have := backL_at Cat ws [] B (.cupB P' S') (k := n - 1 - o)
      (by simp [PAtom.flen, PAtom.erase, CAtom.flen, CAtom.word, flatW_dualWord_length]; omega)
    simp only [patomsFlen_nil, Nat.zero_add, List.nil_append] at this
    rw [this]; exact hv
  simp only [Record.cvBackSide', codeSide_sideCode, cA, cB, bA, bB]

/-- The back of a regular side is the side map back. -/
theorem cvBack_side (hS' : StageInv K letters (r.clearVertex x)) {κ c k : ℕ}
    (hreg : Record.WRegular Cat K (r.clearVertex x) (.side κ c k)) :
    r.cvBack Cat K x ws (.side κ c k) = r.cvBackSide Cat x ws κ c k := by
  unfold Record.cvBack
  rw [if_pos hreg]
  exact cvBackSide'_eq Cat K hs hS hd hS' hreg

/-- A side of an item of the other trees goes back to itself. -/
theorem cvBackSide_other {κ c k : ℕ} (hκ : κ ∈ (r.otherTrees x).flatMap RTree.keys) :
    r.cvBackSide Cat x ws κ c k = .side κ c k := by
  cases hcc : r.cvChunk x κ (codeSide c) with
  | none => simp [Record.cvBackSide, hcc]
  | some Ch' =>
    exfalso
    obtain ⟨it'', hit'', hk'', -⟩ := find?_mem_hub hcc
    have hc'' := (hubTok_item_iff K hs hS hd).mpr ⟨_, hit''⟩
    obtain ⟨c₀, hc₀, hi₀⟩ := List.mem_flatMap.mp hc''
    exact other_chain_keys K hs hS hd hκ (List.mem_flatMap.mpr ⟨c₀, hc₀, hk'' ▸ RTree.ritems_keys c₀ _ hi₀⟩)

theorem otherTrees_sub {T : RTree} (hT : T ∈ r.otherTrees x) : T ∈ (r.clearGrown x).rtrees := by
  rw [Record.clearGrown_rtrees]
  exact ((rtrees_perm_hub hs.hub_lt).mem_iff).mpr (List.mem_cons_of_mem _ hT)

/-- **Two sides joined on the cleared diagram go back to places on one old run.** -/
theorem cvJoinBack_side (hS' : StageInv K letters (r.clearVertex x)) {κ c k κ' c' k' : ℕ}
    (h : Record.WJoin Cat K (r.clearVertex x) (.side κ c k) (.side κ' c' k')) :
    Record.WLinked Cat K (r.clearGrown x) (r.cvBack Cat K x ws (.side κ c k)) (r.cvBack Cat K x ws (.side κ' c' k')) := by
  rw [cvBack_side Cat K hs hS hd hS' (.inr (.inr (.inl ⟨_, h⟩))),
    cvBack_side Cat K hs hS hd hS' (.inr (.inr (.inr ⟨_, h⟩)))]
  have hprog : (r.clearVertex x).program = (r.clearGrown x).program := by
    rw [Record.clearVertex_program hd, Record.clearGrown_program_eq hd]
  obtain ⟨rfl, ⟨p, hp, rfl, rfl, hk, rfl⟩ | ⟨p, d, hp, rfl, rfl, hpr⟩⟩ := h
  · rcases (clearVertex_crossing_iff hd hs.hub_lt κ p).mp hp with ⟨T, hT, hTc⟩ | hch
    · have hκ : κ ∈ (r.otherTrees x).flatMap RTree.keys := List.mem_flatMap.mpr ⟨T, hT, crossingsKN_key hTc⟩
      rw [cvBackSide_other Cat K hs hS hd hκ, cvBackSide_other Cat K hs hS hd hκ]
      have hp₀ : (κ, p) ∈ Record.crossingItems (r.clearGrown x) :=
        List.mem_flatMap.mpr ⟨T, otherTrees_sub K hs hS hd hT, hTc⟩
      have hl : Record.itemLen Cat (r.clearVertex x) p = Record.itemLen Cat (r.clearGrown x) p := by
        simp [Record.itemLen, hprog]
      rw [hl] at hk ⊢
      exact Relation.EqvGen.rel _ _ ⟨rfl, .inl ⟨p, hp₀, rfl, rfl, hk, rfl⟩⟩
    · exact cvBack_cross_linked Cat hs hS hd hch hk
  · rcases clearVertex_readout_cases hd hs.hub_lt hp with hT | hch
    · obtain ⟨T, hT, hTc⟩ := List.mem_flatMap.mp hT
      have hκ : κ ∈ (r.otherTrees x).flatMap RTree.keys := List.mem_flatMap.mpr ⟨T, hT, readoutsKND_key hTc⟩
      rw [cvBackSide_other Cat K hs hS hd hκ, cvBackSide_other Cat K hs hS hd hκ]
      have hp₀ : (κ, p, d) ∈ Record.readoutItems (r.clearGrown x) :=
        List.mem_flatMap.mpr ⟨T, otherTrees_sub K hs hS hd hT, hTc⟩
      rw [readoutPairs_congr Cat hprog] at hpr
      exact Relation.EqvGen.rel _ _ ⟨rfl, .inr ⟨p, d, hp₀, rfl, rfl, hpr⟩⟩
    · exact cvBack_readout_linked Cat hs hS hd hch hpr

omit hs hS in
/-- The statement of the face `f` with the cups of `Record.cvSS`. -/
theorem cvAlign (hAlign : ∀ f < r.faces.length, ClearFaceAlign Cat K r x ws f) {f : ℕ} (hf : f < r.faces.length) :
    ∃ θ : ℕ → ℕ,
    Record.nodeTagged Cat K (r.clearVertex x) (Record.faceContent (r.clearVertex x) f) =
      Cat.chainE ws (r.cvE₀ Cat K x f) (r.cvSS Cat K x ws f) ∧
    StrictMono θ ∧
    (∀ j₀ < (runTgt (Cat.plusProgram ws) (r.cvE₀ Cat K x f) 0).length, ∃ vb₀ vb,
      (runTgt (Cat.plusProgram ws) (r.cvE₀ Cat K x f) 0)[j₀]? = some vb₀ ∧
      (runTgt (Cat.plusProgram ws) (Cat.chainE ws (r.cvE₀ Cat K x f) (r.cvSS Cat K x ws f)) 0)[θ j₀]? = some vb ∧
      Cat.traceR ws (Cat.plusProgram ws) (r.cvE₀ Cat K x f) (r.cvSS Cat K x ws f).reverse vb.1 = .inl vb₀.1 ∧
      ((Record.readingSlots Cat (r.clearVertex x) f)[θ j₀]?).map (fun t => r.cvBackSide Cat x ws t.1 t.2.1 t.2.2) =
        ((Record.readingSlots Cat (r.clearGrown x) f)[j₀]?).map (fun t => WPos.side t.1 t.2.1 t.2.2)) ∧
    (∀ j < (runTgt (Cat.plusProgram ws) (Cat.chainE ws (r.cvE₀ Cat K x f) (r.cvSS Cat K x ws f)) 0).length,
      (∀ j₀ < (runTgt (Cat.plusProgram ws) (r.cvE₀ Cat K x f) 0).length, θ j₀ ≠ j) →
      ∃ vb u, (runTgt (Cat.plusProgram ws) (Cat.chainE ws (r.cvE₀ Cat K x f) (r.cvSS Cat K x ws f)) 0)[j]? = some vb ∧
        Cat.traceR ws (Cat.plusProgram ws) (r.cvE₀ Cat K x f) (r.cvSS Cat K x ws f).reverse vb.1 = .inr u ∧
        ∃ jA jB vbA vbB tA tB, (j = jA ∨ j = jB) ∧
          (∀ j' vb', (runTgt (Cat.plusProgram ws) (Cat.chainE ws (r.cvE₀ Cat K x f) (r.cvSS Cat K x ws f)) 0)[j']? =
              some vb' →
            Cat.traceR ws (Cat.plusProgram ws) (r.cvE₀ Cat K x f) (r.cvSS Cat K x ws f).reverse vb'.1 = .inr u →
              j' = jA ∨ j' = jB) ∧
          r.CupGapPair Cat x ws tA tB ∧
          (Record.readingSlots Cat (r.clearVertex x) f)[jA]? = some tA ∧
          (Record.readingSlots Cat (r.clearVertex x) f)[jB]? = some tB ∧
          (runTgt (Cat.plusProgram ws) (Cat.chainE ws (r.cvE₀ Cat K x f) (r.cvSS Cat K x ws f)) 0)[jA]? = some vbA ∧
          (runTgt (Cat.plusProgram ws) (Cat.chainE ws (r.cvE₀ Cat K x f) (r.cvSS Cat K x ws f)) 0)[jB]? = some vbB ∧
          Cat.traceR ws (Cat.plusProgram ws) (r.cvE₀ Cat K x f) (r.cvSS Cat K x ws f).reverse vbA.1 = .inr u ∧
          Cat.traceR ws (Cat.plusProgram ws) (r.cvE₀ Cat K x f) (r.cvSS Cat K x ws f).reverse vbB.1 = .inr u) ∧
    (∀ y u, RunLetter (Cat.plusProgram ws) (Cat.chainE ws (r.cvE₀ Cat K x f) (r.cvSS Cat K x ws f)) y →
      Cat.traceR ws (Cat.plusProgram ws) (r.cvE₀ Cat K x f) (r.cvSS Cat K x ws f).reverse y = .inr u →
      ∃ j vb, (runTgt (Cat.plusProgram ws) (Cat.chainE ws (r.cvE₀ Cat K x f) (r.cvSS Cat K x ws f)) 0)[j]? = some vb ∧
        Cat.traceR ws (Cat.plusProgram ws) (r.cvE₀ Cat K x f) (r.cvSS Cat K x ws f).reverse vb.1 = .inr u ∧
        ∀ j₀ < (runTgt (Cat.plusProgram ws) (r.cvE₀ Cat K x f) 0).length, θ j₀ ≠ j) := by
  have hA := hAlign f hf
  have e : r.cvSS Cat K x ws f = hA.choose := by unfold Record.cvSS; rw [dif_pos hA]
  obtain ⟨θ, h1, h2, h3, h4, h5⟩ := hA.choose_spec
  rw [← e] at h1 h3 h4 h5
  exact ⟨θ, h1, h2, h3, h4, h5⟩

omit hs hS in
theorem cvBack_content {f : ℕ} {y : ℕ × ℕ} (hreg : Record.WRegular Cat K (r.clearVertex x) (.content f y)) :
    r.cvBack Cat K x ws (.content f y) = r.cvBackContent Cat K x ws f y := by
  unfold Record.cvBack; rw [if_pos hreg]

omit hs hS in
theorem cvBack_side' {κ c k : ℕ} (hreg : Record.WRegular Cat K (r.clearVertex x) (.side κ c k)) :
    r.cvBack Cat K x ws (.side κ c k) = r.cvBackSide' Cat x ws κ c k := by
  unfold Record.cvBack; rw [if_pos hreg]

omit hs hS in
/-- **Two letters of a content joined on the cleared diagram go back to places on one old run.** -/
theorem cvJoinBack_content (hAlign : ∀ f < r.faces.length, ClearFaceAlign Cat K r x ws f) {f f' : ℕ}
    {y y' : ℕ × ℕ} (h : Record.WJoin Cat K (r.clearVertex x) (.content f y) (.content f' y')) :
    Record.WLinked Cat K (r.clearGrown x) (r.cvBack Cat K x ws (.content f y))
      (r.cvBack Cat K x ws (.content f' y')) := by
  rw [cvBack_content Cat K hd (.inr (.inr (.inl ⟨_, h⟩))), cvBack_content Cat K hd (.inr (.inr (.inr ⟨_, h⟩)))]
  obtain ⟨rfl, hf', φ, hj⟩ := h
  have hf : f < r.faces.length := by rwa [clearVertex_faces_length] at hf'
  obtain ⟨θ, hE, -⟩ := cvAlign Cat K hd hAlign hf
  rw [Record.clearVertex_program hd, hE, PlusCatalogue.runJoins_chainE] at hj
  rcases hj with hj | hj
  · obtain ⟨l1, l2⟩ := runJoins_lt _ _ 0 y y' φ hj
    simp only [Nat.zero_add] at l1 l2
    simp only [Record.cvBackContent, PlusCatalogue.traceR_old _ _ _ _ l1, PlusCatalogue.traceR_old _ _ _ _ l2]
    refine Relation.EqvGen.rel _ _ ⟨rfl, ?_, φ, ?_⟩
    · rw [clearGrown_faces]; exact hf
    · rw [Record.clearGrown_program_eq hd]; exact hj
  · have ht := PlusCatalogue.traceR_chainJoin _ _ _ hj
    simp only [Record.cvBackContent, ht]
    exact Relation.EqvGen.refl _

/-- **A letter of a content and the side read at its place on the cleared diagram go back to one old run.** -/
theorem cvJoinBack_read (hS' : StageInv K letters (r.clearVertex x))
    (hAlign : ∀ f < r.faces.length, ClearFaceAlign Cat K r x ws f) {f : ℕ} {y : ℕ × ℕ} {κ c k : ℕ}
    (h : Record.WJoin Cat K (r.clearVertex x) (.content f y) (.side κ c k)) :
    Record.WLinked Cat K (r.clearGrown x) (r.cvBack Cat K x ws (.content f y))
      (r.cvBack Cat K x ws (.side κ c k)) := by
  have hrS : Record.WRegular Cat K (r.clearVertex x) (.side κ c k) := .inr (.inr (.inr ⟨_, h⟩))
  rw [cvBack_content Cat K hd (.inr (.inr (.inl ⟨_, h⟩)))]
  obtain ⟨hf', j, b, hj, hsl⟩ := h
  have hf : f < r.faces.length := by rwa [clearVertex_faces_length] at hf'
  obtain ⟨θ, hE, -, hold, hnew, -⟩ := cvAlign Cat K hd hAlign hf
  rw [Record.clearVertex_program hd, hE] at hj
  have hjl : j < (runTgt (Cat.plusProgram ws) (Cat.chainE ws (r.cvE₀ Cat K x f) (r.cvSS Cat K x ws f)) 0).length := by
    by_contra hc; rw [List.getElem?_eq_none (by omega)] at hj; cases hj
  by_cases hθ : ∃ j₀ < (runTgt (Cat.plusProgram ws) (r.cvE₀ Cat K x f) 0).length, θ j₀ = j
  · obtain ⟨j₀, hj₀, rfl⟩ := hθ
    obtain ⟨vb₀, vb, h₀, h₁, htr, hslot⟩ := hold j₀ hj₀
    rw [hj] at h₁
    cases h₁
    rw [cvBack_side Cat K hs hS hd hS' hrS]
    rw [hsl] at hslot
    cases hs₀ : (Record.readingSlots Cat (r.clearGrown x) f)[j₀]? with
    | none => rw [hs₀] at hslot; cases hslot
    | some t₀ =>
      rw [hs₀] at hslot
      simp only [Option.map_some, Option.some.injEq] at hslot
      rw [hslot]
      simp only [Record.cvBackContent, htr]
      refine Relation.EqvGen.rel _ _ ⟨?_, j₀, vb₀.2, ?_, hs₀⟩
      · rw [clearGrown_faces]; exact hf
      · rw [Record.clearGrown_program_eq hd]; simpa using h₀
  · push_neg at hθ
    obtain ⟨vb, u, hvb, htr, jA, jB, vbA, vbB, tA, tB, hjAB, huniq, hcg, hsA, hsB, hvA, -, hrA, -⟩ :=
      hnew j hjl (fun j₀ hj₀ e => hθ j₀ hj₀ e)
    rw [hj] at hvb
    cases hvb
    rw [cvBack_side' Cat K hd hrS]
    simp only [Record.cvBackContent, htr]
    have hex : ∃ t, r.CupRead Cat K x ws f u t := ⟨tA, jA, vbA, hsA, by rw [hE]; exact hvA, hrA⟩
    rw [dif_pos hex]
    obtain ⟨j', vb', hs', hv', hr'⟩ := hex.choose_spec
    rw [hE] at hv'
    have hback : ∀ j'' t, (j'' = jA ∨ j'' = jB) → (Record.readingSlots Cat (r.clearVertex x) f)[j'']? = some t →
        r.cvBackSide' Cat x ws t.1 t.2.1 t.2.2 = r.cvBackSide' Cat x ws tA.1 tA.2.1 tA.2.2 := by
      rintro j'' t (rfl | rfl) ht
      · rw [hsA] at ht; cases ht; rfl
      · rw [hsB] at ht; cases ht; exact (cupGapPair_back Cat K hs hS hd hcg).symm
    rw [hback j' _ (huniq j' vb' hv' hr') hs', hback j (κ, c, k) hjAB hsl]
    exact Relation.EqvGen.refl _

/-- **The joins of the cleared diagram go back to runs of the diagram before it.** -/
theorem cvJoinBack (hS' : StageInv K letters (r.clearVertex x))
    (hAlign : ∀ f < r.faces.length, ClearFaceAlign Cat K r x ws f) (a b : WPos)
    (h : Record.WJoin Cat K (r.clearVertex x) a b) :
    Record.WLinked Cat K (r.clearGrown x) (r.cvBack Cat K x ws a) (r.cvBack Cat K x ws b) := by
  cases a with
  | content f y =>
    cases b with
    | content f' y' => exact cvJoinBack_content Cat K hd hAlign h
    | side κ c k => exact cvJoinBack_read Cat K hs hS hd hS' hAlign h
  | side κ c k =>
    cases b with
    | content f' y' => exact absurd h (by simp [Record.WJoin])
    | side κ' c' k' => exact cvJoinBack_side Cat K hs hS hd hS' h

end Hub

end SymPlGH.Paper.Section14Record
