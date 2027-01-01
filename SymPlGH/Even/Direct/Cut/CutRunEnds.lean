module

public import SymPlGH.Even.Direct.Cut.CutRunLabels

/-!
# The labels of the letters read by the positions with sharing at the keys

See Lemma 14.34.

Every decorated letter read by the positions with sharing at a key carries the label of the program at an end read by
the origin of the key (`expandM_build_ends`): every coordinate of every run of a segment at the key is the coordinate of
an end off the rails read by an item of its origin (`passReadSegs_covered`, `portSegs_covered`, `originSegs_covered`),
and the solutions of the cut graph carry the labels of the program at the ends (`labels_pathSol`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record SymPlGH.TwoSorted SymPlGH.Algorithm.Bands
open PlanarCounting.Statement (ExactFieldPresentation)

local notation "Recipe" => SymPlGH.Record.Direct.Expr

namespace CutGraph

/-! ## The runs of the segments read ends of the items -/

section Covered

variable {L : ExactFieldPresentation} {R : RecordDatum L}

variable (rail : Letter → Bool) (p : MacroState) in
/-- **The runs of a list of segments read ends of a list of items**: when the items read ends of the state, at every
coordinate of every run an end off the rails read by an item has that coordinate. -/
def RunsCovered (items : List (ReadItem R)) (segs : List (ReadSeg R)) : Prop :=
  (∀ e d g, ReadItem.letter e d g ∈ items → e ∈ endsOf (fun _ => false) p) →
    ∀ st len rev dual g, ReadSeg.run st len rev dual g ∈ segs → ∀ i < len,
      ∃ e d g', ReadItem.letter e d g' ∈ items ∧ e ∈ endsOf rail p ∧ cutCoord rail p e false = st + i

variable {rail : Letter → Bool} {p : MacroState}

/-- Covered runs are preserved by concatenation. -/
theorem RunsCovered.append {i₁ i₂ : List (ReadItem R)} {s₁ s₂ : List (ReadSeg R)} (h₁ : RunsCovered rail p i₁ s₁)
    (h₂ : RunsCovered rail p i₂ s₂) : RunsCovered rail p (i₁ ++ i₂) (s₁ ++ s₂) := by
  intro hit st len rev dual g hs i hi
  rcases List.mem_append.mp hs with hs | hs
  · obtain ⟨e, d, g', he, hr, hc⟩ := h₁ (fun e d g h => hit e d g (List.mem_append_left _ h)) st len rev dual g hs i hi
    exact ⟨e, d, g', List.mem_append_left _ he, hr, hc⟩
  · obtain ⟨e, d, g', he, hr, hc⟩ := h₂ (fun e d g h => hit e d g (List.mem_append_right _ h)) st len rev dual g hs i hi
    exact ⟨e, d, g', List.mem_append_right _ he, hr, hc⟩

/-- Covered runs are preserved by reversal. -/
theorem RunsCovered.reverse {items : List (ReadItem R)} {segs : List (ReadSeg R)} (h : RunsCovered rail p items segs) :
    RunsCovered rail p items.reverse (revSegs segs) := by
  intro hit st len rev dual g hs i hi
  obtain ⟨sg, hsg, hf⟩ := List.mem_map.mp (List.mem_reverse.mp hs)
  rcases sg with s | ⟨st', len', rev', dual', g''⟩
  · cases hf
  · simp only [flipSeg, ReadSeg.run.injEq] at hf
    obtain ⟨rfl, rfl, -, -, -⟩ := hf
    obtain ⟨e, d, g', he, hr, hc⟩ := h (fun e d g h => hit e d g (List.mem_reverse.mpr h)) st' len' rev' dual' g''
      hsg i hi
    exact ⟨e, d, g', List.mem_reverse.mpr he, hr, hc⟩

/-- Literal segments have no runs. -/
theorem runsCovered_lits (items : List (ReadItem R)) (ls : List (Σ a : Fin R.letters, Fin (R.readerCount a))) :
    RunsCovered rail p items (ls.map ReadSeg.lit) := by
  intro _ st len rev dual g hs
  obtain ⟨s, -, hs⟩ := List.mem_map.mp hs
  cases hs

/-- **The coordinates of a run of a word of an owner** are those of the ends of its letters off the rails. -/
theorem wordRun_coords (hnd : (recipeAddrsOf p.1.2.2).Nodup) {vi : ℕ} (hvi : vi < p.1.2.2.length) {r : Recipe}
    (hr : (vertexAt p vi).1 = .inr r) {w : ℕ} (hw : w ∈ r.addresses) (b : Bool) :
    ∀ n ≤ (p.1.1.word w).length, ∀ i < Expr.retBefore p.1.1 rail r w n - Expr.retBefore p.1.1 rail r w 0,
      ∃ j < n, rail (Expr.letterOf p.1.1 (w, j)) = false ∧
        cutCoord rail p (.own (w, j) b) false = wordStart rail p vi r w b + i
  | 0, _, i, hi => by simp at hi
  | n + 1, hn, i, hi => by
      have hj : n < (p.1.1.word w).length := by omega
      have hmono := Expr.retBefore_mono (ws := p.1.1) (rail := rail) r w (Nat.zero_le n)
      rw [Expr.retBefore_succ' (ws := p.1.1) (rail := rail) r hj] at hi
      by_cases hlt : i < Expr.retBefore p.1.1 rail r w n - Expr.retBefore p.1.1 rail r w 0
      · obtain ⟨j, hjn, hrl, hc⟩ := wordRun_coords hnd hvi hr hw b n (by omega) i hlt
        exact ⟨j, by omega, hrl, hc⟩
      · cases hrn : rail (Expr.letterOf p.1.1 (w, n)) with
        | true =>
            rw [hrn] at hi
            simp only [↓reduceIte, Nat.add_zero] at hi
            omega
        | false =>
            rw [hrn] at hi
            simp only [Bool.false_eq_true, ↓reduceIte] at hi
            refine ⟨n, by omega, hrn, ?_⟩
            rw [cutCoord_own_word hnd hvi hr hw hj hrn b]
            omega

/-- **A run of the first letters of a word is read by the items of those letters.** -/
theorem wordRun_covered (hnd : (recipeAddrsOf p.1.2.2).Nodup) {vi : ℕ} (hvi : vi < p.1.2.2.length) {r : Recipe}
    (hr : (vertexAt p vi).1 = .inr r) {w : ℕ} (hw : w ∈ r.addresses) {n : ℕ} (hn : n ≤ (p.1.1.word w).length)
    (b d : Bool) (rev d' : Bool) :
    RunsCovered rail p (wordItems (R := R) w n b d) [wordRun rail p vi r w n b rev d'] := by
  intro _ st len rev₀ dual₀ g hs i hi
  simp only [wordRun, List.mem_singleton, ReadSeg.run.injEq] at hs
  obtain ⟨rfl, rfl, -, -, -⟩ := hs
  obtain ⟨j, hjn, hrl, hc⟩ := wordRun_coords hnd hvi hr hw b n hn i hi
  refine ⟨.own (w, j) b, d, .one, List.mem_map.mpr ⟨j, List.mem_range.mpr hjn, rfl⟩, ?_, hc⟩
  exact (own_mem_endsOf_iff hvi hr hw (by omega) b).mpr hrl

/-- **The segment of one letter of a word is read by an item of the letter.** -/
theorem letterSegs_covered {vi : ℕ} (hvi : vi < p.1.2.2.length) {r : Recipe} (hr : (vertexAt p vi).1 = .inr r)
    {x : ℕ × ℕ} (hx : x.1 ∈ r.addresses) (b d d' : Bool) (g : AccTerm) (items : List (ReadItem R))
    (hmem : ReadItem.letter (.own x b) d g ∈ items) : RunsCovered rail p items (letterSegs rail p x b d') := by
  intro hit st len rev dual g' hs i hi
  unfold letterSegs at hs
  split_ifs at hs with hrl
  · exact absurd hs List.not_mem_nil
  · simp only [List.mem_singleton, ReadSeg.run.injEq] at hs
    obtain ⟨rfl, rfl, -, -, -⟩ := hs
    have hj := lt_length_of_own_mem (hit _ _ _ hmem)
    refine ⟨.own x b, d, g, hmem, ?_, by omega⟩
    exact (own_mem_endsOf_iff (w := x.1) (j := x.2) hvi hr hx hj b).mpr (by simpa using hrl)

variable {X : CompressedExpansion R.signature} {NT : NodeTables R.signature} {Dd : ReplayDeco}
  {hpos : ∀ a, 0 < R.readerCount a} {transportLabel : ℕ} {coreOf : ℕ → Option CoreKind}

variable (X NT Dd hpos transportLabel coreOf rail p) in
/-- **The runs of the segments at the word nodes of a subrecipe are read by the items there**, key by key. -/
theorem passReadSegs_covered (hnd : (recipeAddrsOf p.1.2.2).Nodup) {vi : ℕ} (hvi : vi < p.1.2.2.length)
    {r : Recipe} (hr : (vertexAt p vi).1 = .inr r)
    (hlen : ∀ a ∈ r.addresses, (Dd.segsAt p (Dd.raOf p a)).length = (p.1.1.word a).length) :
    ∀ (r' : Recipe) (offW : ℕ), (∀ a ∈ r'.addresses, a ∈ r.addresses) →
      List.Forall₂ (fun (a : ℕ × List (ReadItem R)) (b : ℕ × List (ReadSeg R)) => a.1 = b.1 ∧
          RunsCovered rail p a.2 b.2)
        (passReads X NT Dd hpos transportLabel coreOf rail p r' offW)
        (passReadSegs X NT Dd hpos transportLabel coreOf rail p vi r r' offW) := by
  intro r'
  induction r' with
  | coupon l s t =>
      intro offW hsub
      have ht : t ∈ r.addresses := hsub t (by simp [Expr.addresses])
      by_cases h1 : NT.listOne l = true
      · by_cases h2 : l = transportLabel
        · simp only [passReads, passReadSegs, h1, ↓reduceIte]
          simp only [h2, ↓reduceIte]
          exact List.Forall₂.cons ⟨rfl, letterSegs_covered hvi hr (x := (t, 0)) ht true false false .one _
            List.mem_cons_self⟩ List.Forall₂.nil
        · have htable : List.Forall₂ (fun (a : ℕ × List (ReadItem R)) (b : ℕ × List (ReadSeg R)) => a.1 = b.1 ∧
                RunsCovered rail p a.2 b.2)
              ((X.table l (portWordAt (Dd.words p) (Dd.raOf p s, false))
                (portWordAt (Dd.words p) (Dd.raOf p t, false))).map fun e =>
                  (offW + inWords NT (Dd.words p) l (Dd.raOf p s) (Dd.raOf p t),
                    (zeroSel hpos (SymPlGH.Evaluation.Odd.Record.Expr.readLetters e)).map ReadItem.lit)).toList
              ((X.table l (portWordAt (Dd.words p) (Dd.raOf p s, false))
                (portWordAt (Dd.words p) (Dd.raOf p t, false))).map fun e =>
                  (offW + inWords NT (Dd.words p) l (Dd.raOf p s) (Dd.raOf p t),
                    (zeroSel hpos (SymPlGH.Evaluation.Odd.Record.Expr.readLetters e)).map ReadSeg.lit)).toList :=
              by
            cases X.table l (portWordAt (Dd.words p) (Dd.raOf p s, false))
                (portWordAt (Dd.words p) (Dd.raOf p t, false)) with
            | none => exact List.Forall₂.nil
            | some e => exact List.Forall₂.cons ⟨rfl, runsCovered_lits _ _⟩ List.Forall₂.nil
          rcases hc : coreOf l with _ | k
          · simp only [passReads, passReadSegs, h1, h2, ↓reduceIte, hc]
            exact htable
          · cases k with
            | sl s' =>
                simp only [passReads, passReadSegs, h1, h2, ↓reduceIte, hc]
                have hm : ((Dd.segsAt p (Dd.raOf p t)).length - (Dd.segsAt p (Dd.raOf p s)).length) / 2 ≤
                    (p.1.1.word t).length := by rw [← hlen t ht]; omega
                refine List.Forall₂.cons ⟨rfl, ?_⟩ List.Forall₂.nil
                have h := (wordRun_covered (R := R) (rail := rail) hnd hvi hr ht hm true false false false).append
                  (wordRun_covered (R := R) (rail := rail) hnd hvi hr ht hm true true true true)
                intro hit st len rev dual g hs i hi
                obtain ⟨e, d, g', he, hre, hce⟩ := h (fun e d g h' => by
                    rcases List.mem_append.mp h' with h' | h'
                    · exact hit e d g (List.mem_append_left _ h')
                    · exact hit e d g (List.mem_append_right _ (List.mem_reverse.mpr h'))) st len rev dual g
                  (by simpa using hs) i hi
                refine ⟨e, d, g', ?_, hre, hce⟩
                rcases List.mem_append.mp he with he | he
                · exact List.mem_append_left _ he
                · exact List.mem_append_right _ (List.mem_reverse.mpr he)
            | dl s' =>
                simp only [passReads, passReadSegs, h1, h2, ↓reduceIte, hc]
                refine List.Forall₂.cons ⟨rfl, ?_⟩ List.Forall₂.nil
                intro hit st len rev dual g hs i hi
                obtain ⟨j, hj, hsj⟩ := List.mem_flatMap.mp hs
                have hmem : ReadItem.letter (R := R) (.own (t, j) true) false .one ∈
                    (List.range (Dd.segsAt p (Dd.raOf p t)).length).flatMap fun j =>
                      [ReadItem.letter (R := R) (.own (t, j) true) false .one,
                        ReadItem.letter (R := R) (.own (t, j) true) true .one,
                        ReadItem.letter (R := R) (.own (t, j) true) true .one,
                        ReadItem.letter (R := R) (.own (t, j) true) false .one] :=
                  List.mem_flatMap.mpr ⟨j, hj, List.mem_cons_self⟩
                have hcov : ∀ d', RunsCovered rail p ((List.range (Dd.segsAt p (Dd.raOf p t)).length).flatMap
                    fun j => [ReadItem.letter (R := R) (.own (t, j) true) false .one,
                      ReadItem.letter (R := R) (.own (t, j) true) true .one,
                      ReadItem.letter (R := R) (.own (t, j) true) true .one,
                      ReadItem.letter (R := R) (.own (t, j) true) false .one])
                    (letterSegs rail p (t, j) true d') :=
                  fun d' => letterSegs_covered hvi hr (x := (t, j)) ht true false d' .one _ hmem
                simp only [List.mem_append] at hsj
                rcases hsj with ((hsj | hsj) | hsj) | hsj
                · exact hcov false hit st len rev dual g hsj i hi
                · exact hcov true hit st len rev dual g hsj i hi
                · exact hcov true hit st len rev dual g hsj i hi
                · exact hcov false hit st len rev dual g hsj i hi
            | cl s' ch =>
                simp only [passReads, passReadSegs, h1, h2, ↓reduceIte, hc]
                exact htable
            | cu s' =>
                simp only [passReads, passReadSegs, h1, h2, ↓reduceIte, hc]
                exact htable
            | dp s' =>
                simp only [passReads, passReadSegs, h1, h2, ↓reduceIte, hc]
                exact htable
      · simp only [passReads, passReadSegs, h1, Bool.false_eq_true, ↓reduceIte]
        exact List.Forall₂.nil
  | identity _ => intro _ _; exact List.Forall₂.nil
  | cup w =>
      intro offW hsub
      have hw : w ∈ r.addresses := hsub w (by simp [Expr.addresses])
      have hm : (Dd.segsAt p (Dd.raOf p w)).length ≤ (p.1.1.word w).length := (hlen w hw).le
      refine List.Forall₂.cons ⟨rfl, ?_⟩ List.Forall₂.nil
      have h := (wordRun_covered (R := R) (rail := rail) hnd hvi hr hw hm true false false false).append
        (wordRun_covered (R := R) (rail := rail) hnd hvi hr hw hm false true true true)
      intro hit st len rev dual g hs i hi
      obtain ⟨e, d, g', he, hre, hce⟩ := h (fun e d g h' => by
          rcases List.mem_append.mp h' with h' | h'
          · exact hit e d g (List.mem_append_left _ h')
          · exact hit e d g (List.mem_append_right _ (List.mem_reverse.mpr h'))) st len rev dual g
        (by simpa using hs) i hi
      refine ⟨e, d, g', ?_, hre, hce⟩
      rcases List.mem_append.mp he with he | he
      · exact List.mem_append_left _ he
      · exact List.mem_append_right _ (List.mem_reverse.mpr he)
  | cap w =>
      intro offW hsub
      have hw : w ∈ r.addresses := hsub w (by simp [Expr.addresses])
      simp only [passReads, passReadSegs]
      split_ifs
      · exact List.Forall₂.nil
      · have hm : (Dd.segsAt p (Dd.raOf p w)).length ≤ (p.1.1.word w).length := (hlen w hw).le
        refine List.Forall₂.cons ⟨rfl, ?_⟩ List.Forall₂.nil
        have h := (wordRun_covered (R := R) (rail := rail) hnd hvi hr hw hm true true true true).append
          (wordRun_covered (R := R) (rail := rail) hnd hvi hr hw hm false false false false)
        intro hit st len rev dual g hs i hi
        obtain ⟨e, d, g', he, hre, hce⟩ := h (fun e d g h' => by
            rcases List.mem_append.mp h' with h' | h'
            · exact hit e d g (List.mem_append_left _ (List.mem_reverse.mpr h'))
            · exact hit e d g (List.mem_append_right _ h')) st len rev dual g
          (by simpa using hs) i hi
        refine ⟨e, d, g', ?_, hre, hce⟩
        rcases List.mem_append.mp he with he | he
        · exact List.mem_append_left _ (List.mem_reverse.mpr he)
        · exact List.mem_append_right _ he
  | comp f g ihf ihg =>
      intro offW hsub
      simp only [passReads, passReadSegs]
      exact List.rel_append (ihf offW fun a ha => hsub a (by simp [Expr.addresses, ha]))
        (ihg _ fun a ha => hsub a (by simp [Expr.addresses, ha]))
  | tensor f g ihf ihg =>
      intro offW hsub
      simp only [passReads, passReadSegs]
      exact List.rel_append (ihf offW fun a ha => hsub a (by simp [Expr.addresses, ha]))
        (ihg _ fun a ha => hsub a (by simp [Expr.addresses, ha]))

/-- **The runs of a port are read by the items of its exposed ends.** -/
theorem portSegs_covered {listOne : ℕ → Bool} {tsrc : ℕ → ℕ → ℕ → ℕ → Option ℕ} (hF : PortFacts listOne tsrc p)
    (hRl : RailFacts listOne tsrc rail p) (hpr : PortsOff rail p) (q : ℕ × Bool) (d : Bool) (g : AccTerm) :
    RunsCovered rail p (portItems (R := R) p q d g) (portSegs rail p q d g) := by
  intro _ st len rev dual g' hs i hi
  unfold portSegs at hs
  cases hpv : portVertex p q with
  | none => simp only [hpv, List.not_mem_nil] at hs
  | some vk =>
      obtain ⟨v, k⟩ := vk
      obtain ⟨hv, hk, hq⟩ := portVertex_spec hpv
      simp only [hpv] at hs
      obtain ⟨a, ha, hae⟩ := List.mem_map.mp hs
      simp only [ReadSeg.run.injEq] at hae
      obtain ⟨rfl, rfl, -, -, -⟩ := hae
      have hrun : a.1 + i ∈ runsList (portRunsCut rail p v k) := by
        refine List.mem_flatMap.mpr ⟨a, ha, List.mem_map.mpr ?_⟩
        obtain ⟨s₀, l₀, b₀⟩ := a
        dsimp only at hi ⊢
        cases b₀
        · exact ⟨i, List.mem_range.mpr hi, by simp [runAt]⟩
        · exact ⟨l₀ - 1 - i, List.mem_range.mpr (by omega), by simp only [runAt, ↓reduceIte]; omega⟩
      rw [portRunsCut, runsList_refineRuns, runsList_portRuns hF hRl hpr hv hk] at hrun
      obtain ⟨i', hi', he⟩ := List.mem_map.mp hrun
      have hi'' := List.mem_range.mp hi'
      refine ⟨exposedEnd p v k i', d == endBit (exposedEnd p v k i'), g, ?_,
        exposedEnd_mem hF hRl hv hk hi'' (hpr v hv k hk i' hi''), ?_⟩
      · unfold portItems
        rw [hpv]
        rw [hq] at hi''
        exact List.mem_map.mpr ⟨i', List.mem_range.mpr hi'', rfl⟩
      · simp only [cutCoord, Bool.false_eq_true, ↓reduceIte]
        rw [he]
        omega

variable (X NT Dd hpos transportLabel coreOf rail p) in
/-- **The runs of the segments at an origin are read by the items of the origin.** -/
theorem originSegs_covered {listOne : ℕ → Bool} {tsrc : ℕ → ℕ → ℕ → ℕ → Option ℕ} (hF : PortFacts listOne tsrc p)
    (hRl : RailFacts listOne tsrc rail p) (hpr : PortsOff rail p)
    (hseg : ∀ v < p.1.2.2.length, ∀ r, (vertexAt p v).1 = .inr r → ∀ a ∈ r.addresses,
      (Dd.segsAt p (Dd.raOf p a)).length = (p.1.1.word a).length) (o : KeyOrigin) :
    RunsCovered rail p (originRead X NT Dd hpos transportLabel coreOf rail p o)
      (originSegs X NT Dd hpos transportLabel coreOf rail p o) := by
  cases o with
  | word vi k =>
      cases hvt : (vertexAt p vi).1 with
      | inl c =>
          simp only [originRead, originSegs, hvt]
          intro _ st len rev dual g hs
          exact absurd hs List.not_mem_nil
      | inr r =>
          have hvi := lt_of_vertexAt_inr hvt
          have h2 := passReadSegs_covered rail p X NT Dd hpos transportLabel coreOf hF.addrs hvi hvt
            (hseg vi hvi r hvt) r 0 (fun a ha => ha)
          simp only [originRead, originSegs, hvt]
          rcases lookup_forall₂ (fun a b h => h.1) h2 k with ⟨h1, h1'⟩ | ⟨x, y, h1, h1', hxy⟩
          · rw [h1, h1']
            intro _ st len rev dual g hs
            exact absurd hs List.not_mem_nil
          · rw [h1, h1']
            exact hxy.2
  | rotCup q P =>
      exact ((portSegs_covered hF hRl hpr q true P).reverse).append (portSegs_covered hF hRl hpr q false P)
  | rotCap q P =>
      exact ((portSegs_covered hF hRl hpr q true P).reverse).append (portSegs_covered hF hRl hpr q false P)
  | ribCap q₀ P₀ q₁ P₁ =>
      exact (portSegs_covered hF hRl hpr q₀ false P₀).append (portSegs_covered hF hRl hpr q₁ false P₁)

end Covered

/-! ## The labels of the letters read at the keys -/

section Labels

variable {L : ExactFieldPresentation} {R : RecordDatum L}

/-- A decorated letter of a join of terms is a decorated letter of one of them. -/
theorem mem_expandM_joinSels {G : Type} (P : DecoProgram) {x : DecoLetter × G} :
    ∀ l : List (DecoSel R G), x ∈ expandM P (joinSels l) → ∃ σ ∈ l, x ∈ expandM P σ
  | [], h => by simp [joinSels, expandM] at h
  | [y], h => ⟨y, List.mem_singleton_self y, h⟩
  | y :: z :: rest, h => by
      simp only [joinSels, expandM, List.mem_append] at h
      rcases h with h | h
      · exact ⟨y, List.mem_cons_self, h⟩
      · obtain ⟨σ, hσ, hx⟩ := mem_expandM_joinSels P (z :: rest) h
        exact ⟨σ, List.mem_cons_of_mem _ hσ, hx⟩

/-- **A decorated letter read by the positions with sharing at a key** is read at the node of a run of a segment of the
key, at a place of the run, with the label of the value there. -/
theorem label_of_mem_expandM_build (c : CutReads R) (hroot : c.root < c.wp.length) {off : ℕ} {segs : List (ReadSeg R)}
    (hk : c.keys.lookup off = some segs) {τ : DecoSel R ℕ} (hτ : c.build.turns.lookup off = some τ)
    {x : DecoLetter × ℕ} (hx : x ∈ expandM c.build.extra τ) :
    ∃ st len rev dual g, ReadSeg.run st len rev dual g ∈ segs ∧ ∃ i < len,
      ∃ h : st + i < (c.vals (fun _ => (1 : R.Perms))).length,
        x.1.2.1 = ((c.vals (fun _ => (1 : R.Perms)))[st + i]).2.1 := by
  rw [lookup_build_turns, hk, Option.map_some] at hτ
  cases hτ
  obtain ⟨σ', hσ', hxσ⟩ := mem_expandM_joinSels (R := R) c.build.extra _ hx
  obtain ⟨sg, hsg, rfl⟩ := List.mem_map.mp hσ'
  have hsegs : sg ∈ c.segs := List.mem_append_left _ (List.mem_flatMap.mpr ⟨_, mem_of_lookup _ off _ hk, hsg⟩)
  rcases sg with s | ⟨st, len, rev, dual, g⟩
  · simp [CutReads.segSel, expandM] at hxσ
  simp only [CutReads.segSel, expandM, List.mem_map] at hxσ
  obtain ⟨u, hu, rfl⟩ := hxσ
  have hword := c.decoWordAt_runNode hroot (c.mem_runKeys_of_run hsegs) rev dual
  have hu' : u ∈ c.runDecoWord st len rev dual := by
    have e : c.build.extra = c.trans.1 := rfl
    rw [e] at hu
    rwa [hword] at hu
  obtain ⟨t₀, ht₀, hut⟩ : ∃ t₀ ∈ ((c.trans.1.word c.rootNode).drop st).take len, u.2.1 = t₀.2.1 := by
    simp only [CutReads.runDecoWord, List.mem_map] at hu'
    obtain ⟨t₀, ht₀, rfl⟩ := hu'
    refine ⟨t₀, ?_, rfl⟩
    split_ifs at ht₀
    · exact List.mem_reverse.mp ht₀
    · exact ht₀
  obtain ⟨i, hi, hti⟩ := List.mem_iff_getElem.mp ht₀
  have hilen : i < len := by
    simp only [List.length_take, List.length_drop] at hi
    omega
  have hst : st + i < (c.trans.1.word c.rootNode).length := by
    simp only [List.length_take, List.length_drop] at hi
    omega
  have hvl : (c.vals (fun _ => (1 : R.Perms))).length = (c.trans.1.word c.rootNode).length := by
    rw [← c.word_rootNode hroot (fun _ => (1 : R.Perms)), List.length_map]
  refine ⟨st, len, rev, dual, g, hsg, i, hilen, hvl ▸ hst, ?_⟩
  have hv : (c.vals (fun _ => (1 : R.Perms)))[st + i]'(hvl ▸ hst) =
      evalDeco (groupWordValue c.members.1 (fun _ => (1 : R.Perms))) ((c.trans.1.word c.rootNode)[st + i]) := by
    have := c.word_rootNode hroot (fun _ => (1 : R.Perms))
    simp only [← this, List.getElem_map]
  have ht₀eq : t₀ = (c.trans.1.word c.rootNode)[st + i] := by
    rw [← hti, List.getElem_take, List.getElem_drop]
  rw [hv, hut, ht₀eq]
  rfl

variable (X : CompressedExpansion R.signature) (NT : NodeTables R.signature) {K : Type} [Field K] [StarRing K]
  (T : ReplayTable K) (carries : Fin R.signature.coupons → Bool) (tableSrc : ℕ → ℕ → ℕ → ℕ → Option ℕ)
  (stripL : ℕ → Bool) (hpos : ∀ a, 0 < R.readerCount a) (transportLabel : ℕ) (coreOf : ℕ → Option CoreKind)
  (chartL listOne : ℕ → Bool) (tsrc : ℕ → ℕ → ℕ → ℕ → Option ℕ) (rail : Letter → Bool) (p : MacroState)

include T in
/-- **Every decorated letter read by the positions with sharing at a key has the label of the program at an end read by
the origin of the key** (Lemma 14.34): the letter is read at the node of a run of a segment of the
key, at a coordinate of
an end off the rails read by an item of the origin, and the solutions of the cut graph carry the labels of the program
at the ends. -/
theorem expandM_build_ends
    (hB : BaseFacts X NT carries tableSrc stripL transportLabel coreOf chartL listOne tsrc rail p)
    (hC : CutGraphCorrect X NT T (termDeco NT listOne tsrc rail p) hpos transportLabel coreOf rail listOne tsrc p)
    (hE : PartnersClosed NT (termDeco NT listOne tsrc rail p) rail listOne tsrc p)
    (hF : PortFacts listOne tsrc p) (hRl : RailFacts listOne tsrc rail p) (hpr : PortsOff rail p)
    (hseg : ∀ v < p.1.2.2.length, ∀ r, (vertexAt p v).1 = .inr r → ∀ a ∈ r.addresses,
      ((termDeco NT listOne tsrc rail p).segsAt p ((termDeco NT listOne tsrc rail p).raOf p a)).length =
        (p.1.1.word a).length)
    (TP : TablePieces listOne tsrc) {ss : List CEnd} {rd : ℕ → ℕ → List (ℕ × ℕ)}
    (hss : StartsList NT (termDeco NT listOne tsrc rail p) rail listOne tsrc p ss)
    (hrd : ReadsList NT (termDeco NT listOne tsrc rail p) p rd)
    {off : ℕ} {τ : DecoSel R ℕ} {o : KeyOrigin}
    (hτ : (cutReadsOf X NT T (termDeco NT listOne tsrc rail p) hpos transportLabel coreOf rail listOne tsrc p TP ss
      rd).build.turns.lookup off = some τ)
    (ho : (finalKt X NT T (termDeco NT listOne tsrc rail p) hpos transportLabel coreOf rail p).2.2.1.lookup off =
      some o) :
    ∀ x ∈ expandM (cutReadsOf X NT T (termDeco NT listOne tsrc rail p) hpos transportLabel coreOf rail listOne tsrc p
        TP ss rd).build.extra τ,
      ∃ e d g, ReadItem.letter e d g ∈ originRead X NT (termDeco NT listOne tsrc rail p) hpos transportLabel coreOf
          rail p o ∧ x.1.2.1 = (endLetter (termDeco NT listOne tsrc rail p) p e).2.1 := by
  intro x hx
  have hroot := root_cutReadsOf X NT T (termDeco NT listOne tsrc rail p) hpos transportLabel coreOf rail listOne tsrc
    p TP (ss := ss) (rd := rd)
  have hck : (cutReadsOf X NT T (termDeco NT listOne tsrc rail p) hpos transportLabel coreOf rail listOne tsrc p TP ss
      rd).keys.lookup off =
        some (originSegs X NT (termDeco NT listOne tsrc rail p) hpos transportLabel coreOf rail p o) := by
    rw [show (cutReadsOf X NT T (termDeco NT listOne tsrc rail p) hpos transportLabel coreOf rail listOne tsrc p TP ss
        rd).keys = (finalKt X NT T (termDeco NT listOne tsrc rail p) hpos transportLabel coreOf rail p).2.2.1.map
          fun t => (t.1, originSegs X NT (termDeco NT listOne tsrc rail p) hpos transportLabel coreOf rail p t.2)
        from rfl, lookup_map_snd, ho]
    rfl
  obtain ⟨st, len, rev, dual, g, hsg, i, hi, hlt, hlab⟩ := label_of_mem_expandM_build _ hroot hck hτ hx
  -- the coordinate is that of an end read by the origin
  have hkr : keyRead X NT T (termDeco NT listOne tsrc rail p) hpos transportLabel coreOf rail p off =
      originRead X NT (termDeco NT listOne tsrc rail p) hpos transportLabel coreOf rail p o := by
    simp only [keyRead, ho, Option.map_some, Option.getD_some]
  have hit : ∀ e d g, ReadItem.letter e d g ∈ originRead X NT (termDeco NT listOne tsrc rail p) hpos transportLabel
      coreOf rail p o → e ∈ endsOf (fun _ => false) p := fun e d g he =>
    hC.reads.1 off e d g (by rw [hkr]; exact List.mem_append_left _ he)
  obtain ⟨e, d, g', he, her, hce⟩ := originSegs_covered rail p X NT (termDeco NT listOne tsrc rail p) hpos
    transportLabel coreOf hF hRl hpr hseg o hit st len rev dual g hsg i hi
  refine ⟨e, d, g', he, ?_⟩
  -- the label there is the label of the program at the end
  obtain ⟨v, hv, hvals⟩ := vals_cutReadsOf X NT T (termDeco NT listOne tsrc rail p) hpos transportLabel coreOf rail
    listOne tsrc p TP hseg hss hrd hC hE hF hRl hpr (fun _ => 1)
  have hstarts : ∀ e ∈ endsOf (fun _ => false) p, ∃ s ∈ endsOf (fun _ => false) p,
      CutStart NT (termDeco NT listOne tsrc rail p) rail listOne tsrc p s ∧
        Linked NT (termDeco NT listOne tsrc rail p) rail listOne tsrc p e s := fun e he => by
    obtain ⟨s, hs, hstt, hl, -⟩ := hC.starts e he
    exact ⟨s, hs, hstt, hl⟩
  have hl2 := labels_pathSol X NT T carries tableSrc stripL hpos transportLabel coreOf chartL listOne tsrc rail p hB
    hstarts hv e (mem_endsOf_all her)
  have hvx := hvals e her
  rw [hce, List.getElem?_eq_getElem hlt, Option.some.injEq] at hvx
  rw [hlab, hvx, hl2]

end Labels

end CutGraph

end SymPlGH.Record.Direct
