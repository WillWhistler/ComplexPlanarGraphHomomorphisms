module

public import SymPlGH.Even.Direct.TypingMarksNode
public import SymPlGH.Even.Direct.OwnerStartConn
public import SymPlGH.Even.Direct.Cut.CutStartsList
public import SymPlGH.Even.Direct.Cut.CutGraphPorts
public import SymPlGH.Even.Direct.FreshPieces
public import SymPlGH.Even.Direct.TerminalOwnerValues

/-!
# The ends at which the nodes start their strands, read off the drawing

Lemma 14.34 (every strand `τ` of the expansion (Lemma 14.23) has a chosen start, at
an end or at a cut of a circle, with a variable `x_τ`), Lemma 14.23 (a strand ends at a leg of a bounded coupon or at a
current argument of a transport), Lemmas 14.24 and 14.34.

The starts a node makes at its own variables are its carried positions selected by a test on the ends they read
(`marksByReads`, `EndsSelect`). The test `ownEndTest` reads only the drawing: at a coupon node not of list `1`, the
direction of the port place (`couponEndB`, `portDir`); at an owner, the free legs at which strands start
(`LegStart`) and the cuts of the circles (`circleCuts`). A carried position of an owner reads the end outside its
coupon of a letter whose end inside the coupon is free (`readerEnd_free`), off the rails and not on the target; the
strand starts there exactly when that inside end is a free leg at which the strand enters its letter, which is the
direction of the segment of the letter (`legStart_iff`). So the test selects exactly the starts of the owner
(`endsSelect_ownEndTest`). The labels of the selected positions are those of the nodes of their segments
(`ownLabel`, `posLabel_eq_ownLabel`), and the labels of the reads those of the places of their starts (`readLabel`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Record.Direct.CutGraph (MemberRead CEnd)

local notation "Recipe" => SymPlGH.Record.Direct.Expr

variable {L : ExactFieldPresentation} {R : RecordDatum L}

/-! ## The test at the ends -/

/-- **The test at the end read by a carried position**: at a port place of a coupon node, `couponB`; at the outside
end of a letter of an owner read at its second end (an output), that its inside end is a free leg (`legB`) and the
letter no cut (`cutB`); read at its first end (a read input, or a cut), that the letter is a cut or its inside end a
free leg. -/
def ownEndTest (couponB : ℕ → ℕ → ℕ → Bool) (legB : CEnd → Bool) (cutB : ℕ × ℕ → Bool) : MemberRead → Bool
  | .at (.term v k i) _ => couponB v k i
  | .at (.own x b) _ => if b then legB (.own x false) && !cutB x else cutB x || legB (.own x true)
  | .ratio _ _ _ => false

/-- **The test at a port place of a coupon node**: the place leaves a coupon node not of list `1`. -/
def couponEndB (listOne : ℕ → Bool) (p : MacroState) (v k i : ℕ) : Bool :=
  match (CutGraph.vertexAt p v).1 with
  | .inl l => !listOne l && CutGraph.portDir p (CutGraph.portOf p v k) i
  | .inr _ => false

/-- **The label of a carried position read off the drawing**: the label of the node of its segment at its first
letter. -/
def ownLabel (p : MacroState) (pos : ℕ × ℕ × Bool) : ℕ × ℕ :=
  if pos.2.1 = 0 then nodeLabel p pos.1 else (0, 0)

/-- **The label of a read read off the drawing**: the label of the place of its start. -/
def readLabel (p : MacroState) (st : StrandStart × (ℕ × ℕ × ℕ)) : ℕ × ℕ :=
  (positionLabel p st.1).getD (0, 0)

/-! ## Coupons and caps -/

/-- **A letter of a word of a coupon of an owner is no cut of a circle** at a state whose owners read disjoint
addresses: the cuts lie on the cap words. -/
theorem not_mem_circleCuts_of_coupon {listOne : ℕ → Bool} {tsrc : ℕ → ℕ → ℕ → ℕ → Option ℕ} {rail : Letter → Bool}
    {p : MacroState} (hnd : (recipeAddrsOf p.1.2.2).Nodup) {v : MacroVertex} (hv : v ∈ p.1.2.2) {r : Recipe}
    (hr : v.1 = .inr r) (hrnd : r.addresses.Nodup) {c : ℕ × ℕ × ℕ} (hc : c ∈ recipeTriples r) {x : ℕ × ℕ}
    (hx : x.1 = c.2.1 ∨ x.1 = c.2.2) : x ∉ circleCuts listOne tsrc rail p := by
  intro hm
  have hnd' : (ownerAddresses p.1.2.2).Nodup := hnd
  obtain ⟨a1, a2⟩ := recipeTriples_addresses r c hc
  have hxa : x.1 ∈ r.addresses := by
    rcases hx with h | h <;> rw [h]
    · exact a1
    · exact a2
  have h1 := (circleCutAt_iff listOne tsrc rail hnd' hv hr hxa).mp hm
  have h2 := ((Expr.mem_capLetters p.1.1 rail).mp ((Expr.mem_circleCutsOf p.1.1 listOne tsrc rail).mp h1).1).1
  obtain ⟨n1, n2⟩ := Expr.coupon_not_capAddrs r hrnd c hc
  rcases hx with h | h <;> rw [h] at h2
  · exact n1 h2
  · exact n2 h2

/-! ## The free legs -/

/-- **A free inside end of an owner is a leg at which a strand starts exactly when the strand enters its letter
there** (Section 14): at a state whose owners read disjoint addresses, an end of a letter of an owner off the rails
without a partner through a join, not on the target, is a free leg starting a strand exactly when the direction of
the letter in the labelling of the owner points into the letter at that end. -/
theorem legStart_iff {listOne : ℕ → Bool} {tsrc : ℕ → ℕ → ℕ → ℕ → Option ℕ} {rail : Letter → Bool}
    {p : MacroState} (hnd : (recipeAddrsOf p.1.2.2).Nodup) {v : ℕ} (hv : v < p.1.2.2.length) {r : Recipe}
    (hr : (CutGraph.vertexAt p v).1 = .inr r) {x : ℕ × ℕ} {b : Bool} (hx : x ∈ Expr.positions p.1.1 r)
    (hrail : rail (Expr.letterOf p.1.1 x) = false) (hjoin : Expr.joinPartner p.1.1 listOne tsrc r (x, b) = none)
    (htgt : (x, b) ∉ Expr.tgtEnds p.1.1 r) :
    CutGraph.LegStart listOne tsrc rail p (.own x b) ↔
      (Expr.labOf (ownerLab listOne tsrc p (CutGraph.vertexAt p v)) x).2.2 = !b := by
  constructor
  · rintro ⟨v', r', x', b', hv', hr', heq, hx', -, -, -, hout⟩
    cases heq
    have ha : x.1 ∈ r.addresses := Expr.addr_of_mem_positions p.1.1 hx
    have ha' : x.1 ∈ r'.addresses := Expr.addr_of_mem_positions p.1.1 hx'
    have e1 := addrOwner_eq hnd (CutGraph.vertexAt_mem p hv) hr ha
    have e2 := addrOwner_eq hnd (CutGraph.vertexAt_mem p hv') hr' ha'
    have heqv : CutGraph.vertexAt p v' = CutGraph.vertexAt p v := Option.some.inj (e2.symm.trans e1)
    rw [heqv] at hout
    simp only [Expr.endOut] at hout
    revert hout
    cases (Expr.labOf (ownerLab listOne tsrc p (CutGraph.vertexAt p v)) x).2.2 <;> cases b <;> simp
  · intro hd
    refine ⟨v, r, x, b, hv, hr, rfl, hx, hrail, hjoin, htgt, ?_⟩
    simp only [Expr.endOut, hd]
    cases b <;> rfl

/-- A letter of a word of a recipe at a place of the word is a position of the recipe. -/
theorem mem_positions_of_addr {ws : WordProgram} {r : Recipe} {a : ℕ} (ha : a ∈ r.addresses) {j : ℕ}
    (hj : j < (ws.word a).length) : (a, j) ∈ Expr.positions ws r :=
  List.mem_flatMap.mpr ⟨a, ha, (Expr.mem_posWord ws).mpr ⟨rfl, hj⟩⟩

/-! ## The ends of the carried positions of an owner -/

section Select

variable (NT : NodeTables R.signature) (Dd : ReplayDeco) (p : MacroState) (TL : ℕ) (CO : ℕ → Option CoreKind)
  (chartL : ℕ → Bool) (rail : Letter → Bool)

/-- The target segments of an occurrence carrying positions are segments of its target. -/
theorem occCarriedSegs_getElem? {l t : ℕ} {k : Fin R.signature.coupons} {j : ℕ} {σ : ℕ × Bool × Bool × ℕ}
    (h : (occCarriedSegs NT Dd p l t k)[j]? = some σ) : (Dd.segsAt p (Dd.raOf p t))[j]? = some σ := by
  unfold occCarriedSegs at h
  split at h
  · rw [List.getElem?_dropLast] at h
    split_ifs at h
    · exact h
  · exact h

variable {NT Dd p TL CO chartL rail}

/-- **The test at the ends selects the starts of an owner** (Lemmas 14.23, 14.24 and 14.34): at a state whose
owners read disjoint addresses, with the free legs at which strands start (`legB`) and the cuts of the circles
(`cutB`), the test `ownEndTest` selects an output letter of an occurrence or the new current of a transport exactly
when its segment leaves the coupon, the current argument of a transport exactly when its segment enters the table,
every reader of a cut and no return. The inside ends of these letters are free (`readerEnd_free`), not on the target
(`Expr.insideEnd_not_boundary`), off the rails, and lie on no cap word; the strand starts at the inside end exactly
when the direction of the letter points into it there (`legStart_iff`), the direction of its segment. -/
theorem endsSelect_ownEndTest {couponB : ℕ → ℕ → ℕ → Bool} {legB : CEnd → Bool} {cutB : ℕ × ℕ → Bool}
    (hlegB : ∀ s, legB s = true ↔ CutGraph.LegStart NT.listOne (letterSrcAt TL CO) rail p s)
    (hcutB : ∀ x, cutB x = true ↔ x ∈ circleCuts NT.listOne (letterSrcAt TL CO) rail p)
    (hnd : (recipeAddrsOf p.1.2.2).Nodup) {v : ℕ} (hv : v < p.1.2.2.length) {r : Recipe}
    (hr : (CutGraph.vertexAt p v).1 = .inr r) (hrnd : r.addresses.Nodup)
    (H : ReaderFacts NT (Dd.words p) (Dd.raOf p) (Dd.segsAt p) rail p.1.1 TL CO chartL r)
    (hfresh : NT.freshFlags = routeFreshFlags TL CO chartL) (hin : NT.inFlags = routeInFlags TL)
    (hdir : ∀ a ∈ r.addresses, ∀ i < (p.1.1.word a).length,
      ((Dd.segsAt p (Dd.raOf p a)).getD i (0, false, false, 0)).2.2.1 =
        (Expr.labOf (ownerLab NT.listOne (letterSrcAt TL CO) p (CutGraph.vertexAt p v)) (a, i)).2.2)
    (hcuts : ∀ w ∈ r.addresses, ∀ c ∈ Dd.cutsAt p w,
      (w, c.1) ∈ circleCuts NT.listOne (letterSrcAt TL CO) rail p) :
    EndsSelect NT Dd p (ownEndTest couponB legB cutB) r := by
  have hvm := CutGraph.vertexAt_mem p hv
  -- the letters of the coupons are no cuts
  have hcutF : ∀ c ∈ recipeTriples r, ∀ x : ℕ × ℕ, (x.1 = c.2.1 ∨ x.1 = c.2.2) → cutB x = false := by
    intro c hc x hx
    cases h : cutB x
    · rfl
    · exact absurd ((hcutB x).mp h) (not_mem_circleCuts_of_coupon hnd hvm hr hrnd hc hx)
  -- at an end read by a variable, the leg test is the direction of the letter
  have hleg : ∀ c ∈ recipeTriples r, ∀ (y : ℕ × ℕ) (b : Bool), ReaderEnd NT rail p.1.1 TL c y b →
      rail (Expr.letterOf p.1.1 y) = false →
      legB (.own y b) =
        ((Expr.labOf (ownerLab NT.listOne (letterSrcAt TL CO) p (CutGraph.vertexAt p v)) y).2.2 != b) := by
    intro c hc y b hy hrail
    have hjoin := readerEnd_free (NT := NT) (ws := Dd.words p) (ra := Dd.raOf p) (segs := Dd.segsAt p) (rail := rail)
      (ws0 := p.1.1) (listOne := NT.listOne) (transportLabel := TL) (coreOf := CO) (chartL := chartL) hrnd
      (fun _ _ => rfl) H hc hy
    have hins : Expr.InsideEnd c (y, b) := by
      rcases hy with ⟨-, hy1, -, rfl, -⟩ | ⟨-, hy1, -, -, rfl⟩ | ⟨-, hy1, -, rfl⟩
      · exact Or.inl ⟨hy1, rfl⟩
      · exact Or.inl ⟨hy1, rfl⟩
      · exact Or.inr ⟨hy1, rfl⟩
    have htgt := (Expr.insideEnd_not_boundary p.1.1 r hrnd c hc (y, b) hins).2
    have hya : y.1 ∈ r.addresses := Expr.insideEnd_addr hc hins
    have hylt : y.2 < (p.1.1.word y.1).length := by
      rcases hy with ⟨-, hy1, h, -, -⟩ | ⟨-, hy1, h0, hpos, -⟩ | ⟨-, hy1, h, -⟩
      · rw [hy1]; exact h
      · rw [h0, hy1]; exact hpos
      · rw [hy1]; omega
    have hpos : y ∈ Expr.positions p.1.1 r := mem_positions_of_addr hya hylt
    have key := legStart_iff hnd hv hr hpos hrail hjoin htgt
    cases hl : legB (.own y b)
    · have h1 : ¬ CutGraph.LegStart NT.listOne (letterSrcAt TL CO) rail p (.own y b) := fun h =>
        absurd ((hlegB _).mpr h) (by rw [hl]; exact Bool.false_ne_true)
      rw [key] at h1
      revert h1
      cases (Expr.labOf (ownerLab NT.listOne (letterSrcAt TL CO) p (CutGraph.vertexAt p v)) y).2.2 <;>
        cases b <;> simp
    · have h1 := key.mp ((hlegB _).mp hl)
      rw [h1]
      cases b <;> rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- the output letters of the occurrences
    intro c hc hl k hk j σ hσ
    have hσ' := occCarriedSegs_getElem? NT Dd p hσ
    have hj : j < (occCarriedSegs NT Dd p c.1 c.2.2 k).length := (List.getElem?_eq_some_iff.mp hσ).1
    have ht := (recipeTriples_addresses r c hc).2
    have hjs : j < (Dd.segsAt p (Dd.raOf p c.2.2)).length := (List.getElem?_eq_some_iff.mp hσ').1
    have hjw : j < (p.1.1.word c.2.2).length := by rw [← H.len c.2.2 ht]; exact hjs
    have hrail : rail (Expr.letterOf p.1.1 (c.2.2, j)) = false := H.offOcc c hc hl k hk j hj
    have hy : ReaderEnd NT rail p.1.1 TL c (c.2.2, j) false := Or.inl ⟨hl, rfl, hjw, rfl, hrail⟩
    have hg : σ = (Dd.segsAt p (Dd.raOf p c.2.2)).getD j (0, false, false, 0) := by
      rw [List.getD_eq_getElem?_getD, hσ', Option.getD_some]
    simp only [ownEndTest, ↓reduceIte, hcutF c hc (c.2.2, j) (Or.inr rfl), Bool.not_false, Bool.and_true]
    rw [hleg c hc (c.2.2, j) false hy hrail, hg, hdir c.2.2 ht j hjw]
    cases (Expr.labOf (ownerLab NT.listOne (letterSrcAt TL CO) p (CutGraph.vertexAt p v)) (c.2.2, j)).2.2 <;> rfl
  · -- the fresh outputs of the tables
    intro c hc hl j σ hσ hf
    have ht := (recipeTriples_addresses r c hc).2
    have hjs : j < (Dd.segsAt p (Dd.raOf p c.2.2)).length := (List.getElem?_eq_some_iff.mp hσ).1
    have hf' : (routeFreshFlags TL CO chartL c.1 (Dd.segsAt p (Dd.raOf p c.2.1)).length
        (Dd.segsAt p (Dd.raOf p c.2.2)).length).getD j false = true := by
      rw [← hfresh]
      exact hf
    rw [getD_routeFreshFlags] at hf'
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hf'
    obtain ⟨⟨rfl, -⟩, hhead⟩ := hf'
    have htl : c.1 = TL := by
      rcases eq_or_chart_of_headFresh hhead with e | e
      · exact e
      · by_contra hne
        rw [H.chart c hc hne] at e
        exact Bool.false_ne_true e
    have hjw : 0 < (p.1.1.word c.2.2).length := by rw [← H.len c.2.2 ht]; exact hjs
    have hrail : rail (Expr.letterOf p.1.1 (c.2.2, 0)) = false := (H.offTr c hc htl).1
    have hy : ReaderEnd NT rail p.1.1 TL c (c.2.2, 0) false := Or.inr (Or.inl ⟨htl, rfl, rfl, hjw, rfl⟩)
    have hg : σ = (Dd.segsAt p (Dd.raOf p c.2.2)).getD 0 (0, false, false, 0) := by
      rw [List.getD_eq_getElem?_getD, hσ, Option.getD_some]
    simp only [ownEndTest, ↓reduceIte, hcutF c hc (c.2.2, 0) (Or.inr rfl), Bool.not_false, Bool.and_true]
    rw [hleg c hc (c.2.2, 0) false hy hrail, hg, hdir c.2.2 ht 0 hjw]
    cases (Expr.labOf (ownerLab NT.listOne (letterSrcAt TL CO) p (CutGraph.vertexAt p v)) (c.2.2, 0)).2.2 <;> rfl
  · -- the read inputs of the tables
    intro c hc hl _ j σ hσ hf
    have hs := (recipeTriples_addresses r c hc).1
    have hjs : j < (Dd.segsAt p (Dd.raOf p c.2.1)).length := (List.getElem?_eq_some_iff.mp hσ).1
    have hf' : (routeInFlags TL c.1 (Dd.segsAt p (Dd.raOf p c.2.1)).length
        (Dd.segsAt p (Dd.raOf p c.2.2)).length).getD j false = true := by
      rw [← hin]
      simpa only [segInFresh, segInFlags, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hjs,
        Option.map_some, Option.getD_some] using hf
    obtain ⟨htl, hjl⟩ := routeInFlags_spec hf'
    rw [H.len c.2.1 hs] at hjl
    have hrail : rail (Expr.letterOf p.1.1 (c.2.1, j)) = false := by
      have h := (H.offTr c hc htl).2
      rwa [show (p.1.1.word c.2.1).length - 1 = j by omega] at h
    have hy : ReaderEnd NT rail p.1.1 TL c (c.2.1, j) true := Or.inr (Or.inr ⟨htl, rfl, hjl, rfl⟩)
    have hjw : j < (p.1.1.word c.2.1).length := by omega
    have hg : σ = (Dd.segsAt p (Dd.raOf p c.2.1)).getD j (0, false, false, 0) := by
      rw [List.getD_eq_getElem?_getD, hσ, Option.getD_some]
    simp only [ownEndTest, Bool.false_eq_true, ↓reduceIte, hcutF c hc (c.2.1, j) (Or.inl rfl), Bool.false_or]
    rw [hleg c hc (c.2.1, j) true hy hrail, hg, hdir c.2.1 hs j hjw]
    cases (Expr.labOf (ownerLab NT.listOne (letterSrcAt TL CO) p (CutGraph.vertexAt p v)) (c.2.1, j)).2.2 <;> rfl
  · -- the readers of the cuts and their returns
    intro w hw c hc
    have h := (hcutB _).mpr (hcuts w hw c hc)
    simp [ownEndTest, h]

end Select

/-! ## The labels of the carried positions -/

/-- **A word read as one letter in one orientation is read as one letter with its label in either.** -/
theorem decoWordAt_single_label {P : DecoProgram} {a : ℕ} {b₀ : Bool} {t : DecoLetter}
    (h : decoWordAt P a b₀ = [t]) (b : Bool) : ∃ t', decoWordAt P a b = [t'] ∧ t'.2.1 = t.2.1 := by
  unfold decoWordAt at h ⊢
  cases b₀ <;> cases b
  · exact ⟨t, by simpa using h, rfl⟩
  · simp only [Bool.false_eq_true, ↓reduceIte] at h
    have hl : (P.word a).length = 1 := by simpa using congrArg List.length h
    obtain ⟨u, hu⟩ := List.length_eq_one_iff.mp hl
    rw [hu] at h
    simp only [List.reverse_singleton, List.map_cons, List.map_nil, List.cons.injEq, and_true] at h
    refine ⟨u, by simp [hu], ?_⟩
    rw [← h]
    rfl
  · simp only [↓reduceIte] at h
    refine ⟨DecoLetter.dual t, by simp [h], rfl⟩
  · exact ⟨t, by simpa using h, rfl⟩

/-- **The label of a position of a segment reading a letter** is the label of its node at the first letter of the
segment, in either orientation. -/
theorem posLabel_eq_ownLabel {P : DecoProgram} {p : MacroState} {σ : ℕ × Bool × Bool × ℕ} {x : Letter}
    (h : SegLetter P p σ x) (i : ℕ) (b : Bool) : posLabel P (σ.1, i, b) = ownLabel p (σ.1, i, b) := by
  obtain ⟨t', ht', hl⟩ := decoWordAt_single_label h b
  unfold posLabel ownLabel
  dsimp only
  rw [ht']
  cases i with
  | zero => simp [hl]
  | succ i => simp

/-! ## The starts that type a vertex, read off the drawing -/

/-- No position is selected when the test fails at every end. -/
theorem marksByReads_eq_nil (P : DecoProgram) {own : MemberRead → Bool} {E : List (AccTerm × (ℕ × ℕ × Bool) × ℕ)}
    {M : List MemberRead} (h : ∀ m ∈ M, own m = false) : marksByReads P own E M = [] := by
  unfold marksByReads
  refine List.filterMap_eq_nil_iff.mpr fun em hem => ?_
  simp [h em.2 (List.of_mem_zip hem).2]

/-- **An enumeration of a list, flattened, is the flattening along the range of its length.** -/
theorem zipIdx_flatMap_eq {α β : Type} (d : α) (F : α → ℕ → List β) :
    ∀ (row : List α) (n : ℕ), (row.zipIdx n).flatMap (fun qk => F qk.1 qk.2) =
      (List.range row.length).flatMap fun k => F (row.getD k d) (n + k)
  | [], _ => rfl
  | a :: row, n => by
      rw [List.zipIdx_cons, List.flatMap_cons, zipIdx_flatMap_eq d F row (n + 1), List.length_cons,
        List.range_succ_eq_map, List.flatMap_cons, List.flatMap_map]
      simp only [List.getD_cons_zero, Nat.add_zero, List.getD_cons_succ]
      congr 1
      refine List.flatMap_congr fun k _ => ?_
      rw [Nat.add_assoc, Nat.add_comm 1 k]

/-- Member lists with the lengths of the segment lists of the ports of a row hold as many members as the row has
segments. -/
theorem length_flatten_of_forall₂ {S : ℕ × Bool → List (ℕ × Bool × Bool × ℕ)} :
    ∀ {row : List (ℕ × Bool)} {mss : List (List AccTerm)},
      List.Forall₂ (fun q m => m.length = (S q).length) row mss → mss.flatten.length = (row.flatMap S).length
  | _, _, .nil => rfl
  | _, _, .cons h t => by
      simp only [List.flatten_cons, List.length_append, List.flatMap_cons, h, length_flatten_of_forall₂ t]

/-- One entry per segment of every port of an enumerated row. -/
theorem length_zipIdx_flatMap {β γ δ : Type} (S : β → List γ) (G : ℕ → ℕ → δ) :
    ∀ (row : List β) (n : ℕ),
      ((row.zipIdx n).flatMap fun qk => (List.range (S qk.1).length).map (G qk.2)).length = (row.flatMap S).length
  | [], _ => rfl
  | a :: row, n => by
      rw [List.zipIdx_cons, List.flatMap_cons, List.flatMap_cons, List.length_append, List.length_append,
        List.length_map, List.length_range, length_zipIdx_flatMap S G row (n + 1)]

section Vertex

variable {K : Type} [Field K] [StarRing K]

/-- **The facts of an owner its typing starts use** (Lemmas 14.24 and 14.34): it reads each address once and
its occurrences the empty word; it is typed by segments with its atoms holding from the empty source, on segments of
one letter; its readers have the facts of the route; its node tables flag the fresh outputs and read inputs of the
route; the direction of the segment of every letter is that of the labelling of the owner; its cuts are cuts of
circles. -/
structure OwnerMarkFacts (NT : NodeTables R.signature) (Dd : ReplayDeco) (p : MacroState) (TL : ℕ)
    (CO : ℕ → Option CoreKind) (chartL : ℕ → Bool) (rail : Letter → Bool) (v : ℕ) (r : Recipe) : Prop where
  nodup : r.addresses.Nodup
  occEmpty : OccInputsEmpty NT (Dd.words p) (Dd.raOf p) r
  atoms : ∃ (X : CompressedExpansion R.signature) (carries : Fin R.signature.coupons → Bool)
    (tabV : ℕ → ℕ → ℕ → List AccTerm → List AccTerm → Option (DecoSel R AccTerm))
    (TableOK : ℕ → ℕ → ℕ → List AccTerm → List AccTerm → Option (DecoSel R AccTerm) → Prop),
    WordsOK NT (Dd.words p) (Dd.raOf p) (Dd.cutsAt p) (Dd.segsAt p) (Dd.prog p) X carries r ∧
    AtomsOK NT (Dd.words p) (Dd.raOf p) (Dd.cutsAt p) (Dd.segsAt p)
      (cwDecoOf NT Dd.progOf Dd.addrOf Dd.raOf Dd.cutsAt Dd.segsAt Dd.memOf p (CutGraph.vertexAt p v))
      (cvDecoOf NT Dd.progOf Dd.addrOf Dd.raOf Dd.cutsAt Dd.segsAt Dd.memOf p (CutGraph.vertexAt p v))
      tabV rail TableOK r 0 0 []
  src : r.segSrc (Dd.segsAt p) (Dd.raOf p) = []
  one : ∀ a ∈ r.addresses, ∀ σ ∈ Dd.segsAt p (Dd.raOf p a), (Dd.prog p).len σ.1 = 1
  readers : ReaderFacts NT (Dd.words p) (Dd.raOf p) (Dd.segsAt p) rail p.1.1 TL CO chartL r
  fresh : NT.freshFlags = routeFreshFlags TL CO chartL
  inFlags : NT.inFlags = routeInFlags TL
  dir : ∀ a ∈ r.addresses, ∀ i < (p.1.1.word a).length,
    ((Dd.segsAt p (Dd.raOf p a)).getD i (0, false, false, 0)).2.2.1 =
      (Expr.labOf (ownerLab NT.listOne (letterSrcAt TL CO) p (CutGraph.vertexAt p v)) (a, i)).2.2
  cuts : ∀ w ∈ r.addresses, ∀ c ∈ Dd.cutsAt p w, (w, c.1) ∈ circleCuts NT.listOne (letterSrcAt TL CO) rail p

/-- **The facts of a coupon node its typing starts use** (Lemma 14.34): its port segments of one letter, one
per place of the port, leaving exactly at the places the drawing directs out of the node; off list `1`, its
expression has a variable beyond every place of its row. -/
structure CouponMarkFacts (NT : NodeTables R.signature) (T : ReplayTable K) (Dd : ReplayDeco) (p : MacroState)
    (v l : ℕ) : Prop where
  unit : ∀ q ∈ (CutGraph.vertexAt p v).2, ∀ s ∈ Dd.portSegs p q, (Dd.prog p).len s.1 = 1
  len : ∀ k < (CutGraph.vertexAt p v).2.length,
    (Dd.portSegs p (CutGraph.portOf p v k)).length = CutGraph.portLen p (CutGraph.portOf p v k)
  dir : ∀ k < (CutGraph.vertexAt p v).2.length, ∀ i < CutGraph.portLen p (CutGraph.portOf p v k),
    CutGraph.leavesAt Dd p (CutGraph.portOf p v k) i = CutGraph.portDir p (CutGraph.portOf p v k) i
  vars : NT.listOne l = false → ((CutGraph.vertexAt p v).2.flatMap (Dd.portSegs p)).length <
    nVars (nodeExpr NT T p.1.1 (Dd.words p) (Dd.addrOf p) (Dd.raOf p) (CutGraph.vertexAt p v))

variable (NT : NodeTables R.signature) (T : ReplayTable K) (Dd : ReplayDeco) (p : MacroState)

/-- **The own starts of an owner are its carried positions selected by the test at their ends**, in step with their
member reads and below the variables of the owner before its reads. -/
theorem ownStarts_owner {TL : ℕ} {CO : ℕ → Option CoreKind} {chartL : ℕ → Bool} {rail : Letter → Bool}
    {couponB : ℕ → ℕ → ℕ → Bool} {legB : CEnd → Bool} {cutB : ℕ × ℕ → Bool}
    (hlegB : ∀ s, legB s = true ↔ CutGraph.LegStart NT.listOne (letterSrcAt TL CO) rail p s)
    (hcutB : ∀ x, cutB x = true ↔ x ∈ circleCuts NT.listOne (letterSrcAt TL CO) rail p)
    (hnd : (recipeAddrsOf p.1.2.2).Nodup) {vi : ℕ} (hvi : vi < p.1.2.2.length) {r : Recipe}
    (hr : (CutGraph.vertexAt p vi).1 = .inr r) (F : OwnerMarkFacts NT Dd p TL CO chartL rail vi r) :
    nodeStartMarksF NT Dd.progOf Dd.addrOf Dd.raOf Dd.cutsAt Dd.segsAt Dd.memOf p (CutGraph.vertexAt p vi) =
        marksByReads (Dd.prog p) (ownEndTest couponB legB cutB) (ownCarriedOf NT Dd p (CutGraph.vertexAt p vi))
          (ownReadsOf NT Dd p vi) ∧
      (ownCarriedOf NT Dd p (CutGraph.vertexAt p vi)).length = (ownReadsOf NT Dd p vi).length ∧
      ∀ m ∈ nodeStartMarksF NT Dd.progOf Dd.addrOf Dd.raOf Dd.cutsAt Dd.segsAt Dd.memOf p (CutGraph.vertexAt p vi),
        m.2 < nodeReadsBaseF NT T Dd.progOf Dd.addrOf Dd.raOf Dd.cutsAt p (CutGraph.vertexAt p vi) := by
  obtain ⟨X', carries, tabV, TableOK, hW, hA⟩ := F.atoms
  have hS : EndsSelect NT Dd p (ownEndTest couponB legB cutB) r :=
    endsSelect_ownEndTest hlegB hcutB hnd hvi hr F.nodup F.readers F.fresh F.inFlags F.dir F.cuts
  have key := startMarks_passCarriedR_eq NT Dd p X' carries
    (cwDecoOf NT Dd.progOf Dd.addrOf Dd.raOf Dd.cutsAt Dd.segsAt Dd.memOf p (CutGraph.vertexAt p vi))
    (cvDecoOf NT Dd.progOf Dd.addrOf Dd.raOf Dd.cutsAt Dd.segsAt Dd.memOf p (CutGraph.vertexAt p vi)) tabV rail
    TableOK (ownEndTest couponB legB cutB) r 0 0 [] F.occEmpty hW hA (by rw [F.src]; rfl) F.one hS
  have e1 : nodeStartMarksF NT Dd.progOf Dd.addrOf Dd.raOf Dd.cutsAt Dd.segsAt Dd.memOf p (CutGraph.vertexAt p vi) =
      startMarks (Dd.prog p) (passCarriedR NT (Dd.words p) (Dd.raOf p) (Dd.cutsAt p) (Dd.segsAt p)
        (cwDecoOf NT Dd.progOf Dd.addrOf Dd.raOf Dd.cutsAt Dd.segsAt Dd.memOf p (CutGraph.vertexAt p vi))
        (cvDecoOf NT Dd.progOf Dd.addrOf Dd.raOf Dd.cutsAt Dd.segsAt Dd.memOf p (CutGraph.vertexAt p vi))
        (Dd.prog p) r 0 0 []) (recipeStartF NT (Dd.words p) (Dd.raOf p) (Dd.cutsAt p) (Dd.segsAt p) r 0) := by
    unfold nodeStartMarksF
    rw [hr]
  have e2 : ownCarriedOf NT Dd p (CutGraph.vertexAt p vi) =
      passCarried NT (Dd.words p) (Dd.raOf p) (Dd.cutsAt p) (Dd.segsAt p)
        (cwDecoOf NT Dd.progOf Dd.addrOf Dd.raOf Dd.cutsAt Dd.segsAt Dd.memOf p (CutGraph.vertexAt p vi))
        (cvDecoOf NT Dd.progOf Dd.addrOf Dd.raOf Dd.cutsAt Dd.segsAt Dd.memOf p (CutGraph.vertexAt p vi))
        (Dd.prog p) r 0 0 [] := by
    unfold ownCarriedOf
    rw [hr]
  have e3 : ownReadsOf NT Dd p vi = CutGraph.passCarriedReads NT Dd p r := by
    unfold ownReadsOf
    rw [hr]
  have e4 : nodeReadsBaseF NT T Dd.progOf Dd.addrOf Dd.raOf Dd.cutsAt p (CutGraph.vertexAt p vi) =
      nVars (recipeC NT (Dd.words p) (Dd.raOf p) (Dd.cutsAt p) r) := by
    unfold nodeReadsBaseF
    rw [hr]
  refine ⟨by rw [e1, e2, e3]; exact key.1, by rw [e2, e3]; exact key.2, fun m hm => ?_⟩
  rw [e1] at hm
  rw [e4]
  obtain ⟨e, -, hst, rfl⟩ := (mem_startMarks (Dd.prog p)).mp hm
  have h := (recipeStartF_range NT (Dd.words p) (Dd.raOf p) (Dd.cutsAt p) (Dd.segsAt p) r 0 e.2.2 hst).2
  simpa using h

/-- **The own starts of a coupon node are its carried positions selected by the test at their ends**: none at a node
of list `1`; elsewhere its leaving port places, in step with their member reads and below the variables of its
expression. -/
theorem ownStarts_coupon {legB : CEnd → Bool} {cutB : ℕ × ℕ → Bool} {vi : ℕ} {l : ℕ}
    (hl : (CutGraph.vertexAt p vi).1 = .inl l) (F : CouponMarkFacts NT T Dd p vi l) :
    nodeStartMarksF NT Dd.progOf Dd.addrOf Dd.raOf Dd.cutsAt Dd.segsAt Dd.memOf p (CutGraph.vertexAt p vi) =
        marksByReads (Dd.prog p) (ownEndTest (couponEndB NT.listOne p) legB cutB)
          (ownCarriedOf NT Dd p (CutGraph.vertexAt p vi)) (ownReadsOf NT Dd p vi) ∧
      (ownCarriedOf NT Dd p (CutGraph.vertexAt p vi)).length = (ownReadsOf NT Dd p vi).length ∧
      ∀ m ∈ nodeStartMarksF NT Dd.progOf Dd.addrOf Dd.raOf Dd.cutsAt Dd.segsAt Dd.memOf p (CutGraph.vertexAt p vi),
        m.2 < nodeReadsBaseF NT T Dd.progOf Dd.addrOf Dd.raOf Dd.cutsAt p (CutGraph.vertexAt p vi) := by
  set row := (CutGraph.vertexAt p vi).2 with hrow
  set S : ℕ × Bool → List (ℕ × Bool × Bool × ℕ) := portSegsAt (Dd.segsAt p) (Dd.addrOf p) with hS
  set ms := (nodePortsOf NT Dd.progOf Dd.addrOf Dd.raOf Dd.cutsAt Dd.segsAt
    (cwDecoOf NT Dd.progOf Dd.addrOf Dd.raOf Dd.cutsAt Dd.segsAt Dd.memOf)
    (cvDecoOf NT Dd.progOf Dd.addrOf Dd.raOf Dd.cutsAt Dd.segsAt Dd.memOf) (Dd.resetFlags NT) p
      (CutGraph.vertexAt p vi)).flatten with hms
  have e2 : ownCarriedOf NT Dd p (CutGraph.vertexAt p vi) = carriedAt (Dd.prog p) 1 (row.flatMap S) ms := by
    unfold ownCarriedOf
    rw [hl]
  -- the member reads, port by port
  have hend : ∀ k i, CutGraph.exposedEnd p vi k i = .term vi k i := by
    intro k i
    unfold CutGraph.exposedEnd
    rw [hl]
  have e3 : ownReadsOf NT Dd p vi = (row.zipIdx 0).flatMap fun qk =>
      (List.range (S qk.1).length).map fun i => MemberRead.at (.term vi qk.2 i) .one := by
    unfold ownReadsOf
    rw [hl]
    simp only [hend]
    rw [zipIdx_flatMap_eq (0, false) (fun q k => (List.range (S q).length).map fun i =>
      MemberRead.at (.term vi k i) .one) row 0]
    refine List.flatMap_congr fun k hk => ?_
    have hk' : k < row.length := List.mem_range.mp hk
    rw [Nat.zero_add, ← F.len k hk']
    rfl
  -- the members cover the segments of the row
  have hmslen : ms.length = (row.flatMap S).length := by
    have h := forall₂_couponMembers (Dd.segsAt p) (Dd.addrOf p) (Dd.resetFlags NT p) row
    have hc : nodePortsOf NT Dd.progOf Dd.addrOf Dd.raOf Dd.cutsAt Dd.segsAt
        (cwDecoOf NT Dd.progOf Dd.addrOf Dd.raOf Dd.cutsAt Dd.segsAt Dd.memOf)
        (cvDecoOf NT Dd.progOf Dd.addrOf Dd.raOf Dd.cutsAt Dd.segsAt Dd.memOf) (Dd.resetFlags NT) p
          (CutGraph.vertexAt p vi) = couponMembers (Dd.segsAt p) (Dd.addrOf p) (Dd.resetFlags NT p) row := by
      unfold nodePortsOf
      rw [hl]
    rw [hms, hc]
    exact length_flatten_of_forall₂ h
  have hone : ∀ σ ∈ row.flatMap S, (Dd.prog p).len σ.1 = 1 := by
    intro σ hσ
    obtain ⟨q, hq, hσq⟩ := List.mem_flatMap.mp hσ
    exact F.unit q hq σ hσq
  have hlenC : (carriedAt (Dd.prog p) 1 (row.flatMap S) ms).length = (row.flatMap S).length := by
    rw [carriedAt_one (Dd.prog p) 1 _ ms hone (by omega), List.length_map, List.length_range]
  have hlenR : (ownReadsOf NT Dd p vi).length = (row.flatMap S).length := by
    rw [e3]
    exact length_zipIdx_flatMap S (fun k i => MemberRead.at (CEnd.term vi k i) .one) row 0
  have hlen : (ownCarriedOf NT Dd p (CutGraph.vertexAt p vi)).length = (ownReadsOf NT Dd p vi).length := by
    rw [e2, hlenC, hlenR]
  cases hL : NT.listOne l
  · -- off list `1`: the leaving port places
    have e1 : nodeStartMarksF NT Dd.progOf Dd.addrOf Dd.raOf Dd.cutsAt Dd.segsAt Dd.memOf p (CutGraph.vertexAt p vi) =
        couponMarks (Dd.prog p) 1 (row.flatMap S) := by
      unfold nodeStartMarksF
      rw [hl]
      simp [hL]
      rfl
    refine ⟨?_, hlen, fun m hm => ?_⟩
    · rw [e1, e2, e3]
      refine couponMarks_ports (Dd.prog p) _ vi S row 1 0 ms (fun q hq σ hσ => F.unit q hq σ hσ) (by omega) ?_
      intro qk hqk i hi
      have hq : row[qk.2]? = some qk.1 := List.mem_zipIdx_iff_getElem?.mp hqk
      have hk : qk.2 < row.length := (List.getElem?_eq_some_iff.mp hq).1
      have hport : CutGraph.portOf p vi qk.2 = qk.1 := by
        show row.getD qk.2 (0, false) = qk.1
        rw [List.getD_eq_getElem?_getD, hq]
        rfl
      have hlen' := F.len qk.2 hk
      rw [hport] at hlen'
      have hi' : i < CutGraph.portLen p (CutGraph.portOf p vi qk.2) := by
        rw [hport, ← hlen']
        exact hi
      have hd := F.dir qk.2 hk i hi'
      rw [hport, CutGraph.leavesAt_of_unit Dd p (F.unit qk.1 (List.mem_of_getElem? hq)) hi] at hd
      show couponEndB NT.listOne p vi qk.2 i = _
      simp only [couponEndB, hl, hL, Bool.not_false, Bool.true_and]
      rw [hport]
      exact hd.symm
    · rw [e1] at hm
      have hv : (row.flatMap S).length <
          nVars (nodeExpr NT T p.1.1 (Dd.words p) (Dd.addrOf p) (Dd.raOf p) (CutGraph.vertexAt p vi)) := F.vars hL
      have hb : nodeReadsBaseF NT T Dd.progOf Dd.addrOf Dd.raOf Dd.cutsAt p (CutGraph.vertexAt p vi) =
          nVars (nodeExpr NT T p.1.1 (Dd.words p) (Dd.addrOf p) (Dd.raOf p) (CutGraph.vertexAt p vi)) := by
        unfold nodeReadsBaseF
        rw [hl]
      rw [hb]
      rw [couponMarks_one (Dd.prog p) _ 1 hone] at hm
      obtain ⟨j, hj, hjm⟩ := List.mem_filterMap.mp hm
      have hj' : j < (row.flatMap S).length := List.mem_range.mp hj
      have hm2 : m.2 = 1 + j := by
        by_cases hc : ((row.flatMap S).getD j (0, false, false, 0)).2.2.1 = true
        · rw [ite_eq_left hc] at hjm
          rw [← Option.some.inj hjm]
        · rw [ite_eq_right hc] at hjm
          exact absurd hjm (by simp)
      rw [hm2]
      omega
  · -- of list `1`: no own start
    have e1 : nodeStartMarksF NT Dd.progOf Dd.addrOf Dd.raOf Dd.cutsAt Dd.segsAt Dd.memOf p (CutGraph.vertexAt p vi) =
        [] := by
      unfold nodeStartMarksF
      rw [hl]
      simp [hL]
    refine ⟨?_, hlen, fun m hm => by rw [e1] at hm; exact absurd hm List.not_mem_nil⟩
    rw [e1, marksByReads_eq_nil]
    intro m hm
    rw [e3] at hm
    obtain ⟨qk, -, hm⟩ := List.mem_flatMap.mp hm
    obtain ⟨i, -, rfl⟩ := List.mem_map.mp hm
    simp [ownEndTest, couponEndB, hl, hL]

open Classical in
/-- **The starts that type a vertex, read off the drawing** (Lemma 14.34, of several starts of a strand one being
chosen):
the typing starts of a vertex are its own carried positions selected by the test `ownEndTest` at their ends (the
leaving places at a coupon node off list `1`; the free legs at which strands start and the readers of the cuts at an
owner), labelled by the nodes of their segments, then its reads of the labels `keepF` admits, labelled by the places
of their starts, when the vertex has the facts of its kind, its row holds each port once, its positions read letters
labelled by their nodes, and `keepF` admits exactly the labels no node starts. -/
theorem typingMarks_vertex (X : CompressedExpansion R.signature) {TL : ℕ} {CO : ℕ → Option CoreKind}
    {chartL : ℕ → Bool} {rail : Letter → Bool} {legB : CEnd → Bool} {cutB : ℕ × ℕ → Bool} {keepF : ℕ × ℕ → Bool}
    (hlegB : ∀ s, legB s = true ↔ CutGraph.LegStart NT.listOne (letterSrcAt TL CO) rail p s)
    (hcutB : ∀ x, cutB x = true ↔ x ∈ circleCuts NT.listOne (letterSrcAt TL CO) rail p)
    (hnd : (recipeAddrsOf p.1.2.2).Nodup) {vi : ℕ} (hvi : vi < p.1.2.2.length)
    (hrow : (CutGraph.vertexAt p vi).2.Nodup)
    (hown : ∀ r, (CutGraph.vertexAt p vi).1 = .inr r → OwnerMarkFacts NT Dd p TL CO chartL rail vi r)
    (hcoup : ∀ l, (CutGraph.vertexAt p vi).1 = .inl l → CouponMarkFacts NT T Dd p vi l)
    (hlab : ∀ e ∈ ownCarriedOf NT Dd p (CutGraph.vertexAt p vi), posLabel (Dd.prog p) e.2.1 = ownLabel p e.2.1)
    (hrlab : ∀ st ∈ readStartsOf Dd p (CutGraph.vertexAt p vi), pieceLabel (Dd.prog p) st = readLabel p st)
    (hkeep : ∀ st ∈ readStartsOf Dd p (CutGraph.vertexAt p vi),
      keepF (readLabel p st) = !decide (Dd.NodeStarted NT p (readLabel p st))) :
    (decoTypingNodeMarks NT T Dd p (CutGraph.vertexAt p vi)).1 =
      vertexMarksData (ownLabel p) (ownEndTest (couponEndB NT.listOne p) legB cutB) (readLabel p) keepF
        ((CutGraph.decoCarriedOf X NT T Dd p (CutGraph.vertexAt p vi)).map Prod.snd)
        (CutGraph.nodeCarriedReads NT Dd p vi) (readStartsOf Dd p (CutGraph.vertexAt p vi)) := by
  have hmss := length_nodePortsOf NT Dd p (CutGraph.vertexAt p vi)
  suffices H : nodeStartMarksF NT Dd.progOf Dd.addrOf Dd.raOf Dd.cutsAt Dd.segsAt Dd.memOf p (CutGraph.vertexAt p vi) =
        marksByReads (Dd.prog p) (ownEndTest (couponEndB NT.listOne p) legB cutB)
          (ownCarriedOf NT Dd p (CutGraph.vertexAt p vi)) (ownReadsOf NT Dd p vi) ∧
      (ownCarriedOf NT Dd p (CutGraph.vertexAt p vi)).length = (ownReadsOf NT Dd p vi).length ∧
      ∀ m ∈ nodeStartMarksF NT Dd.progOf Dd.addrOf Dd.raOf Dd.cutsAt Dd.segsAt Dd.memOf p (CutGraph.vertexAt p vi),
        m.2 < nodeReadsBaseF NT T Dd.progOf Dd.addrOf Dd.raOf Dd.cutsAt p (CutGraph.vertexAt p vi) by
    obtain ⟨hownE, hownlen, hbound⟩ := H
    refine (typingMarks_eq_vertexMarksData X NT T Dd (fun lab => !decide (Dd.NodeStarted NT p lab))
      (ownEndTest (couponEndB NT.listOne p) legB cutB) p vi hownE hownlen hbound hrow hmss).trans ?_
    refine vertexMarksData_congr ?_ hrlab ?_
    · intro c hc
      rw [take_decoCarried_own X NT T Dd p vi hrow hmss] at hc
      obtain ⟨e, he, rfl⟩ := List.mem_map.mp hc
      exact hlab e he
    · intro st hst
      rw [hrlab st hst]
      exact (hkeep st hst).symm
  cases hv : (CutGraph.vertexAt p vi).1 with
  | inl l => exact ownStarts_coupon NT T Dd p hv (hcoup l hv)
  | inr r => exact ownStarts_owner NT T Dd p hlegB hcutB hnd hvi hv (hown r hv)

end Vertex

end SymPlGH.Record.Direct
