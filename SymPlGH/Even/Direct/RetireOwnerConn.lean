module

public import SymPlGH.Even.Direct.RetireStepRegion

/-!
# The strands of the owner of a retired root tree through its strips

Lemma 14.34 (the strands are the maximal paths of one letter through the
identities, the genuine cups and caps and the continued segments of the tables), Lemma 14.37 (the enlarged strip coupon
`Aᵛ Aᵛ A → Y Aᵛ Aᵛ A Yᵛ` carries the cup of the travelling word between the far word and its dual), Lemma 14.22 (the
owner of a pure closed root tree).

A strip of a root tree joins the letters of its two `Y` ribbons at one place. Its owner after the retirement joins them
too, by its recipe: the enlarged strip coupon of the strip, when it continues the letter `i` of the far word across the
cup to the mirror letter of its dual (`StripCup`, a table of list `1` whose sources pair the letters `i` and
`2|Y| + 2 - i` of its target), reaches through the identities of the two `Y` words the two contour ports of the strip
(`Expr.conn_stripCoupon`). The strands of an enlarged branch, of the enlarged COPY of the legs and of the owner contain
those of the strips at the places of the contour ports (`TreeAddrs.enlargedBranch_conn`, `TreeAddrs.enlargedComb_conn`,
`RootTree.owner_conn`). Every other place of the contour is a letter of the input of a decoder: a place of the target
at a strip lies on a strand with another place (`TreeAddrs.enlargedBranch_starts`, `TreeAddrs.enlargedComb_starts`,
`RootTree.owner_starts`).

* `wordPlaces`: the places of the letters of a port over a word function, in the order the node reads them
  (`portPlaces p q = wordPlaces (macroWord p.1) q`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner

/-! ## Strands through composites and tensor products -/

namespace Expr

variable {ws : WordProgram} {listOne : ℕ → Bool} {tsrc : ℕ → ℕ → ℕ → ℕ → Option ℕ}

/-- The target length is the length of the target word. -/
theorem tgtLen_eq_length (ws : WordProgram) : ∀ r : Expr, r.tgtLen ws = (r.tgt ws).length
  | .coupon _ _ _ => rfl
  | .identity _ => rfl
  | .cup _ => by simp [tgtLen, tgt, WordNode.dualWord]; omega
  | .cap _ => rfl
  | .comp _ g => tgtLen_eq_length ws g
  | .tensor f g => by simp [tgtLen, tgt, tgtLen_eq_length ws f, tgtLen_eq_length ws g]

/-- The source length is the length of the source word. -/
theorem srcLen_eq_length (ws : WordProgram) : ∀ r : Expr, r.srcLen ws = (r.src ws).length
  | .coupon _ _ _ => rfl
  | .identity _ => rfl
  | .cup _ => rfl
  | .cap _ => by simp [srcLen, src, WordNode.dualWord]; omega
  | .comp f _ => srcLen_eq_length ws f
  | .tensor f g => by simp [srcLen, src, srcLen_eq_length ws f, srcLen_eq_length ws g]

/-- A strand of the second arm of a composite between places of its target is a strand of the composite. -/
theorem conn_comp_second {f g : Expr} {a b : ℕ} (h : g.Conn ws listOne tsrc (true, a) (true, b)) :
    (Expr.comp f g).Conn ws listOne tsrc (true, a) (true, b) :=
  Relation.EqvGen.rel _ _ (Or.inr ⟨(true, a), (true, b), h, rfl, rfl⟩)

/-- A strand of the first factor of a tensor product is a strand of the product. -/
theorem conn_tensor_first {f g : Expr} {a b : Bool × ℕ} (h : f.Conn ws listOne tsrc a b) :
    (Expr.tensor f g).Conn ws listOne tsrc a b :=
  Or.inl h

/-- A strand of the second factor of a tensor product between places of its target is a strand of the product,
shifted past the target of the first factor. -/
theorem conn_tensor_second {f g : Expr} {a b : ℕ} (h : g.Conn ws listOne tsrc (true, a) (true, b)) :
    (Expr.tensor f g).Conn ws listOne tsrc (true, a + f.tgtLen ws) (true, b + f.tgtLen ws) :=
  Or.inr ⟨(true, a), (true, b), h, rfl, rfl⟩

/-- **The cup of an enlarged strip coupon** (Lemma 14.37): a table of list `1` from a word of three letters to a word of
`2p + 3` letters, whose source of the letter `i < p` of its target is the letter `2p + 2 - i` of its target, the mirror
letter of the dual word. -/
def StripCup (ws : WordProgram) (listOne : ℕ → Bool) (tsrc : ℕ → ℕ → ℕ → ℕ → Option ℕ) (l s t p : ℕ) : Prop :=
  listOne l = true ∧ (ws.word s).length = 3 ∧ (ws.word t).length = 2 * p + 3 ∧
    ∀ i < p, tsrc l 3 (2 * p + 3) i = some (3 + (2 * p + 2 - i))

/-- **The far word of an enlarged strip coupon reaches its dual across the cup** (Lemma 14.37): in the strip coupon
followed by the two `Y` identities around a map of three letters, the letter `i` of the first `Y` word is on one strand
with the mirror letter of the second. -/
theorem conn_stripCoupon {l s t yF yL : ℕ} {rest : Expr} {p : ℕ} (hcup : StripCup ws listOne tsrc l s t p)
    (hF : (ws.word yF).length = p) (hL : (ws.word yL).length = p) (hrest : rest.srcLen ws = 3) {i : ℕ}
    (hi : i < p) :
    (Expr.comp (.coupon l s t) (.tensor (.identity yF) (.tensor rest (.identity yL)))).Conn ws listOne tsrc
      (true, i) (true, p + rest.tgtLen ws + (p - 1 - i)) := by
  obtain ⟨hl, hs, ht, hsrc⟩ := hcup
  -- the first `Y` letter at the target of the composite and at the middle word
  have e1 : (Expr.tensor (.identity yF) (.tensor rest (.identity yL))).Conn ws listOne tsrc (true, i) (false, i) :=
    Or.inl ⟨rfl, by rw [hF]; exact hi⟩
  -- the cup of the strip coupon
  have e2 : (Expr.coupon l s t).Conn ws listOne tsrc (true, i) (true, 2 * p + 2 - i) := by
    refine ⟨hl, Or.inl ⟨rfl, ?_, 3 + (2 * p + 2 - i), ?_, ?_, ?_⟩⟩
    · show i < (ws.word t).length
      rw [ht]
      omega
    · rw [hs, ht]
      omega
    · show tsrc l (ws.word s).length (ws.word t).length i = some (3 + (2 * p + 2 - i))
      rw [hs, ht]
      exact hsrc i hi
    · rw [hs]
      split_ifs with h
      · exact absurd h (by omega)
      · rw [Nat.add_sub_cancel_left]
  -- the mirror letter at the middle word and at the target of the composite
  have e3 : (Expr.tensor (.identity yF) (.tensor rest (.identity yL))).Conn ws listOne tsrc
      (false, 2 * p + 2 - i) (true, p + rest.tgtLen ws + (p - 1 - i)) := by
    refine Or.inr ⟨(false, 3 + (p - 1 - i)), (true, rest.tgtLen ws + (p - 1 - i)), ?_, ?_, ?_⟩
    · refine Or.inr ⟨(false, p - 1 - i), (true, p - 1 - i), ⟨rfl, by rw [hL]; omega⟩, ?_, ?_⟩
      · simp only [shiftPlace, hrest, ↓reduceIte, Bool.false_eq_true, Prod.mk.injEq, true_and]
        omega
      · simp only [shiftPlace, ↓reduceIte, Prod.mk.injEq, true_and]
        omega
    · simp only [shiftPlace, srcLen, hF, ↓reduceIte, Bool.false_eq_true, Prod.mk.injEq, true_and]
      omega
    · simp only [shiftPlace, tgtLen, hF, ↓reduceIte, Prod.mk.injEq, true_and]
      omega
  refine Relation.EqvGen.trans _ (compSecond (false, i)) _ (Relation.EqvGen.rel _ _
    (Or.inr ⟨(true, i), (false, i), e1, rfl, rfl⟩)) ?_
  refine Relation.EqvGen.trans _ (compSecond (false, 2 * p + 2 - i)) _ (Relation.EqvGen.rel _ _
    (Or.inl ⟨(true, i), (true, 2 * p + 2 - i), e2, rfl, rfl⟩)) ?_
  exact Relation.EqvGen.rel _ _ (Or.inr ⟨_, _, e3, rfl, rfl⟩)

/-- A strand of the map around which an enlarged strip coupon sits is a strand of the composite, shifted past the first
`Y` word. -/
theorem conn_stripRest {l s t yF yL : ℕ} {rest : Expr} {a b : ℕ}
    (h : rest.Conn ws listOne tsrc (true, a) (true, b)) :
    (Expr.comp (.coupon l s t) (.tensor (.identity yF) (.tensor rest (.identity yL)))).Conn ws listOne tsrc
      (true, a + (ws.word yF).length) (true, b + (ws.word yF).length) :=
  conn_comp_second (conn_tensor_second (g := .tensor rest (.identity yL)) (conn_tensor_first h))

end Expr

/-! ## The places of the ports -/

/-- **The places of the letters of a port** over a word function, in the order the node reads them. -/
def wordPlaces (word : ℕ → Word) (q : ℕ × Bool) : List (ℕ × ℕ) :=
  if q.2 then ((List.range (word q.1).length).map fun j => (q.1, j)).reverse
  else (List.range (word q.1).length).map fun j => (q.1, j)

/-- The port places are the word places of the port. -/
theorem portPlaces_eq_wordPlaces (p : MacroState) (q : ℕ × Bool) : portPlaces p q = wordPlaces (macroWord p.1) q :=
  rfl

/-- There is one word place per letter of the ribbon. -/
theorem length_wordPlaces (word : ℕ → Word) (q : ℕ × Bool) : (wordPlaces word q).length = (word q.1).length := by
  unfold wordPlaces
  split_ifs <;> simp

/-- The word place of an unflipped port at an index in range is that index. -/
theorem getElem?_wordPlaces_false (word : ℕ → Word) (e : ℕ) {k : ℕ} (hk : k < (word e).length) :
    (wordPlaces word (e, false))[k]? = some (e, k) := by
  simp [wordPlaces, hk]

/-- The word place of a flipped port at a mirrored index is that index. -/
theorem getElem?_wordPlaces_true (word : ℕ → Word) (e : ℕ) {k : ℕ} (hk : k < (word e).length) :
    (wordPlaces word (e, true))[(word e).length - 1 - k]? = some (e, k) := by
  rw [List.getElem?_eq_some_iff]
  refine ⟨by simp only [wordPlaces, ↓reduceIte, List.length_reverse, List.length_map, List.length_range]; omega, ?_⟩
  simp only [wordPlaces, ↓reduceIte, List.getElem_reverse, List.getElem_map, List.getElem_range, List.length_map,
    List.length_range, Prod.mk.injEq, true_and]
  omega

/-- An entry in the middle of a concatenation is the entry of the middle part. -/
theorem getElem?_append_middle {α : Type} (A P B : List α) {n j : ℕ} (hA : A.length = n) (hj : j < P.length) :
    (A ++ (P ++ B))[j + n]? = P[j]? := by
  subst hA
  rw [List.getElem?_append_right (by omega), Nat.add_sub_cancel, List.getElem?_append_left hj]

/-- The word places of ports have as many entries as their port words. -/
theorem length_flatMap_wordPlaces (word : ℕ → Word) (qs : List (ℕ × Bool)) :
    (qs.flatMap (wordPlaces word)).length = (qs.flatMap (portWord word)).length := by
  induction qs with
  | nil => rfl
  | cons q qs ih =>
      simp only [List.flatMap_cons, List.length_append, ih, length_wordPlaces, portWord]
      split_ifs <;> simp [WordNode.dualWord]

/-! ## The strands of the enlarged recipe at the strips -/

namespace TreeAddrs

variable (ta : TreeAddrs) (ea : EnlargedAddrs) (ws : WordProgram) (lab : IslandShape → ℕ) {A : ℕ}
  {listOne : ℕ → Bool} {tsrc : ℕ → ℕ → ℕ → ℕ → Option ℕ}

/-- **The strip coupons of the enlarged recipe carry the cups of their far words**: at every far word `Y`, the label of
the enlarged strip of `Y` is a table of list `1` whose sources pair the letter `i < |Y|` of its target with the letter
`2|Y| + 2 - i`. -/
def StripCups (lab : IslandShape → ℕ) (A : ℕ) (listOne : ℕ → Bool) (tsrc : ℕ → ℕ → ℕ → ℕ → Option ℕ) : Prop :=
  ∀ Y : Word, listOne (lab (.sl A Y)) = true ∧
    ∀ i < Y.length, tsrc (lab (.sl A Y)) 3 (2 * Y.length + 3) i = some (3 + (2 * Y.length + 2 - i))

/-- **The strands of an enlarged branch join the two `Y` ribbons of each strip at one place** (Lemmas 14.34 and 14.37):
for every strip of the chain and every place of its far word, the two letters at that place of the two contour ports
of the strip are places of the target of the branch on one strand. -/
theorem enlargedBranch_conn {word : ℕ → Word} {dec j input : ℕ} (cups : StripCups lab A listOne tsrc)
    (sf : ta.StrandFits ws A) (hleg : ws.word ea.leg = enlargedLegWord A) :
    ∀ (k : ℕ) (links : List StripLink), ta.ChainFits ws A word j k links input → ea.ChainFits ta ws A j k links →
      (∀ l ∈ links, word l.2.1 = word l.1) →
      ∀ l ∈ links, ∀ kk < (word l.1).length, ∃ j₁ j₂,
        ((graftPorts links input).flatMap (wordPlaces word))[j₁]? = some (l.1, kk) ∧
        ((graftPorts links input).flatMap (wordPlaces word))[j₂]? = some (l.2.1, kk) ∧
        (ta.enlargedBranch ea ws lab A dec j k links).Conn ws listOne tsrc (true, j₁) (true, j₂)
  | _, [], _, _, _, _, hl, _, _ => absurd hl List.not_mem_nil
  | k, l₀ :: rest, fits, efits, same, l, hl, kk, hkk => by
      have fits' := fits
      obtain ⟨-, -, hf, hlst, frest⟩ := fits'
      obtain ⟨hout, erest⟩ := efits
      have sameRest : ∀ l' ∈ rest, word l'.2.1 = word l'.1 := fun l' h => same l' (List.mem_cons_of_mem _ h)
      obtain ⟨-, hS, hG⟩ := typed_enlargedBranch ta ea ws lab (dec := dec) sf hleg (k + 1) rest frest erest sameRest
      set P := (graftPorts rest input).flatMap (wordPlaces word) with hP
      have hPlen : P.length = (ta.enlargedBranch ea ws lab A dec j (k + 1) rest).tgtLen ws := by
        rw [Expr.tgtLen_eq_length, hG, hP, length_flatMap_wordPlaces]
        rfl
      have hsrc : (ta.enlargedBranch ea ws lab A dec j (k + 1) rest).srcLen ws = 3 := by
        rw [Expr.srcLen_eq_length, hS]
        rfl
      obtain ⟨y₁, y₂, nx, fr⟩ := l₀
      have hy : word y₂ = word y₁ := same (y₁, y₂, nx, fr) List.mem_cons_self
      set p := (word y₁).length with hp
      have hpart : (stripPart word (y₁, y₂, nx, fr)).length = p := by
        unfold stripPart
        split_ifs <;> simp [WordNode.dualWord, hp]
      have hF : (ws.word (ta.yFirst j k)).length = p := by rw [hf, hpart]
      have hL : (ws.word (ta.yLast j k)).length = p := by rw [hlst]; simp [WordNode.dualWord, hpart]
      have hcup : Expr.StripCup ws listOne tsrc (lab (.sl A (ws.word (ta.yFirst j k)))) ea.leg (ea.stripOut j k) p := by
        refine ⟨(cups _).1, by rw [hleg]; rfl, ?_, ?_⟩
        · rw [hout, List.length_append, List.length_append, hF, hL]
          simp only [enlargedLegWord, List.length_cons, List.length_nil]
          omega
        · intro i hi
          have h := (cups (ws.word (ta.yFirst j k))).2 i (by rw [hF]; exact hi)
          rw [hF] at h
          exact h
      have hplaces : (graftPorts ((y₁, y₂, nx, fr) :: rest) input).flatMap (wordPlaces word) =
          if fr then wordPlaces word (y₁, false) ++ (P ++ wordPlaces word (y₂, true))
          else wordPlaces word (y₂, true) ++ (P ++ wordPlaces word (y₁, false)) := by
        cases fr <;> simp [graftPorts, hP, List.flatMap_append]
      have hlen1 : (wordPlaces word (y₁, false)).length = p := length_wordPlaces word _
      have hlen2 : (wordPlaces word (y₂, true)).length = p := by rw [length_wordPlaces, hy]
      rcases List.mem_cons.mp hl with rfl | hlr
      · -- the strip at the head of the chain
        have hkk' : kk < p := hkk
        have hy₂ : kk < (word y₂).length := by rw [hy]; exact hkk
        cases fr
        · -- read towards the root: the flagged port first
          refine ⟨p + P.length + kk, p - 1 - kk, ?_, ?_, ?_⟩
          · rw [hplaces]
            simp only [Bool.false_eq_true, ↓reduceIte]
            rw [List.getElem?_append_right (by rw [hlen2]; omega), hlen2,
              List.getElem?_append_right (by omega)]
            rw [show p + P.length + kk - p - P.length = kk by omega]
            exact getElem?_wordPlaces_false word y₁ hkk
          · rw [hplaces]
            simp only [Bool.false_eq_true, ↓reduceIte]
            rw [List.getElem?_append_left (by rw [hlen2]; omega)]
            have h := getElem?_wordPlaces_true word y₂ hy₂
            rw [hy] at h
            exact h
          · have h := Expr.conn_stripCoupon hcup hF hL hsrc (show p - 1 - kk < p by omega)
            rw [← hPlen, show p - 1 - (p - 1 - kk) = kk by omega] at h
            exact Relation.EqvGen.symm _ _ h
        · -- read from the root
          refine ⟨kk, p + P.length + (p - 1 - kk), ?_, ?_, ?_⟩
          · rw [hplaces]
            simp only [↓reduceIte]
            rw [List.getElem?_append_left (by rw [hlen1]; exact hkk')]
            exact getElem?_wordPlaces_false word y₁ hkk
          · rw [hplaces]
            simp only [↓reduceIte]
            rw [List.getElem?_append_right (by rw [hlen1]; omega), hlen1,
              List.getElem?_append_right (by omega)]
            rw [show p + P.length + (p - 1 - kk) - p - P.length = p - 1 - kk by omega]
            have h := getElem?_wordPlaces_true word y₂ hy₂
            rw [hy] at h
            exact h
          · have h := Expr.conn_stripCoupon hcup hF hL hsrc hkk'
            rw [← hPlen] at h
            exact h
      · -- a strip further down the chain
        obtain ⟨j₁, j₂, h₁, h₂, hc⟩ :=
          enlargedBranch_conn cups sf hleg (k + 1) rest frest erest sameRest l hlr kk hkk
        have hj₁ : j₁ < P.length := (List.getElem?_eq_some_iff.mp h₁).1
        have hj₂ : j₂ < P.length := (List.getElem?_eq_some_iff.mp h₂).1
        refine ⟨j₁ + p, j₂ + p, ?_, ?_, ?_⟩
        · rw [hplaces]
          cases fr
          · exact (getElem?_append_middle _ _ _ hlen2 hj₁).trans h₁
          · exact (getElem?_append_middle _ _ _ hlen1 hj₁).trans h₁
        · rw [hplaces]
          cases fr
          · exact (getElem?_append_middle _ _ _ hlen2 hj₂).trans h₂
          · exact (getElem?_append_middle _ _ _ hlen1 hj₂).trans h₂
        · have h := Expr.conn_stripRest (l := lab (.sl A (ws.word (ta.yFirst j k)))) (s := ea.leg)
            (t := ea.stripOut j k) (yL := ta.yLast j k) (yF := ta.yFirst j k) hc
          rw [hF] at h
          exact h

/-- **The strands of the enlarged COPY of the legs join the two `Y` ribbons of each strip at one place**, at the places
of the contour ports of the grafts (Lemmas 14.34 and 14.37). -/
theorem enlargedComb_conn {word : ℕ → Word} (cups : StripCups lab A listOne tsrc) (sf : ta.StrandFits ws A)
    (hleg : ws.word ea.leg = enlargedLegWord A) :
    ∀ (j : ℕ) (gs : List GraftedDecoder), ta.GraftsFit ws A word j gs → ea.GraftsFit ta ws A j gs →
      (∀ g ∈ gs, ∀ l ∈ g.links, word l.2.1 = word l.1) →
      ∀ g ∈ gs, ∀ l ∈ g.links, ∀ kk < (word l.1).length, ∃ j₁ j₂,
        ((gs.flatMap fun g => graftPorts g.links g.input).flatMap (wordPlaces word))[j₁]? = some (l.1, kk) ∧
        ((gs.flatMap fun g => graftPorts g.links g.input).flatMap (wordPlaces word))[j₂]? = some (l.2.1, kk) ∧
        (ta.enlargedComb ea ws lab A j gs).Conn ws listOne tsrc (true, j₁) (true, j₂)
  | _, [], _, _, _, _, hg, _, _, _, _ => absurd hg List.not_mem_nil
  | j, [g₀], fits, efits, same, g, hg, l, hl, kk, hkk => by
      obtain rfl := List.mem_singleton.mp hg
      obtain ⟨j₁, j₂, h₁, h₂, hc⟩ := enlargedBranch_conn ta ea ws lab (dec := g.decoder) cups sf hleg 0 g.links fits.1
        efits.1 (same g List.mem_cons_self) l hl kk hkk
      refine ⟨j₁, j₂, ?_, ?_, hc⟩
      · simpa using h₁
      · simpa using h₂
  | j, g₀ :: g₁ :: gs, fits, efits, same, g, hg, l, hl, kk, hkk => by
      have same₀ := same g₀ List.mem_cons_self
      obtain ⟨-, -, hG⟩ := typed_enlargedBranch ta ea ws lab (dec := g₀.decoder) (j := j) sf hleg 0 g₀.links fits.1
        efits.1 same₀
      set P₀ := (graftPorts g₀.links g₀.input).flatMap (wordPlaces word) with hP₀
      have hP₀len : P₀.length = (ta.enlargedBranch ea ws lab A g₀.decoder j 0 g₀.links).tgtLen ws := by
        rw [Expr.tgtLen_eq_length, hG, hP₀, length_flatMap_wordPlaces]
        rfl
      have hsplit : ((g₀ :: g₁ :: gs).flatMap fun g => graftPorts g.links g.input).flatMap (wordPlaces word) =
          P₀ ++ ((g₁ :: gs).flatMap fun g => graftPorts g.links g.input).flatMap (wordPlaces word) := by
        rw [List.flatMap_cons, List.flatMap_append]
      rcases List.mem_cons.mp hg with rfl | hgr
      · obtain ⟨j₁, j₂, h₁, h₂, hc⟩ := enlargedBranch_conn ta ea ws lab (dec := g.decoder) cups sf hleg 0 g.links
          fits.1 efits.1 same₀ l hl kk hkk
        refine ⟨j₁, j₂, ?_, ?_, Expr.conn_comp_second (Expr.conn_tensor_first hc)⟩
        · rw [hsplit, List.getElem?_append_left (List.getElem?_eq_some_iff.mp h₁).1]
          exact h₁
        · rw [hsplit, List.getElem?_append_left (List.getElem?_eq_some_iff.mp h₂).1]
          exact h₂
      · obtain ⟨j₁, j₂, h₁, h₂, hc⟩ := enlargedComb_conn cups sf hleg (j + 1) (g₁ :: gs) fits.2 efits.2
          (fun g' h => same g' (List.mem_cons_of_mem _ h)) g hgr l hl kk hkk
        refine ⟨j₁ + P₀.length, j₂ + P₀.length, ?_, ?_, ?_⟩
        · rw [hsplit, List.getElem?_append_right (by omega), show j₁ + P₀.length - P₀.length = j₁ by omega]
          exact h₁
        · rw [hsplit, List.getElem?_append_right (by omega), show j₂ + P₀.length - P₀.length = j₂ by omega]
          exact h₂
        · rw [hP₀len]
          exact Expr.conn_comp_second (Expr.conn_tensor_second hc)

/-- The flattened blocks of the contour ports of a chain have the lengths of their words. -/
theorem length_flatMap_graftPorts {β γ : Type} {word : ℕ → Word} (f : ℕ × Bool → List β) (g : ℕ × Bool → List γ)
    (links : List StripLink)
    (input : ℕ) (hf : ∀ q ∈ graftPorts links input, (f q).length = (word q.1).length)
    (hg : ∀ q ∈ graftPorts links input, (g q).length = (word q.1).length) :
    ((graftPorts links input).flatMap f).length = ((graftPorts links input).flatMap g).length := by
  simp only [List.length_flatMap]
  exact congrArg List.sum (List.map_congr_left fun q hq => (hf q hq).trans (hg q hq).symm)

/-- **Every place of the target of an enlarged branch lies on a strand with another place, or is a letter of the input
of its decoder** (Section 14): a place at a strip is joined to the mirror place at the other contour port of the
strip. -/
theorem enlargedBranch_starts {word : ℕ → Word} {dec j input : ℕ} (cups : StripCups lab A listOne tsrc)
    (sf : ta.StrandFits ws A) (hleg : ws.word ea.leg = enlargedLegWord A) :
    ∀ (k : ℕ) (links : List StripLink), ta.ChainFits ws A word j k links input → ea.ChainFits ta ws A j k links →
      (∀ l ∈ links, word l.2.1 = word l.1) →
      ∀ jj < ((graftPorts links input).flatMap (wordPlaces word)).length,
        (∃ j' < ((graftPorts links input).flatMap (wordPlaces word)).length, j' ≠ jj ∧
          (ta.enlargedBranch ea ws lab A dec j k links).Conn ws listOne tsrc (true, jj) (true, j')) ∨
        ∃ kk < (word input).length, ∀ {β : Type} (f : ℕ × Bool → List β),
          (∀ q ∈ graftPorts links input, (f q).length = (word q.1).length) →
            ((graftPorts links input).flatMap f)[jj]? = (f (input, false))[kk]?
  | _, [], _, _, _, jj, hjj => by
      refine Or.inr ⟨jj, ?_, fun f _ => ?_⟩
      · simpa [graftPorts, length_wordPlaces] using hjj
      · simp [graftPorts]
  | k, l₀ :: rest, fits, efits, same, jj, hjj => by
      have fits' := fits
      obtain ⟨-, -, hf, hlst, frest⟩ := fits'
      obtain ⟨hout, erest⟩ := efits
      have sameRest : ∀ l' ∈ rest, word l'.2.1 = word l'.1 := fun l' h => same l' (List.mem_cons_of_mem _ h)
      obtain ⟨-, hS, hG⟩ := typed_enlargedBranch ta ea ws lab (dec := dec) sf hleg (k + 1) rest frest erest sameRest
      set P := (graftPorts rest input).flatMap (wordPlaces word) with hP
      have hPlen : P.length = (ta.enlargedBranch ea ws lab A dec j (k + 1) rest).tgtLen ws := by
        rw [Expr.tgtLen_eq_length, hG, hP, length_flatMap_wordPlaces]
        rfl
      have hsrc : (ta.enlargedBranch ea ws lab A dec j (k + 1) rest).srcLen ws = 3 := by
        rw [Expr.srcLen_eq_length, hS]
        rfl
      obtain ⟨y₁, y₂, nx, fr⟩ := l₀
      have hy : word y₂ = word y₁ := same (y₁, y₂, nx, fr) List.mem_cons_self
      set p := (word y₁).length with hp
      have hpart : (stripPart word (y₁, y₂, nx, fr)).length = p := by
        unfold stripPart
        split_ifs <;> simp [WordNode.dualWord, hp]
      have hF : (ws.word (ta.yFirst j k)).length = p := by rw [hf, hpart]
      have hL : (ws.word (ta.yLast j k)).length = p := by rw [hlst]; simp [WordNode.dualWord, hpart]
      have hcup : Expr.StripCup ws listOne tsrc (lab (.sl A (ws.word (ta.yFirst j k)))) ea.leg (ea.stripOut j k) p := by
        refine ⟨(cups _).1, by rw [hleg]; rfl, ?_, ?_⟩
        · rw [hout, List.length_append, List.length_append, hF, hL]
          simp only [enlargedLegWord, List.length_cons, List.length_nil]
          omega
        · intro i hi
          have h := (cups (ws.word (ta.yFirst j k))).2 i (by rw [hF]; exact hi)
          rw [hF] at h
          exact h
      -- the blocks of any function of the ports with the lengths of their words
      have hblocks : ∀ {β : Type} (f : ℕ × Bool → List β),
          (graftPorts ((y₁, y₂, nx, fr) :: rest) input).flatMap f =
            (if fr then f (y₁, false) else f (y₂, true)) ++
              ((graftPorts rest input).flatMap f ++ (if fr then f (y₂, true) else f (y₁, false))) := by
        intro β f
        cases fr <;> simp [graftPorts, List.flatMap_append]
      have hA : (if fr then wordPlaces word (y₁, false) else wordPlaces word (y₂, true)).length = p := by
        split_ifs <;> simp [length_wordPlaces, hy, hp]
      have hB : (if fr then wordPlaces word (y₂, true) else wordPlaces word (y₁, false)).length = p := by
        split_ifs <;> simp [length_wordPlaces, hy, hp]
      have htot : ((graftPorts ((y₁, y₂, nx, fr) :: rest) input).flatMap (wordPlaces word)).length =
          p + (P.length + p) := by
        rw [hblocks, List.length_append, List.length_append, hA, hB]
      rw [htot] at hjj ⊢
      by_cases h₁ : jj < p
      · -- a place at the first contour port of the strip
        refine Or.inl ⟨p + P.length + (p - 1 - jj), by omega, by omega, ?_⟩
        have h := Expr.conn_stripCoupon hcup hF hL hsrc h₁
        rw [← hPlen] at h
        exact h
      · by_cases h₂ : jj < p + P.length
        · -- a place inside the rest of the chain
          rcases enlargedBranch_starts cups sf hleg (k + 1) rest frest erest sameRest (jj - p)
              (show jj - p < P.length by omega) with ⟨j', hj', hne, hc⟩ | ⟨kk, hkk, hidx⟩
          · have hj'' : j' < P.length := hj'
            refine Or.inl ⟨j' + p, by omega, by omega, ?_⟩
            have h := Expr.conn_stripRest (l := lab (.sl A (ws.word (ta.yFirst j k)))) (s := ea.leg)
              (t := ea.stripOut j k) (yL := ta.yLast j k) (yF := ta.yFirst j k) hc
            rw [hF, show jj - p + p = jj by omega] at h
            exact h
          · refine Or.inr ⟨kk, hkk, fun f hfl => ?_⟩
            have hfA : (if fr then f (y₁, false) else f (y₂, true)).length = p := by
              split_ifs with hfr
              · rw [hfl _ (by simp [graftPorts, hfr])]
              · rw [hfl _ (by simp [graftPorts, hfr]), hy]
            have hfrest : ∀ q ∈ graftPorts rest input, (f q).length = (word q.1).length := fun q hq =>
              hfl q (by cases fr <;> simp [graftPorts, hq])
            have hlenR : ((graftPorts rest input).flatMap f).length = P.length :=
              length_flatMap_graftPorts f (wordPlaces word) rest input hfrest fun q _ => length_wordPlaces word q
            rw [hblocks, List.getElem?_append_right (by omega), hfA, List.getElem?_append_left (by omega)]
            exact hidx f hfrest
        · -- a place at the last contour port of the strip
          refine Or.inl ⟨p - 1 - (jj - p - P.length), by omega, by omega, ?_⟩
          have h := Expr.conn_stripCoupon hcup hF hL hsrc (show p - 1 - (jj - p - P.length) < p by omega)
          rw [← hPlen, show p + P.length + (p - 1 - (p - 1 - (jj - p - P.length))) = jj by omega] at h
          exact Relation.EqvGen.symm _ _ h

/-- **Every place of the target of the enlarged COPY of the legs lies on a strand with another place, or is a letter of
the input of a decoder of a graft** (Section 14). -/
theorem enlargedComb_starts {word : ℕ → Word} (cups : StripCups lab A listOne tsrc) (sf : ta.StrandFits ws A)
    (hleg : ws.word ea.leg = enlargedLegWord A) :
    ∀ (j : ℕ) (gs : List GraftedDecoder), ta.GraftsFit ws A word j gs → ea.GraftsFit ta ws A j gs →
      (∀ g ∈ gs, ∀ l ∈ g.links, word l.2.1 = word l.1) →
      ∀ jj < ((gs.flatMap fun g => graftPorts g.links g.input).flatMap (wordPlaces word)).length,
        (∃ j' < ((gs.flatMap fun g => graftPorts g.links g.input).flatMap (wordPlaces word)).length, j' ≠ jj ∧
          (ta.enlargedComb ea ws lab A j gs).Conn ws listOne tsrc (true, jj) (true, j')) ∨
        ∃ g ∈ gs, ∃ kk < (word g.input).length, ∀ {β : Type} (f : ℕ × Bool → List β),
          (∀ q ∈ gs.flatMap (fun g => graftPorts g.links g.input), (f q).length = (word q.1).length) →
            ((gs.flatMap fun g => graftPorts g.links g.input).flatMap f)[jj]? = (f (g.input, false))[kk]?
  | _, [], _, _, _, jj, hjj => absurd hjj (by simp)
  | j, [g₀], fits, efits, same, jj, hjj => by
      have hjj' : jj < ((graftPorts g₀.links g₀.input).flatMap (wordPlaces word)).length := by simpa using hjj
      rcases enlargedBranch_starts ta ea ws lab (dec := g₀.decoder) cups sf hleg 0 g₀.links fits.1 efits.1
        (same g₀ List.mem_cons_self) jj hjj' with ⟨j', hj', hne, hc⟩ | ⟨kk, hkk, hidx⟩
      · exact Or.inl ⟨j', by simpa using hj', hne, hc⟩
      · refine Or.inr ⟨g₀, List.mem_singleton_self _, kk, hkk, fun f hfl => ?_⟩
        have h := hidx f fun q hq => hfl q (by simpa using hq)
        simpa using h
  | j, g₀ :: g₁ :: gs, fits, efits, same, jj, hjj => by
      have same₀ := same g₀ List.mem_cons_self
      obtain ⟨-, -, hG⟩ := typed_enlargedBranch ta ea ws lab (dec := g₀.decoder) (j := j) sf hleg 0 g₀.links fits.1
        efits.1 same₀
      set P₀ := (graftPorts g₀.links g₀.input).flatMap (wordPlaces word) with hP₀
      have hP₀len : P₀.length = (ta.enlargedBranch ea ws lab A g₀.decoder j 0 g₀.links).tgtLen ws := by
        rw [Expr.tgtLen_eq_length, hG, hP₀, length_flatMap_wordPlaces]
        rfl
      have hsplit : ∀ {β : Type} (f : ℕ × Bool → List β),
          ((g₀ :: g₁ :: gs).flatMap fun g => graftPorts g.links g.input).flatMap f =
            (graftPorts g₀.links g₀.input).flatMap f ++
              ((g₁ :: gs).flatMap fun g => graftPorts g.links g.input).flatMap f := by
        intro β f
        rw [List.flatMap_cons, List.flatMap_append]
      have htot : (((g₀ :: g₁ :: gs).flatMap fun g => graftPorts g.links g.input).flatMap (wordPlaces word)).length =
          P₀.length + (((g₁ :: gs).flatMap fun g => graftPorts g.links g.input).flatMap (wordPlaces word)).length := by
        rw [hsplit, List.length_append]
      have hP₀' : P₀.length = ((graftPorts g₀.links g₀.input).flatMap (wordPlaces word)).length := rfl
      by_cases h₁ : jj < P₀.length
      · rcases enlargedBranch_starts ta ea ws lab (dec := g₀.decoder) cups sf hleg 0 g₀.links fits.1 efits.1 same₀ jj
          h₁ with ⟨j', hj', hne, hc⟩ | ⟨kk, hkk, hidx⟩
        · exact Or.inl ⟨j', by omega, hne, Expr.conn_comp_second (Expr.conn_tensor_first hc)⟩
        · refine Or.inr ⟨g₀, List.mem_cons_self, kk, hkk, fun f hfl => ?_⟩
          have hf₀ : ∀ q ∈ graftPorts g₀.links g₀.input, (f q).length = (word q.1).length := fun q hq =>
            hfl q (by rw [List.flatMap_cons]; exact List.mem_append_left _ hq)
          have hlen₀ : ((graftPorts g₀.links g₀.input).flatMap f).length = P₀.length :=
            length_flatMap_graftPorts f (wordPlaces word) g₀.links g₀.input hf₀ fun q _ => length_wordPlaces word q
          rw [hsplit, List.getElem?_append_left (by omega)]
          exact hidx f hf₀
      · rcases enlargedComb_starts cups sf hleg (j + 1) (g₁ :: gs) fits.2 efits.2
          (fun g' h => same g' (List.mem_cons_of_mem _ h)) (jj - P₀.length) (by omega) with
          ⟨j', hj', hne, hc⟩ | ⟨g, hg, kk, hkk, hidx⟩
        · refine Or.inl ⟨j' + P₀.length, by omega, by omega, ?_⟩
          have h := Expr.conn_comp_second (f := .coupon (lab (.dp A)) ea.leg ea.leg2)
            (Expr.conn_tensor_second (f := ta.enlargedBranch ea ws lab A g₀.decoder j 0 g₀.links) hc)
          rw [← hP₀len, show jj - P₀.length + P₀.length = jj by omega] at h
          exact h
        · refine Or.inr ⟨g, List.mem_cons_of_mem _ hg, kk, hkk, fun f hfl => ?_⟩
          have hf₀ : ∀ q ∈ graftPorts g₀.links g₀.input, (f q).length = (word q.1).length := fun q hq =>
            hfl q (by rw [List.flatMap_cons]; exact List.mem_append_left _ hq)
          have hfr : ∀ q ∈ (g₁ :: gs).flatMap (fun g => graftPorts g.links g.input),
              (f q).length = (word q.1).length := fun q hq =>
            hfl q (by rw [List.flatMap_cons]; exact List.mem_append_right _ hq)
          have hlen₀ : ((graftPorts g₀.links g₀.input).flatMap f).length = P₀.length :=
            length_flatMap_graftPorts f (wordPlaces word) g₀.links g₀.input hf₀ fun q _ => length_wordPlaces word q
          rw [hsplit, List.getElem?_append_right (by omega), hlen₀]
          exact hidx f hfr

end TreeAddrs

/-! ## The owner -/

section Owner

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K) (lab : IslandShape → ℕ)
  {listOne : ℕ → Bool} {tsrc : ℕ → ℕ → ℕ → ℕ → Option ℕ}

/-- **The owner of a root tree joins the two `Y` ribbons of each strip at one place** (Lemmas 14.34 and 14.37): the
recipe of the owner, at the places of its contour ports. -/
theorem RootTree.owner_conn {t : RootTree} {m : Macro} (wf : m.WellFormed) (good : t.Good T (macroWord m))
    (sub : (t.nodes T).Subperm m.2.2) {ℓ : ℕ} (hℓ : ℓ ∈ t.legs) (N chartL ω : ℕ)
    (cups : TreeAddrs.StripCups lab (T.L.strand t.shore) listOne tsrc) :
    ∀ recipe, (t.owner T lab m N chartL ω ℓ).1 = .inr recipe →
      ∀ g ∈ t.grafts, ∀ l ∈ g.links, ∀ kk < (macroWord m l.1).length, ∃ j₁ j₂,
        (t.ports.flatMap (wordPlaces (macroWord m)))[j₁]? = some (l.1, kk) ∧
        (t.ports.flatMap (wordPlaces (macroWord m)))[j₂]? = some (l.2.1, kk) ∧
        recipe.Conn (m.1 ++ islandProgramE m.address m.1.length N ℓ t) listOne tsrc (true, j₁) (true, j₂) := by
  intro recipe hr g hg l hl kk hkk
  rw [RootTree.owner_fst, Sum.inr.injEq] at hr
  subst hr
  obtain ⟨-, sf, -, fits, ef⟩ := t.ownerFits T m wf good sub hℓ N
  have same : ∀ g ∈ t.grafts, ∀ l ∈ g.links, macroWord m l.2.1 = macroWord m l.1 :=
    fun g hg l hl => ((good.chains g hg).2 l hl).1
  obtain ⟨j₁, j₂, h₁, h₂, hc⟩ := TreeAddrs.enlargedComb_conn _ _ _ lab cups sf ef.leg 0 t.grafts fits ef.grafts same
    g hg l hl kk hkk
  exact ⟨j₁, j₂, h₁, h₂, Expr.conn_comp_second (Expr.conn_comp_second (Expr.conn_comp_second hc))⟩

/-- **Every place of the contour of the owner of a root tree lies on a strand of its recipe with another place, or is a
letter of the input of a decoder of a graft** (Lemmas 14.34 and 14.37). -/
theorem RootTree.owner_starts {t : RootTree} {m : Macro} (wf : m.WellFormed) (good : t.Good T (macroWord m))
    (sub : (t.nodes T).Subperm m.2.2) {ℓ : ℕ} (hℓ : ℓ ∈ t.legs) (N chartL ω : ℕ)
    (cups : TreeAddrs.StripCups lab (T.L.strand t.shore) listOne tsrc) :
    ∀ recipe, (t.owner T lab m N chartL ω ℓ).1 = .inr recipe →
      ∀ jj < (t.ports.flatMap (wordPlaces (macroWord m))).length,
        (∃ j' < (t.ports.flatMap (wordPlaces (macroWord m))).length, j' ≠ jj ∧
          recipe.Conn (m.1 ++ islandProgramE m.address m.1.length N ℓ t) listOne tsrc (true, jj) (true, j')) ∨
        ∃ g ∈ t.grafts, ∃ kk < (macroWord m g.input).length, ∀ {β : Type} (f : ℕ × Bool → List β),
          (∀ q ∈ t.ports, (f q).length = (macroWord m q.1).length) →
            (t.ports.flatMap f)[jj]? = (f (g.input, false))[kk]? := by
  intro recipe hr jj hjj
  rw [RootTree.owner_fst, Sum.inr.injEq] at hr
  subst hr
  obtain ⟨-, sf, -, fits, ef⟩ := t.ownerFits T m wf good sub hℓ N
  have same : ∀ g ∈ t.grafts, ∀ l ∈ g.links, macroWord m l.2.1 = macroWord m l.1 :=
    fun g hg l hl => ((good.chains g hg).2 l hl).1
  rcases TreeAddrs.enlargedComb_starts _ _ _ lab cups sf ef.leg 0 t.grafts fits ef.grafts same jj hjj with
    ⟨j', hj', hne, hc⟩ | ⟨g, hg, kk, hkk, hidx⟩
  · exact Or.inl ⟨j', hj', hne, Expr.conn_comp_second (Expr.conn_comp_second (Expr.conn_comp_second hc))⟩
  · exact Or.inr ⟨g, hg, kk, hkk, fun f hfl => hidx f hfl⟩

end Owner

end SymPlGH.Record.Direct
