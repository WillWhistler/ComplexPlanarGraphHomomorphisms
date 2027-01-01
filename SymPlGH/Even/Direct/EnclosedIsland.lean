module

public import SymPlGH.Even.Direct.EnclosedWriters
public import SymPlGH.Even.Direct.RetireOwnerTyped

/-!
# The enclosed strands of the owner of a retired root tree

Lemmas 14.22 and 14.37 (Lemma 14.37: the enlarged recipe of an island owner) and Lemma 14.23
(Lemma 14.23: the strands are paths and circles).

A middle word read by identities around a recipe has its closed classes on the source of the recipe
(`Expr.closedMiddle_idSandwich_le`), and none when, moreover, the second arm continues the letters of the target of
the recipe (`Expr.closedMiddle_idSandwichLeft_eq_zero`). In the enlarged recipe of an island owner every composite is
of one of these kinds or has a bounded middle word: the decoder step closes at most the two letters of the cap of the
dual strand (`TreeAddrs.enclosedCount_decoderStep_le`), the leaf continues the input word of the decoder
(`TreeAddrs.enclosedCount_enlargedLeaf_le`), a strip passes its far word and its dual by identities and closes at most
the three letters of the enlarged leg, and the unit, the splits and the closure close at most the letters of their
targets. So the owner of a retired root tree encloses at most six strands per constructor of its recipe
(`ReplayTable.nodeEnclosedCount_owner_le`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner

namespace Expr

variable (ws : WordProgram) (listOne : ℕ → Bool) (tsrc : ℕ → ℕ → ℕ → ℕ → Option ℕ)

/-- **The closed classes of a middle word read by identities around a recipe lie on the source of the recipe**: off
it, the identities reach the target. -/
theorem closedMiddle_idSandwich_le {a b n₁ n₂ : ℕ} {f J : SymPlGH.Record.Direct.Expr}
    (ha : (ws.word a).length = n₁) (hb : (ws.word b).length = n₂) (hf : tgtLen ws f = n₁ + srcLen ws J + n₂) :
    closedMiddle ws listOne tsrc f (.tensor (.identity a) (.tensor J (.identity b))) ≤ srcLen ws J := by
  have h := closedMiddle_le ws listOne tsrc (f := f) (g := .tensor (.identity a) (.tensor J (.identity b)))
    (List.range' n₁ (srcLen ws J)) fun k hk hkS => by
      rw [hf] at hk
      refine ⟨k, Relation.EqvGen.refl _, Or.inr ?_⟩
      by_cases hk' : k < n₁
      · exact ⟨k, Or.inl (conn_identity ws listOne tsrc (by omega))⟩
      · have hk'' : n₁ + srcLen ws J ≤ k := by
          by_contra hc
          exact hkS (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
        refine ⟨k - (n₁ + srcLen ws J) + tgtLen ws J + n₁, Or.inr ⟨(false, k - (n₁ + srcLen ws J) + srcLen ws J),
          (true, k - (n₁ + srcLen ws J) + tgtLen ws J), Or.inr ⟨(false, k - (n₁ + srcLen ws J)),
            (true, k - (n₁ + srcLen ws J)), conn_identity ws listOne tsrc (by omega), rfl, rfl⟩, ?_, ?_⟩⟩
        · rw [shiftPlace_false]
          simp only [srcLen, ha]
          congr 1
          omega
        · rw [shiftPlace_true]
          simp only [tgtLen, ha]
  simpa using h

/-- **A middle word read by identities around a recipe whose target the second arm continues has no closed class**:
the identities reach the source, and the letters of the target of the recipe reach the target through the second
arm. -/
theorem closedMiddle_idSandwichLeft_eq_zero {a b n₁ n₂ : ℕ} {J g : SymPlGH.Record.Direct.Expr}
    (ha : (ws.word a).length = n₁) (hb : (ws.word b).length = n₂)
    (hc : ∀ i < tgtLen ws J, ∃ j, Conn ws listOne tsrc g (false, n₁ + i) (true, j)) :
    closedMiddle ws listOne tsrc (.tensor (.identity a) (.tensor J (.identity b))) g = 0 := by
  have htL : tgtLen ws (.tensor (.identity a) (.tensor J (.identity b))) = n₁ + (tgtLen ws J + n₂) := by
    simp only [tgtLen, ha, hb]
  refine Nat.eq_zero_of_le_zero (closedMiddle_le ws listOne tsrc [] fun k hk _ => ?_)
  rw [htL] at hk
  refine ⟨k, Relation.EqvGen.refl _, ?_⟩
  by_cases h₁ : k < n₁
  · exact Or.inl ⟨k, Or.inl ⟨rfl, by omega⟩⟩
  by_cases h₂ : k < n₁ + tgtLen ws J
  · obtain ⟨j, hj⟩ := hc (k - n₁) (by omega)
    exact Or.inr ⟨j, by rwa [show n₁ + (k - n₁) = k by omega] at hj⟩
  · refine Or.inl ⟨k - (n₁ + tgtLen ws J) + srcLen ws J + n₁, Or.inr ⟨(true, k - (n₁ + tgtLen ws J) + tgtLen ws J),
      (false, k - (n₁ + tgtLen ws J) + srcLen ws J), Or.inr ⟨(true, k - (n₁ + tgtLen ws J)),
        (false, k - (n₁ + tgtLen ws J)), ⟨rfl, by omega⟩, rfl, rfl⟩, ?_, ?_⟩⟩
    · rw [shiftPlace_true]
      simp only [tgtLen, ha]
      congr 1
      omega
    · rw [shiftPlace_false]
      simp only [srcLen, ha]

end Expr

/-! ## The enlarged recipe of an island owner -/

namespace TreeAddrs

variable (ta : TreeAddrs) (ea : EnlargedAddrs) (ws : WordProgram) (lab : IslandShape → ℕ) {A : ℕ}
  (listOne : ℕ → Bool) (tsrc : ℕ → ℕ → ℕ → ℕ → Option ℕ)

/-- **The decoder step encloses at most two strands** (Lemma 14.37): the input word of the decoder reaches the target
through an identity, so only the two letters of the cap of the dual strand can close a class of its middle word. -/
theorem enclosedCount_decoderStep_le {word : ℕ → Word} {dec j k input : ℕ} (sf : ta.StrandFits ws A)
    (fits : ta.ChainFits ws A word j k [] input) (hw : (ta.decoderStep dec j).Within ws.length) :
    Expr.enclosedCount ws listOne tsrc (ta.decoderStep dec j) ≤ 2 := by
  have hT := typed_decoderStep ta ws (dec := dec) sf fits
  obtain ⟨fd, fi⟩ := fits
  unfold decoderStep at hT hw ⊢
  have h := Expr.enclosedCount_comp_le ws listOne tsrc hw hT
  rw [Expr.enclosedCount_eq_zero_of_flat ws listOne tsrc (r := .tensor (.coupon dec ta.empty (ta.decWord j))
      (.identity ta.dualStrand)) ⟨trivial, trivial⟩,
    Expr.enclosedCount_eq_zero_of_flat ws listOne tsrc (r := .tensor (.identity (ta.input j))
      (.tensor (.cap ta.dualStrand) (.identity ta.empty))) ⟨trivial, trivial, trivial⟩] at h
  have hm := Expr.closedMiddle_idSandwich_le ws listOne tsrc (a := ta.input j) (b := ta.empty)
    (f := .tensor (.coupon dec ta.empty (ta.decWord j)) (.identity ta.dualStrand)) (J := .cap ta.dualStrand)
    (n₁ := (ws.word (ta.input j)).length) (n₂ := 0) rfl (by rw [sf.empty]; rfl) (by
      simp only [Expr.tgtLen, Expr.srcLen, sf.dualStrand, fd, fi, List.length_append, List.length_cons,
        List.length_nil])
  simp only [Expr.srcLen, sf.dualStrand, List.length_cons, List.length_nil] at hm
  omega

/-- **The enlarged leaf encloses at most the strands of its decoder step** (Lemma 14.37): the leaf coupon continues
the input word of the decoder, and the two rails pass by identities. -/
theorem enclosedCount_enlargedLeaf_le {word : ℕ → Word} {dec j k input : ℕ} (sf : ta.StrandFits ws A)
    (hleg : ws.word ea.leg = enlargedLegWord A) (fits : ta.ChainFits ws A word j k [] input)
    (efits : ea.ChainFits ta ws A j k []) (hdl : listOne (lab (.dl A (ws.word (ta.input j)))) = true)
    (htab : ∀ (Z : Word) (i : ℕ), tsrc (lab (.dl A Z)) (Z.length + 2) Z.length i = some (i + 1))
    (hw : (ta.enlargedLeaf ea ws lab A dec j).Within ws.length) :
    Expr.enclosedCount ws listOne tsrc (ta.enlargedLeaf ea ws lab A dec j) ≤ 2 := by
  obtain ⟨hT, -, -⟩ := typed_enlargedBranch ta ea ws lab (dec := dec) (j := j) (word := word) (input := input) sf hleg
    k [] fits efits (by simp)
  have hT' : (ta.enlargedLeaf ea ws lab A dec j).Typed ws := hT
  have hds := enclosedCount_decoderStep_le ta ws listOne tsrc (dec := dec) sf fits hw.1.2.1
  have hZ : Expr.tgtLen ws (ta.decoderStep dec j) = (ws.word (ta.input j)).length := by
    simp [decoderStep, Expr.tgtLen, sf.empty]
  have hleaf : (ws.word (ea.leafIn j)).length = (ws.word (ta.input j)).length + 2 := by
    have e : ws.word (ea.leafIn j) = [(A, true)] ++ (ws.word (ta.input j) ++ [(A, false)]) := efits
    rw [e]
    simp only [List.length_append, List.length_cons, List.length_nil]
    omega
  unfold enlargedLeaf at hT' hw ⊢
  have h := Expr.enclosedCount_comp_le ws listOne tsrc hw hT'
  have hF := Expr.enclosedCount_tensor_le ws listOne tsrc hw.1
  have hF₂ := Expr.enclosedCount_tensor_le ws listOne tsrc hw.1.2
  have hm := Expr.closedMiddle_idSandwichLeft_eq_zero ws listOne tsrc (a := ta.dualStrand) (b := ta.strand)
    (J := ta.decoderStep dec j)
    (g := .coupon (lab (.dl A (ws.word (ta.input j)))) (ea.leafIn j) (ta.input j)) (n₁ := 1) (n₂ := 1)
    (by rw [sf.dualStrand]; rfl) (by rw [sf.strand]; rfl) fun i hi => by
      rw [hZ] at hi
      refine ⟨i, Expr.conn_symm ws listOne tsrc _ (Expr.conn_coupon_input ws listOne tsrc hdl hi ?_ (by omega))⟩
      rw [hleaf, show 1 + i = i + 1 by omega]
      exact htab _ i
  simp only [Expr.enclosedCount_identity, Expr.enclosedCount_coupon] at h hF hF₂
  omega

/-- **An enlarged branch encloses at most six strands per constructor** (Lemma 14.37): each strip passes its far
word and its dual by identities and closes at most the three letters of the enlarged leg, and the leaf at most two. -/
theorem enclosedCount_enlargedBranch_le {word : ℕ → Word} {dec j input : ℕ} (sf : ta.StrandFits ws A)
    (hleg : ws.word ea.leg = enlargedLegWord A) (hdl : listOne (lab (.dl A (ws.word (ta.input j)))) = true)
    (htab : ∀ (Z : Word) (i : ℕ), tsrc (lab (.dl A Z)) (Z.length + 2) Z.length i = some (i + 1)) :
    ∀ (k : ℕ) (links : List StripLink), ta.ChainFits ws A word j k links input → ea.ChainFits ta ws A j k links →
      (∀ l ∈ links, word l.2.1 = word l.1) → (ta.enlargedBranch ea ws lab A dec j k links).Within ws.length →
      Expr.enclosedCount ws listOne tsrc (ta.enlargedBranch ea ws lab A dec j k links) ≤
        6 * (ta.enlargedBranch ea ws lab A dec j k links).nodeCount
  | k, [], fits, efits, _, hw => by
      have h := enclosedCount_enlargedLeaf_le ta ea ws lab listOne tsrc (dec := dec) sf hleg fits efits hdl htab hw
      have hn : 1 ≤ (ta.enlargedBranch ea ws lab A dec j k []).nodeCount := by
        simp only [enlargedBranch, enlargedLeaf, Expr.nodeCount]
        omega
      show Expr.enclosedCount ws listOne tsrc (ta.enlargedLeaf ea ws lab A dec j) ≤ _
      omega
  | k, l :: rest, fits, efits, same, hw => by
      have fits₀ := fits
      have efits₀ := efits
      obtain ⟨-, -, -, -, frest⟩ := fits
      obtain ⟨-, erest⟩ := efits
      have same' : ∀ l' ∈ rest, word l'.2.1 = word l'.1 := fun l' hl' => same l' (List.mem_cons_of_mem _ hl')
      have ih := enclosedCount_enlargedBranch_le sf hleg hdl htab (k + 1) rest frest erest same' hw.2.2.1
      obtain ⟨hT, -, -⟩ := typed_enlargedBranch ta ea ws lab (dec := dec) (j := j) sf hleg k (l :: rest) fits₀
        efits₀ same
      obtain ⟨-, hS, -⟩ := typed_enlargedBranch ta ea ws lab (dec := dec) (j := j) sf hleg (k + 1) rest frest erest
        same'
      unfold enlargedBranch at hT hw ⊢
      have h := Expr.enclosedCount_comp_le ws listOne tsrc hw hT
      have ht := Expr.enclosedCount_tensor_le ws listOne tsrc hw.2
      have ht₂ := Expr.enclosedCount_tensor_le ws listOne tsrc hw.2.2
      have hm := Expr.closedMiddle_idSandwich_le ws listOne tsrc (a := ta.yFirst j k) (b := ta.yLast j k)
        (f := .coupon (lab (.sl A (ws.word (ta.yFirst j k)))) ea.leg (ea.stripOut j k))
        (J := ta.enlargedBranch ea ws lab A dec j (k + 1) rest) rfl rfl (by
          have e := congrArg List.length hT.2.2
          simp only [Expr.tgt, Expr.src, List.length_append] at e
          rw [Expr.srcLen_eq_length]
          simp only [Expr.tgtLen]
          omega)
      have hsrc : Expr.srcLen ws (ta.enlargedBranch ea ws lab A dec j (k + 1) rest) = 3 := by
        rw [Expr.srcLen_eq_length, hS]
        rfl
      simp only [Expr.enclosedCount_identity, Expr.enclosedCount_coupon] at h ht ht₂
      simp only [Expr.nodeCount]
      omega

/-- **The enlarged COPY of the legs encloses at most six strands per constructor** (Lemma 14.37): a split closes at
most the six letters of its two enlarged legs. -/
theorem enclosedCount_enlargedComb_le {word : ℕ → Word} (sf : ta.StrandFits ws A)
    (hleg : ws.word ea.leg = enlargedLegWord A) (hleg2 : ws.word ea.leg2 = enlargedLegWord A ++ enlargedLegWord A)
    (hdl : ∀ Z, listOne (lab (.dl A Z)) = true)
    (htab : ∀ (Z : Word) (i : ℕ), tsrc (lab (.dl A Z)) (Z.length + 2) Z.length i = some (i + 1)) :
    ∀ (j : ℕ) (gs : List GraftedDecoder), ta.GraftsFit ws A word j gs → ea.GraftsFit ta ws A j gs →
      (∀ g ∈ gs, ∀ l ∈ g.links, word l.2.1 = word l.1) → (ta.enlargedComb ea ws lab A j gs).Within ws.length →
      Expr.enclosedCount ws listOne tsrc (ta.enlargedComb ea ws lab A j gs) ≤
        6 * (ta.enlargedComb ea ws lab A j gs).nodeCount
  | _, [], _, _, _, _ => by simp [enlargedComb]
  | j, [g], fits, efits, same, hw =>
      enclosedCount_enlargedBranch_le ta ea ws lab listOne tsrc (dec := g.decoder) sf hleg (hdl _) htab 0 g.links
        fits.1 efits.1 (same g List.mem_cons_self) hw
  | j, g :: g' :: gs, fits, efits, same, hw => by
      have hb := enclosedCount_enlargedBranch_le ta ea ws lab listOne tsrc (dec := g.decoder) sf hleg (hdl _) htab
        0 g.links fits.1 efits.1 (same g List.mem_cons_self) hw.2.1
      have hc := enclosedCount_enlargedComb_le sf hleg hleg2 hdl htab (j + 1) (g' :: gs) fits.2 efits.2
        (fun g₁ hg₁ => same g₁ (List.mem_cons_of_mem _ hg₁)) hw.2.2
      obtain ⟨hT, -, -⟩ := typed_enlargedComb ta ea ws lab sf hleg hleg2 j (g :: g' :: gs) (by simp) fits efits same
      unfold enlargedComb at hT hw ⊢
      have h := Expr.enclosedCount_comp_le ws listOne tsrc hw hT
      have ht := Expr.enclosedCount_tensor_le ws listOne tsrc hw.2
      have hm := Expr.closedMiddle_le_tgtLen ws listOne tsrc (.coupon (lab (.dp A)) ea.leg ea.leg2)
        (.tensor (ta.enlargedBranch ea ws lab A g.decoder j 0 g.links) (ta.enlargedComb ea ws lab A (j + 1) (g' :: gs)))
      simp only [Expr.tgtLen, hleg2, enlargedLegWord, List.length_append, List.length_cons, List.length_nil] at hm
      simp only [Expr.enclosedCount_coupon] at h
      simp only [Expr.nodeCount]
      omega

/-- **The enlarged recipe of an island owner encloses at most six strands per constructor** (Lemma 14.37): the
closure and the unit close at most the letters of their targets. -/
theorem enclosedCount_islandJE_le {word : ℕ → Word} {gs : List GraftedDecoder} (ad : IslandAddrs) {N : ℕ}
    (chartL : ℕ) (hin : ws.word ad.input = [(N, true)]) (sf : ta.StrandFits ws A) (ef : ea.Fits ta ws A gs)
    (fits : ta.GraftsFit ws A word 0 gs) (same : ∀ g ∈ gs, ∀ l ∈ g.links, word l.2.1 = word l.1) (hgs : gs ≠ [])
    (hdl : ∀ Z, listOne (lab (.dl A Z)) = true)
    (htab : ∀ (Z : Word) (i : ℕ), tsrc (lab (.dl A Z)) (Z.length + 2) Z.length i = some (i + 1))
    (hw : (islandJE ta ea ws lab A ad N chartL gs).Within ws.length) :
    Expr.enclosedCount ws listOne tsrc (islandJE ta ea ws lab A ad N chartL gs) ≤
      6 * (islandJE ta ea ws lab A ad N chartL gs).nodeCount := by
  obtain ⟨hT, -, -⟩ := typed_islandJE ta ea ws lab ad chartL hin sf ef fits same hgs
  unfold islandJE enlargedTree at hT hw ⊢
  have hc := enclosedCount_enlargedComb_le ta ea ws lab listOne tsrc sf ef.leg ef.leg2 hdl htab 0 gs fits ef.grafts
    same hw.2.2
  have h₁ := Expr.enclosedCount_comp_le ws listOne tsrc hw hT
  have h₂ := Expr.enclosedCount_comp_le ws listOne tsrc hw.2 hT.2.1
  have m₁ := Expr.closedMiddle_le_tgtLen ws listOne tsrc (.coupon (lab (.cl A N chartL)) ad.input ea.root)
    (.comp (.coupon (lab (.cu A)) ea.root ea.leg) (ta.enlargedComb ea ws lab A 0 gs))
  have m₂ := Expr.closedMiddle_le_tgtLen ws listOne tsrc (.coupon (lab (.cu A)) ea.root ea.leg)
    (ta.enlargedComb ea ws lab A 0 gs)
  simp only [Expr.tgtLen, ef.root, ef.leg, enlargedLegWord, List.length_cons, List.length_nil] at m₁ m₂
  simp only [Expr.enclosedCount_coupon] at h₁ h₂
  simp only [Expr.nodeCount]
  omega

end TreeAddrs

/-! ## The owner of a retired root tree and the retirement -/

section Vacua

variable {ws : WordProgram}

/-- The island vacua of a typed vacuum are typed. -/
theorem typed_islandVacua (b : Bool) (e : ℕ) {vac : SymPlGH.Record.Direct.Expr} (h : vac.Typed ws) :
    (islandVacua b e vac).Typed ws := by
  cases b
  · exact ⟨trivial, h⟩
  · exact ⟨h, trivial⟩

/-- The island vacua of a flat vacuum are flat. -/
theorem flat_islandVacua (b : Bool) (e : ℕ) {vac : SymPlGH.Record.Direct.Expr} (h : Expr.Flat vac) :
    Expr.Flat (islandVacua b e vac) := by
  cases b
  · exact ⟨trivial, h⟩
  · exact ⟨h, trivial⟩

/-- The island vacua have the target of the vacuum when `e` has the empty word. -/
theorem tgt_islandVacua_of_empty (b : Bool) {e : ℕ} (vac : SymPlGH.Record.Direct.Expr) (he : ws.word e = []) :
    (islandVacua b e vac).tgt ws = vac.tgt ws := by
  cases b <;> simp [islandVacua, Expr.tgt, he]

/-- The island vacua add two constructors. -/
theorem nodeCount_islandVacua (b : Bool) (e : ℕ) (vac : SymPlGH.Record.Direct.Expr) :
    (islandVacua b e vac).nodeCount = vac.nodeCount + 2 := by
  cases b
  · show 1 + vac.nodeCount + 1 = vac.nodeCount + 2
    omega
  · show vac.nodeCount + 1 + 1 = vac.nodeCount + 2
    omega

end Vacua

/-- Erasing a node without recipes keeps the recipe count. -/
theorem sum_recipeCount_erase (vs : List MacroVertex) {v : MacroVertex} (hv : v.recipeCount = 0) :
    ((vs.erase v).map MacroVertex.recipeCount).sum = (vs.map MacroVertex.recipeCount).sum := by
  by_cases hm : v ∈ vs
  · have h := ((List.perm_cons_erase hm).map MacroVertex.recipeCount).sum_eq
    rw [h, List.map_cons, List.sum_cons, hv, Nat.zero_add]
  · rw [List.erase_of_not_mem hm]

namespace ReplayTable

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K) (lab : IslandShape → ℕ)
  (listOne : ℕ → Bool) (tsrc : ℕ → ℕ → ℕ → ℕ → Option ℕ)

/-- **The owner of a retired root tree encloses at most six strands per constructor of its recipe**
(Lemmas 14.22 and 14.37): the vacuum closes at most its one letter, the enlarged recipe at most six per constructor. -/
theorem nodeEnclosedCount_owner_le (m : Macro) (wf : m.WellFormed) (t : RootTree) (good : t.Good T (macroWord m))
    (sub : (t.nodes T).Subperm m.2.2) {ℓ : ℕ} (hℓ : ℓ ∈ t.legs) (N chartL ω : ℕ)
    (hdl : ∀ Z, listOne (lab (.dl (T.L.strand t.shore) Z)) = true)
    (htab : ∀ (Z : Word) (i : ℕ), tsrc (lab (.dl (T.L.strand t.shore) Z)) (Z.length + 2) Z.length i = some (i + 1)) :
    nodeEnclosedCount listOne tsrc (m.1 ++ islandProgramE m.address m.1.length N ℓ t) (t.owner T lab m N chartL ω ℓ) ≤
      6 * (t.owner T lab m N chartL ω ℓ).recipeCount := by
  obtain ⟨af, sf, -, fits, ef⟩ := t.ownerFits T m wf good sub hℓ N
  have same : ∀ g ∈ t.grafts, ∀ l ∈ g.links, macroWord m l.2.1 = macroWord m l.1 :=
    fun g hg l hl => ((good.chains g hg).2 l hl).1
  have hw := RootTree.owner_within T lab m N chartL ω ℓ t _ (RootTree.owner_fst T lab m N chartL ω ℓ t)
  have hJ : Expr.enclosedCount (m.1 ++ islandProgramE m.address m.1.length N ℓ t) listOne tsrc
      (t.ownerMap T lab m N chartL ℓ) ≤ 6 * (t.ownerMap T lab m N chartL ℓ).nodeCount :=
    TreeAddrs.enclosedCount_islandJE_le _ _ _ lab listOne tsrc (islandAddrs m.address m.1.length ℓ t) chartL af.input
      sf ef fits same good.nonempty hdl htab hw.2
  obtain ⟨hTJ, hSJ, -⟩ := typed_islandJE (lab := lab) _ _ _ (islandAddrs m.address m.1.length ℓ t) chartL af.input
    sf ef fits same good.nonempty
  have hin : (m.1 ++ islandProgramE m.address m.1.length N ℓ t).word (m.1.length + 1) = [(N, true)] := af.input
  have hem : (m.1 ++ islandProgramE m.address m.1.length N ℓ t).word (islandAt m.address m.1.length ℓ t 0) = [] :=
    af.empty
  have hVt := tgt_islandVacua_of_empty t.shore
    (.coupon ω (islandAt m.address m.1.length ℓ t 0) (m.1.length + 1)) hem
  have hT : (Expr.comp (islandVacua t.shore (islandAt m.address m.1.length ℓ t 0)
      (.coupon ω (islandAt m.address m.1.length ℓ t 0) (m.1.length + 1))) (t.ownerMap T lab m N chartL ℓ)).Typed
      (m.1 ++ islandProgramE m.address m.1.length N ℓ t) := by
    refine ⟨typed_islandVacua t.shore _ trivial, hTJ, ?_⟩
    rw [hVt]
    exact hin.trans hSJ.symm
  have h := Expr.enclosedCount_comp_le _ listOne tsrc hw hT
  rw [Expr.enclosedCount_eq_zero_of_flat _ listOne tsrc (flat_islandVacua t.shore _
    (vac := .coupon ω (islandAt m.address m.1.length ℓ t 0) (m.1.length + 1)) trivial)] at h
  have hm := Expr.closedMiddle_le_tgtLen (m.1 ++ islandProgramE m.address m.1.length N ℓ t) listOne tsrc
    (islandVacua t.shore (islandAt m.address m.1.length ℓ t 0)
      (.coupon ω (islandAt m.address m.1.length ℓ t 0) (m.1.length + 1))) (t.ownerMap T lab m N chartL ℓ)
  rw [Expr.tgtLen_eq_length, hVt] at hm
  simp only [Expr.tgt, hin, List.length_cons, List.length_nil] at hm
  unfold nodeEnclosedCount MacroVertex.recipeCount
  rw [RootTree.owner_fst]
  simp only [Expr.nodeCount, nodeCount_islandVacua]
  omega

/-- **The retirement of a root tree adds at most six enclosed strands per constructor of the new owner** (Lemma 14.22):
the nodes of the tree are coupons, and the owner encloses at most six strands per constructor. -/
theorem nodeEnclosedSum_retireState_le (s : MacroState) (wf : s.1.WellFormed) (t : RootTree)
    (good : t.Good T (macroWord s.1)) (sub : (t.nodes T).Subperm s.1.2.2) {ℓ : ℕ} (hℓ : ℓ ∈ t.legs) (N chartL ω : ℕ)
    (hdl : ∀ Z, listOne (lab (.dl (T.L.strand t.shore) Z)) = true)
    (htab : ∀ (Z : Word) (i : ℕ), tsrc (lab (.dl (T.L.strand t.shore) Z)) (Z.length + 2) Z.length i = some (i + 1)) :
    nodeEnclosedSum listOne tsrc (T.retireState lab s t N chartL ω ℓ).1.1 (T.retireState lab s t N chartL ω ℓ).1.2.2 +
        6 * (s.1.2.2.map MacroVertex.recipeCount).sum ≤
      nodeEnclosedSum listOne tsrc s.1.1 s.1.2.2 +
        6 * ((T.retireState lab s t N chartL ω ℓ).1.2.2.map MacroVertex.recipeCount).sum := by
  have hnodes : (T.retireState lab s t N chartL ω ℓ).1.2.2 = eraseAll s.1.2.2 (t.nodes T) ++
      [t.owner T lab s.1 N chartL ω ℓ] := rfl
  have hwords : (T.retireState lab s t N chartL ω ℓ).1.1 = s.1.1 ++ islandProgramE s.1.address s.1.1.length N ℓ t :=
    rfl
  have hcoup : ∀ v ∈ t.nodes T, ∃ l, v.1 = .inl l := by
    intro v hv
    simp only [RootTree.nodes, List.mem_cons, List.mem_flatMap] at hv
    rcases hv with rfl | ⟨g, -, hv⟩
    · exact ⟨_, rfl⟩
    · simp only [GraftedDecoder.nodes, List.mem_append, List.mem_singleton] at hv
      rcases hv with hv | rfl
      · suffices ∀ (prev : ℕ) (links : List StripLink), ∀ v ∈ linkNodes (T.strip g.shore) prev links, ∃ l, v.1 = .inl l
          from this _ _ v hv
        intro prev links
        induction links generalizing prev with
        | nil => intro v hv; exact absurd hv List.not_mem_nil
        | cons l rest ih =>
            intro v hv
            obtain ⟨y₁, y₂, next, fromRoot⟩ := l
            simp only [linkNodes, List.mem_cons] at hv
            rcases hv with rfl | hv
            · split_ifs <;> exact ⟨_, rfl⟩
            · exact ih next v hv
      · exact ⟨_, rfl⟩
  have hR0 : nodeEnclosedSum listOne tsrc s.1.1 (t.nodes T) = 0 := nodeEnclosedSum_coupons listOne tsrc _ hcoup
  have hN0 : ((t.nodes T).map MacroVertex.recipeCount).sum = 0 := List.sum_eq_zero fun n hn => by
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hn
    obtain ⟨l, hl⟩ := hcoup v hv
    simp [MacroVertex.recipeCount, hl]
  have herase := sum_eraseAll_of_subperm sub (nodeEnclosedCount listOne tsrc s.1.1)
  have herase' := sum_eraseAll_of_subperm sub MacroVertex.recipeCount
  have hown := T.nodeEnclosedCount_owner_le lab listOne tsrc s.1 wf t good sub hℓ N chartL ω hdl htab
  rw [hnodes, hwords, nodeEnclosedSum_append_nodes, nodeEnclosedSum_singleton,
    nodeEnclosedSum_append listOne tsrc _ (vs := eraseAll s.1.2.2 (t.nodes T))
      fun v hv => wf.recipes v ((eraseAll_sublist' _ _).subset hv),
    List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]
  unfold nodeEnclosedSum at hR0 ⊢
  omega

/-- **Deleting a bare COPY node keeps the enclosed strands and the constructors of the owners.** -/
theorem nodeEnclosedSum_deleteBareState (s : MacroState) :
    nodeEnclosedSum listOne tsrc (T.deleteBareState s).1.1 (T.deleteBareState s).1.2.2 =
        nodeEnclosedSum listOne tsrc s.1.1 s.1.2.2 ∧
      ((T.deleteBareState s).1.2.2.map MacroVertex.recipeCount).sum = (s.1.2.2.map MacroVertex.recipeCount).sum :=
  ⟨nodeEnclosedSum_erase listOne tsrc s.1.1 s.1.2.2 (nodeEnclosedCount_inl listOne tsrc s.1.1 rfl),
    sum_recipeCount_erase s.1.2.2 rfl⟩

variable [DecidableEq K]

/-- **The retirement adds at most six enclosed strands per new constructor of the owners** (Lemmas 14.22 and 14.37):
each step deletes a bare COPY node or retires a root tree, when the leaves of the island owners continue the input
words of their decoders. -/
theorem nodeEnclosedSum_retireAll_le {X : T.FoldedExtraction} (ι : K →+* ℂ) (hι : ∀ a, ι (star a) = star (ι a))
    (I : ∀ b, T.IslandCompletion X b) (cand : ∀ b, T.IslandCandidates X b (I b)) (cubes : T.OldWordCubes)
    (apart : ∀ l ∈ T.decoders true, l ∉ T.decoders false) {entrance : MacroState} {M : LiveMap} (col : M.Coloured)
    (hdl : ∀ b Z, listOne (T.islandLabel (.dl (T.L.strand b) Z)) = true)
    (htab : ∀ b (Z : Word) (i : ℕ),
      tsrc (T.islandLabel (.dl (T.L.strand b) Z)) (Z.length + 2) Z.length i = some (i + 1))
    {s : MacroState} (h : StateWithDetached T entrance M s) :
    nodeEnclosedSum listOne tsrc (T.retireAll X I s).1.1 (T.retireAll X I s).1.2.2 +
        6 * (s.1.2.2.map MacroVertex.recipeCount).sum ≤
      nodeEnclosedSum listOne tsrc s.1.1 s.1.2.2 +
        6 * ((T.retireAll X I s).1.2.2.map MacroVertex.recipeCount).sum := by
  obtain ⟨hostIn, legs, detached, physical, old, shape⟩ := h
  refine T.retireRun_induction ι hι I cand cubes apart col
    (fun a b => nodeEnclosedSum listOne tsrc b.1.1 b.1.2.2 + 6 * (a.1.2.2.map MacroVertex.recipeCount).sum ≤
      nodeEnclosedSum listOne tsrc a.1.1 a.1.2.2 + 6 * (b.1.2.2.map MacroVertex.recipeCount).sum)
    (fun _ => le_refl _) (fun _ _ _ h₁ h₂ => by omega) ?_ ?_ s.1.2.2.length detached s physical old
    shape.detached_length_le shape
  · intro a _ _ _ _ _
    obtain ⟨e₁, e₂⟩ := T.nodeEnclosedSum_deleteBareState listOne tsrc a
    omega
  · intro a _ _ _ t ω ℓ shape' _ hℓ good sub _
    exact T.nodeEnclosedSum_retireState_le T.islandLabel listOne tsrc a shape'.wellFormed t good sub hℓ _ _ ω
      (hdl t.shore) (htab t.shore)

end ReplayTable

end SymPlGH.Record.Direct
