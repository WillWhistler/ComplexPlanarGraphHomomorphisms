module

public import SymPlGH.Even.Direct.StrandRanges
public import SymPlGH.Even.Direct.RecipeRanges
public import SymPlGH.Even.Direct.RetireOwner

/-!
# The island state is placed on the ranges

Section 14 (the strip of a strand on an old word), Lemma 14.22
(the island state of a detached tree), Theorem 14.1. In the
coordinates of the table with the strands (`RailCoords`), the strip of a strand on a word of old letters is placed
on the ranges (`stripRange`): it is the passage of the strand through the word with its input bent and its last
letter rotated to the front, the two strand letters of the strip carrying the same physical data in both
orientations.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.TwoSorted SymPlGH.TwoSorted.MarkedRectangularOperator
open scoped BigOperators

variable {q : ℕ} {P : Presentation q q} {R : ResiduePalette P} {K' : Type} [Field K'] [StarRing K']
  {ι : P.field.K →+* K'}

variable (R ι) in
/-- **The coordinates of the table with the strands** (Theorem 14.1): on the letters `letters` (the old letters of
the island and the two strands), the physical words carry their current words, the range projections are placed,
the coordinates are orthonormal, and the crossing of each strand with each old letter is placed on the ranges. -/
structure RailCoords (T : ReplayTable K') (fine : ℕ → List Bool) (embed : ℕ → ℕ → List (Fin q ⊕ Fin q) → K')
    (current : ℕ → List R.PortCurrent) (letters : List ℕ) : Prop where
  empty : ∃ G : MarkedRectangularOperator R (Fin.elim0 : Fin 0 → Bool) (Fin.elim0 : Fin 0 → Bool)
    (Fin.elim0 : Fin 0 → R.PortCurrent) (Fin.elim0 : Fin 0 → R.PortCurrent), G.table Fin.elim0 Fin.elim0 ≠ 0
  currentLength : ∀ n ∈ letters, (tableRailCurrent R T.L current n).length = (tableRailFine T.L fine n).length
  projection : ∀ n ∈ letters, LetterProjection ι (tableRailFine T.L fine) (tableRailEmbed T.L embed)
    (tableRailCurrent R T.L current) T.alphabet.dim n
  iso : ∀ n ∈ letters, ∀ a b, a < T.alphabet.dim n → b < T.alphabet.dim n →
    ∑ c : Fin (tableRailFine T.L fine n).length → (Fin q ⊕ Fin q),
      star (tableRailEmbed T.L embed n a (List.ofFn c)) * tableRailEmbed T.L embed n b (List.ofFn c) =
        if a = b then 1 else 0
  strand : ∀ s, T.L.strand s ∈ letters
  strandsApart : T.L.strandL ≠ T.L.strandR
  cross : ∀ (s : Bool) (a : Letter), a.1 ∈ letters → a.1 ∈ T.oldLetters →
    RangeMap R ι (tableRailFine T.L fine) (tableRailEmbed T.L embed) (tableRailCurrent R T.L current) T.alphabet.dim
      [(T.L.strand s, false), a] [a, (T.L.strand s, false)] (crossMatrix T s a)

variable {T : ReplayTable K'} {fine : ℕ → List Bool} {embed : ℕ → ℕ → List (Fin q ⊕ Fin q) → K'}
  {current : ℕ → List R.PortCurrent} {letters : List ℕ}

/-- The two orientations of a strand letter carry the same physical data. -/
theorem strand_samePhysical (hLR : T.L.strandL ≠ T.L.strandR) (s : Bool) :
    SamePhysical R (tableRailFine T.L fine) (tableRailEmbed T.L embed) (tableRailCurrent R T.L current)
      (T.L.strand s, true) (T.L.strand s, false) := by
  refine ⟨rfl, ?_, ?_, fun j c => ?_⟩
  · simp [orFine, tableRailFine_strand T.L fine hLR]
  · simp [orCurrent, tableRailCurrent_strand T.L current]
  · have key : ∀ w : List (Fin q ⊕ Fin q), tableRailEmbed T.L embed (T.L.strand s) j w =
        if ∃ h : j < q, w = [strandColour s ⟨j, h⟩] then 1 else 0 := fun w => by
      cases s <;> simp [tableRailEmbed, PhysicalLabels.strand, hLR.symm]
    simp only [orEmbed, ite_true, Bool.false_eq_true, ite_false, key]
    by_cases h : ∃ h : j < q, c = [strandColour s ⟨j, h⟩]
    · obtain ⟨hj, rfl⟩ := h
      simp [hj]
    · have h' : ¬ ∃ h : j < q, c.reverse = [strandColour s ⟨j, h⟩] := by
        rintro ⟨hj, e⟩
        exact h ⟨hj, by simpa using congrArg List.reverse e⟩
      simp only [h, h', ite_false, star_zero]

/-- The word of the strip of the strand `A_s` on `Y`: `[A_s] Y [A_s^v] Y^v`. -/
def stripWordOf (T : ReplayTable K') (s : Bool) (Y : Word) : Word :=
  [(T.L.strand s, false)] ++ (Y ++ ([(T.L.strand s, true)] ++ WordNode.dualWord Y))

/-- **The strip of a strand on a word of old letters is placed on the ranges** (Section 14): the passage
of the strand through the word, its input bent, its last letter rotated to the front. -/
theorem stripRange (hc : RailCoords R ι T fine embed current letters) (s : Bool) (Y : Word)
    (hY : ∀ a ∈ Y, a.1 ∈ letters ∧ a.1 ∈ T.oldLetters) :
    RangeMap R ι (tableRailFine T.L fine) (tableRailEmbed T.L embed) (tableRailCurrent R T.L current) T.alphabet.dim
      [] (stripWordOf T s Y) (T.alphabet.coupon (T.strip s) [] (stripWordOf T s Y)) := by
  have lY : ∀ a ∈ Y, a.1 ∈ letters := fun a ha => (hY a ha).1
  have lYd : ∀ a ∈ WordNode.dualWord Y, a.1 ∈ letters := fun a ha => by
    obtain ⟨b, hb, e⟩ := mem_dualWord_fst ha
    exact e ▸ lY b hb
  have hA := hc.strand s
  have P := passRange s hA hc.empty hc.currentLength hc.projection hc.iso (hc.cross s) Y hY
  have hU : ∀ a ∈ (T.L.strand s, false) :: Y, a.1 ∈ letters := fun a ha => by
    rcases List.mem_cons.mp ha with rfl | h
    exacts [hA, lY a h]
  have hV : ∀ a ∈ Y ++ [(T.L.strand s, false)], a.1 ∈ letters := fun a ha => by
    rcases List.mem_append.mp ha with h | h
    · exact lY a h
    · rw [List.mem_singleton.mp h]; exact hA
  have B := RangeMap.bendInput hc.currentLength hU hV P
  rw [dualWord_cons] at B
  simp only [Bool.not_false] at B
  rw [show Y ++ [(T.L.strand s, false)] ++ (WordNode.dualWord Y ++ [(T.L.strand s, true)]) =
    (Y ++ [(T.L.strand s, false)] ++ WordNode.dualWord Y) ++ [(T.L.strand s, true)] by simp] at B
  have lW : ∀ a ∈ Y ++ [(T.L.strand s, false)] ++ WordNode.dualWord Y, a.1 ∈ letters := fun a ha => by
    rcases List.mem_append.mp ha with h | h
    exacts [hV a h, lYd a h]
  have Rt := RangeMap.rotate hc.empty hc.currentLength hc.projection hc.iso lW hA B
  have same : List.Forall₂ (SamePhysical R (tableRailFine T.L fine) (tableRailEmbed T.L embed)
      (tableRailCurrent R T.L current)) ((T.L.strand s, true) :: (Y ++ [(T.L.strand s, false)] ++ WordNode.dualWord Y))
      (stripWordOf T s Y) := by
    have flip := strand_samePhysical (fine := fine) (embed := embed) (current := current) hc.strandsApart s
    have flip' : SamePhysical R (tableRailFine T.L fine) (tableRailEmbed T.L embed) (tableRailCurrent R T.L current)
        (T.L.strand s, false) (T.L.strand s, true) :=
      ⟨flip.1.symm, flip.2.1.symm, flip.2.2.1.symm, fun j c => (flip.2.2.2 j c).symm⟩
    have refl : ∀ W : Word, List.Forall₂ (SamePhysical R (tableRailFine T.L fine) (tableRailEmbed T.L embed)
        (tableRailCurrent R T.L current)) W W := fun W => List.forall₂_same.mpr fun a _ => SamePhysical.refl a
    simp only [stripWordOf, List.singleton_append, List.append_assoc]
    exact List.Forall₂.cons flip (List.rel_append (refl Y) (List.Forall₂.cons flip' (refl _)))
  refine (RangeMap.congr_same List.Forall₂.nil same Rt).congr_valid fun o i vo vi => ?_
  have vo' : Valid T.alphabet.dim ((T.L.strand s, false) :: (Y ++ ((T.L.strand s, true) :: WordNode.dualWord Y))) o :=
    by simpa [stripWordOf] using vo
  obtain ⟨i0, rest, rfl, vrest'⟩ : ∃ i0 rest, o = i0 :: rest ∧
      Valid T.alphabet.dim (Y ++ ([(T.L.strand s, true)] ++ WordNode.dualWord Y)) rest := by
    rcases vo' with _ | ⟨_, h⟩
    exact ⟨_, _, rfl, h⟩
  obtain ⟨y, r2, rfl, vy, vr2⟩ : ∃ y r2, rest = y ++ r2 ∧ Valid T.alphabet.dim Y y ∧
      Valid T.alphabet.dim ([(T.L.strand s, true)] ++ WordNode.dualWord Y) r2 :=
    ⟨rest.take Y.length, rest.drop Y.length, (List.take_append_drop _ _).symm, vrest'.take_append, vrest'.drop_append⟩
  obtain ⟨j, yr, rfl, vyr⟩ : ∃ j yr, r2 = j :: yr ∧ Valid T.alphabet.dim (WordNode.dualWord Y) yr := by
    rcases vr2 with _ | ⟨_, h⟩
    exact ⟨_, _, rfl, h⟩
  have ly : y.length = Y.length := vy.length_eq.symm
  have lyr : yr.reverse.length = Y.length := by
    rw [List.length_reverse, ← vyr.length_eq]; simp [WordNode.dualWord]
  simp only [List.tail_cons, List.headD_cons, List.length_append, List.length_singleton]
  have tk : (y ++ j :: yr ++ [i0]).take (Y.length + 1) = y ++ [j] := by
    rw [← ly, List.append_assoc, List.take_append, List.take_of_length_le (by omega), Nat.add_sub_cancel_left]; rfl
  have dr : (y ++ j :: yr ++ [i0]).drop (Y.length + 1) = yr ++ [i0] := by
    rw [← ly, List.append_assoc, List.drop_append, List.drop_of_length_le (by omega), Nat.add_sub_cancel_left]; rfl
  rw [tk, dr, T.alphabet_coupon_strip]
  have ostrip : i0 :: (y ++ j :: yr) = [i0] ++ (y ++ ([j] ++ yr.reverse.reverse)) := by simp
  rw [ostrip, stripWordOf, stripEntry_eq' T.q (T.pass s) _ _ Y i0 j y yr.reverse ly lyr]
  simp only [wordPassMatrix, List.reverse_append, List.reverse_singleton, List.singleton_append, List.headD_cons,
    List.tail_cons]
  rw [← ly]
  simp

section Typed

variable (ta : TreeAddrs) (ws : WordProgram)

/-- **The branch of a graft is typed** (Section 14): its compositions join equal words. -/
theorem TreeAddrs.branch_typed {A : ℕ} (stripL dec j input : ℕ) (word : ℕ → Word) (sf : ta.StrandFits ws A) :
    ∀ (k : ℕ) (links : List StripLink), ta.ChainFits ws A word j k links input →
      (ta.branch stripL dec j k links).Typed ws
  | _, [], fits => by
      obtain ⟨hd, hi⟩ := fits
      simp [TreeAddrs.branch, TreeAddrs.decoderStep, Expr.Typed, Expr.src, Expr.tgt, hd, hi, sf.dualStrand, sf.empty,
        WordNode.dualWord]
  | k, l :: rest, fits => by
      obtain ⟨hw, hr, hf, hl, frest⟩ := fits
      refine ⟨?_, ⟨trivial, TreeAddrs.branch_typed stripL dec j input word sf (k+1) rest frest, trivial⟩, ?_⟩
      · simp [TreeAddrs.stripStep, Expr.Typed, Expr.src, Expr.tgt, hw, hr, sf.dualStrand, sf.strand, sf.empty,
          WordNode.dualWord]
      · simp [TreeAddrs.stripStep, Expr.src, Expr.tgt, hr, hf, hl, sf.empty,
          ta.branch_src ws stripL dec j sf (k+1) rest]

/-- The branches of fitting grafts are typed. -/
theorem TreeAddrs.branches_typed {A : ℕ} (stripL : ℕ) (word : ℕ → Word) (sf : ta.StrandFits ws A) :
    ∀ (j : ℕ) (gs : List GraftedDecoder), ta.GraftsFit ws A word j gs → (ta.branches stripL j gs).Typed ws
  | _, [], _ => trivial
  | j, g :: gs, fits => ⟨ta.branch_typed ws stripL g.decoder j g.input word sf 0 g.links fits.1,
      TreeAddrs.branches_typed stripL word sf (j+1) gs fits.2⟩

/-- **The recipe of the island state is typed** (Section 14). -/
theorem TreeAddrs.treeExpr_typed {A : ℕ} (copyL stripL : ℕ) (word : ℕ → Word) (sf : ta.StrandFits ws A)
    (gs : List GraftedDecoder) (hlegs : ws.word ta.legs = List.replicate gs.length (A, true))
    (fits : ta.GraftsFit ws A word 0 gs) : (ta.treeExpr copyL stripL gs).Typed ws :=
  ⟨trivial, ta.branches_typed ws stripL word sf 0 gs fits, by
    simp [Expr.tgt, hlegs, ta.branches_src ws stripL sf 0 gs]⟩

end Typed

section Coupons

variable (ta : TreeAddrs) (ws : WordProgram)

/-- The coupons of a branch satisfy `p` when its decoder does. -/
theorem TreeAddrs.branch_coupons {A : ℕ} {p : ℕ → Word → Word → Prop} (stripL dec j input : ℕ) (word : ℕ → Word)
    (sf : ta.StrandFits ws A) (hdec : p dec [] (word input ++ [(A, false)])) :
    ∀ (k : ℕ) (links : List StripLink), ta.ChainFits ws A word j k links input →
      (∀ l ∈ links, p stripL [] ([(A, false)] ++ (TreeAddrs.stripPart word l ++
        ([(A, true)] ++ WordNode.dualWord (TreeAddrs.stripPart word l))))) →
      (ta.branch stripL dec j k links).CouponsAll ws p
  | _, [], fits, _ => by
      obtain ⟨hd, -⟩ := fits
      exact ⟨⟨by show p dec (ws.word ta.empty) (ws.word (ta.decWord j)); rw [sf.empty, hd]; exact hdec, trivial⟩, trivial, trivial, trivial⟩
  | k, l :: rest, fits, hs => by
      obtain ⟨hw, -, -, -, frest⟩ := fits
      exact ⟨⟨⟨trivial, by show p stripL (ws.word ta.empty) (ws.word (ta.stripWord j k)); rw [sf.empty, hw]; exact hs l List.mem_cons_self⟩, trivial, trivial, trivial⟩,
        trivial, TreeAddrs.branch_coupons stripL dec j input word sf hdec (k+1) rest frest
          (fun l' hl' => hs l' (List.mem_cons_of_mem _ hl')), trivial⟩

/-- The coupons of the branches satisfy `p` when their decoders do. -/
theorem TreeAddrs.branches_coupons {A : ℕ} {p : ℕ → Word → Word → Prop} (stripL : ℕ) (word : ℕ → Word)
    (sf : ta.StrandFits ws A) :
    ∀ (j : ℕ) (gs : List GraftedDecoder), ta.GraftsFit ws A word j gs →
      (∀ g ∈ gs, p g.decoder [] (word g.input ++ [(A, false)])) →
      (∀ g ∈ gs, ∀ l ∈ g.links, p stripL [] ([(A, false)] ++ (TreeAddrs.stripPart word l ++
        ([(A, true)] ++ WordNode.dualWord (TreeAddrs.stripPart word l))))) →
      (ta.branches stripL j gs).CouponsAll ws p
  | _, [], _, _, _ => trivial
  | j, g :: gs, fits, hd, hs =>
      ⟨ta.branch_coupons ws stripL g.decoder j g.input word sf (hd g List.mem_cons_self) 0 g.links fits.1
          (hs g List.mem_cons_self),
        TreeAddrs.branches_coupons stripL word sf (j+1) gs fits.2 (fun g' hg' => hd g' (List.mem_cons_of_mem _ hg'))
          (fun g' hg' => hs g' (List.mem_cons_of_mem _ hg'))⟩

end Coupons

/-- A recipe whose words are all on the letters `letters` is on these letters. -/
theorem Expr.onRangeLetters_of_addresses {ws : WordProgram} {letters : List ℕ} :
    ∀ e : Expr, (∀ w ∈ e.addresses, ∀ a ∈ ws.word w, a.1 ∈ letters) → e.OnRangeLetters ws letters
  | .coupon _ s t, h => ⟨h s (by simp [Expr.addresses]), h t (by simp [Expr.addresses])⟩
  | .identity w, h => h w (by simp [Expr.addresses])
  | .cup w, h => h w (by simp [Expr.addresses])
  | .cap w, h => h w (by simp [Expr.addresses])
  | .comp f g, h => ⟨Expr.onRangeLetters_of_addresses f fun w hw => h w (by simp [Expr.addresses, hw]),
      Expr.onRangeLetters_of_addresses g fun w hw => h w (by simp [Expr.addresses, hw])⟩
  | .tensor f g, h => ⟨Expr.onRangeLetters_of_addresses f fun w hw => h w (by simp [Expr.addresses, hw]),
      Expr.onRangeLetters_of_addresses g fun w hw => h w (by simp [Expr.addresses, hw])⟩

/-- **An actual coupon is placed on the ranges** (Theorem 14.1): a coupon that is a nonzero multiple
of the compression of
an actual placed gadget at its type is placed on the ranges at that type. -/
theorem ReplayTable.ActualAt.rangeMap (hc : RailCoords R ι T fine embed current letters) {l : ℕ} {U V : Word}
    (h : T.ActualAt R ι fine embed current l (U, V)) (hU : ∀ a ∈ U, a.1 ∈ letters) (hV : ∀ a ∈ V, a.1 ∈ letters) :
    RangeMap R ι (tableRailFine T.L fine) (tableRailEmbed T.L embed) (tableRailCurrent R T.L current) T.alphabet.dim
      U V (T.alphabet.coupon l U V) := by
  obtain ⟨G, c, hc₀, hG⟩ := h
  exact ((RangeMap.ofCompress G (RangeMap.projector hc.empty hc.currentLength hc.projection U hU)
    (RangeMap.projector hc.empty hc.currentLength hc.projection V hV)).smul hc₀).congr_valid
      fun o i vo vi => (hG o i vo vi).symm

/-- **The island state of a root tree is placed on the ranges** (Lemma 14.22): in the coordinates of the
table with the strands, when COPY of the strand and the decoders of the grafts are placed on the ranges, the state of
a well placed root tree is a state of its contour word placed on the ranges. -/
theorem RootTree.stateRange (hc : RailCoords R ι T fine embed current letters) (hold : ∀ x ∈ T.oldLetters, x ∈ letters)
    {word : ℕ → Word} {t : RootTree} (good : t.Good T word)
    (hcopy : ∀ n, RangeMap R ι (tableRailFine T.L fine) (tableRailEmbed T.L embed) (tableRailCurrent R T.L current)
      T.alphabet.dim [] (List.replicate n (T.L.strand t.shore, true))
      (T.alphabet.coupon T.L.copy [] (List.replicate n (T.L.strand t.shore, true))))
    (hdec : ∀ g ∈ t.grafts, RangeMap R ι (tableRailFine T.L fine) (tableRailEmbed T.L embed)
      (tableRailCurrent R T.L current) T.alphabet.dim [] (word g.input ++ [(T.L.strand t.shore, false)])
      (T.alphabet.coupon g.decoder [] (word g.input ++ [(T.L.strand t.shore, false)]))) :
    RangeMap R ι (tableRailFine T.L fine) (tableRailEmbed T.L embed) (tableRailCurrent R T.L current) T.alphabet.dim
      [] (t.portWord word) (fun o _ => t.state T word o) := by
  set A := T.L.strand t.shore with hA
  obtain ⟨g₀, gs₀, hg⟩ : ∃ g₀ gs₀, t.grafts = g₀ :: gs₀ := by
    cases h : t.grafts with
    | nil => exact absurd h good.nonempty
    | cons g gs => exact ⟨g, gs, rfl⟩
  have hg₀ : g₀ ∈ t.grafts := by rw [hg]; exact List.mem_cons_self
  set ℓ := g₀.root with hℓdef
  have hℓ : word ℓ = [(A, false)] := by
    rw [good.legWord T hg₀ (e := g₀.root) (by cases g₀.links <;> simp [linkLegs])]
  -- a word program spelling the ribbons of the tree
  set E : List ℕ := (islandLists ℓ t).flatMap fun ξ => ξ.map Prod.fst with hE
  set ws₀ : WordProgram := spellAll 0 (E.map word) with hws₀
  set addr : ℕ → ℕ := fun e => spellAddr 0 (E.map word) (E.idxOf e) with haddr
  have goodW : ∀ ξ ∈ islandLists ℓ t, ∀ e ∈ ξ.map Prod.fst, addr e < ws₀.length ∧ ws₀.word (addr e) = word e := by
    intro ξ hξ e he
    have heE : e ∈ E := List.mem_flatMap.mpr ⟨ξ, hξ, he⟩
    have hk : E.idxOf e < (E.map word).length := by rw [List.length_map]; exact List.idxOf_lt_length_of_mem heE
    have lt := spellAddr_lt [] (E.map word) (E.idxOf e) hk
    have rd := word_spellAll [] (E.map word) (E.idxOf e) hk
    simp only [List.nil_append, List.length_nil] at lt rd
    refine ⟨lt, ?_⟩
    rw [rd, List.getElem_map, List.getElem_idxOf]
  set ws : WordProgram := ws₀ ++ islandProgram addr ws₀.length 0 ℓ t with hws
  set ta := treeAddrs addr ws₀.length ℓ t with hta
  have sf : ta.StrandFits ws A := treeAddrs_strandFits ws₀ word addr 0 ℓ t goodW A hℓ
  have legs : ∀ e ∈ t.legs, word e = [(A, false)] := by
    intro e he
    rw [← good.roots] at he
    obtain ⟨g, hg', rfl⟩ := List.mem_map.mp he
    exact good.legWord T hg' (by cases g.links <;> simp [linkLegs])
  have len : t.legs.length = t.grafts.length := by rw [← good.roots, List.length_map]
  have hlegs : ws.word ta.legs = List.replicate t.grafts.length (A, true) :=
    treeAddrs_legs ws₀ word addr 0 ℓ t goodW A legs len
  have fits : ta.GraftsFit ws A word 0 t.grafts :=
    treeAddrs_graftsFit ws₀ word addr 0 ℓ t goodW A hℓ 0 t.grafts (by simp)
  have same : ∀ g ∈ t.grafts, ∀ l ∈ g.links, word l.2.1 = word l.1 := fun g hg l hl => ((good.chains g hg).2 l hl).1
  have oldL : ∀ g ∈ t.grafts, ∀ l ∈ g.links, ∀ a ∈ word l.1, a.1 ∈ T.oldLetters :=
    fun g hg l hl => (good.y_old T hg hl).1
  have typed := ta.treeExpr_typed ws T.L.copy (T.strip t.shore) word sf t.grafts hlegs fits
  have onL : (ta.treeExpr T.L.copy (T.strip t.shore) t.grafts).OnRangeLetters ws letters :=
    Expr.onRangeLetters_of_addresses _ (TreeAddrs.treeExpr_letters ta ws word (P := (· ∈ letters)) sf (hc.strand _)
      T.L.copy (T.strip t.shore) t.grafts hlegs fits
      (fun g hg a ha => hold _ (good.inputsOld g hg a ha)) (fun g hg l hl a ha => hold _ (oldL g hg l hl a ha)))
  have cps : (ta.treeExpr T.L.copy (T.strip t.shore) t.grafts).CouponsAll ws
      (fun l U V => RangeMap R ι (tableRailFine T.L fine) (tableRailEmbed T.L embed) (tableRailCurrent R T.L current)
        T.alphabet.dim U V (T.alphabet.coupon l U V)) := by
    refine ⟨?_, ta.branches_coupons ws (T.strip t.shore) word sf 0 t.grafts fits hdec ?_⟩
    · show RangeMap R ι (tableRailFine T.L fine) (tableRailEmbed T.L embed) (tableRailCurrent R T.L current)
        T.alphabet.dim (ws.word ta.empty) (ws.word ta.legs)
        (T.alphabet.coupon T.L.copy (ws.word ta.empty) (ws.word ta.legs))
      rw [sf.empty, hlegs]
      exact hcopy _
    · intro g hg l hl
      have hY : ∀ a ∈ TreeAddrs.stripPart word l, a.1 ∈ letters ∧ a.1 ∈ T.oldLetters :=
        stripPart_letters (P := fun x => x ∈ letters ∧ x ∈ T.oldLetters) word l
          fun a ha => ⟨hold _ (oldL g hg l hl a ha), oldL g hg l hl a ha⟩
      exact stripRange hc t.shore (TreeAddrs.stripPart word l) hY
  have RM := Expr.rangeMap T.alphabet ws hc.empty hc.currentLength hc.projection hc.iso _ typed onL cps
  have hsrc : (ta.treeExpr T.L.copy (T.strip t.shore) t.grafts).src ws = [] := by
    simp [TreeAddrs.treeExpr, Expr.src, sf.empty]
  have htgt : (ta.treeExpr T.L.copy (T.strip t.shore) t.grafts).tgt ws = t.portWord word := by
    simp only [TreeAddrs.treeExpr, Expr.tgt]
    rw [ta.branches_tgt ws (T.strip t.shore) word sf 0 t.grafts fits same, graftsWord_eq_portWord]
  rw [hsrc, htgt] at RM
  refine RM.congr_valid fun o i vo vi => ?_
  have hi : i = [] := by cases vi; rfl
  subst hi
  rw [← graftsWord_eq_portWord] at vo
  exact TreeAddrs.treeExpr_eval T ws ta t sf hlegs fits
    (fun g hg => ⟨good.decoders g hg, fun l hl => ⟨same g hg l hl, oldL g hg l hl⟩⟩) good.nonempty o vo

end SymPlGH.Record.Direct
