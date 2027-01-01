module

public import SymPlGH.Paper.Section14RecordPlusEntryPrivReadingTagUnique

/-!
# The site map at the word nodes of a reached equal subterm (Section 14.10; proof of Lemma 14.23)

The word nodes with their tags are listed at consecutive offsets, with the tags of the word nodes in order
(`fst_wordTagsFrom`, `tag_wordTagsFrom`). Along `D⁺` and the evaluation expression related with their tags and read
from their roots (`PairReachT`), a reached equal subterm with tags of ordinary nodes has the same tags at its word
nodes in both expressions; the tags of `D⁺` being distinct, the site map sends the word node `k` of the subterm in the
evaluation expression to its word node `k` in `D⁺` (`privSiteMap_reach`): the offsets of the two subterms align.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record

section Lists

variable {n : ℕ} {S : CouponSignature n}

theorem wordNodesFrom_shift : ∀ (c : CExpr S) (off o : ℕ),
    wordNodesFrom c off o = (wordNodesFrom c 0 0).map fun e => (e.1 + off, e.2.1 + o, e.2.2)
  | .comp f g, off, o => by
      simp only [wordNodesFrom, List.map_append, List.map_map]
      rw [wordNodesFrom_shift f off o, wordNodesFrom_shift g (off + nWord f), wordNodesFrom_shift g (0 + nWord f)]
      simp only [List.map_map]
      congr 1
      refine List.map_congr_left fun e _ => ?_
      simp only [Function.comp_apply, Prod.mk.injEq, and_true]
      omega
  | .tensor f g, off, o => by
      simp only [wordNodesFrom, List.map_append, List.map_map]
      rw [wordNodesFrom_shift f off o, wordNodesFrom_shift g (off + nWord f), wordNodesFrom_shift g (0 + nWord f)]
      simp only [List.map_map]
      congr 1
      refine List.map_congr_left fun e _ => ?_
      simp only [Function.comp_apply, Prod.mk.injEq, and_true]
      omega
  | .table _ _ _, _, _ | .identity _, _, _ | .cup _, _, _ | .cap _, _, _ => by simp [wordNodesFrom]
  | .occ _, _, _ | .read _, _, _ | .select _, _, _ => by simp [wordNodesFrom]

theorem fst_wordTagsFrom : ∀ (Z : List (CToken × CToken)) (off o : ℕ),
    (wordTagsFrom Z off o).map Prod.fst = List.range' off (Z.countP fun x => isWordTok x.1)
  | [], _, _ => rfl
  | (t, a) :: Z, off, o => by
      simp only [wordTagsFrom, List.map_append, List.countP_cons]
      rw [fst_wordTagsFrom Z]
      by_cases ht : isWordTok t = true
      · simp [ht, List.range'_succ]
      · simp [ht]

theorem tag_wordTagsFrom : ∀ (Z : List (CToken × CToken)) (off o : ℕ),
    (wordTagsFrom Z off o).map (fun x => x.2.2.2) = (Z.filter fun x => isWordTok x.1).map Prod.snd
  | [], _, _ => rfl
  | (t, a) :: Z, off, o => by
      simp only [wordTagsFrom, List.map_append, List.filter_cons]
      rw [tag_wordTagsFrom Z]
      by_cases ht : isWordTok t = true <;> simp [ht]

/-- The entry with an offset in a list of entries at the consecutive offsets from `0`. -/
theorem find?_offset {α : Type} (L : List (ℕ × α)) (hL : L.map Prod.fst = List.range L.length) (m : ℕ)
    (hm : m < L.length) : L.find? (fun x => decide (x.1 = m)) = some L[m] := by
  have hfst : ∀ (j : ℕ) (hj : j < L.length), L[j].1 = j := by
    intro j hj
    have := congrArg (fun l => l[j]?) hL
    simp only [List.getElem?_map, List.getElem?_eq_getElem hj, List.getElem?_range hj, Option.map_some,
      Option.some.injEq] at this
    exact this
  rw [List.find?_eq_some_iff_getElem]
  refine ⟨by simp [hfst m hm], m, hm, rfl, fun j hj => ?_⟩
  simp [hfst j (by omega)]
  omega

/-- The first entry with a tag that the entries carry once. -/
theorem find?_tag {α : Type} (L : List α) (tag : α → CToken) (hnd : (L.map tag).Nodup) (m : ℕ) (hm : m < L.length) :
    L.find? (fun y => tag y == tag L[m]) = some L[m] := by
  rw [List.find?_eq_some_iff_getElem]
  refine ⟨by simp, m, hm, rfl, fun j hj => ?_⟩
  have hne : tag L[j] ≠ tag L[m] := by
    intro h
    have := (List.Nodup.getElem_inj_iff hnd (i := j) (j := m) (hi := by simp; omega) (hj := by simpa using hm)).mp
      (by simpa using h)
    omega
  simpa using hne

end Lists


section Align

theorem wtags_sublist {n : ℕ} {S : CouponSignature n} (c : CExpr S) (A : List CToken)
    (h : A.length = c.tokens.length) : (wtags c A).Sublist A := by
  unfold wtags
  have hA : (c.tokens.zip A).map Prod.snd = A := by
    rw [List.map_snd_zip]; omega
  conv_rhs => rw [← hA]
  exact List.filter_sublist.map _

theorem length_wordTagsFrom (Z : List (CToken × CToken)) (off o : ℕ) :
    (wordTagsFrom Z off o).length = ((Z.filter fun x => isWordTok x.1).map Prod.snd).length := by
  rw [← tag_wordTagsFrom Z off o, List.length_map]

variable {P : PlusData} (Cat : PlusCatalogue P) (Ev : EvalData (P := P)) (K : RecordKit)
  (starts : ℕ → ℕ → ℕ → Bool)
variable {L : PlanarCounting.Statement.ExactFieldPresentation} {RT : RecordDatum P.L} {H : Type} [Group H]
  {T : LiftedLetters RT P.R.letters H} {hreaders : ∀ l a, RT.readerCount (T.lo l a) = P.R.readerCount a}
  {d : ℕ} {code : RT.Perms ↪ Fin d} {act : H → RT.Perms → RT.Perms}
  {couponOutL : H → Fin P.R.signature.coupons → RT.Perms → TSel P.R.readerCount → TSel P.R.readerCount}
  {X X' : CompressedExpansion P.R.signature} {ws ws' : WordProgram}
  {letterCup : ∀ a : Letter, OExpr P.R.signature [] [X.letterOf a, X.letterOf (dualLetter a)]}
  {letterCup' : ∀ a : Letter, OExpr P.R.signature [] [X'.letterOf a, X'.letterOf (dualLetter a)]}
  {tabF : ℕ → (ℕ × Bool) → (ℕ × Bool) → H → List (Fin d) → TSel P.R.readerCount → TSel P.R.readerCount}
  {y t : List (Fin d)} {Site : CExpr P.R.signature → CExpr P.R.signature → Prop}

/-- **The site map aligns the word nodes of a reached equal subterm** (the offsets of the turn slots): along `D⁺` and
the evaluation expression related with their tags, a reached equal subterm with tags of ordinary nodes has its word
node `k` at the offsets `ob + k` in `D⁺` and `ob' + k` in the evaluation expression, and the site map sends the second
to the first, when the tags of `D⁺` are distinct. -/
theorem privSiteMap_reach (r : Record) (hnd : (Record.pubTags Cat K r).Nodup)
    (h₀ : TSited (Record.specNode r) Site (Record.plusD Cat K r) (Record.pubTags Cat K r)
      (Record.evalWith Cat Ev K starts r).2 (Record.privTags Cat Ev K starts r))
    {ρ₀ : H} {σ₀ : TSel P.R.readerCount} {c : CExpr P.R.signature} {A : List CToken}
    {vb vb' tb tb' ob ob' lo lo' : ℕ} {ρ : H} {σ : TSel P.R.readerCount}
    (h : PairReachT T hreaders code act couponOutL X X' ws ws' letterCup letterCup' tabF y t (Record.specNode r) Site
      (Record.plusD Cat K r) (Record.pubTags Cat K r) (Record.evalWith Cat Ev K starts r).2
      (Record.privTags Cat Ev K starts r) ρ₀ σ₀ c A c A vb vb' tb tb' ob ob' lo lo' ρ σ)
    (hA : ∀ τ ∈ A, Record.specNode r τ.1 = false) {k o : ℕ} {N : CExpr P.R.signature}
    (hk : (k, o, N) ∈ wordNodesFrom c 0 0) :
    (ob + k, lo + o, N) ∈ wordNodesFrom (Record.plusD Cat K r) 0 0 ∧
      (ob' + k, lo' + o, N) ∈ wordNodesFrom (Record.evalWith Cat Ev K starts r).2 0 0 ∧
      Record.privSiteMap Cat Ev K starts r (ob' + k, lo' + o, N) = some (ob + k, lo + o, N) := by
  obtain ⟨hw1, hw2⟩ := wordNodes_reach h.reach
  have hm1 : (ob + k, lo + o, N) ∈ wordNodesFrom (Record.plusD Cat K r) 0 0 := hw1 _ (by
    rw [wordNodesFrom_shift c ob lo]
    exact List.mem_map.mpr ⟨_, hk, by simp [Nat.add_comm]⟩)
  have hm2 : (ob' + k, lo' + o, N) ∈ wordNodesFrom (Record.evalWith Cat Ev K starts r).2 0 0 := hw2 _ (by
    rw [wordNodesFrom_shift c ob' lo']
    exact List.mem_map.mpr ⟨_, hk, by simp [Nat.add_comm]⟩)
  refine ⟨hm1, hm2, ?_⟩
  obtain ⟨hT, ⟨r1, hr1⟩, ⟨r2, hr2⟩⟩ := wtags_reachT h₀ h
  obtain ⟨hlA, -⟩ := hT.length
  obtain ⟨hlG, hlG'⟩ := h₀.length
  have hkl : k < (wtags c A).length := by
    rw [length_wtags c A hlA]
    have := lt_of_mem_wordNodesFrom c 0 0 hk
    simpa using this
  set τ := (wtags c A)[k] with hτ
  have hpubτ : (wtags (Record.plusD Cat K r) (Record.pubTags Cat K r))[ob + k]? = some τ := by
    have := congrArg (fun l => l[k]?) hr1
    simp only [List.getElem?_drop, List.getElem?_append_left hkl, List.getElem?_eq_getElem hkl] at this
    exact this
  have hprivτ : (wtags (Record.evalWith Cat Ev K starts r).2 (Record.privTags Cat Ev K starts r))[ob' + k]? =
      some τ := by
    have := congrArg (fun l => l[k]?) hr2
    simp only [List.getElem?_drop, List.getElem?_append_left hkl, List.getElem?_eq_getElem hkl] at this
    exact this
  have hspec : Record.specNode r τ.1 = false :=
    hA τ ((wtags_sublist c A hlA).subset (List.getElem_mem hkl))
  -- the tag of the private word node
  have hPfst := fst_wordTagsFrom ((Record.evalWith Cat Ev K starts r).2.tokens.zip (Record.privTags Cat Ev K starts r))
    0 0
  have hPtag := tag_wordTagsFrom ((Record.evalWith Cat Ev K starts r).2.tokens.zip (Record.privTags Cat Ev K starts r))
    0 0
  have hPlen := length_wordTagsFrom ((Record.evalWith Cat Ev K starts r).2.tokens.zip
    (Record.privTags Cat Ev K starts r)) 0 0
  have hlt' : ob' + k < (Record.privWordTags Cat Ev K starts r).length := by
    unfold Record.privWordTags
    rw [hPlen]
    exact (List.getElem?_eq_some_iff.mp hprivτ).1
  have hPrange : (Record.privWordTags Cat Ev K starts r).map Prod.fst =
      List.range (Record.privWordTags Cat Ev K starts r).length := by
    unfold Record.privWordTags
    have hn := congrArg List.length hPfst
    simp only [List.length_map, List.length_range'] at hn
    rw [hPfst, List.range_eq_range', hn]
  have hPget : ((Record.privWordTags Cat Ev K starts r)[ob' + k]'hlt').2.2.2 = τ := by
    have e1 : (Record.privWordTags Cat Ev K starts r).map (fun x => x.2.2.2) =
        wtags (Record.evalWith Cat Ev K starts r).2 (Record.privTags Cat Ev K starts r) := hPtag
    have := congrArg (fun l => l[ob' + k]?) e1
    simp only [List.getElem?_map, List.getElem?_eq_getElem hlt', Option.map_some, hprivτ, Option.some.injEq] at this
    exact this
  have htagOf : Record.privTagOf Cat Ev K starts r (ob' + k, lo' + o, N) = some τ := by
    unfold Record.privTagOf
    rw [find?_offset _ hPrange (ob' + k) hlt', Option.map_some, hPget]
  -- the public word node with that tag
  have hQfst := fst_wordTagsFrom ((Record.plusD Cat K r).tokens.zip (Record.pubTags Cat K r)) 0 0
  have hQtag := tag_wordTagsFrom ((Record.plusD Cat K r).tokens.zip (Record.pubTags Cat K r)) 0 0
  have hQlen := length_wordTagsFrom ((Record.plusD Cat K r).tokens.zip (Record.pubTags Cat K r)) 0 0
  have e2 : (Record.pubWordTags Cat K r).map (fun x => x.2.2.2) = wtags (Record.plusD Cat K r) (Record.pubTags Cat K r) :=
    hQtag
  have hlt : ob + k < (Record.pubWordTags Cat K r).length := by
    unfold Record.pubWordTags
    rw [hQlen]
    exact (List.getElem?_eq_some_iff.mp hpubτ).1
  have hQget : ((Record.pubWordTags Cat K r)[ob + k]'hlt).2.2.2 = τ := by
    have := congrArg (fun l => l[ob + k]?) e2
    simp only [List.getElem?_map, List.getElem?_eq_getElem hlt, Option.map_some, hpubτ, Option.some.injEq] at this
    exact this
  have hQnd : ((Record.pubWordTags Cat K r).map fun x => x.2.2.2).Nodup := by
    rw [e2]; exact (wtags_sublist _ _ hlG).nodup hnd
  have hfind := find?_tag (Record.pubWordTags Cat K r) (fun x => x.2.2.2) hQnd (ob + k) hlt
  rw [hQget] at hfind
  have hQ1 : ((Record.pubWordTags Cat K r)[ob + k]'hlt).1 = ob + k := by
    have hn := congrArg List.length hQfst
    simp only [List.length_map, List.length_range'] at hn
    have := congrArg (fun l => l[ob + k]?) hQfst
    unfold Record.pubWordTags at hlt ⊢
    simp only [List.getElem?_map, List.getElem?_eq_getElem hlt, Option.map_some] at this
    rw [List.getElem?_range' (by rw [← hn]; exact hlt)] at this
    simpa using this
  obtain ⟨hl1, hg1⟩ := getElem_wordNodesFrom _ hm1
  unfold Record.privSiteMap
  rw [htagOf, Option.bind_some, if_neg (by rw [hspec]; simp), hfind, Option.bind_some, hQ1,
    List.getElem?_eq_getElem hl1, hg1]

end Align

end SymPlGH.Paper.Section14Record
