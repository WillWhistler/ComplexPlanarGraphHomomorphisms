module

public import SymPlGH.Paper.Section14RecordPlusEntryIslandSitesAlg
public import SymPlGH.Paper.Section14RecordPlusEntryIslandSitesRefine
public import SymPlGH.Paper.Section14RecordPlusEntryBridgeFixed
public import SymPlGH.Paper.Section14RecordPlusEntryConversion
public import SymPlGH.Paper.Section14RecordPlusEntryPrivWalkLiveCtxSiteMap

/-!
# The sources of the sites of a comparison are separate from the forced values (Lemma 14.37)

Sites `a` of a comparison are **separate** (`SitesSeparate`) when every source of a private position is an unforced
public variable and no public variable is the source of two private positions. Separate sites concatenate
(`SitesSeparate.cat`); the sites of equal subterms, of chains of legs and of island cores are separate, the latter with
the bank start (`sitesSeparate_islandSitesB`); so the sites of every comparison are (`sitesSeparate_siteFrom`). Then a
private tuple is the tuple of the sites at a public tuple carrying the forced values (`exists_pubTuple`), and the
private variable of a source is its position (`privVarOf_of_separate`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Evaluation.Odd.Record
open SymPlGH.Record.Direct (CExpr CompressedExpansion WordProgram)

section Separate

variable {d : ℕ}

/-- **Separate sites**: every source of a private position is an unforced public variable, and no public variable is
the source of two private positions. -/
def SitesSeparate (a : List (Option ℕ) × List (Option (Fin d))) : Prop :=
  (∀ i, some i ∈ a.1 → a.2[i]? = some none) ∧
  (∀ j k i : ℕ, a.1[j]? = some (some i) → a.1[k]? = some (some i) → j = k)

theorem SitesSeparate.lt {a : List (Option ℕ) × List (Option (Fin d))} (h : SitesSeparate a) {j i : ℕ}
    (hj : a.1[j]? = some (some i)) : i < a.2.length :=
  (List.getElem?_eq_some_iff.mp (h.1 i (List.mem_of_getElem? hj))).1

/-- Sites without a source are separate. -/
theorem sitesSeparate_of_none {a : List (Option ℕ) × List (Option (Fin d))} (h : ∀ o ∈ a.1, o = none) :
    SitesSeparate a :=
  ⟨fun i hi => absurd (h _ hi) (by simp), fun j _ i hj _ => absurd (h _ (List.mem_of_getElem? hj)) (by simp)⟩

theorem getElem?_shiftSrc_some {k : ℕ} {l : List (Option ℕ)} {j i : ℕ} (h : (shiftSrc k l)[j]? = some (some i)) :
    ∃ i', l[j]? = some (some i') ∧ i = i' + k := by
  simp only [shiftSrc, List.getElem?_map] at h
  cases hl : l[j]? with
  | none => rw [hl] at h; cases h
  | some o =>
      rw [hl] at h
      cases o with
      | none => cases h
      | some i' =>
          simp only [Option.map_some, Option.some.injEq] at h
          exact ⟨i', rfl, h.symm⟩

theorem mem_shiftSrc_some {k : ℕ} {l : List (Option ℕ)} {i : ℕ} (h : some i ∈ shiftSrc k l) :
    ∃ i', some i' ∈ l ∧ i = i' + k := by
  simp only [shiftSrc, List.mem_map] at h
  obtain ⟨o, ho, he⟩ := h
  cases o with
  | none => cases he
  | some i' =>
      simp only [Option.map_some, Option.some.injEq] at he
      exact ⟨i', ho, he.symm⟩

/-- **Separate sites concatenate.** -/
theorem SitesSeparate.cat {a b : List (Option ℕ) × List (Option (Fin d))} (ha : SitesSeparate a)
    (hb : SitesSeparate b) : SitesSeparate (catSites a b) := by
  unfold catSites
  refine ⟨fun i hi => ?_, fun j k i hj hk => ?_⟩
  · rcases List.mem_append.mp hi with hi | hi
    · have h := ha.1 i hi
      have hlt := (List.getElem?_eq_some_iff.mp h).1
      rw [List.getElem?_append_left hlt]
      exact h
    · obtain ⟨i', hi', rfl⟩ := mem_shiftSrc_some hi
      rw [List.getElem?_append_right (by omega), Nat.add_sub_cancel]
      exact hb.1 i' hi'
  · have side : ∀ {m : ℕ}, (a.1 ++ shiftSrc a.2.length b.1)[m]? = some (some i) →
        (m < a.1.length ∧ a.1[m]? = some (some i) ∧ i < a.2.length) ∨
        (a.1.length ≤ m ∧ ∃ i', b.1[m - a.1.length]? = some (some i') ∧ i = i' + a.2.length) := by
      intro m hm
      rcases Nat.lt_or_ge m a.1.length with hl | hl
      · rw [List.getElem?_append_left hl] at hm
        exact Or.inl ⟨hl, hm, ha.lt hm⟩
      · rw [List.getElem?_append_right hl] at hm
        exact Or.inr ⟨hl, getElem?_shiftSrc_some hm⟩
    rcases side hj with ⟨-, hj', hij⟩ | ⟨hjl, i₁, hj', he₁⟩ <;>
      rcases side hk with ⟨-, hk', hik⟩ | ⟨hkl, i₂, hk', he₂⟩
    · exact ha.2 j k i hj' hk'
    · omega
    · omega
    · have e : i₁ = i₂ := by omega
      subst e
      have := hb.2 _ _ _ hj' hk'
      omega

/-- The sites of equal subterms are separate. -/
theorem sitesSeparate_refl (n : ℕ) :
    SitesSeparate ((List.range n).map some, (List.replicate n none : List (Option (Fin d)))) := by
  refine ⟨fun i hi => ?_, fun j k i hj hk => ?_⟩
  · simp only [List.mem_map, List.mem_range, Option.some.injEq] at hi
    obtain ⟨i, hi, rfl⟩ := hi
    simp [hi]
  · rcases Nat.lt_or_ge j n with h1 | h1 <;> rcases Nat.lt_or_ge k n with h2 | h2 <;>
      simp_all

theorem sitesSeparate_reflSrc {m : ℕ} {S : CouponSignature m} (X : CompressedExpansion S) (ws : WordProgram) (c : CExpr S) :
    SitesSeparate (reflSrc X ws c, (reflForced X ws c : List (Option (Fin d)))) :=
  sitesSeparate_refl _

theorem sitesSeparate_single_src : SitesSeparate (d := d) ([some 0], [none]) := by
  refine ⟨fun i hi => ?_, fun j k i hj hk => ?_⟩
  · simp only [List.mem_singleton, Option.some.injEq] at hi
    subst hi; rfl
  · rcases j with _ | j <;> rcases k with _ | k <;> simp_all

theorem sitesSeparate_single_none : SitesSeparate (d := d) ([none], []) :=
  sitesSeparate_of_none (by simp)

/-- The sites of a chain of legs are separate. -/
theorem sitesSeparate_chain {m : ℕ} {S : CouponSignature m} (c : CExpr S) :
    SitesSeparate (chainSrc c, (chainForced c : List (Option (Fin d)))) := by
  induction c with
  | tensor l rest _ ih =>
      by_cases h : isReadLeg l = true
      · have e : (chainSrc (.tensor l rest), (chainForced (.tensor l rest) : List (Option (Fin d)))) =
            catSites ([some 0], [none]) (chainSrc rest, chainForced rest) := by
          simp [chainSrc, chainForced, h, catSites]
        rw [e]
        exact sitesSeparate_single_src.cat ih
      · have e : (chainSrc (.tensor l rest), (chainForced (.tensor l rest) : List (Option (Fin d)))) =
            catSites ([none], []) (chainSrc rest, chainForced rest) := by
          simp [chainSrc, chainForced, h, catSites, shiftSrc_zero]
        rw [e]
        exact sitesSeparate_single_none.cat ih
  | _ => exact sitesSeparate_of_none (by simp [chainSrc])

/-- **The ranks of the true flags are distinct.** -/
theorem rank_inj (l : List Bool) {i j : ℕ} (hi : l.getD i false = true) (hj : l.getD j false = true)
    (h : (l.take i).count true = (l.take j).count true) : i = j := by
  have key : ∀ {a b : ℕ}, a < b → l.getD a false = true → (l.take a).count true < (l.take b).count true := by
    intro a b hab ha
    have ha' : (l.take b).getD a false = true := by
      have hal : a < l.length := by
        by_contra hc
        rw [List.getD_eq_default _ _ (by omega)] at ha
        cases ha
      rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_take]
      rwa [List.getD_eq_getElem _ _ hal] at ha
    have := count_take_lt (l.take b) a ha'
    rwa [List.take_take, min_eq_left hab.le] at this
  rcases Nat.lt_trichotomy i j with hij | hij | hij
  · have := key hij hi; omega
  · exact hij
  · have := key hij hj; omega

end Separate

section Island

variable {d m : ℕ} {S : CouponSignature m}

/-- The sites of an unforced local tensor read by one decoder are separate. -/
theorem sitesSeparate_readout (fc : Fin S.coupons → Bool) (c₁ : Fin d) (u : WrapUnit S) (hu : fc u.1 = false)
    (k : ℕ) : SitesSeparate (decoderSrc (some (0, u)) k, unitsForced fc c₁ [u]) := by
  obtain ⟨kk, a, f⟩ := u
  have hF : unitsForced fc c₁ [(kk, a, f)] = List.replicate (a.count true + 1 + f.count true) none := by
    rw [unitsForced_readout fc c₁ kk a f hu, ← List.replicate_add]
  rw [hF]
  have hsrc : ∀ (j i : ℕ), (decoderSrc (some (0, (kk, a, f))) k)[j]? = some (some i) →
      (j = 0 ∧ i = a.count true) ∨ (∃ o, j = o + 1 ∧ o < k ∧ f.getD o false = true ∧
        i = a.count true + 1 + (f.take o).count true) := by
    intro j i hj
    rcases j with _ | o
    · left
      simp [decoderSrc] at hj
      exact ⟨rfl, hj.symm⟩
    · right
      simp only [decoderSrc, List.getElem?_cons_succ, List.getElem?_map] at hj
      rcases Nat.lt_or_ge o k with ho | ho
      · rw [show (List.range k)[o]? = some o from by simp [ho]] at hj
        simp only [Option.map_some, Option.some.injEq, outPos] at hj
        split_ifs at hj with hf
        simp only [Option.some.injEq] at hj
        exact ⟨o, rfl, ho, hf, by omega⟩
      · rw [show (List.range k)[o]? = none from by simp; omega] at hj
        cases hj
  refine ⟨fun i hi => ?_, fun j j' i hj hj' => ?_⟩
  · obtain ⟨j, hj⟩ := List.getElem?_of_mem hi
    rw [List.getElem?_replicate]
    rcases hsrc j i hj with ⟨-, rfl⟩ | ⟨o, -, -, hf, rfl⟩
    · split_ifs <;> first | rfl | omega
    · have := count_take_lt f o hf
      split_ifs <;> first | rfl | omega
  · rcases hsrc j i hj with ⟨rfl, rfl⟩ | ⟨o, rfl, -, hf, rfl⟩ <;>
      rcases hsrc j' _ hj' with ⟨rfl, he⟩ | ⟨o', rfl, -, hf', he⟩
    · rfl
    · omega
    · omega
    · have := rank_inj f hf hf' (by omega)
      rw [this]

/-- The bank start of a forced local tensor with its sites is separate. -/
theorem sitesSeparate_bank (fc : Fin S.coupons → Bool) (c₁ : Fin d) (u : WrapUnit S) (U : List (WrapUnit S))
    (hu : fc u.1 = true) : SitesSeparate (bankSrc fc (u :: U), unitsForced fc c₁ [u]) := by
  obtain ⟨kk, a, f⟩ := u
  simp only at hu
  have hB : bankSrc fc ((kk, a, f) :: U) =
      ((List.range a.length).filter fun o => a.getD o false).map fun o => some ((a.take o).count true) := by
    simp [bankSrc, hu]
  rw [hB]
  have hsrc : ∀ (j i : ℕ), (((List.range a.length).filter fun o => a.getD o false).map
      fun o => some ((a.take o).count true))[j]? = some (some i) →
      ∃ o, (((List.range a.length).filter fun o => a.getD o false))[j]? = some o ∧ a.getD o false = true ∧
        i = (a.take o).count true := by
    intro j i hj
    rw [List.getElem?_map] at hj
    cases ho : ((List.range a.length).filter fun o => a.getD o false)[j]? with
    | none => rw [ho] at hj; cases hj
    | some o =>
        rw [ho] at hj
        simp only [Option.map_some, Option.some.injEq] at hj
        have hm := List.mem_of_getElem? ho
        simp only [List.mem_filter] at hm
        exact ⟨o, rfl, hm.2, hj.symm⟩
  refine ⟨fun i hi => ?_, fun j j' i hj hj' => ?_⟩
  · obtain ⟨j, hj⟩ := List.getElem?_of_mem hi
    obtain ⟨o, -, hf, rfl⟩ := hsrc j i hj
    have := count_take_lt a o hf
    simp only [unitsForced, List.flatMap_cons, List.flatMap_nil, List.append_nil]
    rw [List.getElem?_append_left (by simp; omega), List.getElem?_append_left (by simp; omega)]
    exact List.getElem?_replicate_of_lt this
  · obtain ⟨o, ho, hf, rfl⟩ := hsrc j _ hj
    obtain ⟨o', ho', hf', he⟩ := hsrc j' _ hj'
    have e := rank_inj a hf hf' he
    subst e
    have hnd : ((List.range a.length).filter fun o => a.getD o false).Nodup := (List.nodup_range).filter _
    exact (List.Nodup.getElem?_inj (List.getElem?_eq_some_iff.mp ho).1 hnd).mp (ho.trans ho'.symm)

/-- **The island sites of local tensors and decoders are separate.** -/
theorem sitesSeparate_islandSitesU (fc : Fin S.coupons → Bool) (c₁ : Fin d) :
    ∀ (U : List (WrapUnit S)) (D : List (Fin S.coupons × ℕ)), SitesSeparate (islandSitesU fc c₁ U D)
  | [], D => by
      refine sitesSeparate_of_none fun o ho => ?_
      simp only [islandSitesU, readoutUnits, List.getElem?_nil, List.mem_flatMap, decoderSrc] at ho
      obtain ⟨_, -, ho⟩ := ho
      simp only [List.mem_cons, List.mem_replicate] at ho
      rcases ho with h | h
      · exact h
      · exact h.2
  | u :: U, D => by
      cases hu : fc u.1 with
      | true =>
          have e := islandSitesU_append fc c₁ [u] U [] D (by simp [readoutUnits, hu])
          simp only [List.singleton_append, List.nil_append] at e
          rw [e]
          refine SitesSeparate.cat (sitesSeparate_of_none ?_) (sitesSeparate_islandSitesU fc c₁ U D)
          simp [islandSitesU]
      | false =>
          cases D with
          | nil => exact sitesSeparate_of_none (by simp [islandSitesU])
          | cons d₀ D' =>
              have e := islandSitesU_append fc c₁ [u] U [d₀] D' (by simp [readoutUnits, hu])
              simp only [List.cons_append, List.nil_append] at e
              rw [e]
              refine SitesSeparate.cat ?_ (sitesSeparate_islandSitesU fc c₁ U D')
              have h1 : islandSitesU fc c₁ [u] [d₀] = (decoderSrc (some (0, u)) d₀.2, unitsForced fc c₁ [u]) := by
                simp [islandSitesU, readoutUnits, hu]
              rw [h1]
              exact sitesSeparate_readout fc c₁ u hu d₀.2

/-- **The island sites with the bank start are separate.** -/
theorem sitesSeparate_islandSitesB (fc : Fin S.coupons → Bool) (c₁ : Fin d) (c c' : CExpr S) :
    SitesSeparate (islandSitesB fc c₁ c c') := by
  unfold islandSitesB
  rw [islandSites_eq_U]
  generalize wrapUnits c = U
  generalize decoderUnits c' = D
  cases U with
  | nil => simpa [bankSrc] using sitesSeparate_islandSitesU fc c₁ [] D
  | cons u U =>
      cases hu : fc u.1 with
      | false =>
          have : bankSrc fc (u :: U) = [] := by simp [bankSrc, hu]
          rw [this, List.nil_append]
          exact sitesSeparate_islandSitesU fc c₁ (u :: U) D
      | true =>
          have e := islandSitesU_append fc c₁ [u] U [] D (by simp [readoutUnits, hu])
          simp only [List.singleton_append, List.nil_append] at e
          rw [e]
          have h0 : islandSitesU fc c₁ [u] [] = ([], unitsForced fc c₁ [u]) := by simp [islandSitesU]
          have := (sitesSeparate_bank fc c₁ u U hu).cat (sitesSeparate_islandSitesU fc c₁ U D)
          simpa [catSites, h0] using this

end Island

section Pairs

variable {d m : ℕ} {S : CouponSignature m}

/-- **The sites of a pair are separate** when its special sites are. -/
theorem sitesSeparate_pairSites (X : CompressedExpansion S) (ws : WordProgram) (isSpecial : CExpr S → CExpr S → Prop)
    (special : CExpr S → CExpr S → List (Option ℕ) × List (Option (Fin d)))
    (hsp : ∀ c c', SitesSeparate (special c c')) :
    ∀ c c' : CExpr S, SitesSeparate (pairSites X ws isSpecial special c c') := by
  intro c c'
  fun_induction pairSites X ws isSpecial special c c' with
  | case1 => exact sitesSeparate_reflSrc X ws _
  | case2 => exact hsp _ _
  | case3 _ _ _ _ _ _ ihf ihg => exact ihf.cat ihg
  | case4 _ _ _ _ _ _ ihf ihg => exact ihf.cat ihg
  | case5 => exact hsp _ _

/-- **The sites of a comparison with the island sites with the bank start are separate.** -/
theorem sitesSeparate_siteFrom (X : CompressedExpansion S) (ws : WordProgram) (L : ℕ → Prop)
    (fc : Fin S.coupons → Bool) (c₁ : Fin d) (c c' : CExpr S) :
    SitesSeparate (siteFrom X ws L (islandSitesB fc c₁) c c') := by
  refine sitesSeparate_pairSites X ws _ _ (fun a b => ?_) c c'
  cases b <;> first | exact sitesSeparate_chain a | exact sitesSeparate_islandSitesB fc c₁ a _

end Pairs

section Tuples

variable {d : ℕ}

open Classical in
/-- **A private tuple is the tuple of separate sites at a public tuple carrying the forced values**: the public
tuple reads the private value of the position of which it is the source, and the forced value elsewhere. -/
theorem exists_pubTuple {s : List (Option ℕ) × List (Option (Fin d))} (h : SitesSeparate s) (dflt : Fin d)
    (df : ℕ → Fin d) (t : List (Fin d)) (ht : t.length = s.1.length) :
    ∃ y : List (Fin d), y.length = s.2.length ∧ ForcedOK s.2 y ∧ fillTuple dflt s.1 y t = t ∧
      (∀ j i : ℕ, s.1[j]? = some (some i) → y[i]? = t[j]?) ∧
      ∀ i : ℕ, i < s.2.length → (∀ j : ℕ, s.1[j]? ≠ some (some i)) → s.2[i]? = some none → y[i]? = some (df i) := by
  let y : List (Fin d) := (List.range s.2.length).map fun i =>
    if hx : ∃ j, s.1[j]? = some (some i) then t.getD (Classical.choose hx) dflt else ((s.2[i]?).bind id).getD (df i)
  have hyi : ∀ i, i < s.2.length → y[i]? = some (if hx : ∃ j, s.1[j]? = some (some i) then
      t.getD (Classical.choose hx) dflt else ((s.2[i]?).bind id).getD (df i)) := by
    intro i hi
    simp [y, List.getElem?_range hi]
  have hsrc : ∀ j i : ℕ, s.1[j]? = some (some i) → y[i]? = t[j]? := by
    intro j i hj
    have hi : i < s.2.length := h.lt hj
    have hl : j < t.length := by rw [ht]; exact (List.getElem?_eq_some_iff.mp hj).1
    rw [hyi i hi, dite_eq_left_of_eq_true (eq_true ⟨j, hj⟩)]
    have hx : ∃ j', s.1[j']? = some (some i) := ⟨j, hj⟩
    have e : Classical.choose hx = j := h.2 _ _ _ (Classical.choose_spec hx) hj
    simp only [e, List.getD_eq_getElem _ _ hl, List.getElem?_eq_getElem hl]
  refine ⟨y, by simp [y], ?_, ?_, hsrc, ?_⟩
  · intro i c hc
    have hi : i < s.2.length := (List.getElem?_eq_some_iff.mp hc).1
    rw [hyi i hi]
    split_ifs with hx
    · obtain ⟨j, hj⟩ := hx
      have := h.1 i (List.mem_of_getElem? hj)
      rw [hc] at this
      cases this
    · rw [hc]; rfl
  · refine List.ext_getElem? fun j => ?_
    unfold fillTuple
    rw [List.getElem?_mapIdx]
    cases hj : s.1[j]? with
    | none =>
        have hl : s.1.length ≤ j := List.getElem?_eq_none_iff.mp hj
        simp only [Option.map_none]
        exact (List.getElem?_eq_none_iff.mpr (by omega)).symm
    | some o =>
        have hl : j < t.length := by rw [ht]; exact (List.getElem?_eq_some_iff.mp hj).1
        simp only [Option.map_some]
        cases o with
        | none => simp [List.getElem?_eq_getElem hl]
        | some i =>
            have hi : i < s.2.length := h.lt hj
            have hyl : i < y.length := by simp [y, hi]
            simp only [hyl, ite_true]
            rw [List.getD_eq_getElem?_getD, hyi i hi, Option.getD_some, dite_eq_left_of_eq_true (eq_true ⟨j, hj⟩)]
            have hx : ∃ j', s.1[j']? = some (some i) := ⟨j, hj⟩
            have e : Classical.choose hx = j := h.2 _ _ _ (Classical.choose_spec hx) hj
            simp only [e, List.getD_eq_getElem _ _ hl, List.getElem?_eq_getElem hl]
  · intro i hi hn hf
    rw [hyi i hi, dite_eq_right_of_eq_false (eq_false (fun ⟨j, hj⟩ => hn j hj)), hf]
    rfl

/-- **The private variable of a source of separate sites is its position.** -/
theorem privVarOf_of_separate {s : List (Option ℕ) × List (Option (Fin d))} (h : SitesSeparate s) {j v : ℕ}
    (hj : s.1[j]? = some (some v)) : Record.privVarOf s.1 v = j :=
  privVarOf_eq_of_unique hj fun _ hi => h.2 _ _ _ hi hj

end Tuples

end SymPlGH.Paper.Section14Record
