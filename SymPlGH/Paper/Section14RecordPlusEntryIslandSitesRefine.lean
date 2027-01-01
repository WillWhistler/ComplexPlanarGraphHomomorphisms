module

public import SymPlGH.Paper.Section14RecordPlusEntrySiteRefinement
public import SymPlGH.Paper.Section14RecordPlusEntryIslandSitesAlg

/-!
# The island sites refined by more reads on the outputs of the listed readouts (Lemma 14.37)

When the legs of the local tensors of a detached tree carry more variables (every leg carrying a variable still
carries one), and the listed readouts carry one at every output read by their decoders, the island sites refine
(`SiteRef`) the island sites with fewer variables: every read of a decoder is then kept (`islandSitesU_ref`). The sites
of a chain of legs refine in the same way (`flag_ref`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Evaluation.Odd.Record

variable {d : ℕ}

/-! ## Elementary refinements -/

theorem SiteRef.nil_forced {n m : ℕ} (h : n ≤ m) :
    SiteRef (d := d) ([], List.replicate n none) ([], List.replicate m none) id where
  bound _ _ h' := by simp at h'
  len := rfl
  kept _ _ h' := by simp at h'
  added _ h' := by simp at h'
  addedInj _ _ _ h' := by simp at h'
  embLt i hi := by simp at hi ⊢; omega
  embForced i hi := by
    simp only [List.length_replicate] at hi
    simp [List.getElem?_replicate, hi, show i < m by omega]
  embInj _ _ _ _ e := e

theorem SiteRef.addOne : SiteRef (d := d) ([none], []) ([some 0], [none]) id where
  bound j i h := by cases j <;> simp at h
  len := rfl
  kept j i h := by cases j <;> simp at h
  added j h := by
    cases j with
    | zero => exact ⟨0, rfl, by simp, rfl, fun i hi => by simp at hi⟩
    | succ j => simp at h
  addedInj j j' p h h' _ _ := by
    cases j <;> cases j' <;> simp_all
  embLt i hi := by simp at hi
  embForced i hi := by simp at hi
  embInj i _ hi := by simp at hi

/-! ## The sites of a chain of flags -/

/-- The private sources of a chain of flags: the next public variable at a flagged place, an added position
elsewhere. -/
def flagSrc : List Bool → List (Option ℕ)
  | [] => []
  | b :: f => if b then some 0 :: shiftSrc 1 (flagSrc f) else none :: flagSrc f

theorem length_flagSrc : ∀ f : List Bool, (flagSrc f).length = f.length
  | [] => rfl
  | b :: f => by cases b <;> simp [flagSrc, shiftSrc, length_flagSrc f]

theorem flagSrc_cons_cat (b : Bool) (l : List Bool) (k : ℕ) :
    ((flagSrc (b :: l), List.replicate ((if b then 1 else 0) + k) none) : List (Option ℕ) × List (Option (Fin d))) =
      catSites (if b then ([some 0], [none]) else ([none], [])) (flagSrc l, List.replicate k none) := by
  cases b
  · simp [flagSrc, catSites, shiftSrc]
  · simp only [flagSrc, ↓reduceIte, catSites, List.length_singleton, List.cons_append, List.nil_append]
    rw [Nat.add_comm, List.replicate_succ]

theorem count_le_of_imp : ∀ (f g : List Bool), f.length = g.length →
    (∀ o, f.getD o false = true → g.getD o false = true) → f.count true ≤ g.count true
  | [], _, _, _ => by simp
  | _ :: _, [], h, _ => by simp at h
  | b :: f, c :: g, h, hi => by
      have ih := count_le_of_imp f g (by simpa using h) fun o ho => by simpa using hi (o + 1) (by simpa using ho)
      have h0 := hi 0
      cases b <;> cases c <;> simp_all [List.count_cons] <;> omega

/-- **The sites of a chain of flags refine** along more flags, every place before `m` flagged in the larger chain. -/
theorem flag_ref : ∀ (f g : List Bool) (m n n' : ℕ), f.length = g.length →
    (∀ o, f.getD o false = true → g.getD o false = true) → m ≤ f.length → (∀ o < m, g.getD o false = true) →
    n ≤ n' →
    ∃ emb, SiteRef (d := d) (flagSrc (f.take m), List.replicate (f.count true + n) none)
      (flagSrc (g.take m), List.replicate (g.count true + n') none) emb
  | f, g, 0, n, n', _, hi, _, _, hn => by
      refine ⟨id, ?_⟩
      have := count_le_of_imp f g ‹_› hi
      simpa [flagSrc] using SiteRef.nil_forced (d := d) (show f.count true + n ≤ g.count true + n' by omega)
  | [], _, m + 1, _, _, _, _, hm, _, _ => by simp at hm
  | _ :: _, [], m + 1, _, _, h, _, _, _, _ => by simp at h
  | b :: f, c :: g, m + 1, n, n', h, hi, hm, hg, hn => by
      have hc : c = true := by simpa using hg 0 (by omega)
      subst hc
      obtain ⟨e, he⟩ := flag_ref f g m n n' (by simpa using h)
        (fun o ho => by simpa using hi (o + 1) (by simpa using ho)) (by simpa using hm)
        (fun o ho => by simpa using hg (o + 1) (by omega)) hn
      have e1 : (b :: f).count true + n = (if b then 1 else 0) + (f.count true + n) := by
        cases b <;> simp [List.count_cons] <;> omega
      have e2 : (true :: g).count true + n' = (if true then 1 else 0) + (g.count true + n') := by
        simp [List.count_cons]; omega
      rw [List.take_succ_cons, List.take_succ_cons, e1, e2, flagSrc_cons_cat, flagSrc_cons_cat]
      cases b
      · exact ⟨_, SiteRef.cat SiteRef.addOne he⟩
      · exact ⟨_, SiteRef.cat (SiteRef.ofAllKept _ (fun j i hj => by cases j <;> simp_all)
          (fun o ho => by simp at ho; simp [ho])) he⟩

/-! ## Prefixes of kept positions -/

/-- **Refinement passes to sites with a common prefix of kept positions** fixed by `emb`. -/
theorem SiteRef.prefix {s sp : List (Option ℕ) × List (Option (Fin d))} {emb : ℕ → ℕ} (h : SiteRef s sp emb)
    (B : List (Option ℕ)) (hB : ∀ o ∈ B, ∃ k, o = some k ∧ k < s.2.length ∧ emb k = k) :
    SiteRef (B ++ s.1, s.2) (B ++ sp.1, sp.2) emb := by
  have split : ∀ (x : List (Option ℕ)) (j : ℕ), (B ++ x)[j]? = if j < B.length then B[j]? else x[j - B.length]? := by
    intro x j
    split_ifs with hj
    · exact List.getElem?_append_left hj
    · exact List.getElem?_append_right (by omega)
  have hBj : ∀ j, j < B.length → ∃ k, B[j]? = some (some k) ∧ k < s.2.length ∧ emb k = k := by
    intro j hj
    obtain ⟨k, hk, hkl, hke⟩ := hB _ (List.getElem_mem hj)
    exact ⟨k, by rw [List.getElem?_eq_getElem hj, hk], hkl, hke⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, h.embLt, h.embForced, h.embInj⟩
  · intro j i hj
    simp only [split] at hj
    split_ifs at hj with hjl
    · obtain ⟨k, hk, hkl, -⟩ := hBj j hjl
      rw [hk] at hj; cases hj; exact hkl
    · exact h.bound _ i hj
  · simp [h.len]
  · intro j i hj
    simp only [split] at hj ⊢
    split_ifs at hj ⊢ with hjl
    · obtain ⟨k, hk, -, hke⟩ := hBj j hjl
      rw [hk] at hj ⊢; cases hj; rw [hke]
    · exact h.kept _ i hj
  · intro j hj
    simp only [split] at hj ⊢
    split_ifs at hj ⊢ with hjl
    · obtain ⟨k, hk, -, -⟩ := hBj j hjl
      rw [hk] at hj; cases hj
    · exact h.added _ hj
  · intro j j' p hj hj' hp hp'
    simp only [split] at hj hj' hp hp'
    split_ifs at hj hj' hp hp' with h1 h2 h2
    · obtain ⟨k, hk, -, -⟩ := hBj j h1; rw [hk] at hj; cases hj
    · obtain ⟨k, hk, -, -⟩ := hBj j h1; rw [hk] at hj; cases hj
    · obtain ⟨k, hk, -, -⟩ := hBj j' h2; rw [hk] at hj'; cases hj'
    · have := h.addedInj _ _ p hj hj' hp hp'; omega

/-! ## The island sites -/

variable {n : ℕ} {S : CouponSignature n}

theorem flagSrc_eq_range : ∀ l : List Bool,
    flagSrc l = (List.range l.length).map fun o => if l.getD o false then some ((l.take o).count true) else none
  | [] => rfl
  | b :: l => by
      rw [List.length_cons, List.range_succ_eq_map, List.map_cons, List.map_map]
      cases b
      · simp only [flagSrc, Bool.false_eq_true, ↓reduceIte, List.getD_cons_zero, List.cons.injEq, true_and]
        rw [flagSrc_eq_range l]
        refine List.map_congr_left fun o _ => ?_
        simp [List.count_cons]
      · simp only [flagSrc, ↓reduceIte, List.getD_cons_zero, List.take_zero, List.count_nil, List.cons.injEq,
          true_and]
        rw [flagSrc_eq_range l]
        simp only [shiftSrc, List.map_map]
        refine List.map_congr_left fun o _ => ?_
        simp only [Function.comp_apply, List.getD_cons_succ, List.take_succ_cons, List.count_cons_self]
        split_ifs <;> simp <;> omega

theorem decoderSrc_readout (k : Fin S.coupons) (a f : List Bool) (m : ℕ) (hm : m ≤ f.length) :
    decoderSrc (some (0, (k, a, f))) m = some (a.count true) :: shiftSrc (a.count true + 1) (flagSrc (f.take m)) := by
  simp only [decoderSrc, Nat.zero_add, List.cons.injEq, true_and]
  rw [flagSrc_eq_range, List.length_take, Nat.min_eq_left hm]
  simp only [shiftSrc, List.map_map]
  refine List.map_congr_left fun o ho => ?_
  simp only [List.mem_range] at ho
  simp only [outPos, Function.comp_apply]
  have hgo : (f.take m).getD o false = f.getD o false := by
    simp [List.getD_eq_getElem?_getD, List.getElem?_take, ho]
  have hto : (f.take m).take o = f.take o := by rw [List.take_take, Nat.min_eq_left (by omega)]
  rw [hgo, hto]
  split_ifs <;> simp; omega

theorem unitsForced_readout (fc : Fin S.coupons → Bool) (c₁ : Fin d) (k : Fin S.coupons) (a f : List Bool)
    (hk : fc k = false) :
    unitsForced fc c₁ [(k, a, f)] = List.replicate (a.count true + 1) none ++ List.replicate (f.count true) none := by
  simp [unitsForced, hk, List.replicate_succ']

/-- **The relation of the local tensors with more variables**, the decoders of the island core reading the listed
readouts in order: a forced local tensor keeps its coupon and carries at least as many variables on each side; a
listed readout keeps its coupon and its source legs, every target leg carrying a variable still carries one, and
the larger one carries a variable on every output its decoder reads. -/
inductive UnitsRef (fc : Fin S.coupons → Bool) : List (WrapUnit S) → List (WrapUnit S) → List (Fin S.coupons × ℕ) →
    Prop
  | nil : UnitsRef fc [] [] []
  | forced {u u' : WrapUnit S} {U U' : List (WrapUnit S)} {D : List (Fin S.coupons × ℕ)} :
      fc u.1 = true → u'.1 = u.1 → u.2.1.count true ≤ u'.2.1.count true → u.2.2.count true ≤ u'.2.2.count true →
      UnitsRef fc U U' D → UnitsRef fc (u :: U) (u' :: U') D
  | readout {k : Fin S.coupons} {a a' f g : List Bool} {U U' : List (WrapUnit S)} {D : List (Fin S.coupons × ℕ)}
      {dk : Fin S.coupons} {m : ℕ} :
      fc k = false → a.count true ≤ a'.count true → f.length = g.length →
      (∀ o, f.getD o false = true → g.getD o false = true) → m ≤ f.length →
      (∀ o < m, g.getD o false = true) → UnitsRef fc U U' D →
      UnitsRef fc ((k, a, f) :: U) ((k, a', g) :: U') ((dk, m) :: D)

theorem islandSitesU_forced_cons (fc : Fin S.coupons → Bool) (c₁ : Fin d) {u : WrapUnit S} (hu : fc u.1 = true)
    (U : List (WrapUnit S)) (D : List (Fin S.coupons × ℕ)) :
    islandSitesU fc c₁ (u :: U) D = catSites ([], unitsForced fc c₁ [u]) (islandSitesU fc c₁ U D) := by
  have := islandSitesU_append fc c₁ [u] U [] D (by simp [readoutUnits, hu])
  simpa [islandSitesU] using this

theorem islandSitesU_readout_cons (fc : Fin S.coupons → Bool) (c₁ : Fin d) {k : Fin S.coupons} (hk : fc k = false)
    (a f : List Bool) (U : List (WrapUnit S)) (dk : Fin S.coupons) (m : ℕ) (D : List (Fin S.coupons × ℕ)) :
    islandSitesU fc c₁ ((k, a, f) :: U) ((dk, m) :: D) =
      catSites (decoderSrc (some (0, (k, a, f))) m, unitsForced fc c₁ [(k, a, f)]) (islandSitesU fc c₁ U D) := by
  have := islandSitesU_append fc c₁ [(k, a, f)] U [(dk, m)] D (by simp [readoutUnits, hk])
  simp only [List.singleton_append] at this
  rw [this]
  congr 1
  simp [islandSitesU, readoutUnits, hk]

theorem SiteRef.forcedBlock (fc : Fin S.coupons → Bool) (c₁ : Fin d) {u u' : WrapUnit S} (he : u'.1 = u.1)
    (ha : u.2.1.count true ≤ u'.2.1.count true) (hf : u.2.2.count true ≤ u'.2.2.count true) :
    ∃ emb, SiteRef (([] : List (Option ℕ)), unitsForced fc c₁ [u]) ([], unitsForced fc c₁ [u']) emb := by
  have e : ∀ v : WrapUnit S, (([] : List (Option ℕ)), unitsForced fc c₁ [v]) =
      catSites (catSites ([], List.replicate (v.2.1.count true) none) ([], [if fc v.1 then some c₁ else none]))
        ([], List.replicate (v.2.2.count true) none) := by
    intro v; simp [unitsForced, catSites, shiftSrc]
  rw [e u, e u', he]
  exact ⟨_, SiteRef.cat (SiteRef.cat (SiteRef.nil_forced ha)
    (SiteRef.ofAllKept _ (fun j i h => by simp at h) (fun o ho => by simp at ho))) (SiteRef.nil_forced hf)⟩

/-- **The island sites refine** along local tensors with more variables. -/
theorem islandSitesU_ref (fc : Fin S.coupons → Bool) (c₁ : Fin d) {U U' : List (WrapUnit S)}
    {D : List (Fin S.coupons × ℕ)} (h : UnitsRef fc U U' D) :
    ∃ emb, SiteRef (islandSitesU fc c₁ U D) (islandSitesU fc c₁ U' D) emb := by
  induction h with
  | nil => exact ⟨id, by simpa [islandSitesU, unitsForced] using SiteRef.nil_forced (d := d) (le_refl 0)⟩
  | @forced u u' U U' D hu he ha hf _ ih =>
      obtain ⟨e, he'⟩ := ih
      obtain ⟨e₀, h₀⟩ := SiteRef.forcedBlock fc c₁ he ha hf
      rw [islandSitesU_forced_cons fc c₁ hu, islandSitesU_forced_cons fc c₁ (by rw [he]; exact hu)]
      exact ⟨_, SiteRef.cat h₀ he'⟩
  | @readout k a a' f g U U' D dk m hk ha hl himp hm hg _ ih =>
      obtain ⟨e, he'⟩ := ih
      rw [islandSitesU_readout_cons fc c₁ hk, islandSitesU_readout_cons fc c₁ hk,
        decoderSrc_readout k a f m hm, decoderSrc_readout k a' g m (by omega),
        unitsForced_readout fc c₁ k a f hk, unitsForced_readout fc c₁ k a' g hk]
      have e1 : ∀ (b l : List Bool), ((some (b.count true) :: shiftSrc (b.count true + 1) (flagSrc (l.take m)),
          List.replicate (b.count true + 1) none ++ List.replicate (l.count true) none) :
            List (Option ℕ) × List (Option (Fin d))) =
          catSites (catSites ([], List.replicate (b.count true) none) ([some 0], [none]))
            (flagSrc (l.take m), List.replicate (l.count true + 0) none) := by
        intro b l; simp [catSites, shiftSrc, List.replicate_succ']
      rw [e1 a f, e1 a' g]
      obtain ⟨eb, hb⟩ := flag_ref (d := d) f g m 0 0 hl himp hm hg le_rfl
      refine ⟨_, SiteRef.cat (SiteRef.cat (SiteRef.cat (SiteRef.nil_forced ha)
        (SiteRef.ofAllKept _ (fun j i hj => ?_) (fun o ho => ?_))) hb) he'⟩
      · cases j <;> simp at hj ⊢; omega
      · simp at ho; simp [ho]

theorem bankSrc_bound (fc : Fin S.coupons → Bool) (u : WrapUnit S) (U : List (WrapUnit S)) :
    ∀ o ∈ bankSrc fc (u :: U), ∃ k, o = some k ∧ k < u.2.1.count true := by
  intro o ho
  simp only [bankSrc] at ho
  split_ifs at ho
  · simp only [List.mem_map, List.mem_filter, List.mem_range] at ho
    obtain ⟨q, ⟨hq, hqf⟩, rfl⟩ := ho
    exact ⟨_, rfl, count_take_lt _ q hqf⟩
  · simp at ho

/-- **The island sites with the bank start refine** along local tensors with more variables behind the same forced
first local tensor. -/
theorem islandSitesB_ref (fc : Fin S.coupons → Bool) (c₁ : Fin d) {c cp c' : SymPlGH.Record.Direct.CExpr S} {u : WrapUnit S}
    {U Up : List (WrapUnit S)} (hw : wrapUnits c = u :: U) (hwp : wrapUnits cp = u :: Up) (hu : fc u.1 = true)
    (h : UnitsRef fc U Up (decoderUnits c')) :
    ∃ emb, SiteRef (islandSitesB fc c₁ c c') (islandSitesB fc c₁ cp c') emb := by
  obtain ⟨e, he⟩ := islandSitesU_ref fc c₁ h
  have h0 : SiteRef (d := d) ([], unitsForced fc c₁ [u]) ([], unitsForced fc c₁ [u]) id :=
    SiteRef.ofAllKept _ (fun j i hj => by simp at hj) (fun o ho => by simp at ho)
  have hc := SiteRef.cat h0 he
  rw [← islandSitesU_forced_cons fc c₁ hu, ← islandSitesU_forced_cons fc c₁ hu] at hc
  unfold islandSitesB
  rw [islandSites_eq_U, islandSites_eq_U, hw, hwp]
  refine ⟨_, SiteRef.prefix hc _ fun o ho => ?_⟩
  obtain ⟨k, rfl, hk⟩ := bankSrc_bound fc u U o ho
  have hl : (unitsForced fc c₁ [u]).length = u.nVars := length_unitsForced_single fc c₁ u
  have hk' : k < u.nVars := by unfold WrapUnit.nVars; omega
  refine ⟨k, rfl, ?_, ?_⟩
  · have := (SiteRef.cat h0 he).embLt
    simp only [catSites, List.length_append] at this ⊢
    rw [islandSitesU_forced_cons fc c₁ hu]
    simp only [catSites, List.length_append]
    omega
  · simp only [SiteRef.catEmb, hl, hk', ↓reduceIte, id]

end SymPlGH.Paper.Section14Record
