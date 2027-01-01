module

public import SymPlGH.Even.Direct.CarriedCover

/-!
# The carried positions of the compiled state are read at variables of their letters

See Section 12. A carried position of a state reads a decorated
letter at a variable of its expression whose kind is that letter or its dual (`KindIn`). The rotations, tensor products
and caps of the elimination keep it (`kindIn_rotKW`, `kindIn_tensorW`, `kindIn_capNodeW`): a read entry of a cap
carries the variable of the entering letter of a read run, one letter, to the leaving letter, the same letter read from
the other end of its ribbon, the letter or its dual (`decoWordAt_one_letter`). So the elimination keeps it
(`kindIn_eliminateW`, `kindIn_closeNodesW`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

variable {L : ExactFieldPresentation} {R : RecordDatum L}

/-! ## Carried positions read at variables of their letters -/

section Kinds

variable (P : DecoProgram) (lo : Letter → Fin R.letters)

/-- **The kind of a variable reads a letter or its dual.** -/
def LetterKindIs (o : Option (Option (Fin R.letters))) (t : DecoLetter) : Prop :=
  o = some (some (lo t.1)) ∨ o = some (some (lo (dualLetter t.1)))

/-- **The carried positions of a state are read at variables of their letters**: every one reads a decorated letter
of the program, and its variable is a reader variable of that letter or of its dual. -/
def LetterKindIn (x : NodeW R) : Prop :=
  ∀ e ∈ x.2.2.2, ∃ t', (decoWordAt P e.2.1.1 e.2.1.2.2)[e.2.1.2.1]? = some t' ∧
    LetterKindIs lo ((CExpr.varKinds x.1)[e.2.2]?) t'

variable {P lo}

/-- A letter with a given kind has a defined kind. -/
theorem LetterKindIs.isSome {o : Option (Option (Fin R.letters))} {t : DecoLetter} (h : LetterKindIs lo o t) :
    ∃ b, o = some (some b) := by
  rcases h with h | h
  · exact ⟨_, h⟩
  · exact ⟨_, h⟩

/-- **A kind reading a letter reads every letter equal to it or to its dual.** -/
theorem LetterKindIs.of_letter {o : Option (Option (Fin R.letters))} {t₁ t₂ : DecoLetter} (h : LetterKindIs lo o t₁)
    (h₂ : t₂.1 = t₁.1 ∨ t₂.1 = dualLetter t₁.1) : LetterKindIs lo o t₂ := by
  have hdd : dualLetter (dualLetter t₁.1) = t₁.1 := by simp [dualLetter]
  unfold LetterKindIs at h ⊢
  rcases h₂ with h₂ | h₂ <;> rw [h₂]
  · exact h
  · rw [hdd]
    exact h.symm

/-- A substitution of the members keeps the carried positions at their variables. -/
theorem kindIn_substW (f : AccTerm → AccTerm) {x : NodeW R} (h : LetterKindIn P lo x) :
    LetterKindIn P lo (substW f x) := by
  intro e he
  simp only [substW, List.mem_map] at he
  obtain ⟨e', he', rfl⟩ := he
  exact h e' he'

/-- A tensor product keeps the carried positions at their variables. -/
theorem kindIn_tensorW {x y : NodeW R} (hx : LetterKindIn P lo x) (hy : LetterKindIn P lo y) :
    LetterKindIn P lo (tensorW x y) := by
  intro e he
  simp only [tensorW, List.mem_append] at he
  rcases he with he | he
  · obtain ⟨t', ht', hk⟩ := hx e he
    obtain ⟨b, hb⟩ := hk.isSome
    have hlt : e.2.2 < (CExpr.varKinds x.1).length := (List.getElem?_eq_some_iff.mp hb).1
    refine ⟨t', ht', ?_⟩
    simp only [tensorW, CExpr.varKinds]
    rw [List.getElem?_append_left hlt]
    exact hk
  · simp only [shiftCarried, List.mem_map] at he
    obtain ⟨e', he', rfl⟩ := he
    obtain ⟨t', ht', hk⟩ := hy e' he'
    refine ⟨t', ht', ?_⟩
    simp only [tensorW, CExpr.varKinds]
    rw [List.getElem?_append_right (by omega)]
    simpa using hk

variable (segs : ℕ → List (ℕ × Bool)) (e0 : ℕ) (addr : ℕ → ℕ) (ent : ℕ × Bool → List Bool)

/-- A rotation keeps the carried positions at their variables. -/
theorem kindIn_rotNodeW (p : ℕ × Bool) (row : List (ℕ × Bool)) {x : NodeW R} (h : LetterKindIn P lo x) :
    LetterKindIn P lo (rotNodeW segs e0 addr p row x) := by
  intro e he
  obtain ⟨t', ht', hk⟩ := h e he
  refine ⟨t', ht', ?_⟩
  rw [rotNodeW_fst, varKinds_rotNode]
  exact hk

/-- Rotations keep the carried positions at their variables. -/
theorem kindIn_rotKW : ∀ (k : ℕ) (s : List (ℕ × Bool) × NodeW R), LetterKindIn P lo s.2 →
    LetterKindIn P lo (rotKW segs e0 addr k s).2
  | 0, _, h => h
  | _ + 1, ([], _), h => h
  | k + 1, (p :: row, _), h => kindIn_rotKW k _ (kindIn_rotNodeW segs e0 addr p row h)

/-- **A one-letter word read from the other end reads the same letter or its dual.** -/
theorem decoWordAt_one_letter {h : ℕ} (hl : P.len h = 1) (b b' : Bool) {t₁ : DecoLetter}
    (h₁ : (decoWordAt P h b)[0]? = some t₁) :
    ∃ t₂, (decoWordAt P h b')[0]? = some t₂ ∧ (t₂.1 = t₁.1 ∨ t₂.1 = dualLetter t₁.1) := by
  obtain ⟨u, hu⟩ := List.length_eq_one_iff.mp hl
  have hw : P.word h = [u] := hu
  have hdd : ∀ x : Letter, dualLetter (dualLetter x) = x := fun x => by simp [dualLetter]
  cases b <;> cases b' <;> simp only [decoWordAt, hw, List.reverse_singleton, List.map_cons, List.map_nil,
    List.getElem?_cons_zero, Option.some.injEq, Bool.false_eq_true, ite_false, ite_true] at h₁ ⊢ <;> subst h₁
  · exact ⟨_, rfl, Or.inl rfl⟩
  · exact ⟨_, rfl, Or.inr (hdd u.1).symm⟩
  · exact ⟨_, rfl, Or.inr rfl⟩
  · exact ⟨_, rfl, Or.inl rfl⟩

/-- **A cap keeps the carried positions at their variables** (Lemma 14.34), when the runs of its two
ports are those of their segments and a pair of runs with a read entry is one letter: the read entry carries the
variable of the entry at the entering letter to the leaving letter, the same letter or its dual read from the other end
of the ribbon. -/
theorem kindIn_capNodeW (p' : ℕ × Bool) (row row' : List (ℕ × Bool)) {x : NodeW R}
    (hl : List.Forall₂ (fun q ms => ms.length = (segs q.1).length) ((p'.1, !p'.2) :: p' :: row') x.2.1)
    (hcr : CapReads P segs ent p' x) (h : LetterKindIn P lo x) :
    LetterKindIn P lo (capNodeW segs e0 addr ent p' row x) := by
  obtain ⟨ms0, ms1, rest, hxm, l0, l1⟩ : ∃ ms0 ms1 rest, x.2.1 = ms0 :: ms1 :: rest ∧
      ms0.length = (segs p'.1).length ∧ ms1.length = (segs p'.1).length := by
    cases h' : x.2.1 with
    | nil => rw [h'] at hl; cases hl
    | cons a u =>
        cases u with
        | nil => rw [h'] at hl; cases hl with | cons _ b => cases b
        | cons a' rest =>
            rw [h'] at hl
            cases hl with | cons c1 b => cases b with | cons c2 _ => exact ⟨a, a', rest, rfl, c1, c2⟩
  have h0 : x.2.1.headD [] = ms0 := by rw [hxm]; rfl
  have h1 : (x.2.1.drop 1).headD [] = ms1 := by rw [hxm]; rfl
  have hk : CExpr.varKinds (capNodeW segs e0 addr ent p' row x).1 = CExpr.varKinds x.1 :=
    varKinds_capNode e0 addr p' row x.1
  intro e he
  obtain ⟨e', he', hee⟩ : ∃ e' ∈ x.2.2.2 ++ readEntries segs ent p' x, e'.2 = e.2 := by
    simp only [capNodeW, substW, List.mem_map] at he
    obtain ⟨e', he', rfl⟩ := he
    exact ⟨e', he', rfl⟩
  rw [hk, ← hee]
  rcases List.mem_append.mp he' with he' | he'
  · exact h e' he'
  -- a read entry: the variable of the entry at the entering letter, at the leaving letter
  obtain ⟨i, hi, hie⟩ := List.mem_filterMap.mp he'
  have hi' : i < (x.2.1.headD []).length := List.mem_range.mp hi
  obtain ⟨t, ht, a, b, cE, cL, htc, rfl, hcase⟩ := readEntry_spec segs ent hie
  obtain ⟨t', ht', hkt⟩ := h t ht
  have hone := (hcr i hi').1 (by rw [hie]; rfl)
  have hiS : i < (segs p'.1).length := by rw [← l0, ← h0]; exact hi'
  have hpair := portSegsW_pair segs p' hiS
  have hlen1 : ((x.2.1.drop 1).headD []).length = (segs p'.1).length := by rw [h1, l1]
  have hA : (runLetterW segs (p'.1, !p'.2) i).1 =
      ((portSegsW segs p').getD ((segs p'.1).length - 1 - i) (0, false)).1 := by
    simp only [runLetterW, hpair]
  have hB : (runLetterW segs p' (((x.2.1.drop 1).headD []).length - 1 - i)).1 =
      ((portSegsW segs p').getD ((segs p'.1).length - 1 - i) (0, false)).1 := by
    simp only [runLetterW, hlen1]
  rw [hpair] at hone
  obtain ⟨hE1, hL1⟩ : cE.1 = ((portSegsW segs p').getD ((segs p'.1).length - 1 - i) (0, false)).1 ∧
      cL.1 = ((portSegsW segs p').getD ((segs p'.1).length - 1 - i) (0, false)).1 := by
    rcases hcase with ⟨-, -, rfl, rfl⟩ | ⟨-, -, rfl, rfl⟩
    · exact ⟨hA, hB⟩
    · exact ⟨hB, hA⟩
  obtain ⟨hE2, hL2⟩ : cE.2.1 = 0 ∧ cL.2.1 = 0 := by
    rcases hcase with ⟨-, -, rfl, rfl⟩ | ⟨-, -, rfl, rfl⟩ <;> exact ⟨rfl, rfl⟩
  rw [htc, hE1, hE2] at ht'
  obtain ⟨t₂, ht₂, hl₂⟩ := decoWordAt_one_letter hone cE.2.2 cL.2.2 ht'
  refine ⟨t₂, ?_, hkt.of_letter hl₂⟩
  show (decoWordAt P cL.1 cL.2.2)[cL.2.1]? = some t₂
  rw [hL1, hL2]
  exact ht₂

variable (rd : ℕ × Bool → List Bool)
  (mE : ∀ e b, ∀ i < (segs e).length,
    (ent (e, b)).getD ((segs e).length - 1 - i) false = !(ent (e, !b)).getD i false)

include mE in
/-- **One step of the elimination keeps the carried positions covered**, with the runs counted and the read runs
listed. -/
theorem kindIn_elimStepW (nodes : List (List (ℕ × Bool) × NodeW R))
    (h : ∀ n ∈ nodes, Lens segs n ∧ ReadsListed P segs ent rd n ∧ LetterKindIn P lo n.2)
    (hag : AgreeStepR segs e0 addr ent rd nodes) :
    ∀ n ∈ elimStepW segs e0 addr ent nodes, Lens segs n ∧ ReadsListed P segs ent rd n ∧ LetterKindIn P lo n.2 := by
  obtain ⟨hstep, hLR⟩ := reads_elimStepW P segs ent rd e0 addr mE nodes
    (fun n hn => ⟨(h n hn).1, (h n hn).2.1⟩) hag
  intro n hn
  refine ⟨(hLR n hn).1, (hLR n hn).2, ?_⟩
  unfold AgreeStep at hstep
  unfold elimStepW at hn
  rcases hf : fuseSplit nodes with _ | ⟨p, x, y, rest⟩
  · simp only [hf] at hstep hn
    rcases hc : capSplit nodes with _ | ⟨p, x, rest⟩
    · simp only [hc] at hn
      exact (h n hn).2.2
    · simp only [hc] at hstep hn
      obtain ⟨perm, hp, hadj⟩ := capSplit_spec hc
      obtain ⟨R', hR'⟩ := rotate_of_adjacentIn hp hadj
      have hx := h x (perm.symm.subset List.mem_cons_self)
      rcases List.mem_cons.mp hn with rfl | hn
      · set t := rotKW segs e0 addr (x.1.idxOf (p.1, p.2)) x with ht
        have lt : Lens segs t := lens_rotKW segs e0 addr _ _ hx.1
        have hrow' : t.1 = ((p.1, !p.2).1, !(p.1, !p.2).2) :: (p.1, !p.2) :: t.1.drop 2 := by
          rw [ht, rotKW_fst, hR', Bool.not_not]
          rfl
        have lt' : List.Forall₂ (fun q ms => ms.length = (segs q.1).length)
            (((p.1, !p.2).1, !(p.1, !p.2).2) :: (p.1, !p.2) :: t.1.drop 2) t.2.2.1 := by
          have := lt
          unfold Lens at this
          rwa [hrow'] at this
        exact kindIn_capNodeW segs e0 addr ent (p.1, !p.2) (t.1.drop 2) (t.1.drop 2) lt' hstep.2
          (kindIn_rotKW segs e0 addr _ _ hx.2.2)
      · exact (h n (perm.symm.subset (List.mem_cons_of_mem _ hn))).2.2
  · simp only [hf] at hstep hn
    obtain ⟨perm, hp, hq⟩ := fuseSplit_spec hf
    have hx := h x (perm.symm.subset List.mem_cons_self)
    have hy := h y (perm.symm.subset (List.mem_cons_of_mem _ List.mem_cons_self))
    rcases List.mem_cons.mp hn with rfl | hn
    · set x' := rotKW segs e0 addr (x.1.idxOf (p.1, p.2) + 1) x with hx'
      set y' := rotKW segs e0 addr (y.1.idxOf (p.1, !p.2)) y with hy'
      set t := rotKW segs e0 addr (x'.1.length - 1) (x'.1 ++ y'.1, tensorW x'.2 y'.2) with ht
      have lt : Lens segs t := lens_rotKW segs e0 addr _ _
        (lens_tensor segs (lens_rotKW segs e0 addr _ x hx.1) (lens_rotKW segs e0 addr _ y hy.1))
      have hrow : t.1 = (p.1, p.2) :: (p.1, !p.2) :: t.1.drop 2 := by
        rw [ht, rotKW_fst, hx', hy', rotKW_fst, rotKW_fst, fuse_row hp hq]
        rfl
      have hrow' : t.1 = ((p.1, !p.2).1, !(p.1, !p.2).2) :: (p.1, !p.2) :: t.1.drop 2 := by
        rw [Bool.not_not]
        exact hrow
      have lt' : List.Forall₂ (fun q ms => ms.length = (segs q.1).length)
          (((p.1, !p.2).1, !(p.1, !p.2).2) :: (p.1, !p.2) :: t.1.drop 2) t.2.2.1 := by
        have := lt
        unfold Lens at this
        rwa [hrow'] at this
      exact kindIn_capNodeW segs e0 addr ent (p.1, !p.2) (t.1.drop 2) (t.1.drop 2) lt' hstep.2
        (kindIn_rotKW segs e0 addr _ _ (kindIn_tensorW (kindIn_rotKW segs e0 addr _ _ hx.2.2)
          (kindIn_rotKW segs e0 addr _ _ hy.2.2)))
    · exact (h n (perm.symm.subset (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hn)))).2.2

include mE in
/-- **The elimination keeps the carried positions covered**, with the runs counted and the read runs listed, when the
paired runs at its caps agree or start a strand at its read. -/
theorem kindIn_eliminateW : ∀ (k : ℕ) (nodes : List (List (ℕ × Bool) × NodeW R)),
    (∀ n ∈ nodes, Lens segs n ∧ ReadsListed P segs ent rd n ∧ LetterKindIn P lo n.2) →
    AgreeAllR segs e0 addr ent rd k nodes →
    ∀ n ∈ eliminateW segs e0 addr ent k nodes, Lens segs n ∧ ReadsListed P segs ent rd n ∧ LetterKindIn P lo n.2
  | 0, _, h, _ => h
  | k + 1, nodes, h, ⟨a, a'⟩ => kindIn_eliminateW k _ (kindIn_elimStepW segs e0 addr ent rd mE nodes h a) a'

/-- **The closure keeps the carried positions covered.** -/
theorem kindIn_closeNodesW : ∀ nodes : List (List (ℕ × Bool) × NodeW R), (∀ n ∈ nodes, LetterKindIn P lo n.2) →
    LetterKindIn P lo (closeNodesW e0 nodes)
  | [], _ => by
      intro e he
      simp [closeNodesW] at he
  | x :: rest, h => kindIn_tensorW (h x List.mem_cons_self)
      (kindIn_closeNodesW rest fun n hn => h n (List.mem_cons_of_mem _ hn))

end Kinds

/-! ## The compiled state -/

section Final

variable {K : Type} [Field K] [StarRing K]
  (X : CompressedExpansion R.signature) (NT : NodeTables R.signature) (T : ReplayTable K)
  (progOf : MacroState → DecoProgram) (addrOf raOf : MacroState → ℕ → ℕ) (capOf : MacroState → ℕ → CExpr R.signature)
  (segsOf : MacroState → ℕ → List (ℕ × Bool)) (entOf : MacroState → ℕ × Bool → List Bool)
  (nodePorts : MacroState → MacroVertex → List (List AccTerm))
  (nodeTurns : MacroState → MacroVertex → List (ℕ × DecoSel R AccTerm))
  (nodeCarried : MacroState → MacroVertex → List (AccTerm × (ℕ × ℕ × Bool) × ℕ))
  (nodeMarks : MacroState → MacroVertex → StartMarks)
  (rr : MacroState → ℕ × Bool → ℕ → ℕ) (rdOf : MacroState → ℕ × Bool → List Bool)

/-- **The carried positions of the compiled state of a terminal state are read at variables of their letters**
(Section 12)
when those of its nodes are: from the nodes ranked up to their read runs and with their read runs listed, the flags of
the two ends of every segment opposite, their ranks equal, and one flag per segment. -/
theorem kindIn_finalW (p : MacroState) (lo : Letter → Fin R.letters)
    (lens : ∀ v ∈ p.1.2.2, List.Forall₂ (fun q ms => ms.length = (segsOf p q.1).length) v.2 (nodePorts p v))
    (hrank : ∀ v ∈ p.1.2.2, NodeRankAbsR (entOf p) (rr p) (segsOf p) (rdOf p) v.2 (nodePorts p v))
    (hreads : ∀ v ∈ p.1.2.2, ReadsListed (compressDeco progOf addrOf p) (segsOf p) (entOf p) (rdOf p)
      (v.2, nodeW X NT T progOf addrOf raOf capOf nodePorts nodeTurns nodeCarried p v))
    (mE : ∀ e b, ∀ i < (segsOf p e).length,
      (entOf p (e, b)).getD ((segsOf p e).length - 1 - i) false = !(entOf p (e, !b)).getD i false)
    (mR : ∀ e b, ∀ i < (segsOf p e).length, rr p (e, b) ((segsOf p e).length - 1 - i) = rr p (e, !b) i)
    (entLen : ∀ q, (entOf p q).length = (segsOf p q.1).length)
    (hcov : ∀ v ∈ p.1.2.2, LetterKindIn (compressDeco progOf addrOf p) lo
      (nodeW X NT T progOf addrOf raOf capOf nodePorts nodeTurns nodeCarried p v)) :
    LetterKindIn (compressDeco progOf addrOf p) lo
      (finalW X NT T progOf addrOf raOf capOf segsOf entOf nodePorts nodeTurns nodeCarried p) := by
  have hagR : AgreeAllR (segsOf p) (progOf p).length (addrOf p) (entOf p) (rdOf p) p.1.ribbonNames.length
      (stateNodesW X NT T progOf addrOf raOf capOf nodePorts nodeTurns nodeCarried p) := by
    refine agreeAll_of_rank (entOf p) (rdOf p) (fun g => rankFrom (runCount nodePorts p)
      (fun v j => (runRanks (rr p) (segsOf p) v.2).getD j 0) 0 p.1.2.2 g) (rr p) (segsOf p) (progOf p).length
      (addrOf p) mE mR entLen _ _ ?_
    refine (nInv_nodesFrom X NT T progOf addrOf raOf capOf nodePorts nodeTurns nodeCarried (entOf p) (rdOf p) (rr p)
      (segsOf p) p (fun v j => (runRanks (rr p) (segsOf p) v.2).getD j 0) 0 p.1.2.2 fun v hv => ?_).1
    have lv := lens v hv
    obtain ⟨rk, bd⟩ := nodeRank_rankInv (entOf p) (rr p) (segsOf p) (rdOf p)
      (x := nodeW X NT T progOf addrOf raOf capOf nodePorts nodeTurns nodeCarried p v) lv (hrank v hv)
    have hcnt : runTotal (segsOf p) v.2 = runCount nodePorts p v := sum_lens (segsOf p) lv
    exact ⟨lv, rk, fun ms hms m hm f hf => hcnt ▸ bd ms hms m hm f hf⟩
  refine kindIn_closeNodesW (progOf p).length _ fun n hn => ?_
  refine (kindIn_eliminateW (segsOf p) (progOf p).length (addrOf p) (entOf p) (rdOf p) mE _ _ (fun n hn => ?_)
    hagR n hn).2.2
  obtain ⟨v, hv, b, rfl⟩ := mem_nodesFrom X NT T progOf addrOf raOf capOf nodePorts nodeTurns nodeCarried p 0 _ n hn
  exact ⟨forall₂_map_runs (segsOf p) _ (lens v hv), readsListed_shiftFrame _ _ _ _ b (hreads v hv),
    kindIn_substW _ (hcov v hv)⟩

end Final

end SymPlGH.Record.Direct
