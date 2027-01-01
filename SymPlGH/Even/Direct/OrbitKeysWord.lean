module

public import SymPlGH.Even.Direct.OrbitKeysOwnerReps
public import SymPlGH.Even.Direct.CompactTerminal
public import SymPlGH.Even.Direct.CircleCutsComp

/-!
# The straight-line program of the keys of the recipe words

Lemma 14.34.

For an owner, the keys of the least coordinates of its cut band system are the segments of its ports below the length
of its target and the copies of its letters above (`ownerKeyAt`); at the number of the least letter of a strand this is
the key of that letter (`ownerKeyAt_leastIdx`), and with the port places of the owner among the port places of the
state and the intervals of copies of the letters of its words these keys are read by the sources (`owner_src_facts`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct.OrbitKeys

open SymPlGH SymPlGH.NativeOwner SymPlGH.Record.Direct SymPlGH.Algorithm.Bands SymPlGH.Record.Direct.KeyRuns

/-! ## The keys of the least coordinates of an owner -/

/-- **The keys of the least coordinates of an owner**: below the length of its target the segment of its port there,
above it the copy of its letter there. -/
def ownerKeyAt (p : MacroState) (v : MacroVertex) (r : SymPlGH.Record.Direct.Expr) (μ : ℕ) : ℕ × Bool :=
  if μ < (r.tgtPos p.1.1).length then
    (((portSegsZero p v).getD μ (0, false, false, 0)).1, ((portSegsZero p v).getD μ (0, false, false, 0)).2.1)
  else (chainOccs p ((Expr.positions p.1.1 r).getD (μ - (r.tgtPos p.1.1).length) (0, 0)).1).getD
    ((Expr.positions p.1.1 r).getD (μ - (r.tgtPos p.1.1).length) (0, 0)).2 (0, false)

variable {listOne : ℕ → Bool} {tsrc : ℕ → ℕ → ℕ → ℕ → Option ℕ} {p : MacroState} {v : MacroVertex}
  {r : SymPlGH.Record.Direct.Expr}

/-- **At the number of the least letter of a strand the key is the key of that letter.** -/
theorem ownerKeyAt_leastIdx {x : ℕ × ℕ} (hx : x ∈ Expr.positions p.1.1 r) :
    ownerKeyAt p v r (leastIdx listOne tsrc p.1.1 r x) = srcKey listOne tsrc p v r x := by
  unfold leastIdx srcKey ownerKeyAt
  cases hp : portIndex listOne tsrc p.1.1 r x with
  | some k =>
      obtain ⟨y, b, hk, -⟩ := portIndex_some hp
      have hkL := (List.getElem?_eq_some_iff.mp hk).1
      simp only [hkL, ↓reduceIte]
  | none =>
      have hmem := (strandRep_spec (listOne := listOne) (tsrc := tsrc) hx).1
      have hlt : (Expr.positions p.1.1 r).idxOf (strandRep listOne tsrc p.1.1 r x) < (Expr.positions p.1.1 r).length :=
        List.idxOf_lt_length_iff.mpr hmem
      have hg : (Expr.positions p.1.1 r).getD ((Expr.positions p.1.1 r).idxOf (strandRep listOne tsrc p.1.1 r x))
          (0, 0) = strandRep listOne tsrc p.1.1 r x := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some, List.getElem_idxOf hlt]
      simp only [show ¬ (r.tgtPos p.1.1).length + (Expr.positions p.1.1 r).idxOf (strandRep listOne tsrc p.1.1 r x) <
        (r.tgtPos p.1.1).length by omega, ↓reduceIte, Nat.add_sub_cancel_left, hg]

/-- **The ports of an owner are as many as the places of its target.** -/
theorem length_portSegsZero (hF : SegFacts listOne tsrc p) (hv : v ∈ p.1.2.2) (hrv : v.1 = .inr r) :
    (portSegsZero p v).length = (r.tgtPos p.1.1).length := by
  obtain ⟨hL, -, hT⟩ := ownerLab_spec hF hv hrv
  have h1 := congrArg List.length (portLabels_eq_portSegsZero hF.wf hv)
  rw [List.length_map, ← hT, length_lblTgt hL, length_tgt_eq] at h1
  exact h1.symm

/-- **The sources read the keys of the least coordinates of an owner**, for the port places of the owner from `pb`
among the port places of the state, the recipe words of the owner being recipe words of the state. -/
theorem owner_src_facts (hF : SegFacts listOne tsrc p) (hv : v ∈ p.1.2.2) (hrv : v.1 = .inr r) {pb : ℕ}
    (hpb : ∀ i < (portSegsZero p v).length,
      (portKeysOf p)[pb + i]? = ((portSegsZero p v)[i]?).map fun s => (s.1, s.2.1))
    (hrec : ∀ a ∈ r.addresses, a ∈ recipeAddrs p) :
    SrcFacts (portKeysOf p) pb (r.tgtPos p.1.1).length (Expr.positions p.1.1 r).length
      (blocksFrom p.1.1 0 r.addresses) (ownerKeyAt p v r) (repKeys p) where
  ports i hi := by
    rw [← length_portSegsZero hF hv hrv] at hi
    rw [hpb i hi, List.getElem?_eq_getElem hi, Option.map_some]
    unfold ownerKeyAt
    rw [ite_eq_left (by rw [← length_portSegsZero hF hv hrv]; exact hi), List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem hi, Option.getD_some]
  reps lo hi hhi := by
    have hcp : ∀ a ∈ r.addresses, (chainOccs p a).length = (p.1.1.word a).length :=
      fun a ha => length_chainOccs p (hrec a ha)
    rw [show repKeys p (repIvs (blocksFrom p.1.1 0 r.addresses) lo hi) = (repIvs (blocksFrom p.1.1 0 r.addresses)
      lo hi).flatMap (fun r => ((chainOccs p r.1).drop r.2.1).take r.2.2) from rfl,
      repIvs_spec p.1.1 (chainOccs p) (0, false) 0 r.addresses hcp lo hi (Nat.zero_le _), blockLetters_blocksFrom,
      Nat.sub_zero]
    have hhi' : hi ≤ (r.addresses.flatMap (Expr.posWord p.1.1)).length := hhi
    have hlen : ((((r.addresses.flatMap (Expr.posWord p.1.1)).drop lo).take (hi - lo)).map
        fun y => (chainOccs p y.1).getD y.2 (0, false)).length =
        ((List.range (hi - lo)).map fun i => ownerKeyAt p v r ((r.tgtPos p.1.1).length + lo + i)).length := by
      simp only [List.length_map, List.length_take, List.length_drop, List.length_range]
      omega
    refine List.ext_getElem hlen fun i h1 h2 => ?_
    have hi' : i < hi - lo := by simpa using h2
    have hpos : lo + i < (Expr.positions p.1.1 r).length := by
      have : lo + i < (r.addresses.flatMap (Expr.posWord p.1.1)).length := by omega
      exact this
    simp only [List.getElem_map, List.getElem_take, List.getElem_drop, List.getElem_range, ownerKeyAt]
    have hg : (Expr.positions p.1.1 r).getD (lo + i) (0, 0) = (r.addresses.flatMap (Expr.posWord p.1.1))[lo + i] := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hpos, Option.getD_some]
      rfl
    rw [ite_eq_right (by omega), show (r.tgtPos p.1.1).length + lo + i - (r.tgtPos p.1.1).length = lo + i by omega,
      hg]
    rfl
  count lo hi hhi := by
    refine repLen_repIvs p.1.1 0 r.addresses (Nat.zero_le _) ?_
    have hl := length_blockLetters p.1.1 0 r.addresses
    rw [blockLetters_blocksFrom] at hl
    rw [Nat.zero_add, ← hl]
    exact hhi
  add a b := by simp [repKeys]
  nil := rfl

/-! ## The nodes of an owner -/

/-- **The cuts of the circles inside an owner recipe**, no letter set apart. -/
def ownerCuts (listOne : ℕ → Bool) (tsrc : ℕ → ℕ → ℕ → ℕ → Option ℕ) (ws : WordProgram)
    (r : SymPlGH.Record.Direct.Expr) : List (ℕ × ℕ) :=
  Expr.circleCutsOf ws listOne tsrc noRail r

/-- **The cut band system of an owner.** -/
def ownerSys (listOne : ℕ → Bool) (tsrc : ℕ → ℕ → ℕ → ℕ → Option ℕ) (TP : TablePieces listOne tsrc)
    (ws : WordProgram) (r : SymPlGH.Record.Direct.Expr) : System Bool :=
  cutSys (extWords ws r) TP (extRecipe ws r) (ownerCuts listOne tsrc ws r)

/-- **One root**: the subword of the keys of the states of the letters of a word. -/
def rootStep (L root : ℕ) (acc : List KNode × List (ℕ × ℕ)) (b : ℕ × ℕ × ℕ) : List KNode × List (ℕ × ℕ) :=
  (acc.1 ++ [KNode.sub root (L + b.2.1) b.2.2], acc.2 ++ [(b.1, acc.1.length)])

/-- Folding the root step appends one sub node and one representative per block. -/
theorem foldl_rootStep (L root : ℕ) : ∀ (bl : List (ℕ × ℕ × ℕ)) (acc : List KNode × List (ℕ × ℕ)),
    bl.foldl (rootStep L root) acc = (acc.1 ++ bl.map (fun b => KNode.sub root (L + b.2.1) b.2.2),
      acc.2 ++ bl.mapIdx (fun t b => (b.1, acc.1.length + t)))
  | [], acc => by simp
  | b :: bl, acc => by
      rw [List.foldl_cons, foldl_rootStep L root bl]
      simp only [rootStep, List.length_append, List.length_singleton, List.map_cons, List.append_assoc,
        List.singleton_append, List.mapIdx_cons, Nat.add_zero, Prod.mk.injEq, true_and]
      congr 2
      congr 1
      funext t b'
      congr 1
      omega

/-- **The key words of subwords of one node**, appended. -/
theorem kw_subs {P Rk : List (ℕ × Bool)} (ns0 : List KNode) {root : ℕ} (hroot : root < ns0.length)
    (qs : List (ℕ × ℕ)) {t : ℕ} (ht : t < qs.length) :
    kw P Rk (ns0 ++ qs.map (fun q => KNode.sub root q.1 q.2)) (ns0.length + t) =
      ((kw P Rk ns0 root).drop qs[t].1).take qs[t].2 := by
  have hsplit : qs.map (fun q => KNode.sub root q.1 q.2) = (qs.take t).map (fun q => KNode.sub root q.1 q.2) ++
      [KNode.sub root qs[t].1 qs[t].2] ++ (qs.drop (t + 1)).map (fun q => KNode.sub root q.1 q.2) := by
    conv_lhs => rw [← List.take_append_drop t qs, List.drop_eq_getElem_cons ht]
    rw [List.map_append, List.map_cons, List.append_assoc, List.singleton_append]
  have hlen : (ns0 ++ (qs.take t).map (fun q => KNode.sub root q.1 q.2)).length = ns0.length + t := by
    simp only [List.length_append, List.length_map, List.length_take]
    omega
  rw [hsplit, ← List.append_assoc, ← List.append_assoc,
    kw_append _ _ (by rw [List.length_append, hlen]; simp), ← hlen, kw_snoc]
  simp only [readKNode, getD_slpReadsOf]
  rw [kw_append _ _ hroot]

/-- The state of a letter of a word of an owner: the length of its target, the letters before its word, its place. -/
theorem stateCoord_block (h : AddrsIn p.1.1 r) (hnd : r.addresses.Nodup) {b : ℕ × ℕ × ℕ}
    (hb : b ∈ blocksFrom p.1.1 0 r.addresses) {j : ℕ} (hj : j < b.2.2) :
    (b.1, j) ∈ Expr.positions p.1.1 r ∧
      Expr.stateCoord (extWords p.1.1 r) noRail (extRecipe p.1.1 r) (((b.1, j), false), false) =
        (r.tgtPos p.1.1).length + b.2.1 + j := by
  have hget := blockLetters_getElem? p.1.1 0 r.addresses hb j hj
  rw [blockLetters_blocksFrom, Nat.sub_zero] at hget
  have hmem : (b.1, j) ∈ Expr.positions p.1.1 r := List.mem_of_getElem? hget
  refine ⟨hmem, ?_⟩
  have hnd' : (Expr.positions p.1.1 r).Nodup := by
    have := Expr.nodup_retained (ws := p.1.1) (rail := noRail) hnd
    rwa [retained_noRail] at this
  have hlt := (List.getElem?_eq_some_iff.mp hget).1
  have hidx : (Expr.positions p.1.1 r).idxOf (b.1, j) = b.2.1 + j := by
    have e := idxOf_getElem_of_nodup hnd' hlt
    have e2 : (Expr.positions p.1.1 r)[b.2.1 + j]'hlt = (b.1, j) := (List.getElem?_eq_some_iff.mp hget).2
    rwa [e2] at e
  simp only [Expr.stateCoord, Expr.endCoord, Bool.false_eq_true, ↓reduceIte, Nat.zero_add, retained_noRail]
  rw [idxOf_ext_rec h hmem, hidx, Nat.add_assoc]

/-- **The nodes of the keys of an owner**: the records of its cut band system written from an empty pair, then one
node per word of its recipe reading the keys of the states of its letters; with the intervals of copies so far and
the roots of its words. -/
def ownerNodes (listOne : ℕ → Bool) (tsrc : ℕ → ℕ → ℕ → ℕ → Option ℕ) (TP : TablePieces listOne tsrc) (p : MacroState)
    (pb : ℕ) (r : SymPlGH.Record.Direct.Expr) (ns : List KNode) (reps : List (ℕ × ℕ × ℕ)) :
    List KNode × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  let S := ownerSys listOne tsrc TP p.1.1 r
  let st := (runRecordsF S).1.foldl (recStep pb (r.tgtPos p.1.1).length (blocksFrom p.1.1 0 r.addresses)
    (bitOf (runRecordsF S).2)) ((pairEmpty ns).1, reps, 0, (pairEmpty ns).2)
  let rt := (blocksFrom p.1.1 0 r.addresses).foldl (rootStep (r.tgtPos p.1.1).length st.2.2.2.1) (st.1, [])
  (rt.1, st.2.1, rt.2)

/-- The first components of the blocks are the addresses. -/
theorem map_fst_blocksFrom (ws : WordProgram) : ∀ (base : ℕ) (as : List ℕ), (blocksFrom ws base as).map Prod.fst = as
  | _, [] => rfl
  | base, a :: as => by simp [blocksFrom, map_fst_blocksFrom ws _ as]

/-- Pairing the first components with indexed values keeps them. -/
theorem map_fst_mapIdx {α : Type} (l : List (ℕ × α)) (g : ℕ → ℕ) :
    (l.mapIdx fun t b => (b.1, g t)).map Prod.fst = l.map Prod.fst := by
  refine List.ext_getElem (by simp) fun i h1 h2 => ?_
  simp

/-- **The nodes of an owner read the keys of its words** (Lemma 14.34): appended to nodes holding the sources, they keep
the nodes and the intervals of copies so far, every word of the recipe has a root reading the keys of its letters, and
every new interval of copies lies in a word of the recipe, each of its letters keyed by its own copy. -/
theorem ownerNodes_ok (TP : TablePieces listOne tsrc) (hF : SegFacts listOne tsrc p) (hv : v ∈ p.1.2.2)
    (hrv : v.1 = .inr r) (h : AddrsIn p.1.1 r) (hr : r.CircleTyped p.1.1 listOne tsrc)
    (hrec : ∀ a ∈ r.addresses, a ∈ recipeAddrs p) {pb : ℕ}
    (hpb : ∀ i < (portSegsZero p v).length,
      (portKeysOf p)[pb + i]? = ((portSegsZero p v)[i]?).map fun s => (s.1, s.2.1))
    {Rk : List (ℕ × Bool)} {ns : List KNode} {reps : List (ℕ × ℕ × ℕ)}
    (hpo : PairOK (portKeysOf p) Rk ns (0, 1) (portKeysOf p)) (hro : PairOK (portKeysOf p) Rk ns (2, 3) Rk)
    (hcnt : (repKeys p reps).length = repLen reps)
    (hRk : ∃ rest, Rk = repKeys p (ownerNodes listOne tsrc TP p pb r ns reps).2.1 ++ rest) :
    (∃ e, (ownerNodes listOne tsrc TP p pb r ns reps).1 = ns ++ e) ∧
      (∃ e, (ownerNodes listOne tsrc TP p pb r ns reps).2.1 = reps ++ e) ∧
      (repKeys p (ownerNodes listOne tsrc TP p pb r ns reps).2.1).length =
        repLen (ownerNodes listOne tsrc TP p pb r ns reps).2.1 ∧
      (ownerNodes listOne tsrc TP p pb r ns reps).2.2.map Prod.fst = r.addresses ∧
      (∀ wi ∈ (ownerNodes listOne tsrc TP p pb r ns reps).2.2,
        wi.2 < (ownerNodes listOne tsrc TP p pb r ns reps).1.length ∧
        kw (portKeysOf p) Rk (ownerNodes listOne tsrc TP p pb r ns reps).1 wi.2 =
          (Expr.posWord p.1.1 wi.1).map (termKey listOne tsrc p v r)) ∧
      ∀ iv ∈ (ownerNodes listOne tsrc TP p pb r ns reps).2.1, iv ∈ reps ∨
        (iv.1 ∈ r.addresses ∧ iv.2.1 + iv.2.2 ≤ (p.1.1.word iv.1).length ∧
          ∀ i, iv.2.1 ≤ i → i < iv.2.1 + iv.2.2 →
            termKey listOne tsrc p v r (iv.1, i) = (chainOccs p iv.1).getD i (0, false)) := by
  set S := ownerSys listOne tsrc TP p.1.1 r with hSdef
  set L := (r.tgtPos p.1.1).length with hL
  set bl := blocksFrom p.1.1 0 r.addresses with hbl
  set kA := ownerKeyAt p v r with hkA
  have hS := owner_src_facts hF hv hrv hpb hrec
  have hnd := hr.nodup
  have hc := cutsOK_circleCutsOf (ws := p.1.1) (listOne := listOne) (tsrc := tsrc) hnd
  have hcnd : (ownerCuts listOne tsrc p.1.1 r).Nodup :=
    (Expr.nodup_capLetters p.1.1 noRail hnd).filter _
  have hE := pairEmpty_ok (P := portKeysOf p) (Rk := Rk) ns
  have hEe := pairEmpty_ext ns
  have hI0 : KInv (portKeysOf p) Rk kA (repKeys p) ((pairEmpty ns).1, reps, 0, (pairEmpty ns).2) [] :=
    ⟨hpo.mono hEe, hro.mono hEe, by simpa using hE, rfl, hcnt⟩
  have hlow := vw_side TP h hr hcnd hc
  set stF := (runRecordsF S).1.foldl (recStep pb L bl (bitOf (runRecordsF S).2))
    ((pairEmpty ns).1, reps, 0, (pairEmpty ns).2) with hstF
  have hown : ownerNodes listOne tsrc TP p pb r ns reps = (stF.1 ++ bl.map (fun b => KNode.sub stF.2.2.2.1
      (L + b.2.1) b.2.2), stF.2.1, bl.mapIdx (fun t b => (b.1, stF.1.length + t))) := by
    simp only [ownerNodes, foldl_rootStep, List.nil_append]
    rfl
  rw [hown] at hRk ⊢
  obtain ⟨hI, hext⟩ := recFold_ok (runRecordsF S).2 hS (runRecordsF S).1 _ [] hI0 hlow hRk
  have hprov := recFold_prov (runRecordsF S).2 hS (runRecordsF S).1 _ [] hI0 hlow hRk
  have hroot := hI.root
  have hV := sysVals_ok (cutSys_conj TP h hr hcnd hc.pos).1
  -- the letters read through the values
  have hkey : ∀ x ∈ Expr.positions p.1.1 r, ((sysVals S).map (keyOfVal kA))[Expr.stateCoord (extWords p.1.1 r)
      noRail (extRecipe p.1.1 r) ((x, false), false)]? = some (termKey listOne tsrc p v r x) := fun x hx =>
    vw_letterKey TP hF hv hrv h hr hcnd hc kA (fun y hy => ownerKeyAt_leastIdx hy) hx
  refine ⟨ext_trans hEe (ext_trans hext ⟨_, rfl⟩), recFold_reps_ext _ _ _, hI.count, ?_, ?_, ?_⟩
  · -- the addresses of the roots
    rw [map_fst_mapIdx bl (fun t => stF.1.length + t), hbl, map_fst_blocksFrom]
  · -- the roots read the keys of their words
    intro wi hwi
    obtain ⟨t, ht, rfl⟩ := List.mem_mapIdx.mp hwi
    have hroot1 : stF.2.2.2.1 < stF.1.length := hroot.1
    have hsub := kw_subs (P := portKeysOf p) (Rk := Rk) stF.1 hroot1 (bl.map fun b => (L + b.2.1, b.2.2))
      (t := t) (by simpa using ht)
    rw [List.map_map] at hsub
    have hfun : ((fun q : ℕ × ℕ => KNode.sub stF.2.2.2.1 q.1 q.2) ∘ fun b : ℕ × ℕ × ℕ => (L + b.2.1, b.2.2)) =
        fun b => KNode.sub stF.2.2.2.1 (L + b.2.1) b.2.2 := rfl
    rw [hfun] at hsub
    refine ⟨by simp; omega, ?_⟩
    simp only
    rw [hsub, hroot.2.2.1]
    have hbt : bl[t] ∈ bl := List.getElem_mem ht
    obtain ⟨-, -, hlen⟩ := blocksFrom_mem p.1.1 0 r.addresses hbt
    have hent : ∀ j < bl[t].2.2, ((sysVals S).map (keyOfVal kA))[L + bl[t].2.1 + j]? =
        some (termKey listOne tsrc p v r (bl[t].1, j)) := by
      intro j hj
      obtain ⟨hmem, hcoord⟩ := stateCoord_block h hnd hbt hj
      rw [← hcoord]
      exact hkey _ hmem
    simp only [List.getElem_map]
    refine List.ext_getElem? fun j => ?_
    rw [List.getElem?_take, List.getElem?_drop]
    by_cases hj : j < bl[t].2.2
    · rw [ite_eq_left hj]
      refine (hent j hj).trans ?_
      simp only [Expr.posWord, List.getElem?_map, List.getElem?_range (show j < (p.1.1.word bl[t].1).length by
        rw [← hlen]; exact hj), Option.map_some]
    · rw [ite_eq_right hj]
      simp only [Expr.posWord, List.getElem?_map]
      rw [List.getElem?_eq_none (by simp; omega)]
      rfl
  · -- the new intervals of copies
    intro iv hiv
    rcases hprov iv hiv with h1 | ⟨b, hb, hb1, hfit, hseed⟩
    · exact Or.inl h1
    · right
      obtain ⟨-, hbmem, hblen⟩ := blocksFrom_mem p.1.1 0 r.addresses hb
      refine ⟨hb1 ▸ hbmem, by rw [← hb1, ← hblen]; exact hfit, fun i hi1 hi2 => ?_⟩
      have hib : i < b.2.2 := by omega
      obtain ⟨hmem, hcoord⟩ := stateCoord_block h hnd hb hib
      have hk := hkey _ hmem
      rw [hcoord, ← hL] at hk
      have hs : (sysVals S)[L + b.2.1 + i]? = some (seed0 (L + b.2.1 + i)) := by
        have := hseed (i - iv.2.1) (by omega)
        rw [show L + b.2.1 + iv.2.1 + (i - iv.2.1) = L + b.2.1 + i by omega] at this
        exact this
      rw [List.getElem?_map, hs, Option.map_some, Option.some.injEq, keyOfVal_seed0] at hk
      rw [← hb1, ← hk, hkA]
      have hget := blockLetters_getElem? p.1.1 0 r.addresses hb i hib
      rw [blockLetters_blocksFrom, Nat.sub_zero] at hget
      have hget' : (Expr.positions p.1.1 r)[b.2.1 + i]? = some (b.1, i) := hget
      have hg : (Expr.positions p.1.1 r).getD (b.2.1 + i) (0, 0) = (b.1, i) := by
        rw [List.getD_eq_getElem?_getD, hget', Option.getD_some]
      unfold ownerKeyAt
      rw [ite_eq_right (by omega), show L + b.2.1 + i - L = b.2.1 + i by omega, hg]

end SymPlGH.Record.Direct.OrbitKeys
