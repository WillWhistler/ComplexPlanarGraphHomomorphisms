module

public import SymPlGH.Even.Direct.OrbitKeysWord

/-!
# The copies written by the straight-line program of the keys

Lemma 14.34 (a strand meeting no port starts a fresh letter at its first
letter).

The letters of the intervals of copies of a range of letters are the letters of that range (`lettersOf_repIvs`). An
isolated interval writes the intervals of copies of its least coordinates above the length of the target, and the
isolated intervals of the records lie at distinct coordinates; so the letters of the intervals of copies of an owner are
distinct letters of its recipe (`recFold_letters`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct.OrbitKeys

open SymPlGH SymPlGH.NativeOwner SymPlGH.Record.Direct SymPlGH.Algorithm.Bands SymPlGH.Record.Direct.KeyRuns

/-- **The letters of a list of intervals of copies.** -/
def lettersOf (ivs : List (ℕ × ℕ × ℕ)) : List (ℕ × ℕ) :=
  ivs.flatMap fun iv => (List.range iv.2.2).map fun j => (iv.1, iv.2.1 + j)

/-- The letters of concatenated intervals are the concatenated letters. -/
theorem lettersOf_append (a b : List (ℕ × ℕ × ℕ)) : lettersOf (a ++ b) = lettersOf a ++ lettersOf b := by
  simp [lettersOf]

/-- The letters of intervals have the total length of the intervals. -/
theorem length_lettersOf (ivs : List (ℕ × ℕ × ℕ)) : (lettersOf ivs).length = (ivs.map fun r => r.2.2).sum := by
  simp [lettersOf, List.length_flatMap]

/-- **The letters of the intervals of copies of a range of letters are the letters of that range.** -/
theorem lettersOf_repIvs (ws : WordProgram) (as : List ℕ) (lo hi : ℕ) :
    lettersOf (repIvs (blocksFrom ws 0 as) lo hi) = ((as.flatMap (Expr.posWord ws)).drop lo).take (hi - lo) := by
  have h := repIvs_spec ws (fun a => (List.range (ws.word a).length).map fun j => (a, j)) ((0, 0) : ℕ × ℕ) 0 as
    (fun a _ => by simp) lo hi (Nat.zero_le _)
  rw [blockLetters_blocksFrom, Nat.sub_zero] at h
  have hfit := repIvs_fit ws 0 as lo hi
  have hl : lettersOf (repIvs (blocksFrom ws 0 as) lo hi) = (repIvs (blocksFrom ws 0 as) lo hi).flatMap
      (fun r => (((List.range (ws.word r.1).length).map fun j => (r.1, j)).drop r.2.1).take r.2.2) := by
    unfold lettersOf
    refine List.flatMap_congr fun iv hiv => ?_
    have := (hfit iv hiv).2
    refine List.ext_getElem (by simp; omega) fun i h1 h2 => ?_
    simp
  rw [hl, h]
  refine (List.map_congr_left (g := id) fun y hy => ?_).trans (List.map_id _)
  have hy' := List.mem_of_mem_drop (List.mem_of_mem_take hy)
  obtain ⟨a, -, hya⟩ := List.mem_flatMap.mp hy'
  obtain ⟨h1, h2⟩ := (Expr.mem_posWord ws).mp hya
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range (by rw [h1]; exact h2)]
  simp only [Option.map_some, Option.getD_some, id]

/-- The expansion of an isolated record adds its width to the word. -/
theorem length_cexpandG_iso (fp : List (FnNode Bool)) (u : List (ℕ × Bool)) (w : ℕ) (ρ : Bool) (f : ℕ) :
    (cexpandG (seedWriter seed0) u ((CRecord.iso w ρ f).map (codeV fp))).length = u.length + w := by
  rw [cexpandG, List.length_append]
  simp [CRecord.map, valPartG, length_seedWriter]

section Letters

variable {P Rk : List (ℕ × Bool)} {pb L N : ℕ} {ws : WordProgram} {r : SymPlGH.Record.Direct.Expr}
  {kA : ℕ → ℕ × Bool} {rk : List (ℕ × ℕ × ℕ) → List (ℕ × Bool)} (fp : List (FnNode Bool))

/-- **The letters of the intervals of copies of an owner are distinct letters of its recipe**, at states written by the
records: the new intervals of copies of the records have distinct letters of the recipe, whose states lie between the
length of the word of values before the records and after them. -/
theorem recFold_letters (hS : SrcFacts P pb L N (blocksFrom ws 0 r.addresses) kA rk)
    (hpos : (Expr.positions ws r).Nodup) :
    ∀ (rs : List (CRecord ℕ)) (st : KSt) (u : List (ℕ × Bool)), KInv P Rk kA rk st u →
      (∀ i, ∀ w ρ f, rs[i]? = some (.iso w ρ f) → ∀ o < (if ρ then (w + 1) / 2 else w),
        (((rs.take i).map (CRecord.map (codeV fp))).foldl (cexpandG (seedWriter seed0)) u).length + o < L + N) →
      (∃ rest, Rk = rk (rs.foldl (recStep pb L (blocksFrom ws 0 r.addresses) (bitOf fp)) st).2.1 ++ rest) →
      ∀ e, (rs.foldl (recStep pb L (blocksFrom ws 0 r.addresses) (bitOf fp)) st).2.1 = st.2.1 ++ e →
        (lettersOf e).Nodup ∧ ∀ z ∈ lettersOf e, z ∈ Expr.positions ws r ∧
          u.length ≤ L + (Expr.positions ws r).idxOf z ∧
          L + (Expr.positions ws r).idxOf z <
            ((rs.map (CRecord.map (codeV fp))).foldl (cexpandG (seedWriter seed0)) u).length
  | [], st, u, _, _, _, e, he => by
      have : e = [] := by simpa using he
      subst this
      simp [lettersOf]
  | r0 :: rs, st, u, hI, hlow, hRk, e, he => by
      set bl := blocksFrom ws 0 r.addresses with hbl
      obtain ⟨e2, he2⟩ := recFold_reps_ext (pb := pb) (L := L) (blocks := bl) (bitOf fp) rs
        (recStep pb L bl (bitOf fp) st r0)
      have hRk1 : ∃ rest, Rk = rk (recStep pb L bl (bitOf fp) st r0).2.1 ++ rest := by
        obtain ⟨rest, hrest⟩ := hRk
        refine ⟨rk e2 ++ rest, ?_⟩
        rw [hrest, List.foldl_cons, he2, hS.add, List.append_assoc]
      have hlow0 : ∀ w ρ f, r0 = .iso w ρ f → ∀ o < (if ρ then (w + 1) / 2 else w), u.length + o < L + N :=
        fun w ρ f hr o ho => by simpa using hlow 0 w ρ f (by simp [hr]) o ho
      obtain ⟨hI1, ⟨e1, he1⟩, -⟩ := recStep_ok fp hS hI r0 hlow0 hRk1
      have ih := recFold_letters hS hpos rs _ _ hI1 (fun i w ρ f hi o ho => by
        have := hlow (i + 1) w ρ f (by simpa using hi) o ho
        simpa [List.take_succ_cons] using this) (by simpa using hRk) e2 he2
      -- the new intervals of the first record
      have hee : e = e1 ++ e2 := by
        rw [List.foldl_cons, he2, he1, List.append_assoc] at he
        exact (List.append_cancel_left he).symm
      subst hee
      set u1 := cexpandG (seedWriter seed0) u (r0.map (codeV fp)) with hu1
      have hfin : ((r0 :: rs).map (CRecord.map (codeV fp))).foldl (cexpandG (seedWriter seed0)) u =
          (rs.map (CRecord.map (codeV fp))).foldl (cexpandG (seedWriter seed0)) u1 := by
        simp [hu1]
      rw [hfin]
      obtain ⟨eu, heu⟩ := foldl_cexpandG_ext (seedWriter seed0) (rs.map (CRecord.map (codeV fp))) u1
      have hu1le : u.length ≤ u1.length := by simp [hu1, cexpandG]
      -- the letters of the first record lie at states below the length after it
      have hfirst : (lettersOf e1).Nodup ∧ ∀ z ∈ lettersOf e1, z ∈ Expr.positions ws r ∧
          u.length ≤ L + (Expr.positions ws r).idxOf z ∧ L + (Expr.positions ws r).idxOf z < u1.length := by
        cases r0 with
        | move l s ρ f =>
            have : e1 = [] := by simpa [recStep] using he1
            subst this
            simp [lettersOf]
        | batch k t sl img =>
            have : e1 = [] := by cases img <;> simpa [recStep] using he1
            subst this
            simp [lettersOf]
        | iso w ρ f =>
            have hP0 := hI.len
            generalize hh : (if ρ = true then (w + 1) / 2 else w) = h at hlow0
            have hhw : h ≤ w := by rw [← hh]; split_ifs <;> omega
            have he1' : e1 = repIvs bl (st.2.2.1 + min h (L - st.2.2.1) - L) (st.2.2.1 + h - L) := by
              have h0 : (recStep pb L bl (bitOf fp) st (.iso w ρ f)).2.1 = st.2.1 ++
                  repIvs bl (st.2.2.1 + min (if ρ = true then (w + 1) / 2 else w) (L - st.2.2.1) - L)
                    (st.2.2.1 + (if ρ = true then (w + 1) / 2 else w) - L) := by
                cases ρ <;> simp [recStep, isoPart, isoLower]
              rw [h0, hh] at he1
              exact (List.append_cancel_left he1).symm
            rw [he1', hbl, lettersOf_repIvs]
            have hu1len : u1.length = u.length + w := length_cexpandG_iso fp u w ρ f
            refine ⟨(hpos.sublist ((List.take_sublist _ _).trans (List.drop_sublist _ _))), fun z hz => ?_⟩
            obtain ⟨k, hk, hzk⟩ := List.getElem_of_mem hz
            have hk' : k < st.2.2.1 + h - L - (st.2.2.1 + min h (L - st.2.2.1) - L) := by
              simpa using lt_of_lt_of_le hk (by simp)
            have hlen' : st.2.2.1 + min h (L - st.2.2.1) - L + k < (Expr.positions ws r).length := by
              have := hk
              simp only [List.length_take, List.length_drop] at this
              simp only [Expr.positions]
              omega
            have hz' : z = (Expr.positions ws r)[st.2.2.1 + min h (L - st.2.2.1) - L + k] := by
              rw [← hzk]
              simp only [List.getElem_take, List.getElem_drop]
              rfl
            have hidx : (Expr.positions ws r).idxOf z = st.2.2.1 + min h (L - st.2.2.1) - L + k := by
              rw [hz']
              exact idxOf_getElem_of_nodup hpos hlen'
            refine ⟨by rw [hz']; exact List.getElem_mem hlen', ?_, ?_⟩ <;> rw [hidx] <;> omega
      obtain ⟨n1, l1⟩ := hfirst
      obtain ⟨n2, l2⟩ := ih
      refine ⟨?_, fun z hz => ?_⟩
      · rw [lettersOf_append, List.nodup_append]
        refine ⟨n1, n2, fun z hz z' hz' hzz => ?_⟩
        subst hzz
        have a1 := (l1 z hz).2.2
        have a2 := (l2 z hz').2.1
        omega
      · rw [lettersOf_append] at hz
        rcases List.mem_append.mp hz with hz | hz
        · obtain ⟨b1, b2, b3⟩ := l1 z hz
          refine ⟨b1, b2, lt_of_lt_of_le b3 ?_⟩
          rw [heu]
          simp
        · obtain ⟨b1, b2, b3⟩ := l2 z hz
          exact ⟨b1, le_trans hu1le b2, b3⟩

end Letters

variable {listOne : ℕ → Bool} {tsrc : ℕ → ℕ → ℕ → ℕ → Option ℕ} {p : MacroState} {v : MacroVertex}
  {r : SymPlGH.Record.Direct.Expr}

/-- **The new intervals of copies of an owner have distinct letters of its recipe.** -/
theorem ownerNodes_letters (TP : TablePieces listOne tsrc) (hF : SegFacts listOne tsrc p) (hv : v ∈ p.1.2.2)
    (hrv : v.1 = .inr r) (h : AddrsIn p.1.1 r) (hr : r.CircleTyped p.1.1 listOne tsrc)
    (hrec : ∀ a ∈ r.addresses, a ∈ recipeAddrs p) {pb : ℕ}
    (hpb : ∀ i < (portSegsZero p v).length,
      (portKeysOf p)[pb + i]? = ((portSegsZero p v)[i]?).map fun s => (s.1, s.2.1))
    {Rk : List (ℕ × Bool)} {ns : List KNode} {reps : List (ℕ × ℕ × ℕ)}
    (hpo : PairOK (portKeysOf p) Rk ns (0, 1) (portKeysOf p)) (hro : PairOK (portKeysOf p) Rk ns (2, 3) Rk)
    (hcnt : (repKeys p reps).length = repLen reps)
    (hRk : ∃ rest, Rk = repKeys p (ownerNodes listOne tsrc TP p pb r ns reps).2.1 ++ rest) :
    ∀ e, (ownerNodes listOne tsrc TP p pb r ns reps).2.1 = reps ++ e →
      (lettersOf e).Nodup ∧ ∀ z ∈ lettersOf e, z ∈ Expr.positions p.1.1 r := by
  intro e he
  have hS := owner_src_facts hF hv hrv hpb hrec
  have hnd := hr.nodup
  have hc := cutsOK_circleCutsOf (ws := p.1.1) (listOne := listOne) (tsrc := tsrc) hnd
  have hcnd : (ownerCuts listOne tsrc p.1.1 r).Nodup := (Expr.nodup_capLetters p.1.1 noRail hnd).filter _
  have hE := pairEmpty_ok (P := portKeysOf p) (Rk := Rk) ns
  have hEe := pairEmpty_ext ns
  have hI0 : KInv (portKeysOf p) Rk (ownerKeyAt p v r) (repKeys p) ((pairEmpty ns).1, reps, 0, (pairEmpty ns).2) [] :=
    ⟨hpo.mono hEe, hro.mono hEe, by simpa using hE, rfl, hcnt⟩
  have hlow := vw_side TP h hr hcnd hc
  have hpos : (Expr.positions p.1.1 r).Nodup := by
    have := Expr.nodup_retained (ws := p.1.1) (rail := noRail) hnd
    rwa [retained_noRail] at this
  obtain ⟨n, hz⟩ := recFold_letters (ws := p.1.1) (r := r) (runRecordsF (ownerSys listOne tsrc TP p.1.1 r)).2 hS hpos
    (runRecordsF (ownerSys listOne tsrc TP p.1.1 r)).1 _ [] hI0 hlow hRk e he
  exact ⟨n, fun z h' => (hz z h').1⟩

end SymPlGH.Record.Direct.OrbitKeys
