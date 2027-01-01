module

public import SymPlGH.Evaluation.Odd.Record.HullProduct

/-!
# The product theorem for states fixed on the hulls of a built family

See Section 15.

`exists_blockForm`: coordinates `F` of a spinor of a word of length `n`, fixed on the hull of every nonempty group of
a built family of position lists (`HullsFix`), are a multiple of a product of block coordinates on the groups, each
homogeneous on its positions, with the Koszul sign of the groups in their order (`BlockForm`). By induction on the
family (`blockForm_step`): the last group is split off by its own projection (`emb`, `cmp`), the projections of the
other groups are compressed by its vector (`cmp_winProj_left`, `cmp_winProj_right`, `cmp_winProj_mid`), and the group
is put back by `blkProd_insert`, its Koszul sign absorbed in the earlier blocks (`blkProd_twist`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

namespace HullProduct

open SymPlGH.Evaluation.Odd.Overlap (sgn)
open scoped BigOperators

variable {p : ℕ} (spin : Fin p → ℕ) (parity : Fin p → ℕ → ZMod 2)

/-- **Every nonempty group of `ps` fixes the coordinates `F` on its hull.** -/
def HullsFix (U : List (Fin p)) (ps : List (List ℕ)) (F : List ℕ → ℂ) : Prop :=
  ∀ q ∈ ps, q ≠ [] → HullFix spin parity U F (lo q) (len q)

/-- **The coordinates `F` of a spinor of `U` are a multiple of a product of homogeneous blocks on the groups `ps`**,
with the Koszul sign of the groups in their order. -/
def BlockForm (U : List (Fin p)) (ps : List (List ℕ)) (F : List ℕ → ℂ) : Prop :=
  ∃ (c : ℂ) (bl : List ((List ℕ → ℂ) × List ℕ)), bl.map Prod.snd = ps ∧
    (∀ B ∈ bl, HomogAt spin parity U B.2 B.1) ∧
      ∀ s : WordIdx spin U, F (wordIdxNats s) = c * blkProd (wordProfile parity U) bl (wordIdxNats s)

/-- The entry of a list at a moved position is the entry of the list without the window at the position. -/
theorem getD_gapMove_colL {L : List ℕ} {l m : ℕ} (h : l + m ≤ L.length) (q : ℕ) :
    L.getD (gapMove l m q) 0 = (colL L l m).getD q 0 := by
  have e := getD_gapMove (L.take l) (winL L l m) (L.drop (l + m)) q
  have ha : (L.take l).length = l := by simp only [List.length_take]; omega
  have hb : (winL L l m).length = m := by unfold winL; simp only [List.length_take, List.length_drop]; omega
  rw [ha, hb, repL_split h] at e
  exact e

/-- The profile of a word at a moved position is the profile of the word without the window at the position. -/
theorem wordProfile_gapMove {U : List (Fin p)} {l m : ℕ} (h : l + m ≤ U.length) (q i : ℕ) :
    wordProfile parity U (gapMove l m q) i = wordProfile parity (colW U l m) q i := by
  unfold gapMove
  split_ifs with hq
  · exact wordProfile_colW_right parity h hq i
  · exact wordProfile_colW_left parity h (by omega) i

/-- **A twisted block moved past the inserted group stays homogeneous.** -/
theorem homogAt_twist_move {U : List (Fin p)} {l m : ℕ} (h : l + m ≤ U.length) (pos : List ℕ) (e : ZMod 2)
    (g : List ℕ → ℂ) (hg : HomogAt spin parity (colW U l m) pos g) :
    HomogAt spin parity U (pos.map (gapMove l m)) (twistBlock (wordProfile parity (colW U l m)) l e pos g) := by
  obtain ⟨e', he'⟩ := hg
  refine ⟨e', fun s hs => ?_⟩
  have hL : l + m ≤ (wordIdxNats s).length := by rw [length_nats]; exact h
  obtain ⟨s', hs'⟩ := (exists_wordIdx_iff spin _ _).2 (valid_colL spin (l := l) (m := m) (valid_nats spin s))
  have key : (pos.map (gapMove l m)).map (fun q => (wordIdxNats s).getD q 0) =
      pos.map fun q => (wordIdxNats s').getD q 0 := by
    rw [List.map_map, hs']
    exact List.map_congr_left fun q _ => getD_gapMove_colL hL q
  rw [key, twistBlock_apply] at hs
  have hg0 := he' s' (right_ne_zero_of_mul hs)
  rw [← hg0, List.map_map, hs']
  refine congrArg List.sum (List.map_congr_left fun q _ => ?_)
  simp only [Function.comp_apply]
  rw [getD_gapMove_colL hL q, wordProfile_gapMove parity h]

/-- **The vector of the inserted group is homogeneous on its positions.** -/
theorem homogAt_window {U : List (Fin p)} {l m : ℕ} (h : l + m ≤ U.length) (φ : List ℕ → ℂ)
    (hφ : Spinor.Homogeneous parity (fun w : WordIdx spin (wword U l m) => φ (wordIdxNats w))) :
    HomogAt spin parity U (List.range' l m) φ := by
  obtain ⟨e, he⟩ := hφ
  refine ⟨e, fun s hs => ?_⟩
  have hL : l + m ≤ (wordIdxNats s).length := by rw [length_nats]; exact h
  obtain ⟨w, hw⟩ := (exists_wordIdx_iff spin _ _).2 ((valid_nats spin s).winL spin l m)
  rw [range'_map_getD hL, ← hw] at hs
  have hpar := he w hs
  rw [spinParity_eq_parL, hw, ← sum_profile_window parity h (length_nats spin s)] at hpar
  rw [← hpar, List.range'_eq_map_range, List.map_map]
  refine congrArg List.sum (List.map_congr_left fun i hi => ?_)
  have hi' := List.mem_range.mp hi
  simp only [Function.comp_apply, winL, List.getD_eq_getElem?_getD, List.getElem?_take, List.getElem?_drop,
    hi', ↓reduceIte]

/-- A group of no positions fixes every spinor with the constant vector. -/
theorem hullFix_empty (U : List (Fin p)) (F : List ℕ → ℂ) (l : ℕ) : HullFix spin parity U F l 0 := by
  have hW : wword U l 0 = [] := rfl
  refine ⟨fun _ => 1, ⟨0, fun w _ => ?_⟩, 1, one_ne_zero, fun s => ?_⟩
  · rw [spinParity_eq_parL]
    unfold parL wword
    simp only [List.take_zero, List.zipWith_nil_left, List.sum_nil]
  · unfold winProj
    rw [sum_congr_word spin (fun x => star ((fun _ => (1 : ℂ)) x) * F (repL (wordIdxNats s) l 0 x)) hW]
    simp only [star_one, one_mul, Finset.univ_unique, Finset.sum_singleton]
    unfold repL
    simp [wordIdxNats]

/-- Flattening the positions of the blocks is flattening the list of their position lists. -/
theorem flatMap_snd_eq_flatMap_id (bl : List ((List ℕ → ℂ) × List ℕ)) :
    bl.flatMap Prod.snd = (bl.map Prod.snd).flatMap id := by
  induction bl with
  | nil => rfl
  | cons B bl ih => simp [List.flatMap_cons, ih]

/-- The positions of the blocks of a form are the groups. -/
theorem flatMap_snd_eq {bl : List ((List ℕ → ℂ) × List ℕ)} {ps : List (List ℕ)} (h : bl.map Prod.snd = ps) :
    bl.flatMap Prod.snd = ps.flatMap id := by
  rw [flatMap_snd_eq_flatMap_id, h]

/-- **The insertion step of the product theorem.** -/
theorem blockForm_step {n : ℕ} {ps : List (List ℕ)} (hB : Built n ps) (l m : ℕ) (hl : l ≤ n)
    (IH : ∀ U' : List (Fin p), U'.length = n → ∀ F' : List ℕ → ℂ, HullsFix spin parity U' ps F' →
      BlockForm spin parity U' ps F')
    (U : List (Fin p)) (hU : U.length = n + m) (F : List ℕ → ℂ)
    (hF : HullsFix spin parity U (ps.map (List.map (gapMove l m)) ++ [List.range' l m]) F) :
    BlockForm spin parity U (ps.map (List.map (gapMove l m)) ++ [List.range' l m]) F := by
  have hlm : l + m ≤ U.length := by omega
  have hU' : (colW U l m).length = n := by rw [length_colW hlm]; omega
  have hb : (wword U l m).length = m := length_wword hlm
  have hx : HullFix spin parity U F l m := by
    rcases Nat.eq_zero_or_pos m with hm | hm
    · subst hm
      exact hullFix_empty spin parity U F l
    · have h := hF (List.range' l m) (List.mem_append_right _ (List.mem_singleton_self _))
        (by rw [Ne, List.range'_eq_nil_iff]; omega)
      rwa [lo_range' l m hm, len_range' l m hm] at h
  obtain ⟨φx, hφx, μx, hμx, hfix⟩ := hx
  by_cases hz : ∀ s : WordIdx spin U, F (wordIdxNats s) = 0
  · refine ⟨0, (ps.map (List.map (gapMove l m)) ++ [List.range' l m]).map fun q => ((fun _ => 0), q), ?_,
      fun B hB' => ?_, fun s => by rw [hz s, zero_mul]⟩
    · rw [List.map_map]
      exact List.map_id _
    · obtain ⟨q, _, rfl⟩ := List.mem_map.mp hB'
      exact ⟨0, fun s h => absurd rfl h⟩
  obtain ⟨s₀, hs₀⟩ := not_forall.mp hz
  set χ₀ : List ℕ → ℂ := fun L' => μx⁻¹ * cmp spin (wword U l m) l φx F L' with hχ₀
  have hdec : ∀ s : WordIdx spin U, F (wordIdxNats s) = emb l m φx χ₀ (wordIdxNats s) := by
    intro s
    have h1 := hfix s
    rw [winProj_eq_emb_cmp spin (wword U l m) l m φx F (by rw [length_nats]; omega)] at h1
    unfold emb at h1 ⊢
    rw [hχ₀]
    simp only
    have e : F (wordIdxNats s) = μx⁻¹ * (μx * F (wordIdxNats s)) := by field_simp
    rw [e, ← h1]
    ring
  have hnsq : nsq spin (wword U l m) φx ≠ 0 := by
    have h0 := hs₀
    rw [hdec s₀] at h0
    unfold emb at h0
    obtain ⟨w₀, hw₀⟩ := (exists_wordIdx_iff spin _ _).2 ((valid_nats spin s₀).winL spin l m)
    exact nsq_ne_zero spin φx w₀ (by rw [hw₀]; exact left_ne_zero_of_mul h0)
  have hcmpF : ∀ L' : List ℕ, cmp spin (wword U l m) l φx F L' = μx * χ₀ L' := by
    intro L'
    rw [hχ₀]
    field_simp
  -- the projections of the other groups, compressed by the vector of the last one
  have hcommon : ∀ (lo' len' : ℕ) (φ : List ℕ → ℂ) (μ : ℂ), lo' + len' ≤ U.length →
      (∀ s : WordIdx spin U, winProj spin (wword U lo' len') lo' len' φ F (wordIdxNats s) = μ * F (wordIdxNats s)) →
      ∀ s' : WordIdx spin (colW U l m),
        cmp spin (wword U l m) l φx (winProj spin (wword U lo' len') lo' len' φ (emb l m φx χ₀)) (wordIdxNats s') =
          μ * μx * χ₀ (wordIdxNats s') := by
    intro lo' len' φ μ hle hfx s'
    have hsum : cmp spin (wword U l m) l φx (winProj spin (wword U lo' len') lo' len' φ (emb l m φx χ₀))
        (wordIdxNats s') = μ * cmp spin (wword U l m) l φx F (wordIdxNats s') := by
      unfold cmp
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun w _ => ?_
      obtain ⟨s'', hs''⟩ := (exists_wordIdx_iff spin U _).2
        (valid_insL spin hlm (valid_nats spin s') (valid_nats spin w))
      rw [← hs'', winProj_congr_valid spin hle φ (emb l m φx χ₀) F (fun s => (hdec s).symm) (valid_nats spin s''),
        hfx s'']
      ring
    rw [hsum, hcmpF]
    ring
  have htrans : HullsFix spin parity (colW U l m) ps χ₀ := by
    intro q hq hne
    have hq' : q.map (gapMove l m) ∈ ps.map (List.map (gapMove l m)) ++ [List.range' l m] :=
      List.mem_append_left _ (List.mem_map_of_mem hq)
    have hne' : q.map (gapMove l m) ≠ [] := by
      rw [Ne, List.map_eq_nil_iff]
      exact hne
    obtain ⟨φy, hφy, μy, hμy, hfixy⟩ := hF _ hq' hne'
    have hlo' : lo (q.map (gapMove l m)) = gapMove l m (lo q) := headD_map _ q hne
    have hhi' : (q.map (gapMove l m)).getLastD 0 = gapMove l m (q.getLastD 0) := getLastD_map _ q hne
    have hlen' : len (q.map (gapMove l m)) = gapMove l m (q.getLastD 0) + 1 - gapMove l m (lo q) := by
      unfold len
      rw [hhi', show (q.map (gapMove l m)).headD 0 = gapMove l m (lo q) from hlo']
    have haz : lo q ≤ q.getLastD 0 := headD_le_getLastD q (hB.sorted q hq)
    have hzn : q.getLastD 0 < n := hB.lt q hq _ (getLastD_mem q hne)
    have hlenq : len q = q.getLastD 0 + 1 - lo q := rfl
    rw [hlo'] at hφy hfixy
    rw [hlen'] at hφy hfixy
    rcases lt_or_ge (q.getLastD 0) l with hzl | hlz
    · -- the hull of `q` lies before the gap
      have ha : gapMove l m (lo q) = lo q := by unfold gapMove; split_ifs <;> omega
      have hz : gapMove l m (q.getLastD 0) = q.getLastD 0 := by unfold gapMove; split_ifs <;> omega
      rw [ha, hz, ← hlenq] at hφy hfixy
      have hww := wword_left (U := U) (a := lo q) (len := len q) (l := l) (m := m) (by omega) hlm
      refine ⟨φy, hww ▸ hφy, μy * μx / nsq spin (wword U l m) φx,
        div_ne_zero (mul_ne_zero hμy hμx) hnsq, fun s' => ?_⟩
      have hc := hcommon (lo q) (len q) φy μy (by omega) hfixy s'
      rw [hww, cmp_winProj_left spin hb (length_wword (by rw [hU']; omega)) φx φy χ₀ (by omega)
        (by rw [length_nats, hU']; omega)] at hc
      rw [← hww] at hc ⊢
      field_simp
      rw [mul_comm] at hc
      rw [hc]
    · rcases le_or_gt l (lo q) with hla | hal
      · -- the hull of `q` lies after the gap
        have ha : gapMove l m (lo q) = lo q + m := by unfold gapMove; split_ifs <;> omega
        have hz : gapMove l m (q.getLastD 0) = q.getLastD 0 + m := by unfold gapMove; split_ifs <;> omega
        have hl2 : q.getLastD 0 + m + 1 - (lo q + m) = len q := by rw [hlenq]; omega
        rw [ha, hz, hl2] at hφy hfixy
        have hww := wword_right (U := U) (a := lo q) (len := len q) (l := l) (m := m) hla (by omega)
        refine ⟨φy, hww ▸ hφy, μy * μx / nsq spin (wword U l m) φx,
          div_ne_zero (mul_ne_zero hμy hμx) hnsq, fun s' => ?_⟩
        have hc := hcommon (lo q + m) (len q) φy μy (by omega) hfixy s'
        rw [hww, cmp_winProj_right spin hb (length_wword (by rw [hU']; omega)) φx φy χ₀ hla
          (by rw [length_nats, hU']; omega)] at hc
        field_simp
        rw [mul_comm] at hc
        rw [hc]
      · -- the gap lies inside the hull of `q`
        have ha : gapMove l m (lo q) = lo q := by unfold gapMove; split_ifs <;> omega
        have hz : gapMove l m (q.getLastD 0) = q.getLastD 0 + m := by unfold gapMove; split_ifs <;> omega
        have hl2 : q.getLastD 0 + m + 1 - lo q = len q + m := by rw [hlenq]; omega
        rw [ha, hz, hl2] at hφy hfixy
        have hww := wword_mid (U := U) (a := lo q) (len := len q) (l := l) (m := m) hal (by omega) (by omega)
        have hW' : (wword (colW U l m) (lo q) (len q)).length = len q := length_wword (by rw [hU']; omega)
        refine ⟨cvec spin (wword U l m) (l - lo q) φx φy,
          homogeneous_cvec spin parity φx φy hφx (hww ▸ hφy), μy * μx, mul_ne_zero hμy hμx, fun s' => ?_⟩
        have hc := hcommon (lo q) (len q + m) φy μy (by omega) hfixy s'
        rw [hww, cmp_winProj_mid spin hb hW' φx φy χ₀ hal (by omega) (by rw [length_nats, hU']; omega)] at hc
        exact hc
  obtain ⟨c, bl, hbl, hhom, hform⟩ := IH (colW U l m) hU' χ₀ htrans
  obtain ⟨ex, hex⟩ := hφx
  have hperm : (bl.flatMap Prod.snd).Perm (List.range n) := by
    rw [flatMap_snd_eq hbl]
    exact hB.perm
  refine ⟨c, (bl.map fun B => (twistBlock (wordProfile parity (colW U l m)) l ex B.2 B.1, B.2)).map
      (fun B => (B.1, B.2.map (gapMove l m))) ++ [(φx, List.range' l m)], ?_, ?_, ?_⟩
  · rw [List.map_append, List.map_map, List.map_map, ← hbl, List.map_map]
    rfl
  · intro B hB'
    rcases List.mem_append.mp hB' with hB' | hB'
    · rw [List.map_map] at hB'
      obtain ⟨B₀, hB₀, rfl⟩ := List.mem_map.mp hB'
      exact homogAt_twist_move spin parity hlm B₀.2 ex B₀.1 (hhom B₀ hB₀)
    · rw [List.mem_singleton] at hB'
      subst hB'
      exact homogAt_window spin parity hlm φx ⟨ex, hex⟩
  · intro s
    rw [hdec s]
    unfold emb
    obtain ⟨s', hs'⟩ := (exists_wordIdx_iff spin _ _).2 (valid_colL spin (l := l) (m := m) (valid_nats spin s))
    obtain ⟨w, hw'⟩ := (exists_wordIdx_iff spin _ _).2 ((valid_nats spin s).winL spin l m)
    rw [← hs', hform s', hs']
    have hL : (wordIdxNats s).length = n + m := by rw [length_nats, hU]
    generalize wordIdxNats s = L at hL hw' ⊢
    have hlmL : l + m ≤ L.length := by omega
    have ha : (L.take l).length = l := by simp only [List.length_take]; omega
    have hb' : (winL L l m).length = m := by unfold winL; simp only [List.length_take, List.length_drop]; omega
    have hac : (L.take l).length + (L.drop (l + m)).length = n := by
      simp only [List.length_take, List.length_drop]
      omega
    have hn : n = l + (L.drop (l + m)).length := by omega
    have hins := blkProd_insert (wordProfile parity (colW U l m)) (wordProfile parity U)
      (bl.map fun B => (twistBlock (wordProfile parity (colW U l m)) l ex B.2 B.1, B.2)) φx
      (L.take l) (winL L l m) (L.drop (l + m))
      (by rw [flatMap_snd_map_fst (fun B => twistBlock _ l ex B.2 B.1), hac]; exact hperm)
      (fun q hq i => wordProfile_colW_left parity hlm (by omega) i)
      (fun q hq i => by rw [hb']; exact wordProfile_colW_right parity hlm (by omega) i)
    rw [ha, hb', repL_split hlmL] at hins
    have hcol : L.take l ++ L.drop (l + m) = colL L l m := rfl
    have key := sum_range_twist (wordProfile parity (colW U l m)) (L.take l) (L.drop (l + m))
    rw [ha] at key
    have htw : blkProd (wordProfile parity (colW U l m))
        (bl.map fun B => (twistBlock (wordProfile parity (colW U l m)) l ex B.2 B.1, B.2)) (colL L l m) =
        sgn ℂ (ex * ((List.range (L.drop (l + m)).length).map fun i =>
          wordProfile parity (colW U l m) (l + i) ((L.drop (l + m)).getD i 0)).sum) *
          blkProd (wordProfile parity (colW U l m)) bl (colL L l m) := by
      rw [blkProd_twist (wordProfile parity (colW U l m)) l n ex bl hperm, ← hcol, hn, key]
    rw [hcol, htw] at hins
    rw [hins]
    by_cases hw : φx (winL L l m) = 0
    · rw [hw]
      ring
    · have hpar := hex w (by show φx (wordIdxNats w) ≠ 0; rw [hw']; exact hw)
      rw [spinParity_eq_parL, hw', ← sum_profile_window parity hlm (by rw [hL, hU])] at hpar
      rw [hpar]
      set A := ex * ((List.range (L.drop (l + m)).length).map fun i =>
          wordProfile parity (colW U l m) (l + i) ((L.drop (l + m)).getD i 0)).sum with hA
      have hAA : A + A = 0 := by rw [← two_mul, show (2 : ZMod 2) = 0 from rfl, zero_mul]
      have hsq : sgn ℂ A * sgn ℂ A = 1 := by rw [← sgnC_add, hAA]; simp [sgn]
      calc φx (winL L l m) * (c * blkProd (wordProfile parity (colW U l m)) bl (colL L l m))
          = (sgn ℂ A * sgn ℂ A) * (c * (blkProd (wordProfile parity (colW U l m)) bl (colL L l m) *
              φx (winL L l m))) := by rw [hsq]; ring
        _ = _ := by ring

/-- **The product theorem**: coordinates fixed on the hull of every nonempty group of a built family are a multiple
of a product of homogeneous blocks on the groups. -/
theorem exists_blockForm : ∀ {n : ℕ} {ps : List (List ℕ)}, Built n ps → ∀ (U : List (Fin p)), U.length = n →
    ∀ F : List ℕ → ℂ, HullsFix spin parity U ps F → BlockForm spin parity U ps F
  | _, _, .nil, U, hU, F, _ => by
    have hU0 : U = [] := List.eq_nil_of_length_eq_zero hU
    subst hU0
    refine ⟨F [], [], rfl, fun B hB => absurd hB (List.not_mem_nil), fun s => ?_⟩
    have hs : wordIdxNats s = [] := rfl
    rw [hs]
    simp [blkProd, invSum_nil, sgn]
  | _, _, .ins (n := n) (ps := ps) l m hl hB, U, hU, F, hF =>
    blockForm_step spin parity hB l m hl (fun U' hU' F' hF' => exists_blockForm hB U' hU' F' hF') U hU F hF

end HullProduct

end SymPlGH.Evaluation.Odd.Record
