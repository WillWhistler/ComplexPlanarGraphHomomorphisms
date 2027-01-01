module

public import SymPlGH.Even.Direct.Elim.ElimTypedTensor

/-!
# The cap keeps typed states typed

Lemmas 13.25 and 14.37 (at a turn the order is reversed and the change of type inverted), on the cap of the two ends of
a ribbon at a node of the elimination (Lemmas 14.23, 14.34 and 14.37).

At a cap the runs of the first port pair with the runs of the second, read backwards: the run `i` of the first with
the run `n - 1 - i` of the second. Every pair has an entering run and a leaving run. The entering run `P · frame j`
takes the member of the leaving run (`frame j := P⁻¹ b`), and after the substitutions the two runs of every pair agree
(`capSubst_agree_framePairs`). A run read backwards at the lift after its segment is typed exactly when it is typed
forward (`segTyped_dual`). Since the frames of a leaving run are ranked below it, the entering runs of the cap are
typed rank by rank: the leaving run of the same rank is typed once the entering runs below it are, and its member is
that of the entering run. So the cap keeps a typed state typed (`typedSt_capNodeW`), the substitutions read at the
values of the frames that solve them (`capSubst_eval`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Record.EvenProg
open PlanarCounting.Statement (ExactFieldPresentation)

/-! ## A run read backwards -/

section Dual

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H]
  (T : LiftedLetters RT R₀.letters H) (lo : Letter → Fin R₀.letters) (st : ℕ × ℕ → H × Fin R₀.letters)
  (tw : ℕ → H) (P : DecoProgram)
  (hmate : ∀ x : Letter, T.σ (lo (dualLetter x)) = (T.σ (lo x))⁻¹)

include hmate in
/-- The segments of a list read backwards, in the reversed order, have the inverse permutation. -/
theorem wordPerm_segsLetters_flipRev : ∀ ss : List (ℕ × Bool),
    wordPerm T.σ (segsLetters lo P ((ss.map flipSeg).reverse)) = (wordPerm T.σ (segsLetters lo P ss))⁻¹
  | [] => by simp [segsLetters]
  | s :: ss => by
      have hs := wordPerm_segLetters_flip T lo P hmate s
      rw [show (s.1, !s.2) = flipSeg s from rfl] at hs
      rw [List.map_cons, List.reverse_cons, segsLetters_append, segsLetters_cons lo P (flipSeg s) [],
        show segsLetters lo P [] = [] from rfl, List.append_nil, segsLetters_cons lo P s ss, wordPerm_append,
        wordPerm_append, wordPerm_segsLetters_flipRev ss, hs, mul_inv_rev]

include hmate in
/-- **A run read backwards at the lift after its segment is typed exactly when it is typed forward** (Lemma 14.37): the
run `n - 1 - j` of the genuine dual of a list of `n` segments, read from `l`, and the run `j` of the list, read from
the lift after the dual. -/
theorem segTyped_dual (S : List (ℕ × Bool)) (l : H) {j : ℕ} (hj : j < S.length) (h : H) :
    SegTyped T lo st tw P ((S.map flipSeg).reverse) l (S.length - 1 - j) h ↔
      SegTyped T lo st tw P S (wordPerm T.σ (segsLetters lo P ((S.map flipSeg).reverse)) * l) j h := by
  unfold SegTyped
  have hlen : ((S.map flipSeg).reverse).length = S.length := by simp
  have hget : ((S.map flipSeg).reverse).getD (S.length - 1 - j) (0, false) = flipSeg (S.getD j (0, false)) := by
    rw [List.getD_eq_getElem _ _ (by rw [hlen]; omega), List.getElem_reverse, List.getElem_map,
      List.getD_eq_getElem _ _ hj]
    congr 2
    simp only [List.length_map]
    omega
  have htake : ((S.map flipSeg).reverse).take (S.length - 1 - j) = ((S.drop (j + 1)).map flipSeg).reverse := by
    rw [List.take_reverse, List.length_map, List.map_drop]
    congr 2
    omega
  have hsplit : S = S.take j ++ S.getD j (0, false) :: S.drop (j + 1) := by
    rw [List.getD_eq_getElem _ _ hj, ← List.drop_eq_getElem_cons hj, List.take_append_drop]
  have hW : wordPerm T.σ (segsLetters lo P S) = wordPerm T.σ (segsLetters lo P (S.drop (j + 1))) *
      wordPerm T.σ (segLetters lo P (S.getD j (0, false))) * wordPerm T.σ (segsLetters lo P (S.take j)) := by
    conv_lhs => rw [hsplit]
    rw [segsLetters_append, segsLetters_cons, wordPerm_append, wordPerm_append, mul_assoc]
  rw [hget, htake, wordPerm_segsLetters_flipRev T lo P hmate, wordPerm_segsLetters_flipRev T lo P hmate, hW]
  set s := S.getD j (0, false)
  have hflip := typesPort_flip T lo st tw P hmate s
    ((wordPerm T.σ (segLetters lo P s))⁻¹ * (wordPerm T.σ (segsLetters lo P (S.drop (j + 1))))⁻¹ * l * h)
  rw [show wordPerm T.σ (segLetters lo P s) * ((wordPerm T.σ (segLetters lo P s))⁻¹ *
      (wordPerm T.σ (segsLetters lo P (S.drop (j + 1))))⁻¹ * l * h) =
    (wordPerm T.σ (segsLetters lo P (S.drop (j + 1))))⁻¹ * l * h by group] at hflip
  rw [show (s.1, !s.2) = flipSeg s from rfl] at hflip
  rw [hflip]
  have hu : (wordPerm T.σ (segLetters lo P s))⁻¹ * (wordPerm T.σ (segsLetters lo P (S.drop (j + 1))))⁻¹ * l * h =
      wordPerm T.σ (segsLetters lo P (S.take j)) * ((wordPerm T.σ (segsLetters lo P (S.drop (j + 1))) *
        wordPerm T.σ (segLetters lo P s) * wordPerm T.σ (segsLetters lo P (S.take j)))⁻¹ * l) * h := by
    group
  rw [hu]

end Dual

/-! ## The cap -/

section CapTyped

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H]
  (T : LiftedLetters RT R₀.letters H) (X : CompressedExpansion R₀.signature) (ws : WordProgram)
  (wp : CExpr R₀.signature → List ℕ)
  (st : ℕ × ℕ → H × Fin R₀.letters) (tw : ℕ → H) (P : DecoProgram) (segs : ℕ → List (ℕ × Bool))
  (e0 : ℕ) (addr : ℕ → ℕ) (ent : ℕ × Bool → List Bool) (rr : ℕ × Bool → ℕ → ℕ)

/-- The members of a capped node are the remaining members with the cap pairs substituted. -/
theorem members_capNodeW (p' : ℕ × Bool) (row : List (ℕ × Bool)) (x : NodeW R₀) :
    (capNodeW segs e0 addr ent p' row x).2.1 = (x.2.1.drop 2).map (List.map (capSubst (capPairs ent p' x))) := rfl

/-- The turns of a capped node are the substituted old turns followed by the new cap turn. -/
theorem turns_capNodeW (p' : ℕ × Bool) (row : List (ℕ × Bool)) (x : NodeW R₀) :
    (capNodeW segs e0 addr ent p' row x).2.2.1 =
      x.2.2.1.map (fun t => (t.1, t.2.map (capSubst (capPairs ent p' x)))) ++
        [(wordCount x.1, (DecoSel.cat (runSel segs (p'.1, !p'.2) (x.2.1.headD []))
          (runSel segs p' ((x.2.1.drop 1).headD []))).map (capSubst (capPairs ent p' x)))] := rfl

variable {T X ws wp st tw P segs e0 addr ent rr}

variable {p' : ℕ × Bool} {x : NodeW R₀} {ms0 ms1 : List AccTerm} {rest : List (List AccTerm)}

/-- The cap pairs have the length of the capped member lists. -/
theorem capPairs_length (hx : x.2.1 = ms0 :: ms1 :: rest) (h1 : ms1.length = ms0.length)
    (hle : (ent (p'.1, !p'.2)).length = ms0.length) : (capPairs ent p' x).length = ms0.length := by
  simp [capPairs, hx, h1, hle]

/-- **The pair `i` of a cap**: the run `i` of the first port and the run `n - 1 - i` of the second, the entering run
first. -/
theorem capPairs_getD (hx : x.2.1 = ms0 :: ms1 :: rest) (h1 : ms1.length = ms0.length)
    (hle : (ent (p'.1, !p'.2)).length = ms0.length) {i : ℕ} (hi : i < ms0.length) :
    (capPairs ent p' x).getD i (.one, .one) =
      if (ent (p'.1, !p'.2)).getD i false then (ms0.getD i .one, ms1.getD (ms0.length - 1 - i) .one)
      else (ms1.getD (ms0.length - 1 - i) .one, ms0.getD i .one) := by
  have hl := capPairs_length (p' := p') hx h1 hle
  rw [List.getD_eq_getElem _ _ (by omega)]
  simp only [capPairs, hx, List.headD_cons, List.drop_one, List.tail_cons, List.getElem_map, List.getElem_zip]
  rw [List.getD_eq_getElem _ _ (by omega), List.getElem_reverse]
  have h2 : ms0.length - 1 - i < ms1.length := by omega
  split_ifs <;> simp [h1, List.getElem?_eq_getElem hi, List.getElem?_eq_getElem h2]

/-- The cap pairs at an index pair the capped members there. -/
theorem capPairs_mem (hx : x.2.1 = ms0 :: ms1 :: rest) (h1 : ms1.length = ms0.length)
    (hle : (ent (p'.1, !p'.2)).length = ms0.length) {i : ℕ} (hi : i < ms0.length) :
    (capPairs ent p' x).getD i (.one, .one) ∈ capPairs ent p' x := by
  have hl := capPairs_length (p' := p') hx h1 hle
  rw [List.getD_eq_getElem _ _ (by omega)]
  exact List.getElem_mem _

/-- The member list of a capped node at `k` is the substituted member list of the rest. -/
theorem memberList_cap (hx : x.2.1 = ms0 :: ms1 :: rest) (row : List (ℕ × Bool)) (k : ℕ) :
    (capNodeW segs e0 addr ent p' row x).2.1.getD k [] = (rest.getD k []).map (capSubst (capPairs ent p' x)) := by
  rw [members_capNodeW, hx]
  simp only [List.drop_succ_cons, List.drop_zero]
  by_cases hk : k < rest.length
  · rw [List.getD_eq_getElem _ _ (by simpa using hk), List.getElem_map, List.getD_eq_getElem _ _ hk]
  · rw [List.getD_eq_default _ _ (by simpa using hk), List.getD_eq_default _ _ (by omega)]
    rfl

/-- The members of the runs of the other ports at a cap, read at the values of the frames that solve the
substitutions. -/
theorem eval_member_cap (hx : x.2.1 = ms0 :: ms1 :: rest) (row : List (ℕ × Bool)) (leaf fr' fr : ℕ → H)
    (hfr : ∀ c, (capSubst (capPairs ent p' x) c).eval leaf fr' = c.eval leaf fr) (k i : ℕ) :
    (((capNodeW segs e0 addr ent p' row x).2.1.getD k []).getD i .one).eval leaf fr' =
      ((x.2.1.getD (k + 2) []).getD i .one).eval leaf fr := by
  rw [memberList_cap (segs := segs) (e0 := e0) (addr := addr) hx row k, hx, List.getD_cons_succ,
    List.getD_cons_succ]
  by_cases hi : i < (rest.getD k []).length
  · rw [List.getD_eq_getElem _ _ (by simpa using hi), List.getElem_map, hfr, List.getD_eq_getElem _ _ hi]
  · rw [List.getD_eq_default _ _ (by simpa using hi), List.getD_eq_default _ _ (by omega)]
    rfl

variable (T X ws st tw P segs e0 addr ent) in
/-- **The runs of the other ports keep their lifts** at a cap, their members read at the values of the frames that
solve the substitutions. -/
theorem stRun_cap_old {row : List (ℕ × Bool)} (hx : x.2.1 = ms0 :: ms1 :: rest) (ρ : H) (leaf fr' fr : ℕ → H)
    (hfr : ∀ c, (capSubst (capPairs ent p' x) c).eval leaf fr' = c.eval leaf fr) (k i : ℕ) :
    StRun T X ws st tw P segs addr row (capNodeW segs e0 addr ent p' row x) ρ leaf fr' k i ↔
      StRun T X ws st tw P segs addr ((p'.1, !p'.2) :: p' :: row) x ρ leaf fr (k + 2) i := by
  unfold StRun
  rw [eval_member_cap hx row leaf fr' fr hfr k i, List.getD_cons_succ, List.getD_cons_succ]
  rfl

omit [Group H] in
/-- The entering frames of a port of a row are entering frames of the row. -/
theorem mem_rowFrames : ∀ (row : List (ℕ × Bool)) (mss : List (List AccTerm)) (k : ℕ), k < row.length →
    k < mss.length → ∀ j ∈ portFrames ent (row.getD k (0, false)) (mss.getD k []), j ∈ rowFrames ent row mss
  | [], _, _, h, _, _, _ => absurd h (by simp)
  | _ :: _, [], _, _, h, _, _ => absurd h (by simp)
  | q :: row, ms :: mss, 0, _, _, j, hj => by
      rw [rowFrames_cons]
      exact List.mem_append_left _ hj
  | q :: row, ms :: mss, k + 1, h1, h2, j, hj => by
      rw [rowFrames_cons]
      exact List.mem_append_right _ (mem_rowFrames row mss k (by simpa using h1) (by simpa using h2) j hj)

variable (rd : ℕ × Bool → List Bool) (rankOf : ℕ → ℕ)

/-- **The entering runs of the other ports are kept by the substitutions of a cap**: their frames are not those of the
cap. -/
theorem capSubst_keep {row : List (ℕ × Bool)} (hx : x.2.1 = ms0 :: ms1 :: rest)
    (hRk : RankInv ent rd rankOf rr ((p'.1, !p'.2) :: p' :: row) x)
    (hPR : PairsRanked rankOf (framePairs (capPairs ent p' x)))
    (hND : (enteringFrames (framePairs (capPairs ent p' x))).Nodup)
    (hEF : ∀ j, some j ∈ enteringFrames (framePairs (capPairs ent p' x)) →
      j ∈ portFrames ent (p'.1, !p'.2) ms0 ∨ j ∈ portFrames ent p' ms1)
    {k i : ℕ} (hk : k < row.length) (hi : i < (rest.getD k []).length)
    (he : (ent (row.getD k (0, false))).getD i false = true) :
    capSubst (capPairs ent p' x) ((rest.getD k []).getD i .one) = (rest.getD k []).getD i .one := by
  obtain ⟨hF, hnd⟩ := hRk
  rw [hx] at hF hnd
  have hkr : k < rest.length := by
    by_contra hn
    rw [List.getD_eq_default _ _ (by omega)] at hi
    simp at hi
  have hrank : RunRank ent rd rankOf rr (row.getD k (0, false)) i ((rest.getD k []).getD i .one) := by
    cases hF with
    | cons _ t =>
        cases t with
        | cons _ t' =>
            have hik : i < rest[k].length := by rwa [List.getD_eq_getElem _ _ hkr] at hi
            have := t'.get hk hkr i hik
            rw [List.getD_eq_getElem _ _ hk, List.getD_eq_getElem _ _ hkr, List.getD_eq_getElem _ _ hik]
            exact this
  rw [capSubst_framePairs _ _ le_rfl hND]
  refine capSubst_of_disjoint rankOf _ _ le_rfl hPR hND _ fun j hj hjE => ?_
  rcases hrank.1 he with ⟨P, j', hfm, hP, -⟩ | ⟨hm, -⟩
  · rw [(frameOf_spec _ P j' hfm).2, hP, List.nil_append, List.mem_singleton] at hj
    rw [hj] at hjE
    have hmem : j' ∈ rowFrames ent row rest := by
      refine mem_rowFrames row rest k hk hkr j' ?_
      have hi' : i < (rest.getD k []).length := hi
      exact mem_portFrames ent hi' he (by rw [List.getD_eq_getElem _ _ hi'] at hfm; rw [hfm]; rfl)
    rw [rowFrames_cons, rowFrames_cons] at hnd
    rcases hEF j' hjE with h0 | h1
    · exact (List.nodup_append.mp hnd).2.2 j' h0 j' (List.mem_append_right _ hmem) rfl
    · exact (List.nodup_append.mp (List.nodup_append.mp hnd).2.1).2.2 j' h1 j' hmem rfl
  · rw [hm] at hj
    exact absurd hj List.not_mem_nil

omit [Group H] in
/-- The expression of a capped node with words is the capped expression. -/
theorem capNodeW_fst' (row : List (ℕ × Bool)) :
    (capNodeW segs e0 addr ent p' row x).1 = capNode e0 addr p' row x.1 := rfl

variable (T X ws wp st tw P segs e0 addr ent rr) in
/-- **A cap keeps a typed state typed** Lemmas 14.34 and 14.37: the entering runs of the cap are
typed rank by rank, each from the leaving run paired with it, and the read cap reads the two ports. -/
theorem typedSt_capNodeW (hmate : ∀ x : Letter, T.σ (X.letterOf (dualLetter x)) = (T.σ (X.letterOf x))⁻¹)
    (hseg : ∀ q, segsLetters X.letterOf P (portSegsW segs q) = portWordLetters X ws addr q)
    (empty : ws.word e0 = []) {row : List (ℕ × Bool)} {mk : StartMarks} (hkeys : KeysOK x)
    (hslot : SlotsAt T X ws wp (portAt addr p'))
    (hlens : List.Forall₂ (fun q ms => ms.length = (portSegsW segs q).length) ((p'.1, !p'.2) :: p' :: row) x.2.1)
    (hRk : RankInv ent rd rankOf rr ((p'.1, !p'.2) :: p' :: row) x)
    (hle : (ent (p'.1, !p'.2)).length = (x.2.1.headD []).length)
    (mE : ∀ i < (x.2.1.headD []).length,
      (ent p').getD ((x.2.1.headD []).length - 1 - i) false = !(ent (p'.1, !p'.2)).getD i false)
    (mR : ∀ i < (x.2.1.headD []).length, rr p' ((x.2.1.headD []).length - 1 - i) = rr (p'.1, !p'.2) i)
    (h : TypedSt T X ws wp st tw P segs addr ent rr ((p'.1, !p'.2) :: p' :: row) x mk) :
    TypedSt T X ws wp st tw P segs addr ent rr row (capNodeW segs e0 addr ent p' row x) mk := by
  obtain ⟨ms0, ms1, rest, hx, h0, h1', hrestF⟩ : ∃ ms0 ms1 rest, x.2.1 = ms0 :: ms1 :: rest ∧
      ms0.length = (portSegsW segs (p'.1, !p'.2)).length ∧ ms1.length = (portSegsW segs p').length ∧
      List.Forall₂ (fun q ms => ms.length = (portSegsW segs q).length) row rest := by
    cases h' : x.2.1 with
    | nil => rw [h'] at hlens; cases hlens
    | cons ms0 t =>
        cases t with
        | nil => rw [h'] at hlens; cases hlens with | cons _ b => cases b
        | cons ms1 rest =>
            rw [h'] at hlens
            cases hlens with
            | cons a b => cases b with | cons c d => exact ⟨ms0, ms1, rest, rfl, a, c, d⟩
  have hdualLen : (portSegsW segs (p'.1, !p'.2)).length = (portSegsW segs p').length := by
    rw [portSegsW_dual]
    simp
  have h1 : ms1.length = ms0.length := by rw [h1', ← hdualLen, ← h0]
  have hx0 : x.2.1.headD [] = ms0 := by rw [hx]; rfl
  have hx1 : (x.2.1.drop 1).headD [] = ms1 := by rw [hx]; rfl
  rw [hx0] at hle mE mR
  obtain ⟨hPR, hND, hEF, -⟩ := capPairs_ranked ent rd rankOf rr p' row x hRk ms0.length (by rw [hx0])
    (by rw [hx1, h1]) hle mE mR
  have hEF' : ∀ j, some j ∈ enteringFrames (framePairs (capPairs ent p' x)) →
      j ∈ portFrames ent (p'.1, !p'.2) ms0 ∨ j ∈ portFrames ent p' ms1 := by
    intro j hj
    have := hEF j hj
    rwa [hx0, hx1] at this
  intro ρ leaf fr' hleaf' hrd'
  have hleaf : LeafAt T X ws x.1 ρ leaf := by
    intro j hj
    have := hleaf' j (by rwa [capNodeW_fst', varKinds_capNode])
    rwa [capNodeW_fst', occLifts_capNode] at this
  have hrd : ReadsAt T X ws st mk x.1 ρ := by
    intro m hm a l hy
    exact hrd' m hm a l (by rw [capNodeW_fst', varLifts_capNode]; exact hy)
  obtain ⟨fr, hfr⟩ := capSubst_eval leaf (capPairs ent p' x).length (capPairs ent p' x) le_rfl fr'
  obtain ⟨hR, hL, hT⟩ := h ρ leaf fr hleaf hrd
  -- the lifts of the two capped ports
  have hWA : wordPerm T.σ (segsLetters X.letterOf P (portSegsW segs (p'.1, !p'.2))) =
      (wordPerm T.σ (segsLetters X.letterOf P (portSegsW segs p')))⁻¹ :=
    wordPerm_segsLetters_dual T X.letterOf P hmate segs p'
  have hκ : rowPortLift T X ws addr ((p'.1, !p'.2) :: p' :: row) ρ 1 =
      wordPerm T.σ (segsLetters X.letterOf P (portSegsW segs (p'.1, !p'.2))) *
        rowPortLift T X ws addr ((p'.1, !p'.2) :: p' :: row) ρ 0 := by
    simp only [rowPortLift, List.drop_zero, List.drop_one, List.tail_cons]
    rw [rowWordLetters_cons X ws addr (p'.1, !p'.2), leftLift_append, ← hseg (p'.1, !p'.2)]
    simp only [leftLift]
    group
  have hκ0 : rowPortLift T X ws addr ((p'.1, !p'.2) :: p' :: row) ρ 0 =
      leftLift T.σ (rowWordLetters X ws addr row) ρ := by
    simp only [rowPortLift, List.drop_zero]
    rw [rowWordLetters_cons X ws addr (p'.1, !p'.2), rowWordLetters_cons X ws addr p', leftLift_append, leftLift_append,
      ← hseg (p'.1, !p'.2), ← hseg p']
    simp only [leftLift]
    rw [hWA]
    group
  -- the runs of the two capped ports
  have st0 : ∀ i, StRun T X ws st tw P segs addr ((p'.1, !p'.2) :: p' :: row) x ρ leaf fr 0 i ↔
      SegTyped T X.letterOf st tw P (portSegsW segs (p'.1, !p'.2))
        (rowPortLift T X ws addr ((p'.1, !p'.2) :: p' :: row) ρ 0) i ((ms0.getD i .one).eval leaf fr) := by
    intro i
    simp only [StRun, hx, List.getD_cons_zero]
  have st1 : ∀ j, StRun T X ws st tw P segs addr ((p'.1, !p'.2) :: p' :: row) x ρ leaf fr 1 j ↔
      SegTyped T X.letterOf st tw P (portSegsW segs p')
        (rowPortLift T X ws addr ((p'.1, !p'.2) :: p' :: row) ρ 1) j ((ms1.getD j .one).eval leaf fr) := by
    intro j
    simp only [StRun, hx, List.getD_cons_succ, List.getD_cons_zero]
  have pairDual : ∀ i < ms0.length, ∀ hv : H,
      SegTyped T X.letterOf st tw P (portSegsW segs (p'.1, !p'.2))
          (rowPortLift T X ws addr ((p'.1, !p'.2) :: p' :: row) ρ 0) i hv ↔
        SegTyped T X.letterOf st tw P (portSegsW segs p')
          (rowPortLift T X ws addr ((p'.1, !p'.2) :: p' :: row) ρ 1) (ms0.length - 1 - i) hv := by
    intro i hi hv
    have hj : ms0.length - 1 - i < (portSegsW segs p').length := by omega
    have := segTyped_dual T X.letterOf st tw P hmate (portSegsW segs p')
      (rowPortLift T X ws addr ((p'.1, !p'.2) :: p' :: row) ρ 0) hj hv
    rw [← portSegsW_dual, show (portSegsW segs p').length - 1 - (ms0.length - 1 - i) = i by omega] at this
    rw [hκ]
    exact this
  -- the paired runs agree at the values of the frames
  have agree : ∀ i < ms0.length, (frameOf ((capPairs ent p' x).getD i (.one, .one)).1).isSome →
      ((capPairs ent p' x).getD i (.one, .one)).1.eval leaf fr =
        ((capPairs ent p' x).getD i (.one, .one)).2.eval leaf fr := by
    intro i hi hs
    rw [← hfr, ← hfr]
    exact capSubst_agree_framePairs rankOf leaf _ hPR hND _ (capPairs_mem hx h1 hle hi) hs fr'
  -- the entering runs of the cap are typed rank by rank
  have claim : ∀ R : ℕ, (∀ k i, RunIdx ((p'.1, !p'.2) :: p' :: row) x (k + 2) i →
        RunEnt ent ((p'.1, !p'.2) :: p' :: row) (k + 2) i → RunFrame x (k + 2) i →
        runRank rr ((p'.1, !p'.2) :: p' :: row) (k + 2) i < R →
          StRun T X ws st tw P segs addr ((p'.1, !p'.2) :: p' :: row) x ρ leaf fr (k + 2) i) →
      ∀ r ≤ R, ∀ k i, k < 2 → RunIdx ((p'.1, !p'.2) :: p' :: row) x k i →
        RunEnt ent ((p'.1, !p'.2) :: p' :: row) k i → RunFrame x k i →
        runRank rr ((p'.1, !p'.2) :: p' :: row) k i < r →
          StRun T X ws st tw P segs addr ((p'.1, !p'.2) :: p' :: row) x ρ leaf fr k i := by
    intro R hout r
    induction r with
    | zero => intro _ k i _ _ _ _ hrk; omega
    | succ r ih =>
        intro hr k i hk2 hidx he hf hrk
        by_cases hlt : runRank rr ((p'.1, !p'.2) :: p' :: row) k i < r
        · exact ih (by omega) k i hk2 hidx he hf hlt
        · have hrk' : runRank rr ((p'.1, !p'.2) :: p' :: row) k i = r := by omega
          have hyp : ∀ k' i', RunIdx ((p'.1, !p'.2) :: p' :: row) x k' i' →
              RunEnt ent ((p'.1, !p'.2) :: p' :: row) k' i' → RunFrame x k' i' →
              runRank rr ((p'.1, !p'.2) :: p' :: row) k' i' < r →
                StRun T X ws st tw P segs addr ((p'.1, !p'.2) :: p' :: row) x ρ leaf fr k' i' := by
            intro k' i' a b c d
            by_cases hk' : k' < 2
            · exact ih (by omega) k' i' hk' a b c d
            · obtain ⟨m, rfl⟩ : ∃ m, k' = m + 2 := ⟨k' - 2, by omega⟩
              exact hout m i' a b c (by omega)
          have hLr := hL r hyp
          interval_cases k
          · -- an entering run of the first port: its pair is the run `n - 1 - i` of the second
            have hi : i < ms0.length := by simpa [RunIdx, hx] using hidx.2
            have heA : (ent (p'.1, !p'.2)).getD i false = true := he
            have hpart := hLr 1 (ms0.length - 1 - i) ⟨by simp, by simp [hx, h1]; omega⟩
              (by simp only [RunEnt, List.getD_cons_succ, List.getD_cons_zero]; rw [mE i hi, heA]; simp)
              (by simp only [runRank, List.getD_cons_succ, List.getD_cons_zero]; rw [mR i hi]
                  simp only [runRank, List.getD_cons_zero] at hrk'; omega)
            have hq := capPairs_getD hx h1 hle hi
            rw [heA] at hq
            simp only [↓reduceIte] at hq
            have hs : (frameOf ((capPairs ent p' x).getD i (.one, .one)).1).isSome := by
              rw [hq]
              simpa [RunFrame, hx] using hf
            have heq := agree i hi hs
            rw [hq] at heq
            rw [st0, pairDual i hi, heq]
            exact (st1 _).mp hpart
          · -- an entering run of the second port: its pair is the run `n - 1 - i` of the first
            have hi : i < ms0.length := by have := hidx.2; simp [hx] at this; omega
            set i₀ := ms0.length - 1 - i with hi₀
            have hi₀l : i₀ < ms0.length := by omega
            have hback : ms0.length - 1 - i₀ = i := by omega
            have heB : (ent p').getD i false = true := he
            have heA : (ent (p'.1, !p'.2)).getD i₀ false = false := by
              have := mE i₀ hi₀l
              rw [hback, heB] at this
              cases hA : (ent (p'.1, !p'.2)).getD i₀ false
              · rfl
              · rw [hA] at this; simp at this
            have hpart := hLr 0 i₀ ⟨by simp, by simpa [hx] using hi₀l⟩
              (by simp only [RunEnt, List.getD_cons_zero]; rw [heA]; simp)
              (by simp only [runRank, List.getD_cons_zero]; rw [← mR i₀ hi₀l, hback]
                  simp only [runRank, List.getD_cons_succ, List.getD_cons_zero] at hrk'; omega)
            have hq := capPairs_getD hx h1 hle hi₀l
            rw [heA, hback] at hq
            simp only [Bool.false_eq_true, ↓reduceIte] at hq
            have hs : (frameOf ((capPairs ent p' x).getD i₀ (.one, .one)).1).isSome := by
              rw [hq]
              simpa [RunFrame, hx] using hf
            have heq := agree i₀ hi₀l hs
            rw [hq] at heq
            rw [st1, ← hback, ← pairDual i₀ hi₀l, hback, heq]
            exact (st0 _).mp hpart
  -- the runs of the cap state are the runs of the other ports of the state
  have idxC : ∀ k i, RunIdx row (capNodeW segs e0 addr ent p' row x) k i ↔
      RunIdx ((p'.1, !p'.2) :: p' :: row) x (k + 2) i := by
    intro k i
    simp only [RunIdx, List.length_cons, memberList_cap (segs := segs) (e0 := e0) (addr := addr) hx row k,
      List.length_map, hx, List.getD_cons_succ]
    omega
  have entC : ∀ k i, RunEnt ent row k i ↔ RunEnt ent ((p'.1, !p'.2) :: p' :: row) (k + 2) i := by
    intro k i
    simp only [RunEnt, List.getD_cons_succ]
  have rkC : ∀ k i, runRank rr row k i = runRank rr ((p'.1, !p'.2) :: p' :: row) (k + 2) i := by
    intro k i
    simp only [runRank, List.getD_cons_succ]
  have stC := stRun_cap_old T X ws st tw P segs e0 addr ent (row := row) hx ρ leaf fr' fr hfr
  have frC : ∀ k i, RunIdx row (capNodeW segs e0 addr ent p' row x) k i → RunEnt ent row k i →
      (RunFrame (capNodeW segs e0 addr ent p' row x) k i ↔ RunFrame x (k + 2) i) := by
    intro k i hidx he
    have hk : k < row.length := hidx.1
    have hi : i < (rest.getD k []).length := by
      have := hidx.2
      rwa [memberList_cap (segs := segs) (e0 := e0) (addr := addr) hx row k, List.length_map] at this
    simp only [RunFrame]
    rw [memberList_cap (segs := segs) (e0 := e0) (addr := addr) hx row k,
      List.getD_eq_getElem _ _ (by simpa using hi), List.getElem_map, ← List.getD_eq_getElem _ _ hi,
      capSubst_keep rd rankOf hx hRk hPR hND hEF' hk hi he, hx, List.getD_cons_succ, List.getD_cons_succ]
  refine ⟨fun k i hidx he hf => ?_, fun R hyp k i hidx he hr => ?_, fun hyp t ht => ?_⟩
  · -- the read runs
    exact (stC k i).mpr (hR (k + 2) i ((idxC k i).mp hidx) ((entC k i).mp he) (by rwa [← frC k i hidx he]))
  · -- the leaving runs of rank at most `R`
    have hout : ∀ k i, RunIdx ((p'.1, !p'.2) :: p' :: row) x (k + 2) i →
        RunEnt ent ((p'.1, !p'.2) :: p' :: row) (k + 2) i → RunFrame x (k + 2) i →
        runRank rr ((p'.1, !p'.2) :: p' :: row) (k + 2) i < R →
          StRun T X ws st tw P segs addr ((p'.1, !p'.2) :: p' :: row) x ρ leaf fr (k + 2) i := by
      intro k i a b c d
      exact (stC k i).mp (hyp k i ((idxC k i).mpr a) ((entC k i).mpr b)
        ((frC k i ((idxC k i).mpr a) ((entC k i).mpr b)).mpr c) (by rwa [rkC]))
    have hcl := claim R hout R le_rfl
    have hall : ∀ k i, RunIdx ((p'.1, !p'.2) :: p' :: row) x k i → RunEnt ent ((p'.1, !p'.2) :: p' :: row) k i →
        RunFrame x k i → runRank rr ((p'.1, !p'.2) :: p' :: row) k i < R →
          StRun T X ws st tw P segs addr ((p'.1, !p'.2) :: p' :: row) x ρ leaf fr k i := by
      intro k i a b c d
      by_cases hk : k < 2
      · exact hcl k i hk a b c d
      · obtain ⟨m, rfl⟩ : ∃ m, k = m + 2 := ⟨k - 2, by omega⟩
        exact hout m i a b c d
    exact (stC k i).mpr (hL R hall (k + 2) i ((idxC k i).mp hidx) (by rwa [← entC k i]) (by rwa [← rkC k i]))
  · -- the turns
    have hout : ∀ k i, RunIdx ((p'.1, !p'.2) :: p' :: row) x (k + 2) i →
        RunEnt ent ((p'.1, !p'.2) :: p' :: row) (k + 2) i → RunFrame x (k + 2) i →
          StRun T X ws st tw P segs addr ((p'.1, !p'.2) :: p' :: row) x ρ leaf fr (k + 2) i := by
      intro k i a b c
      exact (stC k i).mp (hyp k i ((idxC k i).mpr a) ((entC k i).mpr b)
        ((frC k i ((idxC k i).mpr a) ((entC k i).mpr b)).mpr c))
    have hallEnt : ∀ k i, RunIdx ((p'.1, !p'.2) :: p' :: row) x k i →
        RunEnt ent ((p'.1, !p'.2) :: p' :: row) k i → RunFrame x k i →
          StRun T X ws st tw P segs addr ((p'.1, !p'.2) :: p' :: row) x ρ leaf fr k i := by
      intro k i a b c
      by_cases hk : k < 2
      · exact claim (runRank rr ((p'.1, !p'.2) :: p' :: row) k i + 1) (fun k' i' a' b' c' _ => hout k' i' a' b' c')
          _ le_rfl k i hk a b c (by omega)
      · obtain ⟨m, rfl⟩ : ∃ m, k = m + 2 := ⟨k - 2, by omega⟩
        exact hout m i a b c
    have hturns := hT hallEnt
    have hallRuns : ∀ k i, RunIdx ((p'.1, !p'.2) :: p' :: row) x k i →
        StRun T X ws st tw P segs addr ((p'.1, !p'.2) :: p' :: row) x ρ leaf fr k i := by
      intro k i a
      by_cases he : RunEnt ent ((p'.1, !p'.2) :: p' :: row) k i
      · by_cases hf : RunFrame x k i
        · exact hallEnt k i a he hf
        · exact hR k i a he hf
      · exact hL (runRank rr ((p'.1, !p'.2) :: p' :: row) k i) (fun k' i' a' b' c' _ => hallEnt k' i' a' b' c')
          k i a he le_rfl
    have e : ((fun a : AccTerm => a.eval leaf fr') ∘ capSubst (capPairs ent p' x)) = fun a => a.eval leaf fr :=
      funext hfr
    rw [turns_capNodeW, List.mem_append, List.mem_singleton] at ht
    rcases ht with ht | rfl
    · -- the oracle values of the state
      obtain ⟨t₀, ht₀, rfl⟩ := List.mem_map.mp ht
      simp only
      rw [slotLift_capNodeW_old T X ws wp segs e0 addr ent empty p' row x ρ (hkeys.2 t₀ ht₀), DecoSel.map_map', e]
      exact hturns t₀ ht₀
    · -- the read cap
      rw [slotLift_capNodeW_cap T X ws wp segs e0 addr ent empty p' row x ρ, (hslot _).2]
      refine typedSelLH_posLifts T X.letterOf st tw P _ _ _ (wordPerm_turnLetters T X ws hmate _) ?_ ?_
      · have hTL : turnLetters X ws (portAt addr p') =
            portWordLetters X ws addr (p'.1, !p'.2) ++ portWordLetters X ws addr p' := rfl
        rw [hTL, decoSelLetters_map, decoSelLetters_map, hx0, hx1,
          decoSelLetters_pairTurn X.letterOf P segs p' ms0 ms1 h0.symm h1'.symm, hseg, hseg]
      simp only [DecoSel.map, runSel_map', List.map_map, e, hx0, hx1]
      rw [← hκ0]
      simp only [TypedSelH]
      have hdl : decoSelLetters X.letterOf P (runSel (R := R₀) segs (p'.1, !p'.2)
          (ms0.map fun a => a.eval leaf fr)) = segsLetters X.letterOf P (portSegsW segs (p'.1, !p'.2)) :=
        decoSelLetters_segs X.letterOf P _ _ (by simp [h0])
      rw [hdl, ← hκ]
      refine ⟨(typedSelH_runSel_iff T X.letterOf st tw P segs _ ms0 _ rfl h0 _).mpr fun i hi => ?_,
        (typedSelH_runSel_iff T X.letterOf st tw P segs _ ms1 _ rfl h1' _).mpr fun j hj => ?_⟩
      · exact (st0 i).mp (hallRuns 0 i ⟨by simp, by simpa [hx] using hi⟩)
      · exact (st1 j).mp (hallRuns 1 j ⟨by simp, by simpa [hx] using hj⟩)

end CapTyped

end SymPlGH.Record.Direct
