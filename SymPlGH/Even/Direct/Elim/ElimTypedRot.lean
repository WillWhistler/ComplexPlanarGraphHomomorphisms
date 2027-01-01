module

public import SymPlGH.Even.Direct.Elim.ElimTypedState

/-!
# The rotation keeps a typed state typed

Lemma 13.25 (the propagation of the lifts) and Lemma 14.37, on the rotation of a node of the
elimination (the snake of Lemma 14.23).

The rotation of a node by its first port `p` reads the inner state at the left lift `λ` of the word of `p` and moves
`p` to the end of the row, at the left lift `λ`. Every run of `p` takes the inverse of the top label of the state on
the left; the top label is the twist `μ⁻¹ λ` of the state at `λ` (`eval_rootTerm_state`, `μ` the left lift of its
output), so the product of the lift and the twist of every moved run is the one before (`stRun_rot_new`). The other
ports keep their lifts and members (`stRun_rot_old`). The read cup reads the moved port forward and its genuine dual,
the read cap the port before the move and its genuine dual, both typed when the runs of `p` are
(`typedSelH_runSel_dual`). So a typed state stays typed (`typedSt_rotNodeW`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Record.EvenProg
open PlanarCounting.Statement (ExactFieldPresentation)

section Rot

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H]
  (T : LiftedLetters RT R₀.letters H) (X : CompressedExpansion R₀.signature) (ws : WordProgram)
  (st : ℕ × ℕ → H × Fin R₀.letters) (tw : ℕ → H) (P : DecoProgram) (segs : ℕ → List (ℕ × Bool))
  (e0 : ℕ) (addr : ℕ → ℕ) (ent : ℕ × Bool → List Bool) (rr : ℕ × Bool → ℕ → ℕ)

/-- An old entry of the rotated row is the next entry of the original row. -/
theorem getD_rot_old {α : Type} {row : List α} {k : ℕ} (hk : k < row.length) (p d : α) :
    (row ++ [p]).getD k d = (p :: row).getD (k + 1) d := by
  rw [List.getD_cons_succ, List.getD_append _ _ _ _ hk]

/-- The new last entry of the rotated row is the rotated port. -/
theorem getD_rot_new {α : Type} (row : List α) (p d : α) : (row ++ [p]).getD row.length d = p := by
  rw [List.getD_append_right _ _ _ _ le_rfl, Nat.sub_self]
  rfl

/-- The port lift of an old entry of the rotated row is the lift in the original row, shifted by the
rotated port. -/
theorem portLift_rot_old (p : ℕ × Bool) (row : List (ℕ × Bool)) (ρ : H) {k : ℕ} (hk : k < row.length) :
    rowPortLift T X ws addr (row ++ [p]) ρ k =
      rowPortLift T X ws addr (p :: row) (leftLift T.σ (portWordLetters X ws addr p) ρ) (k + 1) := by
  unfold rowPortLift
  rw [List.drop_append_of_le_length hk.le, rowWordLetters_append, List.drop_succ_cons, leftLift_append]
  congr 2
  simp [rowWordLetters, portWordLetters]

/-- The port lift of the new last entry is the left lift of the rotated port. -/
theorem portLift_rot_new (p : ℕ × Bool) (row : List (ℕ × Bool)) (ρ : H) :
    rowPortLift T X ws addr (row ++ [p]) ρ row.length = leftLift T.σ (portWordLetters X ws addr p) ρ := by
  unfold rowPortLift
  rw [List.drop_left]
  simp [rowWordLetters, portWordLetters]

/-- The port lift at zero is the left lift of the whole row. -/
theorem portLift_zero (row : List (ℕ × Bool)) (ρ : H) :
    rowPortLift T X ws addr row ρ 0 = leftLift T.σ (rowWordLetters X ws addr row) ρ := by
  simp [rowPortLift]

/-- The members of the runs of a rotated state. -/
theorem members_rotNodeW (p : ℕ × Bool) (row : List (ℕ × Bool)) (x : NodeW R₀) :
    (rotNodeW segs e0 addr p row x).2.1 =
      x.2.1.tail ++ [(x.2.1.headD []).map fun a => AccTerm.mul (.inv (rootTerm x.1 0)) a] := rfl

variable {T X ws st tw P segs e0 addr ent rr}

variable {p : ℕ × Bool} {row : List (ℕ × Bool)} {x : NodeW R₀} {ms : List AccTerm} {mss : List (List AccTerm)}

/-- The member list of a rotated node at an old index is the next member list. -/
theorem memberList_rot_old (hx : x.2.1 = ms :: mss) (hmss : mss.length = row.length) {k : ℕ} (hk : k < row.length) :
    (rotNodeW segs e0 addr p row x).2.1.getD k [] = x.2.1.getD (k + 1) [] := by
  rw [members_rotNodeW, hx, List.tail_cons, List.getD_append _ _ _ _ (by omega), List.getD_cons_succ]

/-- The member list of a rotated node at the new index is the rotated members. -/
theorem memberList_rot_new (hx : x.2.1 = ms :: mss) (hmss : mss.length = row.length) :
    (rotNodeW segs e0 addr p row x).2.1.getD row.length [] =
      ms.map fun a => AccTerm.mul (.inv (rootTerm x.1 0)) a := by
  rw [members_rotNodeW, hx, List.tail_cons, List.headD_cons, ← hmss]
  exact getD_rot_new mss _ []

/-- A member of a rotated node at the new index is the rotated member. -/
theorem member_rot_new (hx : x.2.1 = ms :: mss) (hmss : mss.length = row.length) {i : ℕ} (hi : i < ms.length) :
    ((rotNodeW segs e0 addr p row x).2.1.getD row.length []).getD i .one =
      AccTerm.mul (.inv (rootTerm x.1 0)) (ms.getD i .one) := by
  rw [memberList_rot_new hx hmss, List.getD_eq_getElem _ _ (by simpa using hi), List.getElem_map,
    List.getD_eq_getElem _ _ hi]

variable (T X ws st tw P segs e0 addr ent rr) in
/-- **The runs of the other ports keep their lifts and members** under a rotation. -/
theorem stRun_rot_old (hx : x.2.1 = ms :: mss) (hmss : mss.length = row.length) (ρ : H) (leaf fr : ℕ → H)
    {k : ℕ} (hk : k < row.length) (i : ℕ) :
    StRun T X ws st tw P segs addr (row ++ [p]) (rotNodeW segs e0 addr p row x) ρ leaf fr k i ↔
      StRun T X ws st tw P segs addr (p :: row) x (leftLift T.σ (portWordLetters X ws addr p) ρ) leaf fr (k + 1) i := by
  unfold StRun
  rw [getD_rot_old hk, portLift_rot_old T X ws addr p row ρ hk, memberList_rot_old hx hmss hk]

variable (T X ws st tw P segs e0 addr ent rr) in
/-- **The moved runs keep the product of their lift and their twist** Lemma 13.25: the top label of the state
read at `λ` is its twist `μ⁻¹ λ`, `μ` the left lift of its row. -/
theorem stRun_rot_new (hx : x.2.1 = ms :: mss) (hmss : mss.length = row.length) (ρ : H) (leaf fr : ℕ → H)
    (hroot : (rootTerm x.1 0).eval leaf fr =
      (leftLift T.σ (rowWordLetters X ws addr (p :: row)) (leftLift T.σ (portWordLetters X ws addr p) ρ))⁻¹ *
        leftLift T.σ (portWordLetters X ws addr p) ρ)
    {i : ℕ} (hi : i < ms.length) :
    StRun T X ws st tw P segs addr (row ++ [p]) (rotNodeW segs e0 addr p row x) ρ leaf fr row.length i ↔
      StRun T X ws st tw P segs addr (p :: row) x (leftLift T.σ (portWordLetters X ws addr p) ρ) leaf fr 0 i := by
  unfold StRun
  rw [getD_rot_new, List.getD_cons_zero, portLift_rot_new, member_rot_new hx hmss hi, portLift_zero, hx,
    List.getD_cons_zero]
  simp only [AccTerm.eval, hroot, mul_inv_rev, inv_inv]
  exact segTyped_lift T X st tw P _ _ _ _ _


end Rot

/-! ## The read cup and the read cap of a port -/

section PairTurn

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H]
  (T : LiftedLetters RT R₀.letters H) (lo : Letter → Fin R₀.letters) (st : ℕ × ℕ → H × Fin R₀.letters)
  (tw : ℕ → H) (P : DecoProgram) (segs : ℕ → List (ℕ × Bool))

/-- **The runs of a port are typed exactly when each run is**, its member read through `ev`. -/
theorem typedSelH_runSel_iff (q : ℕ × Bool) (ms : List AccTerm) (ev : AccTerm → H) (hev : ev .one = 1)
    (hl : ms.length = (portSegsW segs q).length) (l : H) :
    TypedSelH T lo st tw P (runSel segs q (ms.map ev)) l ↔
      ∀ i < ms.length, SegTyped T lo st tw P (portSegsW segs q) l i (ev (ms.getD i .one)) := by
  rw [runSel, typedSelH_segs T lo st tw P _ _ l (by simp [hl]), ← hl]
  refine forall_congr' fun i => imp_congr_right fun _ => ?_
  have e : (ms.map ev).getD i 1 = ev (ms.getD i .one) := by
    rw [← hev, List.getD_map]
  rw [e]

variable (hmate : ∀ x : Letter, T.σ (lo (dualLetter x)) = (T.σ (lo x))⁻¹)

include hmate in
/-- **A read cup or read cap of a port is typed exactly when the runs of the port are**: it reads the genuine dual of
the port at the lift after it, then the port. -/
theorem typedSelH_pairTurn (q : ℕ × Bool) (hs : List H) (hl : (portSegsW segs q).length = hs.length) (l : H) :
    TypedSelH T lo st tw P (.cat (runSel segs (q.1, !q.2) hs.reverse) (runSel segs q hs))
        (wordPerm T.σ (segsLetters lo P (portSegsW segs q)) * l) ↔
      TypedSelH T lo st tw P (runSel segs q hs) l := by
  have hl' : (portSegsW segs (q.1, !q.2)).length = hs.reverse.length := by
    rw [portSegsW_dual]
    simpa using hl
  have hlet : decoSelLetters lo P (runSel (R := R₀) segs (q.1, !q.2) hs.reverse) =
      segsLetters lo P (portSegsW segs (q.1, !q.2)) :=
    decoSelLetters_segs lo P _ _ hl'
  simp only [TypedSelH]
  rw [hlet, wordPerm_segsLetters_dual T lo P hmate, inv_mul_cancel_left,
    typedSelH_runSel_dual T lo st tw P hmate segs q hs hl l]
  exact and_self_iff

end PairTurn

/-! ## The rotation -/

section RotTyped

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H]
  (T : LiftedLetters RT R₀.letters H) (X : CompressedExpansion R₀.signature) (ws : WordProgram)
  (wp : CExpr R₀.signature → List ℕ)
  (st : ℕ × ℕ → H × Fin R₀.letters) (tw : ℕ → H) (P : DecoProgram) (segs : ℕ → List (ℕ × Bool))
  (e0 : ℕ) (addr : ℕ → ℕ) (ent : ℕ × Bool → List Bool) (rr : ℕ × Bool → ℕ → ℕ)

/-- The turns of a rotated node, in closed form. -/
theorem turns_rotNodeW (p : ℕ × Bool) (row : List (ℕ × Bool)) (x : NodeW R₀) :
    (rotNodeW segs e0 addr p row x).2.2.1 =
      [(0, .cat (runSel segs (p.1, !p.2) ((x.2.1.headD []).map fun a => AccTerm.mul (.inv (rootTerm x.1 0)) a).reverse)
        (runSel segs p ((x.2.1.headD []).map fun a => AccTerm.mul (.inv (rootTerm x.1 0)) a)))] ++
      shiftTurns 2 0 x.2.2.1 ++
      [(wordCount (CExpr.comp (.cup ((portAt addr p).1, !(portAt addr p).2))
          (.tensor (.tensor (.identity ((portAt addr p).1, !(portAt addr p).2)) x.1) (.identity (portAt addr p)))),
        .cat (runSel segs (p.1, !p.2) (x.2.1.headD []).reverse) (runSel segs p (x.2.1.headD [])))] := rfl

/-- The read cap of a rotation is read at the lift after the moved port read at the left lift of the old row. -/
theorem lift_rot_cap (p : ℕ × Bool) (row : List (ℕ × Bool)) (ρ : H) :
    leftLift T.σ (rowWordLetters X ws addr (row ++ [p])) ρ =
      wordPerm T.σ (portWordLetters X ws addr p) *
        leftLift T.σ (rowWordLetters X ws addr (p :: row)) (leftLift T.σ (portWordLetters X ws addr p) ρ) := by
  have e1 : rowWordLetters X ws addr (row ++ [p]) = rowWordLetters X ws addr row ++ portWordLetters X ws addr p := by
    simp [rowWordLetters, portWordLetters]
  rw [e1, rowWordLetters_cons, leftLift_append, leftLift_append]
  simp only [leftLift]
  group

/-- **A rotation keeps a typed state typed** (Lemmas 13.25 and 14.37, the snake of Lemma 14.23). -/
theorem typedSt_rotNodeW (hmate : ∀ x : Letter, T.σ (X.letterOf (dualLetter x)) = (T.σ (X.letterOf x))⁻¹)
    (hseg : ∀ q, segsLetters X.letterOf P (portSegsW segs q) = portWordLetters X ws addr q)
    (empty : ws.word e0 = []) {p : ℕ × Bool} {row : List (ℕ × Bool)} {x : NodeW R₀} {mk : StartMarks}
    (htw : TwistOK T X ws addr (p :: row) x) (hkeys : KeysOK x) (hslot : SlotsAt T X ws wp (portAt addr p))
    (hlens : List.Forall₂ (fun q ms => ms.length = (portSegsW segs q).length) (p :: row) x.2.1)
    (h : TypedSt T X ws wp st tw P segs addr ent rr (p :: row) x mk) :
    TypedSt T X ws wp st tw P segs addr ent rr (row ++ [p]) (rotNodeW segs e0 addr p row x) (rotMarks mk) := by
  obtain ⟨ms, mss, hx, hms, hmssF⟩ : ∃ ms mss, x.2.1 = ms :: mss ∧ ms.length = (portSegsW segs p).length ∧
      List.Forall₂ (fun q ms => ms.length = (portSegsW segs q).length) row mss := by
    cases h' : x.2.1 with
    | nil => rw [h'] at hlens; cases hlens
    | cons ms mss =>
        rw [h'] at hlens
        cases hlens with
        | cons a b => exact ⟨ms, mss, rfl, a, b⟩
  have hmss : mss.length = row.length := hmssF.length_eq.symm
  intro ρ leaf fr hleaf hrd
  set lp := leftLift T.σ (portWordLetters X ws addr p) ρ with hlp
  have hleaf0 : LeafAt T X ws x.1 lp leaf := by
    intro j hj
    have := hleaf j (by rwa [rotNodeW_fst, varKinds_rotNode])
    rwa [rotNodeW_fst, occLifts_rotNode] at this
  have hrd0 : ReadsAt T X ws st mk x.1 lp := by
    intro m hm a l hy
    exact hrd m hm a l (by rw [rotNodeW_fst, varLifts_rotNode]; exact hy)
  have hroot : (rootTerm x.1 0).eval leaf fr = (leftLift T.σ (rowWordLetters X ws addr (p :: row)) lp)⁻¹ * lp :=
    htw lp leaf fr hleaf0
  have hW : wordPerm T.σ (segsLetters X.letterOf P (portSegsW segs p)) =
      wordPerm T.σ (portWordLetters X ws addr p) := by
    rw [hseg]
  have hρ : ρ = wordPerm T.σ (segsLetters X.letterOf P (portSegsW segs p)) * lp := by
    rw [hW, hlp, leftLift, mul_inv_cancel_left]
  obtain ⟨hR, hL, hT⟩ := h lp leaf fr hleaf0 hrd0
  -- the runs of the rotated state and of the state
  set x' := rotNodeW segs e0 addr p row x with hx'
  have hlen' : (row ++ [p]).length = row.length + 1 := by simp
  have idxOld : ∀ k i, k < row.length → (RunIdx (row ++ [p]) x' k i ↔ RunIdx (p :: row) x (k + 1) i) := by
    intro k i hk
    simp only [RunIdx, hlen', List.length_cons, hx', memberList_rot_old hx hmss hk]
    omega
  have idxNew : ∀ i, RunIdx (row ++ [p]) x' row.length i ↔ RunIdx (p :: row) x 0 i := by
    intro i
    simp only [RunIdx, hlen', List.length_cons, hx', memberList_rot_new hx hmss, hx, List.getD_cons_zero,
      List.length_map]
    omega
  have entOld : ∀ k i, k < row.length → (RunEnt ent (row ++ [p]) k i ↔ RunEnt ent (p :: row) (k + 1) i) := by
    intro k i hk
    simp only [RunEnt, getD_rot_old hk]
  have entNew : ∀ i, RunEnt ent (row ++ [p]) row.length i ↔ RunEnt ent (p :: row) 0 i := by
    intro i
    simp only [RunEnt, getD_rot_new, List.getD_cons_zero]
  have frOld : ∀ k i, k < row.length → (RunFrame x' k i ↔ RunFrame x (k + 1) i) := by
    intro k i hk
    simp only [RunFrame, hx', memberList_rot_old hx hmss hk]
  have frNew : ∀ i, i < ms.length → (RunFrame x' row.length i ↔ RunFrame x 0 i) := by
    intro i hi
    simp only [RunFrame, hx', member_rot_new hx hmss hi, frameOf_mul, Option.isSome_map, hx, List.getD_cons_zero]
  have rkOld : ∀ k i, k < row.length → runRank rr (row ++ [p]) k i = runRank rr (p :: row) (k + 1) i := by
    intro k i hk
    simp only [runRank, getD_rot_old hk]
  have rkNew : ∀ i, runRank rr (row ++ [p]) row.length i = runRank rr (p :: row) 0 i := by
    intro i
    simp only [runRank, getD_rot_new, List.getD_cons_zero]
  have hmsIdx : ∀ i, RunIdx (p :: row) x 0 i → i < ms.length := by
    intro i hi
    simpa [RunIdx, hx] using hi.2
  -- every run of the rotated state comes from a run of the state, and back
  have back : ∀ k i, RunIdx (row ++ [p]) x' k i →
      (k < row.length ∧ RunIdx (p :: row) x (k + 1) i) ∨ (k = row.length ∧ RunIdx (p :: row) x 0 i) := by
    intro k i hki
    by_cases hk : k < row.length
    · exact Or.inl ⟨hk, (idxOld k i hk).mp hki⟩
    · have hk' : k = row.length := by have := hki.1; rw [hlen'] at this; omega
      subst hk'
      exact Or.inr ⟨rfl, (idxNew i).mp hki⟩
  have forth : ∀ k i, RunIdx (p :: row) x k i →
      (∃ j, k = j + 1 ∧ j < row.length ∧ RunIdx (row ++ [p]) x' j i) ∨
        (k = 0 ∧ RunIdx (row ++ [p]) x' row.length i) := by
    intro k i hki
    cases k with
    | zero => exact Or.inr ⟨rfl, (idxNew i).mpr hki⟩
    | succ j =>
        have hj : j < row.length := by have := hki.1; simp only [List.length_cons] at this; omega
        exact Or.inl ⟨j, rfl, hj, (idxOld j i hj).mpr hki⟩
  -- the entering runs with a frame of rank below `r` pass from the rotated state to the state
  have hypBack : ∀ r : ℕ → Prop, (∀ k i, RunIdx (row ++ [p]) x' k i → RunEnt ent (row ++ [p]) k i → RunFrame x' k i →
      r (runRank rr (row ++ [p]) k i) → StRun T X ws st tw P segs addr (row ++ [p]) x' ρ leaf fr k i) →
      ∀ k i, RunIdx (p :: row) x k i → RunEnt ent (p :: row) k i → RunFrame x k i → r (runRank rr (p :: row) k i) →
        StRun T X ws st tw P segs addr (p :: row) x lp leaf fr k i := by
    intro r hyp k i hki he hf hr
    rcases forth k i hki with ⟨j, rfl, hj, hji⟩ | ⟨rfl, hi⟩
    · exact (stRun_rot_old T X ws st tw P segs e0 addr hx hmss ρ leaf fr hj i).mp
        (hyp j i hji ((entOld j i hj).mpr he) ((frOld j i hj).mpr hf) (by rwa [rkOld j i hj]))
    · have hi' := hmsIdx i hki
      exact (stRun_rot_new T X ws st tw P segs e0 addr hx hmss ρ leaf fr hroot hi').mp
        (hyp row.length i hi ((entNew i).mpr he) ((frNew i hi').mpr hf) (by rwa [rkNew i]))
  -- every typed run of the state gives the run of the rotated state
  have runForth : ∀ k i, RunIdx (row ++ [p]) x' k i →
      (k < row.length → StRun T X ws st tw P segs addr (p :: row) x lp leaf fr (k + 1) i) →
      (k = row.length → StRun T X ws st tw P segs addr (p :: row) x lp leaf fr 0 i) →
      StRun T X ws st tw P segs addr (row ++ [p]) x' ρ leaf fr k i := by
    intro k i hki hold hnew
    rcases back k i hki with ⟨hk, -⟩ | ⟨rfl, hidx⟩
    · exact (stRun_rot_old T X ws st tw P segs e0 addr hx hmss ρ leaf fr hk i).mpr (hold hk)
    · exact (stRun_rot_new T X ws st tw P segs e0 addr hx hmss ρ leaf fr hroot (hmsIdx i hidx)).mpr (hnew rfl)
  refine ⟨fun k i hki he hf => ?_, fun r hyp k i hki he hr => ?_, fun hyp t ht => ?_⟩
  · -- the read runs
    refine runForth k i hki (fun hk => ?_) (fun hk => ?_)
    · exact hR (k + 1) i ((idxOld k i hk).mp hki) ((entOld k i hk).mp he) (by rwa [← frOld k i hk])
    · subst hk
      have hidx := (idxNew i).mp hki
      exact hR 0 i hidx ((entNew i).mp he) (by rwa [← frNew i (hmsIdx i hidx)])
  · -- the leaving runs of rank at most `r`
    have hL' := hL r (hypBack (· < r) hyp)
    refine runForth k i hki (fun hk => ?_) (fun hk => ?_)
    · exact hL' (k + 1) i ((idxOld k i hk).mp hki) (by rwa [← entOld k i hk]) (by rwa [← rkOld k i hk])
    · subst hk
      exact hL' 0 i ((idxNew i).mp hki) (by rwa [← entNew i]) (by rwa [← rkNew i])
  · -- the turns
    have hyp0 := hypBack (fun _ => True) (fun k i a b c _ => hyp k i a b c)
    have hall : ∀ k i, RunIdx (p :: row) x k i → StRun T X ws st tw P segs addr (p :: row) x lp leaf fr k i := by
      intro k i hki
      by_cases he : RunEnt ent (p :: row) k i
      · by_cases hf : RunFrame x k i
        · exact hyp0 k i hki he hf trivial
        · exact hR k i hki he hf
      · exact hL (runRank rr (p :: row) k i) (fun k' i' a b c _ => hyp0 k' i' a b c trivial) k i hki he le_rfl
    have hturnsx := hT fun k i a b c => hyp0 k i a b c trivial
    -- the runs of the moved port
    have hport : ∀ i < ms.length, SegTyped T X.letterOf st tw P (portSegsW segs p)
        (leftLift T.σ (rowWordLetters X ws addr (p :: row)) lp) i ((ms.getD i .one).eval leaf fr) := by
      intro i hi
      have := hall 0 i ⟨by simp, by simpa [hx] using hi⟩
      simpa [StRun, portLift_zero, hx] using this
    have hTL : turnLetters X ws (portAt addr p) =
        portWordLetters X ws addr (p.1, !p.2) ++ portWordLetters X ws addr p := rfl
    have hlet : ∀ a b : List AccTerm, a.length = ms.length → b.length = ms.length →
        decoSelLetters X.letterOf P (DecoSel.cat (runSel (R := R₀) segs (p.1, !p.2) a) (runSel segs p b)) =
          turnLetters X ws (portAt addr p) := by
      intro a b ha hb
      have hd : (portSegsW segs (p.1, !p.2)).length = (portSegsW segs p).length := by
        simp only [length_portSegsW]
      rw [hTL, decoSelLetters_pairTurn X.letterOf P segs p a b (by rw [hd, ha, hms]) (by rw [hb, hms]), hseg, hseg]
    rw [hx', turns_rotNodeW, hx, List.headD_cons] at ht
    simp only [List.mem_append, List.mem_singleton] at ht
    rcases ht with (rfl | ht) | rfl
    · -- the read cup
      rw [slotLift_rotNodeW_cup T X ws wp segs e0 addr empty p row x ρ, (hslot ρ).1]
      refine typedSelLH_posLifts T X.letterOf st tw P _ _ ρ (wordPerm_turnLetters T X ws hmate _) ?_ ?_
      · rw [decoSelLetters_map]
        exact hlet _ _ (by simp) (by simp)
      simp only [DecoSel.map, runSel_map', List.map_reverse]
      rw [hρ, typedSelH_pairTurn T X.letterOf st tw P segs hmate p _ (by simp [hms]) lp,
        typedSelH_runSel_iff T X.letterOf st tw P segs p _ (fun a => a.eval leaf fr) rfl (by simp [hms]) lp]
      intro i hi
      rw [List.length_map] at hi
      have := (stRun_rot_new T X ws st tw P segs e0 addr hx hmss ρ leaf fr hroot hi).mpr
        (by simpa [StRun, portLift_zero, hx] using hport i hi)
      simp only [StRun, getD_rot_new, portLift_rot_new, memberList_rot_new hx hmss] at this
      exact this
    · -- the old turns
      obtain ⟨t₀, ht₀, rfl⟩ := List.mem_map.mp ht
      have hk := hkeys.2 t₀ ht₀
      simp only [DecoSel.map_map', Function.comp_def, AccTerm.eval_shift, Nat.add_zero]
      rw [slotLift_rotNodeW_old T X ws wp segs e0 addr empty p row x ρ hk]
      exact hturnsx t₀ ht₀
    · -- the read cap
      rw [slotLift_rotNodeW_cap T X ws wp segs e0 addr empty p row x ρ, (hslot _).2]
      refine typedSelLH_posLifts T X.letterOf st tw P _ _ _ (wordPerm_turnLetters T X ws hmate _) ?_ ?_
      · rw [decoSelLetters_map]
        exact hlet _ _ (by simp) (by simp)
      simp only [DecoSel.map, runSel_map', List.map_reverse]
      have hκ : leftLift T.σ (rowWordLetters X ws addr (row ++ [p])) ρ =
          wordPerm T.σ (segsLetters X.letterOf P (portSegsW segs p)) *
            leftLift T.σ (rowWordLetters X ws addr (p :: row)) lp := by
        rw [hW, hlp]
        exact lift_rot_cap T X ws addr p row ρ
      rw [hκ, typedSelH_pairTurn T X.letterOf st tw P segs hmate p _ (by simp [hms]) _,
        typedSelH_runSel_iff T X.letterOf st tw P segs p ms _ rfl hms.symm.symm _]
      exact hport

/-- The root term of an identity row evaluates to one. -/
theorem eval_rootTerm_idRow (leaf fr : ℕ → H) : ∀ (row : List (ℕ × Bool)) (b : ℕ),
    (rootTerm (idRow (S := R₀.signature) e0 addr row) b).eval leaf fr = 1
  | [], _ => rfl
  | _ :: row, b => by
      simp only [idRow, rootTerm, AccTerm.eval, eval_rootTerm_idRow leaf fr row, one_mul]

/-- **The top label of a rotated state is the top label of the state.** -/
theorem eval_rootTerm_rotNode (leaf fr : ℕ → H) (p : ℕ × Bool) (row : List (ℕ × Bool)) (c : CExpr R₀.signature) :
    (rootTerm (rotNode e0 addr p row c) 0).eval leaf fr = (rootTerm c 0).eval leaf fr := by
  simp [rotNode, rotateExpr, rootTerm, AccTerm.eval, eval_rootTerm_idRow, CExpr.varKinds]

/-- **A rotated state is its twist** Lemma 13.25: its twist `ρ⁻¹ σ(R P) ρ` at `ρ` is the twist `λ⁻¹ σ(P R) λ` of
the state at the left lift `λ = σ(P)⁻¹ ρ`. -/
theorem twistOK_rotNodeW {p : ℕ × Bool} {row : List (ℕ × Bool)} {x : NodeW R₀}
    (htw : TwistOK T X ws addr (p :: row) x) :
    TwistOK T X ws addr (row ++ [p]) (rotNodeW segs e0 addr p row x) := by
  intro ρ leaf fr hleaf
  have hleaf0 : LeafAt T X ws x.1 (leftLift T.σ (portWordLetters X ws addr p) ρ) leaf := by
    intro j hj
    have := hleaf j (by rwa [rotNodeW_fst, varKinds_rotNode])
    rwa [rotNodeW_fst, occLifts_rotNode] at this
  rw [rotNodeW_fst, eval_rootTerm_rotNode, htw _ leaf fr hleaf0, rowWordLetters_append, rowWordLetters_cons]
  have e : rowWordLetters X ws addr [p] = portWordLetters X ws addr p := by simp [rowWordLetters, portWordLetters]
  rw [e]
  simp only [leftLift, wordPerm_append]
  group

end RotTyped

end SymPlGH.Record.Direct
