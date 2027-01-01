module

public import SymPlGH.Algorithm.Bands.RunWord

/-!
# The records of the reduction by run steps are small

Section 14 (the binary lengths of the interval calculation: all recorded operations, the partial turns
included, are polynomially many). Every record of a run step on a well-formed system of size `M` with `r` bands has its
numbers at most `M` and at most `r` slices (`MRecord.Bounded`), a run step writes at most `r + 1` records and keeps the
size and the number of bands (`rstep_recs`, `rstep_shrinks`), so the reduction by run steps with fuel `f` writes at most
`f (r + 1)` records, all of them bounded (`rreduce_recs`, `runRecords_recs`).
-/

@[expose] public section

set_option autoImplicit false

namespace SymPlGH.Algorithm.Bands

/-- **A record with numbers at most `M` and at most `r` slices.** -/
def MRecord.Bounded (M r : ℕ) : MRecord → Prop
  | .iso w _ _ => w ≤ M
  | .move l s _ => l ≤ M ∧ s ≤ M
  | .batch k sl => k ≤ M ∧ sl.length ≤ r ∧ ∀ x ∈ sl, x.1 ≤ M ∧ x.2.1 ≤ M

/-- The size bound on a record is monotone in both bounds. -/
theorem MRecord.Bounded.mono {M M' r r' : ℕ} (hM : M ≤ M') (hr : r ≤ r') :
    ∀ {x : MRecord}, x.Bounded M r → x.Bounded M' r'
  | .iso _ _ _, h => le_trans h hM
  | .move _ _ _, h => ⟨le_trans h.1 hM, le_trans h.2 hM⟩
  | .batch _ _, h => ⟨le_trans h.1 hM, le_trans h.2.1 hr,
      fun x hx => ⟨le_trans (h.2.2 x hx).1 hM, le_trans (h.2.2 x hx).2 hM⟩⟩

section Records

variable {S : System Bool}

/-- The batch count is at most the length. -/
theorem batchK_le_self (s l : ℕ) : batchK s l ≤ l := by
  unfold batchK
  split_ifs
  · exact le_trans (Nat.div_le_self _ _) (Nat.sub_le _ _)
  · exact Nat.zero_le _

/-- The part of a list after `a` is a sublist. -/
theorem afterOf_sublist (l : List ℕ) (a : ℕ) : (afterOf l a).Sublist l := List.drop_sublist _ _

/-- A turn record of a source band is bounded by the system size. -/
theorem turnRec_bounded {c : ℕ} (hc : c ∈ S.src) (r : ℕ) : (turnRec S c).Bounded S.size r := by
  have := S.srcStart_add_le hc
  exact ⟨lenOf_le_size hc, by omega⟩

/-- The consecutive moves are bounded when the total length is within the bound. -/
theorem consecMoves_bounded {M r : ℕ} : ∀ (D : List ℕ) (st : ℕ), st + (D.map S.lenOf).sum ≤ M →
    (∀ d ∈ D, S.lenOf d ≤ M) → ∀ x ∈ consecMoves S st D, x.Bounded M r
  | [], _, _, _, x, hx => absurd hx List.not_mem_nil
  | d :: D, st, hsum, hlen, x, hx => by
      rw [consecMoves, List.mem_cons] at hx
      simp only [List.map_cons, List.sum_cons] at hsum
      rcases hx with rfl | hx
      · exact ⟨hlen d List.mem_cons_self, by omega⟩
      · exact consecMoves_bounded D (st + S.lenOf d) (by omega) (fun e he => hlen e (List.mem_cons_of_mem d he)) x hx

/-- There is one consecutive move per band. -/
theorem length_consecMoves : ∀ (D : List ℕ) (st : ℕ), (consecMoves S st D).length = D.length
  | [], _ => rfl
  | _ :: D, st => by rw [consecMoves, List.length_cons, length_consecMoves D, List.length_cons]

/-- The negative image moves are bounded when the total length is within the bound. -/
theorem negMovesI_bounded {M r : ℕ} : ∀ (U : List ℕ) (s0 : ℕ), s0 + (U.map S.lenOf).sum ≤ M →
    (∀ u ∈ U, S.lenOf u ≤ M) → ∀ x ∈ negMovesI S s0 U, x.Bounded M r
  | [], _, _, _, x, hx => absurd hx List.not_mem_nil
  | u :: U, s0, hsum, hlen, x, hx => by
      rw [negMovesI, List.mem_cons] at hx
      simp only [List.map_cons, List.sum_cons] at hsum
      rcases hx with rfl | hx
      · exact ⟨hlen u List.mem_cons_self, by omega⟩
      · exact negMovesI_bounded U s0 (by omega) (fun e he => hlen e (List.mem_cons_of_mem u he)) x hx

/-- There is one negative image move per band. -/
theorem length_negMovesI : ∀ (U : List ℕ) (s0 : ℕ), (negMovesI S s0 U).length = U.length
  | [], _ => rfl
  | _ :: U, s0 => by rw [negMovesI, List.length_cons, length_negMovesI U, List.length_cons]

/-- The parts of the source line around a band. -/
theorem sum_around {b : ℕ} (hb : b ∈ S.src) :
    ((S.src.take (S.src.idxOf b)).map S.lenOf).sum + S.lenOf b + ((afterOf S.src b).map S.lenOf).sum = S.size := by
  unfold System.size
  conv_rhs => rw [eq_take_idxOf hb]
  rw [List.map_append, List.sum_append, List.map_cons, List.sum_cons]
  omega

/-- The trail of a list is a prefix of it. -/
theorem trailAux_isPrefix (len : ℕ → ℕ) : ∀ (R : List ℕ) (L : ℕ), trailAux len L R <+: R
  | [], _ => List.nil_prefix
  | x :: R, L => by
      unfold trailAux
      split_ifs
      · obtain ⟨t, ht⟩ := trailAux_isPrefix len R (L - len x)
        exact ⟨t, by rw [List.cons_append, ht]⟩
      · exact List.nil_prefix

/-- **The two parts of a split make up the list.** -/
theorem trailSplit_append (len : ℕ → ℕ) (L : ℕ) (C : List ℕ) :
    (trailSplit len L C).1 ++ (trailSplit len L C).2 = C := by
  unfold trailSplit
  obtain ⟨u, hu⟩ := trailAux_isPrefix len C.reverse L
  generalize trailAux len L C.reverse = t at hu ⊢
  rw [← hu, List.drop_left, ← List.reverse_append, hu, List.reverse_reverse]

/-- The trail part of a trail split is a sublist of the line. -/
theorem trailSplit_sublist (len : ℕ → ℕ) (L : ℕ) (C : List ℕ) : (trailSplit len L C).2.Sublist C := by
  have := List.sublist_append_right (trailSplit len L C).1 (trailSplit len L C).2
  rwa [trailSplit_append] at this

/-- The slices of a batch of source bands are bounded. -/
theorem batch_slices_bounded (l : List ℕ) (hl : ∀ c ∈ l, c ∈ S.src) :
    ∀ y ∈ l.map (fun c => (S.srcStart c, S.lenOf c, S.revOf c)), y.1 ≤ S.size ∧ y.2.1 ≤ S.size := by
  intro y hy
  obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hy
  have := S.srcStart_add_le (hl c hc)
  exact ⟨by simp only; omega, lenOf_le_size (hl c hc)⟩

/-- A positive source run produces at most one more record than source bands, each bounded. -/
theorem srcRunPos_recs (hS : S.WF) {a : ℕ} (ha : a ∈ S.src) :
    (srcRunPos S a).2.length ≤ S.src.length + 1 ∧ ∀ x ∈ (srcRunPos S a).2, x.Bounded S.size S.src.length := by
  have hsub : ∀ c ∈ afterOf S.img a, c ∈ S.src := fun c hc => hS.mem_img.mp ((afterOf_sublist _ _).subset hc)
  have hlenA : (afterOf S.img a).length ≤ S.src.length := by
    rw [← hS.perm.length_eq]
    exact (afterOf_sublist _ _).length_le
  have hU : (posSplit S S.img a).2.Sublist (afterOf S.img a) := trailSplit_sublist _ _ _
  have hUl := hU.length_le
  unfold srcRunPos
  simp only
  refine ⟨?_, fun x hx => ?_⟩
  · rw [List.length_append, List.length_map]
    split_ifs <;> simp <;> omega
  · rcases List.mem_append.mp hx with hx | hx
    · obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hx
      exact turnRec_bounded (hsub c (hU.subset hc)) _
    · split_ifs at hx
      · rw [List.mem_singleton] at hx
        subst hx
        exact ⟨le_trans (batchK_le_self _ _) (lenOf_le_size ha), by simpa using hlenA,
          batch_slices_bounded _ hsub⟩
      · exact absurd hx List.not_mem_nil

/-- A negative source run produces at most one more record than source bands, each bounded. -/
theorem srcRunNeg_recs (hS : S.WF) (a : ℕ) :
    (srcRunNeg S a).2.length ≤ S.src.length + 1 ∧ ∀ x ∈ (srcRunNeg S a).2, x.Bounded S.size S.src.length := by
  have hsub : ∀ c ∈ afterOf S.img a, c ∈ S.src := fun c hc => hS.mem_img.mp ((afterOf_sublist _ _).subset hc)
  have hlenA : (afterOf S.img a).length ≤ S.src.length := by
    rw [← hS.perm.length_eq]
    exact (afterOf_sublist _ _).length_le
  have hU : (negSplit S S.img a).2.Sublist (afterOf S.img a) := trailSplit_sublist _ _ _
  have hUl := hU.length_le
  unfold srcRunNeg
  refine ⟨by simp only [List.length_map]; omega, fun x hx => ?_⟩
  obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hx
  exact turnRec_bounded (hsub c (hU.subset hc)) _

/-- A positive image run produces at most one more record than source bands, each bounded. -/
theorem imgRunPos_recs {b : ℕ} (hb : b ∈ S.src) :
    (imgRunPos S b).2.length ≤ S.src.length + 1 ∧ ∀ x ∈ (imgRunPos S b).2, x.Bounded S.size S.src.length := by
  have hsub : ∀ c ∈ afterOf S.src b, c ∈ S.src := fun c hc => (afterOf_sublist _ _).subset hc
  have hlenA : (afterOf S.src b).length ≤ S.src.length := (afterOf_sublist _ _).length_le
  have hU : (posSplit S S.src b).2.Sublist (afterOf S.src b) := trailSplit_sublist _ _ _
  have hUl := hU.length_le
  have hUs : ((posSplit S S.src b).2.map S.lenOf).sum ≤ ((afterOf S.src b).map S.lenOf).sum :=
    (hU.map S.lenOf).sum_le_sum (fun _ _ => Nat.zero_le _)
  have hP : posLen S S.src b ≤ S.lenOf b := Nat.sub_le _ _
  have hsum := sum_around hb
  have hst := S.srcStart_add_le hb
  unfold imgRunPos
  simp only
  refine ⟨?_, fun x hx => ?_⟩
  · rw [List.length_append, length_consecMoves]
    split_ifs <;> simp <;> omega
  · rcases List.mem_append.mp hx with hx | hx
    · refine consecMoves_bounded _ _ ?_ (fun d hd => lenOf_le_size (hsub d (hU.subset hd))) x hx
      omega
    · split_ifs at hx
      · rw [List.mem_singleton] at hx
        subst hx
        refine ⟨le_trans (batchK_le_self _ _) (lenOf_le_size hb), ?_, fun y hy => ?_⟩
        · simp only [List.length_singleton]
          exact List.length_pos_of_mem hb
        · rw [List.mem_singleton] at hy
          subst hy
          unfold sufLen
          simp only
          omega
      · exact absurd hx List.not_mem_nil

/-- A negative image run produces at most one more record than source bands, each bounded. -/
theorem imgRunNeg_recs {b : ℕ} (hb : b ∈ S.src) :
    (imgRunNeg S b).2.length ≤ S.src.length + 1 ∧ ∀ x ∈ (imgRunNeg S b).2, x.Bounded S.size S.src.length := by
  have hsub : ∀ c ∈ afterOf S.src b, c ∈ S.src := fun c hc => (afterOf_sublist _ _).subset hc
  have hlenA : (afterOf S.src b).length ≤ S.src.length := (afterOf_sublist _ _).length_le
  have hU : (negSplit S S.src b).2.Sublist (afterOf S.src b) := trailSplit_sublist _ _ _
  have hUl := hU.length_le
  have hUs : ((negSplit S S.src b).2.map S.lenOf).sum ≤ ((afterOf S.src b).map S.lenOf).sum :=
    (hU.map S.lenOf).sum_le_sum (fun _ _ => Nat.zero_le _)
  have hsum := sum_around hb
  unfold imgRunNeg
  simp only
  refine ⟨by rw [length_negMovesI]; omega, fun x hx => ?_⟩
  refine negMovesI_bounded _ _ ?_ (fun d hd => lenOf_le_size (hsub d (hU.subset hd))) x hx
  omega

/-- The record of each step of the Boolean band algorithm is bounded by the size and the number of
    source bands. -/
theorem mstep_recs (hS : S.WF) {S' : System Bool} {x : MRecord} (h : mstep S = some (S', x)) :
    x.Bounded S.size S.src.length := by
  unfold mstep at h
  split at h
  · rename_i a b ha hb
    have haS : a ∈ S.src := List.mem_of_getLast? ha
    have hbS : b ∈ S.src := hS.mem_img.mp (List.mem_of_getLast? hb)
    have hsb := S.srcStart_add_le hbS
    have hla := lenOf_le_size haS
    have hlb := lenOf_le_size hbS
    split_ifs at h
    all_goals
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨-, rfl⟩ := h
      first | exact hla | exact ⟨hlb, by omega⟩ | exact ⟨hla, by omega⟩
  · exact absurd h (by simp)

/-- **A run step writes at most `r + 1` bounded records.** -/
theorem rstep_recs (hS : S.WF) {S' : System Bool} {R : List MRecord} (h : rstep S = some (S', R)) :
    R.length ≤ S.src.length + 1 ∧ ∀ x ∈ R, x.Bounded S.size S.src.length := by
  unfold rstep at h
  split at h
  · rename_i a b ha hb
    have haS : a ∈ S.src := List.mem_of_getLast? ha
    have hbS : b ∈ S.src := hS.mem_img.mp (List.mem_of_getLast? hb)
    split_ifs at h
    · simp only [Option.some.injEq] at h
      have := srcRunNeg_recs hS a
      rw [h] at this
      exact this
    · simp only [Option.some.injEq] at h
      have := srcRunPos_recs hS haS
      rw [h] at this
      exact this
    · simp only [Option.some.injEq] at h
      have := imgRunNeg_recs hbS
      rw [h] at this
      exact this
    · simp only [Option.some.injEq] at h
      have := imgRunPos_recs hbS
      rw [h] at this
      exact this
    · obtain ⟨y, hy, he⟩ := Option.map_eq_some_iff.mp h
      simp only [Prod.mk.injEq] at he
      obtain ⟨-, rfl⟩ := he
      refine ⟨by simp, fun x hx => ?_⟩
      rw [List.mem_singleton] at hx
      subst hx
      exact mstep_recs hS hy
  · obtain ⟨y, hy, he⟩ := Option.map_eq_some_iff.mp h
    simp only [Prod.mk.injEq] at he
    obtain ⟨-, rfl⟩ := he
    refine ⟨by simp, fun x hx => ?_⟩
    rw [List.mem_singleton] at hx
    subst hx
    exact mstep_recs hS hy

/-- **A run step keeps the size and the number of bands.** -/
theorem rstep_shrinks (hS : S.WF) {S' : System Bool} {R : List MRecord} (h : rstep S = some (S', R)) :
    S'.size ≤ S.size ∧ S'.src.length ≤ S.src.length := by
  rcases rstep_cases' hS h with ⟨hlen, hsz⟩ | ⟨W, hF⟩
  · exact ⟨hsz.le, by omega⟩
  · exact ⟨(hF.size_lt hS).le, hF.perm.length_eq.le⟩

end Records

end SymPlGH.Algorithm.Bands
