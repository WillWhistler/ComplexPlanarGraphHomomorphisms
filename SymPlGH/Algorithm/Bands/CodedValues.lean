module

public import SymPlGH.Algorithm.Bands.CodedRuns

/-!
# The values appended by the records of the coded reduction

Section 14, a complete turn repeated `k` times reconstructed at once: with a positive source winner `A`
the rightmost missing block `X` is formed from the old losing bands and `T_A^{k−1}X, …, T_A X, X` are appended; with a
positive image winner `X` is the last `S` values of the surviving prefix and `T_A X, …, T_A^k X` are appended. The codes
act on the values (`MulAction`). A record appends to a word of values (`valPartG`): an isolated interval the values of
an isolation writer `iw` (position, length, sign and code of the interval), a deleted interval its slice under its code,
and a batch of whole turns these blocks (`batchPart`). Operation 2 writes the constant value of the code
(`constWriter`, `valPartC`, `cexpand_eq`). These are the values appended by the records of the whole turns one after the
other (`foldl_turnRecsG`, `foldl_turnRecsGI`). With a writer of the length of its interval the appended word has the
length of the identifiers appended by the record with its codes forgotten (`length_valPartG`).
-/

@[expose] public section

set_option autoImplicit false

namespace SymPlGH.Algorithm.Bands

variable {M V : Type} [Monoid M] [MulAction M V]

/-- The slice of a word: `l` values from `s`, reversed when flagged. -/
def sliceV (u : List V) (s l : ℕ) (ρ : Bool) : List V := if ρ then ((u.drop s).take l).reverse else (u.drop s).take l

/-- **The blocks of a batch of whole turns** appended to a word `u`: for a source winner of code `t`, the slices under
their codes and the powers `t^(k−1), …, t, 1`; for an image winner, the last values of the total length of the slices
under the powers `t, …, t^k` (the codes of the slices are not read). -/
def batchPart (u : List V) (k : ℕ) (t : M) (slices : List (ℕ × ℕ × Bool × M)) (img : Bool) : List V :=
  if img then (List.range k).flatMap fun j =>
      ((u.drop (u.length - (slices.map fun x => x.2.1).sum)).map fun v => t ^ (j + 1) • v)
  else (List.range k).reverse.flatMap fun j =>
      slices.flatMap fun x => (sliceV u x.1 x.2.1 x.2.2.1).map fun v => (t ^ j * x.2.2.2) • v

/-- **The values appended by a record** to a word `u`, the constant of an isolated interval read at `d`. -/
def valPartC (d : V) (u : List V) : CRecord M → List V
  | .iso w _ c => List.replicate w (c • d)
  | .move l s ρ c => (sliceV u s l ρ).map fun v => c • v
  | .batch k t slices img => batchPart u k t slices img

/-- **One record of the reconstruction of the values.** -/
def cexpand (d : V) (u : List V) (r : CRecord M) : List V := u ++ valPartC d u r

/-- **The values appended by a record with an isolation writer** `iw` (position, length, sign and code of an isolated
interval): an isolated interval the values `iw` writes at the end of `u`, the other records as in `valPartC`. -/
def valPartG (iw : ℕ → ℕ → Bool → M → List V) (u : List V) : CRecord M → List V
  | .iso w ρ c => iw u.length w ρ c
  | .move l s ρ c => (sliceV u s l ρ).map fun v => c • v
  | .batch k t slices img => batchPart u k t slices img

/-- **One record of the reconstruction with an isolation writer.** -/
def cexpandG (iw : ℕ → ℕ → Bool → M → List V) (u : List V) (r : CRecord M) : List V := u ++ valPartG iw u r

/-- **The isolation writer of operation 2**: the constant value of the code, read at `d`, on the whole interval. -/
def constWriter (d : V) : ℕ → ℕ → Bool → M → List V := fun _ w _ c => List.replicate w (c • d)

/-- The constant writer produces a word of length `w`. -/
theorem length_constWriter (d : V) (P w : ℕ) (ρ : Bool) (c : M) : (constWriter d P w ρ c).length = w :=
  List.length_replicate

/-- **Operation 2 is the reconstruction with the constant writer.** -/
theorem valPartC_eq (d : V) (u : List V) (r : CRecord M) : valPartC d u r = valPartG (constWriter d) u r := by
  cases r <;> rfl

/-- The constant expansion is the general expansion with the constant writer. -/
theorem cexpand_eq (d : V) : (cexpand d : List V → CRecord M → List V) = cexpandG (constWriter d) := by
  funext u r
  rw [cexpand, cexpandG, valPartC_eq]

/-! ## Whole source turns -/

/-- A slice that lies within the first list is unchanged by appending a second list. -/
theorem sliceV_append {W Y : List V} {s l : ℕ} {ρ : Bool} (h : s + l ≤ W.length) :
    sliceV (W ++ Y) s l ρ = sliceV W s l ρ := by
  unfold sliceV
  rw [List.drop_append_of_le_length (by omega), List.take_append_of_le_length (by simp; omega)]

/-- The moves of a block of slices of a word, under codes, append the block. -/
theorem foldl_movesG (iw : ℕ → ℕ → Bool → M → List V) (W : List V) : ∀ (sl : List (ℕ × ℕ × Bool × M)) (g : M → M),
    (∀ x ∈ sl, x.1 + x.2.1 ≤ W.length) → ∀ (Y : List V),
      (sl.map fun x => CRecord.move x.2.1 x.1 x.2.2.1 (g x.2.2.2)).foldl (cexpandG iw) (W ++ Y) =
        W ++ Y ++ sl.flatMap fun x => (sliceV W x.1 x.2.1 x.2.2.1).map fun v => g x.2.2.2 • v
  | [], _, _, Y => by simp
  | x :: sl, g, hsl, Y => by
      rw [List.map_cons, List.foldl_cons]
      have e : cexpandG iw (W ++ Y) (CRecord.move x.2.1 x.1 x.2.2.1 (g x.2.2.2)) =
          W ++ (Y ++ (sliceV W x.1 x.2.1 x.2.2.1).map fun v => g x.2.2.2 • v) := by
        show (W ++ Y) ++ (sliceV (W ++ Y) x.1 x.2.1 x.2.2.1).map (fun v => g x.2.2.2 • v) = _
        rw [sliceV_append (hsl x List.mem_cons_self), List.append_assoc]
      rw [e, foldl_movesG iw W sl g (fun y hy => hsl y (List.mem_cons_of_mem _ hy)) _]
      simp

/-- **The records of `k` whole source turns append the blocks of the batch.** -/
theorem foldl_turnRecsG (iw : ℕ → ℕ → Bool → M → List V) (T : System M) (a : ℕ) (C : List ℕ) (W : List V)
    (hsl : ∀ c ∈ C, T.srcStart c + T.lenOf c ≤ W.length) :
    ∀ (k : ℕ) (Y : List V), (turnRecsC T a C k).foldl (cexpandG iw) (W ++ Y) =
      W ++ Y ++ batchPart W k (T.codeOf a) (C.map fun c => (T.srcStart c, T.lenOf c, T.revOf c, T.codeOf c)) false
  | 0, Y => by simp [turnRecsC, batchPart]
  | k + 1, Y => by
      have hsl' : ∀ x ∈ C.map (fun c => (T.srcStart c, T.lenOf c, T.revOf c, T.codeOf c)), x.1 + x.2.1 ≤ W.length := by
        intro x hx
        obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hx
        exact hsl c hc
      have hrecs : (C.map fun c => turnRecC T a k c) =
          (C.map fun c => (T.srcStart c, T.lenOf c, T.revOf c, T.codeOf c)).map
            fun x => CRecord.move x.2.1 x.1 x.2.2.1 ((fun m => T.codeOf a ^ k * m) x.2.2.2) := by
        rw [List.map_map]
        rfl
      rw [turnRecsC, List.foldl_append, hrecs, foldl_movesG iw W _ _ hsl' Y, List.append_assoc W Y,
        foldl_turnRecsG iw T a C W hsl k]
      unfold batchPart
      simp only [Bool.false_eq_true, ↓reduceIte, List.range_succ, List.reverse_append, List.reverse_cons,
        List.reverse_nil, List.nil_append, List.singleton_append, List.flatMap_cons, List.append_assoc]

/-! ## Whole image turns -/

/-- **Moves reading consecutive slices inside a word append them** under the code of the winner. -/
theorem foldl_consecMovesG (iw : ℕ → ℕ → Bool → M → List V) (T : System M) (b : ℕ) (W : List V) :
    ∀ (D : List ℕ) (st : ℕ) (Y : List V), st + (D.map T.lenOf).sum ≤ W.length →
      (consecMovesC T b st D).foldl (cexpandG iw) (W ++ Y) =
        W ++ Y ++ ((W.drop st).take (D.map T.lenOf).sum).map fun v => T.codeOf b • v
  | [], st, Y, _ => by simp [consecMovesC]
  | e :: D, st, Y, h => by
      simp only [List.map_cons, List.sum_cons] at h
      rw [consecMovesC, List.foldl_cons]
      have e1 : cexpandG iw (W ++ Y) (CRecord.move (T.lenOf e) st false (T.codeOf b)) =
          W ++ (Y ++ ((W.drop st).take (T.lenOf e)).map fun v => T.codeOf b • v) := by
        show (W ++ Y) ++ (sliceV (W ++ Y) st (T.lenOf e) false).map (fun v => T.codeOf b • v) = _
        rw [sliceV_append (by omega), List.append_assoc]
        rfl
      rw [e1, foldl_consecMovesG iw T b W D (st + T.lenOf e) _ (by omega), List.map_cons, List.sum_cons,
        List.take_add, List.drop_drop, List.map_append]
      simp

/-- **The records of `k` whole image turns append the last values under the powers of the code of the winner.** -/
theorem foldl_turnRecsGI (iw : ℕ → ℕ → Bool → M → List V) (T : System M) (b s0 Lb : ℕ) (D : List ℕ) :
    ∀ (k : ℕ) (W : List V), k * (D.map T.lenOf).sum ≤ Lb →
      W.length = s0 + (Lb - k * (D.map T.lenOf).sum) + (D.map T.lenOf).sum →
      (turnRecsCI T b s0 Lb (D.map T.lenOf).sum D k).foldl (cexpandG iw) W =
        W ++ (List.range k).flatMap fun j =>
          (W.drop (W.length - (D.map T.lenOf).sum)).map fun v => T.codeOf b ^ (j + 1) • v
  | 0, W, _, _ => by simp [turnRecsCI]
  | k + 1, W, hk, hW => by
      have hkk : (k + 1) * (D.map T.lenOf).sum = k * (D.map T.lenOf).sum + (D.map T.lenOf).sum := Nat.succ_mul _ _
      rw [turnRecsCI, List.foldl_append]
      have h1 := foldl_consecMovesG iw T b W D (s0 + (Lb - (k + 1) * (D.map T.lenOf).sum)) [] (by omega)
      rw [List.append_nil] at h1
      rw [h1]
      have htake : (W.drop (s0 + (Lb - (k + 1) * (D.map T.lenOf).sum))).take (D.map T.lenOf).sum =
          W.drop (W.length - (D.map T.lenOf).sum) := by
        rw [show s0 + (Lb - (k + 1) * (D.map T.lenOf).sum) = W.length - (D.map T.lenOf).sum by omega,
          List.take_of_length_le (by simp; omega)]
      rw [htake]
      have hlen : ((W.drop (W.length - (D.map T.lenOf).sum)).map fun v => T.codeOf b • v).length =
          (D.map T.lenOf).sum := by simp; omega
      rw [foldl_turnRecsGI iw T b s0 Lb D k _ (by omega) (by simp only [List.length_append]; rw [hlen]; omega)]
      have hdrop : (W ++ (W.drop (W.length - (D.map T.lenOf).sum)).map fun v => T.codeOf b • v).drop
          ((W ++ (W.drop (W.length - (D.map T.lenOf).sum)).map fun v => T.codeOf b • v).length -
            (D.map T.lenOf).sum) = (W.drop (W.length - (D.map T.lenOf).sum)).map fun v => T.codeOf b • v := by
        rw [List.length_append, hlen, Nat.add_sub_cancel, List.drop_left]
      rw [hdrop, List.append_assoc]
      congr 1
      rw [List.range_succ_eq_map, List.flatMap_cons, List.flatMap_map]
      congr 1
      · simp
      · refine List.flatMap_congr fun j _ => ?_
        rw [List.map_map]
        refine List.map_congr_left fun v _ => ?_
        simp only [Function.comp_apply, smul_smul, ← pow_succ]

/-! ## Runs of single steps and their lengths -/

/-- **A run of the coded reduction** by single steps: from a coded system, the records, newest first. -/
inductive CRuns : System M → List (CRecord M) → Prop
  | done (S : System M) : S.src = [] → CRuns S []
  | step (S S' : System M) (r : CRecord M) (rs : List (CRecord M)) : cstep S = some (S', r) → CRuns S' rs →
      CRuns S (rs ++ [r])

/-- A record of a single step: an isolated or a deleted interval. -/
def CRecord.Single : CRecord M → Prop
  | .batch _ _ _ _ => False
  | _ => True

/-- Every record produced by a coded step is single. -/
theorem cstep_single {S S' : System M} {r : CRecord M} (h : cstep S = some (S', r)) : r.Single := by
  unfold cstep at h
  split at h
  · split_ifs at h <;> (simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨-, rfl⟩ := h; trivial)
  · exact absurd h (by simp)

/-- **The values appended by a single record have the length of the identifiers appended with its codes
forgotten**, for a writer of the length of its interval. -/
theorem length_valPartG (iw : ℕ → ℕ → Bool → M → List V) (hiw : ∀ P w ρ c, (iw P w ρ c).length = w) (u : List V)
    (u' : List ℕ) (hu : u.length = u'.length) (c : ℕ) {r : CRecord M} (hr : r.Single) :
    (valPartG iw u r).length = (mrecPart c u' (toMRecB r)).length := by
  cases r with
  | iso w ρ m =>
      simp only [valPartG, mrecPart, toMRecB, hiw, Bool.false_eq_true, ↓reduceIte, length_isoIds]
  | move l s ρ m =>
      simp only [valPartG, mrecPart, toMRecB, List.length_map, sliceV, sliceOf]
      split_ifs <;> simp [hu]
  | batch k t sl img => exact absurd hr id

/-- A coded run maps to a run of the Boolean view with the Boolean records. -/
theorem CRuns.mruns {S : System M} {rs : List (CRecord M)} (h : CRuns S rs) :
    MRuns (boolView S) (rs.map toMRecB) := by
  induction h with
  | done S hnil => exact MRuns.done _ hnil
  | step S S' r rs hst _ ih =>
      have hm : mstep (boolView S) = some (boolView S', toMRecB r) := by
        rw [cstep_boolView, hst]
        rfl
      rw [List.map_append, List.map_singleton]
      exact MRuns.step _ _ _ _ hm ih

/-- Every record of a coded run is a single record. -/
theorem CRuns.single {S : System M} {rs : List (CRecord M)} (h : CRuns S rs) : ∀ r ∈ rs, r.Single := by
  induction h with
  | done S _ => intro r hr; exact absurd hr List.not_mem_nil
  | step S S' r rs hst _ ih =>
      intro r' hr'
      rcases List.mem_append.mp hr' with h | h
      · exact ih r' h
      · rw [List.mem_singleton.mp h]
        exact cstep_single hst

/-- For a writer whose words have the requested length, a list of single records and starting words
    of equal length, the generic coded expansion has the same length as the Boolean expansion of
    the Boolean records. -/
theorem length_foldl_cexpandG (iw : ℕ → ℕ → Bool → M → List V) (hiw : ∀ P w ρ c, (iw P w ρ c).length = w) :
    ∀ (rs : List (CRecord M)), (∀ r ∈ rs, r.Single) → ∀ (u : List V) (st : List ℕ × ℕ), u.length = st.1.length →
      (rs.foldl (cexpandG iw) u).length = ((rs.map toMRecB).foldl mexpand st).1.length
  | [], _, u, st, h => h
  | r :: rs, hrs, u, st, h => by
      rw [List.foldl_cons, List.map_cons, List.foldl_cons]
      refine length_foldl_cexpandG iw hiw rs (fun r' hr' => hrs r' (List.mem_cons_of_mem _ hr')) _ _ ?_
      simp only [cexpandG, mexpand, List.length_append, h,
        length_valPartG iw hiw u st.1 h st.2 (hrs r List.mem_cons_self)]

/-- **The values of a run of single steps have one entry per coordinate**, for a writer of the length of its
interval. -/
theorem length_crunsG (iw : ℕ → ℕ → Bool → M → List V) (hiw : ∀ P w ρ c, (iw P w ρ c).length = w) {S : System M}
    (hS : S.WF) {rs : List (CRecord M)} (h : CRuns S rs) : (rs.foldl (cexpandG iw) []).length = S.size := by
  rw [length_foldl_cexpandG iw hiw rs h.single [] ([], 0) rfl, length_expand hS.boolView h.mruns]
  unfold System.size
  rw [show (boolView S).lenOf = S.lenOf from funext System.lenOf_boolView]
  rfl

end SymPlGH.Algorithm.Bands
