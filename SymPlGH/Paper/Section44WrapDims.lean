module

public import SymPlGH.Paper.Section44PrintedRows
public import SymPlGH.Paper.Section44ExtendDefs
public import SymPlGH.Decision.Compile.Bal.BalCat
public import SymPlGH.Decision.Compile.Bal.FlatE
public import SymPlGH.Decision.Compile.Bal.Graded.FormsSem

/-!
# The recorded dimensions of the presented conjugates (Section 41.4, (SH2) and (VB2); Theorem 44.4)

Rule (VB2) bounds the terms of a presentation of a wire by the square of the dimension of the wire, for a string the
dimension of the balanced product. A shape records the dimension `M` of a presented conjugate `X = s A s̄` as the
number of columns of a slot `V` with the further identities `V^† V = 1_M` and `V V^† = P_X` (`wrapDimIds`): then `M`
is the rank of the projection `P_X`, the dimension of the realized `X`.

* `dimV`: the flat matrix of the balanced embedding `bQ X` of an object of balanced data;
* `dimV_adj_mul`, `dimV_mul_adj`: it is an isometry onto the range of the flat projection of `X`;
* `dimIds_hold`: at a slot holding `dimV` whose projection token form pushes the flat projection, both identities
  of the recorded dimension hold, at the dimension `card X.bo.bim.ι`.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace SymPlGH.Paper.PrintedRows

open SymPlGH.Decision.Compile SymPlGH.Decision.Compile.Bal SymPlGH.Decision.Compile.Bal.Graded
open SymPlGH.Decision.Spaces SymPlGH.Decision.Spaces.Words SymPlGH.Decision.Spaces.Pair

/-! ### The balanced embedding as a flat matrix -/

section Iso

variable (D : BalData) (X : BalObj D.A)

/-- The number of the flat coordinates of an object of balanced data. -/
abbrev flatN : ℕ := szL D.dimU (wflatU X.word)

/-- **The flat matrix of the balanced embedding** `bQ X`: an `n × M` matrix, `n` the number of the flat coordinates
and `M = card X.bo.bim.ι` the dimension of `X`. -/
def dimV : FM := by
  classical
  exact matE (D.bnum X.word) (Fintype.equivFin X.bo.bim.ι) (BalObj.bQ X)

/-- The flat balanced embedding is boxed at its sizes. -/
theorem boxed_dimV : Boxed (flatN D X) (Fintype.card X.bo.bim.ι) (dimV D X) := by
  classical
  unfold dimV
  convert boxed_matE (D.bnum X.word) (Fintype.equivFin X.bo.bim.ι) (BalObj.bQ X)

/-- **The flat balanced embedding is an isometry**: `V^† V = 1_M`. -/
theorem dimV_adj_mul :
    fmul (Fintype.card X.bo.bim.ι) (flatN D X) (Fintype.card X.bo.bim.ι)
      (fadj (flatN D X) (Fintype.card X.bo.bim.ι) (dimV D X)) (dimV D X) = fid (Fintype.card X.bo.bim.ι) := by
  classical
  unfold dimV
  rw [← matE_conjTranspose, ← matE_mul]
  convert matE_one (Fintype.equivFin X.bo.bim.ι)
  exact BalObj.bQ_iso X

/-- **The range of the flat balanced embedding is the flat projection** of `X`: `V V^† = P_X`. -/
theorem dimV_mul_adj :
    fmul (flatN D X) (Fintype.card X.bo.bim.ι) (flatN D X) (dimV D X)
      (fadj (flatN D X) (Fintype.card X.bo.bim.ι) (dimV D X)) = D.fP (wflatU X.word) := by
  classical
  unfold dimV
  rw [← matE_conjTranspose, ← matE_mul, BalObj.bQ_range]
  exact D.matE_bP X.word

end Iso

/-! ### The identities of the recorded dimension -/

section Ids

variable {mat : ℕ → FM} {rows cols : ℕ → ℕ}

/-- The token form `V^† V` of a slot `k` pushes `V^† V`. -/
theorem pushes_adjMul (k : ℕ) :
    Pushes mat rows cols [(0, k, 0), (4, 0, 0), (0, k, 0), (2, 0, 0)]
      (cols k, cols k, fmul (cols k) (rows k) (cols k) (fadj (rows k) (cols k) (mat k)) (mat k)) := fun _ => by
  simp [mstep, fOps]

/-- The token form `V V^†` of a slot `k` pushes `V V^†`. -/
theorem pushes_mulAdj (k : ℕ) :
    Pushes mat rows cols [(0, k, 0), (0, k, 0), (4, 0, 0), (2, 0, 0)]
      (rows k, rows k, fmul (rows k) (cols k) (rows k) (mat k) (fadj (rows k) (cols k) (mat k))) := fun _ => by
  simp [mstep, fOps]

/-- **Both identities of a recorded dimension hold** at a slot `k` holding the flat balanced embedding of `X` when the
right side of the second pushes the flat projection of `X`. -/
theorem dimIds_hold (D : BalData) (X : BalObj D.A) (k : ℕ) (hr : rows k = flatN D X)
    (hc : cols k = Fintype.card X.bo.bim.ι) (hm : mat k = dimV D X) (ts : List MTok)
    (hts : Pushes mat rows cols ts (flatN D X, flatN D X, D.fP (wflatU X.word))) :
    ∀ e ∈ [([(0, k, 0), (4, 0, 0), (0, k, 0), (2, 0, 0)], [(1, cols k, 0)]),
        ([(0, k, 0), (0, k, 0), (4, 0, 0), (2, 0, 0)], ts)],
      ∃ (r c : ℕ) (F G : FM), mres (fOps mat) rows cols e.1 = some (r, c, F) ∧
        mres (fOps mat) rows cols e.2 = some (r, c, G) ∧ fbox r c F = fbox r c G := by
  intro e he
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl
  · refine ⟨_, _, _, _, mres_of_pushes (pushes_adjMul k), mres_of_pushes (Pushes.idm (cols k) 0), ?_⟩
    rw [hr, hc, hm, dimV_adj_mul]
  · refine ⟨_, _, _, D.fP (wflatU X.word), mres_of_pushes (pushes_mulAdj k), ?_, ?_⟩
    · rw [hr]; exact mres_of_pushes hts
    · rw [hr, hc, hm, dimV_mul_adj]

end Ids

/-! ### The appended slots and identities of the recorded dimensions -/

section Append

/-- **The identities of the recorded dimensions** of the wraps of `g`, at the slots `vs` appended after those of `s`:
for the wrap number `i`, `V^† V = 1_M` and `V V^† = P_X` at the slot `s.mats.length + i`, `M` the number of columns
of the slot `vs[i]`. -/
def dimIds (s : Shape) (g : GPart) (vs : List DSlot) : List (List MTok × List MTok) :=
  (List.range g.wraps.length).flatMap fun i =>
    [([(0, s.mats.length + i, 0), (4, 0, 0), (0, s.mats.length + i, 0), (2, 0, 0)],
        [(1, (vs.getD i (0, 0, none, 0)).2.1, 0)]),
      ([(0, s.mats.length + i, 0), (0, s.mats.length + i, 0), (4, 0, 0), (2, 0, 0)],
        ((ltabOf s g).tid (wrapLets g (g.wraps.getD i default))).2.2)]

/-- The letter table does not read the slots or the further identities. -/
theorem ltabOf_appendSI (s : Shape) (g : GPart) (vs : List DSlot) (ids : List (List MTok × List MTok)) :
    ltabOf (s.appendSI vs ids) g = ltabOf s g := rfl

variable {s : Shape} {g : GPart} {vs : List DSlot} {ids : List (List MTok × List MTok)}

/-- With one appended slot for each wrap, the slot of the wrap number `i` is the appended slot number `i`. -/
theorem wrapDimSlot_appendSI (hv : vs.length = g.wraps.length) (i : ℕ) :
    wrapDimSlot (s.appendSI vs ids) g i = s.mats.length + i := by
  unfold wrapDimSlot
  rw [Shape.mats_appendSI, List.length_append, List.length_map, hv]
  omega

/-- The rows, columns and entry of an appended slot. -/
theorem entry_appendSI {i : ℕ} (hi : i < vs.length) :
    (s.appendSI vs ids).mats.getD (s.mats.length + i) (0, 0, none) = (vs.getD i (0, 0, none, 0)).entry := by
  rw [Shape.mats_appendSI, List.getD_append_right _ _ _ _ (by omega), Nat.add_sub_cancel_left,
    List.getD_eq_getElem _ _ (by simpa using hi), List.getElem_map, List.getD_eq_getElem _ _ hi]

/-- **The recorded dimension of the wrap number `i`** is the number of columns of the appended slot number `i`. -/
theorem wrapDim_appendSI (hv : vs.length = g.wraps.length) {i : ℕ} (hi : i < vs.length) :
    wrapDim (s.appendSI vs ids) g i = (vs.getD i (0, 0, none, 0)).2.1 := by
  unfold wrapDim Shape.cols
  rw [wrapDimSlot_appendSI hv, entry_appendSI hi]
  rfl

/-- The identities of the recorded dimension of the wrap number `i` at the appended shape are those of `dimIds`. -/
theorem wrapDimIds_appendSI (hv : vs.length = g.wraps.length) {i : ℕ} (hi : i < vs.length) :
    wrapDimIds (s.appendSI vs ids) g i =
      [([(0, s.mats.length + i, 0), (4, 0, 0), (0, s.mats.length + i, 0), (2, 0, 0)],
          [(1, (vs.getD i (0, 0, none, 0)).2.1, 0)]),
        ([(0, s.mats.length + i, 0), (0, s.mats.length + i, 0), (4, 0, 0), (2, 0, 0)],
          ((ltabOf s g).tid (wrapLets g (g.wraps.getD i default))).2.2)] := by
  unfold wrapDimIds
  rw [wrapDim_appendSI hv hi, wrapDimSlot_appendSI hv, ltabOf_appendSI]

/-- **(VB2) at the recorded dimensions on the appended shape**: with one appended slot for each wrap and the
identities `dimIds` among the appended ones, the shape records the dimensions of its conjugates, and the terms of the
wrap number `i` are within (VB2) at the columns of its slot. -/
theorem wrapDimsVB2_appendSI (hv : vs.length = g.wraps.length) (hids : ∀ e ∈ dimIds s g vs, e ∈ ids)
    (hvb : ∀ i < g.wraps.length, vb2Slots (vs.getD i (0, 0, none, 0)).2.1 (g.wraps.getD i default).2.2.length ∧
      (vs.getD i (0, 0, none, 0)).2.1 ≤ wrapSize s g (g.wraps.getD i default)) :
    WrapDimsVB2 (s.appendSI vs ids) g := by
  refine ⟨by rw [Shape.mats_appendSI, List.length_append, List.length_map, hv]; omega, fun i hi => ⟨?_, ?_, ?_⟩⟩
  · intro e he
    rw [wrapDimIds_appendSI hv (hv ▸ hi)] at he
    rw [Shape.extra_appendSI]
    refine List.mem_append_right _ (hids e ?_)
    exact List.mem_flatMap.2 ⟨i, List.mem_range.2 hi, he⟩
  · rw [wrapDim_appendSI hv (hv ▸ hi)]
    exact (hvb i hi).1
  · rw [wrapDim_appendSI hv (hv ▸ hi)]
    exact (hvb i hi).2

end Append

/-! ### Token forms at slots kept -/

section Congr

/-- One step of the matrix machine reads the matrices, rows and columns only at a slot token. -/
theorem mstep_congr {mat mat' : ℕ → FM} {rows rows' cols cols' : ℕ → ℕ} (t : MTok)
    (h : t.1 = 0 → mat t.2.1 = mat' t.2.1 ∧ rows t.2.1 = rows' t.2.1 ∧ cols t.2.1 = cols' t.2.1)
    (st : Option (List (ℕ × ℕ × FM))) :
    mstep (fOps mat) rows cols st t = mstep (fOps mat') rows' cols' st t := by
  obtain ⟨a, k, z⟩ := t
  rcases a with _ | _ | _ | _ | _ | _ | _ | a
  · obtain ⟨h1, h2, h3⟩ := h rfl
    rcases st with _ | st
    · rfl
    · simp only [mstep, fOps] at h1 h2 h3 ⊢
      rw [h1, h2, h3]
  all_goals
    rcases st with _ | _ | ⟨x, _ | ⟨y, st⟩⟩ <;> rfl

/-- **A token form evaluates alike at two readings of its slots** when they agree at the slots that it names. -/
theorem foldl_mstep_congr {mat mat' : ℕ → FM} {rows rows' cols cols' : ℕ → ℕ} :
    ∀ ts : List MTok, (∀ k ∈ tokSlots ts, mat k = mat' k ∧ rows k = rows' k ∧ cols k = cols' k) →
      ∀ st, ts.foldl (mstep (fOps mat) rows cols) st = ts.foldl (mstep (fOps mat') rows' cols') st
  | [], _, _ => rfl
  | t :: ts, h, st => by
    rw [List.foldl_cons, List.foldl_cons, mstep_congr t (fun h0 => h t.2.1 (by
      simp [tokSlots, h0])) st]
    exact foldl_mstep_congr ts (fun k hk => h k (by
      unfold tokSlots at hk ⊢
      rw [List.filterMap_cons]
      split <;> simp_all)) _

/-- A token form pushes alike at two readings that agree at the slots that it names. -/
theorem Pushes.congr {mat mat' : ℕ → FM} {rows rows' cols cols' : ℕ → ℕ} {ts : List MTok} {e : ℕ × ℕ × FM}
    (h : ∀ k ∈ tokSlots ts, mat k = mat' k ∧ rows k = rows' k ∧ cols k = cols' k)
    (hp : Pushes mat rows cols ts e) : Pushes mat' rows' cols' ts e := fun st => by
  rw [← foldl_mstep_congr ts h]
  exact hp st

/-- **A token form naming slots of a shape pushes alike after appended slots.** -/
theorem Pushes.appendSI {s : Shape} {A : ℕ → FM} {vs : List DSlot} {ids : List (List MTok × List MTok)}
    {ts : List MTok} {e : ℕ × ℕ × FM} (hts : ∀ k ∈ tokSlots ts, k < s.mats.length)
    (hp : Pushes (s.mat A) s.rows s.cols ts e) :
    Pushes ((s.appendSI vs ids).mat (s.extendA A vs)) (s.appendSI vs ids).rows (s.appendSI vs ids).cols ts e :=
  Pushes.congr (fun k hk => by
    have hk' := hts k hk
    refine ⟨?_, (s.rows_extend_lt vs _ hk').symm, (s.cols_extend_lt vs _ hk').symm⟩
    exact (s.mat_extend_lt vs _ A hk').symm) hp

end Congr

/-! ### The data of the recorded dimensions at the matrices of a certificate -/

section Data

/-- **The data of the recorded dimensions** of the wraps of `g` at the matrices `A` of `s`: one slot `vs[i]` of size
`n × M` for the wrap number `i`, without literal, holding an isometry `V` (`V^† V = 1_M`) whose range projection
`V V^†` is the matrix that the projection token form of the conjugate pushes at `A`; the terms of the wrap are within
(VB2) at `M`; and `M` is at most the product of the dimensions of the wires of the conjugate. -/
def WrapDimData (s : Shape) (A : ℕ → FM) (g : GPart) (vs : List DSlot) : Prop :=
  vs.length = g.wraps.length ∧ ∀ i < g.wraps.length,
    (vs.getD i (0, 0, none, 0)).2.2.1 = none ∧
    Boxed (vs.getD i (0, 0, none, 0)).1 (vs.getD i (0, 0, none, 0)).2.1 (vs.getD i (0, 0, none, 0)).2.2.2 ∧
    fmul (vs.getD i (0, 0, none, 0)).2.1 (vs.getD i (0, 0, none, 0)).1 (vs.getD i (0, 0, none, 0)).2.1
      (fadj (vs.getD i (0, 0, none, 0)).1 (vs.getD i (0, 0, none, 0)).2.1 (vs.getD i (0, 0, none, 0)).2.2.2)
      (vs.getD i (0, 0, none, 0)).2.2.2 = fid (vs.getD i (0, 0, none, 0)).2.1 ∧
    Pushes (s.mat A) s.rows s.cols ((ltabOf s g).tid (wrapLets g (g.wraps.getD i default))).2.2
      ((vs.getD i (0, 0, none, 0)).1, (vs.getD i (0, 0, none, 0)).1,
        fmul (vs.getD i (0, 0, none, 0)).1 (vs.getD i (0, 0, none, 0)).2.1 (vs.getD i (0, 0, none, 0)).1
          (vs.getD i (0, 0, none, 0)).2.2.2
          (fadj (vs.getD i (0, 0, none, 0)).1 (vs.getD i (0, 0, none, 0)).2.1 (vs.getD i (0, 0, none, 0)).2.2.2)) ∧
    vb2Slots (vs.getD i (0, 0, none, 0)).2.1 (g.wraps.getD i default).2.2.length ∧
    (vs.getD i (0, 0, none, 0)).2.1 ≤ wrapSize s g (g.wraps.getD i default)

variable {s : Shape} {A : ℕ → FM} {g : GPart} {vs : List DSlot} {ids : List (List MTok × List MTok)}

/-- The matrix of an appended slot at the appended matrices. -/
theorem mat_appendSI {i : ℕ} (hi : i < vs.length)
    (hb : Boxed (vs.getD i (0, 0, none, 0)).1 (vs.getD i (0, 0, none, 0)).2.1 (vs.getD i (0, 0, none, 0)).2.2.2) :
    (s.appendSI vs ids).mat (s.extendA A vs) (s.mats.length + i) = (vs.getD i (0, 0, none, 0)).2.2.2 := by
  have hr : (s.appendSI vs ids).rows (s.mats.length + i) = (vs.getD i (0, 0, none, 0)).1 := by
    unfold Shape.rows; rw [entry_appendSI hi]; rfl
  have hc : (s.appendSI vs ids).cols (s.mats.length + i) = (vs.getD i (0, 0, none, 0)).2.1 := by
    unfold Shape.cols; rw [entry_appendSI hi]; rfl
  have hA : s.extendA A vs (s.mats.length + i) = (vs.getD i (0, 0, none, 0)).2.2.2 := by
    unfold Shape.extendA
    rw [ite_eq_right_iff.2 (fun h => absurd h (by omega)), Nat.add_sub_cancel_left]
  rw [Shape.mat, hr, hc, hA, fbox_of_boxed hb]

/-- **The identities of the recorded dimensions hold at the appended matrices**, from their data at the matrices of
the certificate, when the projection token forms name slots of the certificate only. -/
theorem dimIds_hold_appendSI (hW : WrapDimData s A g vs)
    (hT : ∀ i < g.wraps.length, ∀ k ∈ tokSlots ((ltabOf s g).tid (wrapLets g (g.wraps.getD i default))).2.2,
      k < s.mats.length) :
    ∀ e ∈ dimIds s g vs, ∃ (r c : ℕ) (F G : FM),
      mres (fOps ((s.appendSI vs ids).mat (s.extendA A vs))) (s.appendSI vs ids).rows (s.appendSI vs ids).cols e.1 =
        some (r, c, F) ∧
      mres (fOps ((s.appendSI vs ids).mat (s.extendA A vs))) (s.appendSI vs ids).rows (s.appendSI vs ids).cols e.2 =
        some (r, c, G) ∧ fbox r c F = fbox r c G := by
  intro e he
  obtain ⟨i, hi, he⟩ := List.mem_flatMap.1 he
  have hi' := List.mem_range.1 hi
  have hiv : i < vs.length := hW.1 ▸ hi'
  obtain ⟨-, hb, hiso, hp, -, -⟩ := hW.2 i hi'
  have hr : (s.appendSI vs ids).rows (s.mats.length + i) = (vs.getD i (0, 0, none, 0)).1 := by
    unfold Shape.rows; rw [entry_appendSI hiv]; rfl
  have hc : (s.appendSI vs ids).cols (s.mats.length + i) = (vs.getD i (0, 0, none, 0)).2.1 := by
    unfold Shape.cols; rw [entry_appendSI hiv]; rfl
  have hm := mat_appendSI (s := s) (A := A) (ids := ids) hiv hb
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl
  · refine ⟨_, _, _, fid (vs.getD i (0, 0, none, 0)).2.1, mres_of_pushes (pushes_adjMul _), ?_, ?_⟩
    · rw [hc]; exact mres_of_pushes (Pushes.idm _ 0)
    · rw [hr, hc, hm, hiso]
  · refine ⟨_, _, _, fmul (vs.getD i (0, 0, none, 0)).1 (vs.getD i (0, 0, none, 0)).2.1
        (vs.getD i (0, 0, none, 0)).1 (vs.getD i (0, 0, none, 0)).2.2.2
        (fadj (vs.getD i (0, 0, none, 0)).1 (vs.getD i (0, 0, none, 0)).2.1 (vs.getD i (0, 0, none, 0)).2.2.2),
      mres_of_pushes (pushes_mulAdj _), ?_, ?_⟩
    · rw [hr]; exact mres_of_pushes (Pushes.appendSI (hT i hi') hp)
    · rw [hr, hc, hm]

/-- **(VB2) at the recorded dimensions** on the certificate with the data of the recorded dimensions appended. -/
theorem wrapDimsVB2_of_data (hW : WrapDimData s A g vs) (hids : ∀ e ∈ dimIds s g vs, e ∈ ids) :
    WrapDimsVB2 (s.appendSI vs ids) g :=
  wrapDimsVB2_appendSI hW.1 hids fun i hi => ⟨(hW.2 i hi).2.2.2.2.1, (hW.2 i hi).2.2.2.2.2⟩

end Data

end SymPlGH.Paper.PrintedRows
