module

public import SymPlGH.Decision.Compile.Bal.EncInv
public import SymPlGH.Decision.Compile.Bal.SkelExt
public import SymPlGH.Decision.Compile.Bal.Graded.IdHolds

/-!
# The encoding and block identities of a completed skeleton

Theorem 45.2 with Lemma 43.2 and Section 43, completeness direction. The row form and the column
form share the encoding of a layout: the basis columns (`basisOK`), the unit identities of `η̂` (`unitReq`), the
intertwining identities of the images (`intwReq`), the decoding identity of the tested word, and the block checks
(`blkOK`) with the size identities (`sizeReq`) and the block identities of the columns and of the decoding slot
(`blkReq`). This file shows when these hold at a completed skeleton.

* **Identities.** An identity holds at the matrices of a shape (`Shape.IdOK`; the further identities hold exactly
  when each one does, `Shape.extra_iff_idOK`) when both sides evaluate to the same value: a size identity when the
  slot has the sizes (`Shape.idOK_sizeId`, `Shape.idOK_colId`), a slot equal to a token list when the slot holds its
  value (`Shape.idOK_slot`), a block of a column or of the decoding slot when the slot holds the block applied to it
  (`Shape.idOK_colBlock`, `Shape.idOK_decBlock`), a decoding identity when the decoding slot is a left inverse of
  the encoding (`Shape.idOK_decode`), the intertwining identities of an image when its slots intertwine the
  encodings (`Shape.idOK_intw`).
* **Lists.** The size identities hold when the basis columns and the actions have their sizes
  (`Shape.idOK_sizeReq`); the block identities hold when the columns, the decoding slot and the slots after them do
  (`Shape.idOK_blkReq`); the unit identities hold when `η̂` holds the traces of the left regular matrices of the
  reference (`Shape.idOK_unitReq`), by the unit laws `Σ_i τ(b_i) L_c(b_i) = 1 = Σ_i τ(b_i) R_c(b_i)` of passing
  action slots (`Shape.unitLaw_actL`, `Shape.unitLaw_actR`).
* **Invariance.** The size and block identities and the tested spaces of a layout depend only on the skeleton
  (`sizeReq_withMEQ`, `blkReq_withMEQ`, `testsAtFn_withMEQ`), and the queries of a tested space are present at the
  completion by universal diagram lists exactly when they are at the shape (`queriesPresent_extend_fillUniv`).
* **At a completed skeleton.** The block checks pass when the size and block identities of a layout whose words
  have at most `dG` letters are listed (`SkelFacts.blkOK_extend`). Appended basis columns (`basisSlots`, at the
  indices `basIdx`) pass the basis checks (`Shape.basisOK_extend`, `Shape.basisOK_bool_extend`); a block of the
  encoding has a value fixed by the skeleton (`SkelFacts.blkVal`, `SkelFacts.ev_blkVal`), and columns and a
  decoding slot followed by their blocks (`colSlots`, `decSlots`, placed as `Shape.SlotsAt`) satisfy the block
  identities (`SkelFacts.idOK_blkReq_extend`); the slot `η̂` of the traces of the skeleton (`etaSlot`) satisfies the
  unit identities (`SkelFacts.idOK_unitReq_extend`).
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Decision.Compile.Bal

open SymPlGH.Decision.Compile SymPlGH.Decision.Run SymPlGH.Decision.Spaces SymPlGH.Decision.Spaces.Words
open RowsTok

/-! ### Identities at the matrices of a shape -/

namespace Shape

variable (s : Shape) (A : ℕ → FM)

/-- **An identity holds at the matrices `A`**: both sides have values of the same sizes, equal on their box; the
identity holding at the flat matrices of the shape (`Graded.IdHolds`). -/
def IdOK (e : List MTok × List MTok) : Prop :=
  Graded.IdHolds (s.mat A) s.rows s.cols e

/-- The extra identities of a shape hold exactly when every listed extra identity passes. -/
theorem extra_iff_idOK : s.Extra A ↔ ∀ e ∈ s.extra, s.IdOK A e := Iff.rfl

variable {s A}

/-- An identity whose two sides evaluate to matrices of the same size with equal boxes passes. -/
theorem idOK_of_ev {e : List MTok × List MTok} {r c : ℕ} {F G : FM} (hv : Ev (s.mat A) s.rows s.cols e.1 (r, c, F))
    (hw : Ev (s.mat A) s.rows s.cols e.2 (r, c, G)) (h : fbox r c F = fbox r c G) : s.IdOK A e :=
  ⟨r, c, F, G, mres_of_ev hv, mres_of_ev hw, h⟩

/-- The header identities pass at every shape. -/
theorem idOK_headerPair (n : ℕ) : s.IdOK A (headerPair n) := s.extraPair_headerPair A n

/-- **A slot holding the value of a token list**: the identity `k = T` holds. -/
theorem idOK_slot {k : ℕ} {T : List MTok} {F : FM} (hT : Ev (s.mat A) s.rows s.cols T (s.rows k, s.cols k, F))
    (hF : fbox (s.rows k) (s.cols k) F = s.mat A k) : s.IdOK A ([(0, k, 0)], T) :=
  idOK_of_ev (ev_mat k 0) hT (by rw [hF, fbox_of_boxed (RowsEnc.boxed_mat k)])

/-- **A size identity holds** when the slot has the sizes. -/
theorem idOK_sizeId {k r c : ℕ} (hr : s.rows k = r) (hc : s.cols k = c) : s.IdOK A (sizeId k r c) := by
  subst hr hc
  have E := ev_mul (ev_mul (ev_id (mat := s.mat A) (rows := s.rows) (cols := s.cols) (s.rows k) 0) (ev_mat k 0)
    0 0) (ev_id (s.cols k) 0) 0 0
  refine idOK_of_ev (ev_mat k 0) (ev_congr E ?_) rfl
  rw [fmul_fid_left (RowsEnc.boxed_mat k), fmul_fid_right (RowsEnc.boxed_mat k)]

/-- **A column identity holds** when the slot has the columns. -/
theorem idOK_colId {k c : ℕ} (hc : s.cols k = c) : s.IdOK A (colId k c) := by
  subst hc
  refine idOK_of_ev (ev_mat k 0) (ev_congr (ev_mul (ev_mat k 0) (ev_id (s.cols k) 0) 0 0) ?_) rfl
  rw [fmul_fid_right (RowsEnc.boxed_mat k)]

/-- **A block of a column**: the slot `k` holding the value of the block tokens `T` applied to the column `col`
satisfies `k = T col`. -/
theorem idOK_colBlock {k col : ℕ} {T : List MTok} {r n : ℕ} {M : FM} (hT : Ev (s.mat A) s.rows s.cols T (r, n, M))
    (hr : s.rows col = n) (hkr : s.rows k = r) (hkc : s.cols k = s.cols col)
    (hm : s.mat A k = fmul r n (s.cols col) M (s.mat A col)) : s.IdOK A ([(0, k, 0)], tComp [(0, col, 0)] T) := by
  refine idOK_slot (F := fmul r n (s.cols col) M (s.mat A col))
    (ev_congr (ev_mul hT (ev_sizes (ev_mat col 0) hr rfl) 0 0) ?_) ?_
  · rw [hkr, hkc]
  · rw [hm, ← hkr, ← hkc]
    exact fbox_of_boxed (boxed_fmul _ _ _ _ _)

/-- **A block of the decoding slot**: the slot `k` holding the decoding slot `l` after the adjoint of the block
tokens `T` satisfies `k = l T^†`. -/
theorem idOK_decBlock {k l : ℕ} {T : List MTok} {r n : ℕ} {M : FM} (hT : Ev (s.mat A) s.rows s.cols T (r, n, M))
    (hc : s.cols l = n) (hkr : s.rows k = s.rows l) (hkc : s.cols k = r)
    (hm : s.mat A k = fmul (s.rows l) n r (s.mat A l) (fadj r n M)) :
    s.IdOK A ([(0, k, 0)], tComp (tAdj T) [(0, l, 0)]) := by
  refine idOK_slot (F := fmul (s.rows l) n r (s.mat A l) (fadj r n M))
    (ev_congr (ev_mul (ev_sizes (ev_mat l 0) rfl hc) (ev_adj hT 0 0) 0 0) ?_) ?_
  · rw [hkr, hkc]
  · rw [hm, ← hkr, ← hkc]
    exact fbox_of_boxed (boxed_fmul _ _ _ _ _)

/-! ### The size and block identities of a layout -/

/-- **The size identities hold** when the basis columns and the actions on every letter code have their
sizes. -/
theorem idOK_sizeReq {lay : RowsLayout}
    (hb : ∀ i < s.kdim, s.rows (lay.1.2.2.2.1.getD i 0) = s.kdim ∧ s.cols (lay.1.2.2.2.1.getD i 0) = 1)
    (hA : ∀ c ≤ s.dims.length, RowsEnc.ActSz s c) : ∀ e ∈ sizeReq s lay, s.IdOK A e := by
  intro e he
  simp only [sizeReq, actIds, List.mem_append, List.mem_map, List.mem_range, List.mem_flatMap, List.mem_cons,
    List.mem_nil_iff, or_false] at he
  rcases he with ⟨i, hi, rfl⟩ | ⟨d, hd, i, hi, rfl | rfl⟩
  · exact idOK_sizeId (hb i hi).1 (hb i hi).2
  · exact idOK_sizeId ((hA d (by omega)) i hi).1 ((hA d (by omega)) i hi).2.1
  · exact idOK_sizeId ((hA d (by omega)) i hi).2.2.1 ((hA d (by omega)) i hi).2.2.2

/-- **The block identities hold** when the columns have the sizes of their words, the decoding slot has the
columns of the tested word, and the slots after them satisfy the block identities. -/
theorem idOK_blkReq {lay : RowsLayout}
    (hcol : ∀ y ∈ lay.2.1, s.rows y.2.1 = s.csz (s.gl' (s.canonG y.2.2)) ∧ s.cols y.2.1 = 1)
    (hcb : ∀ y ∈ lay.2.1, ∀ p ∈ (encBlocks s lay.1.2.2.2.1 y.2.2).zipIdx,
      s.IdOK A ([(0, y.2.1 + 1 + p.2, 0)], tComp [(0, y.2.1, 0)] p.1.2.2))
    (hl : s.cols lay.1.2.1 = s.csz (s.gl' (s.canonG lay.2.2.1)))
    (hlb : ∀ q ∈ (encBlocks s lay.1.2.2.2.1 lay.2.2.1).zipIdx,
      s.IdOK A ([(0, lay.1.2.1 + 1 + q.2, 0)], tComp (tAdj q.1.2.2) [(0, lay.1.2.1, 0)])) :
    ∀ e ∈ blkReq s lay, s.IdOK A e := by
  intro e he
  simp only [blkReq, List.mem_append, List.mem_flatMap, List.mem_cons, List.mem_map] at he
  rcases he with ⟨y, hy, rfl | ⟨p, hp, rfl⟩⟩ | rfl | ⟨q, hq, rfl⟩
  · exact idOK_sizeId (hcol y hy).1 (hcol y hy).2
  · exact hcb y hy p hp
  · exact idOK_colId hl
  · exact hlb q hq

/-! ### Basis columns -/

local notation "ucol" => SymPlGH.Decision.Even.unitCol

/-- The unit column `ucol k i` is boxed at `k × 1`. -/
theorem boxed_ucol (k i : ℕ) : Boxed k 1 (ucol k i) := fun a b h => by
  simp only [SymPlGH.Decision.Even.unitCol]
  split_ifs with h'
  · exact absurd ⟨h'.2.1, by omega⟩ h
  · rfl

/-- **Basis columns of the sizes and values of the unit columns** (`RowsEnc.BasisOK`). -/
theorem basisOK_of_slots {bas : List ℕ}
    (h : ∀ i < s.kdim, s.rows (bas.getD i 0) = s.kdim ∧ s.cols (bas.getD i 0) = 1 ∧ A (bas.getD i 0) = ucol s.kdim i) :
    RowsEnc.BasisOK (s := s) (A := A) bas := fun i hi => by
  obtain ⟨hr, hc, hA⟩ := h i hi
  refine ⟨?_, hr, hc⟩
  rw [mat, hr, hc, hA, fbox_of_boxed (boxed_ucol _ _)]

/-- **The basis check passes** when the basis slots carry the literal unit columns. -/
theorem basisOK_of_lits {lay : RowsLayout} (hlen : lay.1.2.2.2.1.length = s.kdim)
    (hlit : ∀ i < s.kdim, s.litOf (lay.1.2.2.2.1.getD i 0) = some (unitCol s.kdim i)) :
    basisOK s.view lay = true := by
  simp only [basisOK, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range]
  refine ⟨hlen, fun i hi => ?_⟩
  have h : (s.view.1.getD (lay.1.2.2.2.1.getD i 0) (0, 0, none)).2.2 = some (unitCol s.view.2.2.2.1 i) :=
    hlit i hi
  rw [h]

/-! ### The unit laws of the action slots -/

variable (s A) in
/-- The trace of the left regular matrix `i` of the reference (`0` beyond the basis). -/
def trL (i : ℕ) : ℂ := if h : i < s.kdim then Matrix.trace (s.regL A ⟨i, h⟩) else 0

/-- When the action checks pass, the left regular actions satisfy `∑ᵢ tr(Lᵢ) Lᵢ = 1`. -/
theorem sum_trace_regL (hA : s.ActionChecks A) : ∑ i, Matrix.trace (s.regL A i) • s.regL A i = 1 := by
  have htr : ∀ l, Matrix.trace (s.regL A l) = ∑ j, s.cst A l j j := by
    intro l
    have e : s.regL A l = s.regL A l * ∑ j, s.regL A j * s.regL A j := by rw [hA.sumSq, Matrix.mul_one]
    conv_lhs => rw [e]
    rw [Matrix.mul_sum, Matrix.trace_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [cst, Matrix.mul_assoc]
  calc ∑ i, Matrix.trace (s.regL A i) • s.regL A i = ∑ i, ∑ j, s.cst A i j j • s.regL A i := by
        simp only [htr, Finset.sum_smul]
    _ = ∑ j, ∑ i, s.cst A i j j • s.regL A i := Finset.sum_comm
    _ = ∑ j, s.regL A j * s.regL A j := by simp only [hA.mul]
    _ = 1 := hA.sumSq

/-- Under the action checks, the right regular actions weighted by the traces of the left regular
    actions sum to the identity. -/
theorem sum_trace_regR (hA : s.ActionChecks A) : ∑ i, Matrix.trace (s.regL A i) • s.regR A i = 1 := by
  ext m n
  have e : ∑ i, Matrix.trace (s.regL A i) * s.cst A m n i =
      Matrix.trace (s.regL A m * s.regL A n * ∑ i, Matrix.trace (s.regL A i) • s.regL A i) := by
    rw [Matrix.mul_sum, Matrix.trace_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
    rfl
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, hA.regRight]
  rw [e, sum_trace_regL hA, Matrix.mul_one, hA.orth, Matrix.one_apply]

/-- **The unit law of the left actions**: `Σ_i τ(b_i) L_c(b_i) = 1` on every letter code `c`. -/
theorem unitLaw_actL (hA : s.ActionChecks A) {c : ℕ} (hc : c ≤ s.dims.length) :
    fbox (s.cdim c) (s.cdim c) ((List.range s.kdim).map fun i => s.trL A i • s.mat A (s.actLIdx c i)).sum =
      fid (s.cdim c) := by
  rw [← fbox_of_boxed (boxed_fid (s.cdim c)), fbox_eq_iff, fmat_fid, sum_range_fin, fmat_sum]
  simp only [fmat_smul, trL, Fin.is_lt, dite_true]
  rcases c with _ | g
  · rw [cdim_zero]
    exact sum_trace_regL hA
  · rw [cdim_succ]
    exact (hA.letters g (by omega)).unitL

/-- **The unit law of the right actions**: `Σ_i τ(b_i) R_c(b_i) = 1` on every letter code `c`. -/
theorem unitLaw_actR (hA : s.ActionChecks A) {c : ℕ} (hc : c ≤ s.dims.length) :
    fbox (s.cdim c) (s.cdim c) ((List.range s.kdim).map fun i => s.trL A i • s.mat A (s.actRIdx c i)).sum =
      fid (s.cdim c) := by
  rw [← fbox_of_boxed (boxed_fid (s.cdim c)), fbox_eq_iff, fmat_fid, sum_range_fin, fmat_sum]
  simp only [fmat_smul, trL, Fin.is_lt, dite_true]
  rcases c with _ | g
  · rw [cdim_zero]
    exact sum_trace_regR hA
  · rw [cdim_succ]
    exact (hA.letters g (by omega)).unitR

/-! ### The unit, decoding and intertwining identities -/

/-- `e_i^† X` for a `k × 1` matrix `X` is the `1 × 1` matrix of its entry `i`. -/
theorem fmul_ucol {k i : ℕ} (hi : i < k) (X : FM) :
    fmul 1 k 1 (fadj k 1 (ucol k i)) X = fbox 1 1 (fun _ _ => X i 0) := by
  funext a b
  simp only [fmul, fbox]
  split_ifs with h
  · obtain ⟨ha, hb⟩ := h
    obtain rfl : a = 0 := by omega
    obtain rfl : b = 0 := by omega
    rw [Finset.sum_eq_single i]
    · simp [fadj, SymPlGH.Decision.Even.unitCol, hi]
    · intro m _ hm
      simp [fadj, SymPlGH.Decision.Even.unitCol, hm]
    · intro h'
      exact absurd (Finset.mem_range.2 hi) h'
  · rfl

/-- A `1 × 1` scalar matrix tensored with an `r × c` matrix is its multiple. -/
theorem fkron_scalar {r c : ℕ} (x : ℂ) {L : FM} (hL : Boxed r c L) :
    fkron 1 1 r c (fbox 1 1 (fun _ _ => x)) L = x • L := by
  rw [SymPlGH.Decision.Compile.fkron_one_one hL]
  simp [fbox]

/-- **The unit identities hold** (Rows (U)) when the basis columns are the unit columns, the slot `η̂` holds the
traces of the left regular matrices of the reference, the action slots pass the action checks, and every listed
letter code has actions of its size and an encoding slot with the rows of its letter. -/
theorem idOK_unitReq {lay : RowsLayout} (hk : 0 < s.kdim) (hAc : s.ActionChecks A)
    (hb : RowsEnc.BasisOK (s := s) (A := A) lay.1.2.2.2.1)
    (heta : s.rows lay.1.1 = s.kdim ∧ s.cols lay.1.1 = 1 ∧ ∀ i < s.kdim, s.mat A lay.1.1 i 0 = s.trL A i)
    (hcodes : ∀ c ∈ 0 :: lay.1.2.2.2.2.map (·.1), c ≤ s.dims.length ∧ RowsEnc.ActSz s c ∧
      cdimV s.view lay.1.2.2.2.2 c = s.cdim c) :
    ∀ e ∈ unitReq s.view lay, s.IdOK A e := by
  intro e he
  obtain ⟨c, hc, he⟩ := List.mem_flatMap.1 he
  obtain ⟨hcl, hcs, hcv⟩ := hcodes c hc
  have hη : Ev (s.mat A) s.rows s.cols [(0, lay.1.1, 0)] (s.kdim, 1, s.mat A lay.1.1) :=
    ev_sizes (ev_mat _ 0) heta.1 heta.2.1
  have hne : List.range s.kdim ≠ [] := by rw [Ne, List.range_eq_nil]; exact hk.ne'
  -- the identity of the actions at the slots `f i`
  have key : ∀ f : ℕ → ℕ, (∀ i < s.kdim, s.rows (f i) = s.cdim c ∧ s.cols (f i) = s.cdim c) →
      fbox (s.cdim c) (s.cdim c) ((List.range s.kdim).map fun i => s.trL A i • s.mat A (f i)).sum =
        fid (s.cdim c) →
      s.IdOK A (sumTerms ((List.range s.kdim).map fun i => [(0, lay.1.2.2.2.1.getD i 0, 0), (4, 0, 0),
        (0, lay.1.1, 0), (2, 0, 0), (0, f i, 0), (3, 0, 0)]), [(1, cdimV s.view lay.1.2.2.2.2 c, 0)]) := by
    intro f hf hlaw
    refine idOK_of_ev (F := ((List.range s.kdim).map fun i => s.trL A i • s.mat A (f i)).sum)
      (ev_sumTerms _ _ hne (fun i hi => ?_) (fun i hi => ((RowsEnc.boxed_mat _).smul _).mono
        (hf i (List.mem_range.1 hi)).1 (hf i (List.mem_range.1 hi)).2)) (ev_sizes (ev_id _ 0) hcv hcv) ?_
    · have hi := List.mem_range.1 hi
      obtain ⟨hm, hr, hcol⟩ := hb i hi
      have hbi : Ev (s.mat A) s.rows s.cols [(0, lay.1.2.2.2.1.getD i 0, 0)] (s.kdim, 1, ucol s.kdim i) :=
        ev_congr (ev_mat _ 0) (by rw [hm, hr, hcol])
      have hL : Ev (s.mat A) s.rows s.cols [(0, f i, 0)] (s.cdim c, s.cdim c, s.mat A (f i)) :=
        ev_sizes (ev_mat _ 0) (hf i hi).1 (hf i hi).2
      have E := ev_kron (ev_mul (ev_adj hbi 0 0) hη 0 0) hL 0 0
      refine ev_congr (ev_sizes E (Nat.one_mul _) (Nat.one_mul _)) ?_
      rw [fmul_ucol hi, heta.2.2 i hi, fkron_scalar _ ((RowsEnc.boxed_mat _).mono (hf i hi).1 (hf i hi).2)]
    · rw [hlaw, hcv, fbox_of_boxed (boxed_fid _)]
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at he
  rcases he with rfl | rfl
  · exact key (fun i => s.actLIdx c i) (fun i hi => ⟨(hcs i hi).1, (hcs i hi).2.1⟩) (unitLaw_actL hAc hcl)
  · exact key (fun i => s.actRIdx c i) (fun i hi => ⟨(hcs i hi).2.2.1, (hcs i hi).2.2.2⟩) (unitLaw_actR hAc hcl)

/-- **A decoding identity holds** (Rows (T)): the slot `l` is a left inverse of the value `J` of the encoding
tokens `T`. -/
theorem idOK_decode {l : ℕ} {T : List MTok} {n m : ℕ} {J : FM} (hT : Ev (s.mat A) s.rows s.cols T (n, m, J))
    (hr : s.rows l = m) (hc : s.cols l = n) (hinv : fmul m n m (s.mat A l) J = fid m) :
    s.IdOK A ([(0, l, 0)] ++ T ++ [(2, 0, 0)], [(1, m, 0)]) :=
  idOK_of_ev (ev_congr (ev_mul (ev_sizes (ev_mat l 0) hr hc) hT 0 0) (by rw [hinv])) (ev_id m 0) rfl

/-- **The intertwining identities of an image hold** (Rows (I)): the generator slot `gk` and the literal slot
`tk` satisfy `g J_X = J_Y t` and `g^† J_Y = J_X t^†` at the values of the encoding tokens. -/
theorem idOK_intw {gk tk : ℕ} {TX TY : List MTok} {nX mX nY mY : ℕ} {JX JY : FM}
    (hX : Ev (s.mat A) s.rows s.cols TX (nX, mX, JX)) (hY : Ev (s.mat A) s.rows s.cols TY (nY, mY, JY))
    (hg : s.rows gk = nY ∧ s.cols gk = nX) (ht : s.rows tk = mY ∧ s.cols tk = mX)
    (h1 : fmul nY nX mX (s.mat A gk) JX = fmul nY mY mX JY (s.mat A tk))
    (h2 : fmul nX nY mY (fadj nY nX (s.mat A gk)) JY = fmul nX mX mY JX (fadj mY mX (s.mat A tk))) :
    s.IdOK A ([(0, gk, 0)] ++ TX ++ [(2, 0, 0)], TY ++ [(0, tk, 0), (2, 0, 0)]) ∧
      s.IdOK A ([(0, gk, 0), (4, 0, 0)] ++ TY ++ [(2, 0, 0)], TX ++ [(0, tk, 0), (4, 0, 0), (2, 0, 0)]) := by
  have hgk := ev_sizes (ev_mat (mat := s.mat A) (rows := s.rows) (cols := s.cols) gk 0) hg.1 hg.2
  have htk := ev_sizes (ev_mat (mat := s.mat A) (rows := s.rows) (cols := s.cols) tk 0) ht.1 ht.2
  refine ⟨idOK_of_ev (ev_mul hgk hX 0 0) ?_ (by rw [h1]), idOK_of_ev (ev_mul (ev_adj hgk 0 0) hY 0 0) ?_ (by rw [h2])⟩
  · have E := ev_mul hY htk 0 0
    simpa [List.append_assoc] using E
  · have E := ev_mul hX (ev_adj htk 0 0) 0 0
    simpa [List.append_assoc] using E

end Shape

/-! ### Invariance under the appended slots, the identities and the queries -/

variable (s : Shape) (m : List (ℕ × ℕ × Option (List (List NumC)))) (e : List (List MTok × List MTok))
  (qs : List (List ℕ × List ℕ × List (List ℕ)))

/-- The size requirements of a layout do not depend on the matrices, identities and queries of the
    shape. -/
theorem sizeReq_withMEQ (lay : RowsLayout) : sizeReq (s.withMEQ m e qs) lay = sizeReq s lay := rfl

/-- The block requirements of a layout do not depend on the matrices, identities and queries of the
    shape. -/
theorem blkReq_withMEQ (lay : RowsLayout) : blkReq (s.withMEQ m e qs) lay = blkReq s lay := by
  simp only [blkReq, encBlocks_withMEQ, Shape.gl'_canonG_withMEQ]
  rfl

/-- The test functions do not depend on the matrices, identities and queries of the shape. -/
theorem testsAtFn_withMEQ (lay : RowsLayout) (pairs : List ((ℕ × ℕ) × (ℕ × ℕ))) :
    testsAtFn (s.withMEQ m e qs) lay pairs = testsAtFn s lay pairs := by
  simp only [testsAtFn, encBlocks_withMEQ]

/-- **The queries of a tested space are present at the completion** of an extension by universal diagram lists
exactly when they are at the shape: the completion keeps the sources and targets of the queries. -/
theorem queriesPresent_extend_fillUniv (tl : List DSlot) (extra : List (List MTok × List MTok))
    (w : (ℕ × List ℕ) × (ℕ × List ℕ)) : queriesPresent (s.extend tl extra).fillUniv w = queriesPresent s w := by
  have hq : ∀ u v : List ℕ, qHas (s.extend tl extra).fillUniv u v = qHas s u v := by
    intro u v
    simp only [qHas, Shape.fillUniv, Shape.queries_withQueries, List.any_map, Function.comp_def]
    rfl
  simp only [queriesPresent, hq]
  rfl

/-! ### The block checks at a completed skeleton -/

/-- The Boolean membership test passes for a member of the list. -/
theorem memE_of_mem' {α : Type} [DecidableEq α] {x : α} {l : List α} (h : x ∈ l) : memE x l = true :=
  List.any_eq_true.2 ⟨x, h, decide_eq_true rfl⟩

/-- **The block checks pass** at a shape filled by universal diagram lists, with the checks of the symmetry, a
nonzero reference, the symmetric letters among the letters, the size and block identities listed and the queries of
every tested space present. -/
theorem blkOK_of {s : Shape} {lay : RowsLayout} (hu : s.univB = true) (hsym : s.SymShapeOK) (hk : 0 < s.kdim)
    (hns : s.nsym ≤ s.dims.length) (hreq : ∀ e ∈ blkReq s lay ++ sizeReq s lay, e ∈ s.extra)
    (hq : ∀ t ∈ testsAtFn s lay [], queriesPresent s t.1 = true) : blkOK s lay = true := by
  simp only [blkOK, hu, (Shape.symOKb_iff s).2 hsym, decide_eq_true hk, decide_eq_true hns, Bool.and_true,
    Bool.true_and, Bool.and_eq_true, List.all_eq_true]
  exact ⟨fun e he => memE_of_mem' (hreq e he), hq⟩

section Corner

open CategoryTheory MonoidalCategory SymPlGH.Decision.Spaces.Pair SymPlGH.Evaluation.Odd.Chains

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C}
  {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] {F : RefFrobenius K} {G : BimFunctor d F}
  {κ : Type} [Fintype κ] {R : κ → C} {D : Bool → C} {z : C} {hz : 𝟙 z = 0} {prm : PairInts}
  {bnd : SkelInts → ℕ} {hs : List DSlot} {Gs : List (Σ X Y : Word (Bool ⊕ κ), real (gl R D) X ⟶ real (gl R D) Y)}
  {s₀ : Shape} {A₀ : ℕ → FM}

/-- **The checks of the symmetry are well posed at every completed extension of a skeleton.** -/
theorem SkelFacts.symShapeOK_extend (hF : SkelFacts G R D hz prm bnd hs Gs s₀ A₀) (tl : List DSlot)
    (extra : List (List MTok × List MTok)) : (s₀.extend tl extra).fillUniv.SymShapeOK :=
  ⟨hF.sym.nsym, hF.sym.two, hF.sym.dim, hF.sym.cup0, hF.sym.cup1⟩

/-- **The block checks pass at a completed extension of a skeleton** listing the size and block identities of a
layout whose words have at most `dG` letters, at a nonzero reference. -/
theorem SkelFacts.blkOK_extend (hF : SkelFacts G R D hz prm bnd hs Gs s₀ A₀) (hk : 0 < F.k) {lay : RowsLayout}
    (hlay : ∀ y ∈ lay.2.1, y.2.2.length ≤ prm.2.2.2.1) (hX : lay.2.2.1.length ≤ prm.2.2.2.1) {tl : List DSlot}
    {extra : List (List MTok × List MTok)} (hreq : ∀ e ∈ blkReq s₀ lay ++ sizeReq s₀ lay, e ∈ extra) :
    blkOK (s₀.extend tl extra).fillUniv lay = true := by
  have hfill := Shape.extend_fillUniv_eq_withMEQ s₀ tl extra
  refine blkOK_of (Shape.univB_fillUniv _) (hF.symShapeOK_extend tl extra) (by rw [← hF.kdim] at hk; exact hk)
    ?_ ?_ ?_
  · show s₀.nsym ≤ s₀.dims.length
    rw [hF.nsym, hF.dims]
    simp [bimDims]
  · intro e he
    rw [hfill, blkReq_withMEQ, sizeReq_withMEQ] at he
    exact hreq e he
  · intro t ht
    rw [queriesPresent_extend_fillUniv]
    rw [hfill, testsAtFn_withMEQ] at ht
    exact hF.queries lay hlay hX t ht

/-! ### The values of the blocks and the slots after the columns -/

/-- **The value of a block of the encoding** of the general word of codes `cs` at literal basis columns `bas`: the
reading of the map that `SkelFacts.enc` fixes (`0` for other token lists). -/
noncomputable def SkelFacts.blkVal (hF : SkelFacts G R D hz prm bnd hs Gs s₀ A₀) {tl₀ : List DSlot}
    {extra₀ : List (List MTok × List MTok)} {bas : List ℕ} (hk : 0 < F.k)
    (hb₀ : RowsEnc.BasisOK (s := s₀.extend tl₀ extra₀) (A := s₀.extendA A₀ tl₀) bas) (cs : List ℕ) (q : BlkD) : FM :=
  open Classical in
  if h : q ∈ encBlocks s₀ bas cs then bimRead G hz (hF.enc tl₀ extra₀ bas hk hb₀ cs q h).choose_spec.choose_spec.choose
  else 0

/-- **The tokens of a block read its value at every extension with the same basis columns.** -/
theorem SkelFacts.ev_blkVal (hF : SkelFacts G R D hz prm bnd hs Gs s₀ A₀) {tl₀ : List DSlot}
    {extra₀ : List (List MTok × List MTok)} {bas : List ℕ} (hk : 0 < F.k)
    (hb₀ : RowsEnc.BasisOK (s := s₀.extend tl₀ extra₀) (A := s₀.extendA A₀ tl₀) bas) (cs : List ℕ) {q : BlkD}
    (hq : q ∈ encBlocks s₀ bas cs) {tl : List DSlot} {extra : List (List MTok × List MTok)}
    (hb : RowsEnc.BasisOK (s := s₀.extend tl extra) (A := s₀.extendA A₀ tl) bas) :
    Ev ((s₀.extend tl extra).mat (s₀.extendA A₀ tl)) (s₀.extend tl extra).rows (s₀.extend tl extra).cols q.2.2
      (s₀.csz (blkNl s₀ q.1 q.2.1), s₀.csz (s₀.gl' (s₀.canonG cs)), hF.blkVal hk hb₀ cs q) := by
  simp only [SkelFacts.blkVal, hq, ↓reduceDIte]
  exact (hF.enc tl₀ extra₀ bas hk hb₀ cs q hq).choose_spec.choose_spec.choose_spec.2.2 tl extra hb

/-- The rows and values of the blocks of the encoding of the general word of codes `cs`. -/
noncomputable def SkelFacts.blkList (hF : SkelFacts G R D hz prm bnd hs Gs s₀ A₀) {tl₀ : List DSlot}
    {extra₀ : List (List MTok × List MTok)} {bas : List ℕ} (hk : 0 < F.k)
    (hb₀ : RowsEnc.BasisOK (s := s₀.extend tl₀ extra₀) (A := s₀.extendA A₀ tl₀) bas) (cs : List ℕ) :
    List (ℕ × FM) :=
  (encBlocks s₀ bas cs).map fun q => (s₀.csz (blkNl s₀ q.1 q.2.1), hF.blkVal hk hb₀ cs q)

end Corner

/-- **The slots of a column and of its blocks**: the column `v` with the rows `n` of its word, then each block
`M` with rows `r` applied to it. -/
def colSlots (n : ℕ) (v : FM) (blks : List (ℕ × FM)) : List DSlot :=
  (n, 1, none, fbox n 1 v) :: blks.map fun b => (b.1, 1, none, fmul b.1 n 1 b.2 (fbox n 1 v))

/-- **The slots of a decoding slot and of its blocks**: the `m × n` matrix `l`, then `l M^†` for each block `M`
with rows `r`. -/
def decSlots (m n : ℕ) (l : FM) (blks : List (ℕ × FM)) : List DSlot :=
  (m, n, none, fbox m n l) :: blks.map fun b => (m, b.1, none, fmul m n b.1 (fbox m n l) (fadj b.1 n b.2))

/-- Every slot produced by `colSlots` is boxed at its listed dimensions. -/
theorem boxed_colSlots {n : ℕ} {v : FM} {blks : List (ℕ × FM)} : ∀ h ∈ colSlots n v blks, Boxed h.1 h.2.1 h.2.2.2 := by
  intro h hh
  simp only [colSlots, List.mem_cons, List.mem_map] at hh
  rcases hh with rfl | ⟨b, -, rfl⟩
  · exact boxed_fbox _ _ _
  · exact boxed_fmul _ _ _ _ _

/-- Every slot produced by `decSlots` is boxed at its listed dimensions. -/
theorem boxed_decSlots {m n : ℕ} {l : FM} {blks : List (ℕ × FM)} :
    ∀ h ∈ decSlots m n l blks, Boxed h.1 h.2.1 h.2.2.2 := by
  intro h hh
  simp only [decSlots, List.mem_cons, List.mem_map] at hh
  rcases hh with rfl | ⟨b, -, rfl⟩
  · exact boxed_fbox _ _ _
  · exact boxed_fmul _ _ _ _ _

/-- Every slot produced by `colSlots` has literal entries. -/
theorem litsAt_colSlots (L : List ℝ) {n : ℕ} {v : FM} {blks : List (ℕ × FM)} : ∀ h ∈ colSlots n v blks, h.LitsAt L := by
  intro h hh
  simp only [colSlots, List.mem_cons, List.mem_map] at hh
  rcases hh with rfl | ⟨b, -, rfl⟩ <;> exact fun _ hl => by cases hl

/-- Every slot produced by `decSlots` has literal entries. -/
theorem litsAt_decSlots (L : List ℝ) {m n : ℕ} {l : FM} {blks : List (ℕ × FM)} :
    ∀ h ∈ decSlots m n l blks, h.LitsAt L := by
  intro h hh
  simp only [decSlots, List.mem_cons, List.mem_map] at hh
  rcases hh with rfl | ⟨b, -, rfl⟩ <;> exact fun _ hl => by cases hl

namespace Shape

/-- **The slots `ds` sit at the indices `r, r + 1, …`** of the shape `s` with the matrices `A`. -/
def SlotsAt (s : Shape) (A : ℕ → FM) (r : ℕ) (ds : List DSlot) : Prop :=
  ∀ j (hj : j < ds.length), s.mats.getD (r + j) (0, 0, none) = ds[j].entry ∧ A (r + j) = ds[j].2.2.2

/-- **Appended slots sit after the slots before them.** -/
theorem slotsAt_extend (s : Shape) (A : ℕ → FM) (pre ds post : List DSlot) (extra : List (List MTok × List MTok)) :
    (s.extend (pre ++ ds ++ post) extra).SlotsAt (s.extendA A (pre ++ ds ++ post)) (s.mats.length + pre.length) ds := by
  intro j hj
  have hl : pre.length + j < (pre ++ ds ++ post).length := by simp; omega
  have e : (pre ++ ds ++ post)[pre.length + j]'hl = ds[j] := by
    rw [List.getElem_append_left (by simp; omega), List.getElem_append_right (by omega)]
    simp
  rw [Nat.add_assoc, mats_extend_tail s _ extra hl, extendA_tail s _ A hl, e]
  exact ⟨rfl, rfl⟩

variable {s : Shape} {A : ℕ → FM} {r : ℕ} {ds : List DSlot}

/-- The slots placed at position `r` give the row counts of the shape at `r + j`. -/
theorem SlotsAt.rows (h : s.SlotsAt A r ds) {j : ℕ} (hj : j < ds.length) : s.rows (r + j) = ds[j].1 := by
  rw [Shape.rows, (h j hj).1]; rfl

/-- The slots placed at position `r` give the column counts of the shape at `r + j`. -/
theorem SlotsAt.cols (h : s.SlotsAt A r ds) {j : ℕ} (hj : j < ds.length) : s.cols (r + j) = ds[j].2.1 := by
  rw [Shape.cols, (h j hj).1]; rfl

/-- The slots placed at position `r` give the literal flags of the shape at `r + j`. -/
theorem SlotsAt.litOf (h : s.SlotsAt A r ds) {j : ℕ} (hj : j < ds.length) : s.litOf (r + j) = ds[j].2.2.1 := by
  rw [Shape.litOf, (h j hj).1]; rfl

/-- The slots placed at position `r` give the matrices of the shape at `r + j`. -/
theorem SlotsAt.mat (h : s.SlotsAt A r ds) {j : ℕ} (hj : j < ds.length) (hb : Boxed ds[j].1 ds[j].2.1 ds[j].2.2.2) :
    s.mat A (r + j) = ds[j].2.2.2 := by
  rw [Shape.mat, h.rows hj, h.cols hj, (h j hj).2, fbox_of_boxed hb]

end Shape

/-! ### The basis columns of an extension -/

local notation "ucol" => SymPlGH.Decision.Even.unitCol

/-- **A basis column slot**: the literal unit column `i` of length `k`. -/
def DSlot.basis (k i : ℕ) : DSlot := (k, 1, some (unitCol k i), ucol k i)

/-- The basis column slots of a reference of dimension `k`. -/
def basisSlots (k : ℕ) : List DSlot := (List.range k).map (DSlot.basis k)

/-- The indices of `k` basis columns appended to a shape with `n` slots. -/
def basIdx (n k : ℕ) : List ℕ := (List.range k).map (n + ·)

/-- Every basis slot is boxed at its listed dimensions. -/
theorem boxed_basisSlots (k : ℕ) : ∀ h ∈ basisSlots k, Boxed h.1 h.2.1 h.2.2.2 := by
  intro h hh
  simp only [basisSlots, List.mem_map] at hh
  obtain ⟨i, -, rfl⟩ := hh
  exact Shape.boxed_ucol k i

/-- Every basis slot has literal entries. -/
theorem litsAt_basisSlots (L : List ℝ) (k : ℕ) : ∀ h ∈ basisSlots k, h.LitsAt L := by
  intro h hh
  simp only [basisSlots, List.mem_map] at hh
  obtain ⟨i, -, rfl⟩ := hh
  intro lit hlit a ha b hb
  simp only [DSlot.basis, Option.some.injEq] at hlit ha hb
  subst hlit
  obtain rfl : b = 0 := by omega
  have e : Shape.lnum (unitCol k i) a 0 = if a = i then NumC.ofCP (CP.int 1) else NumC.ofCP (CP.int 0) := by
    simp [Shape.lnum, unitCol, List.getD_eq_getElem?_getD, ha]
  rw [e]
  split_ifs with hai
  · subst hai
    exact ⟨NumC.good_ofCP _ _, by simp [DSlot.basis, SymPlGH.Decision.Even.unitCol, ha]⟩
  · exact ⟨NumC.good_ofCP _ _, by simp [DSlot.basis, SymPlGH.Decision.Even.unitCol, hai]⟩

namespace Shape

variable (s : Shape) (A : ℕ → FM) (rest : List DSlot) (extra : List (List MTok × List MTok))

/-- The basis slots are stored at the end of the matrices of the extended shape. -/
theorem slotsAt_basis : (s.extend (basisSlots s.kdim ++ rest) extra).SlotsAt (s.extendA A (basisSlots s.kdim ++ rest))
    s.mats.length (basisSlots s.kdim) := by
  have h := slotsAt_extend s A [] (basisSlots s.kdim) rest extra
  simpa using h

/-- **Appended basis columns are the unit columns** (`RowsEnc.BasisOK`). -/
theorem basisOK_extend :
    RowsEnc.BasisOK (s := s.extend (basisSlots s.kdim ++ rest) extra) (A := s.extendA A (basisSlots s.kdim ++ rest))
      (basIdx s.mats.length s.kdim) := by
  refine basisOK_of_slots fun i hi => ?_
  have hi0 : i < s.kdim := hi
  have hi' : i < (basisSlots s.kdim).length := by simp [basisSlots]; exact hi
  have e : (basIdx s.mats.length s.kdim).getD i 0 = s.mats.length + i := by
    simp [basIdx, List.getD_eq_getElem?_getD, List.getElem?_range hi0]
  have hb := slotsAt_basis s A rest extra
  have eb : (basisSlots s.kdim)[i]'hi' = DSlot.basis s.kdim i := by simp [basisSlots]
  rw [e, hb.rows hi', hb.cols hi', (hb i hi').2, eb]
  exact ⟨rfl, rfl, rfl⟩

/-- **The basis check passes at an extension with appended basis columns.** -/
theorem basisOK_bool_extend {lay : RowsLayout} (hlay : lay.1.2.2.2.1 = basIdx s.mats.length s.kdim) :
    basisOK (s.extend (basisSlots s.kdim ++ rest) extra).fillUniv.view lay = true := by
  refine basisOK_of_lits (by rw [hlay]; simp [basIdx]; rfl) fun i hi => ?_
  have hi' : i < (basisSlots s.kdim).length := by simp [basisSlots]; exact hi
  have e : lay.1.2.2.2.1.getD i 0 = s.mats.length + i := by
    rw [hlay]; simp [basIdx, List.getD_eq_getElem?_getD, List.getElem?_range (show i < s.kdim from hi)]
  have hb := slotsAt_basis s (fun _ => 0) rest extra
  rw [e]
  show (s.extend (basisSlots s.kdim ++ rest) extra).litOf (s.mats.length + i) = _
  rw [hb.litOf hi']
  simp [basisSlots, DSlot.basis]
  rfl

end Shape

/-! ### The block identities at a completed skeleton -/

section Corner

open CategoryTheory MonoidalCategory SymPlGH.Decision.Spaces.Pair SymPlGH.Evaluation.Odd.Chains

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C}
  {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] {F : RefFrobenius K} {G : BimFunctor d F}
  {κ : Type} [Fintype κ] {R : κ → C} {D : Bool → C} {z : C} {hz : 𝟙 z = 0} {prm : PairInts}
  {bnd : SkelInts → ℕ} {hs : List DSlot} {Gs : List (Σ X Y : Word (Bool ⊕ κ), real (gl R D) X ⟶ real (gl R D) Y)}
  {s₀ : Shape} {A₀ : ℕ → FM}

/-- **The block identities hold at a completed extension of a skeleton** whose columns and decoding slot are
followed by their blocks (`colSlots`, `decSlots`) with the values of the blocks fixed by the skeleton
(`SkelFacts.blkList`), at literal basis columns `bas`. -/
theorem SkelFacts.idOK_blkReq_extend (hF : SkelFacts G R D hz prm bnd hs Gs s₀ A₀) (hk : 0 < F.k)
    {tl₀ : List DSlot} {extra₀ : List (List MTok × List MTok)} {bas : List ℕ}
    (hb₀ : RowsEnc.BasisOK (s := s₀.extend tl₀ extra₀) (A := s₀.extendA A₀ tl₀) bas)
    {tl : List DSlot} {extra : List (List MTok × List MTok)}
    (hb : RowsEnc.BasisOK (s := s₀.extend tl extra) (A := s₀.extendA A₀ tl) bas) {lay : RowsLayout}
    (hbas : lay.1.2.2.2.1 = bas)
    (hcol : ∀ y ∈ lay.2.1, ∃ v, (s₀.extend tl extra).SlotsAt (s₀.extendA A₀ tl) y.2.1
      (colSlots (s₀.csz (s₀.gl' (s₀.canonG y.2.2))) v (hF.blkList hk hb₀ y.2.2)))
    (hdec : ∃ m l, (s₀.extend tl extra).SlotsAt (s₀.extendA A₀ tl) lay.1.2.1
      (decSlots m (s₀.csz (s₀.gl' (s₀.canonG lay.2.2.1))) l (hF.blkList hk hb₀ lay.2.2.1))) :
    ∀ e ∈ blkReq (s₀.extend tl extra).fillUniv lay, (s₀.extend tl extra).fillUniv.IdOK (s₀.extendA A₀ tl) e := by
  subst hbas
  have hcodes : ∀ cs : List ℕ, (s₀.extend tl extra).fillUniv.csz ((s₀.extend tl extra).fillUniv.gl'
      ((s₀.extend tl extra).fillUniv.canonG cs)) = s₀.csz (s₀.gl' (s₀.canonG cs)) := fun cs => by
    rw [Shape.gl'_canonG_extend_fillUniv]; rfl
  obtain ⟨m, l, hl⟩ := hdec
  refine Shape.idOK_blkReq (fun y hy => ?_) (fun y hy p hp => ?_) ?_ (fun p hp => ?_)
  · obtain ⟨v, hv⟩ := hcol y hy
    have h0 : 0 < (colSlots (s₀.csz (s₀.gl' (s₀.canonG y.2.2))) v (hF.blkList hk hb₀ y.2.2)).length := by
      simp [colSlots]
    have hr := hv.rows h0
    have hc := hv.cols h0
    rw [Nat.add_zero] at hr hc
    exact ⟨hr.trans (hcodes y.2.2).symm, hc⟩
  · obtain ⟨v, hv⟩ := hcol y hy
    obtain ⟨q, j⟩ := p
    rw [Shape.encBlocks_extend_fillUniv] at hp
    obtain ⟨hj, hqj⟩ := List.getElem?_eq_some_iff.1 (List.mem_zipIdx_iff_getElem?.1 hp)
    dsimp only at hj hqj
    subst hqj
    have hq : (encBlocks s₀ (lay.1.2.2.2.1) y.2.2)[j] ∈ encBlocks s₀ (lay.1.2.2.2.1) y.2.2 := List.getElem_mem hj
    have h0 : 0 < (colSlots (s₀.csz (s₀.gl' (s₀.canonG y.2.2))) v (hF.blkList hk hb₀ y.2.2)).length := by
      simp [colSlots]
    have h1 : j + 1 < (colSlots (s₀.csz (s₀.gl' (s₀.canonG y.2.2))) v (hF.blkList hk hb₀ y.2.2)).length := by
      simp [colSlots, SkelFacts.blkList, hj]
    have e1 : y.2.1 + 1 + j = y.2.1 + (j + 1) := by omega
    have hcs : (colSlots (s₀.csz (s₀.gl' (s₀.canonG y.2.2))) v (hF.blkList hk hb₀ y.2.2))[j + 1] =
        (s₀.csz (blkNl s₀ (encBlocks s₀ (lay.1.2.2.2.1) y.2.2)[j].1 (encBlocks s₀ (lay.1.2.2.2.1) y.2.2)[j].2.1), 1,
          none, fmul (s₀.csz (blkNl s₀ (encBlocks s₀ (lay.1.2.2.2.1) y.2.2)[j].1
            (encBlocks s₀ (lay.1.2.2.2.1) y.2.2)[j].2.1)) (s₀.csz (s₀.gl' (s₀.canonG y.2.2))) 1
            (hF.blkVal hk hb₀ y.2.2 (encBlocks s₀ (lay.1.2.2.2.1) y.2.2)[j])
            (fbox (s₀.csz (s₀.gl' (s₀.canonG y.2.2))) 1 v)) := by
      simp [colSlots, SkelFacts.blkList]
    have hr0 := hv.rows h0
    have hc0 := hv.cols h0
    have hm0 := hv.mat h0 (boxed_colSlots _ (List.getElem_mem h0))
    rw [Nat.add_zero] at hr0 hc0 hm0
    have hr1 := hv.rows h1
    have hc1 := hv.cols h1
    have hm1 := hv.mat h1 (boxed_colSlots _ (List.getElem_mem h1))
    rw [hcs] at hr1 hc1 hm1
    rw [← e1] at hr1 hc1 hm1
    refine Shape.idOK_colBlock (hF.ev_blkVal hk hb₀ y.2.2 hq hb) hr0 hr1 (hc1.trans hc0.symm) ?_
    show (s₀.extend tl extra).mat (s₀.extendA A₀ tl) (y.2.1 + 1 + j) = fmul _ _
      ((s₀.extend tl extra).cols y.2.1) _ ((s₀.extend tl extra).mat (s₀.extendA A₀ tl) y.2.1)
    rw [hm1, hc0, hm0]
    rfl
  · have h0 : 0 < (decSlots m (s₀.csz (s₀.gl' (s₀.canonG lay.2.2.1))) l (hF.blkList hk hb₀ lay.2.2.1)).length := by
      simp [decSlots]
    have hc := hl.cols h0
    rw [Nat.add_zero] at hc
    exact hc.trans (hcodes lay.2.2.1).symm
  · obtain ⟨q, j⟩ := p
    rw [Shape.encBlocks_extend_fillUniv] at hp
    obtain ⟨hj, hqj⟩ := List.getElem?_eq_some_iff.1 (List.mem_zipIdx_iff_getElem?.1 hp)
    dsimp only at hj hqj
    subst hqj
    have hq : (encBlocks s₀ (lay.1.2.2.2.1) lay.2.2.1)[j] ∈ encBlocks s₀ (lay.1.2.2.2.1) lay.2.2.1 :=
      List.getElem_mem hj
    have h0 : 0 < (decSlots m (s₀.csz (s₀.gl' (s₀.canonG lay.2.2.1))) l (hF.blkList hk hb₀ lay.2.2.1)).length := by
      simp [decSlots]
    have h1 : j + 1 < (decSlots m (s₀.csz (s₀.gl' (s₀.canonG lay.2.2.1))) l (hF.blkList hk hb₀ lay.2.2.1)).length := by
      simp [decSlots, SkelFacts.blkList, hj]
    have e1 : lay.1.2.1 + 1 + j = lay.1.2.1 + (j + 1) := by omega
    have hds : (decSlots m (s₀.csz (s₀.gl' (s₀.canonG lay.2.2.1))) l (hF.blkList hk hb₀ lay.2.2.1))[j + 1] =
        (m, s₀.csz (blkNl s₀ (encBlocks s₀ (lay.1.2.2.2.1) lay.2.2.1)[j].1
          (encBlocks s₀ (lay.1.2.2.2.1) lay.2.2.1)[j].2.1), none,
          fmul m (s₀.csz (s₀.gl' (s₀.canonG lay.2.2.1))) (s₀.csz (blkNl s₀
            (encBlocks s₀ (lay.1.2.2.2.1) lay.2.2.1)[j].1 (encBlocks s₀ (lay.1.2.2.2.1) lay.2.2.1)[j].2.1))
            (fbox m (s₀.csz (s₀.gl' (s₀.canonG lay.2.2.1))) l)
            (fadj (s₀.csz (blkNl s₀ (encBlocks s₀ (lay.1.2.2.2.1) lay.2.2.1)[j].1
              (encBlocks s₀ (lay.1.2.2.2.1) lay.2.2.1)[j].2.1)) (s₀.csz (s₀.gl' (s₀.canonG lay.2.2.1)))
              (hF.blkVal hk hb₀ lay.2.2.1 (encBlocks s₀ (lay.1.2.2.2.1) lay.2.2.1)[j]))) := by
      simp [decSlots, SkelFacts.blkList]
    have hr0 := hl.rows h0
    have hc0 := hl.cols h0
    have hm0 := hl.mat h0 (boxed_decSlots _ (List.getElem_mem h0))
    rw [Nat.add_zero] at hr0 hc0 hm0
    have hr1 := hl.rows h1
    have hc1 := hl.cols h1
    have hm1 := hl.mat h1 (boxed_decSlots _ (List.getElem_mem h1))
    rw [hds] at hr1 hc1 hm1
    rw [← e1] at hr1 hc1 hm1
    refine Shape.idOK_decBlock (hF.ev_blkVal hk hb₀ lay.2.2.1 hq hb) hc0 (hr1.trans hr0.symm) hc1 ?_
    show (s₀.extend tl extra).mat (s₀.extendA A₀ tl) (lay.1.2.1 + 1 + j) = fmul
      ((s₀.extend tl extra).rows lay.1.2.1) _ _ ((s₀.extend tl extra).mat (s₀.extendA A₀ tl) lay.1.2.1) _
    rw [hm1, hr0, hm0]
    rfl

/-! ### The unit identities at a completed skeleton -/

/-- **The slot `η̂`**: the `k × 1` column of the numbers `t i`. -/
def etaSlot (k : ℕ) (t : ℕ → ℂ) : DSlot := (k, 1, none, fun i j => if i < k ∧ j = 0 then t i else 0)

/-- The slot `etaSlot k t` is boxed at its listed dimensions. -/
theorem boxed_etaSlot (k : ℕ) (t : ℕ → ℂ) : Boxed (etaSlot k t).1 (etaSlot k t).2.1 (etaSlot k t).2.2.2 :=
  fun i j h => by
    simp only [etaSlot] at h ⊢
    split_ifs with h'
    · exact absurd ⟨h'.1, by omega⟩ h
    · rfl

/-- **The traces of the left regular matrices are those of the skeleton** at every completed extension. -/
theorem SkelFacts.trL_extend (hF : SkelFacts G R D hz prm bnd hs Gs s₀ A₀) (tl : List DSlot)
    (extra : List (List MTok × List MTok)) (i : ℕ) :
    (s₀.extend tl extra).fillUniv.trL (s₀.extendA A₀ tl) i = s₀.trL A₀ i := by
  unfold Shape.trL
  by_cases hi : i < s₀.kdim
  · have hi' : i < (s₀.extend tl extra).fillUniv.kdim := hi
    simp only [hi, hi', ↓reduceDIte]
    have hlt := (hF.actL 0 (Nat.zero_le _) i (by rw [← hF.kdim]; exact hi)).1
    show Matrix.trace (fmat s₀.kdim ((s₀.extend tl extra).mat (s₀.extendA A₀ tl) (s₀.actLIdx 0 i))) =
      Matrix.trace (fmat s₀.kdim (s₀.mat A₀ (s₀.actLIdx 0 i)))
    rw [Shape.mat_extend_lt s₀ tl extra A₀ hlt]
  · have hi' : ¬ i < (s₀.extend tl extra).fillUniv.kdim := hi
    simp only [hi, hi', ↓reduceDIte]

/-- **The unit identities hold at a completed extension of a skeleton** with the basis columns, the slot `η̂` of
the traces of the left regular matrices of the skeleton, and encoding slots with the rows of their letters. -/
theorem SkelFacts.idOK_unitReq_extend (hF : SkelFacts G R D hz prm bnd hs Gs s₀ A₀) (hk : 0 < F.k)
    {tl : List DSlot} {extra : List (List MTok × List MTok)} {lay : RowsLayout}
    (hb : RowsEnc.BasisOK (s := s₀.extend tl extra) (A := s₀.extendA A₀ tl) lay.1.2.2.2.1)
    (heta : (s₀.extend tl extra).SlotsAt (s₀.extendA A₀ tl) lay.1.1 [etaSlot s₀.kdim (s₀.trL A₀)])
    (hj : ∀ c ∈ lay.1.2.2.2.2.map (·.1), c ≠ 0 ∧ c ≤ s₀.dims.length ∧
      (s₀.extend tl extra).rows (jOf lay.1.2.2.2.2 c) = s₀.cdim c) :
    ∀ e ∈ unitReq (s₀.extend tl extra).fillUniv.view lay, (s₀.extend tl extra).fillUniv.IdOK (s₀.extendA A₀ tl) e := by
  have h0 : 0 < [etaSlot s₀.kdim (s₀.trL A₀)].length := by simp
  have hr := heta.rows h0
  have hc := heta.cols h0
  have hm := heta.mat h0 (boxed_etaSlot _ _)
  rw [Nat.add_zero] at hr hc hm
  refine Shape.idOK_unitReq (by rw [← hF.kdim] at hk; exact hk) (hF.real_shape tl extra).actionChecks hb
    ⟨hr, hc, fun i hi => ?_⟩ fun c hc' => ?_
  · show (s₀.extend tl extra).mat (s₀.extendA A₀ tl) lay.1.1 i 0 = _
    rw [hm, hF.trL_extend tl extra i]
    simp [etaSlot, show i < s₀.kdim from hi]
  · rcases List.mem_cons.1 hc' with rfl | hc'
    · exact ⟨Nat.zero_le _, hF.actSz_extend tl extra (Nat.zero_le _), rfl⟩
    · obtain ⟨hne, hle, hrow⟩ := hj c hc'
      refine ⟨hle, hF.actSz_extend tl extra hle, ?_⟩
      simp only [cdimV, hne, ↓reduceIte]
      exact hrow

end Corner

end SymPlGH.Decision.Compile.Bal
