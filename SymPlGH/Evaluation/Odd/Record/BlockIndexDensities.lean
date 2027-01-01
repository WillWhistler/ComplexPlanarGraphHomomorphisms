module

public import SymPlGH.Evaluation.Odd.Record.ParityCapStep
public import SymPlGH.Evaluation.Odd.Record.HullIndexCoords
public import SymPlGH.Evaluation.Odd.Record.HullCapGroups
public import SymPlGH.Evaluation.Odd.Record.StructuralMembers

/-!
# The block densities at block lists given by indices

Theorem 15.20 and Lemma 15.24.

The density statement of a tree state (`DensityAtBlocks`) and of a cap system (`CapDensityAtBlocks`) at an arbitrary
block list: the blocks fit the pieces, and the compressed density is a nonnegative multiple of the action of an actual
neutral state whose fibre image, when the multiple is nonzero, is the graded density of the product of the block
spinors. The statements with the parity keys are these statements at the keyed block lists (`densityAtP_eq`,
`capDensityAtP_eq`). A block index of every vertex as a function of the whole labelled input (`TreeIndexFn`,
`CapIndexFn`) gives the block lists `blocksIdx`, `capBlocksIdx` (the positions of the vertices, the indices of the
function), and the density statements at every tree state without grows (`FlatTreeDensitiesIdx`) and every cap system
(`CapSystemDensitiesIdx`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Evaluation.Odd.Overlap (siteAdj sgn)
open RecordDatum Bend HullProduct

namespace VerShared

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} (V : VerShared R laws)

/-! ## Block indices on the shared data -/

/-- **The block indices of the vertices of every tree state**, read on every word of pieces at every labelling: the
vertex `n` of `t` with the labels `ℓ` on `U` has the block `J U t ℓ n`. -/
abbrev TreeIndexFn :=
  List (Fin V.pieces) → ∀ {w : List (Fin R.letters)} (t : Expr R.signature [] w),
    Expr.Labels R.Perms R.readerCount t → ℕ → Fin V.blockCount

/-- **The block list of a tree state at block indices**: for every vertex its index and its positions. -/
abbrev blocksIdx (J : V.TreeIndexFn) (U : List (Fin V.pieces)) {w : List (Fin R.letters)} (t : Expr R.signature [] w)
    (ℓ : Expr.Labels R.Perms R.readerCount t) : List (Fin V.blockCount × List ℕ) :=
  treeBlockListP R.slotAct (fun n _ => J U t ℓ n) t ℓ

/-- **The block indices of the caps of every cap system**, read on every word of pieces at every labelling: the cap
`n` of `c` with the labels `ℓ` on `U` has the block `J U c ℓ n`. -/
abbrev CapIndexFn :=
  List (Fin V.pieces) → ∀ {w : List (Fin R.letters)} (c : Expr R.signature w []),
    Expr.Labels R.Perms R.readerCount c → ℕ → Fin V.blockCount

/-- **The block list of a cap system at block indices**: for every cap its index and its two positions. -/
abbrev capBlocksIdx (J : V.CapIndexFn) (U : List (Fin V.pieces)) {w : List (Fin R.letters)}
    (c : Expr R.signature w []) (ℓ : Expr.Labels R.Perms R.readerCount c) : List (Fin V.blockCount × List ℕ) :=
  capBlockListTwP (fun n _ => J U c ℓ n) c ℓ

end VerShared

namespace VerificationData

open VerShared (TreeIndexFn CapIndexFn blocksIdx capBlocksIdx)

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} (V : VerificationData R laws)

/-- The positions of the vertex `n` of a tree state (empty past the last vertex). -/
def vertexPositions {w : List (Fin R.letters)} (t : Expr R.signature [] w) (ℓ : Expr.Labels R.Perms R.readerCount t)
    (n : ℕ) : List ℕ :=
  (((treeVertices R.slotAct t ℓ)[n]?).map TreeVertex.positions).getD []

/-- **The index read from a row of test codes**: the first code `2`, otherwise the first code `1`, otherwise `b₀`. -/
def rowIdx {N : ℕ} (b₀ : Fin N) (row : List ℕ) : Fin N :=
  if h : row.idxOf 2 < N then ⟨row.idxOf 2, h⟩ else if h' : row.idxOf 1 < N then ⟨row.idxOf 1, h'⟩ else b₀

/-- The `i`-th entry of the list of codes is the code of `i`. -/
theorem getElem_finRange_map {N : ℕ} (code : Fin N → ℕ) (i : ℕ) (h : i < ((List.finRange N).map code).length) :
    ((List.finRange N).map code)[i] = code ⟨i, by simpa using h⟩ := by
  simp

/-- The row index picks a block of code `2` when one exists. -/
theorem rowIdx_two {N : ℕ} (b₀ : Fin N) (code : Fin N → ℕ) (h : ∃ b, code b = 2) :
    code (rowIdx b₀ ((List.finRange N).map code)) = 2 := by
  obtain ⟨b, hb⟩ := h
  have hmem : 2 ∈ (List.finRange N).map code := List.mem_map.mpr ⟨b, List.mem_finRange b, hb⟩
  have hlt : ((List.finRange N).map code).idxOf 2 < N := by
    simpa using List.idxOf_lt_length_iff.mpr hmem
  have hget := List.getElem_idxOf (List.idxOf_lt_length_iff.mpr hmem)
  rw [getElem_finRange_map] at hget
  unfold rowIdx
  split_ifs
  exact hget

/-- The row index picks a block of positive code when one exists and all codes are at most `2`. -/
theorem rowIdx_pos {N : ℕ} (b₀ : Fin N) (code : Fin N → ℕ) (hle : ∀ b, code b ≤ 2) (h : ∃ b, 1 ≤ code b) :
    1 ≤ code (rowIdx b₀ ((List.finRange N).map code)) := by
  unfold rowIdx
  split_ifs with h2 h1
  · have hmem : 2 ∈ (List.finRange N).map code := List.idxOf_lt_length_iff.mp (by simpa using h2)
    have hget := List.getElem_idxOf (List.idxOf_lt_length_iff.mpr hmem)
    rw [getElem_finRange_map] at hget
    rw [hget]
    omega
  · have hmem : 1 ∈ (List.finRange N).map code := List.idxOf_lt_length_iff.mp (by simpa using h1)
    have hget := List.getElem_idxOf (List.idxOf_lt_length_iff.mpr hmem)
    rw [getElem_finRange_map] at hget
    rw [hget]
  · exfalso
    obtain ⟨b, hb⟩ := h
    have h2' : 2 ∉ (List.finRange N).map code := fun hm => h2 (by simpa using List.idxOf_lt_length_iff.mpr hm)
    have h1' : 1 ∉ (List.finRange N).map code := fun hm => h1 (by simpa using List.idxOf_lt_length_iff.mpr hm)
    have hb2 := hle b
    rcases Nat.lt_or_ge (code b) 2 with hlt | hge
    · exact h1' (List.mem_map.mpr ⟨b, List.mem_finRange b, by omega⟩)
    · exact h2' (List.mem_map.mpr ⟨b, List.mem_finRange b, by omega⟩)

/-- A spinor of squared norm one has a nonzero coordinate. -/
theorem exists_ne_zero_of_nsq_eq_one {p : ℕ} {spin : Fin p → ℕ} {U : List (Fin p)} {F : List ℕ → ℂ}
    (h : nsq spin U F = 1) : ∃ s : WordIdx spin U, F (wordIdxNats s) ≠ 0 := by
  by_contra hne
  have hz : ∀ s : WordIdx spin U, F (wordIdxNats s) = 0 := fun s => by
    by_contra h
    exact hne ⟨s, h⟩
  have : nsq spin U F = 0 := by
    unfold nsq
    exact Finset.sum_eq_zero fun s _ => by rw [hz s, mul_zero]
  rw [this] at h
  exact zero_ne_one h

/-- The positions of the cap `n` of a cap system (empty past the last cap). -/
def capPositions {w : List (Fin R.letters)} (c : Expr R.signature w []) (ℓ : Expr.Labels R.Perms R.readerCount c)
    (n : ℕ) : List ℕ :=
  (((capVerticesTw c ℓ (List.range w.length) (List.replicate w.length 1))[n]?).map
    fun x => x.1.positions).getD []

end VerificationData

namespace VerShared

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} (V : VerShared R laws)
  {proj : R.LetterProjections V.base} {pass : R.Passages V.base}

open VerificationData (vertexPositions rowIdx rowIdx_two rowIdx_pos getElem_finRange_map exists_ne_zero_of_nsq_eq_one
  capPositions)

/-! ## The marginals of a group on the shared data -/

variable (proj pass) in
/-- **The pairing of a vector with the marginal of a spinor at some positions** (Theorem 15.20): the pairing of the
density of `T` on the letters at `pos` with the marginal at `pos` of the
density of `F`. -/
def margPair (U : List (Fin V.pieces)) (pos : List ℕ) (T F : List ℕ → ℂ) : ℂ :=
  (siteAdj (starRingEnd ℂ) (spinorDensity (spin := V.spin) (parity := V.parity)
      (maskW (V.gensWith proj pass) U (maskOf U.length pos)) fun w => T (wordIdxNats w)) *
    ((VDiag.maskD (V.gensWith proj pass) U (maskOf U.length pos)).omega *
      spinorDensity (spin := V.spin) (parity := V.parity) U fun s => F (wordIdxNats s))) () ()

variable (proj pass) in
/-- **A stored block reading the marginal of a spinor at some positions**: it fits the pieces at the positions, its
vector is a unit vector, and its pairing with the marginal of the density of `F` at the positions is the squared norm
of `F`. -/
def IsMarginalBlock (U : List (Fin V.pieces)) (pos : List ℕ) (F : List ℕ → ℂ) (b : Fin V.blockCount) : Prop :=
  pos.map (fun q => U[q]?) = (V.blockSites b).map some ∧ nsq V.spin (V.blockSites b) (V.blockCoeff b) = 1 ∧
    V.margPair proj pass U pos (V.blockCoeff b) F = nsq V.spin U F

/-- A spinor of every tree state read on every word of pieces at every labelling. -/
abbrev TreeSpinorFn :=
  List (Fin V.pieces) → ∀ {w : List (Fin R.letters)} (t : Expr R.signature [] w),
    Expr.Labels R.Perms R.readerCount t → List ℕ → ℂ

variable (proj pass) in
open Classical in
/-- **The test code of a stored block at some positions**: `2` when it reads the marginal of `F` there, `1` when it
only fits the pieces there, `0` otherwise. -/
def margCode (U : List (Fin V.pieces)) (pos : List ℕ) (F : List ℕ → ℂ) (b : Fin V.blockCount) : ℕ :=
  if V.IsMarginalBlock proj pass U pos F b then 2 else if pos.map (fun q => U[q]?) = (V.blockSites b).map some then 1
      else 0

/-- The marginal code is at most `2`. -/
theorem margCode_le (U : List (Fin V.pieces)) (pos : List ℕ) (F : List ℕ → ℂ) (b : Fin V.blockCount) :
    V.margCode proj pass U pos F b ≤ 2 := by
  unfold margCode
  split_ifs <;> omega

/-- Marginal code `2` means the block is marginal. -/
theorem isMarginal_of_margCode {U : List (Fin V.pieces)} {pos : List ℕ} {F : List ℕ → ℂ} {b : Fin V.blockCount}
    (h : V.margCode proj pass U pos F b = 2) : V.IsMarginalBlock proj pass U pos F b := by
  unfold margCode at h
  split_ifs at h with h1 <;> first | exact h1 | omega

/-- Positive marginal code means the block fits the positions. -/
theorem fit_of_margCode {U : List (Fin V.pieces)} {pos : List ℕ} {F : List ℕ → ℂ} {b : Fin V.blockCount}
    (h : 1 ≤ V.margCode proj pass U pos F b) : pos.map (fun q => U[q]?) = (V.blockSites b).map some := by
  unfold margCode at h
  split_ifs at h with h1 h2
  · exact h1.1
  · exact h2
  · omega

/-- A marginal block has code `2`. -/
theorem margCode_two {U : List (Fin V.pieces)} {pos : List ℕ} {F : List ℕ → ℂ} {b : Fin V.blockCount}
    (h : V.IsMarginalBlock proj pass U pos F b) : V.margCode proj pass U pos F b = 2 := by
  unfold margCode
  split_ifs
  rfl

/-- A block fitting the positions has positive code. -/
theorem one_le_margCode {U : List (Fin V.pieces)} {pos : List ℕ} {F : List ℕ → ℂ} {b : Fin V.blockCount}
    (h : pos.map (fun q => U[q]?) = (V.blockSites b).map some) : 1 ≤ V.margCode proj pass U pos F b := by
  unfold margCode
  split_ifs <;> omega

variable (proj pass) in
/-- **The index of the marginal of every group** (Section 15): at the vertex `n` of a tree state, the
first stored block reading the marginal of the spinor `Fsp U t ℓ` at the positions of the vertex, if one exists;
otherwise the first stored block fitting the pieces at those positions, if one exists; otherwise `b₀`. -/
def marginalIdx (b₀ : Fin V.blockCount) (Fsp : V.TreeSpinorFn) : V.TreeIndexFn := fun U _ t ℓ n =>
  rowIdx b₀ ((List.finRange V.blockCount).map (V.margCode proj pass U (vertexPositions t ℓ n) (Fsp U t ℓ)))

/-- The marginal index of a tree is a marginal block. -/
theorem marginalIdx_isMarginal (b₀ : Fin V.blockCount) (Fsp : V.TreeSpinorFn) (U : List (Fin V.pieces))
    {w : List (Fin R.letters)} (t : Expr R.signature [] w) (ℓ : Expr.Labels R.Perms R.readerCount t) (n : ℕ)
    (h : ∃ b, V.IsMarginalBlock proj pass U (vertexPositions t ℓ n) (Fsp U t ℓ) b) :
    V.IsMarginalBlock proj pass U (vertexPositions t ℓ n) (Fsp U t ℓ) (V.marginalIdx proj pass b₀ Fsp U t ℓ n) := by
  obtain ⟨b, hb⟩ := h
  exact V.isMarginal_of_margCode (rowIdx_two b₀ _ ⟨b, V.margCode_two hb⟩)

/-- The marginal index of a tree fits the positions. -/
theorem marginalIdx_fit (b₀ : Fin V.blockCount) (Fsp : V.TreeSpinorFn) (U : List (Fin V.pieces))
    {w : List (Fin R.letters)} (t : Expr R.signature [] w) (ℓ : Expr.Labels R.Perms R.readerCount t) (n : ℕ)
    (h : ∃ b, (vertexPositions t ℓ n).map (fun q => U[q]?) = (V.blockSites b).map some) :
    (vertexPositions t ℓ n).map (fun q => U[q]?) = (V.blockSites (V.marginalIdx proj pass b₀ Fsp U t ℓ n)).map some :=
        by
  obtain ⟨b, hb⟩ := h
  exact V.fit_of_margCode (rowIdx_pos b₀ _ (V.margCode_le _ _ _) ⟨b, V.one_le_margCode hb⟩)

variable (proj pass) in
/-- The letters at positions fitting a word of pieces are that word. -/
theorem lettersAt_eq_of_fit (U : List (Fin V.pieces)) :
    ∀ (pos : List ℕ) (bs : List (Fin V.pieces)), pos.map (fun q => U[q]?) = bs.map some →
      lettersAt (G := V.gensWith proj pass) U pos = bs
  | [], [], _ => rfl
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h
  | q :: pos, b :: bs, h => by
    simp only [List.map_cons, List.cons.injEq] at h
    simp only [lettersAt, List.filterMap_cons, h.1]
    exact congrArg (b :: ·) (lettersAt_eq_of_fit U pos bs h.2)

/-- **A stored block reading a marginal of a block form is homogeneous at the positions** (Section 15): it is a nonzero
multiple of the homogeneous block of the group (`propBlock_of_marginal`). -/
theorem homogAt_of_marginal (U : List (Fin V.pieces)) {ps : List (List ℕ)} (hB : Built U.length ps)
    {F : List ℕ → ℂ} (hBF : BlockForm V.spin V.parity U ps F) (hn1 : nsq V.spin U F = 1) {pos : List ℕ}
    (hpos : pos ∈ ps) {b : Fin V.blockCount} (hb : V.IsMarginalBlock proj pass U pos F b) :
    HomogAt V.spin V.parity U pos (V.blockCoeff b) := by
  obtain ⟨c, bl, hbl, hhom, hF⟩ := hBF
  obtain ⟨B, hBm, rfl⟩ : ∃ B ∈ bl, B.2 = pos := by
    rw [← hbl] at hpos
    exact List.mem_map.mp hpos
  obtain ⟨bl₁, bl₂, rfl⟩ := List.append_of_mem hBm
  obtain ⟨s₀, hs₀⟩ := exists_ne_zero_of_nsq_eq_one hn1
  have hmask : maskW (V.gensWith proj pass) U (maskOf U.length B.2) = V.blockSites b :=
    (maskW_maskOf (V.gensWith proj pass) U _ (hB.sorted _ hpos) (hB.lt _ hpos)).trans
      (V.lettersAt_eq_of_fit proj pass U _ _ hb.1)
  obtain ⟨κ, hκ⟩ := propBlock_of_marginal (G := V.gensWith proj pass) V.spin_pos hB U rfl bl₁ bl₂ B hbl hhom c F
    hF (by rw [hn1]; exact one_ne_zero) (V.blockCoeff b, B.2) rfl (by rw [hmask]; exact hb.2.1) hb.2.2
  have hBmem : B ∈ bl₁ ++ B :: bl₂ := List.mem_append_right _ (List.mem_cons_self ..)
  have hB0 : B.1 (B.2.map fun q => (wordIdxNats s₀).getD q 0) ≠ 0 := by
    refine VerificationData.blkProd_factor_ne_zero (wordProfile V.parity U) (bl₁ ++ B :: bl₂) (wordIdxNats s₀)
      (fun h0 => hs₀ ?_) B hBmem
    rw [hF s₀, h0, mul_zero]
  have hκ0 : κ ≠ 0 := fun h0 => hB0 (by rw [hκ s₀, h0, zero_mul])
  obtain ⟨e, he⟩ := hhom B hBmem
  exact ⟨e, fun s hs => he s (by rw [hκ s]; exact mul_ne_zero hκ0 hs)⟩

/-- **A spinor of squared norm one in block form on a built family is read through the stored blocks of its marginals**
(Section 15): if every block of the list `tl` on the positions of the family is the vector of a stored block
reading the marginal of `F` at its positions, the density of `F` is the density of the graded product of `tl`. -/
theorem density_eq_storedBlocks (U : List (Fin V.pieces)) {ps : List (List ℕ)} (hB : Built U.length ps)
    (bl : List ((List ℕ → ℂ) × List ℕ)) (hbl : bl.map Prod.snd = ps)
    (hhom : ∀ B ∈ bl, HomogAt V.spin V.parity U B.2 B.1) (κ₀ : ℂ) (F : List ℕ → ℂ)
    (hF : ∀ s : WordIdx V.spin U, F (wordIdxNats s) = κ₀ * blkProd (wordProfile V.parity U) bl (wordIdxNats s))
    (hn1 : nsq V.spin U F = 1) (tl : List ((List ℕ → ℂ) × List ℕ)) (hsnd : tl.map Prod.snd = ps)
    (hmarg : ∀ T ∈ tl, ∃ b, T.1 = V.blockCoeff b ∧ V.IsMarginalBlock proj pass U T.2 F b) :
    spinorDensity (spin := V.spin) (parity := V.parity) U (fun s => F (wordIdxNats s)) =
      spinorDensity (spin := V.spin) (parity := V.parity) U
        (fun s => blkProd (wordProfile V.parity U) tl (wordIdxNats s)) := by
  obtain ⟨s₀, hs₀⟩ := exists_ne_zero_of_nsq_eq_one hn1
  have hsorted : ∀ pos ∈ ps, pos.Pairwise (· < ·) ∧ ∀ q ∈ pos, q < U.length := fun pos hm =>
    ⟨hB.sorted pos hm, hB.lt pos hm⟩
  have hTps : ∀ T ∈ tl, T.2 ∈ ps := fun T hT => by rw [← hsnd]; exact List.mem_map_of_mem hT
  have hletters : ∀ T ∈ tl, ∀ b, V.IsMarginalBlock proj pass U T.2 F b →
      lettersAt (G := V.gensWith proj pass) U T.2 = V.blockSites b := fun T _ b hb =>
    V.lettersAt_eq_of_fit proj pass U _ _ hb.1
  have hlen : tl.length = bl.length := by
    rw [← List.length_map (f := Prod.snd), hsnd, ← hbl, List.length_map]
  have htl : List.Forall₂ (fun B T => B.2 = T.2 ∧
      nsq V.spin (maskW (V.gensWith proj pass) U (maskOf U.length B.2)) T.1 = 1 ∧
      (siteAdj (starRingEnd ℂ) (spinorDensity (spin := V.spin) (parity := V.parity)
          (maskW (V.gensWith proj pass) U (maskOf U.length B.2)) fun w => T.1 (wordIdxNats w)) *
        ((VDiag.maskD (V.gensWith proj pass) U (maskOf U.length B.2)).omega *
          spinorDensity (spin := V.spin) (parity := V.parity) U fun s => F (wordIdxNats s))) () () =
      nsq V.spin U F) bl tl := by
    refine List.forall₂_iff_get.mpr ⟨hlen.symm, fun n h1 h2 => ?_⟩
    have hsnd2 : (bl.get ⟨n, h1⟩).2 = (tl.get ⟨n, h2⟩).2 := by
      have e1 := congrArg (fun l => l[n]?) hbl
      have e2 := congrArg (fun l => l[n]?) hsnd
      simp only [List.getElem?_map, List.getElem?_eq_getElem h1, List.getElem?_eq_getElem h2,
        Option.map_some] at e1 e2
      exact Option.some.inj (e1.trans e2.symm)
    have hTm : tl.get ⟨n, h2⟩ ∈ tl := List.get_mem _ _
    obtain ⟨b, hb1, hb⟩ := hmarg _ hTm
    refine ⟨hsnd2, ?_, ?_⟩
    · rw [hsnd2, maskW_maskOf (V.gensWith proj pass) U _ (hsorted _ (hTps _ hTm)).1 (hsorted _ (hTps _ hTm)).2,
        hletters _ hTm b hb, hb1]
      exact hb.2.1
    · rw [hsnd2, hb1]
      exact hb.2.2
  obtain ⟨κ, hκ⟩ := exists_mul_tableProduct (G := V.gensWith proj pass) V.spin_pos hB U rfl F s₀ hs₀ κ₀ bl hbl
    hhom hF tl htl
  have hunit : ∀ T ∈ tl, nsq V.spin (lettersAt (G := V.gensWith proj pass) U T.2) T.1 = 1 := fun T hT => by
    obtain ⟨b, hb1, hb⟩ := hmarg T hT
    rw [hletters T hT b hb, hb1]
    exact hb.2.1
  have hhomtl : ∀ T ∈ tl, HomogAt V.spin V.parity U T.2 T.1 := fun T hT => by
    obtain ⟨b, hb1, hb⟩ := hmarg T hT
    rw [hb1]
    exact V.homogAt_of_marginal U hB ⟨κ₀, bl, hbl, hhom, hF⟩ hn1 (hTps T hT) hb
  have hnsq := nsq_blkProd_of_unit (G := V.gensWith proj pass) V.spin_pos hB U rfl tl hsnd hhomtl hunit
  have hκκ : κ * star κ = 1 := by
    have e : nsq V.spin U F = nsq V.spin U (fun L => κ * blkProd (wordProfile V.parity U) tl L) := by
      unfold nsq
      exact Finset.sum_congr rfl fun s _ => by rw [hκ s]
    rw [nsq_mul, hnsq, mul_one, hn1] at e
    exact e.symm
  have hfun : (fun s : WordIdx V.spin U => F (wordIdxNats s)) =
      fun s => κ * blkProd (wordProfile V.parity U) tl (wordIdxNats s) := funext hκ
  rw [hfun, spinorDensity_smul, ← Complex.star_def, hκκ, one_smul]

/-- A spinor of every cap system read on every word of pieces at every labelling. -/
abbrev CapSpinorFn :=
  List (Fin V.pieces) → ∀ {w : List (Fin R.letters)} (c : Expr R.signature w []),
    Expr.Labels R.Perms R.readerCount c → List ℕ → ℂ

end VerShared

namespace VerificationData

open VerShared (TreeIndexFn CapIndexFn blocksIdx capBlocksIdx)

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} (V : VerificationData R laws)

open VerShared (TreeIndexFn CapIndexFn blocksIdx capBlocksIdx)

/-! ## The marginals at the projections and passages of the letters -/

/-- `VerShared.margPair` at the projections and passages of the letters. -/
abbrev margPair := V.toShared.margPair V.proj V.pass

/-- `VerShared.IsMarginalBlock` at the projections and passages of the letters. -/
abbrev IsMarginalBlock := V.toShared.IsMarginalBlock V.proj V.pass

/-- `VerShared.margCode` at the projections and passages of the letters. -/
abbrev margCode := V.toShared.margCode V.proj V.pass

/-- `VerShared.marginalIdx` at the projections and passages of the letters. -/
abbrev marginalIdx := V.toShared.marginalIdx V.proj V.pass

/-- `VerShared.TreeSpinorFn` on the shared data. -/
abbrev TreeSpinorFn := V.toShared.TreeSpinorFn

/-- `VerShared.CapSpinorFn` on the shared data. -/
abbrev CapSpinorFn := V.toShared.CapSpinorFn

/-- The marginal code is at most `2`. -/
theorem margCode_le (U : List (Fin V.pieces)) (pos : List ℕ) (F : List ℕ → ℂ) (b : Fin V.blockCount) :
    V.margCode U pos F b ≤ 2 :=
  V.toShared.margCode_le U pos F b

/-- Marginal code `2` means the block is marginal. -/
theorem isMarginal_of_margCode {U : List (Fin V.pieces)} {pos : List ℕ} {F : List ℕ → ℂ} {b : Fin V.blockCount}
    (h : V.margCode U pos F b = 2) : V.IsMarginalBlock U pos F b :=
  V.toShared.isMarginal_of_margCode h

/-- Positive marginal code means the block fits the positions. -/
theorem fit_of_margCode {U : List (Fin V.pieces)} {pos : List ℕ} {F : List ℕ → ℂ} {b : Fin V.blockCount}
    (h : 1 ≤ V.margCode U pos F b) : pos.map (fun q => U[q]?) = (V.blockSites b).map some :=
  V.toShared.fit_of_margCode h

/-- A marginal block has code `2`. -/
theorem margCode_two {U : List (Fin V.pieces)} {pos : List ℕ} {F : List ℕ → ℂ} {b : Fin V.blockCount}
    (h : V.IsMarginalBlock U pos F b) : V.margCode U pos F b = 2 :=
  V.toShared.margCode_two h

/-- A block fitting the positions has positive code. -/
theorem one_le_margCode {U : List (Fin V.pieces)} {pos : List ℕ} {F : List ℕ → ℂ} {b : Fin V.blockCount}
    (h : pos.map (fun q => U[q]?) = (V.blockSites b).map some) : 1 ≤ V.margCode U pos F b :=
  V.toShared.one_le_margCode h

/-- The marginal index of a tree is a marginal block. -/
theorem marginalIdx_isMarginal (b₀ : Fin V.blockCount) (Fsp : V.TreeSpinorFn) (U : List (Fin V.pieces))
    {w : List (Fin R.letters)} (t : Expr R.signature [] w) (ℓ : Expr.Labels R.Perms R.readerCount t) (n : ℕ)
    (h : ∃ b, V.IsMarginalBlock U (vertexPositions t ℓ n) (Fsp U t ℓ) b) :
    V.IsMarginalBlock U (vertexPositions t ℓ n) (Fsp U t ℓ) (V.marginalIdx b₀ Fsp U t ℓ n) :=
  V.toShared.marginalIdx_isMarginal b₀ Fsp U t ℓ n h

/-- The marginal index of a tree fits the positions. -/
theorem marginalIdx_fit (b₀ : Fin V.blockCount) (Fsp : V.TreeSpinorFn) (U : List (Fin V.pieces))
    {w : List (Fin R.letters)} (t : Expr R.signature [] w) (ℓ : Expr.Labels R.Perms R.readerCount t) (n : ℕ)
    (h : ∃ b, (vertexPositions t ℓ n).map (fun q => U[q]?) = (V.blockSites b).map some) :
    (vertexPositions t ℓ n).map (fun q => U[q]?) = (V.blockSites (V.marginalIdx b₀ Fsp U t ℓ n)).map some :=
  V.toShared.marginalIdx_fit b₀ Fsp U t ℓ n h

/-- The letters at positions fitting a word of pieces are that word. -/
theorem lettersAt_eq_of_fit (U : List (Fin V.pieces)) :
    ∀ (pos : List ℕ) (bs : List (Fin V.pieces)), pos.map (fun q => U[q]?) = bs.map some →
      lettersAt (G := V.toLetters.structGens) U pos = bs :=
  V.toShared.lettersAt_eq_of_fit V.proj V.pass U

/-- **A stored block reading a marginal of a block form is homogeneous at the positions** (Section 15). -/
theorem homogAt_of_marginal (U : List (Fin V.pieces)) {ps : List (List ℕ)} (hB : Built U.length ps)
    {F : List ℕ → ℂ} (hBF : BlockForm V.spin V.parity U ps F) (hn1 : nsq V.spin U F = 1) {pos : List ℕ}
    (hpos : pos ∈ ps) {b : Fin V.blockCount} (hb : V.IsMarginalBlock U pos F b) :
    HomogAt V.spin V.parity U pos (V.blockCoeff b) :=
  V.toShared.homogAt_of_marginal U hB hBF hn1 hpos hb

/-- **A spinor of squared norm one in block form on a built family is read through the stored blocks of its marginals**
(Section 15): if every block of the list `tl` on the positions of the family is the vector of a stored block
reading the marginal of `F` at its positions, the density of `F` is the density of the graded product of `tl`. -/
theorem density_eq_storedBlocks (U : List (Fin V.pieces)) {ps : List (List ℕ)} (hB : Built U.length ps)
    (bl : List ((List ℕ → ℂ) × List ℕ)) (hbl : bl.map Prod.snd = ps)
    (hhom : ∀ B ∈ bl, HomogAt V.spin V.parity U B.2 B.1) (κ₀ : ℂ) (F : List ℕ → ℂ)
    (hF : ∀ s : WordIdx V.spin U, F (wordIdxNats s) = κ₀ * blkProd (wordProfile V.parity U) bl (wordIdxNats s))
    (hn1 : nsq V.spin U F = 1) (tl : List ((List ℕ → ℂ) × List ℕ)) (hsnd : tl.map Prod.snd = ps)
    (hmarg : ∀ T ∈ tl, ∃ b, T.1 = V.blockCoeff b ∧ V.IsMarginalBlock U T.2 F b) :
    spinorDensity (spin := V.spin) (parity := V.parity) U (fun s => F (wordIdxNats s)) =
      spinorDensity (spin := V.spin) (parity := V.parity) U
        (fun s => blkProd (wordProfile V.parity U) tl (wordIdxNats s)) :=
  V.toShared.density_eq_storedBlocks U hB bl hbl hhom κ₀ F hF hn1 tl hsnd hmarg

/-! ## The density statements at a block list -/

/-- **The block density statement of a tree state at a block list** (Section 15): the blocks `bl` fit the pieces of
`U`, and the compressed density is a nonnegative multiple `c` of the action of an actual neutral state whose fibre
image, when `c ≠ 0`, is the graded density of the product of the block spinors of `bl`. -/
def DensityAtBlocks {w : List (Fin R.letters)} (U : List (Fin V.pieces)) (hU : U.map V.base = w)
    (t : Expr R.signature [] w) (ℓ : Expr.Labels R.Perms R.readerCount t) (bl : List (Fin V.blockCount × List ℕ)) :
    Prop :=
  ∃ c : L.K, (∃ lam : ℝ, 0 ≤ lam ∧ L.complexEmbedding c = lam) ∧
    (∀ kp ∈ bl, kp.2.map (fun q => U[q]?) = (V.blockSites kp.1).map some) ∧
    ∃ y ∈ V.actual [] U, act laws V.pass U (c • y) = V.stateDensity U (hU ▸ termOf R laws t ℓ) ∧
      (c ≠ 0 → V.omega [] U (cplx y) = spinorDensity U fun s =>
        blockProductC V.parity V.blockCoeff U bl (wordIdxNats s))

/-- **The block density statement of a cap system at a block list** (Theorem 15.20): the blocks `bl` fit
the pieces of `U`, and the compressed density of the cup state is a nonnegative multiple `a` of the action of an actual
neutral state whose fibre image, when `a ≠ 0`, is the graded density of the product of the block spinors of `bl`. -/
def CapDensityAtBlocks {w : List (Fin R.letters)} (U : List (Fin V.pieces)) (hU : U.map V.base = w)
    (c : Expr R.signature w []) (ℓ : Expr.Labels R.Perms R.readerCount c) (bl : List (Fin V.blockCount × List ℕ)) :
    Prop :=
  ∃ a : L.K, (∃ lam : ℝ, 0 ≤ lam ∧ L.complexEmbedding a = lam) ∧
    (∀ kp ∈ bl, kp.2.map (fun q => U[q]?) = (V.blockSites kp.1).map some) ∧
    ∃ y ∈ V.actual [] U, act laws V.pass U (a • y) = V.costateDensity U (hU ▸ termOf R laws c ℓ) ∧
      (a ≠ 0 → V.omega [] U (cplx y) = spinorDensity U fun s =>
        blockProductC V.parity V.blockCoeff U bl (wordIdxNats s))

/-! ## Block indices of the vertices -/

/-- **The densities of the tree states without grows at the block indices `J`** (Section 15). -/
def FlatTreeDensitiesIdx (J : V.TreeIndexFn) : Prop :=
  ∀ (U : List (Fin V.pieces)) (t : Expr R.signature [] (U.map V.base)), IsFlatTreeState t →
    ∀ ℓ : Expr.Labels R.Perms R.readerCount t, V.DensityAtBlocks U rfl t ℓ (V.blocksIdx J U t ℓ)

/-- **The densities of the cap systems at the block indices `J`** (Theorem 15.20). -/
def CapSystemDensitiesIdx (J : V.CapIndexFn) : Prop :=
  ∀ (U : List (Fin V.pieces)) (c : Expr R.signature (U.map V.base) []), IsCapSystem c →
    ∀ ℓ : Expr.Labels R.Perms R.readerCount c, V.CapDensityAtBlocks U rfl c ℓ (V.capBlocksIdx J U c ℓ)


/-! ## The index of the marginal of a group -/

/-! ## The stored block of a rank-one operator -/

/-! ## The densities read through stored blocks -/

/-! ## The cap systems -/

end VerificationData

end SymPlGH.Evaluation.Odd.Record
