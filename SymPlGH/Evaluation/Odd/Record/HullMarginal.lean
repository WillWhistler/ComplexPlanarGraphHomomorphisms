module

public import SymPlGH.Evaluation.Odd.Record.HullSite

/-!
# The marginal of a product of blocks at one of its blocks, by traces in place

See Section 12.

The plain marginal at a mask of the positions of a word (`VDiag.maskD`) is the tensor product, in the order of the
word, of the identity at the kept positions and the positive trace of the letter algebra at the others; its output
word is the kept letters (`maskW`). It contains no symmetry: in the coordinates of the sites the traces read the
diagonal coordinates (`maskD_omega_apply`, `margSum`). On the site density of a product of blocks with disjoint
positions covering the word (`blockFun`) the marginal at the positions of one block is that block's site density
times the traces of the other blocks (`margSum_blockFun`). With `density_blkProd` this computes the marginal of the
density of a product of homogeneous blocks on a built family at one of its blocks: the product of the squared norms of
the other blocks times the density of the block (`maskD_density_blkProd`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

namespace HullProduct

open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Evaluation.Odd.Overlap (sgn SiteMatrix WordSiteIdx siteKron siteTrace SiteIdx)
open scoped BigOperators

variable {L : ExactFieldPresentation} {R : RecordDatum L} (G : VGens R)

/-! ## The plain marginal at a mask -/

/-- **The letters kept by a mask** of the positions of a word (positions beyond the mask are traced). -/
def maskW : List (Fin G.pieces) → List Bool → List (Fin G.pieces)
  | [], _ => []
  | a :: U, true :: m => a :: maskW U m
  | _ :: U, false :: m => maskW U m
  | _ :: U, [] => maskW U []

/-- **The plain marginal at a mask**: the identity at the kept positions and the positive trace of the letter algebra
at the others, tensored in the order of the word. -/
def VDiag.maskD : ∀ (U : List (Fin G.pieces)) (m : List Bool), VDiag G U (maskW G U m)
  | [], _ => VDiag.id []
  | a :: U, true :: m => VDiag.tensor (U := [a]) (V := [a]) (VDiag.id [a]) (VDiag.maskD U m)
  | a :: U, false :: m => VDiag.tensor (U := [a]) (V := []) (VDiag.traceLetter G a) (VDiag.maskD U m)
  | a :: U, [] => VDiag.tensor (U := [a]) (V := []) (VDiag.traceLetter G a) (VDiag.maskD U [])

variable {G}

/-- **The site vector of a function of the row and column index lists.** -/
def siteVec (U : List (Fin G.pieces)) (f : List ℕ → List ℕ → ℂ) :
    SiteMatrix ℂ (pieceSites G.spin G.parity) [] U :=
  Matrix.of fun y _ => f (wordIdxNats (spinorDensity.rowOf y)) (wordIdxNats (spinorDensity.colOf y))

/-- **The traces in place read the diagonal coordinates**: the sum over the indices of the traced positions, the
rows and columns equal there, the kept positions at the given rows and columns. -/
def margSum : List (Fin G.pieces) → List Bool → (List ℕ → List ℕ → ℂ) → List ℕ → List ℕ → ℂ
  | [], _, f, _, _ => f [] []
  | _ :: U, true :: m, f, r, c => margSum U m (fun r' c' => f (r.headD 0 :: r') (c.headD 0 :: c')) r.tail c.tail
  | a :: U, false :: m, f, r, c => ∑ i : Fin (G.spin a), margSum U m (fun r' c' => f (i.val :: r') (i.val :: c')) r c
  | a :: U, [], f, r, c => ∑ i : Fin (G.spin a), margSum U [] (fun r' c' => f (i.val :: r') (i.val :: c')) r c

/-- The entries of the site Kronecker product of a one-site state with a map split as the product of the entries. -/
theorem siteKron_nil_cons_apply {S : Overlap.SiteAlphabet} {t : Fin S.types} {X Y : List (Fin S.types)}
    (f : SiteMatrix ℂ S [t] []) (g : SiteMatrix ℂ S X Y) (y : WordSiteIdx S Y) (x : SiteIdx S t)
    (r : WordSiteIdx S X) :
    siteKron f g (y : WordSiteIdx S ([] ++ Y)) ((x, r) : WordSiteIdx S ([t] ++ X)) = f () (x, ()) * g y r := rfl

/-- A coordinate of the letters kept after a traced first letter, as a coordinate of the letters kept by the rest
of the mask. -/
def castTr (a : Fin G.pieces) (U : List (Fin G.pieces)) (m : List Bool)
    (y : WordSiteIdx (pieceSites G.spin G.parity) (maskW G (a :: U) (false :: m))) :
    WordSiteIdx (pieceSites G.spin G.parity) (maskW G U m) := y

/-- A coordinate of the letters kept after a first letter traced beyond the mask. -/
def castTr' (a : Fin G.pieces) (U : List (Fin G.pieces))
    (y : WordSiteIdx (pieceSites G.spin G.parity) (maskW G (a :: U) [])) :
    WordSiteIdx (pieceSites G.spin G.parity) (maskW G U []) := y

/-- The masked diagonal with the first site kept is the identity at the first site times the masked diagonal of the
rest. -/
theorem maskD_true_apply (a : Fin G.pieces) (U : List (Fin G.pieces)) (m : List Bool)
    (y : WordSiteIdx (pieceSites G.spin G.parity) (maskW G (a :: U) (true :: m)))
    (z : WordSiteIdx (pieceSites G.spin G.parity) (a :: U)) :
    (VDiag.maskD G (a :: U) (true :: m)).omega y z =
      (if y.1 = z.1 then 1 else 0) * (VDiag.maskD G U m).omega y.2 z.2 := by
  show siteKron (1 : SiteMatrix ℂ (pieceSites G.spin G.parity) [a] [a]) (VDiag.maskD G U m).omega
    ((y.1, y.2) : WordSiteIdx (pieceSites G.spin G.parity) ([a] ++ maskW G U m))
    ((z.1, z.2) : WordSiteIdx (pieceSites G.spin G.parity) ([a] ++ U)) = _
  rw [VerificationData.siteKron_cons_apply, Matrix.one_apply]
  simp

/-- The masked diagonal with the first site traced is the diagonal at the first site times the masked diagonal of the
rest. -/
theorem maskD_false_apply (a : Fin G.pieces) (U : List (Fin G.pieces)) (m : List Bool)
    (y : WordSiteIdx (pieceSites G.spin G.parity) (maskW G (a :: U) (false :: m)))
    (z : WordSiteIdx (pieceSites G.spin G.parity) (a :: U)) :
    (VDiag.maskD G (a :: U) (false :: m)).omega y z =
      (if z.1.1 = z.1.2 then 1 else 0) * (VDiag.maskD G U m).omega (castTr a U m y) z.2 := by
  show siteKron (VDiag.traceLetter G a).omega (VDiag.maskD G U m).omega
    ((castTr a U m y) : WordSiteIdx (pieceSites G.spin G.parity) ([] ++ maskW G U m))
    ((z.1, z.2) : WordSiteIdx (pieceSites G.spin G.parity) ([a] ++ U)) = _
  rw [siteKron_nil_cons_apply, VDiag.omega_traceLetter]
  simp [siteTrace]

/-- The masked diagonal with an empty mask traces every site. -/
theorem maskD_nil_apply (a : Fin G.pieces) (U : List (Fin G.pieces))
    (y : WordSiteIdx (pieceSites G.spin G.parity) (maskW G (a :: U) []))
    (z : WordSiteIdx (pieceSites G.spin G.parity) (a :: U)) :
    (VDiag.maskD G (a :: U) []).omega y z =
      (if z.1.1 = z.1.2 then 1 else 0) * (VDiag.maskD G U []).omega (castTr' a U y) z.2 := by
  show siteKron (VDiag.traceLetter G a).omega (VDiag.maskD G U []).omega
    ((castTr' a U y) : WordSiteIdx (pieceSites G.spin G.parity) ([] ++ maskW G U []))
    ((z.1, z.2) : WordSiteIdx (pieceSites G.spin G.parity) ([a] ++ U)) = _
  rw [siteKron_nil_cons_apply, VDiag.omega_traceLetter]
  simp [siteTrace]

/-- **The plain marginal in coordinates.** -/
theorem maskD_omega_apply : ∀ (U : List (Fin G.pieces)) (m : List Bool) (f : List ℕ → List ℕ → ℂ)
    (y : WordSiteIdx (pieceSites G.spin G.parity) (maskW G U m)),
    ((VDiag.maskD G U m).omega * siteVec U f) y () =
      margSum (G := G) U m f (wordIdxNats (spinorDensity.rowOf y)) (wordIdxNats (spinorDensity.colOf y))
  | [], m, f, y => by
    rw [Matrix.mul_apply]
    show ∑ j : Unit, (1 : Matrix Unit Unit ℂ) () j * f [] [] = f [] []
    simp
  | a :: U, true :: m, f, y => by
    have ih := maskD_omega_apply U m (fun r' c' => f (y.1.1.val :: r') (y.1.2.val :: c')) y.2
    rw [Matrix.mul_apply] at ih ⊢
    simp only [maskD_true_apply]
    rw [Fintype.sum_prod_type, Finset.sum_eq_single y.1]
    · simp only [ite_true, one_mul]
      exact ih
    · intro x _ hx
      refine Finset.sum_eq_zero fun z _ => ?_
      simp [Ne.symm hx]
    · simp
  | a :: U, false :: m, f, y => by
    rw [Matrix.mul_apply]
    simp only [maskD_false_apply]
    show _ = ∑ i : Fin (G.spin a), margSum U m (fun r' c' => f (i.val :: r') (i.val :: c'))
      (wordIdxNats (spinorDensity.rowOf (castTr a U m y))) (wordIdxNats (spinorDensity.colOf (castTr a U m y)))
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_eq_single i]
    · have ih := maskD_omega_apply U m (fun r' c' => f (i.val :: r') (i.val :: c')) (castTr a U m y)
      rw [Matrix.mul_apply] at ih
      simp only [ite_true, one_mul]
      exact ih
    · intro j _ hj
      refine Finset.sum_eq_zero fun z _ => ?_
      simp [Ne.symm hj]
    · simp
  | a :: U, [], f, y => by
    rw [Matrix.mul_apply]
    simp only [maskD_nil_apply]
    show _ = ∑ i : Fin (G.spin a), margSum U [] (fun r' c' => f (i.val :: r') (i.val :: c'))
      (wordIdxNats (spinorDensity.rowOf (castTr' a U y))) (wordIdxNats (spinorDensity.colOf (castTr' a U y)))
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_eq_single i]
    · have ih := maskD_omega_apply U [] (fun r' c' => f (i.val :: r') (i.val :: c')) (castTr' a U y)
      rw [Matrix.mul_apply] at ih
      simp only [ite_true, one_mul]
      exact ih
    · intro j _ hj
      refine Finset.sum_eq_zero fun z _ => ?_
      simp [Ne.symm hj]
    · simp

/-! ## The marginal of a product of blocks -/

/-- **A product of functions of the row and column indices at lists of positions.** -/
def blockFun (bl : List ((List ℕ → List ℕ → ℂ) × List ℕ)) (r c : List ℕ) : ℂ :=
  (bl.map fun B => B.1 (B.2.map fun q => r.getD q 0) (B.2.map fun q => c.getD q 0)).prod

/-- The mask of a list of positions of a word of length `n`. -/
def maskOf (n : ℕ) (pos : List ℕ) : List Bool := (List.range n).map fun q => decide (q ∈ pos)

/-- The letters of a word at a list of positions. -/
def lettersAt (U : List (Fin G.pieces)) (pos : List ℕ) : List (Fin G.pieces) := pos.filterMap fun q => U[q]?

/-- **The trace of a block function** over the basis tuples of its letters. -/
def trBlock (U : List (Fin G.pieces)) (B : (List ℕ → List ℕ → ℂ) × List ℕ) : ℂ :=
  ∑ t : WordIdx G.spin (lettersAt U B.2), B.1 (wordIdxNats t) (wordIdxNats t)

/-- A block not at the first position, its positions moved down by one. -/
def shiftB (B : (List ℕ → List ℕ → ℂ) × List ℕ) : (List ℕ → List ℕ → ℂ) × List ℕ := (B.1, B.2.map (· - 1))

/-- A block at the first position, its first row and column index fixed, its other positions moved down by one. -/
def specB (B : (List ℕ → List ℕ → ℂ) × List ℕ) (h h' : ℕ) : (List ℕ → List ℕ → ℂ) × List ℕ :=
  (fun r c => B.1 (h :: r) (h' :: c), B.2.tail.map (· - 1))

/-- Reading `h :: r` at positions that are all nonzero is reading `r` at the shifted positions. -/
theorem map_getD_cons_shift (B : List ℕ) (hB : ∀ q ∈ B, q ≠ 0) (h : ℕ) (r : List ℕ) :
    B.map (fun q => (h :: r).getD q 0) = (B.map (· - 1)).map fun q => r.getD q 0 := by
  rw [List.map_map]
  refine List.map_congr_left fun q hq => ?_
  obtain ⟨k, rfl⟩ : ∃ k, q = k + 1 := ⟨q - 1, by have := hB q hq; omega⟩
  simp

/-- A block whose positions are all nonzero reads `h :: r` as the shifted block reads `r`. -/
theorem blockFun_shift (B : (List ℕ → List ℕ → ℂ) × List ℕ) (hB : ∀ q ∈ B.2, q ≠ 0) (h h' : ℕ)
    (r c : List ℕ) :
    B.1 (B.2.map fun q => (h :: r).getD q 0) (B.2.map fun q => (h' :: c).getD q 0) =
      (shiftB B).1 ((shiftB B).2.map fun q => r.getD q 0) ((shiftB B).2.map fun q => c.getD q 0) := by
  unfold shiftB
  rw [map_getD_cons_shift B.2 hB h r, map_getD_cons_shift B.2 hB h' c]

/-- A sorted block whose first position is `0` reads `h :: r` as its specialisation at `h` reads `r`. -/
theorem blockFun_spec (B : (List ℕ → List ℕ → ℂ) × List ℕ) (hB : B.2.headD 1 = 0) (hs : B.2.Pairwise (· < ·))
    (h h' : ℕ) (r c : List ℕ) :
    B.1 (B.2.map fun q => (h :: r).getD q 0) (B.2.map fun q => (h' :: c).getD q 0) =
      (specB B h h').1 ((specB B h h').2.map fun q => r.getD q 0) ((specB B h h').2.map fun q => c.getD q 0) := by
  obtain ⟨f, pos⟩ := B
  cases pos with
  | nil => simp at hB
  | cons q pos =>
    simp only [List.headD_cons] at hB
    subst hB
    have hpos : ∀ x ∈ pos, x ≠ 0 := fun x hx => by
      have := (List.pairwise_cons.mp hs).1 x hx
      omega
    simp only [specB, List.map_cons, List.tail_cons, List.getD_cons_zero]
    rw [map_getD_cons_shift pos hpos h r, map_getD_cons_shift pos hpos h' c]

/-- The letters of `a :: U` at nonzero positions are the letters of `U` at the shifted positions. -/
theorem lettersAt_cons_shift (a : Fin G.pieces) (U : List (Fin G.pieces)) (pos : List ℕ) (hpos : ∀ q ∈ pos, q ≠ 0) :
    lettersAt (a :: U) pos = lettersAt U (pos.map (· - 1)) := by
  unfold lettersAt
  rw [List.filterMap_map]
  refine List.filterMap_congr rfl fun q hq => ?_
  obtain ⟨k, rfl⟩ : ∃ k, q = k + 1 := ⟨q - 1, by have := hpos q hq; omega⟩
  simp

/-- The trace of a block on `a :: U` whose positions are all nonzero is the trace of the shifted block on `U`. -/
theorem trBlock_shift (a : Fin G.pieces) (U : List (Fin G.pieces)) (B : (List ℕ → List ℕ → ℂ) × List ℕ)
    (hB : ∀ q ∈ B.2, q ≠ 0) : trBlock (a :: U) B = trBlock U (shiftB B) := by
  unfold trBlock shiftB
  simp only
  rw [sum_congr_word G.spin (fun x => B.1 x x) (lettersAt_cons_shift a U B.2 hB)]

/-- The trace of a sorted block on `a :: U` whose first position is `0` is the sum over the first spin of the traces
of its specialisations on `U`. -/
theorem trBlock_spec (a : Fin G.pieces) (U : List (Fin G.pieces)) (B : (List ℕ → List ℕ → ℂ) × List ℕ)
    (hB : B.2.headD 1 = 0) (hs : B.2.Pairwise (· < ·)) :
    trBlock (a :: U) B = ∑ i : Fin (G.spin a), trBlock U (specB B i.val i.val) := by
  obtain ⟨f, pos⟩ := B
  cases pos with
  | nil => simp at hB
  | cons q pos =>
    simp only [List.headD_cons] at hB
    subst hB
    have hpos : ∀ x ∈ pos, x ≠ 0 := fun x hx => by
      have := (List.pairwise_cons.mp hs).1 x hx
      omega
    have hl : lettersAt (a :: U) (0 :: pos) = a :: lettersAt U (pos.map (· - 1)) := by
      rw [← lettersAt_cons_shift a U pos hpos]
      simp [lettersAt]
    unfold trBlock specB
    simp only [List.tail_cons]
    rw [sum_congr_word G.spin (fun x => f x x) hl]
    rw [show (∑ t : WordIdx G.spin (a :: lettersAt U (pos.map (· - 1))), f (wordIdxNats t) (wordIdxNats t)) =
        ∑ i : Fin (G.spin a), ∑ t : WordIdx G.spin (lettersAt U (pos.map (· - 1))),
          f (i.val :: wordIdxNats t) (i.val :: wordIdxNats t) from Fintype.sum_prod_type _]
    rfl

/-- The product of the blocks does not depend on their order. -/
theorem blockFun_perm {bl bl' : List ((List ℕ → List ℕ → ℂ) × List ℕ)} (h : bl.Perm bl') (r c : List ℕ) :
    blockFun bl r c = blockFun bl' r c := by
  unfold blockFun
  exact (h.map _).prod_eq

/-- The mask of positions without `0` starts with `false` followed by the mask of the shifted positions. -/
theorem maskOf_succ_false (n : ℕ) (pos : List ℕ) (h0 : 0 ∉ pos) :
    maskOf (n + 1) pos = false :: maskOf n (pos.map (· - 1)) := by
  unfold maskOf
  rw [List.range_succ_eq_map, List.map_cons, List.map_map]
  congr 1
  · simp [h0]
  · refine List.map_congr_left fun q _ => ?_
    simp only [Function.comp_apply, Nat.succ_eq_add_one, List.mem_map, decide_eq_decide]
    constructor
    · intro hq
      exact ⟨q + 1, hq, by omega⟩
    · rintro ⟨x, hx, hxq⟩
      have hx0 : x ≠ 0 := fun e => h0 (e ▸ hx)
      rwa [show q + 1 = x by omega]

/-- The mask of positions starting with `0` starts with `true` followed by the mask of the shifted positions. -/
theorem maskOf_succ_true (n : ℕ) (tl : List ℕ) (h0 : 0 ∉ tl) :
    maskOf (n + 1) (0 :: tl) = true :: maskOf n (tl.map (· - 1)) := by
  unfold maskOf
  rw [List.range_succ_eq_map, List.map_cons, List.map_map]
  congr 1
  refine List.map_congr_left fun q _ => ?_
  simp only [Function.comp_apply, Nat.succ_eq_add_one, List.mem_cons, List.mem_map, decide_eq_decide]
  constructor
  · rintro (hq | hq)
    · omega
    · exact ⟨q + 1, hq, by omega⟩
  · rintro ⟨x, hx, hxq⟩
    have hx0 : x ≠ 0 := fun e => h0 (e ▸ hx)
    right
    rwa [show q + 1 = x by omega]

/-- The positions of the shifted blocks are the shifted positions of the blocks. -/
theorem flatMap_snd_shiftB (L : List ((List ℕ → List ℕ → ℂ) × List ℕ)) :
    (L.map shiftB).flatMap Prod.snd = (L.flatMap Prod.snd).map (· - 1) := by
  induction L with
  | nil => rfl
  | cons B L ih => simp [List.flatMap_cons, shiftB, ih]

/-- Shifting sorted nonzero positions keeps them sorted. -/
theorem sorted_map_pred {l : List ℕ} (h : l.Pairwise (· < ·)) (hpos : ∀ q ∈ l, q ≠ 0) :
    (l.map (· - 1)).Pairwise (· < ·) :=
  List.pairwise_map.mpr (h.imp_of_mem fun hx hy hxy => by
    have := hpos _ hx
    have := hpos _ hy
    omega)

/-- If `0 :: o` is a permutation of `range (n + 1)`, then the shifted `o` is a permutation of `range n`. -/
theorem perm_shift {o : List ℕ} {n : ℕ} (h : (0 :: o).Perm (List.range (n + 1))) :
    (o.map (· - 1)).Perm (List.range n) := by
  rw [List.range_succ_eq_map] at h
  have h1 : o.Perm ((List.range n).map Nat.succ) := (List.perm_cons 0).mp h
  have h2 := h1.map (· - 1)
  rw [List.map_map] at h2
  refine h2.trans ?_
  rw [show ((· - 1) ∘ Nat.succ) = id from funext fun q => by simp, List.map_id]

/-- **The marginal of a product of block functions at the positions of one block** is the product of the traces of
the other blocks times the block function at the given rows and columns. -/
theorem margSum_blockFun : ∀ (U : List (Fin G.pieces)) (b : (List ℕ → List ℕ → ℂ) × List ℕ)
    (rest : List ((List ℕ → List ℕ → ℂ) × List ℕ)),
    ((b :: rest).flatMap Prod.snd).Perm (List.range U.length) → (∀ B ∈ b :: rest, B.2.Pairwise (· < ·)) →
    ∀ r c : List ℕ, r.length = b.2.length → c.length = b.2.length →
      margSum (G := G) U (maskOf U.length b.2) (blockFun (b :: rest)) r c = (rest.map (trBlock U)).prod * b.1 r c
  | [], b, rest, hperm, _, r, c, hr, hc => by
    have hnil : (b :: rest).flatMap Prod.snd = [] := List.Perm.eq_nil (hperm.trans (by simp))
    have hb : b.2 = [] := by simp at hnil; exact hnil.1
    have hrest : ∀ B ∈ rest, B.2 = [] := fun B hB => by simp at hnil; exact hnil.2 B.1 B.2 hB
    have hr0 : r = [] := List.eq_nil_of_length_eq_zero (by rw [hr, hb]; rfl)
    have hc0 : c = [] := List.eq_nil_of_length_eq_zero (by rw [hc, hb]; rfl)
    subst hr0 hc0
    simp only [margSum, blockFun, List.map_cons, List.prod_cons, hb, List.map_nil]
    rw [mul_comm]
    congr 1
    refine congrArg List.prod (List.map_congr_left fun B hB => ?_)
    have hB0 : lettersAt ([] : List (Fin G.pieces)) B.2 = [] := by rw [hrest B hB]; rfl
    unfold trBlock
    rw [sum_congr_word G.spin (fun x => B.1 x x) hB0, hrest B hB]
    simp only [List.map_nil, Finset.univ_unique, Finset.sum_singleton]
    rfl
  | a :: U, b, rest, hperm, hsort, r, c, hr, hc => by
    have hnd : ((b :: rest).flatMap Prod.snd).Nodup := hperm.nodup_iff.mpr (List.nodup_range)
    have hmem0 : 0 ∈ (b :: rest).flatMap Prod.snd := hperm.mem_iff.mpr (List.mem_range.mpr (by simp))
    by_cases hb0 : 0 ∈ b.2
    · -- the first position is kept
      obtain ⟨tl, htl⟩ : ∃ tl, b.2 = 0 :: tl := by
        obtain ⟨x, tl, hx⟩ : ∃ x tl, b.2 = x :: tl := by
          cases h : b.2 with
          | nil => rw [h] at hb0; exact absurd hb0 List.not_mem_nil
          | cons x tl => exact ⟨x, tl, rfl⟩
        have hxs := hsort b (by simp)
        rw [hx] at hxs hb0
        rcases List.mem_cons.mp hb0 with h | h
        · exact ⟨tl, by rw [hx, ← h]⟩
        · have := (List.pairwise_cons.mp hxs).1 0 h
          omega
      have htl0 : 0 ∉ tl := by
        intro h
        have hs := hsort b (by simp)
        rw [htl] at hs
        exact absurd ((List.pairwise_cons.mp hs).1 0 h) (lt_irrefl 0)
      have htl_pos : ∀ q ∈ tl, q ≠ 0 := fun q hq e => htl0 (e ▸ hq)
      have hrest0 : ∀ B ∈ rest, ∀ q ∈ B.2, q ≠ 0 := by
        intro B hB q hq hq0
        subst hq0
        rw [List.flatMap_cons] at hnd
        exact List.disjoint_of_nodup_append hnd hb0 (List.mem_flatMap.mpr ⟨B, hB, hq⟩)
      have hrlen : r ≠ [] := by
        intro h
        rw [h, htl] at hr
        simp at hr
      have hclen : c ≠ [] := by
        intro h
        rw [h, htl] at hc
        simp at hc
      have hr' : r = r.headD 0 :: r.tail := by
        cases r with
        | nil => exact absurd rfl hrlen
        | cons x r => rfl
      have hc' : c = c.headD 0 :: c.tail := by
        cases c with
        | nil => exact absurd rfl hclen
        | cons x c => rfl
      change margSum (G := G) (a :: U) (maskOf (U.length + 1) b.2) (blockFun (b :: rest)) r c = _
      rw [htl, maskOf_succ_true _ tl htl0]
      simp only [margSum]
      have hfun : (fun r' c' => blockFun (b :: rest) (r.headD 0 :: r') (c.headD 0 :: c')) =
          blockFun (specB b (r.headD 0) (c.headD 0) :: rest.map shiftB) := by
        funext r' c'
        unfold blockFun
        rw [List.map_cons, List.map_cons, List.prod_cons, List.prod_cons,
          blockFun_spec b (by rw [htl]; rfl) (hsort b (by simp)) _ _ r' c', List.map_map]
        congr 1
        exact congrArg List.prod (List.map_congr_left fun B hB => blockFun_shift B (hrest0 B hB) _ _ r' c')
      rw [hfun]
      have hspec2 : (specB b (r.headD 0) (c.headD 0)).2 = tl.map (· - 1) := by simp [specB, htl]
      rw [← hspec2]
      have hperm' : ((specB b (r.headD 0) (c.headD 0) :: rest.map shiftB).flatMap Prod.snd).Perm
          (List.range U.length) := by
        rw [List.flatMap_cons, hspec2, flatMap_snd_shiftB, ← List.map_append]
        apply perm_shift
        rw [List.flatMap_cons, htl] at hperm
        exact hperm
      have hsort' : ∀ B ∈ specB b (r.headD 0) (c.headD 0) :: rest.map shiftB, B.2.Pairwise (· < ·) := by
        intro B hB
        rcases List.mem_cons.mp hB with rfl | hB
        · rw [hspec2]
          have hs := hsort b (by simp)
          rw [htl] at hs
          exact sorted_map_pred (List.pairwise_cons.mp hs).2 htl_pos
        · obtain ⟨B₁, hB₁, rfl⟩ := List.mem_map.mp hB
          exact sorted_map_pred (hsort B₁ (by simp [hB₁])) (hrest0 B₁ hB₁)
      rw [margSum_blockFun U (specB b (r.headD 0) (c.headD 0)) (rest.map shiftB) hperm' hsort' r.tail c.tail
        (by rw [hspec2, List.length_map, List.length_tail, hr, htl]; rfl)
        (by rw [hspec2, List.length_map, List.length_tail, hc, htl]; rfl)]
      congr 1
      · rw [List.map_map]
        exact congrArg List.prod (List.map_congr_left fun B hB => (trBlock_shift a U B (hrest0 B hB)).symm)
      · show b.1 (r.headD 0 :: r.tail) (c.headD 0 :: c.tail) = b.1 r c
        rw [← hr', ← hc']
    · -- the first position is traced
      obtain ⟨B₀, hB₀, hB₀0⟩ : ∃ B₀ ∈ rest, 0 ∈ B₀.2 := by
        rw [List.flatMap_cons, List.mem_append] at hmem0
        rcases hmem0 with h | h
        · exact absurd h hb0
        · obtain ⟨B₀, hB₀, h⟩ := List.mem_flatMap.mp h
          exact ⟨B₀, hB₀, h⟩
      obtain ⟨tl, htl⟩ : ∃ tl, B₀.2 = 0 :: tl := by
        obtain ⟨x, tl, hx⟩ : ∃ x tl, B₀.2 = x :: tl := by
          cases h : B₀.2 with
          | nil => rw [h] at hB₀0; exact absurd hB₀0 List.not_mem_nil
          | cons x tl => exact ⟨x, tl, rfl⟩
        have hxs := hsort B₀ (by simp [hB₀])
        rw [hx] at hxs hB₀0
        rcases List.mem_cons.mp hB₀0 with h | h
        · exact ⟨tl, by rw [hx, ← h]⟩
        · have := (List.pairwise_cons.mp hxs).1 0 h
          omega
      have htl0 : 0 ∉ tl := by
        intro h
        have hs := hsort B₀ (by simp [hB₀])
        rw [htl] at hs
        exact absurd ((List.pairwise_cons.mp hs).1 0 h) (lt_irrefl 0)
      have htl_pos : ∀ q ∈ tl, q ≠ 0 := fun q hq e => htl0 (e ▸ hq)
      obtain ⟨A, C, hAC⟩ := List.append_of_mem hB₀
      set rest₀ := A ++ C with hrest₀
      have hpr : rest.Perm (B₀ :: rest₀) := by rw [hAC]; exact List.perm_middle
      have hmem_rest : ∀ B ∈ rest₀, B ∈ rest := fun B hB => by
        rw [hAC]
        rcases List.mem_append.mp hB with h | h
        · exact List.mem_append_left _ h
        · exact List.mem_append_right _ (List.mem_cons_of_mem _ h)
      have hb_ne : ∀ q ∈ b.2, q ≠ 0 := fun q hq e => hb0 (e ▸ hq)
      have hperm₀ : (0 :: (b.2 ++ tl ++ rest₀.flatMap Prod.snd)).Perm (List.range (U.length + 1)) := by
        have h1 : ((b :: rest).flatMap Prod.snd).Perm ((b :: B₀ :: rest₀).flatMap Prod.snd) :=
          List.Perm.flatMap_right _ (List.Perm.cons b hpr)
        have h2 : (b :: B₀ :: rest₀).flatMap Prod.snd =
            b.2 ++ (0 :: (tl ++ rest₀.flatMap Prod.snd)) := by
          simp [List.flatMap_cons, htl]
        have h3 : (b.2 ++ (0 :: (tl ++ rest₀.flatMap Prod.snd))).Perm
            (0 :: (b.2 ++ tl ++ rest₀.flatMap Prod.snd)) := by
          rw [List.append_assoc]
          exact List.perm_middle
        have h4 : (b.2 ++ (0 :: (tl ++ rest₀.flatMap Prod.snd))).Perm (List.range (U.length + 1)) :=
          h2 ▸ (h1.symm.trans hperm)
        exact h3.symm.trans h4
      have hnd₀ := hperm₀.nodup_iff.mpr List.nodup_range
      have hrest₀0 : ∀ B ∈ rest₀, ∀ q ∈ B.2, q ≠ 0 := by
        intro B hB q hq hq0
        subst hq0
        have : (0 : ℕ) ∈ b.2 ++ tl ++ rest₀.flatMap Prod.snd :=
          List.mem_append_right _ (List.mem_flatMap.mpr ⟨B, hB, hq⟩)
        exact (List.nodup_cons.mp hnd₀).1 this
      change margSum (G := G) (a :: U) (maskOf (U.length + 1) b.2) (blockFun (b :: rest)) r c = _
      rw [maskOf_succ_false _ b.2 hb0]
      simp only [margSum]
      rw [(hpr.map _).prod_eq, List.map_cons, List.prod_cons,
        trBlock_spec a U B₀ (by rw [htl]; rfl) (hsort B₀ (by simp [hB₀])), Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hfun : (fun r' c' => blockFun (b :: rest) (i.val :: r') (i.val :: c')) =
          blockFun (shiftB b :: specB B₀ i.val i.val :: rest₀.map shiftB) := by
        funext r' c'
        rw [blockFun_perm (List.Perm.cons b hpr)]
        unfold blockFun
        simp only [List.map_cons, List.prod_cons]
        rw [blockFun_shift b hb_ne _ _ r' c', blockFun_spec B₀ (by rw [htl]; rfl) (hsort B₀ (by simp [hB₀])) _ _ r' c',
          List.map_map]
        congr 2
        exact congrArg List.prod (List.map_congr_left fun B hB => blockFun_shift B (hrest₀0 B hB) _ _ r' c')
      rw [hfun]
      have hperm' : ((shiftB b :: specB B₀ i.val i.val :: rest₀.map shiftB).flatMap Prod.snd).Perm
          (List.range U.length) := by
        have e : (shiftB b :: specB B₀ i.val i.val :: rest₀.map shiftB).flatMap Prod.snd =
            (b.2 ++ tl ++ rest₀.flatMap Prod.snd).map (· - 1) := by
          simp only [List.flatMap_cons, flatMap_snd_shiftB, shiftB, specB, htl, List.tail_cons, List.map_append,
            List.append_assoc]
        rw [e]
        exact perm_shift hperm₀
      have hsort' : ∀ B ∈ shiftB b :: specB B₀ i.val i.val :: rest₀.map shiftB, B.2.Pairwise (· < ·) := by
        intro B hB
        rcases List.mem_cons.mp hB with rfl | hB
        · exact sorted_map_pred (hsort b (by simp)) hb_ne
        rcases List.mem_cons.mp hB with rfl | hB
        · have hs := hsort B₀ (by simp [hB₀])
          rw [htl] at hs
          simp only [specB, htl, List.tail_cons]
          exact sorted_map_pred (List.pairwise_cons.mp hs).2 htl_pos
        · obtain ⟨B₁, hB₁, rfl⟩ := List.mem_map.mp hB
          exact sorted_map_pred (hsort B₁ (List.mem_cons_of_mem _ (hmem_rest B₁ hB₁))) (hrest₀0 B₁ hB₁)
      rw [show maskOf U.length (b.2.map (· - 1)) = maskOf U.length (shiftB b).2 from rfl,
        margSum_blockFun U (shiftB b) (specB B₀ i.val i.val :: rest₀.map shiftB) hperm' hsort' r c
          (by rw [hr]; simp [shiftB]) (by rw [hc]; simp [shiftB])]
      simp only [List.map_cons, List.prod_cons, List.map_map, shiftB]
      rw [show rest₀.map (trBlock U ∘ shiftB) =
          rest₀.map (trBlock (a :: U)) from
        List.map_congr_left fun B hB => (trBlock_shift a U B (hrest₀0 B hB)).symm]

end HullProduct

end SymPlGH.Evaluation.Odd.Record
