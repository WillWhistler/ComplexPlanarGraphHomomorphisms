module

public import SymPlGH.Evaluation.Odd.Record.Atom.AtomPhaseDataOf
public import SymPlGH.Evaluation.Odd.Record.Cap.CapWindowCapStored
public import SymPlGH.Evaluation.Odd.Record.BlockIndexPrinted
public import SymPlGH.Complexity.Structured.FramedListZipDefault
public import SymPlGH.Complexity.Structured.Conditional

@[expose] public section

attribute [local simp] Function.swap

/-!
# The block indices at an atom

Lemma 15.23 (the printer at an atom reads the blocks stored there: the block of a vertex is
the stored block reading the marginal of the unit spinor at its group), Lemma 15.24 (the site factorization and the
spanning vectors: the block indices are printed).

The blocks of the datum stored at an atom `e` form a mask (`StoredTable.atMask`). The index of a vertex at `e` is the
first block of the mask reading the marginal of the spinor at its group, otherwise the first block of the mask fitting
the pieces there, otherwise a default (`VerShared.marginalIdxAt`): when a block of the mask reads the marginal,
so does the index (`maskedIdx_isMarginal`). A row of test codes masked by the constant list of the mask is a program
(`maskRowProgram`). The groups of the vertices of a flat tree state are within the largest arity of the signature
(`positions_length_le_couponArityBound`), so at an atom where the tree state survives every group has a marginal block
stored at the atom (`exists_atMask_marginal_tree`).
-/

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured
open Bend RecordDatum

/-! ### The blocks stored at an atom -/

namespace RecordDatum.WholeLifts

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {W : R.WholeLifts laws}
variable {V : VerShared R laws} {rd : R.PieceReaders V.base} {Ch : W.LocalCharts rd}
variable {q : ℕ} {CL : RecordCodeLegs R laws q} {X : LegGens R q} {par : W.Atom → Fin V.pieces → ℕ → ZMod 2}
  {ρT : ∀ e : W.Atom, W.AtomReading Ch.ty V.spin (par e) e} {bound : ℕ} {F : W.Atom → Prop}

open Classical in
/-- **The blocks of the datum stored at an atom** (Lemma 15.23: the printer at an atom reads the blocks stored there):
through `ι`, the stored blocks of the table whose member is `e`. -/
def StoredTable.atMask (T : W.StoredTable CL X Ch V.spin par ρT bound F) (ι : Fin T.fitCount ≃ Fin V.blockCount)
    (e : W.Atom) (b : Fin V.blockCount) : Bool :=
  Fin.addCases (motive := fun _ => Bool) (fun b₀ => decide (T.member b₀ = e)) (fun _ => false) (ι.symm b)

/-- A block lies in the mask of an atom exactly when it is a stored block of the table at the atom. -/
theorem StoredTable.atMask_eq_true_iff (T : W.StoredTable CL X Ch V.spin par ρT bound F)
    (ι : Fin T.fitCount ≃ Fin V.blockCount) (e : W.Atom) (b : Fin V.blockCount) :
    T.atMask ι e b = true ↔
      ∃ b₀ : Fin T.count, b = ι (Fin.castAdd (Fintype.card (BoundedWord V.pieces bound)) b₀) ∧ T.member b₀ = e := by
  obtain ⟨b', rfl⟩ : ∃ b', b = ι b' := ⟨ι.symm b, (ι.apply_symm_apply b).symm⟩
  unfold atMask
  rw [Equiv.symm_apply_apply]
  induction b' using Fin.addCases with
  | left b₀ =>
    rw [Fin.addCases_left]
    constructor
    · intro h
      exact ⟨b₀, rfl, by simpa using h⟩
    · rintro ⟨b₁, hb, hm⟩
      have h' := congrArg Fin.val (ι.injective hb)
      simp only [Fin.val_castAdd] at h'
      obtain rfl : b₀ = b₁ := Fin.ext h'
      simpa using hm
  | right i =>
    rw [Fin.addCases_right]
    constructor
    · intro h
      exact absurd h (by simp)
    · rintro ⟨b₁, hb, -⟩
      have h' := congrArg Fin.val (ι.injective hb)
      simp only [Fin.val_natAdd, Fin.val_castAdd] at h'
      omega

/-- **The blocks of the mask of an atom are stored at the atom** (Section 15): a block of the mask is the fitted
block of a stored block of the table whose member is the atom. -/
theorem StoredTable.atBlock_of_atMask {ρP : ∀ e : W.Atom, W.AtomReading Ch.ty V.spin V.parity e}
    (T : W.StoredTable CL X Ch V.spin (fun _ => V.parity) ρP bound F)
    (ι : Fin T.fitCount ≃ Fin V.blockCount) (hsites : ∀ b, V.blockSites (ι b) = T.fitSites b)
    (hcoeff : ∀ b, V.blockCoeff (ι b) = T.fitCoeff b) {k : W.Atom} (b : Fin V.blockCount)
    (hb : T.atMask ι k b = true) : T.AtBlock k b := by
  obtain ⟨b₀, rfl, hm⟩ := (T.atMask_eq_true_iff ι k b).mp hb
  exact Or.inr ⟨b₀, hm, by rw [hsites, T.fitSites_castAdd], fun l => by rw [hcoeff, T.fitCoeff_castAdd]⟩

/-- **The stored blocks are blocks of the shared data**: every stored block is the fitted block of its index. -/
theorem StoredTable.exists_blockCoeff_eq (T : W.StoredTable CL X Ch V.spin par ρT bound F)
    (ι : Fin T.fitCount ≃ Fin V.blockCount) (hcoeff : ∀ b, V.blockCoeff (ι b) = T.fitCoeff b) (b : Fin T.count) :
    ∃ k, ∀ l, V.blockCoeff k l = T.coeff b l :=
  ⟨ι (Fin.castAdd _ b), fun l => by rw [hcoeff, T.fitCoeff_castAdd]⟩

end RecordDatum.WholeLifts

/-! ### The masked indices of the marginals -/

namespace VerShared

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} (V : VerShared R laws)
  (proj : R.LetterProjections V.base) (pass : R.Passages V.base)

open VerificationData (vertexPositions rowIdx rowIdx_two rowIdx_pos)

/-- **The index of the marginal of every group among the blocks of a mask** (Section 15): at the vertex `n` of a
tree state, the first block of the mask reading the marginal of the spinor `Fsp U t ℓ` at the positions of the vertex,
if one exists; otherwise the first block of the mask fitting the pieces at those positions, if one exists; otherwise
`b₀`. -/
def marginalIdxAt (b₀ : Fin V.blockCount) (Fsp : V.TreeSpinorFn) (mask : Fin V.blockCount → Bool) :
    V.TreeIndexFn := fun U _ t ℓ n =>
  rowIdx b₀ ((List.finRange V.blockCount).map fun b =>
    if mask b then V.margCode proj pass U (vertexPositions t ℓ n) (Fsp U t ℓ) b else 0)

/-- **The masked index reads the marginal when a block of the mask does**: it lies in the mask and reads the marginal
of `F` at `pos`. -/
theorem maskedIdx_isMarginal (b₀ : Fin V.blockCount) (mask : Fin V.blockCount → Bool) (U : List (Fin V.pieces))
    (pos : List ℕ) (F : List ℕ → ℂ) (h : ∃ b, mask b = true ∧ V.IsMarginalBlock proj pass U pos F b) :
    mask (rowIdx b₀ ((List.finRange V.blockCount).map
        fun b => if mask b then V.margCode proj pass U pos F b else 0)) = true ∧
      V.IsMarginalBlock proj pass U pos F
        (rowIdx b₀ ((List.finRange V.blockCount).map
          fun b => if mask b then V.margCode proj pass U pos F b else 0)) := by
  obtain ⟨b, hbm, hb⟩ := h
  have h2 := rowIdx_two b₀ (fun b => if mask b then V.margCode proj pass U pos F b else 0)
    ⟨b, by simp only [hbm, ↓reduceIte]; exact V.margCode_two hb⟩
  set bI := rowIdx b₀ ((List.finRange V.blockCount).map fun b => if mask b then V.margCode proj pass U pos F b else 0)
  by_cases hm : mask bI = true
  · simp only [hm, ↓reduceIte] at h2
    exact ⟨hm, V.isMarginal_of_margCode h2⟩
  · simp only [hm, Bool.false_eq_true, ↓reduceIte] at h2
    exact absurd h2 (by norm_num)

end VerShared

/-! ### The masked indices are printed -/

/-- **A row of test codes masked by a list of flags, as a program**: the code at an unflagged position replaced by
`0`. -/
noncomputable def maskRowProgram (mask : List Bool) :
    Program (List ℕ) (List ℕ) (listBitEncoding natBitEncoding) (listBitEncoding natBitEncoding) :=
  (mapFramedList ((selectByBool natBitEncoding).comp ((projectSecond natBitEncoding boolBitEncoding).fanout
      ((projectFirst natBitEncoding boolBitEncoding).fanout
        (constant (prodBitEncoding natBitEncoding boolBitEncoding) natBitEncoding 0))))).comp
    ((zipFramedListsWithDefault natBitEncoding boolBitEncoding false).comp
      ((Program.identity (listBitEncoding natBitEncoding)).fanout
        (constant (listBitEncoding natBitEncoding) (listBitEncoding boolBitEncoding) mask)))

/-- Running the mask program on a row keeps the entries at the positions where the mask is true and sets the others to
`0`. -/
theorem maskRowProgram_run (mask : List Bool) (row : List ℕ) :
    (maskRowProgram mask).run row = row.mapIdx fun i c => if mask[i]?.getD false then c else 0 := by
  simp only [maskRowProgram, Program.comp_run, Program.fanout_run, Program.identity_run, constant_run,
    zipFramedListsWithDefault_run, mapFramedList_run]
  apply List.ext_getElem (by simp)
  intro i h₁ h₂
  simp

/-- A row over the blocks masked through its positions is the row of the masked codes. -/
theorem mapIdx_finRange_mask {N : ℕ} (code : Fin N → ℕ) (mask : Fin N → Bool) :
    ((List.finRange N).map code).mapIdx (fun i c => if ((List.finRange N).map mask)[i]?.getD false then c else 0) =
      (List.finRange N).map fun b => if mask b then code b else 0 := by
  apply List.ext_getElem (by simp)
  intro i h₁ h₂
  have hi : i < (List.finRange N).length := by simpa using h₂
  simp [List.getElem?_eq_getElem hi]

/-! ### The groups of the vertices are within the arity bound -/

/-- **The group of a vertex of a tree state without grows is within the arity bound**: its positions are those of the
outputs of its coupon. -/
theorem positions_length_le_couponArityBound {n : ℕ} {S : CouponSignature n} {G : Type} {readers : Fin n → ℕ}
    (act : G → Fin n → ℕ → ℕ) {w : List (Fin n)} {t : Expr S [] w} (ht : IsFlatTreeState t)
    (ℓ : Expr.Labels G readers t) : ∀ x ∈ treeVertices act t ℓ, x.positions.length ≤ couponArityBound S := by
  intro x hx
  have hf := flatVertex_treeVertices act ht ℓ x hx
  calc x.positions.length ≤ x.outputs.length := List.length_filterMap_le _ _
    _ = (S.output x.coupon).length := hf.1
    _ ≤ Finset.univ.sup (fun k : Fin S.coupons => (S.output k).length) :=
        Finset.le_sup (f := fun k : Fin S.coupons => (S.output k).length) (Finset.mem_univ _)
    _ ≤ couponArityBound S := le_max_left _ _

/-! ### The marginal blocks of a tree state are stored at the atom -/

namespace RecordDatum.WholeLifts

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {W : R.WholeLifts laws}
variable {V : VerShared R laws} {rd : R.PieceReaders V.base} {Ch : W.LocalCharts rd}
  {proj : R.LetterProjections V.base} {pass : R.Passages V.base}
variable {q : ℕ} {CL : RecordCodeLegs R laws q} {X : LegGens R q} {par : W.Atom → Fin V.pieces → ℕ → ZMod 2}
  {ρT : ∀ e : W.Atom, W.AtomReading Ch.ty V.spin (par e) e} {bound : ℕ} {F : W.Atom → Prop}

open HullProduct in
/-- **Every group of a tree state nonzero at an atom has a marginal block stored at the atom** (Lemma 15.23: each block
density is the marginal of the actual whole density, an actual normalized projection state, stored once at the atom):
for a flat tree state of top label `1` on `U`, its term cut by a central idempotent `z` above `e` fixed by the readers
and its term surviving the cut by `e`, whose groups are within the
bound of the table, at every group the stored block at `e` of the normalized marginal of the unit spinor of the tree
state at `e` reads that marginal. -/
theorem exists_atMask_marginal_tree (hA : W.CarriesActual CL X Ch) (hW : W.Laws) (hC : Ch.Laws)
    (hRd : W.ReaderLaws rd) (hrb : ∀ a, R.OBimod laws (rd a))
    (hri : ∀ a, ocomp laws (rd a) (rd a) = rd a) (hra : ∀ a, oadj laws (rd a) = rd a)
    (snake : R.Snake) (hb : R.StandardBends)
    (hlsupp : ∀ (a : Fin V.pieces) (e : W.Atom), W.reach rd a e ≠ none → R.prod e.1 (Ch.leftSupp a) = e.1)
    (hT8 : TransportFacts Ch) (hTS : W.TransportStateLaws Ch) (T : W.StoredTable CL X Ch V.spin par ρT bound F)
    (hρT : ∀ e, F e → (ρT e).Laws)
    (hFa : ∀ (L' : List (Fin V.pieces)) {k k' : W.Atom}, F k → W.trm rd k L' = some k' → F k')
    (ι : Fin T.fitCount ≃ Fin V.blockCount)
    (hsites : ∀ b, V.blockSites (ι b) = T.fitSites b) (hcoeff : ∀ b, V.blockCoeff (ι b) = T.fitCoeff b)
    (hneu : ∀ (M : List (Fin V.pieces)) (t' : Expr R.signature [] (M.map V.base)), Bend.IsFlatTreeState t' →
      ∀ ℓ', W.NeutralMap (U := []) (W.bentTree Ch M t' ℓ'))
    (hB : couponArityBound R.signature ≤ bound) {e e' : W.Atom} (hFe : F e) (hpar : par e = V.parity)
    (ρe : W.AtomReading Ch.ty V.spin V.parity e)
    (hρop : ∀ (U : List (Fin V.pieces)) (x : R.OMap [] (W.wword (U.map Ch.ty))), (ρT e).op U x = ρe.op U x)
    (U : List (Fin V.pieces)) {t : Expr R.signature [] (U.map V.base)} (ht : Bend.IsFlatTreeState t)
    (ℓ : Expr.Labels R.Perms R.readerCount t) (htm : R.topLabel t ℓ = 1) {z : R.Reg → L.K} (hzC : R.IsCentral z)
    (hez : R.prod e.1 z = e.1)
    (hfix : ocomp laws (readerWord laws rd U) (ocut R z (termOf R laws t ℓ)) = ocut R z (termOf R laws t ℓ))
    (he : W.trm rd e U = some e') (hT0 : ocut R e.1 (termOf R laws t ℓ) ≠ 0) :
    ∀ pos ∈ (treeVertices R.slotAct t ℓ).map TreeVertex.positions,
      ∃ b, T.atMask ι e b = true ∧ V.IsMarginalBlock proj pass U pos (W.treeSpinorAt Ch ρe U t ℓ) b := by
  intro pos hpos
  have hmul : ∀ (U' : List (Fin V.pieces)) {x y : R.OMap [] (W.wword (U'.map Ch.ty))}, R.OBimod laws x →
      R.OBimod laws y → W.act Ch U' (W.stateMul (U'.map Ch.ty) x y) = ocomp laws (W.act Ch U' x) (W.act Ch U' y) :=
    fun U' _ _ hx hy => act_stateMul hW hC U' hx hy
  have hN := hneu U t ht ℓ
  obtain ⟨c, hcpos, hc, -⟩ := treeDensity_eq_smul_act hW hC hRd hrb hri hra snake hb hlsupp (ρT e) (hρT e hFe) U ℓ
    hN htm hzC hez hfix he hT0
  have hc0 : c ≠ 0 := by
    rintro rfl
    obtain ⟨r, hr, hr'⟩ := hcpos
    rw [map_zero] at hr'
    exact hr.ne' (Complex.ofReal_eq_zero.mp hr'.symm)
  obtain ⟨bl, hbl, hhom, hn1, hop⟩ := exists_blockForm_bentTree hA hW hC hRd hrb hri hra snake hb hlsupp hmul hT8.spec
    hTS ρT hρT hFa hneu U ht ℓ hFe hpar he hc0 hc
  have hUS : W.UnitSpinorAt Ch ρe U (termOf R laws t ℓ) ((treeVertices R.slotAct t ℓ).map TreeVertex.positions)
      (blkProd (wordProfile V.parity U) bl) :=
    ⟨c, hc0, hc, (hρop U _).symm.trans hop, hn1, bl, hbl, hhom, rfl⟩
  obtain ⟨c', hc0', hc', hop', hn1', bl', hbl', hhom', hFbl'⟩ :=
    unitSpinorAt_spinorOf ρe U (termOf R laws t ℓ) ((treeVertices R.slotAct t ℓ).map TreeVertex.positions) ⟨_, hUS⟩
  -- the group of a vertex
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hpos
  obtain ⟨n, hn, rfl⟩ := List.getElem_of_mem hx
  have hvp : VerificationData.vertexPositions t ℓ n = (treeVertices R.slotAct t ℓ)[n].positions := by
    simp [VerificationData.vertexPositions, List.getElem?_eq_getElem hn]
  have hBt : Built U.length ((treeVertices R.slotAct t ℓ).map TreeVertex.positions) := by
    have h' := built_treeVertices (act := R.slotAct) ht ℓ
    rwa [List.length_map] at h'
  rw [← hvp]
  have hsorted : (VerificationData.vertexPositions t ℓ n).Pairwise (· < ·) := by
    rw [hvp]
    exact hBt.sorted _ hpos
  have hlt : ∀ q ∈ VerificationData.vertexPositions t ℓ n, q < U.length := by
    rw [hvp]
    exact hBt.lt _ hpos
  -- the normalized marginal at the group is a normalized projection state at `e`
  have hopT : (ρT e).op U (ocut R e.1 (W.bentTree Ch U t ℓ)) = L.complexEmbedding c' •
      Matrix.vecMulVec (fun s => blkProd (wordProfile V.parity U) bl' (wordIdxNats s))
        (Star.star fun s => blkProd (wordProfile V.parity U) bl' (wordIdxNats s)) := by
    rw [hρop, ← hFbl']
    exact hop'
  have hn1'' : nsq V.spin U (blkProd (wordProfile V.parity U) bl') = 1 := by
    rw [← hFbl']
    exact hn1'
  obtain ⟨y, hy, hmarg⟩ := exists_normProj_vertexMarginal hA hW hC hrb hra (hρT e hFe) hpar U ht ℓ hN hc0' bl' hbl'
    hhom' hn1'' hopT n hn
  have hbound : (maskW (V.gensWith proj pass) U (maskOf U.length (VerificationData.vertexPositions t ℓ n))).length ≤
      bound := by
    rw [maskW_maskOf (V.gensWith proj pass) U _ hsorted hlt, hvp]
    exact (List.length_filterMap_le _ _).trans
      ((positions_length_le_couponArityBound R.slotAct ht ℓ _ (List.getElem_mem hn)).trans hB)
  obtain ⟨b₀, hm, hs, hcol, -, hnsq⟩ := T.block_of_normProj hW hρT hFe hbound hy
  refine ⟨ι (Fin.castAdd _ b₀), (T.atMask_eq_true_iff ι e _).mpr ⟨b₀, rfl, hm⟩, ?_⟩
  rw [treeSpinorAt_eq ρe U rfl t ℓ]
  show V.IsMarginalBlock proj pass U _ (W.spinorOf Ch ρe U (termOf R laws t ℓ)
    ((treeVertices R.slotAct t ℓ).map TreeVertex.positions)) _
  rw [hFbl']
  refine V.isMarginalBlock_of_marginal hsorted hlt ?_ ?_ ?_
  · rw [hsites, T.fitSites_castAdd, hs, maskW_maskOf (V.gensWith proj pass) U _ hsorted hlt]
    exact map_getElem?_eq_filterMap U _ hlt
  · rw [hsites, hcoeff, T.fitSites_castAdd, T.fitCoeff_castAdd, hs]
    exact hnsq
  · rw [hmarg]
    congr 2
    funext s
    rw [hcoeff, T.fitCoeff_castAdd]
    exact (hcol s).symm

end RecordDatum.WholeLifts

end SymPlGH.Evaluation.Odd.Record
