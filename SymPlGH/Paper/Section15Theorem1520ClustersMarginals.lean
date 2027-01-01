module

public import SymPlGH.Paper.Section15Theorem1520ClustersForm
public import SymPlGH.Paper.Section15Theorem1520BoundaryList
public import SymPlGH.Evaluation.Odd.Record.Atom.AtomBlockIndices
public import SymPlGH.Evaluation.Odd.Record.HullPrintedForm

/-!
# The vector of every cluster is a stored block (Theorem 15.20, Step 6)

For a state on a word of pieces whose term factors through the hull of every nonempty group of a built family, its
bent density at an atom is a product of homogeneous unit blocks on the groups (`exists_blockForm_bentHulls`). The
marginal at each group is a normalized projection state on the word of the group, hence the density of a block stored
at the atom when the group has at most `bound` positions (`StoredTable.block_of_normProj`): every group has a block of
the table at the atom reading the marginal of the unit spinor (`exists_atMask_marginal_hulls`). The masked indices
read the marginals (`maskedIdx_hulls`), and the density of the unit spinor is the density of the product of the
stored blocks at these indices (`density_eq_printedProd_hulls`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured
open Matrix Bend RecordDatum HullProduct

namespace RecordDatum.WholeLifts

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {W : R.WholeLifts laws}
variable {V : VerShared R laws} {rd : R.PieceReaders V.base} {Ch : W.LocalCharts rd}
  {proj : R.LetterProjections V.base} {pass : R.Passages V.base}
variable {q : ℕ} {CL : RecordCodeLegs R laws q} {X : LegGens R q} {par : W.Atom → Fin V.pieces → ℕ → ZMod 2}
  {ρT : ∀ e : W.Atom, W.AtomReading Ch.ty V.spin (par e) e} {bound : ℕ} {F : W.Atom → Prop}

/-- **Every group of a state nonzero at an atom has a marginal block stored at the atom** (Theorem 15.20, Step 6):
for a state `t` of top label `1` on `U`, of any shape, whose term factors through the hull of every nonempty group of a
built family `ps` of groups of at most `bound` positions, its term cut by a central idempotent `z` above `e` fixed by
the readers and surviving the cut by `e`, at every group the stored block at `e` of the normalized marginal of the unit
spinor of the state at `e` reads that marginal. -/
theorem exists_atMask_marginal_hulls (hA : W.CarriesActual CL X Ch) (hW : W.Laws) (hC : Ch.Laws)
    (hRd : W.ReaderLaws rd) (hrb : ∀ a, R.OBimod laws (rd a))
    (hri : ∀ a, ocomp laws (rd a) (rd a) = rd a) (hra : ∀ a, oadj laws (rd a) = rd a)
    (snake : R.Snake) (hb : R.StandardBends)
    (hlsupp : ∀ (a : Fin V.pieces) (e : W.Atom), W.reach rd a e ≠ none → R.prod e.1 (Ch.leftSupp a) = e.1)
    (hT8 : TransportFacts Ch) (hTS : W.TransportStateLaws Ch) (T : W.StoredTable CL X Ch V.spin par ρT bound F)
    (hρT : ∀ e, F e → (ρT e).Laws)
    (hFa : ∀ (L' : List (Fin V.pieces)) {k k' : W.Atom}, F k → W.trm rd k L' = some k' → F k')
    (ι : Fin T.fitCount ≃ Fin V.blockCount)
    (hsites : ∀ b, V.blockSites (ι b) = T.fitSites b) (hcoeff : ∀ b, V.blockCoeff (ι b) = T.fitCoeff b)
    (hneu : ∀ (M : List (Fin V.pieces)) (t' : Expr R.signature [] (M.map V.base)) ℓ',
      W.NeutralMap (U := []) (W.bentTree Ch M t' ℓ'))
    {e e' : W.Atom} (hFe : F e) (hpar : par e = V.parity)
    (ρe : W.AtomReading Ch.ty V.spin V.parity e)
    (hρop : ∀ (U : List (Fin V.pieces)) (x : R.OMap [] (W.wword (U.map Ch.ty))), (ρT e).op U x = ρe.op U x)
    (U : List (Fin V.pieces)) (t : Expr R.signature [] (U.map V.base))
    (ℓ : Expr.Labels R.Perms R.readerCount t) (htm : R.topLabel t ℓ = 1) (ps : List (List ℕ))
    (hBps : Built U.length ps) (hps : ∀ q ∈ ps, q ≠ [] → HullFactAny laws t ℓ (lo q) (len q))
    (hbd : ∀ q ∈ ps, q.length ≤ bound) {z : R.Reg → L.K} (hzC : R.IsCentral z)
    (hez : R.prod e.1 z = e.1)
    (hfix : ocomp laws (readerWord laws rd U) (ocut R z (termOf R laws t ℓ)) = ocut R z (termOf R laws t ℓ))
    (he : W.trm rd e U = some e') (hT0 : ocut R e.1 (termOf R laws t ℓ) ≠ 0) :
    W.UnitSpinorAt Ch ρe U (termOf R laws t ℓ) ps (W.spinorOf Ch ρe U (termOf R laws t ℓ) ps) ∧
    ∀ pos ∈ ps, ∃ b, T.atMask ι e b = true ∧
      V.IsMarginalBlock proj pass U pos (W.spinorOf Ch ρe U (termOf R laws t ℓ) ps) b := by
  have hmul : ∀ (U' : List (Fin V.pieces)) {x y : R.OMap [] (W.wword (U'.map Ch.ty))}, R.OBimod laws x →
      R.OBimod laws y → W.act Ch U' (W.stateMul (U'.map Ch.ty) x y) = ocomp laws (W.act Ch U' x) (W.act Ch U' y) :=
    fun U' _ _ hx hy => act_stateMul hW hC U' hx hy
  have hN := hneu U t ℓ
  obtain ⟨c, hcpos, hc, -⟩ := treeDensity_eq_smul_act hW hC hRd hrb hri hra snake hb hlsupp (ρT e) (hρT e hFe) U ℓ
    hN htm hzC hez hfix he hT0
  have hc0 : c ≠ 0 := by
    rintro rfl
    obtain ⟨r, hr, hr'⟩ := hcpos
    rw [map_zero] at hr'
    exact hr.ne' (Complex.ofReal_eq_zero.mp hr'.symm)
  obtain ⟨bl, hbl, hhom, hn1, hop⟩ := exists_blockForm_bentHulls hA hW hC hRd hrb hri hra snake hb hlsupp hmul
    hT8.spec hTS ρT hρT hFa hneu U t ℓ ps hBps hps hFe hpar he hc0 hc
  have hUS : W.UnitSpinorAt Ch ρe U (termOf R laws t ℓ) ps (blkProd (wordProfile V.parity U) bl) :=
    ⟨c, hc0, hc, (hρop U _).symm.trans hop, hn1, bl, hbl, hhom, rfl⟩
  have hUS' := unitSpinorAt_spinorOf ρe U (termOf R laws t ℓ) ps ⟨_, hUS⟩
  refine ⟨hUS', fun pos hpos => ?_⟩
  obtain ⟨c', hc0', hc', hop', hn1', bl', hbl', hhom', hFbl'⟩ := hUS'
  have hcc : c' = c := smul_left_injective L.K (VerificationInput.ocut_oid_nil_ne_zero laws e.2.2.2.2.1)
    (hc'.symm.trans hc)
  subst hcc
  have hsorted : pos.Pairwise (· < ·) := hBps.sorted _ hpos
  have hlt : ∀ q ∈ pos, q < U.length := hBps.lt _ hpos
  have hopT : (ρT e).op U (ocut R e.1 (W.bentTree Ch U t ℓ)) = L.complexEmbedding c' •
      Matrix.vecMulVec (fun s => blkProd (wordProfile V.parity U) bl' (wordIdxNats s))
        (Star.star fun s => blkProd (wordProfile V.parity U) bl' (wordIdxNats s)) := by
    rw [hρop, ← hFbl']
    exact hop'
  have hn1'' : nsq V.spin U (blkProd (wordProfile V.parity U) bl') = 1 := by
    rw [← hFbl']
    exact hn1'
  obtain ⟨B, hB, hBpos⟩ : ∃ B ∈ bl', B.2 = pos := by
    rw [← hbl'] at hpos
    obtain ⟨B, hB, h⟩ := List.mem_map.mp hpos
    exact ⟨B, hB, h⟩
  obtain ⟨fB, pB⟩ := B
  simp only at hBpos
  subst hBpos
  obtain ⟨y, hy, hmarg⟩ := exists_normProj_marginal (proj := proj) (pass := pass) hA hW (hρT e hFe) hpar U hBps
    (bentTree_mem_actDiag hA hW hC hrb hra U t ℓ hN e) hc0' (blkProd (wordProfile V.parity U) bl') hopT hn1'' bl'
    hbl' hhom' (fun _ => rfl) hB
  have hbound : (maskW (V.gensWith proj pass) U (maskOf U.length pB)).length ≤ bound :=
    (SymPlGH.Paper.EntryForm.length_maskW_maskOf_le (G := V.gensWith proj pass) U pB).trans (hbd _ hpos)
  obtain ⟨b₀, hm, hs, hcol, -, hnsq⟩ := T.block_of_normProj hW hρT hFe hbound hy
  refine ⟨ι (Fin.castAdd _ b₀), (T.atMask_eq_true_iff ι e _).mpr ⟨b₀, rfl, hm⟩, ?_⟩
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
