module

public import SymPlGH.Evaluation.Odd.Record.HullCapForm
public import SymPlGH.Evaluation.Odd.Record.BlockIndexDensities
public import SymPlGH.Evaluation.Odd.Record.Cap.CapWindowOverlap

/-!
# The density of a state at an atom is the density of the product of its printed blocks

Theorem 15.20 (the density is the product of pure densities on the groups of external positions of the individual
vertices; the table is read in an algebraic realisation, and the homogeneous representative of each nonzero pure ray
is chosen after it), Lemma 15.24.

Let `F` be a product of homogeneous blocks on a built family of groups with `‖F‖² = 1`, and at every group let a stored
unit block read the marginal of `F` (`IsMarginalBlock`). Then every block of `F` is a nonzero multiple of the stored
block of its group, so `F` is a multiple of the product `F_J` of the stored blocks (`exists_mul_tableProduct`), and
both have squared norm one: the densities of `F` and `F_J` agree (`density_eq_of_marginalBlocks`). So a unit spinor of
the bent density of a state at an atom may be replaced by the product of the stored blocks of its groups
(`unitSpinorAt_printedProd`), in particular at blocks of test code `2` (`unitSpinorAt_printedProd_of_codes`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open PlanarCounting.Statement (ExactFieldPresentation)
open Matrix Bend HullProduct
open SymPlGH.Evaluation.Odd.Overlap (siteAdj)

namespace VerShared

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} (V : VerShared R laws)
  {proj : R.LetterProjections V.base} {pass : R.Passages V.base}

/-- **The product of the stored blocks of the groups** `ps` at the block numbers `J`. -/
def printedProd (U : List (Fin V.pieces)) (ps : List (List ℕ)) (J : List ℕ → Fin V.blockCount) : List ℕ → ℂ :=
  blkProd (wordProfile V.parity U) (ps.map fun pos => (V.blockCoeff (J pos), pos))

/-- **The product of the stored blocks of the groups has squared norm one and homogeneous blocks**, when the stored
blocks read the groups of a spinor of squared norm one in block form. -/
theorem printedProd_props (U : List (Fin V.pieces)) {ps : List (List ℕ)} (hB : Built U.length ps)
    {F : List ℕ → ℂ} (hBF : BlockForm V.spin V.parity U ps F) (hn1 : nsq V.spin U F = 1)
    (J : List ℕ → Fin V.blockCount) (hJ : ∀ pos ∈ ps, V.IsMarginalBlock proj pass U pos F (J pos)) :
    nsq V.spin U (V.printedProd U ps J) = 1 ∧
      ∀ B ∈ ps.map (fun pos => (V.blockCoeff (J pos), pos)), HomogAt V.spin V.parity U B.2 B.1 := by
  have hletters : ∀ pos ∈ ps, lettersAt (G := V.gensWith proj pass) U pos = V.blockSites (J pos) :=
    fun pos hpos => V.lettersAt_eq_of_fit proj pass U _ _ (hJ pos hpos).1
  have hhomtl : ∀ T ∈ ps.map (fun pos => (V.blockCoeff (J pos), pos)), HomogAt V.spin V.parity U T.2 T.1 :=
    fun T hT => by
      obtain ⟨pos, hpos, rfl⟩ := List.mem_map.mp hT
      exact V.homogAt_of_marginal U hB hBF hn1 hpos (hJ pos hpos)
  refine ⟨?_, hhomtl⟩
  refine nsq_blkProd_of_unit (G := V.gensWith proj pass) V.spin_pos hB U rfl _ ?_ hhomtl fun T hT => ?_
  · rw [List.map_map]
    exact List.map_id'' (fun _ => rfl) ps
  · obtain ⟨pos, hpos, rfl⟩ := List.mem_map.mp hT
    show nsq V.spin (lettersAt (G := V.gensWith proj pass) U pos) (V.blockCoeff (J pos)) = 1
    rw [hletters pos hpos]
    exact (hJ pos hpos).2.1

/-- **The density of a spinor in block form whose groups are read by stored unit blocks is the density of the product
of the stored blocks** (Section 15): every block is a nonzero multiple of the stored block of its group, so the spinor
is a multiple of the product of the stored blocks, and both have squared norm one. -/
theorem density_eq_of_blockForm (U : List (Fin V.pieces)) {ps : List (List ℕ)} (hB : Built U.length ps)
    {F : List ℕ → ℂ} (hBF : BlockForm V.spin V.parity U ps F) (hn1 : nsq V.spin U F = 1)
    (J : List ℕ → Fin V.blockCount) (hJ : ∀ pos ∈ ps, V.IsMarginalBlock proj pass U pos F (J pos)) :
    vecMulVec (fun s : WordIdx V.spin U => F (wordIdxNats s))
        (Star.star fun s : WordIdx V.spin U => F (wordIdxNats s)) =
      vecMulVec (fun s : WordIdx V.spin U => V.printedProd U ps J (wordIdxNats s))
        (Star.star fun s : WordIdx V.spin U => V.printedProd U ps J (wordIdxNats s)) := by
  obtain ⟨c₁, bl, hbl, hhom, hF⟩ := hBF
  obtain ⟨s₀, hs₀⟩ := VerificationData.exists_ne_zero_of_nsq_eq_one hn1
  set tl := ps.map fun pos => (V.blockCoeff (J pos), pos) with htl_def
  have hsorted : ∀ pos ∈ ps, pos.Pairwise (· < ·) ∧ ∀ q ∈ pos, q < U.length := fun pos hpos =>
    ⟨hB.sorted pos hpos, hB.lt pos hpos⟩
  have hletters : ∀ pos ∈ ps, lettersAt (G := V.gensWith proj pass) U pos = V.blockSites (J pos) :=
    fun pos hpos => V.lettersAt_eq_of_fit proj pass U _ _ (hJ pos hpos).1
  have hmask : ∀ pos ∈ ps, maskW (V.gensWith proj pass) U (maskOf U.length pos) = V.blockSites (J pos) :=
    fun pos hpos => (maskW_maskOf (V.gensWith proj pass) U _ (hsorted pos hpos).1 (hsorted pos hpos).2).trans
      (hletters pos hpos)
  -- the stored blocks read the groups with maximal pairing
  have htl : List.Forall₂ (fun B T => B.2 = T.2 ∧
      nsq V.spin (maskW (V.gensWith proj pass) U (maskOf U.length B.2)) T.1 = 1 ∧
      (siteAdj (starRingEnd ℂ) (spinorDensity (spin := V.spin) (parity := V.parity)
          (maskW (V.gensWith proj pass) U (maskOf U.length B.2)) fun w => T.1 (wordIdxNats w)) *
        ((VDiag.maskD (V.gensWith proj pass) U (maskOf U.length B.2)).omega *
          spinorDensity (spin := V.spin) (parity := V.parity) U fun s => F (wordIdxNats s))) () () =
      nsq V.spin U F) bl tl := by
    have htl' : tl = bl.map fun B => (V.blockCoeff (J B.2), B.2) := by
      rw [htl_def, ← hbl, List.map_map]
      rfl
    rw [htl', List.forall₂_map_right_iff]
    refine List.forall₂_same.mpr fun B hB' => ?_
    have hpos : B.2 ∈ ps := hbl ▸ List.mem_map_of_mem hB'
    refine ⟨rfl, ?_, (hJ B.2 hpos).2.2⟩
    show nsq V.spin (maskW (V.gensWith proj pass) U (maskOf U.length B.2)) (V.blockCoeff (J B.2)) = 1
    rw [hmask B.2 hpos]
    exact (hJ B.2 hpos).2.1
  obtain ⟨κ, hκ⟩ := exists_mul_tableProduct (G := V.gensWith proj pass) V.spin_pos hB U rfl F s₀ hs₀ c₁ bl hbl
    hhom hF tl htl
  -- the product of the stored blocks has squared norm one
  have hnsq := (V.printedProd_props U hB ⟨c₁, bl, hbl, hhom, hF⟩ hn1 J hJ).1
  have hκκ : κ * Star.star κ = 1 := by
    have e : nsq V.spin U F = nsq V.spin U (fun l => κ * blkProd (wordProfile V.parity U) tl l) := by
      unfold nsq
      exact Finset.sum_congr rfl fun s _ => by rw [hκ s]
    rw [nsq_mul] at e
    have hp : nsq V.spin U (blkProd (wordProfile V.parity U) tl) = 1 := hnsq
    rw [hp, mul_one, hn1] at e
    exact e.symm
  have hfun : (fun s : WordIdx V.spin U => F (wordIdxNats s)) =
      fun s => κ * V.printedProd U ps J (wordIdxNats s) := funext hκ
  rw [hfun]
  ext i j
  simp only [vecMulVec_apply, Pi.star_apply, star_mul']
  calc κ * V.printedProd U ps J (wordIdxNats i) *
        (Star.star κ * Star.star (V.printedProd U ps J (wordIdxNats j)))
      = (κ * Star.star κ) * (V.printedProd U ps J (wordIdxNats i) *
          Star.star (V.printedProd U ps J (wordIdxNats j))) := by ring
    _ = _ := by rw [hκκ, one_mul]

/-- **The density of a product of blocks whose groups are read by stored unit blocks is the density of the product of
the stored blocks** (Section 15). -/
theorem density_eq_of_marginalBlocks (U : List (Fin V.pieces)) {ps : List (List ℕ)} (hB : Built U.length ps)
    (bl : List ((List ℕ → ℂ) × List ℕ)) (hbl : bl.map Prod.snd = ps)
    (hhom : ∀ B ∈ bl, HomogAt V.spin V.parity U B.2 B.1) {F : List ℕ → ℂ}
    (hF : F = blkProd (wordProfile V.parity U) bl) (hn1 : nsq V.spin U F = 1) (J : List ℕ → Fin V.blockCount)
    (hJ : ∀ pos ∈ ps, V.IsMarginalBlock proj pass U pos F (J pos)) :
    vecMulVec (fun s : WordIdx V.spin U => F (wordIdxNats s))
        (Star.star fun s : WordIdx V.spin U => F (wordIdxNats s)) =
      vecMulVec (fun s : WordIdx V.spin U => V.printedProd U ps J (wordIdxNats s))
        (Star.star fun s : WordIdx V.spin U => V.printedProd U ps J (wordIdxNats s)) :=
  V.density_eq_of_blockForm U hB ⟨1, bl, hbl, hhom, fun s => by rw [one_mul, hF]⟩ hn1 J hJ

end VerShared

namespace RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}

namespace WholeLifts

variable {W : R.WholeLifts laws} {q : ℕ} {CL : RecordCodeLegs R laws q} {X : LegGens R q}
variable {V : VerShared R laws} {proj : R.LetterProjections V.base} {pass : R.Passages V.base}
  {rd : R.PieceReaders V.base} {Ch : W.LocalCharts rd}

/-- **The density of a state at an atom with printed blocks, transported along a path, is the density of the product
of the transported blocks** (Section 15): let `x` be a state at `e` with unit trace `c ≠ 0`, `c⁻¹ x` a
normalized projection state, operator `c F F^*` with `F` a product of homogeneous blocks at the groups `ps`, the stored
blocks `J` reading the groups, and placed hull projections fixing `x` at every nonempty group. If the inverse transport
along a path from `e` to `k` keeps states and normalized projection states, scalars, products of states, the cut
placements and the marginal diagrams, and carries every state read as the density of the stored block `J pos` of a
group to one read as the density of the stored unit block `τ (J pos)` on the same pieces, then the operator at `k` of
the transported state is `c` times the density of the product of the stored blocks `τ (J pos)`: the transported hull
projections give a block form at `k` (`blockForm_of_placedFixes`), the transported marginals are read by the blocks
`τ (J pos)`, and the density is the density of their product (`density_eq_of_blockForm`). -/
theorem op_transportPathInv_printed (hW : W.Laws) {e k : W.Atom}
    {ρe : W.AtomReading Ch.ty V.spin V.parity e} {ρk : W.AtomReading Ch.ty V.spin V.parity k}
    (hρe : ρe.Laws) (hρk : ρk.Laws) (Lp : List (Fin V.pieces)) (τ : Fin V.blockCount → Fin V.blockCount)
    (htrN : ∀ {M : List (Fin V.pieces)} {z : R.OMap [] (W.wword (M.map Ch.ty))}, W.NeutralAt e (U := []) z →
      W.NeutralAt k (U := []) (W.transportPathInv Ch Lp (U := []) z))
    (htrNP : ∀ {M : List (Fin V.pieces)} {z : R.OMap [] (W.wword (M.map Ch.ty))}, W.NormProj CL X Ch e M z →
      W.NormProj CL X Ch k M (W.transportPathInv Ch Lp (U := []) z))
    (htrSmul : ∀ {M : List (Fin V.pieces)} (a : L.K) (z : R.OMap [] (W.wword (M.map Ch.ty))),
      W.transportPathInv Ch Lp (U := []) (a • z) = a • W.transportPathInv Ch Lp (U := []) z)
    (htrMul : ∀ {M : List (Fin V.pieces)} {z z' : R.OMap [] (W.wword (M.map Ch.ty))}, W.NeutralAt e (U := []) z →
      W.NeutralAt e (U := []) z' → W.transportPathInv Ch Lp (U := []) (W.stateMul _ z z') =
        W.stateMul _ (W.transportPathInv Ch Lp (U := []) z) (W.transportPathInv Ch Lp (U := []) z'))
    (hPN : ∀ (Lw Mw Rw : List (Fin V.pieces)) {y : R.OMap [] (W.wword (Mw.map Ch.ty))}, W.NeutralAt e (U := []) y →
      W.NeutralAt e (U := []) (ocut R e.1 (W.placeMidP Ch.ty Lw Mw Rw y)))
    (htrPlace : ∀ (Lw Mw Rw : List (Fin V.pieces)) {y : R.OMap [] (W.wword (Mw.map Ch.ty))},
      W.NeutralAt e (U := []) y →
        W.transportPathInv Ch Lp (U := []) (ocut R e.1 (W.placeMidP Ch.ty Lw Mw Rw y)) =
          ocut R k.1 (W.placeMidP Ch.ty Lw Mw Rw (W.transportPathInv Ch Lp (U := []) y)))
    (htrMarg : ∀ (U : List (Fin V.pieces)) (m : List Bool) {z : R.OMap [] (W.wword (U.map Ch.ty))},
      W.NeutralAt e (U := []) z →
        W.transportPathInv Ch Lp (U := [])
            (ocomp laws ((Diag.maskDR (V.gensWith proj pass) Ch.ty U m).phys e.1) z) =
          ocomp laws ((Diag.maskDR (V.gensWith proj pass) Ch.ty U m).phys k.1) (W.transportPathInv Ch Lp (U := []) z))
    (U : List (Fin V.pieces)) {x : R.OMap [] (W.wword (U.map Ch.ty))} (hx : W.NeutralAt e (U := []) x)
    {c : L.K} (hc0 : c ≠ 0) (hNP : W.NormProj CL X Ch e U (c⁻¹ • x)) {ps : List (List ℕ)} (hB : Built U.length ps)
    {F : List ℕ → ℂ} (hop : ρe.op U x = L.complexEmbedding c •
      vecMulVec (fun s => F (wordIdxNats s)) (Star.star fun s => F (wordIdxNats s)))
    (hn1 : nsq V.spin U F = 1) (bl : List ((List ℕ → ℂ) × List ℕ)) (hbl : bl.map Prod.snd = ps)
    (hhom : ∀ B ∈ bl, HomogAt V.spin V.parity U B.2 B.1) (hFbl : F = blkProd (wordProfile V.parity U) bl)
    (J : List ℕ → Fin V.blockCount) (hJ : ∀ pos ∈ ps, V.IsMarginalBlock proj pass U pos F (J pos))
    (hτ : ∀ pos ∈ ps, ∀ (M : List (Fin V.pieces)), M = V.blockSites (J pos) →
      ∀ {s : R.OMap [] (W.wword (M.map Ch.ty))}, W.NeutralAt e (U := []) s →
        ρe.op M s = vecMulVec (fun w => V.blockCoeff (J pos) (wordIdxNats w))
          (Star.star fun w => V.blockCoeff (J pos) (wordIdxNats w)) →
          ρk.op M (W.transportPathInv Ch Lp (U := []) s) =
            vecMulVec (fun w => V.blockCoeff (τ (J pos)) (wordIdxNats w))
              (Star.star fun w => V.blockCoeff (τ (J pos)) (wordIdxNats w)))
    (hτsites : ∀ pos ∈ ps, V.blockSites (τ (J pos)) = V.blockSites (J pos))
    (hτunit : ∀ pos ∈ ps, nsq V.spin (V.blockSites (τ (J pos))) (V.blockCoeff (τ (J pos))) = 1)
    (hfixes : ∀ q ∈ ps, q ≠ [] → ∃ (Lw Mw Rw : List (Fin V.pieces)) (hLMR : U = Lw ++ Mw ++ Rw)
      (y : R.OMap [] (W.wword (Mw.map Ch.ty))) (cB : L.K), Lw.length = lo q ∧ Mw.length = len q ∧
        W.NormProj CL X Ch e Mw y ∧ cB ≠ 0 ∧
        W.stateMul ((Lw ++ Mw ++ Rw).map Ch.ty) (ocut R e.1 (W.placeMidP Ch.ty Lw Mw Rw (cB • y)))
          (hLMR ▸ x) = cB • (hLMR ▸ x)) :
    ρk.op U (W.transportPathInv Ch Lp (U := []) x) = L.complexEmbedding c •
      vecMulVec (fun s => V.printedProd U ps (fun pos => τ (J pos)) (wordIdxNats s))
        (Star.star fun s => V.printedProd U ps (fun pos => τ (J pos)) (wordIdxNats s)) := by
  classical
  have hcι : L.complexEmbedding c ≠ 0 := (map_ne_zero _).mpr hc0
  -- the transported state, with the type of a state of the word
  obtain ⟨x', hx'⟩ : ∃ x' : R.OMap [] (W.wword (U.map Ch.ty)), W.transportPathInv Ch Lp (U := []) x = x' :=
    ⟨_, rfl⟩
  rw [hx']
  have hxN' : W.NeutralAt k (U := []) x' := by
    have h := htrN hx
    rwa [hx'] at h
  have hNP' : W.NormProj CL X Ch k U (c⁻¹ • x') := by
    have h := htrNP hNP
    rwa [htrSmul, hx'] at h
  obtain ⟨hopG, -, hnG⟩ := op_normProj hW hρk hNP'
  set G := W.storedCol Ch ρk U (c⁻¹ • x') with hG_def
  have hGfun : (fun s : WordIdx V.spin U => spinorFun G (wordIdxNats s)) = G := funext (spinorFun_wordIdxNats G)
  have hopx' : ρk.op U x' = L.complexEmbedding c • vecMulVec G (Star.star G) := by
    have e1 : x' = c • (c⁻¹ • x') := by rw [smul_smul, mul_inv_cancel₀ hc0, one_smul]
    exact (congrArg (ρk.op U) e1).trans ((AtomReading.op_smul ρk U c _).trans (congrArg _ hopG))
  have hnG' : nsq V.spin U (spinorFun G) = 1 := by
    unfold nsq
    rw [← hnG]
    exact Finset.sum_congr rfl fun s _ => by rw [spinorFun_wordIdxNats]
  obtain ⟨s₀, hs₀⟩ := VerificationData.exists_ne_zero_of_nsq_eq_one hnG'
  -- the transported hull projections fix the transported state
  have hfixes' : ∀ q ∈ ps, q ≠ [] → ∃ (Lw Mw Rw : List (Fin V.pieces)) (hLMR : U = Lw ++ Mw ++ Rw)
      (y : R.OMap [] (W.wword (Mw.map Ch.ty))) (cB : L.K), Lw.length = lo q ∧ Mw.length = len q ∧
        W.NormProj CL X Ch k Mw y ∧ cB ≠ 0 ∧
        W.stateMul ((Lw ++ Mw ++ Rw).map Ch.ty) (ocut R k.1 (W.placeMidP Ch.ty Lw Mw Rw (cB • y)))
          (hLMR ▸ x') = cB • (hLMR ▸ x') := by
    intro q hq hq0
    obtain ⟨Lw, Mw, Rw, hLMR, y, cB, h1, h2, hy, hcB, hfix⟩ := hfixes q hq hq0
    obtain ⟨y', hy'⟩ : ∃ y' : R.OMap [] (W.wword (Mw.map Ch.ty)), W.transportPathInv Ch Lp (U := []) y = y' :=
      ⟨_, rfl⟩
    have hNPy : W.NormProj CL X Ch k Mw y' := by
      have h := htrNP hy
      rwa [hy'] at h
    refine ⟨Lw, Mw, Rw, hLMR, y', cB, h1, h2, hNPy, hcB, ?_⟩
    subst hLMR
    change W.stateMul _ (ocut R e.1 (W.placeMidP Ch.ty Lw Mw Rw (cB • y))) x = cB • x at hfix
    change W.stateMul _ (ocut R k.1 (W.placeMidP Ch.ty Lw Mw Rw (cB • y'))) x' = cB • x'
    have hyN := hy.neutralAt
    have hcyN : W.NeutralAt e (U := []) (cB • y) :=
      ⟨neutralMap_smul _ hyN.1, (ocut_smul _ _ _).trans (congrArg (cB • ·) hyN.2)⟩
    have hP : W.transportPathInv Ch Lp (U := []) (ocut R e.1 (W.placeMidP Ch.ty Lw Mw Rw (cB • y))) =
        ocut R k.1 (W.placeMidP Ch.ty Lw Mw Rw (cB • y')) :=
      (htrPlace Lw Mw Rw hcyN).trans (congrArg (fun t => ocut R k.1 (W.placeMidP Ch.ty Lw Mw Rw t))
        ((htrSmul cB y).trans (congrArg (cB • ·) hy')))
    have h := congrArg (W.transportPathInv Ch Lp (U := [])) hfix
    have hL : W.transportPathInv Ch Lp (U := [])
        (W.stateMul _ (ocut R e.1 (W.placeMidP Ch.ty Lw Mw Rw (cB • y))) x) =
        W.stateMul _ (ocut R k.1 (W.placeMidP Ch.ty Lw Mw Rw (cB • y'))) x' :=
      (htrMul (hPN Lw Mw Rw hcyN) hx).trans (by rw [hP, hx'])
    have hR : W.transportPathInv Ch Lp (U := []) (cB • x) = cB • x' := (htrSmul cB x).trans (congrArg (cB • ·) hx')
    exact hL.symm.trans (h.trans hR)
  -- the block form at `k`
  have hBF := blockForm_of_placedFixes hW hρk hB U rfl hxN' hcι G hopx' s₀
    (by rw [← spinorFun_wordIdxNats G s₀]; exact hs₀) hfixes'
  -- the transported marginals are read by the transported blocks
  have hsorted : ∀ pos ∈ ps, pos.Pairwise (· < ·) ∧ ∀ q ∈ pos, q < U.length := fun pos hpos =>
    ⟨hB.sorted pos hpos, hB.lt pos hpos⟩
  have hmask : ∀ pos ∈ ps, maskW (V.gensWith proj pass) U (maskOf U.length pos) = V.blockSites (J pos) :=
    fun pos hpos => (maskW_maskOf (V.gensWith proj pass) U _ (hsorted pos hpos).1 (hsorted pos hpos).2).trans
      (V.lettersAt_eq_of_fit proj pass U _ _ (hJ pos hpos).1)
  have hdensF : spinorDensity (spin := V.spin) (parity := V.parity) U (fun s => F (wordIdxNats s)) =
      spinorDensity (spin := V.spin) (parity := V.parity) U (fun s => V.printedProd U ps J (wordIdxNats s)) := by
    rw [VerificationData.spinorDensity_eq_opCoordsOf, VerificationData.spinorDensity_eq_opCoordsOf,
      V.density_eq_of_marginalBlocks U hB bl hbl hhom hFbl hn1 J hJ]
  obtain ⟨-, hhomJ⟩ := V.printedProd_props U hB ⟨1, bl, hbl, hhom, fun s => by rw [one_mul, hFbl]⟩ hn1 J hJ
  have hxN1 : W.NeutralAt e (U := []) (c⁻¹ • x) :=
    ⟨neutralMap_smul _ hx.1, (ocut_smul _ _ _).trans (congrArg (c⁻¹ • ·) hx.2)⟩
  have hxN1' : W.NeutralAt k (U := []) (c⁻¹ • x') :=
    ⟨neutralMap_smul _ hxN'.1, (ocut_smul _ _ _).trans (congrArg (c⁻¹ • ·) hxN'.2)⟩
  have hωx : ρe.omega [] U (cplx (c⁻¹ • x)) =
      spinorDensity (spin := V.spin) (parity := V.parity) U (fun s => F (wordIdxNats s)) := by
    have hop1 : ρe.op U (c⁻¹ • x) =
        vecMulVec (fun s => F (wordIdxNats s)) (Star.star fun s => F (wordIdxNats s)) := by
      rw [AtomReading.op_smul, hop, smul_smul, map_inv₀, inv_mul_cancel₀ hcι, one_smul]
    rw [← ρe.opCoords_op U _, hop1, ← VerificationData.spinorDensity_eq_opCoordsOf]
  have hωx' : ρk.omega [] U (cplx (c⁻¹ • x')) =
      spinorDensity (spin := V.spin) (parity := V.parity) U (fun s => spinorFun G (wordIdxNats s)) := by
    rw [← ρk.opCoords_op U _, hopG, hGfun, ← VerificationData.spinorDensity_eq_opCoordsOf]
  have hmarg : ∀ pos ∈ ps, V.IsMarginalBlock proj pass U pos (spinorFun G) (τ (J pos)) := by
    intro pos hpos
    have hDN : W.NeutralAt e ((Diag.maskDR (V.gensWith proj pass) Ch.ty U (maskOf U.length pos)).phys e.1) :=
      neutralAt_phys hW _
    have hDNk : W.NeutralAt k ((Diag.maskDR (V.gensWith proj pass) Ch.ty U (maskOf U.length pos)).phys k.1) :=
      neutralAt_phys hW _
    have hzN : W.NeutralAt e (U := [])
        (ocomp laws ((Diag.maskDR (V.gensWith proj pass) Ch.ty U (maskOf U.length pos)).phys e.1) (c⁻¹ • x)) :=
      ⟨neutralMap_ocomp hW hxN1.1 hDN.1, (ocut_ocomp laws _ _ _).trans (congrArg (fun g => ocomp laws g _) hDN.2)⟩
    -- the marginal at `e` is read as the density of the stored block of the group
    obtain ⟨tl₁, tl₂, htl⟩ : ∃ tl₁ tl₂, ps.map (fun pos => (V.blockCoeff (J pos), pos)) =
        tl₁ ++ (V.blockCoeff (J pos), pos) :: tl₂ :=
      List.append_of_mem (List.mem_map_of_mem hpos)
    have hωz : ρe.omega [] (maskW (V.gensWith proj pass) U (maskOf U.length pos))
        (cplx (ocomp laws ((Diag.maskDR (V.gensWith proj pass) Ch.ty U (maskOf U.length pos)).phys e.1) (c⁻¹ • x))) =
        spinorDensity (spin := V.spin) (parity := V.parity) (maskW (V.gensWith proj pass) U (maskOf U.length pos))
          (fun t => V.blockCoeff (J pos) (wordIdxNats t)) := by
      have h1 := (hρe.omega_comp (U := []) (V := U) (X := maskW (V.gensWith proj pass) U (maskOf U.length pos))
        _ _ hxN1 hDN).trans (congrArg₂ (· * ·) ((AtomReading.omega_phys hW hρe _).trans
          (omega_maskDR (V.gensWith proj pass) Ch.ty U (maskOf U.length pos))) hωx)
      have hblk := maskD_density_blkProd (G := V.gensWith proj pass) V.spin_pos hB U rfl tl₁ tl₂
        (V.blockCoeff (J pos), pos) (by rw [← htl, List.map_map]; exact List.map_id'' (fun _ => rfl) ps)
        (by rw [← htl]; exact hhomJ)
      have hprod : ((tl₁ ++ tl₂).map fun B => nsq V.spin (lettersAt (G := V.gensWith proj pass) U B.2) B.1).prod
          = 1 := by
        refine List.prod_eq_one fun r hr => ?_
        obtain ⟨B, hB', rfl⟩ := List.mem_map.mp hr
        have hBm : B ∈ ps.map (fun pos => (V.blockCoeff (J pos), pos)) := by
          rw [htl]
          rcases List.mem_append.mp hB' with h | h
          · exact List.mem_append_left _ h
          · exact List.mem_append_right _ (List.mem_cons_of_mem _ h)
        obtain ⟨pos', hpos', rfl⟩ := List.mem_map.mp hBm
        show nsq V.spin (lettersAt (G := V.gensWith proj pass) U pos') (V.blockCoeff (J pos')) = 1
        rw [V.lettersAt_eq_of_fit proj pass U _ _ (hJ pos' hpos').1]
        exact (hJ pos' hpos').2.1
      refine h1.trans ?_
      rw [hdensF]
      unfold VerShared.printedProd
      rw [htl, hblk, hprod, one_smul]
    have hopz : ρe.op (maskW (V.gensWith proj pass) U (maskOf U.length pos))
        (ocomp laws ((Diag.maskDR (V.gensWith proj pass) Ch.ty U (maskOf U.length pos)).phys e.1) (c⁻¹ • x)) =
        vecMulVec (fun w => V.blockCoeff (J pos) (wordIdxNats w))
          (Star.star fun w => V.blockCoeff (J pos) (wordIdxNats w)) := by
      have e2 : opOf (parity := V.parity) (maskW (V.gensWith proj pass) U (maskOf U.length pos))
          (spinorDensity (spin := V.spin) (parity := V.parity) (maskW (V.gensWith proj pass) U (maskOf U.length pos))
            (fun t => V.blockCoeff (J pos) (wordIdxNats t))) =
          vecMulVec (fun w => V.blockCoeff (J pos) (wordIdxNats w))
            (Star.star fun w => V.blockCoeff (J pos) (wordIdxNats w)) := by
        rw [VerificationData.spinorDensity_eq_opCoordsOf, opOf_opCoordsOf]
      exact (congrArg (opOf (parity := V.parity) _) hωz).trans e2
    have hopτ := hτ pos hpos _ (hmask pos hpos) hzN hopz
    -- the transported marginal is the marginal of the transported state
    have hτz : W.transportPathInv Ch Lp (U := [])
        (ocomp laws ((Diag.maskDR (V.gensWith proj pass) Ch.ty U (maskOf U.length pos)).phys e.1) (c⁻¹ • x)) =
        ocomp laws ((Diag.maskDR (V.gensWith proj pass) Ch.ty U (maskOf U.length pos)).phys k.1) (c⁻¹ • x') :=
      (htrMarg U (maskOf U.length pos) hxN1).trans
        (congrArg (ocomp laws ((Diag.maskDR (V.gensWith proj pass) Ch.ty U (maskOf U.length pos)).phys k.1))
          ((htrSmul c⁻¹ x).trans (congrArg (c⁻¹ • ·) hx')))
    have hopτ' : ρk.op (maskW (V.gensWith proj pass) U (maskOf U.length pos))
        (ocomp laws ((Diag.maskDR (V.gensWith proj pass) Ch.ty U (maskOf U.length pos)).phys k.1) (c⁻¹ • x')) =
        vecMulVec (fun w => V.blockCoeff (τ (J pos)) (wordIdxNats w))
          (Star.star fun w => V.blockCoeff (τ (J pos)) (wordIdxNats w)) :=
      (congrArg (ρk.op _) hτz).symm.trans hopτ
    have hωτ : (VDiag.maskD (V.gensWith proj pass) U (maskOf U.length pos)).omega *
        spinorDensity (spin := V.spin) (parity := V.parity) U (fun s => spinorFun G (wordIdxNats s)) =
        spinorDensity (spin := V.spin) (parity := V.parity) (maskW (V.gensWith proj pass) U (maskOf U.length pos))
          (fun t => V.blockCoeff (τ (J pos)) (wordIdxNats t)) := by
      have h1 := (hρk.omega_comp (U := []) (V := U) (X := maskW (V.gensWith proj pass) U (maskOf U.length pos))
        _ _ hxN1' hDNk).trans (congrArg₂ (· * ·) ((AtomReading.omega_phys hW hρk _).trans
          (omega_maskDR (V.gensWith proj pass) Ch.ty U (maskOf U.length pos))) hωx')
      exact h1.symm.trans ((ρk.opCoords_op _ _).symm.trans
        ((congrArg (VerificationData.opCoordsOf V.parity _) hopτ').trans
          (VerificationData.spinorDensity_eq_opCoordsOf _ _).symm))
    refine ⟨?_, hτunit pos hpos, ?_⟩
    · rw [hτsites pos hpos]
      exact (hJ pos hpos).1
    · unfold VerShared.margPair
      rw [hωτ, hnG', pairing_spinorDensity (G := V.gensWith proj pass)]
      have hu : ∑ w : WordIdx V.spin (maskW (V.gensWith proj pass) U (maskOf U.length pos)),
          Star.star (V.blockCoeff (τ (J pos)) (wordIdxNats w)) * V.blockCoeff (τ (J pos)) (wordIdxNats w) = 1 := by
        have h := hτunit pos hpos
        rw [hτsites pos hpos, ← hmask pos hpos] at h
        exact h
      rw [hu, star_one, mul_one]
  -- the density at `k` is the density of the product of the transported blocks
  have hfin := V.density_eq_of_blockForm U hB hBF hnG' (fun pos => τ (J pos)) hmarg
  rw [hopx', ← hGfun, hfin]

/-- **The operator at the reached atom of the transported normalized state is the density of the vector of the
transported printed pair** (Section 15): under the hypotheses of `op_transportPathInv_printed`, the
operator at `k` of the inverse transport of the normalized state `c⁻¹ x` is the density of the vector of the pair with
the transported blocks `τ (J pos)` at the groups and no consumed block, on all the positions (`blockVec_nil`). -/
theorem op_transportPathInv_blockVec (hW : W.Laws) {e k : W.Atom}
    {ρe : W.AtomReading Ch.ty V.spin V.parity e} {ρk : W.AtomReading Ch.ty V.spin V.parity k}
    (hρe : ρe.Laws) (hρk : ρk.Laws) (Lp : List (Fin V.pieces)) (τ : Fin V.blockCount → Fin V.blockCount)
    (htrN : ∀ {M : List (Fin V.pieces)} {z : R.OMap [] (W.wword (M.map Ch.ty))}, W.NeutralAt e (U := []) z →
      W.NeutralAt k (U := []) (W.transportPathInv Ch Lp (U := []) z))
    (htrNP : ∀ {M : List (Fin V.pieces)} {z : R.OMap [] (W.wword (M.map Ch.ty))}, W.NormProj CL X Ch e M z →
      W.NormProj CL X Ch k M (W.transportPathInv Ch Lp (U := []) z))
    (htrSmul : ∀ {M : List (Fin V.pieces)} (a : L.K) (z : R.OMap [] (W.wword (M.map Ch.ty))),
      W.transportPathInv Ch Lp (U := []) (a • z) = a • W.transportPathInv Ch Lp (U := []) z)
    (htrMul : ∀ {M : List (Fin V.pieces)} {z z' : R.OMap [] (W.wword (M.map Ch.ty))}, W.NeutralAt e (U := []) z →
      W.NeutralAt e (U := []) z' → W.transportPathInv Ch Lp (U := []) (W.stateMul _ z z') =
        W.stateMul _ (W.transportPathInv Ch Lp (U := []) z) (W.transportPathInv Ch Lp (U := []) z'))
    (hPN : ∀ (Lw Mw Rw : List (Fin V.pieces)) {y : R.OMap [] (W.wword (Mw.map Ch.ty))}, W.NeutralAt e (U := []) y →
      W.NeutralAt e (U := []) (ocut R e.1 (W.placeMidP Ch.ty Lw Mw Rw y)))
    (htrPlace : ∀ (Lw Mw Rw : List (Fin V.pieces)) {y : R.OMap [] (W.wword (Mw.map Ch.ty))},
      W.NeutralAt e (U := []) y →
        W.transportPathInv Ch Lp (U := []) (ocut R e.1 (W.placeMidP Ch.ty Lw Mw Rw y)) =
          ocut R k.1 (W.placeMidP Ch.ty Lw Mw Rw (W.transportPathInv Ch Lp (U := []) y)))
    (htrMarg : ∀ (U : List (Fin V.pieces)) (m : List Bool) {z : R.OMap [] (W.wword (U.map Ch.ty))},
      W.NeutralAt e (U := []) z →
        W.transportPathInv Ch Lp (U := [])
            (ocomp laws ((Diag.maskDR (V.gensWith proj pass) Ch.ty U m).phys e.1) z) =
          ocomp laws ((Diag.maskDR (V.gensWith proj pass) Ch.ty U m).phys k.1) (W.transportPathInv Ch Lp (U := []) z))
    (U : List (Fin V.pieces)) {x : R.OMap [] (W.wword (U.map Ch.ty))} (hx : W.NeutralAt e (U := []) x)
    {c : L.K} (hc0 : c ≠ 0) (hNP : W.NormProj CL X Ch e U (c⁻¹ • x)) {ps : List (List ℕ)} (hB : Built U.length ps)
    {F : List ℕ → ℂ} (hop : ρe.op U x = L.complexEmbedding c •
      vecMulVec (fun s => F (wordIdxNats s)) (Star.star fun s => F (wordIdxNats s)))
    (hn1 : nsq V.spin U F = 1) (bl : List ((List ℕ → ℂ) × List ℕ)) (hbl : bl.map Prod.snd = ps)
    (hhom : ∀ B ∈ bl, HomogAt V.spin V.parity U B.2 B.1) (hFbl : F = blkProd (wordProfile V.parity U) bl)
    (J : List ℕ → Fin V.blockCount) (hJ : ∀ pos ∈ ps, V.IsMarginalBlock proj pass U pos F (J pos))
    (hτ : ∀ pos ∈ ps, ∀ (M : List (Fin V.pieces)), M = V.blockSites (J pos) →
      ∀ {s : R.OMap [] (W.wword (M.map Ch.ty))}, W.NeutralAt e (U := []) s →
        ρe.op M s = vecMulVec (fun w => V.blockCoeff (J pos) (wordIdxNats w))
          (Star.star fun w => V.blockCoeff (J pos) (wordIdxNats w)) →
          ρk.op M (W.transportPathInv Ch Lp (U := []) s) =
            vecMulVec (fun w => V.blockCoeff (τ (J pos)) (wordIdxNats w))
              (Star.star fun w => V.blockCoeff (τ (J pos)) (wordIdxNats w)))
    (hτsites : ∀ pos ∈ ps, V.blockSites (τ (J pos)) = V.blockSites (J pos))
    (hτunit : ∀ pos ∈ ps, nsq V.spin (V.blockSites (τ (J pos))) (V.blockCoeff (τ (J pos))) = 1)
    (hfixes : ∀ q ∈ ps, q ≠ [] → ∃ (Lw Mw Rw : List (Fin V.pieces)) (hLMR : U = Lw ++ Mw ++ Rw)
      (y : R.OMap [] (W.wword (Mw.map Ch.ty))) (cB : L.K), Lw.length = lo q ∧ Mw.length = len q ∧
        W.NormProj CL X Ch e Mw y ∧ cB ≠ 0 ∧
        W.stateMul ((Lw ++ Mw ++ Rw).map Ch.ty) (ocut R e.1 (W.placeMidP Ch.ty Lw Mw Rw (cB • y)))
          (hLMR ▸ x) = cB • (hLMR ▸ x)) :
    ρk.op U (W.transportPathInv Ch Lp (U := []) (c⁻¹ • x)) =
      vecMulVec (V.blockVec U (productValueC V.blockCoeff (ps.map fun pos => (τ (J pos), pos))) []
          (List.range U.length) U)
        (Star.star (V.blockVec U (productValueC V.blockCoeff (ps.map fun pos => (τ (J pos), pos))) []
          (List.range U.length) U)) := by
  have hcι : L.complexEmbedding c ≠ 0 := (map_ne_zero _).mpr hc0
  have hop' := op_transportPathInv_printed hW hρe hρk Lp τ htrN htrNP htrSmul htrMul hPN htrPlace htrMarg U hx hc0
    hNP hB hop hn1 bl hbl hhom hFbl J hJ hτ hτsites hτunit hfixes
  have hvec : V.blockVec U (productValueC V.blockCoeff (ps.map fun pos => (τ (J pos), pos))) []
      (List.range U.length) U = fun s => V.printedProd U ps (fun pos => τ (J pos)) (wordIdxNats s) := by
    funext s
    rw [V.blockVec_nil, blockProductC_eq_blkProd, List.map_map]
    rfl
  obtain ⟨x', hx'⟩ : ∃ x' : R.OMap [] (W.wword (U.map Ch.ty)), W.transportPathInv Ch Lp (U := []) x = x' :=
    ⟨_, rfl⟩
  have hsm : W.transportPathInv Ch Lp (U := []) (c⁻¹ • x) = c⁻¹ • x' := (htrSmul c⁻¹ x).trans (congrArg (c⁻¹ • ·) hx')
  have hop'' : ρk.op U x' = L.complexEmbedding c •
      vecMulVec (fun s => V.printedProd U ps (fun pos => τ (J pos)) (wordIdxNats s))
        (Star.star fun s => V.printedProd U ps (fun pos => τ (J pos)) (wordIdxNats s)) :=
    (congrArg (ρk.op U) hx').symm.trans hop'
  have hop1 : ρk.op U (c⁻¹ • x') = vecMulVec (fun s => V.printedProd U ps (fun pos => τ (J pos)) (wordIdxNats s))
      (Star.star fun s => V.printedProd U ps (fun pos => τ (J pos)) (wordIdxNats s)) := by
    rw [AtomReading.op_smul, hop'', smul_smul, map_inv₀, inv_mul_cancel₀ hcι, one_smul]
  rw [hvec]
  exact (congrArg (ρk.op U) hsm).trans hop1

end WholeLifts

end RecordDatum

end SymPlGH.Evaluation.Odd.Record
