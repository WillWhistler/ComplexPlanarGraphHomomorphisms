module

public import SymPlGH.Paper.Section15Theorem1520Clusters
public import SymPlGH.Evaluation.Odd.Record.HullTreeForm
public import SymPlGH.Evaluation.Odd.Record.HullReaderTerms

/-!
# The product over the clusters of a tree map (Theorem 15.20, Steps 3–5)

Let `t` be a state on a word of pieces `U`, read by the readers of `U` as `v = Θ_U ∘ termOf t ℓ`, and let
`x = bend_U(v v^*)` be its bent density, cut by an atom `e` from which the path of `U` is live, with unit trace `c ≠ 0`
on `e`. Let `ps` be a built family of groups of positions such that the term of `t` factors through the hull of every
nonempty group (`HullFactAny`); for a tree map these are its nonempty clusters (`PrintedTree.built_filter`,
`printedTree_hullFactAny_readAll`), the nodes being realisable maps of any shape.

* Step 3 (the range of a subtree is a line): at the hull `L M R'` of a nonempty group, `v = (Θ_L ⊗ v_B ⊗ Θ_{R'}) y`
  with `v_B` the reader term of a state of any shape on the hull (`readerHull_of_hullFactAny`); the unit trace `c_B` of
  its bent density at the atom reached after `L` is a nonzero scalar and the normalized bent density is a normalized
  projection state (`placedFix_of_factor`).
* Step 4 (a factor splits off): its placed state fixes `e x` up to `c_B` (`placedFixes_bentHulls`).
* Step 5 (the product over the nodes): the operator of `e x` is `c F F^*` with `F` the product of homogeneous unit
  blocks, one at each group (`exists_blockForm_bentHulls`); for a tree map, one at each nonempty cluster
  (`exists_blockForm_bentPrinted`, `exists_blockForm_printedTreeMap`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open PlanarCounting.Statement (ExactFieldPresentation)
open Matrix Bend HullProduct

namespace RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}

section Readers

variable {p : ℕ} {base : Fin p → Fin R.letters} (rd : R.PieceReaders base) (hrb : ∀ a, R.OBimod laws (rd a))

include hrb in
/-- **The readers of a state factor at an interval through which its term factors** (Theorem 15.20, Step 1): the
reader-projected term is `(Θ_L ⊗ (Θ_M ∘ termOf tb ℓb) ⊗ Θ_{R'}) ∘ y`, up to the word casts, with `L`, `M`, `R'` the
pieces before, in and after the interval, `tb` a state of any shape on the interval and `y` linear. -/
theorem readerHull_of_hullFactAny (U : List (Fin p)) {t : Expr R.signature [] (U.map base)}
    (ℓ : Expr.Labels R.Perms R.readerCount t) {lo len : ℕ} (hf : HullFactAny laws t ℓ lo len) :
    lo + len ≤ U.length ∧
    ∃ (tb : Expr R.signature [] (((U.drop lo).take len).map base))
      (ℓb : Expr.Labels R.Perms R.readerCount tb)
      (y : R.OMap [] ((U.take lo).map base ++ [] ++ (U.drop (lo + len)).map base)),
      R.OLin laws y ∧
      HEq (ocomp laws (readerWord laws rd U) (termOf R laws t ℓ))
        (ocomp laws (otensor laws (otensor laws (readerWord laws rd (U.take lo))
            (ocomp laws (readerWord laws rd ((U.drop lo).take len)) (termOf R laws tb ℓb)))
          (readerWord laws rd (U.drop (lo + len)))) y) := by
  obtain ⟨a₁, M, a₂, tb, ℓb, y, h1, h2, hw, hy, hT⟩ := hf
  have hle : lo + len ≤ U.length := by
    have e := congrArg List.length hw
    simp only [List.length_append, List.length_map] at e
    omega
  refine ⟨hle, ?_⟩
  obtain ⟨e1, e2, e3⟩ := map_parts_of_append base hw
  rw [h1] at e1 e2 e3
  rw [h2] at e2 e3
  subst e1 e2 e3
  refine ⟨tb, ℓb, y, hy, ?_⟩
  have hU : U = U.take lo ++ (U.drop lo).take len ++ U.drop (lo + len) := (take_append_take_drop U _ _).symm
  have hR : HEq (readerWord laws rd U)
      (otensor laws (otensor laws (readerWord laws rd (U.take lo))
        (readerWord laws rd ((U.drop lo).take len)))
        (readerWord laws rd (U.drop (lo + len)))) :=
    (congr_arg_heq (readerWord laws rd) hU).trans ((readerWord_append rd _ _).trans
      (heq_otensor (by simp) (by simp) rfl rfl (readerWord_append rd _ _) HEq.rfl))
  have hmap : U.map base = (U.take lo).map base ++ ((U.drop lo).take len).map base ++
      (U.drop (lo + len)).map base := by
    conv_lhs => rw [hU]
    simp
  refine (heq_ocomp (laws := laws) rfl hmap hmap hR hT).trans (heq_of_eq ?_)
  have hRM := obimod_readerWord_of laws hrb ((U.drop lo).take len)
  have hRR := obimod_readerWord_of laws hrb (U.drop (lo + len))
  rw [ocomp_assoc]
  unfold gapIns
  rw [otensor_ocomp laws _ _ _ _ (olin_otensor (olin_oid _) (olin_termOf laws tb ℓb)) hRR.2.1,
    otensor_ocomp laws _ _ _ _ (olin_oid _) hRM.2.1, ocomp_oid_right, ocomp_oid_right]

end Readers

namespace WholeLifts

variable {W : R.WholeLifts laws} {q : ℕ} {CL : RecordCodeLegs R laws q} {X : LegGens R q}

section Fixes

variable {V : VerShared R laws} {proj : R.LetterProjections V.base}
  {pass : R.Passages V.base} {rd : R.PieceReaders V.base} {Ch : W.LocalCharts rd}

/-- **Every group through whose hull the term factors has a placed hull projection fixing the bent density**
(Theorem 15.20, Steps 3 and 4): for a state `t` on a word of pieces `U` live from `e`, whose states have neutral bent
densities, with unit trace `c ≠ 0` of `e x` for the bent density `x = bend_U(v v^*)` of `v = Θ_U ∘ termOf t ℓ`, every
nonempty group `q` through whose hull the term factors has pieces `U = L M R'` with `|L| = lo q` and `|M| = len q`, a
normalized projection state `y` of `M` at `e` and a scalar `c_B ≠ 0` with `e(u_L ⊗ c_B y ⊗ u_{R'}) ⋆ e x = c_B e x`. -/
theorem placedFixes_bentHulls (hA : W.CarriesActual CL X Ch) (hW : W.Laws) (hC : Ch.Laws) (hRd : W.ReaderLaws rd)
    (hrb : ∀ a, R.OBimod laws (rd a)) (hri : ∀ a, ocomp laws (rd a) (rd a) = rd a)
    (hra : ∀ a, oadj laws (rd a) = rd a) (snake : R.Snake) (hb : R.StandardBends)
    (hlsupp : ∀ (a : Fin V.pieces) (e : W.Atom), W.reach rd a e ≠ none → R.prod e.1 (Ch.leftSupp a) = e.1)
    (hmul : ∀ (U : List (Fin V.pieces)) {x y : R.OMap [] (W.wword (U.map Ch.ty))}, R.OBimod laws x →
      R.OBimod laws y → W.act Ch U (W.stateMul (U.map Ch.ty) x y) = ocomp laws (W.act Ch U x) (W.act Ch U y))
    (htrp : ∀ (L' : List (Fin V.pieces)) {e k : W.Atom}, W.trm rd e L' = some k → ∀ {U U' : List W.T}
      {f : R.OMap (W.wword U) (W.wword U')}, W.NeutralMap f → ocut R k.1 f = f →
        W.NeutralMap (W.transportPath Ch L' f) ∧ ocut R e.1 (W.transportPath Ch L' f) = W.transportPath Ch L' f ∧
          ocomp laws (W.rpassWord rd L' U') (otensor laws (W.transportPath Ch L' f) (readerWord laws rd L')) =
            ocomp laws (otensor laws (readerWord laws rd L') f) (W.rpassWord rd L' U))
    (hT : W.TransportStateLaws Ch) {par : W.Atom → Fin V.pieces → ℕ → ZMod 2}
    (ρ : ∀ k : W.Atom, W.AtomReading Ch.ty V.spin (par k) k) {Fa : W.Atom → Prop} (hρ : ∀ k, Fa k → (ρ k).Laws)
    (hFa : ∀ (L' : List (Fin V.pieces)) {k k' : W.Atom}, Fa k → W.trm rd k L' = some k' → Fa k')
    (hneu : ∀ (M : List (Fin V.pieces)) (t' : Expr R.signature [] (M.map V.base)) ℓ',
      W.NeutralMap (U := []) (W.bentTree Ch M t' ℓ'))
    (U : List (Fin V.pieces)) (t : Expr R.signature [] (U.map V.base))
    (ℓ : Expr.Labels R.Perms R.readerCount t) {e e' : W.Atom} (hFe : Fa e)
    (he : W.trm rd e U = some e') {c : L.K} (hc0 : c ≠ 0)
    (hc : ocut R e.1 (ocomp laws (oadj laws (W.unitWord (U.map Ch.ty))) (W.bentTree Ch U t ℓ)) =
      c • ocut R e.1 (oid laws [])) (q : List ℕ) (hf : HullFactAny laws t ℓ (lo q) (len q)) :
      ∃ (Lw Mw Rw : List (Fin V.pieces)) (hLMR : U = Lw ++ Mw ++ Rw) (y : R.OMap [] (W.wword (Mw.map Ch.ty)))
        (cB : L.K), Lw.length = lo q ∧ Mw.length = len q ∧ W.NormProj CL X Ch e Mw y ∧ cB ≠ 0 ∧
        W.stateMul ((Lw ++ Mw ++ Rw).map Ch.ty) (ocut R e.1 (W.placeMidP Ch.ty Lw Mw Rw (cB • y)))
          (hLMR ▸ ocut R e.1 (W.bentTree Ch U t ℓ)) =
          cB • (hLMR ▸ ocut R e.1 (W.bentTree Ch U t ℓ)) := by
  obtain ⟨hlen, tb, ℓb, yh, -, hTh⟩ := readerHull_of_hullFactAny rd hrb U ℓ hf
  have hv := readerMap_props hrb hri U (twisted_termOf (R := R) (laws := laws) t ℓ) (olin_termOf laws t ℓ)
  have hvB := readerMap_props hrb hri _ (twisted_termOf (R := R) (laws := laws) tb ℓb) (olin_termOf laws tb ℓb)
  obtain ⟨yB, cB, hyB, hcB0, hfix⟩ := placedFix_of_factor hA hW hC hRd hrb hri hra snake hb hlsupp hmul htrp hT ρ hρ hFa
    U (U.take (lo q)) ((U.drop (lo q)).take (len q))
    (U.drop (lo q + len q)) (take_append_take_drop U _ _).symm hFe he
    (readerTerm laws rd U t ℓ) (obimod_ocomp_oadj_twisted _ hv.1 hv.2.1 hv.2.2.1)
    (readerWord_density (oadj_readerWord_of hrb hra U) _ hv.2.2.2) (hneu U t ℓ) hc0 hc
    (readerTerm laws rd _ tb ℓb) (bendActual_readerTerm hA hW hC hrb hra _ tb ℓb) hvB.1 hvB.2.1 hvB.2.2.1 hvB.2.2.2
    (hneu _ tb ℓb) yh hTh
  refine ⟨_, _, _, (take_append_take_drop U _ _).symm, yB, cB, ?_, ?_, hyB, hcB0, hfix⟩
  · simp only [List.length_take]
    omega
  · simp only [List.length_take, List.length_drop]
    omega

/-- **The bent density of a state at an atom is a product over a built family of hulls** (Theorem 15.20, Steps 3–5):
for a state `t` on a word of pieces `U` live from `e`, whose states have neutral bent densities, with unit trace
`c ≠ 0` of `e x` for the bent density `x = bend_U(v v^*)` of `v = Θ_U ∘ termOf t ℓ`, and a built family `ps` of groups
through the hull of each nonempty one of which the term factors, in a reading at `e` with the parity of the datum the
operator of `e x` is `c F F^*` with `F` the product of homogeneous blocks at the groups and `‖F‖² = 1`. -/
theorem exists_blockForm_bentHulls (hA : W.CarriesActual CL X Ch) (hW : W.Laws) (hC : Ch.Laws) (hRd : W.ReaderLaws rd)
    (hrb : ∀ a, R.OBimod laws (rd a)) (hri : ∀ a, ocomp laws (rd a) (rd a) = rd a)
    (hra : ∀ a, oadj laws (rd a) = rd a) (snake : R.Snake) (hb : R.StandardBends)
    (hlsupp : ∀ (a : Fin V.pieces) (e : W.Atom), W.reach rd a e ≠ none → R.prod e.1 (Ch.leftSupp a) = e.1)
    (hmul : ∀ (U : List (Fin V.pieces)) {x y : R.OMap [] (W.wword (U.map Ch.ty))}, R.OBimod laws x →
      R.OBimod laws y → W.act Ch U (W.stateMul (U.map Ch.ty) x y) = ocomp laws (W.act Ch U x) (W.act Ch U y))
    (htrp : ∀ (L' : List (Fin V.pieces)) {e k : W.Atom}, W.trm rd e L' = some k → ∀ {U U' : List W.T}
      {f : R.OMap (W.wword U) (W.wword U')}, W.NeutralMap f → ocut R k.1 f = f →
        W.NeutralMap (W.transportPath Ch L' f) ∧ ocut R e.1 (W.transportPath Ch L' f) = W.transportPath Ch L' f ∧
          ocomp laws (W.rpassWord rd L' U') (otensor laws (W.transportPath Ch L' f) (readerWord laws rd L')) =
            ocomp laws (otensor laws (readerWord laws rd L') f) (W.rpassWord rd L' U))
    (hT : W.TransportStateLaws Ch) {par : W.Atom → Fin V.pieces → ℕ → ZMod 2}
    (ρ : ∀ k : W.Atom, W.AtomReading Ch.ty V.spin (par k) k) {Fa : W.Atom → Prop} (hρ : ∀ k, Fa k → (ρ k).Laws)
    (hFa : ∀ (L' : List (Fin V.pieces)) {k k' : W.Atom}, Fa k → W.trm rd k L' = some k' → Fa k')
    (hneu : ∀ (M : List (Fin V.pieces)) (t' : Expr R.signature [] (M.map V.base)) ℓ',
      W.NeutralMap (U := []) (W.bentTree Ch M t' ℓ'))
    (U : List (Fin V.pieces)) (t : Expr R.signature [] (U.map V.base))
    (ℓ : Expr.Labels R.Perms R.readerCount t) (ps : List (List ℕ)) (hB : Built U.length ps)
    (hps : ∀ q ∈ ps, q ≠ [] → HullFactAny laws t ℓ (lo q) (len q)) {e e' : W.Atom} (hFe : Fa e)
    (hpar : par e = V.parity) (he : W.trm rd e U = some e') {c : L.K} (hc0 : c ≠ 0)
    (hc : ocut R e.1 (ocomp laws (oadj laws (W.unitWord (U.map Ch.ty))) (W.bentTree Ch U t ℓ)) =
      c • ocut R e.1 (oid laws [])) :
    ∃ bl : List ((List ℕ → ℂ) × List ℕ), bl.map Prod.snd = ps ∧
      (∀ B ∈ bl, HomogAt V.spin V.parity U B.2 B.1) ∧ nsq V.spin U (blkProd (wordProfile V.parity U) bl) = 1 ∧
      (ρ e).op U (ocut R e.1 (W.bentTree Ch U t ℓ)) = L.complexEmbedding c •
        vecMulVec (fun s => blkProd (wordProfile V.parity U) bl (wordIdxNats s))
          (Star.star fun s => blkProd (wordProfile V.parity U) bl (wordIdxNats s)) := by
  have hfixes : ∀ q ∈ ps, q ≠ [] → _ := fun q hq hq0 =>
    placedFixes_bentHulls hA hW hC hRd hrb hri hra snake hb hlsupp hmul htrp hT ρ hρ hFa hneu U t ℓ hFe he hc0 hc q (hps q hq hq0)
  have hv := readerMap_props hrb hri U (twisted_termOf (R := R) (laws := laws) t ℓ) (olin_termOf laws t ℓ)
  have he₀ : R.IsCentral (R.slotAction (R.topLabel t ℓ)⁻¹ *ᵥ e.1) :=
    PhaseMember.isCentral_slotAction laws _ e.2.1.1
  have hee : R.prod (R.slotAction (R.topLabel t ℓ)⁻¹ *ᵥ e.1) (R.slotAction (R.topLabel t ℓ)⁻¹ *ᵥ e.1) =
      R.slotAction (R.topLabel t ℓ)⁻¹ *ᵥ e.1 := by
    rw [← R.slotAction_prod laws, e.2.2.2.1]
  have hes : R.star (R.slotAction (R.topLabel t ℓ)⁻¹ *ᵥ e.1) = R.slotAction (R.topLabel t ℓ)⁻¹ *ᵥ e.1 := by
    rw [← R.slotAction_star laws, e.2.2.1]
  have hge : R.slotAction (R.topLabel t ℓ) *ᵥ (R.slotAction (R.topLabel t ℓ)⁻¹ *ᵥ e.1) = e.1 :=
    PhaseMember.slotAction_inv_cancel laws _ e.1
  have hxN : W.NeutralAt e (U := []) (ocut R e.1 (W.bentTree Ch U t ℓ)) :=
    ⟨neutralMap_ocut hW e.2.1 (hneu U t ℓ), ocut_ocut_atom e _⟩
  have hc' : L.complexEmbedding c ≠ 0 := fun h0 => hc0 ((map_eq_zero L.complexEmbedding).mp h0)
  suffices key : ∀ (P : Fin V.pieces → ℕ → ZMod 2) (ρe : W.AtomReading Ch.ty V.spin P e), ρe.Laws →
      P = V.parity → ∃ bl : List ((List ℕ → ℂ) × List ℕ), bl.map Prod.snd = ps ∧
        (∀ B ∈ bl, HomogAt V.spin V.parity U B.2 B.1) ∧ nsq V.spin U (blkProd (wordProfile V.parity U) bl) = 1 ∧
        ρe.op U (ocut R e.1 (W.bentTree Ch U t ℓ)) = L.complexEmbedding c •
          vecMulVec (fun s => blkProd (wordProfile V.parity U) bl (wordIdxNats s))
            (Star.star fun s => blkProd (wordProfile V.parity U) bl (wordIdxNats s)) by
    exact key (par e) (ρ e) (hρ e hFe) hpar
  intro P ρe hρe hP
  subst hP
  -- the rank-one density
  obtain ⟨φ, hφop, -, hφn⟩ := op_bentDensity hW hC hRd hrb hri hra snake hb hlsupp hmul U he ρe hρe
    (readerTerm laws rd U t ℓ) (bendActual_readerTerm hA hW hC hrb hra U t ℓ) hv.1 hv.2.1 hv.2.2.1 hv.2.2.2 he₀ hee
    hes hge (hneu U t ℓ) hc0 hc
  obtain ⟨s₀, hs₀⟩ : ∃ s₀, φ s₀ ≠ 0 := by
    by_contra h
    have h0 : ∀ s, φ s = 0 := fun s => by
      by_contra hs
      exact h ⟨s, hs⟩
    simp [h0] at hφn
  -- the block form
  obtain ⟨κ, bl, hbl, hhom, hφ⟩ := blockForm_of_placedFixes hW hρe hB U rfl hxN hc' φ hφop s₀ hs₀ hfixes
  have hφκ : ∀ s, φ s = κ * blkProd (wordProfile V.parity U) bl (wordIdxNats s) := fun s =>
    (spinorFun_wordIdxNats φ s).symm.trans (hφ s)
  cases bl with
  | nil =>
    have hn1 : nsq V.spin U (blkProd (wordProfile V.parity U) []) = 1 :=
      nsq_blkProd_of_unit (G := V.gensWith 0 0) V.spin_pos hB U rfl [] hbl
        (fun B hB' => absurd hB' List.not_mem_nil) (fun B hB' => absurd hB' List.not_mem_nil)
    have hκ : Star.star κ * κ = 1 := by
      refine Eq.trans ?_ hφn
      calc Star.star κ * κ = Star.star κ * κ * nsq V.spin U (blkProd (wordProfile V.parity U) []) := by
            rw [hn1, mul_one]
        _ = ∑ s, Star.star (φ s) * φ s := by
            unfold nsq
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun s _ => ?_
            rw [hφκ s, star_mul']
            ring
    refine ⟨[], hbl, fun B hB' => absurd hB' List.not_mem_nil, hn1, hφop.trans ?_⟩
    congr 1
    ext i j
    simp only [vecMulVec_apply, Pi.star_apply, hφκ i, hφκ j, star_mul']
    linear_combination (blkProd (wordProfile V.parity U) [] (wordIdxNats i) *
      Star.star (blkProd (wordProfile V.parity U) [] (wordIdxNats j))) * hκ
  | cons B tl =>
    have hprod : ∀ idx, blkProd (wordProfile V.parity U) ((fun r => κ * B.1 r, B.2) :: tl) idx =
        κ * blkProd (wordProfile V.parity U) (B :: tl) idx := by
      intro idx
      simp only [blkProd, List.flatMap_cons, List.map_cons, List.prod_cons]
      ring
    have hF : ∀ s, φ s = blkProd (wordProfile V.parity U) ((fun r => κ * B.1 r, B.2) :: tl) (wordIdxNats s) :=
      fun s => (hφκ s).trans (hprod _).symm
    refine ⟨(fun r => κ * B.1 r, B.2) :: tl, hbl, fun B' hB' => ?_, ?_, ?_⟩
    · rcases List.mem_cons.mp hB' with rfl | hB'
      · obtain ⟨ε, hε⟩ := hhom B List.mem_cons_self
        exact ⟨ε, fun s hs => hε s (right_ne_zero_of_mul hs)⟩
      · exact hhom B' (List.mem_cons_of_mem _ hB')
    · unfold nsq
      exact (Finset.sum_congr rfl fun s _ => by rw [hF s]).trans hφn
    · refine hφop.trans ?_
      rw [show φ = (fun s => blkProd (wordProfile V.parity U) ((fun r => κ * B.1 r, B.2) :: tl) (wordIdxNats s))
        from funext hF]

/-- **The bent density of a tree of realisable nodes at an atom is a product over its clusters** (Theorem 15.20,
Steps 3–5): for a tree `t` of realisable nodes of any shape on a word of pieces `U` live from `e`, read at every
position, the operator of `e x` is `c F F^*` with `F` the product of homogeneous blocks, one at each nonempty cluster,
and `‖F‖² = 1`. -/
theorem exists_blockForm_bentPrinted (hA : W.CarriesActual CL X Ch) (hW : W.Laws) (hC : Ch.Laws) (hRd : W.ReaderLaws rd)
    (hrb : ∀ a, R.OBimod laws (rd a)) (hri : ∀ a, ocomp laws (rd a) (rd a) = rd a)
    (hra : ∀ a, oadj laws (rd a) = rd a) (snake : R.Snake) (hb : R.StandardBends)
    (hlsupp : ∀ (a : Fin V.pieces) (e : W.Atom), W.reach rd a e ≠ none → R.prod e.1 (Ch.leftSupp a) = e.1)
    (hmul : ∀ (U : List (Fin V.pieces)) {x y : R.OMap [] (W.wword (U.map Ch.ty))}, R.OBimod laws x →
      R.OBimod laws y → W.act Ch U (W.stateMul (U.map Ch.ty) x y) = ocomp laws (W.act Ch U x) (W.act Ch U y))
    (htrp : ∀ (L' : List (Fin V.pieces)) {e k : W.Atom}, W.trm rd e L' = some k → ∀ {U U' : List W.T}
      {f : R.OMap (W.wword U) (W.wword U')}, W.NeutralMap f → ocut R k.1 f = f →
        W.NeutralMap (W.transportPath Ch L' f) ∧ ocut R e.1 (W.transportPath Ch L' f) = W.transportPath Ch L' f ∧
          ocomp laws (W.rpassWord rd L' U') (otensor laws (W.transportPath Ch L' f) (readerWord laws rd L')) =
            ocomp laws (otensor laws (readerWord laws rd L') f) (W.rpassWord rd L' U))
    (hT : W.TransportStateLaws Ch) {par : W.Atom → Fin V.pieces → ℕ → ZMod 2}
    (ρ : ∀ k : W.Atom, W.AtomReading Ch.ty V.spin (par k) k) {Fa : W.Atom → Prop} (hρ : ∀ k, Fa k → (ρ k).Laws)
    (hFa : ∀ (L' : List (Fin V.pieces)) {k k' : W.Atom}, Fa k → W.trm rd k L' = some k' → Fa k')
    (hneu : ∀ (M : List (Fin V.pieces)) (t' : Expr R.signature [] (M.map V.base)) ℓ',
      W.NeutralMap (U := []) (W.bentTree Ch M t' ℓ'))
    {N : ℕ} (U : List (Fin V.pieces)) (t : SymPlGH.Paper.EntryForm.PrintedTree R.signature N (U.map V.base))
    (ℓ : Expr.Labels R.Perms R.readerCount (Bend.readAll t.toExpr)) {e e' : W.Atom} (hFe : Fa e)
    (hpar : par e = V.parity) (he : W.trm rd e U = some e') {c : L.K} (hc0 : c ≠ 0)
    (hc : ocut R e.1 (ocomp laws (oadj laws (W.unitWord (U.map Ch.ty))) (W.bentTree Ch U (Bend.readAll t.toExpr) ℓ)) =
      c • ocut R e.1 (oid laws [])) :
    ∃ bl : List ((List ℕ → ℂ) × List ℕ), bl.map Prod.snd = t.clusters.filter (fun q => decide (0 < q.length)) ∧
      (∀ B ∈ bl, HomogAt V.spin V.parity U B.2 B.1) ∧ nsq V.spin U (blkProd (wordProfile V.parity U) bl) = 1 ∧
      (ρ e).op U (ocut R e.1 (W.bentTree Ch U (Bend.readAll t.toExpr) ℓ)) = L.complexEmbedding c •
        vecMulVec (fun s => blkProd (wordProfile V.parity U) bl (wordIdxNats s))
          (Star.star fun s => blkProd (wordProfile V.parity U) bl (wordIdxNats s)) := by
  have hB : Built U.length (t.clusters.filter (fun q => decide (0 < q.length))) := by
    have h := t.built_filter
    rwa [List.length_map] at h
  exact exists_blockForm_bentHulls hA hW hC hRd hrb hri hra snake hb hlsupp hmul htrp hT ρ hρ hFa hneu U _ ℓ _ hB
    (fun q hq hq0 => printedTree_hullFactAny_readAll (laws := laws) t ℓ q (List.mem_filter.mp hq).1 hq0)
    hFe hpar he hc0 hc

/-- **The bent density of a tree map at an atom is a product over its clusters** (Theorem 15.20, Steps 3–5), for a
tree map `u` on the word of a word of pieces `U`. -/
theorem exists_blockForm_printedTreeMap (hA : W.CarriesActual CL X Ch) (hW : W.Laws) (hC : Ch.Laws) (hRd : W.ReaderLaws rd)
    (hrb : ∀ a, R.OBimod laws (rd a)) (hri : ∀ a, ocomp laws (rd a) (rd a) = rd a)
    (hra : ∀ a, oadj laws (rd a) = rd a) (snake : R.Snake) (hb : R.StandardBends)
    (hlsupp : ∀ (a : Fin V.pieces) (e : W.Atom), W.reach rd a e ≠ none → R.prod e.1 (Ch.leftSupp a) = e.1)
    (hmul : ∀ (U : List (Fin V.pieces)) {x y : R.OMap [] (W.wword (U.map Ch.ty))}, R.OBimod laws x →
      R.OBimod laws y → W.act Ch U (W.stateMul (U.map Ch.ty) x y) = ocomp laws (W.act Ch U x) (W.act Ch U y))
    (htrp : ∀ (L' : List (Fin V.pieces)) {e k : W.Atom}, W.trm rd e L' = some k → ∀ {U U' : List W.T}
      {f : R.OMap (W.wword U) (W.wword U')}, W.NeutralMap f → ocut R k.1 f = f →
        W.NeutralMap (W.transportPath Ch L' f) ∧ ocut R e.1 (W.transportPath Ch L' f) = W.transportPath Ch L' f ∧
          ocomp laws (W.rpassWord rd L' U') (otensor laws (W.transportPath Ch L' f) (readerWord laws rd L')) =
            ocomp laws (otensor laws (readerWord laws rd L') f) (W.rpassWord rd L' U))
    (hT : W.TransportStateLaws Ch) {par : W.Atom → Fin V.pieces → ℕ → ZMod 2}
    (ρ : ∀ k : W.Atom, W.AtomReading Ch.ty V.spin (par k) k) {Fa : W.Atom → Prop} (hρ : ∀ k, Fa k → (ρ k).Laws)
    (hFa : ∀ (L' : List (Fin V.pieces)) {k k' : W.Atom}, Fa k → W.trm rd k L' = some k' → Fa k')
    (hneu : ∀ (M : List (Fin V.pieces)) (t' : Expr R.signature [] (M.map V.base)) ℓ',
      W.NeutralMap (U := []) (W.bentTree Ch M t' ℓ'))
    {N : ℕ} (U : List (Fin V.pieces)) (u : SymPlGH.Paper.EntryForm.PrintedTreeMap R N (U.map V.base))
    {e e' : W.Atom} (hFe : Fa e) (hpar : par e = V.parity) (he : W.trm rd e U = some e') {c : L.K} (hc0 : c ≠ 0)
    (hc : ocut R e.1 (ocomp laws (oadj laws (W.unitWord (U.map Ch.ty))) (W.bentTree Ch U u.treeExpr u.labels)) =
      c • ocut R e.1 (oid laws [])) :
    ∃ bl : List ((List ℕ → ℂ) × List ℕ), bl.map Prod.snd = u.tree.clusters.filter (fun q => decide (0 < q.length)) ∧
      (∀ B ∈ bl, HomogAt V.spin V.parity U B.2 B.1) ∧ nsq V.spin U (blkProd (wordProfile V.parity U) bl) = 1 ∧
      (ρ e).op U (ocut R e.1 (W.bentTree Ch U u.treeExpr u.labels)) = L.complexEmbedding c •
        vecMulVec (fun s => blkProd (wordProfile V.parity U) bl (wordIdxNats s))
          (Star.star fun s => blkProd (wordProfile V.parity U) bl (wordIdxNats s)) :=
  exists_blockForm_bentPrinted hA hW hC hRd hrb hri hra snake hb hlsupp hmul htrp hT ρ hρ hFa hneu U u.tree u.labels hFe hpar he hc0 hc

end Fixes

end WholeLifts

end RecordDatum

end SymPlGH.Evaluation.Odd.Record
