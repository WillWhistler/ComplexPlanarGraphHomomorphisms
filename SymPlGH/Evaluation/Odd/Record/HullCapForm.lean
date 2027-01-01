module

public import SymPlGH.Evaluation.Odd.Record.HullMarginalTest
public import SymPlGH.Evaluation.Odd.Record.HullCapTerms

@[expose] public section

attribute [local simp] Function.swap

/-!
# The bent density of a cap system at an atom is a product of homogeneous blocks

Lemma 15.18 and Theorem 15.20 (a full noncrossing cup system on an interval is such a tree; a pure state supported on
a rank-one projection of a subsystem is a product across that cut).

For a cap system on a word of pieces `U`, its cup state read by the readers of `U`, `v = Θ_U ∘ C^*` (`readerCup`), has
the bent density `x = bend_U(v v^*)` (`bentCap`). Cut by an atom `e` from which the path `U` is live, with unit trace
`c ≠ 0` on `e`, its operator in a reading at `e` is `c F F^*`, `F` a product of homogeneous blocks at the positions of
the caps, the last cap first, with `‖F‖² = 1` (`exists_blockForm_bentCap`). The argument is the one of the tree states
on the factorization of the cup state at the hull of every cap (`readerHull_of_capSystem`): the normalized bent density
of the cup state of the interval cap system, transported along the letters before the hull, is a placed projection
fixing `e x` (`placedFixes_bentCap`).

The cap systems are then an instance of the test of the marginals by two physical traces: the unit spinor of a cap
system at an atom (`capSpinorAt`) and the test code of a stored block at a cap (`margCode_capSpinorAt`).
-/

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open PlanarCounting.Statement (ExactFieldPresentation)
open Matrix Bend

namespace RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}

namespace WholeLifts

variable {W : R.WholeLifts laws} {q : ℕ} {CL : RecordCodeLegs R laws q} {X : LegGens R q}

/-! ### The reader cup states and bent densities of cap systems -/

section CapTerms

variable {p : ℕ} {base : Fin p → Fin R.letters} {rd : R.PieceReaders base} {Ch : W.LocalCharts rd}

variable (laws rd) in
/-- **The cup state of a cap system read by the readers of its word**: `Θ_U ∘ C^*`. -/
abbrev readerCup (U : List (Fin p)) (cs : Expr R.signature (U.map base) [])
    (ℓ : Expr.Labels R.Perms R.readerCount cs) : R.OMap [] (U.map base) :=
  ocomp laws (readerWord laws rd U) (cupOf laws cs ℓ)

variable (W) in
/-- **The bent density of a cap system**: `bend_U(v v^*)` for the reader cup state `v = Θ_U ∘ C^*`. -/
abbrev bentCap (Ch : W.LocalCharts rd) (U : List (Fin p)) (cs : Expr R.signature (U.map base) [])
    (ℓ : Expr.Labels R.Perms R.readerCount cs) : R.OMap [] (W.wword (U.map Ch.ty)) :=
  W.bend Ch U (ocomp laws (readerCup laws rd U cs ℓ) (oadj laws (readerCup laws rd U cs ℓ)))

/-- **The cut bent densities of the reader cup state of a cap system are cuts of physical maps** when the readers and
charts carry the actual neutral diagrams Lemma 17.24: the reader cup state is the reader state of the physical cup
state, which is twisted and linear on both sides. -/
theorem bendActual_readerCup (hA : W.CarriesActual CL X Ch) (hW : W.Laws) (hC : Ch.Laws)
    (hrb : ∀ a, R.OBimod laws (rd a)) (hra : ∀ a, oadj laws (rd a) = rd a) (U : List (Fin p))
    (cs : Expr R.signature (U.map base) []) (ℓ : Expr.Labels R.Perms R.readerCount cs) :
    W.BendActual CL X Ch U (readerCup laws rd U cs ℓ) := by
  have hterm : OPinAdj CL X (termOf R laws cs ℓ) := ⟨opinHolds_termOf CL X cs ℓ, opinHolds_oadj_termOf CL X cs ℓ⟩
  exact hA.bend hW hC hrb hra U (w := cupOf laws cs ℓ) (hterm.oadj (R.term_leftLinear laws cs ℓ))
    (obimod_ocomp_oadj_twisted _ (twisted_cupOf (laws := laws) cs ℓ) (olin_cupOf (laws := laws) cs ℓ)
      (leftLinear_oadj laws _))

end CapTerms

/-! ### The placed hull projections and the block form -/

section CapFixes

variable {V : VerShared R laws} {proj : R.LetterProjections V.base}
  {pass : R.Passages V.base} {rd : R.PieceReaders V.base} {Ch : W.LocalCharts rd}

open HullProduct in
/-- **Every nonempty cap of a cap system has a placed hull projection fixing its bent density** (Section 15): for a
cap system on a word of pieces `U` live from `e`, whose cap systems have neutral bent densities, with unit trace
`c ≠ 0` of `e x` for the bent density `x = bend_U(v v^*)` of `v = Θ_U ∘ C^*`, every nonempty group `q` of its caps has
pieces `U = L M R'` with `|L| = lo q` and `|M| = len q`, a normalized projection state `y` of `M` at `e` and a scalar
`c_B ≠ 0` with `e(u_L ⊗ c_B y ⊗ u_{R'}) ⋆ e x = c_B e x`. -/
theorem placedFixes_bentCap (hA : W.CarriesActual CL X Ch) (hW : W.Laws) (hC : Ch.Laws) (hRd : W.ReaderLaws rd)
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
    (hneuCap : ∀ (M : List (Fin V.pieces)) (cs' : Expr R.signature (M.map V.base) []), IsCapSystem cs' →
      ∀ ℓ', W.NeutralMap (U := []) (W.bentCap Ch M cs' ℓ'))
    (U : List (Fin V.pieces)) {cs : Expr R.signature (U.map V.base) []} (hcs : IsCapSystem cs)
    (ℓ : Expr.Labels R.Perms R.readerCount cs) {e e' : W.Atom} (hFe : Fa e) (he : W.trm rd e U = some e') {c : L.K}
        (hc0 : c ≠ 0)
    (hc : ocut R e.1 (ocomp laws (oadj laws (W.unitWord (U.map Ch.ty))) (W.bentCap Ch U cs ℓ)) =
      c • ocut R e.1 (oid laws [])) :
    ∀ q ∈ (capVertices cs ℓ (List.range (U.map V.base).length)).map CapVertex.positions, q ≠ [] →
      ∃ (Lw Mw Rw : List (Fin V.pieces)) (hLMR : U = Lw ++ Mw ++ Rw) (y : R.OMap [] (W.wword (Mw.map Ch.ty)))
        (cB : L.K), Lw.length = lo q ∧ Mw.length = len q ∧ W.NormProj CL X Ch e Mw y ∧ cB ≠ 0 ∧
        W.stateMul ((Lw ++ Mw ++ Rw).map Ch.ty) (ocut R e.1 (W.placeMidP Ch.ty Lw Mw Rw (cB • y)))
          (hLMR ▸ ocut R e.1 (W.bentCap Ch U cs ℓ)) = cB • (hLMR ▸ ocut R e.1 (W.bentCap Ch U cs ℓ)) := by
  intro q hq hq0
  obtain ⟨xv, hxv, rfl⟩ := List.mem_map.mp hq
  obtain ⟨a₁, M, a₂, -, -, -, -, h1, h2, hw, -, -⟩ := hullFactCup_of_capSystem (laws := laws) hcs ℓ xv hxv hq0
  have hlen : lo xv.positions + len xv.positions ≤ U.length := by
    have e := congrArg List.length hw
    simp only [List.length_append, List.length_map] at e
    omega
  obtain ⟨cb, ℓb, yh, hcb, -, hTh⟩ := readerHull_of_capSystem rd hrb U hcs ℓ hxv hq0
  have hv := readerMap_props hrb hri U (twisted_cupOf (laws := laws) cs ℓ) (olin_cupOf (laws := laws) cs ℓ)
  have hvB := readerMap_props hrb hri _ (twisted_cupOf (laws := laws) cb ℓb) (olin_cupOf (laws := laws) cb ℓb)
  obtain ⟨yB, cB, hyB, hcB0, hfix⟩ := placedFix_of_factor hA hW hC hRd hrb hri hra snake hb hlsupp hmul htrp hT ρ hρ hFa
    U (U.take (lo xv.positions)) ((U.drop (lo xv.positions)).take (len xv.positions))
    (U.drop (lo xv.positions + len xv.positions)) (take_append_take_drop U _ _).symm hFe he
    (readerCup laws rd U cs ℓ) (obimod_ocomp_oadj_twisted _ hv.1 hv.2.1 hv.2.2.1)
    (readerWord_density (oadj_readerWord_of hrb hra U) _ hv.2.2.2) (hneuCap U cs hcs ℓ) hc0 hc
    (readerCup laws rd _ cb ℓb) (bendActual_readerCup hA hW hC hrb hra _ cb ℓb) hvB.1 hvB.2.1 hvB.2.2.1 hvB.2.2.2
    (hneuCap _ cb hcb ℓb) yh hTh
  refine ⟨_, _, _, (take_append_take_drop U _ _).symm, yB, cB, ?_, ?_, hyB, hcB0, hfix⟩
  · simp only [List.length_take]
    omega
  · simp only [List.length_take, List.length_drop]
    omega

open HullProduct in
/-- **The bent density of a cap system at an atom is a product of homogeneous blocks** (Section 15):
for a cap system on a word of pieces `U` live from `e`, whose cap systems have neutral bent densities, with unit trace
`c ≠ 0` of `e x` for the bent density `x = bend_U(v v^*)` of `v = Θ_U ∘ C^*`, in a reading at `e` with the parity of the
datum the operator of `e x` is `c F F^*` with `F` the product of homogeneous blocks at the positions of the caps, the
last cap first, and `‖F‖² = 1`. -/
theorem exists_blockForm_bentCap (hA : W.CarriesActual CL X Ch) (hW : W.Laws) (hC : Ch.Laws) (hRd : W.ReaderLaws rd)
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
    (hneuCap : ∀ (M : List (Fin V.pieces)) (cs' : Expr R.signature (M.map V.base) []), IsCapSystem cs' →
      ∀ ℓ', W.NeutralMap (U := []) (W.bentCap Ch M cs' ℓ'))
    (U : List (Fin V.pieces)) {cs : Expr R.signature (U.map V.base) []} (hcs : IsCapSystem cs)
    (ℓ : Expr.Labels R.Perms R.readerCount cs) {e e' : W.Atom} (hFe : Fa e) (hpar : par e = V.parity)
    (he : W.trm rd e U = some e') {c : L.K} (hc0 : c ≠ 0)
    (hc : ocut R e.1 (ocomp laws (oadj laws (W.unitWord (U.map Ch.ty))) (W.bentCap Ch U cs ℓ)) =
      c • ocut R e.1 (oid laws [])) :
    ∃ bl : List ((List ℕ → ℂ) × List ℕ),
      bl.map Prod.snd = (capVertices cs ℓ (List.range (U.map V.base).length)).reverse.map CapVertex.positions ∧
      (∀ B ∈ bl, HomogAt V.spin V.parity U B.2 B.1) ∧ nsq V.spin U (blkProd (wordProfile V.parity U) bl) = 1 ∧
      (ρ e).op U (ocut R e.1 (W.bentCap Ch U cs ℓ)) = L.complexEmbedding c •
        vecMulVec (fun s => blkProd (wordProfile V.parity U) bl (wordIdxNats s))
          (Star.star fun s => blkProd (wordProfile V.parity U) bl (wordIdxNats s)) := by
  have hfixes₀ := placedFixes_bentCap hA hW hC hRd hrb hri hra snake hb hlsupp hmul htrp hT ρ hρ hFa hneuCap U hcs ℓ
      hFe he
    hc0 hc
  have hv := readerMap_props hrb hri U (twisted_cupOf (laws := laws) cs ℓ) (olin_cupOf (laws := laws) cs ℓ)
  set g := (R.topLabel cs ℓ)⁻¹ with hg
  have he₀ : R.IsCentral (R.slotAction g⁻¹ *ᵥ e.1) := PhaseMember.isCentral_slotAction laws _ e.2.1.1
  have hee : R.prod (R.slotAction g⁻¹ *ᵥ e.1) (R.slotAction g⁻¹ *ᵥ e.1) = R.slotAction g⁻¹ *ᵥ e.1 := by
    rw [← R.slotAction_prod laws, e.2.2.2.1]
  have hes : R.star (R.slotAction g⁻¹ *ᵥ e.1) = R.slotAction g⁻¹ *ᵥ e.1 := by
    rw [← R.slotAction_star laws, e.2.2.1]
  have hge : R.slotAction g *ᵥ (R.slotAction g⁻¹ *ᵥ e.1) = e.1 := PhaseMember.slotAction_inv_cancel laws _ e.1
  have hB : Built U.length ((capVertices cs ℓ (List.range (U.map V.base).length)).reverse.map CapVertex.positions) := by
    have h := built_capVertices hcs ℓ
    convert h using 1
    simp
  have hfixes : ∀ q ∈ (capVertices cs ℓ (List.range (U.map V.base).length)).reverse.map CapVertex.positions, q ≠ [] →
      ∃ (Lw Mw Rw : List (Fin V.pieces)) (hLMR : U = Lw ++ Mw ++ Rw) (y : R.OMap [] (W.wword (Mw.map Ch.ty)))
        (cB : L.K), Lw.length = lo q ∧ Mw.length = len q ∧ W.NormProj CL X Ch e Mw y ∧ cB ≠ 0 ∧
        W.stateMul ((Lw ++ Mw ++ Rw).map Ch.ty) (ocut R e.1 (W.placeMidP Ch.ty Lw Mw Rw (cB • y)))
          (hLMR ▸ ocut R e.1 (W.bentCap Ch U cs ℓ)) = cB • (hLMR ▸ ocut R e.1 (W.bentCap Ch U cs ℓ)) := by
    intro q hq hq0
    refine hfixes₀ q ?_ hq0
    rw [List.map_reverse, List.mem_reverse] at hq
    exact hq
  have hxN : W.NeutralAt e (U := []) (ocut R e.1 (W.bentCap Ch U cs ℓ)) :=
    ⟨neutralMap_ocut hW e.2.1 (hneuCap U cs hcs ℓ), ocut_ocut_atom e _⟩
  have hc' : L.complexEmbedding c ≠ 0 := fun h0 => hc0 ((map_eq_zero L.complexEmbedding).mp h0)
  suffices key : ∀ (P : Fin V.pieces → ℕ → ZMod 2) (ρe : W.AtomReading Ch.ty V.spin P e), ρe.Laws →
      P = V.parity → ∃ bl : List ((List ℕ → ℂ) × List ℕ),
        bl.map Prod.snd = (capVertices cs ℓ (List.range (U.map V.base).length)).reverse.map CapVertex.positions ∧
        (∀ B ∈ bl, HomogAt V.spin V.parity U B.2 B.1) ∧ nsq V.spin U (blkProd (wordProfile V.parity U) bl) = 1 ∧
        ρe.op U (ocut R e.1 (W.bentCap Ch U cs ℓ)) = L.complexEmbedding c •
          vecMulVec (fun s => blkProd (wordProfile V.parity U) bl (wordIdxNats s))
            (Star.star fun s => blkProd (wordProfile V.parity U) bl (wordIdxNats s)) by
    exact key (par e) (ρ e) (hρ e hFe) hpar
  intro P ρe hρe hP
  subst hP
  obtain ⟨φ, hφop, -, hφn⟩ := op_bentDensity hW hC hRd hrb hri hra snake hb hlsupp hmul U he ρe hρe
    (readerCup laws rd U cs ℓ) (bendActual_readerCup hA hW hC hrb hra U cs ℓ) hv.1 hv.2.1 hv.2.2.1 hv.2.2.2 he₀ hee
    hes hge (hneuCap U cs hcs ℓ) hc0 hc
  obtain ⟨s₀, hs₀⟩ : ∃ s₀, φ s₀ ≠ 0 := by
    by_contra h
    have h0 : ∀ s, φ s = 0 := fun s => by
      by_contra hs
      exact h ⟨s, hs⟩
    simp [h0] at hφn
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

/-! ### The cap systems in the test of the marginals -/

variable (laws) in
/-- The cup state of a cap system read on a word of pieces over its word. -/
abbrev cupOn (U : List (Fin V.pieces)) {w : List (Fin R.letters)} (hw : U.map V.base = w)
    (cs : Expr R.signature w []) (ℓ : Expr.Labels R.Perms R.readerCount cs) : R.OMap [] (U.map V.base) :=
  ocast R rfl hw.symm (cupOf laws cs ℓ)

variable (W Ch) in
/-- **The unit spinor of every cap system at an atom** (Section 15): a unit spinor of the bent density of its cup
state with blocks at the positions of the caps, the last cap first, when one exists, else `0`. -/
def capSpinorAt {P : Fin V.pieces → ℕ → ZMod 2} {e : W.Atom} (ρ : W.AtomReading Ch.ty V.spin P e) :
    V.CapSpinorFn := fun U {w} cs ℓ =>
  if hw : U.map V.base = w then
    W.spinorOf Ch ρ U (cupOn laws U hw cs ℓ) ((capVertices cs ℓ (List.range w.length)).reverse.map CapVertex.positions)
  else 0

/-- The spinor of a cap system at an atom is the spinor of its cup at the positions of its cap vertices, in reverse
order. -/
theorem capSpinorAt_eq {P : Fin V.pieces → ℕ → ZMod 2} {e : W.Atom} (ρ : W.AtomReading Ch.ty V.spin P e)
    (U : List (Fin V.pieces)) {w : List (Fin R.letters)} (hw : U.map V.base = w) (cs : Expr R.signature w [])
    (ℓ : Expr.Labels R.Perms R.readerCount cs) :
    W.capSpinorAt Ch ρ U cs ℓ = W.spinorOf Ch ρ U (cupOn laws U hw cs ℓ)
      ((capVertices cs ℓ (List.range w.length)).reverse.map CapVertex.positions) := by
  unfold capSpinorAt
  rw [dite_eq_left hw]

/-- **A cap system whose cut cup density has nonzero trace has a unit spinor** (Section 15). -/
theorem exists_unitSpinorAt_cap (hA : W.CarriesActual CL X Ch) (hW : W.Laws) (hC : Ch.Laws) (hRd : W.ReaderLaws rd)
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
    (hneuCap : ∀ (M : List (Fin V.pieces)) (cs' : Expr R.signature (M.map V.base) []), IsCapSystem cs' →
      ∀ ℓ', W.NeutralMap (U := []) (W.bentCap Ch M cs' ℓ'))
    (hreach : ∀ (a : Fin V.pieces) (e : W.Atom), ocut R e.1 (rd a) ≠ 0 → W.reach rd a e ≠ none)
    (U : List (Fin V.pieces)) {cs : Expr R.signature (U.map V.base) []} (hcs : IsCapSystem cs)
    (ℓ : Expr.Labels R.Perms R.readerCount cs) {e : W.Atom} (hFe : Fa e) (hpar : par e = V.parity)
    (hD : densTrace laws rd e U (cupOf laws cs ℓ) ≠ 0) :
    ∃ F, W.UnitSpinorAt Ch (ρ e) U (cupOf laws cs ℓ)
      ((capVertices cs ℓ (List.range (U.map V.base).length)).reverse.map CapVertex.positions) F := by
  have hN := hneuCap U cs hcs ℓ
  have hcl : W.NeutralAt e (U := []) (U' := [])
      (ocut R e.1 (ocomp laws (oadj laws (W.unitWord (U.map Ch.ty))) (W.bentCap Ch U cs ℓ))) :=
    ⟨neutralMap_ocut hW e.2.1 (neutralMap_ocomp hW hN (neutralMap_oadj hW (neutralMap_unitWord hW _))),
      ocut_ocut_atom e _⟩
  obtain ⟨c, hc⟩ := exists_eq_smul_ocut_oid hW (hρ e hFe) hcl
  have hc0 : c ≠ 0 := by
    intro h0
    apply hD
    cases htr : W.trm rd e U with
    | none => exact densTrace_eq_zero_of_trm hreach U _ e htr
    | some e' => rw [densTrace_eq hW hC hRd hrb hri hra snake hb hlsupp U (twisted_cupOf cs ℓ) (olin_cupOf cs ℓ)
        hN htr hc, h0, zero_mul]
  obtain ⟨e', he⟩ := exists_trm_of_unitTrace hW hC hreach U (cupOf laws cs ℓ) hc0 hc
  obtain ⟨bl, hbl, hhom, hn1, hop⟩ := exists_blockForm_bentCap hA hW hC hRd hrb hri hra snake hb hlsupp hmul htrp hT
    ρ hρ hFa hneuCap U hcs ℓ hFe hpar he hc0 hc
  exact ⟨_, c, hc0, hc, hop, hn1, bl, hbl, hhom, rfl⟩

end CapFixes

end WholeLifts

end RecordDatum

end SymPlGH.Evaluation.Odd.Record
