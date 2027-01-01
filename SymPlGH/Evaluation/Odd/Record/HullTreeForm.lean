module

public import SymPlGH.Evaluation.Odd.Record.HullMarginals
public import SymPlGH.Evaluation.Odd.Record.GramZero

@[expose] public section

attribute [local simp] Function.swap

/-!
# The bent density of a flat tree at an atom is a product of homogeneous blocks

See Section 15.

For a tree state `t` without grows on a word of pieces `U`, read by the readers of `U` as `v = Θ_U ∘ termOf t ℓ`
(`readerTerm`), the bent density `x = bend_U(v v^*)` (`bentTree`) cut by an atom `e` from which the path `U` is live,
with unit trace `c ≠ 0` on `e`, has operator `c F F^*` in a reading at `e`, `F` a product of homogeneous blocks at the
groups of the vertices with `‖F‖² = 1` (`exists_blockForm_bentTree`).

At the hull `L M R'` of a nonempty group, `v = (Θ_L ⊗ v_B ⊗ Θ_{R'}) y` with `v_B` the reader term of a subtree. The unit
trace `c_B` of the bent density of `v_B` at the atom `k` reached after `L` is a scalar (`exists_eq_smul_ocut_oid`), and
it is nonzero: `c_B = 0` makes `v_B^* v_B` vanish on `α_g⁻¹ k`, so `k v_B`, `e v`, `e x` and `c` vanish
(`ocut_hull_eq_zero`). The normalized bent density of `v_B` transported along `L` is a normalized projection state at
`e`, and its placed state multiplies `e x` by `c_B` (`placedFix_of_factor`, `placedFixes_bentTree`).
-/

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open PlanarCounting.Statement (ExactFieldPresentation)
open Matrix Bend

namespace RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}

/-- A composite after a map commuting with the left multiplications keeps the twist. -/
theorem twisted_ocomp_of_leftComm {u v w : List (Fin R.letters)} {g : R.OMap v w} {f : R.OMap u v} {h : R.Perms}
    (hg : R.LeftComm laws g) (hf : R.Twisted laws h (atUnit (R.regAlgebra laws) f)) :
    R.Twisted laws h (atUnit (R.regAlgebra laws) (ocomp laws g f)) := by
  intro x
  rw [atUnit_ocomp, Matrix.mul_assoc, hf x, ← Matrix.mul_assoc, ← hg, Matrix.mul_assoc]

namespace WholeLifts

variable {W : R.WholeLifts laws} {q : ℕ} {CL : RecordCodeLegs R laws q} {X : LegGens R q}

/-! ### The reader terms and bent densities of tree states -/

section Terms

variable {p : ℕ} {base : Fin p → Fin R.letters} {rd : R.PieceReaders base} {Ch : W.LocalCharts rd}

variable (laws rd) in
/-- **The state of a tree read by the readers of its word**: `Θ_U ∘ termOf t ℓ`. -/
abbrev readerTerm (U : List (Fin p)) (t : Expr R.signature [] (U.map base))
    (ℓ : Expr.Labels R.Perms R.readerCount t) : R.OMap [] (U.map base) :=
  ocomp laws (readerWord laws rd U) (termOf R laws t ℓ)

variable (W) in
/-- **The bent density of a tree state**: `bend_U(v v^*)` for the reader term `v = Θ_U ∘ termOf t ℓ`. -/
abbrev bentTree (Ch : W.LocalCharts rd) (U : List (Fin p)) (t : Expr R.signature [] (U.map base))
    (ℓ : Expr.Labels R.Perms R.readerCount t) : R.OMap [] (W.wword (U.map Ch.ty)) :=
  W.bend Ch U (ocomp laws (readerTerm laws rd U t ℓ) (oadj laws (readerTerm laws rd U t ℓ)))

/-- **A twisted state linear on both sides read by the readers of its word** is twisted, linear on both sides and
fixed by the readers. -/
theorem readerMap_props (hrb : ∀ a, R.OBimod laws (rd a)) (hri : ∀ a, ocomp laws (rd a) (rd a) = rd a)
    (U : List (Fin p)) {f : R.OMap [] (U.map base)} {g : R.Perms}
    (hft : R.Twisted laws g (atUnit (R.regAlgebra laws) f)) (hfl : R.OLin laws f) :
    R.Twisted laws g (atUnit (R.regAlgebra laws) (ocomp laws (readerWord laws rd U) f)) ∧
      R.OLin laws (ocomp laws (readerWord laws rd U) f) ∧ R.LeftLinear (ocomp laws (readerWord laws rd U) f) ∧
      ocomp laws (readerWord laws rd U) (ocomp laws (readerWord laws rd U) f) =
        ocomp laws (readerWord laws rd U) f := by
  have hΘ := obimod_readerWord_of laws hrb U
  refine ⟨twisted_ocomp_of_leftComm hΘ.2.1 hft, olin_ocomp hΘ.2.2 hfl, R.leftLinear_compNode laws hΘ.1 _, ?_⟩
  rw [ocomp_assoc, readerWord_idem_of laws hrb hri U]

/-- The bend of the zero endomorphism vanishes. -/
theorem bend_zero (U : List (Fin p)) : W.bend Ch U (0 : R.OMap (U.map base) (U.map base)) = 0 := by
  unfold bend unbendMap
  rw [otensor_zero_left, ocomp_zero_left, ocast_zero, ocomp_zero_right]

/-- **The bent density of a state vanishing on an atom vanishes there.** -/
theorem ocut_bend_density_eq_zero (hW : W.Laws) (hC : Ch.Laws) (U : List (Fin p)) {e : W.Atom}
    {v : R.OMap [] (U.map base)} (hv0 : ocut R e.1 v = 0) :
    ocut R e.1 (W.bend Ch U (ocomp laws v (oadj laws v))) = 0 := by
  have hec : R.IsCentral e.1 := e.2.1.1
  rw [← bend_ocut hW hC U hec, ocut_ocomp, hv0, ocomp_zero_left, bend_zero]

/-- **The unit trace of a state vanishing on an atom is the scalar `0`.** -/
theorem scalar_eq_zero_of_ocut (hW : W.Laws) {e : W.Atom} {M : List W.T} {x : R.OMap [] (W.wword M)}
    (hx0 : ocut R e.1 x = 0) {c : L.K}
    (hc : ocut R e.1 (ocomp laws (oadj laws (W.unitWord M)) x) = c • ocut R e.1 (oid laws [])) : c = 0 := by
  have hua := obimod_oadj laws (W.obimod_unitWord hW M)
  have hec : R.IsCentral e.1 := e.2.1.1
  rw [← ocomp_ocut_right laws hec _ _ hua.1 hua.2.1, hx0, ocomp_zero_right] at hc
  have hne : ocut R e.1 (oid laws []) ≠ 0 := VerificationInput.ocut_oid_nil_ne_zero (laws := laws) e.2.2.2.2.1
  exact (smul_eq_zero.mp hc.symm).resolve_right hne

/-- **A vanishing interval scalar makes the state vanish on the atom** (Theorem 15.20: `f^* h f = λ h 1` with `λ > 0`
when `h f ≠ 0`): on a path `L M R'` along which `e` reaches `k = α_g(k₀)` after `L`, for a state `v_B` of `M` twisted
by `α_g` and linear on both sides with `v_B^* v_B = 0` on `k₀`, the state `(Θ_L ⊗ v_B ⊗ Θ_{R'}) y` vanishes on `e`. -/
theorem ocut_hull_eq_zero (Lw Mw Rw : List (Fin p)) {e k : W.Atom} (he : W.trm rd e Lw = some k)
    (vB : R.OMap [] (Mw.map base)) {g : R.Perms} (hv : R.Twisted laws g (atUnit (R.regAlgebra laws) vB))
    (hvl : R.OLin laws vB) (hvL : R.LeftLinear vB) {k₀ : R.Reg → L.K} (hk₀ : R.IsCentral k₀)
    (hkk : R.prod k₀ k₀ = k₀) (hks : R.star k₀ = k₀) (hgk : R.slotAction g *ᵥ k₀ = k.1)
    (h0 : ocut R k₀ (ocomp laws (oadj laws vB) vB) = 0) (y : R.OMap [] (Lw.map base ++ [] ++ Rw.map base)) :
    ocut R e.1 (ocomp laws (otensor laws (otensor laws (readerWord laws rd Lw) vB) (readerWord laws rd Rw)) y) =
      0 := by
  have hσ : ocomp laws (oadj laws (ocut R (R.slotAction g *ᵥ k₀) vB)) (ocut R (R.slotAction g *ᵥ k₀) vB) = 0 := by
    have h := oadj_ocomp_ocut_twisted vB hv hvl hvL hk₀ hkk hks (c := 0) (by rw [h0, zero_smul])
    rw [zero_smul] at h
    exact h
  have hkv0 : ocut R k.1 vB = 0 := by
    rw [← hgk]
    exact RecordDatum.eq_zero_of_oadj_ocomp_eq_zero
      (leftLinear_ocut laws (PhaseMember.isCentral_slotAction laws g hk₀) hvL) hσ
  have hec : R.IsCentral e.1 := e.2.1.1
  have hkc : R.IsCentral k.1 := k.2.1.1
  have hP : ocut R e.1 (readerWord laws rd Lw) = rcut laws k.1 (readerWord laws rd Lw) := W.trm_some rd e Lw k he
  rw [ocut_ocomp, ← otensor_ocut_left laws hec, ← otensor_ocut_left laws hec, hP,
    otensor_rcut_left laws hkc _ _ hvL, hkv0, otensor_zero_right, otensor_zero_left, ocomp_zero_left]

/-- **The cut bent densities of the reader term of a tree state are cuts of physical maps** when the readers and charts
carry the actual neutral diagrams Lemma 17.24: the reader term is the reader state of the physical term of the tree,
which is twisted and linear on both sides. -/
theorem bendActual_readerTerm (hA : W.CarriesActual CL X Ch) (hW : W.Laws) (hC : Ch.Laws)
    (hrb : ∀ a, R.OBimod laws (rd a)) (hra : ∀ a, oadj laws (rd a) = rd a) (U : List (Fin p))
    (t : Expr R.signature [] (U.map base)) (ℓ : Expr.Labels R.Perms R.readerCount t) :
    W.BendActual CL X Ch U (readerTerm laws rd U t ℓ) :=
  hA.bend hW hC hrb hra U (w := termOf R laws t ℓ) ⟨opinHolds_termOf CL X t ℓ, opinHolds_oadj_termOf CL X t ℓ⟩
    (obimod_ocomp_oadj_twisted _ (twisted_termOf (R := R) (laws := laws) t ℓ) (olin_termOf laws t ℓ)
      (R.term_leftLinear laws t ℓ))

/-- **The cut bent density of a tree state is an actual neutral diagram** when the bent density is neutral and the
readers and charts carry the actual neutral diagrams Lemma 17.24. -/
theorem bentTree_mem_actDiag (hA : W.CarriesActual CL X Ch) (hW : W.Laws) (hC : Ch.Laws)
    (hrb : ∀ a, R.OBimod laws (rd a)) (hra : ∀ a, oadj laws (rd a) = rd a) (U : List (Fin p))
    (t : Expr R.signature [] (U.map base)) (ℓ : Expr.Labels R.Perms R.readerCount t)
    (hN : W.NeutralMap (U := []) (W.bentTree Ch U t ℓ)) (e : W.Atom) :
    ocut R e.1 (W.bentTree Ch U t ℓ) ∈ W.actDiag CL X e.1 [] (U.map Ch.ty) :=
  ⟨neutralMap_ocut hW e.2.1 hN, bendActual_readerTerm hA hW hC hrb hra U t ℓ e⟩

end Terms

/-! ### The placed hull projections of a flat tree -/

section Fixes

variable {V : VerShared R laws} {proj : R.LetterProjections V.base}
  {pass : R.Passages V.base} {rd : R.PieceReaders V.base} {Ch : W.LocalCharts rd}

/-- **The placed hull projection of a factor, explicitly** (`placedFix_of_factor` with its witness): the atom `k`
reached after `L`, the unit trace `c_B ≠ 0` of the bent density of `v_B` at `k`, the normalized projection state `y_B`,
the transport along `L` of `c_B⁻¹ k bend_M(v_B v_B^*)`, and the fix of `e x` by its placed state. -/
theorem placedFix_of_factor_eq (hA : W.CarriesActual CL X Ch) (hW : W.Laws) (hC : Ch.Laws) (hRd : W.ReaderLaws rd)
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
    (U Lw Mw Rw : List (Fin V.pieces)) (hLMR : U = Lw ++ Mw ++ Rw) {e e' : W.Atom} (hFe : Fa e) (he : W.trm rd e U =
        some e')
    (v : R.OMap [] (U.map V.base)) (hBv : R.OBimod laws (ocomp laws v (oadj laws v)))
    (hvrv : ocomp laws (readerWord laws rd U) (ocomp laws (ocomp laws v (oadj laws v)) (readerWord laws rd U)) =
      ocomp laws v (oadj laws v))
    (hx : W.NeutralMap (U := []) (W.bend Ch U (ocomp laws v (oadj laws v)))) {c : L.K} (hc0 : c ≠ 0)
    (hc : ocut R e.1 (ocomp laws (oadj laws (W.unitWord (U.map Ch.ty))) (W.bend Ch U (ocomp laws v (oadj laws v)))) =
      c • ocut R e.1 (oid laws []))
    (vB : R.OMap [] (Mw.map V.base)) (hσB : W.BendActual CL X Ch Mw vB) {g : R.Perms}
    (hvB : R.Twisted laws g (atUnit (R.regAlgebra laws) vB)) (hvBl : R.OLin laws vB) (hvBL : R.LeftLinear vB)
    (hvBr : ocomp laws (readerWord laws rd Mw) vB = vB)
    (hxB : W.NeutralMap (U := []) (W.bend Ch Mw (ocomp laws vB (oadj laws vB))))
    (y : R.OMap [] (Lw.map V.base ++ [] ++ Rw.map V.base))
    (hvy : HEq v (ocomp laws (otensor laws (otensor laws (readerWord laws rd Lw) vB) (readerWord laws rd Rw)) y)) :
    ∃ (k : W.Atom) (cB : L.K), W.trm rd e Lw = some k ∧
      ocut R k.1 (ocomp laws (oadj laws (W.unitWord (Mw.map Ch.ty))) (W.bend Ch Mw (ocomp laws vB (oadj laws vB)))) =
        cB • ocut R k.1 (oid laws []) ∧ cB ≠ 0 ∧
      W.NormProj CL X Ch e Mw (W.transportPath Ch (U := []) Lw
        (cB⁻¹ • ocut R k.1 (W.bend Ch Mw (ocomp laws vB (oadj laws vB))))) ∧
      W.stateMul ((Lw ++ Mw ++ Rw).map Ch.ty) (ocut R e.1 (W.placeMidP Ch.ty Lw Mw Rw (cB • W.transportPath Ch (U := [])
          Lw (cB⁻¹ • ocut R k.1 (W.bend Ch Mw (ocomp laws vB (oadj laws vB)))))))
        (hLMR ▸ ocut R e.1 (W.bend Ch U (ocomp laws v (oadj laws v)))) =
      cB • (hLMR ▸ ocut R e.1 (W.bend Ch U (ocomp laws v (oadj laws v)))) := by
  subst hLMR
  have hvy' : v = ocast R rfl (by simp)
      (ocomp laws (otensor laws (otensor laws (readerWord laws rd Lw) vB) (readerWord laws rd Rw)) y) :=
    eq_of_heq (hvy.trans (heq_ocast _ _ _).symm)
  -- the atoms along the path
  obtain ⟨k, hek, k', hkM⟩ : ∃ k, W.trm rd e Lw = some k ∧ ∃ k', W.trm rd k Mw = some k' := by
    have happ : ∀ (e : W.Atom) (A B : List (Fin V.pieces)),
        W.trm rd e (A ++ B) = (W.trm rd e A).bind fun k => W.trm rd k B := by
      intro e A B
      induction A generalizing e with
      | nil => rfl
      | cons a A ih =>
        rw [List.cons_append, trm_cons, trm_cons, Option.bind_assoc]
        exact congrArg (Option.bind (W.reach rd a e)) (funext fun k => ih k)
    have he2 := he
    rw [happ, happ] at he2
    obtain ⟨k1, hk1, -⟩ := Option.bind_eq_some_iff.mp he2
    obtain ⟨k, hk, hk'⟩ := Option.bind_eq_some_iff.mp hk1
    exact ⟨k, hk, k1, hk'⟩
  -- the input cut of the factor
  have hk₀ : R.IsCentral (R.slotAction g⁻¹ *ᵥ k.1) := PhaseMember.isCentral_slotAction laws g⁻¹ k.2.1.1
  have hkk : R.prod (R.slotAction g⁻¹ *ᵥ k.1) (R.slotAction g⁻¹ *ᵥ k.1) = R.slotAction g⁻¹ *ᵥ k.1 := by
    rw [← R.slotAction_prod laws, k.2.2.2.1]
  have hks : R.star (R.slotAction g⁻¹ *ᵥ k.1) = R.slotAction g⁻¹ *ᵥ k.1 := by
    rw [← R.slotAction_star laws, k.2.2.1]
  have hgk : R.slotAction g *ᵥ (R.slotAction g⁻¹ *ᵥ k.1) = k.1 := PhaseMember.slotAction_inv_cancel laws g k.1
  -- the unit trace of the bent density of the factor at `k` is a scalar
  have hfN : W.NeutralAt k (U := []) (U' := []) (ocut R k.1 (ocomp laws (oadj laws (W.unitWord (Mw.map Ch.ty)))
      (W.bend Ch Mw (ocomp laws vB (oadj laws vB))))) :=
    ⟨neutralMap_ocut hW k.2.1 (neutralMap_ocomp hW hxB (W.neutralMap_oadj hW (W.neutralMap_unitWord hW _))),
      ocut_ocut_atom k _⟩
  obtain ⟨cB, hcBk⟩ := exists_eq_smul_ocut_oid hW (hρ k (hFa Lw hFe hek)) hfN
  -- the scalar on the input cut
  have hgram := oadj_ocomp_of_bentDensity hW hC hRd hrb hri hra snake hb hlsupp Mw hkM vB hvB hvBl hvBL hvBr hk₀
    hgk hxB hcBk
  -- the scalar is nonzero
  have hcB0 : cB ≠ 0 := by
    intro hcB
    apply hc0
    have h0 : ocut R (R.slotAction g⁻¹ *ᵥ k.1) (ocomp laws (oadj laws vB) vB) = 0 := by
      rw [hgram, hcB, zero_smul]
    have hv0 : ocut R e.1 v = 0 := by
      rw [hvy', ocut_ocast, ocut_hull_eq_zero Lw Mw Rw hek vB hvB hvBl hvBL hk₀ hkk hks hgk h0 y, ocast_zero]
    exact scalar_eq_zero_of_ocut hW (ocut_bend_density_eq_zero hW hC _ hv0) hc
  -- the normalized bent density of the factor, transported along `L`
  have hzk := normProj_bentDensity hW hC hRd hrb hri hra snake hb hlsupp hmul Mw hkM vB hσB hvB hvBl hvBL hvBr
    hk₀ hkk hks hgk hxB hcB0 hcBk
  have hyB := normProj_transportPath hA hW hrb hra hT Lw hek hzk
  refine ⟨k, cB, hek, hcBk, hcB0, hyB, ?_⟩
  have hz : cB • cB⁻¹ • ocut R k.1 (W.bend Ch Mw (ocomp laws vB (oadj laws vB))) =
      ocut R k.1 (W.bend Ch Mw (ocomp laws vB (oadj laws vB))) := by
    rw [smul_smul, mul_inv_cancel₀ hcB0, one_smul]
  have hsm : cB • W.transportPath Ch (U := []) Lw (cB⁻¹ • ocut R k.1 (W.bend Ch Mw (ocomp laws vB (oadj laws vB)))) =
      W.transportPath Ch (U := []) Lw (ocut R k.1 (W.bend Ch Mw (ocomp laws vB (oadj laws vB)))) :=
    (transportPath_smul Lw cB _).symm.trans (congrArg (W.transportPath Ch (U := []) Lw) hz)
  exact (congrArg (fun Y => W.stateMul ((Lw ++ Mw ++ Rw).map Ch.ty) (ocut R e.1 (W.placeMidP Ch.ty Lw Mw Rw Y))
    (ocut R e.1 (W.bend Ch (Lw ++ Mw ++ Rw) (ocomp laws v (oadj laws v))))) hsm).trans
    (stateMul_placed_bentDensity hW hC hRd hrb hri hra snake hlsupp hmul htrp Lw Mw Rw hek he vB hvB hvBl hvBL
      hvBr hk₀ hkk hgk hgram hxB y v hvy' hBv hvrv hx)

/-- **The placed hull projection of a factor fixes the bent density** (Section 15): for a state `v` of a
path `U = L M R'` live from `e` whose bent density `x = bend_U(v v^*)` is neutral with unit trace `c ≠ 0` on `e`, and
`v ≅ (Θ_L ⊗ v_B ⊗ Θ_{R'}) y` for a state `v_B` of `M` with actual cut bent densities, twisted by `α_g`, linear on both
sides, fixed by its readers and with neutral bent density, there is a normalized projection state `y_B` of `M` at `e`
and a scalar `c_B ≠ 0` whose placed state `e(u_L ⊗ c_B y_B ⊗ u_{R'})` multiplies `e x` by `c_B`: `y_B` is the transport
along `L` of the normalized bent density of `v_B` at the atom `k` reached after `L`, `c_B` its unit trace there. The
action of a product of states is the composite of the actions (Lemma 15.17) and the transport along
`L` keeps the neutral
maps, the cut and the passage of the readers, and the states, their products, unit traces and pairings (Lemma 15.17). -/
theorem placedFix_of_factor (hA : W.CarriesActual CL X Ch) (hW : W.Laws) (hC : Ch.Laws) (hRd : W.ReaderLaws rd)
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
    (U Lw Mw Rw : List (Fin V.pieces)) (hLMR : U = Lw ++ Mw ++ Rw) {e e' : W.Atom} (hFe : Fa e) (he : W.trm rd e U =
        some e')
    (v : R.OMap [] (U.map V.base)) (hBv : R.OBimod laws (ocomp laws v (oadj laws v)))
    (hvrv : ocomp laws (readerWord laws rd U) (ocomp laws (ocomp laws v (oadj laws v)) (readerWord laws rd U)) =
      ocomp laws v (oadj laws v))
    (hx : W.NeutralMap (U := []) (W.bend Ch U (ocomp laws v (oadj laws v)))) {c : L.K} (hc0 : c ≠ 0)
    (hc : ocut R e.1 (ocomp laws (oadj laws (W.unitWord (U.map Ch.ty))) (W.bend Ch U (ocomp laws v (oadj laws v)))) =
      c • ocut R e.1 (oid laws []))
    (vB : R.OMap [] (Mw.map V.base)) (hσB : W.BendActual CL X Ch Mw vB) {g : R.Perms}
    (hvB : R.Twisted laws g (atUnit (R.regAlgebra laws) vB)) (hvBl : R.OLin laws vB) (hvBL : R.LeftLinear vB)
    (hvBr : ocomp laws (readerWord laws rd Mw) vB = vB)
    (hxB : W.NeutralMap (U := []) (W.bend Ch Mw (ocomp laws vB (oadj laws vB))))
    (y : R.OMap [] (Lw.map V.base ++ [] ++ Rw.map V.base))
    (hvy : HEq v (ocomp laws (otensor laws (otensor laws (readerWord laws rd Lw) vB) (readerWord laws rd Rw)) y)) :
    ∃ (yB : R.OMap [] (W.wword (Mw.map Ch.ty))) (cB : L.K), W.NormProj CL X Ch e Mw yB ∧ cB ≠ 0 ∧
      W.stateMul ((Lw ++ Mw ++ Rw).map Ch.ty) (ocut R e.1 (W.placeMidP Ch.ty Lw Mw Rw (cB • yB)))
        (hLMR ▸ ocut R e.1 (W.bend Ch U (ocomp laws v (oadj laws v)))) =
      cB • (hLMR ▸ ocut R e.1 (W.bend Ch U (ocomp laws v (oadj laws v)))) := by
  obtain ⟨k, cB, -, -, hcB0, hyB, hfix⟩ := placedFix_of_factor_eq hA hW hC hRd hrb hri hra snake hb hlsupp hmul htrp
    hT ρ hρ hFa U Lw Mw Rw hLMR hFe he v hBv hvrv hx hc0 hc vB hσB hvB hvBl hvBL hvBr hxB y hvy
  exact ⟨_, cB, hyB, hcB0, hfix⟩

open HullProduct in
/-- **Every nonempty group of a flat tree has a placed hull projection fixing its bent density** (Section 15): for a
tree state `t` without grows on a word of pieces `U` live from `e`, whose tree states have neutral bent densities, with
unit trace `c ≠ 0` of `e x` for the bent density `x = bend_U(v v^*)` of `v = Θ_U ∘ termOf t ℓ`, every nonempty group
`q` of its vertices has pieces `U = L M R'` with `|L| = lo q` and `|M| = len q`, a normalized projection state `y` of
`M` at `e` and a scalar `c_B ≠ 0` with `e(u_L ⊗ c_B y ⊗ u_{R'}) ⋆ e x = c_B e x`. -/
theorem placedFixes_bentTree (hA : W.CarriesActual CL X Ch) (hW : W.Laws) (hC : Ch.Laws) (hRd : W.ReaderLaws rd)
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
    (hneu : ∀ (M : List (Fin V.pieces)) (t' : Expr R.signature [] (M.map V.base)), IsFlatTreeState t' →
      ∀ ℓ', W.NeutralMap (U := []) (W.bentTree Ch M t' ℓ'))
    (U : List (Fin V.pieces)) {t : Expr R.signature [] (U.map V.base)} (ht : IsFlatTreeState t)
    (ℓ : Expr.Labels R.Perms R.readerCount t) {e e' : W.Atom} (hFe : Fa e) (he : W.trm rd e U = some e') {c : L.K}
        (hc0 : c ≠ 0)
    (hc : ocut R e.1 (ocomp laws (oadj laws (W.unitWord (U.map Ch.ty))) (W.bentTree Ch U t ℓ)) =
      c • ocut R e.1 (oid laws [])) :
    ∀ q ∈ (treeVertices R.slotAct t ℓ).map TreeVertex.positions, q ≠ [] →
      ∃ (Lw Mw Rw : List (Fin V.pieces)) (hLMR : U = Lw ++ Mw ++ Rw) (y : R.OMap [] (W.wword (Mw.map Ch.ty)))
        (cB : L.K), Lw.length = lo q ∧ Mw.length = len q ∧ W.NormProj CL X Ch e Mw y ∧ cB ≠ 0 ∧
        W.stateMul ((Lw ++ Mw ++ Rw).map Ch.ty) (ocut R e.1 (W.placeMidP Ch.ty Lw Mw Rw (cB • y)))
          (hLMR ▸ ocut R e.1 (W.bentTree Ch U t ℓ)) = cB • (hLMR ▸ ocut R e.1 (W.bentTree Ch U t ℓ)) := by
  intro q hq hq0
  obtain ⟨xv, hxv, rfl⟩ := List.mem_map.mp hq
  obtain ⟨a₁, M, a₂, -, -, -, -, h1, h2, hw, -, -⟩ := hullFact_of_flat (laws := laws) R.slotAct ht ℓ xv hxv hq0
  have hlen : lo xv.positions + len xv.positions ≤ U.length := by
    have e := congrArg List.length hw
    simp only [List.length_append, List.length_map] at e
    omega
  obtain ⟨tb, ℓb, yh, htb, -, hTh⟩ := readerHull_of_flat rd hrb R.slotAct U ht ℓ hxv hq0
  have hv := readerMap_props hrb hri U (twisted_termOf (R := R) (laws := laws) t ℓ) (olin_termOf laws t ℓ)
  have hvB := readerMap_props hrb hri _ (twisted_termOf (R := R) (laws := laws) tb ℓb) (olin_termOf laws tb ℓb)
  obtain ⟨yB, cB, hyB, hcB0, hfix⟩ := placedFix_of_factor hA hW hC hRd hrb hri hra snake hb hlsupp hmul htrp hT ρ hρ hFa
    U (U.take (lo xv.positions)) ((U.drop (lo xv.positions)).take (len xv.positions))
    (U.drop (lo xv.positions + len xv.positions)) (take_append_take_drop U _ _).symm hFe he
    (readerTerm laws rd U t ℓ) (obimod_ocomp_oadj_twisted _ hv.1 hv.2.1 hv.2.2.1)
    (readerWord_density (oadj_readerWord_of hrb hra U) _ hv.2.2.2) (hneu U t ht ℓ) hc0 hc
    (readerTerm laws rd _ tb ℓb) (bendActual_readerTerm hA hW hC hrb hra _ tb ℓb) hvB.1 hvB.2.1 hvB.2.2.1 hvB.2.2.2
    (hneu _ tb htb ℓb) yh hTh
  refine ⟨_, _, _, (take_append_take_drop U _ _).symm, yB, cB, ?_, ?_, hyB, hcB0, hfix⟩
  · simp only [List.length_take]
    omega
  · simp only [List.length_take, List.length_drop]
    omega

open HullProduct in
/-- **The bent density of a flat tree at an atom is a product of homogeneous blocks**
(Theorem 15.20; `u u^*` is an actual even projection whose image has rank one): for a tree state `t` without grows on
a word of pieces `U` live from `e`, whose tree states have neutral bent densities, with unit trace `c ≠ 0` of `e x`
for the bent density `x = bend_U(v v^*)` of `v = Θ_U ∘ termOf t ℓ`, in a reading at `e` with the parity of the datum
the operator of `e x` is `c F F^*` with `F` the product of homogeneous blocks at the positions of the vertices and
`‖F‖² = 1`. -/
theorem exists_blockForm_bentTree (hA : W.CarriesActual CL X Ch) (hW : W.Laws) (hC : Ch.Laws) (hRd : W.ReaderLaws rd)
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
    (hneu : ∀ (M : List (Fin V.pieces)) (t' : Expr R.signature [] (M.map V.base)), IsFlatTreeState t' →
      ∀ ℓ', W.NeutralMap (U := []) (W.bentTree Ch M t' ℓ'))
    (U : List (Fin V.pieces)) {t : Expr R.signature [] (U.map V.base)} (ht : IsFlatTreeState t)
    (ℓ : Expr.Labels R.Perms R.readerCount t) {e e' : W.Atom} (hFe : Fa e) (hpar : par e = V.parity) (he : W.trm rd e
        U = some e')
    {c : L.K} (hc0 : c ≠ 0)
    (hc : ocut R e.1 (ocomp laws (oadj laws (W.unitWord (U.map Ch.ty))) (W.bentTree Ch U t ℓ)) =
      c • ocut R e.1 (oid laws [])) :
    ∃ bl : List ((List ℕ → ℂ) × List ℕ), bl.map Prod.snd = (treeVertices R.slotAct t ℓ).map TreeVertex.positions ∧
      (∀ B ∈ bl, HomogAt V.spin V.parity U B.2 B.1) ∧ nsq V.spin U (blkProd (wordProfile V.parity U) bl) = 1 ∧
      (ρ e).op U (ocut R e.1 (W.bentTree Ch U t ℓ)) = L.complexEmbedding c •
        vecMulVec (fun s => blkProd (wordProfile V.parity U) bl (wordIdxNats s))
          (Star.star fun s => blkProd (wordProfile V.parity U) bl (wordIdxNats s)) := by
  have hfixes := placedFixes_bentTree hA hW hC hRd hrb hri hra snake hb hlsupp hmul htrp hT ρ hρ hFa hneu U ht ℓ hFe he
    hc0 hc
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
  have hB : Built U.length ((treeVertices R.slotAct t ℓ).map TreeVertex.positions) := by
    have h := built_treeVertices (act := R.slotAct) ht ℓ
    rwa [List.length_map] at h
  have hxN : W.NeutralAt e (U := []) (ocut R e.1 (W.bentTree Ch U t ℓ)) :=
    ⟨neutralMap_ocut hW e.2.1 (hneu U t ht ℓ), ocut_ocut_atom e _⟩
  have hc' : L.complexEmbedding c ≠ 0 := fun h0 => hc0 ((map_eq_zero L.complexEmbedding).mp h0)
  -- over a reading at `e` with the parity of the datum
  suffices key : ∀ (P : Fin V.pieces → ℕ → ZMod 2) (ρe : W.AtomReading Ch.ty V.spin P e), ρe.Laws →
      P = V.parity → ∃ bl : List ((List ℕ → ℂ) × List ℕ),
        bl.map Prod.snd = (treeVertices R.slotAct t ℓ).map TreeVertex.positions ∧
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
    hes hge (hneu U t ht ℓ) hc0 hc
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

open HullProduct in
/-- **The marginal of the bent density of a flat tree at a vertex is a normalized projection
state** (Theorem 15.20; each block density is the marginal of the actual whole density taken by the neutral units):
when the operator of the cut bent density `e x` of a tree state is `c F F^*`, `c ≠ 0`, `F` the product of homogeneous
blocks at the positions of the vertices with `‖F‖² = 1`, at every vertex the marginal diagram after `c⁻¹ e x` is a
normalized projection state `y` of the letters at the positions of the vertex, and the marginal of the density of `F`
there is `‖F‖²` times the density of the stored column of `y`. -/
theorem exists_normProj_vertexMarginal (hA : W.CarriesActual CL X Ch) (hW : W.Laws) (hC : Ch.Laws)
    (hrb : ∀ a, R.OBimod laws (rd a)) (hra : ∀ a, oadj laws (rd a) = rd a) {P : Fin V.pieces → ℕ → ZMod 2}
    {e : W.Atom}
    {ρ : W.AtomReading Ch.ty V.spin P e} (hρ : ρ.Laws) (hP : P = V.parity) (U : List (Fin V.pieces))
    {t : Expr R.signature [] (U.map V.base)} (ht : IsFlatTreeState t) (ℓ : Expr.Labels R.Perms R.readerCount t)
    (hN : W.NeutralMap (U := []) (W.bentTree Ch U t ℓ)) {c : L.K} (hc0 : c ≠ 0) (bl : List ((List ℕ → ℂ) × List ℕ))
    (hbl : bl.map Prod.snd = (treeVertices R.slotAct t ℓ).map TreeVertex.positions)
    (hhom : ∀ B ∈ bl, HomogAt V.spin V.parity U B.2 B.1) (hn1 : nsq V.spin U (blkProd (wordProfile V.parity U) bl) = 1)
    (hop : ρ.op U (ocut R e.1 (W.bentTree Ch U t ℓ)) = L.complexEmbedding c •
      vecMulVec (fun s => blkProd (wordProfile V.parity U) bl (wordIdxNats s))
        (Star.star fun s => blkProd (wordProfile V.parity U) bl (wordIdxNats s)))
    (n : ℕ) (hn : n < (treeVertices R.slotAct t ℓ).length) :
    ∃ y, W.NormProj CL X Ch e
        (maskW (V.gensWith proj pass) U (maskOf U.length (VerificationData.vertexPositions t ℓ n))) y ∧
      (VDiag.maskD (V.gensWith proj pass) U (maskOf U.length (VerificationData.vertexPositions t ℓ n))).omega *
          spinorDensity (spin := V.spin) (parity := V.parity) U
            (fun s => blkProd (wordProfile V.parity U) bl (wordIdxNats s)) =
        nsq V.spin U (blkProd (wordProfile V.parity U) bl) • spinorDensity (spin := V.spin) (parity := V.parity)
          (maskW (V.gensWith proj pass) U (maskOf U.length (VerificationData.vertexPositions t ℓ n)))
          (W.storedCol Ch ρ (maskW (V.gensWith proj pass) U
            (maskOf U.length (VerificationData.vertexPositions t ℓ n))) y) := by
  have hB : Built U.length ((treeVertices R.slotAct t ℓ).map TreeVertex.positions) := by
    have h := built_treeVertices (act := R.slotAct) ht ℓ
    rwa [List.length_map] at h
  have hlen : n < bl.length := by
    have h := congrArg List.length hbl
    simp only [List.length_map] at h
    omega
  have hb2 : bl[n].2 = VerificationData.vertexPositions t ℓ n := by
    have h := congrArg (fun l => l[n]?) hbl
    simp only [List.getElem?_map, List.getElem?_eq_getElem hlen, List.getElem?_eq_getElem hn, Option.map_some,
      Option.some.injEq] at h
    rw [h]
    simp [VerificationData.vertexPositions, List.getElem?_eq_getElem hn]
  have h := exists_normProj_marginal (proj := proj) (pass := pass) hA hW hρ hP U hB (bentTree_mem_actDiag hA hW hC hrb
      hra U t ℓ hN e) hc0
    (blkProd (wordProfile V.parity U) bl) hop hn1 bl hbl hhom (fun _ => rfl) (List.getElem_mem hlen)
  rw [hb2] at h
  exact h

end Fixes

end WholeLifts

end RecordDatum

end SymPlGH.Evaluation.Odd.Record
