module

public import SymPlGH.Evaluation.Odd.Chains.ShorePackages
public import SymPlGH.Evaluation.Odd.Chains.PairSupport
public import SymPlGH.Evaluation.Odd.Fine.ShoreHostOpen
public import SymPlGH.Evaluation.Odd.Fine.OpenedDualUnitary
public import SymPlGH.Evaluation.Odd.Chains.BimSplitDual

@[expose] public section

attribute [local simp] Function.swap

/-!
# A shore read on an isomorphic wire (Section 15: the source identification)

Section 15, on the other shore, with `l` in place of `p`, `N'` in place of `N` and the source identification
of `W` with `F(V_(R,-1))`.

* `ShoreData.transport`: a shore over the wire `W'` read over a wire `W` along a unitary `u : W' ≅ W` and a unitary
  `ud` of the duals carrying the seed and the cup: the splitting `ι` of the chain squares becomes `u^* ι`, every
  other datum stays. The chain becomes the restriction of the old one along `u^*`, so its genuine mate is the
  restriction of the old mate along `ud^*` (`wireMate_restrict`) and stays unitary;
* `BimCat.shoreDataT`, `BimCat.pairPreT`: the inputs of Section 15 from the packages of the left shore on `W` and of the
  mirror shore on `W'`, read on `W` by a unitary bimodule map `u: W' → W` carrying the seed, with the conjugate
  `ū` on the genuine duals; `BimCat.pairPreT_wireSupport` and `BimCat.exists_chainData_pairPreT`, as for `pairPre`;
  `BimCat.pairPreTCore`, `pairPreTCore_wireSupport`, `exists_chainCore_pairPreT` the same without the resolutions
  of the identity by the positions (Section 15).
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Chains

open CategoryTheory MonoidalCategory SymPlGH.Evaluation.Odd.Structure
open EndAlgebra EndAlgebra.FrobeniusProbe

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C}

namespace EndAlgebra.FrobeniusProbe

variable {A : EndAlgebra d} {hl : A.Laws} {hs : A.Snake} {X : A.FrobeniusProbe hl hs}
  {G : X.SeedData} {Rd : X.RightActionData}

/-- The chain at a splitting precomposed with a map of wires is the restriction of the chain along that map. -/
theorem chainMap_comp {W W' : C} (ι : W' ⟶ Rd.N.obj ⊗ A.M) (u' : W ⟶ W') :
    chainMap G Rd (u' ≫ ι) = restrictSplit d u' (chainMap G Rd ι) := by
  unfold chainMap restrictSplit
  rw [whiskerLeft_comp, d.adjoint_comp, comp_whiskerRight]
  simp only [Category.assoc]

/-- **The chain squares read on an isomorphic wire**: along a unitary `u : W' ≅ W` and a unitary `ud` of the duals
carrying the seed and the cup, the splitting `ι` of `W'` becomes `u^* ι`; the mate of the new chain is the
restriction of the old mate along `ud^*`, unitary with it. -/
def ChainSquares.transport {Wi Wi' : WireData d} (CS : ChainSquares G Rd Wi') (u : Wi'.W ⟶ Wi.W)
    (ud : Wi'.Wd ⟶ Wi.Wd) (hu : u ≫ d.adjoint u = 𝟙 Wi'.W) (hu' : d.adjoint u ≫ u = 𝟙 Wi.W)
    (hud : ud ≫ d.adjoint ud = 𝟙 Wi'.Wd) (hud' : d.adjoint ud ≫ ud = 𝟙 Wi.Wd)
    (hseed : Wi'.seed ≫ u = Wi.seed) (hcup : Wi.cup = Wi'.cup ≫ (ud ⊗ₘ u))
    (hr : chainMap G Rd CS.ι ≫ d.adjoint (chainMap G Rd CS.ι) = 𝟙 _ ∧
      d.adjoint (chainMap G Rd CS.ι) ≫ chainMap G Rd CS.ι = 𝟙 _) : ChainSquares G Rd Wi where
  Γ := CS.Γ
  hΓ := CS.hΓ
  ι := d.adjoint u ≫ CS.ι
  ι_iso := by
    rw [d.adjoint_comp, d.adjoint_adjoint, Category.assoc, ← Category.assoc CS.ι, CS.ι_iso, Category.id_comp, hu']
  h := CS.h
  ι_range := by
    rw [d.adjoint_comp, d.adjoint_adjoint, Category.assoc, ← Category.assoc u, hu, Category.id_comp, CS.ι_range]
  sv := CS.sv
  seed_rel := by
    rw [← hseed, Category.assoc, ← Category.assoc u, hu, Category.id_comp, CS.seed_rel]
  mate_unitary := by
    have hc1 : Wi.cup ≫ (d.adjoint ud ▷ Wi.W) = Wi'.cup ≫ (Wi'.Wd ◁ d.adjoint (d.adjoint u)) := by
      rw [hcup, d.adjoint_adjoint, MonoidalCategory.tensorHom_def, Category.assoc, Category.assoc,
        whisker_exchange, ← comp_whiskerRight_assoc, hud, id_whiskerRight, Category.id_comp]
    have hc2 : Wi'.cup ≫ (d.adjoint (d.adjoint ud) ▷ Wi'.W) = Wi.cup ≫ (Wi.Wd ◁ d.adjoint u) := by
      rw [d.adjoint_adjoint, hcup, MonoidalCategory.tensorHom_def, Category.assoc, Category.assoc,
        ← whiskerLeft_comp, hu, whiskerLeft_id, Category.comp_id]
    have comm : (X.P ◁ (d.adjoint (d.adjoint u) ≫ d.adjoint u)) ≫ chainMap G Rd CS.ι =
        chainMap G Rd CS.ι ≫ ((d.adjoint (d.adjoint u) ≫ d.adjoint u) ▷ X.P) := by
      rw [d.adjoint_adjoint, hu, whiskerLeft_id, id_whiskerRight, Category.id_comp, Category.comp_id]
    obtain ⟨e, h⟩ := wireMate_restrict (d := d) Wi.cup Wi'.cup (d.adjoint u) (d.adjoint ud) (chainMap G Rd CS.ι)
      (wireMate (d := d) Wi'.cup Wi'.cap (chainMap G Rd CS.ι)) Wi.snake_Wd Wi'.snake_Wd
      (by rw [d.adjoint_adjoint]; exact hu') (by rw [d.adjoint_adjoint]; exact hud') hc1 hc2 comm hr
      CS.mate_unitary (wireMate_cup Wi'.cup Wi'.cap Wi'.snake_W _ hr.2)
    rw [chainMap_comp, e]
    exact h

end EndAlgebra.FrobeniusProbe

namespace ShoreData

variable {act : ActualClass d} {Wi Wi' : WireData d} {dim : DimData d} {ho hp : ℕ}
  {own : Fin ho → (𝟙_ C ⟶ 𝟙_ C)} {opp : Fin hp → (𝟙_ C ⟶ 𝟙_ C)}

/-- **A shore read on an isomorphic wire** (Section 15, the source identification): along a unitary
`u: W' ≅ W` and a unitary `ud` of the duals carrying the seed and the cup, the splitting `ι` of the chain squares
becomes `u^* ι`; the cut wire, the probe, the seed data, the right-action data and the positions stay. -/
def transport (S : ShoreData act Wi' dim own opp) (u : Wi'.W ⟶ Wi.W) (ud : Wi'.Wd ⟶ Wi.Wd)
    (hu : u ≫ d.adjoint u = 𝟙 Wi'.W) (hu' : d.adjoint u ≫ u = 𝟙 Wi.W)
    (hud : ud ≫ d.adjoint ud = 𝟙 Wi'.Wd) (hud' : d.adjoint ud ≫ ud = 𝟙 Wi.Wd)
    (hseed : Wi'.seed ≫ u = Wi.seed) (hcup : Wi.cup = Wi'.cup ≫ (ud ⊗ₘ u))
    (hact : d.adjoint u ≫ S.CS.ι ∈ act.actual) : ShoreData act Wi dim own opp where
  A := S.A
  hl := S.hl
  hs := S.hs
  he := S.he
  X := S.X
  G := S.G
  Rd := S.Rd
  Dg := S.Dg
  free := S.free
  CS := S.CS.transport u ud hu hu' hud hud' hseed hcup (S.CS.chain_unitary S.p_commutes S.M_supp S.b_unitary)
  M_supp := S.M_supp
  p_fixed := S.p_fixed
  opp_fixed := S.opp_fixed
  own_N := S.own_N
  own_D := S.own_D
  h' := S.h'
  full := S.full
  e := S.e
  split := S.split
  c_actual := S.c_actual
  ev_actual := S.ev_actual
  ι_actual := S.ι_actual
  Dmul_actual := S.Dmul_actual
  Dunit_actual := S.Dunit_actual
  v_actual := S.v_actual
  r_actual := S.r_actual
  φ_actual := S.φ_actual
  Nunit_actual := S.Nunit_actual
  W_actual := hact

end ShoreData

namespace BimCat

variable {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] {F : RefFrobenius K}

/-- The conjugate of a coisometry is a coisometry. -/
theorem conjHom_coiso {M N : BimCat F} (f : M ⟶ N) (hf : adj f ≫ f = 𝟙 N) :
    adj (conjHom f) ≫ conjHom f = 𝟙 (dualObj N) := by
  have h := conjHom_iso (adj f) (by rw [adj_adj_bim]; exact hf)
  rwa [adj_conjHom, adj_adj_bim, ← adj_conjHom] at h

/-- **The cup of the genuine dual is carried by a unitary** `u` and its conjugate `ū`. -/
theorem cup_conj {W W' : BimCat F} (u : W' ⟶ W) (hu : u ≫ adj u = 𝟙 W') (hu' : adj u ≫ u = 𝟙 W) :
    bimMonoidalDagger.adjoint W.dualEv = bimMonoidalDagger.adjoint W'.dualEv ≫ (conjHom u ⊗ₘ u) := by
  rw [← dualEv_conj u hu]
  change adj W.dualEv = adj ((conjHom u ⊗ₘ u) ≫ W.dualEv) ≫ (conjHom u ⊗ₘ u)
  rw [adj_comp', adj_tensorHom_bim, Category.assoc, tensorHom_comp_tensorHom, conjHom_coiso u hu', hu',
    id_tensorHom_id, Category.comp_id]

section Pair

variable {W W' : BimCat F} {seed : 𝟙_ (BimCat F) ⟶ W} {seed' : 𝟙_ (BimCat F) ⟶ W'}
  {dim : DimData (bimMonoidalDagger (F := F))}
  {hL hR : ℕ} {zL : Fin hL → (𝟙_ (BimCat F) ⟶ 𝟙_ (BimCat F))} {zR : Fin hR → (𝟙_ (BimCat F) ⟶ 𝟙_ (BimCat F))}
  {xR : K} {hxR : ∀ a, xR * a = a * xR} {iR : xR * xR = xR} {sR : star xR = xR} {cL : ℂ}
  {xL : K} {hxL : ∀ a, xL * a = a * xL} {iL : xL * xL = xL} {sL : star xL = xL} {cR : ℂ}

/-- **The mirror shore read on the wire `W`** (Section 15, the source identification): the shore of the packages
on `W'`, transported along a unitary bimodule map `u: W' → W` carrying the seed, with `ū` on the genuine duals. -/
def shoreDataT (SR : ShorePackages xL hxL W' iL sL cR seed' dim zR zL) (QR : ShoreSquares SR)
    (u : W' ⟶ W) (hu : u ≫ adj u = 𝟙 W') (hu' : adj u ≫ u = 𝟙 W) (hseed : seed' ≫ u = seed)
    (hs : seed ≫ bimMonoidalDagger.adjoint seed = 𝟙 (𝟙_ (BimCat F))) :
    ShoreData allMaps (wireDataOf W seed hs) dim zR zL :=
  (SR.toShoreData QR).transport u (conjHom u) hu hu' (conjHom_iso u hu) (conjHom_coiso u hu') hseed
    (cup_conj u hu hu') (allMaps_mem _)

/-- **The inputs of Section 15 in the bimodules, positions without the resolution of the identity**
(for Lemma 15.17) from the packages of the left shore on `W` (at a right position `xR`) and of the mirror
shore on `W'` (at a left position `xL`), read on `W` along a unitary bimodule map `u: W' → W` carrying the seed
(Section 15, the source identification), and the positions. -/
def pairPreTCore (SL : ShorePackages xR hxR W iR sR cL seed dim zL zR) (QL : ShoreSquares SL)
    (SR : ShorePackages xL hxL W' iL sL cR seed' dim zR zL) (QR : ShoreSquares SR)
    (u : W' ⟶ W) (hu : u ≫ adj u = 𝟙 W') (hu' : adj u ≫ u = 𝟙 W) (hseed : seed' ≫ u = seed)
    (zL_idem : ∀ i j, zL i ≫ zL j = if i = j then zL i else 0)
    (zR_idem : ∀ i j, zR i ≫ zR j = if i = j then zR i else 0) :
    ReadWords.SupportPairPreCore (bimMonoidalDagger (F := F)) allMaps where
  Wi := wireDataOf W seed SL.hseed
  cup_actual := allMaps_mem _
  cap_actual := allMaps_mem _
  seed_actual := allMaps_mem _
  hL := hL
  hR := hR
  zL := zL
  zR := zR
  zL_idem := zL_idem
  zR_idem := zR_idem
  zL_actual _ := allMaps_mem _
  zR_actual _ := allMaps_mem _
  dim := dim
  left := SL.toShoreData QL
  right := shoreDataT SR QR u hu hu' hseed SL.hseed

/-- **The inputs of Section 15 in the bimodules** from the packages of the left shore on `W` (at a right position `xR`)
and of the mirror shore on `W'` (at a left position `xL`), read on `W` along a unitary bimodule map `u: W' → W`
carrying the seed (Section 15, the source identification), and the positions. -/
def pairPreT (SL : ShorePackages xR hxR W iR sR cL seed dim zL zR) (QL : ShoreSquares SL)
    (SR : ShorePackages xL hxL W' iL sL cR seed' dim zR zL) (QR : ShoreSquares SR)
    (u : W' ⟶ W) (hu : u ≫ adj u = 𝟙 W') (hu' : adj u ≫ u = 𝟙 W) (hseed : seed' ≫ u = seed)
    (zL_idem : ∀ i j, zL i ≫ zL j = if i = j then zL i else 0)
    (zR_idem : ∀ i j, zR i ≫ zR j = if i = j then zR i else 0)
    (zL_sum : ∑ i, zL i = 𝟙 (𝟙_ (BimCat F))) (zR_sum : ∑ j, zR j = 𝟙 (𝟙_ (BimCat F))) :
    ReadWords.SupportPairPre (bimMonoidalDagger (F := F)) allMaps where
  toSupportPairPreCore := pairPreTCore SL QL SR QR u hu hu' hseed zL_idem zR_idem
  zL_sum := zL_sum
  zR_sum := zR_sum

end Pair

end BimCat

end SymPlGH.Evaluation.Odd.Chains

namespace SymPlGH.Evaluation.Odd.Chains.BimCat

open CategoryTheory MonoidalCategory Matrix MulOpposite SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Decision.Spaces.Pair

variable {X : Type} [Fintype X] [DecidableEq X] {A : StarSubalgebra ℂ (Matrix X X ℂ)} {F : RefFrobenius A}

variable {W W' : BimCat F} {seed : 𝟙_ (BimCat F) ⟶ W} {seed' : 𝟙_ (BimCat F) ⟶ W'}
  {dim : DimData (bimMonoidalDagger (F := F))}
  {hL hR : ℕ} {zL : Fin hL → (𝟙_ (BimCat F) ⟶ 𝟙_ (BimCat F))} {zR : Fin hR → (𝟙_ (BimCat F) ⟶ 𝟙_ (BimCat F))}
  {xR : A} {hxR : ∀ a, xR * a = a * xR} {iR : xR * xR = xR} {sR : star xR = xR} {cL : ℂ}
  {xL : A} {hxL : ∀ a, xL * a = a * xL} {iL : xL * xL = xL} {sL : star xL = xL} {cR : ℂ}

/-- **The full support of the wire of the inputs of Section 15 read along `u`, positions without the resolution of the
identity** (Section 15 and Theorem 44.3), from the two rank statements on `W` at
every product of positions, as for `pairPreCore_wireSupport`. -/
theorem pairPreTCore_wireSupport (SL : ShorePackages xR hxR W iR sR cL seed dim zL zR) (QL : ShoreSquares SL)
    (SR : ShorePackages xL hxL W' iL sL cR seed' dim zR zL) (QR : ShoreSquares SR)
    (u : W' ⟶ W) (hu : u ≫ adj u = 𝟙 W') (hu' : adj u ≫ u = 𝟙 W) (hseed : seed' ≫ u = seed)
    (zL_idem : ∀ i j, zL i ≫ zL j = if i = j then zL i else 0)
    (zR_idem : ∀ i j, zR i ≫ zR j = if i = j then zR i else 0)
    (x : Fin hL × Fin hR → A) (hx : ∀ c b, x c * b = b * x c)
    (hz : ∀ c, zL c.1 ≫ zR c.2 = centralUnit (x c) (hx c)) (a : Fin hL × Fin hR → ℂ) (ha : ∀ c, a c ≠ 0)
    (hl : ∀ c (k : A), (W.bim.left (x c) * W.bim.right (op k)).trace = a c * F.τ k)
    (hr : ∀ c (k : A), (W.bim.left k * W.bim.right (op (x c))).trace = a c * F.τ k) :
    (pairPreTCore SL QL SR QR u hu hu' hseed zL_idem zR_idem).WireSupport :=
  wireSupport_of_traces (pairPreTCore SL QL SR QR u hu hu' hseed zL_idem zR_idem) rfl x hx hz a ha hl hr

/-- **The full support of the wire of the inputs of Section 15 read along `u`** (Section 15 and Theorem 44.3), from
the two rank statements on `W` at every product of positions, as for `pairPre_wireSupport`. -/
theorem pairPreT_wireSupport (SL : ShorePackages xR hxR W iR sR cL seed dim zL zR) (QL : ShoreSquares SL)
    (SR : ShorePackages xL hxL W' iL sL cR seed' dim zR zL) (QR : ShoreSquares SR)
    (u : W' ⟶ W) (hu : u ≫ adj u = 𝟙 W') (hu' : adj u ≫ u = 𝟙 W) (hseed : seed' ≫ u = seed)
    (zL_idem : ∀ i j, zL i ≫ zL j = if i = j then zL i else 0)
    (zR_idem : ∀ i j, zR i ≫ zR j = if i = j then zR i else 0)
    (zL_sum : ∑ i, zL i = 𝟙 (𝟙_ (BimCat F))) (zR_sum : ∑ j, zR j = 𝟙 (𝟙_ (BimCat F)))
    (x : Fin hL × Fin hR → A) (hx : ∀ c b, x c * b = b * x c)
    (hz : ∀ c, zL c.1 ≫ zR c.2 = centralUnit (x c) (hx c)) (a : Fin hL × Fin hR → ℂ) (ha : ∀ c, a c ≠ 0)
    (hl : ∀ c (k : A), (W.bim.left (x c) * W.bim.right (op k)).trace = a c * F.τ k)
    (hr : ∀ c (k : A), (W.bim.left k * W.bim.right (op (x c))).trace = a c * F.τ k) :
    (pairPreT SL QL SR QR u hu hu' hseed zL_idem zR_idem zL_sum zR_sum).WireSupport :=
  pairPreTCore_wireSupport SL QL SR QR u hu hu' hseed zL_idem zR_idem x hx hz a ha hl hr

end SymPlGH.Evaluation.Odd.Chains.BimCat
