module

public import SymPlGH.Evaluation.Odd.Chains.ChainMate
public import SymPlGH.Evaluation.Odd.Chains.ShoreAssembly
public import SymPlGH.Evaluation.Odd.Chains.MoritaSeed
public import SymPlGH.Evaluation.Odd.Chains.CutWireAction
public import SymPlGH.Evaluation.Odd.Chains.BimWire
public import SymPlGH.Evaluation.Odd.Chains.ActualGenerated
public import SymPlGH.Evaluation.Odd.Chains.ShoreWords
public import SymPlGH.Evaluation.Odd.Chains.WordsSupport

/-!
# The one-shore chains at a support pair from the packages (Section 15)

Section 15. The packages of one shore are proved in the
bimodules over the reference (`BimCat`): the rank fraction of the right position `z` on the wire `W`
and the normalization of `E = M Mᵛ` for the cut wire `M = zW`; the S-host; the
splitting of the descended probe; the two actions of `N` on `W` with their laws and the
centrality of the seed; the Gram of the curry; the host's naturality for
the projection onto `A`; the constant of the splitting `W = Np ⊗_A M`; the left square of the
compressed action; the split dual of the wire (Section 15); the fixed curries of the positions,
the own positions and a retraction of the unit of `N`.

* `ShorePackages`, `ShoreSquares`: these packages, as fields;
* `ShorePackages.squares`: the chain squares (the splitting of the wire from fullness and the dagger
  left action, the seed through it from the central seed, the unitary genuine mate from the split dual,
  `chain_mate_unitary`); `ShorePackages.toShoreData`: one shore, for the class of all maps;
* `ShorePackages.reindex`, `ShoreSquares.reindex`: the packages and the squares of a shore at reindexed families of
  positions, for instance the positions of one specified pair of slots (Section 15);
* `pairPre`: the inputs of Section 15 in the bimodules from the two shores and the positions; `pairPreCore`
  the same without the resolutions of the identity by the positions (Section 15);
* `exists_chainData_packages`: **the one-shore chains in the word category of the support pair**, from
  the packages of both shores, range-letter data for the letters, the actuality of the inputs among
  the supported actual maps and whole finite type of the base (`ReadWords.exists_chainData_words`), with
  the full support of the wires (Section 15, `ReadWords.r195ToWords_fullSupport`) from that of the wire in
  the bimodules; `exists_chainCore_packages` the same at `pairPreCore` (`ChainCore`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Chains.BimCat

open CategoryTheory MonoidalCategory MulOpposite SymPlGH.Evaluation.Odd.Structure
open EndAlgebra EndAlgebra.FrobeniusProbe

variable {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] {F : RefFrobenius K}

/-- The class of all maps of the bimodules. -/
abbrev allMaps : ActualClass (bimMonoidalDagger (F := F)) :=
  actualGenerated _ (fun {_ _} => Set.univ)

/-- Every bimodule map belongs to the class of all maps. -/
theorem allMaps_mem {X Y : BimCat F} (f : X ⟶ Y) : f ∈ (allMaps (F := F)).actual :=
  actualGenerated_mem _ (Set.mem_univ f)

/-- **The packages of one shore of the support pair** (Section 15), at a right
position `z` of the wire `W` with the seed `seed`: the rank fraction of `z` and the normalization `c`
of `E = M Mᵛ`; the S-host; the splitting of the descended probe; the
right and left actions of `N` on `W` with their laws and the centrality of the seed;
the Gram of the curry; the host's naturality for the projection onto `A`; the
splitting of the wire with its constant; the left square of the compressed action; the split
dual of the wire; the fixed states and the positions. -/
structure ShorePackages (z : K) (hz : ∀ a, z * a = a * z) (W : BimCat F) (hidem : z * z = z)
    (hstar : star z = z) (c : ℂ) (seed : 𝟙_ (BimCat F) ⟶ W)
    (dim : DimData (bimMonoidalDagger (F := F))) {ho hq : ℕ}
    (own : Fin ho → (𝟙_ (BimCat F) ⟶ 𝟙_ (BimCat F))) (opp : Fin hq → (𝟙_ (BimCat F) ⟶ 𝟙_ (BimCat F)))
    where
  hc : c ≠ 0
  a : ℂ
  htr : ∀ k : K, (W.bim.left z * W.bim.right (op k)).trace = a * F.τ k
  hca : star c * c = a
  hseed : seed ≫ adj seed = 𝟙 _
  H : ShoreHost (cutEnd z hz W hidem hstar c)
  hpH : H.p = centralUnit z hz
  P : BimCat F
  ι : P ⟶ (cutEnd z hz W hidem hstar c).Md ⊗ (H.corner.DF.obj ⊗ (cutEnd z hz W hidem hstar c).M)
  iso : ι ≫ adj ι = 𝟙 P
  range : adj ι ≫ ι = EndAlgebra.balancing
    (((cutEnd z hz W hidem hstar c).wireModule (cutEnd_laws htr hca hc) (cutEnd_snake hc)).transport
      H.corner.host (H.corner.host_mul _) (H.corner.host_unit _) (H.corner.host_comul _))
  fixed : FixesState (H.probe (cutEnd_laws htr hca hc) (cutEnd_snake hc) P ι iso range).c
    ((cutEnd z hz W hidem hstar c).seedState (seed ≫ adj (cutι z hz W hidem hstar)))
  N : FrobeniusAlgebra (bimMonoidalDagger (F := F))
  rW : W ⊗ N.obj ⟶ W
  lamW : N.obj ⊗ W ⟶ W
  ra : (W ◁ N.mul) ≫ rW = (α_ W N.obj N.obj).inv ≫ (rW ▷ N.obj) ≫ rW
  ru : (ρ_ W).inv ≫ (W ◁ N.unit) ≫ rW = 𝟙 W
  rd : ActDagger (d := bimMonoidalDagger (F := F)) W rW
  la : (N.mul ▷ W) ≫ lamW = (α_ N.obj N.obj W).hom ≫ (N.obj ◁ lamW) ≫ lamW
  lu : (λ_ W).inv ≫ (N.unit ▷ W) ≫ lamW = 𝟙 W
  ld : MoritaWire.LeftDagger N lamW
  hcent : (ρ_ N.obj).inv ≫ (N.obj ◁ seed) ≫ lamW = (λ_ N.obj).inv ≫ (seed ▷ N.obj) ≫ rW
  cR : ℂ
  htrN : (star cR * cR) • EndAlgebra.rightTrace (cutEnd z hz W hidem hstar c)
    (cutWireAct z hz W hidem hstar rW) = adj N.unit
  hcpi : (piOf (cutEnd z hz W hidem hstar c) (cutWireAct z hz W hidem hstar rW)
      (phiOf (cutEnd z hz W hidem hstar c) (cutWireAct z hz W hidem hstar rW) cR) ▷
        (H.probe (cutEnd_laws htr hca hc) (cutEnd_snake hc) P ι iso range).DF.obj) ≫
      (H.probe (cutEnd_laws htr hca hc) (cutEnd_snake hc) P ι iso range).c.map =
    (H.probe (cutEnd_laws htr hca hc) (cutEnd_snake hc) P ι iso range).c.map ≫
      ((H.probe (cutEnd_laws htr hca hc) (cutEnd_snake hc) P ι iso range).DF.obj ◁
        piOf (cutEnd z hz W hidem hstar c) (cutWireAct z hz W hidem hstar rW)
          (phiOf (cutEnd z hz W hidem hstar c) (cutWireAct z hz W hidem hstar rW) cR))
  free : dim.dim ((H.probe (cutEnd_laws htr hca hc) (cutEnd_snake hc) P ι iso range).P ⊗ N.obj) =
    dim.dim (N.obj ⊗ (H.probe (cutEnd_laws htr hca hc) (cutEnd_snake hc) P ι iso range).P)
  h' : ℂ
  full : h' • (adj N.mul ≫ (unitRight H.p N.obj ▷ N.obj) ≫ N.mul) = 𝟙 N.obj
  cW : ℂ
  hcW : star cW * cW = h'

namespace ShorePackages

variable {z : K} {hz : ∀ a, z * a = a * z} {W : BimCat F} {hidem : z * z = z} {hstar : star z = z}
  {c : ℂ} {seed : 𝟙_ (BimCat F) ⟶ W} {dim : DimData (bimMonoidalDagger (F := F))} {ho hq : ℕ}
  {own : Fin ho → (𝟙_ (BimCat F) ⟶ 𝟙_ (BimCat F))} {opp : Fin hq → (𝟙_ (BimCat F) ⟶ 𝟙_ (BimCat F))}
  (S : ShorePackages z hz W hidem hstar c seed dim own opp)

/-- The cut endomorphism algebra. -/
abbrev A (_ : ShorePackages z hz W hidem hstar c seed dim own opp) :
    EndAlgebra (bimMonoidalDagger (F := F)) :=
  cutEnd z hz W hidem hstar c

/-- The descended probe with the S-host. -/
abbrev probe : S.A.FrobeniusProbe (cutEnd_laws S.htr S.hca S.hc) (cutEnd_snake S.hc) :=
  S.H.probe (cutEnd_laws S.htr S.hca S.hc) (cutEnd_snake S.hc) S.P S.ι S.iso S.range

/-- The range projection of the cut wire inclusion is the left action of the shore projection. -/
theorem cut_range : adj (cutι z hz W hidem hstar) ≫ cutι z hz W hidem hstar = unitLeft S.H.p W := by
  rw [S.hpH]; exact cutι_range z hz W hidem hstar

/-- The seed data of the shore. -/
abbrev seedData : S.probe.SeedData :=
  SeedData.ofPositions S.probe S.H.p (cutι z hz W hidem hstar) (cutι_iso z hz W hidem hstar)
    S.cut_range seed S.hseed S.fixed (S.H.probe_DF_supp _ _ S.P S.ι S.iso S.range)

/-- The right action of `N` on `M` cut from `r_W`. -/
abbrev r : S.A.M ⊗ S.N.obj ⟶ S.A.M := cutWireAct z hz W hidem hstar S.rW

/-- The right action of the shore is associative. -/
theorem r_assoc : (S.A.M ◁ S.N.mul) ≫ S.r = (α_ S.A.M S.N.obj S.N.obj).inv ≫ (S.r ▷ S.N.obj) ≫ S.r :=
  cutWireAct_assoc S.ra

/-- The right action of the shore is unital. -/
theorem r_unit : (ρ_ S.A.M).inv ≫ (S.A.M ◁ S.N.unit) ≫ S.r = 𝟙 S.A.M := cutWireAct_unit S.ru

/-- The right action of the shore satisfies the dagger condition. -/
theorem r_dagger : S.A.RDagger S.r := cutWireAct_dagger S.rd

/-- The comparison `phiOf` of the shore is a coisometry. -/
theorem coiso : adj (phiOf S.A S.r S.cR) ≫ phiOf S.A S.r S.cR = 𝟙 S.N.obj :=
  phiOf_coiso S.r_assoc S.r_dagger S.htrN

/-- The right-action data of the shore. -/
abbrev rightData : S.probe.RightActionData :=
  S.probe.rightOfDagger S.N S.r S.r_assoc S.r_unit S.r_dagger S.cR S.coiso S.hcpi

/-- The splitting `W = Np ⊗_A M`. -/
abbrev wireSplit : W ⟶ S.N.obj ⊗ S.A.M := S.cW • adj (MoritaWire.act S.N S.lamW (cutι z hz W hidem hstar))

end ShorePackages

/-- **The squares of one shore** (Section 15): the left square of the
compressed action of `N` with the twist `b`, the split dual of the wire, the fixed
curries of the positions, the own positions and a retraction of the unit of `N`. -/
structure ShoreSquares {z : K} {hz : ∀ a, z * a = a * z} {W : BimCat F} {hidem : z * z = z}
    {hstar : star z = z} {c : ℂ} {seed : 𝟙_ (BimCat F) ⟶ W} {dim : DimData (bimMonoidalDagger (F := F))}
    {ho hq : ℕ} {own : Fin ho → (𝟙_ (BimCat F) ⟶ 𝟙_ (BimCat F))}
    {opp : Fin hq → (𝟙_ (BimCat F) ⟶ 𝟙_ (BimCat F))}
    (S : ShorePackages z hz W hidem hstar c seed dim own opp) where
  hΓ : (S.probe.P ◁ MoritaWire.gam S.N S.lamW (cutι z hz W hidem hstar)) ≫ S.seedData.cornerPass =
    (α_ S.probe.P S.N.obj S.A.M).inv ≫ (S.rightData.b ▷ S.A.M) ≫ (α_ S.N.obj S.probe.P S.A.M).hom ≫
      (S.N.obj ◁ S.seedData.cornerPass) ≫ (α_ S.N.obj S.A.M S.probe.P).inv ≫
      (MoritaWire.gam S.N S.lamW (cutι z hz W hidem hstar) ▷ S.probe.P)
  ιd : dualObj W ⟶ S.A.Md ⊗ S.N.obj
  ιd_iso : ιd ≫ adj ιd = 𝟙 _
  s : ℂ
  hs0 : s ≠ 0
  hc₁ : (wireDataOf W seed S.hseed).cup ≫ (ιd ▷ W) =
    (s • splitCup (S.N.unit ≫ adj S.N.mul) (adj S.A.ev)) ≫ ((S.A.Md ⊗ S.N.obj) ◁ adj S.wireSplit)
  hc₂ : (s • splitCup (S.N.unit ≫ adj S.N.mul) (adj S.A.ev)) ≫ (adj ιd ▷ (S.N.obj ⊗ S.A.M)) =
    (wireDataOf W seed S.hseed).cup ≫ (dualObj W ◁ S.wireSplit)
  p_fixed : ∃ t, FixesState S.probe.c t ∧ S.A.stateAct t = unitRight S.H.p S.A.M
  opp_fixed : ∀ j, ∃ t, FixesState S.probe.c t ∧ S.A.stateAct t = unitRight (opp j) S.A.M
  own_N : ∀ i, UnitCommutes (own i) S.N.obj
  own_A : ∀ i, UnitCommutes (own i) S.H.cA.obj
  e : S.N.obj ⟶ 𝟙_ (BimCat F)
  split : S.N.unit ≫ e = 𝟙 _

namespace ShorePackages

variable {z : K} {hz : ∀ a, z * a = a * z} {W : BimCat F} {hidem : z * z = z} {hstar : star z = z}
  {c : ℂ} {seed : 𝟙_ (BimCat F) ⟶ W} {dim : DimData (bimMonoidalDagger (F := F))} {ho hq : ℕ}
  {own : Fin ho → (𝟙_ (BimCat F) ⟶ 𝟙_ (BimCat F))} {opp : Fin hq → (𝟙_ (BimCat F) ⟶ 𝟙_ (BimCat F))}
  (S : ShorePackages z hz W hidem hstar c seed dim own opp) (Q : ShoreSquares S)

include Q in
/-- The genuine mate of the chain of the shore is unitary. -/
theorem mate_unitary_pkg :
    wireMate (d := bimMonoidalDagger (F := F)) (wireDataOf W seed S.hseed).cup
        (wireDataOf W seed S.hseed).cap (chainMap S.seedData S.rightData S.wireSplit) ≫
        (bimMonoidalDagger (F := F)).adjoint (wireMate (d := bimMonoidalDagger (F := F)) (wireDataOf W seed S.hseed).cup
          (wireDataOf W seed S.hseed).cap (chainMap S.seedData S.rightData S.wireSplit)) = 𝟙 _ ∧
      (bimMonoidalDagger (F := F)).adjoint (wireMate (d := bimMonoidalDagger (F := F)) (wireDataOf W seed S.hseed).cup
          (wireDataOf W seed S.hseed).cap (chainMap S.seedData S.rightData S.wireSplit)) ≫
        wireMate (d := bimMonoidalDagger (F := F)) (wireDataOf W seed S.hseed).cup
          (wireDataOf W seed S.hseed).cap (chainMap S.seedData S.rightData S.wireSplit) = 𝟙 _ := by
    have he : S.A.EvNorm := cutEnd_evNorm S.htr S.hca S.hc
    have Dg := S.probe.rightOfDagger_dagger S.N S.r S.r_assoc S.r_unit S.r_dagger S.cR S.coiso S.hcpi
    have pP : UnitCommutes S.seedData.p S.probe.P := by
      obtain ⟨t, ht, ha⟩ := Q.p_fixed
      exact S.probe.unitCommutes_of_fixed he _ ht ha
    have hM' := position_M_supp (d := bimMonoidalDagger (F := F)) S.H.p (cutι z hz W hidem hstar) (cutι_iso z hz W hidem hstar)
      S.cut_range
    have hM : unitLeft S.seedData.p S.A.M = 𝟙 S.A.M := hM'
    have hu : S.rightData.b ≫ adj S.rightData.b = 𝟙 _ ∧ adj S.rightData.b ≫ S.rightData.b = 𝟙 _ :=
      S.rightData.b_unitary he Dg dim S.free
    have hι : S.wireSplit ≫ adj S.wireSplit = 𝟙 W :=
      MoritaWire.wireSplit_iso S.la S.lu S.ld S.cut_range S.full S.hcW
    have hr : adj S.wireSplit ≫ S.wireSplit =
        S.h' • balN S.seedData S.rightData (MoritaWire.gam S.N S.lamW (cutι z hz W hidem hstar)) :=
      MoritaWire.wireSplit_range S.la S.ld (cutι_iso z hz W hidem hstar) S.cut_range S.hcW
    exact chain_mate_unitary S.seedData S.rightData (wireDataOf W seed S.hseed) (cutEnd_snakeDual S.hc)
      he pP hM hu _ Q.hΓ S.wireSplit hι S.h' hr Q.ιd Q.ιd_iso Q.hs0 Q.hc₁ Q.hc₂

/-- The chain squares of the shore. -/
def squares : ChainSquares S.seedData S.rightData (wireDataOf W seed S.hseed) where
  Γ := MoritaWire.gam S.N S.lamW (cutι z hz W hidem hstar)
  hΓ := Q.hΓ
  ι := S.wireSplit
  ι_iso := MoritaWire.wireSplit_iso S.la S.lu S.ld S.cut_range S.full S.hcW
  h := S.h'
  ι_range := MoritaWire.wireSplit_range S.la S.ld (cutι_iso z hz W hidem hstar) S.cut_range S.hcW
  sv := S.cW
  seed_rel := by
    change seed ≫ (S.cW • adj (MoritaWire.act S.N S.lamW (cutι z hz W hidem hstar))) = _
    rw [Linear.comp_smul]
    congr 1
    exact MoritaWire.seed_act S.rW S.ld (cutι_iso z hz W hidem hstar) S.cut_range seed S.hcent
  mate_unitary := S.mate_unitary_pkg Q

/-- **One shore of the support pair in the opened category** (Section 15), for the class of all
maps. -/
def toShoreData : ShoreData allMaps (wireDataOf W seed S.hseed) dim own opp :=
  ShoreData.ofPositions S.A (cutEnd_snake S.hc) (cutEnd_snakeDual S.hc)
    (cutEnd_evNorm S.htr S.hca S.hc) S.H S.P S.ι S.iso S.range (cutι z hz W hidem hstar)
    (cutι_iso z hz W hidem hstar) S.cut_range S.fixed S.N S.r S.r_assoc S.r_unit S.r_dagger S.cR
    S.coiso S.hcpi S.free (S.squares Q) Q.p_fixed Q.opp_fixed Q.own_N Q.own_A S.h' S.full Q.e Q.split
    (allMaps_mem _) (allMaps_mem _) (allMaps_mem _) (allMaps_mem _) (allMaps_mem _) (allMaps_mem _)
    (allMaps_mem _) (allMaps_mem _) (allMaps_mem _) (allMaps_mem _)

variable {ho' hq' : ℕ}

/-- **The packages of one shore at reindexed positions** (Section 15; the argument also works for one
slot of each sort kept last together): no package depends on the positions, so the packages are those at the
families `own ∘ f` and `opp ∘ g`. -/
def reindex (f : Fin ho' → Fin ho) (g : Fin hq' → Fin hq) :
    ShorePackages z hz W hidem hstar c seed dim (own ∘ f) (opp ∘ g) :=
  { S with }

end ShorePackages

/-- **The squares of one shore at reindexed positions**: the fixed curries of the opposite positions and the own
positions of the families `own ∘ f` and `opp ∘ g`. -/
def ShoreSquares.reindex {z : K} {hz : ∀ a, z * a = a * z} {W : BimCat F} {hidem : z * z = z}
    {hstar : star z = z} {c : ℂ} {seed : 𝟙_ (BimCat F) ⟶ W} {dim : DimData (bimMonoidalDagger (F := F))}
    {ho hq ho' hq' : ℕ} {own : Fin ho → (𝟙_ (BimCat F) ⟶ 𝟙_ (BimCat F))}
    {opp : Fin hq → (𝟙_ (BimCat F) ⟶ 𝟙_ (BimCat F))} {S : ShorePackages z hz W hidem hstar c seed dim own opp}
    (Q : ShoreSquares S) (f : Fin ho' → Fin ho) (g : Fin hq' → Fin hq) : ShoreSquares (S.reindex f g) :=
  { Q with
    opp_fixed := fun j => Q.opp_fixed (g j)
    own_N := fun i => Q.own_N (f i)
    own_A := fun i => Q.own_A (f i) }

section Pair

variable {W : BimCat F} {seed : 𝟙_ (BimCat F) ⟶ W} {dim : DimData (bimMonoidalDagger (F := F))}
  {hL hR : ℕ} {zL : Fin hL → (𝟙_ (BimCat F) ⟶ 𝟙_ (BimCat F))} {zR : Fin hR → (𝟙_ (BimCat F) ⟶ 𝟙_ (BimCat F))}
  {xR : K} {hxR : ∀ a, xR * a = a * xR} {iR : xR * xR = xR} {sR : star xR = xR} {cL : ℂ}
  {xL : K} {hxL : ∀ a, xL * a = a * xL} {iL : xL * xL = xL} {sL : star xL = xL} {cR : ℂ}

/-- **The inputs of Section 15 in the bimodules, positions without the resolution of the identity**
(Section 15) from the packages of the two shores (the left shore at a right position `xR`,
the mirror shore at a left position `xL`) and the positions. -/
def pairPreCore (SL : ShorePackages xR hxR W iR sR cL seed dim zL zR) (QL : ShoreSquares SL)
    (SR : ShorePackages xL hxL W iL sL cR seed dim zR zL) (QR : ShoreSquares SR)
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
  right := SR.toShoreData QR

/-- **The inputs of Section 15 in the bimodules** from the packages of the two shores (the left shore at a
right position `xR`, the mirror shore at a left position `xL`) and the positions. -/
def pairPre (SL : ShorePackages xR hxR W iR sR cL seed dim zL zR) (QL : ShoreSquares SL)
    (SR : ShorePackages xL hxL W iL sL cR seed dim zR zL) (QR : ShoreSquares SR)
    (zL_idem : ∀ i j, zL i ≫ zL j = if i = j then zL i else 0)
    (zR_idem : ∀ i j, zR i ≫ zR j = if i = j then zR i else 0)
    (zL_sum : ∑ i, zL i = 𝟙 (𝟙_ (BimCat F))) (zR_sum : ∑ j, zR j = 𝟙 (𝟙_ (BimCat F))) :
    ReadWords.SupportPairPre (bimMonoidalDagger (F := F)) allMaps where
  toSupportPairPreCore := pairPreCore SL QL SR QR zL_idem zR_idem
  zL_sum := zL_sum
  zR_sum := zR_sum

end Pair

end SymPlGH.Evaluation.Odd.Chains.BimCat
