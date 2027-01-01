module

public import SymPlGH.Evaluation.Odd.Chains.HostCable
public import SymPlGH.Evaluation.Odd.Chains.ChainPad
public import SymPlGH.Evaluation.Odd.Detectors.Alpha.NestedCup

@[expose] public section

attribute [local simp] Function.swap

/-!
# The cable of the chain of a shore through its pads on the host chart (Section 15)

See Lemma 15.16 and its proof (the chain `R` through `W = Np ⊗_A M` and its genuine mate; `χ` is a unitary
Morita factor whose cable through `M Mᵛ` is `c_p`; on matching corners, through the left action embedding into
`M M^v`, the passage is the restriction of the S-host, which on the own fine subalgebra is the self-passage).

For the packages `S` of one shore with its squares, and the shore `S.toShoreData Q` (or the mirror shore read on an
isomorphic wire along a unitary `u`):

* `ShorePackages.mate_pad`, `BimCat.shoreDataT_mate_pad`: the genuine mate of the chain on the conjugate pad `Mᵛ → Wᵛ`
  is the genuine mate of the corner passage along the evaluation and the unit of `E = M Mᵛ`;
* `ShorePackages.probeFineIncl_gauge`, `BimCat.shoreDataT_probeFineIncl_gauge`: the corner of the fine subalgebra read
  into the probe factors through the seed gauge;
* `ShorePackages.host_cable`, `BimCat.shoreDataT_host_cable`: **the cable of the chain and its mate through `W Wᵛ`, on
  the seed gauge and a host chart `jA` of the corner probe carried into `W Wᵛ`, is the adjoint of the host corner `g`**;
* `ShorePackages.own_corner`, `BimCat.shoreDataT_own_corner`: **read on the corner `e calA` of the probe and of the host
  chart, that cable is the cut of the self-passage**.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Chains

open CategoryTheory MonoidalCategory SymPlGH.Evaluation.Odd.Structure

namespace BimCat.ShorePackages

variable {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] {F : RefFrobenius K}
  {z : K} {hz : ∀ a, z * a = a * z} {W : BimCat F} {hidem : z * z = z} {hstar : star z = z}
  {c : ℂ} {seed : 𝟙_ (BimCat F) ⟶ W} {dim : DimData (bimMonoidalDagger (F := F))} {ho hq : ℕ}
  {own : Fin ho → (𝟙_ (BimCat F) ⟶ 𝟙_ (BimCat F))} {opp : Fin hq → (𝟙_ (BimCat F) ⟶ 𝟙_ (BimCat F))}
  (S : ShorePackages z hz W hidem hstar c seed dim own opp) (Q : ShoreSquares S)

/-- The chain of a shore on its pad is the corner passage. -/
theorem chain_pad : ((S.toShoreData Q).probe.obj ◁ cutι z hz W hidem hstar) ≫ (S.toShoreData Q).chainPassage.map =
    (S.toShoreData Q).G.cornerPass ≫ (cutι z hz W hidem hstar ▷ (S.toShoreData Q).probe.obj) :=
  (S.toShoreData Q).whiskerLeft_chain_of_coact S.cut_wireSplit

/-- The chain of a shore commutes with the range of the inclusion of its pad. -/
theorem chain_cut_comm :
    ((S.toShoreData Q).probe.obj ◁ (adj (cutι z hz W hidem hstar) ≫ cutι z hz W hidem hstar)) ≫
        (S.toShoreData Q).chainPassage.map =
      (S.toShoreData Q).chainPassage.map ≫
        ((adj (cutι z hz W hidem hstar) ≫ cutι z hz W hidem hstar) ▷ (S.toShoreData Q).probe.obj) := by
  rw [S.cut_range]
  exact Detectors.Alpha.relates_unitLeft (S.toShoreData Q).chainPassage (S.toShoreData Q).p_commutes

/-- The adjoint evaluation passes from the wire mate to the passage. -/
theorem mate_cupPass : CupPass (adj W.dualEv) (wireMate (d := bimMonoidalDagger (F := F)) (adj W.dualEv)
    (adj W.dualCoev) (S.toShoreData Q).chainPassage.map) (S.toShoreData Q).chainPassage.map :=
  (S.toShoreData Q).mate_cup

/-- The genuine mate of the chain of a shore on the conjugate of its pad, along the genuine-dual cup and cap. -/
theorem mate_pad_dual :
    ((S.toShoreData Q).probe.obj ◁ conjHom (cutι z hz W hidem hstar)) ≫ (S.toShoreData Q).matePassage.map =
      wireMate (d := bimMonoidalDagger (F := F)) (adj (cutObj z hz W hidem hstar).dualEv)
        (adj (cutObj z hz W hidem hstar).dualCoev)
        (S.toShoreData Q).G.cornerPass ≫ (conjHom (cutι z hz W hidem hstar) ▷ (S.toShoreData Q).probe.obj) :=
  wireMate_conj_pad (S.toShoreData Q).chainPassage.map (S.toShoreData Q).G.cornerPass
    (cutι z hz W hidem hstar) (cutι_iso z hz W hidem hstar) (S.chain_pad Q) (S.chain_cut_comm Q)
    ⟨(S.toShoreData Q).chainPassage.unitary_left, (S.toShoreData Q).chainPassage.unitary_right⟩
    ⟨(S.toShoreData Q).matePassage.unitary_left, (S.toShoreData Q).matePassage.unitary_right⟩
    (S.mate_cupPass Q)

/-- **The genuine mate of the chain of a shore on the conjugate of its pad** (in the proof of Lemma 15.16): the
genuine mate of the corner passage along the evaluation and the unit of `E = M Mᵛ`. -/
theorem mate_pad :
    ((S.toShoreData Q).probe.obj ◁ conjHom (cutι z hz W hidem hstar)) ≫ (S.toShoreData Q).matePassage.map =
      wireMate (d := bimMonoidalDagger (F := F)) (adj (S.toShoreData Q).A.ev) (adj (S.toShoreData Q).A.unit)
        (S.toShoreData Q).G.cornerPass ≫ (conjHom (cutι z hz W hidem hstar) ▷ (S.toShoreData Q).probe.obj) :=
  (S.mate_pad_dual Q).trans (congrArg (· ≫ (conjHom (cutι z hz W hidem hstar) ▷ (S.toShoreData Q).probe.obj))
    (wireMate_dualEnd S.hc (S.toShoreData Q).G.cornerPass).symm)

/-- **The cable of the chain of a shore and its mate through `W Wᵛ` on the seed gauge and a host chart**
(in the proof of Lemma 15.16): for `jA : D → M Mᵛ` carrying the host passage to `g`, the cable on
`u ⊗ jA (j ⊗ jᵛ)` is `g^* (jA (j ⊗ jᵛ) ⊗ u)`, `j` the inclusion of the cut wire. -/
theorem host_cable (jA : (S.toShoreData Q).X.DF.obj ⟶ (S.toShoreData Q).A.M ⊗ (S.toShoreData Q).A.Md)
    (g : (S.toShoreData Q).X.DF.obj ⊗ (S.toShoreData Q).X.DF.obj ⟶
      (S.toShoreData Q).X.DF.obj ⊗ (S.toShoreData Q).X.DF.obj)
    (hjA : (jA ▷ (S.toShoreData Q).X.DF.obj) ≫ (S.toShoreData Q).X.c.map = g ≫ ((S.toShoreData Q).X.DF.obj ◁ jA))
    (hg : adj g ≫ g = 𝟙 _) :
    ((S.toShoreData Q).G.gauge ⊗ₘ (jA ≫ (cutι z hz W hidem hstar ⊗ₘ conjHom (cutι z hz W hidem hstar)))) ≫
        ((S.toShoreData Q).chainPassage.cable (S.toShoreData Q).matePassage).map =
      adj g ≫ ((jA ≫ (cutι z hz W hidem hstar ⊗ₘ conjHom (cutι z hz W hidem hstar))) ⊗ₘ (S.toShoreData Q).G.gauge) :=
  gauge_host_cable (S.toShoreData Q).G (cutEnd_snakeDual S.hc) (S.toShoreData Q).chainPassage.map
    (S.toShoreData Q).matePassage.map (S.chain_pad Q)
    (S.mate_pad Q) jA g hjA hg

/-- **The corner `e calA` read into the probe of a shore factors through its seed gauge** (Lemma 15.16: `eP = Pe =
e calA`): the inclusion is `j_(e calA) k^*` cut by `e` on the cut probe, followed by the seed gauge. -/
theorem probeFineIncl_gauge {e : 𝟙_ (BimCat F) ⟶ 𝟙_ (BimCat F)} (SD : CentralSplit S.probe.DF)
    (SP : CentralSplit (S.probe.toFrobeniusP' (cutEnd_evNorm S.htr S.hca S.hc))) (SZ : CentralSplit S.H.cA)
    (rD : adj SD.j ≫ SD.j = unitLeft e S.probe.DF.obj) (rP : adj SP.j ≫ SP.j = unitLeft e S.probe.P) :
    probeFineIncl (cutEnd_evNorm S.htr S.hca S.hc) S.seedData SD SP SZ (k := S.H.k) =
      (SZ.j ≫ adj S.H.k ≫ unitLeft e (S.toShoreData Q).X.DF.obj) ≫ (S.toShoreData Q).G.gauge :=
  (probeFineIncl_eq_gauge (cutEnd_evNorm S.htr S.hca S.hc) S.seedData SD SP SZ (k := S.H.k) rD rP).trans
    (congrArg (fun t : (S.toShoreData Q).X.DF.obj ⟶ (S.toShoreData Q).X.DF.obj =>
      (SZ.j ≫ adj S.H.k ≫ t) ≫ (S.toShoreData Q).G.gauge) rD)

/-- **The cable of the chain of a shore and its mate through `W Wᵛ`, read on the corner `e calA` of its probe and of
its host chart, is the cut of the self-passage** (in the proof of Lemma 15.16: on matching corners the passage is
the restriction of the S-host, which on the own fine subalgebra is the self-passage). For a host
chart `jA` carrying the host passage to the corner along `k` of the adjoint of a passage `R` of `calA`, a position
`e` below `p` and central splits of `e D`, `e P`, `e calA`: on the corner `e calA` read into the probe
(`probeFineIncl`) and into the host chart through `j k^* e`, the cable is the cut of `R` by `e calA`. -/
theorem own_corner (jA : (S.toShoreData Q).X.DF.obj ⟶ S.A.M ⊗ S.A.Md)
    (R : Passage (bimMonoidalDagger (F := F)) S.H.cA.obj S.H.cA.obj)
    (hjA : (jA ▷ (S.toShoreData Q).X.DF.obj) ≫ (S.toShoreData Q).X.c.map =
      S.H.cornerR (adj R.map) ≫ ((S.toShoreData Q).X.DF.obj ◁ jA))
    {e : 𝟙_ (BimCat F) ⟶ 𝟙_ (BimCat F)} (SD : CentralSplit S.probe.DF)
    (SP : CentralSplit (S.probe.toFrobeniusP' (cutEnd_evNorm S.htr S.hca S.hc))) (SZ : CentralSplit S.H.cA)
    (rD : adj SD.j ≫ SD.j = unitLeft e S.probe.DF.obj) (rP : adj SP.j ≫ SP.j = unitLeft e S.probe.P)
    (rZ : adj SZ.j ≫ SZ.j = unitLeft e S.H.cA.obj) (hpe : S.H.p ≫ e = e) (he : e ≫ e = e)
    (hZ : UnitCommutes e S.H.cA.obj) :
    (probeFineIncl (cutEnd_evNorm S.htr S.hca S.hc) S.seedData SD SP SZ (k := S.H.k) ⊗ₘ
        ((SZ.j ≫ adj S.H.k ≫ unitLeft e (S.toShoreData Q).X.DF.obj) ≫ jA ≫
          (cutι z hz W hidem hstar ⊗ₘ conjHom (cutι z hz W hidem hstar)))) ≫
        ((S.toShoreData Q).chainPassage.cable (S.toShoreData Q).matePassage).map =
      ((SZ.j ⊗ₘ SZ.j) ≫ R.map ≫ (adj SZ.j ⊗ₘ adj SZ.j)) ≫
        (((SZ.j ≫ adj S.H.k ≫ unitLeft e (S.toShoreData Q).X.DF.obj) ≫ jA ≫
          (cutι z hz W hidem hstar ⊗ₘ conjHom (cutι z hz W hidem hstar))) ⊗ₘ
          probeFineIncl (cutEnd_evNorm S.htr S.hca S.hc) S.seedData SD SP SZ (k := S.H.k)) := by
  have hg : adj (S.H.cornerR (adj R.map)) ≫ S.H.cornerR (adj R.map) = 𝟙 _ :=
    (S.H.cornerR_unitary _
      (by change adj R.map ≫ adj (adj R.map) = 𝟙 _; rw [adj_adj_host]; exact R.unitary_right)
      (by change adj (adj R.map) ≫ adj R.map = 𝟙 _; rw [adj_adj_host]; exact R.unitary_left)).2
  have ec : adj (S.H.cornerR (adj R.map)) = (S.H.k ⊗ₘ S.H.k) ≫ R.map ≫ (adj S.H.k ⊗ₘ adj S.H.k) := by
    rw [show adj (S.H.cornerR (adj R.map)) = S.H.cornerR (adj (adj R.map)) from S.H.adjoint_cornerR _,
      adj_adj_host]
    unfold ShoreHost.cornerR
    rw [MonoidalCategory.tensorHom_def, MonoidalCategory.tensorHom_def]
    simp only [Category.assoc]
    rfl
  exact cable_corner_of_host (d := bimMonoidalDagger (F := F)) S.H.k SZ.j R.map (S.toShoreData Q).G.gauge
    (jA ≫ (cutι z hz W hidem hstar ⊗ₘ conjHom (cutι z hz W hidem hstar))) _ _ (S.H.cornerR (adj R.map))
    S.H.krange hpe he rZ SZ.iso hZ (S.probeFineIncl_gauge Q SD SP SZ rD rP)
    (S.host_cable Q jA (S.H.cornerR (adj R.map)) hjA hg) ec

end BimCat.ShorePackages

namespace BimCat

variable {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] {F : RefFrobenius K}
  {W W' : BimCat F} {seed : 𝟙_ (BimCat F) ⟶ W} {seed' : 𝟙_ (BimCat F) ⟶ W'}
  {dim : DimData (bimMonoidalDagger (F := F))}
  {hL hR : ℕ} {zL : Fin hL → (𝟙_ (BimCat F) ⟶ 𝟙_ (BimCat F))} {zR : Fin hR → (𝟙_ (BimCat F) ⟶ 𝟙_ (BimCat F))}
  {xL : K} {hxL : ∀ a, xL * a = a * xL} {iL : xL * xL = xL} {sL : star xL = xL} {cR : ℂ}
  (SR : ShorePackages xL hxL W' iL sL cR seed' dim zR zL) (QR : ShoreSquares SR)
  (u : W' ⟶ W) (hu : u ≫ adj u = 𝟙 W') (hu' : adj u ≫ u = 𝟙 W) (hseed : seed' ≫ u = seed)
  (hs : seed ≫ bimMonoidalDagger.adjoint seed = 𝟙 (𝟙_ (BimCat F)))

include hu in
/-- The cut inclusion followed by a unitary `u` is an isometry. -/
theorem cutι_comp_iso : (cutι xL hxL W' iL sL ≫ u) ≫ adj (cutι xL hxL W' iL sL ≫ u) = 𝟙 _ := by
  rw [adj_comp_bim', Category.assoc, reassoc_of% hu, cutι_iso]

/-- The chain of the mirror shore, read on `W` along `u`, commutes with the range of its pad `cutι ≫ u`. -/
theorem shoreDataT_chain_cut_comm :
    ((shoreDataT SR QR u hu hu' hseed hs).probe.obj ◁ (adj (cutι xL hxL W' iL sL ≫ u) ≫ (cutι xL hxL W' iL sL ≫ u))) ≫
        (shoreDataT SR QR u hu hu' hseed hs).chainPassage.map =
      (shoreDataT SR QR u hu hu' hseed hs).chainPassage.map ≫
        ((adj (cutι xL hxL W' iL sL ≫ u) ≫ (cutι xL hxL W' iL sL ≫ u)) ▷
          (shoreDataT SR QR u hu hu' hseed hs).probe.obj) := by
  have e : adj (cutι xL hxL W' iL sL ≫ u) ≫ (cutι xL hxL W' iL sL ≫ u) = unitLeft SR.H.p W := by
    rw [adj_comp_bim', Category.assoc, ← Category.assoc (adj (cutι xL hxL W' iL sL)), SR.cut_range,
      unitLeft_natural, ← Category.assoc, hu', Category.id_comp]
  rw [e]
  exact Detectors.Alpha.relates_unitLeft (shoreDataT SR QR u hu hu' hseed hs).chainPassage
    (shoreDataT SR QR u hu hu' hseed hs).p_commutes

/-- The adjoint evaluation passes from the wire mate of the shore data. -/
theorem shoreDataT_mate_cupPass : CupPass (adj W.dualEv) (wireMate (d := bimMonoidalDagger (F := F)) (adj W.dualEv)
    (adj W.dualCoev) (shoreDataT SR QR u hu hu' hseed hs).chainPassage.map)
    (shoreDataT SR QR u hu hu' hseed hs).chainPassage.map :=
  (shoreDataT SR QR u hu hu' hseed hs).mate_cup

/-- The genuine mate of the chain of the mirror shore, read on `W` along `u`, on the conjugate of its pad, along the
genuine-dual cup and cap. -/
theorem shoreDataT_mate_pad_dual :
    ((shoreDataT SR QR u hu hu' hseed hs).probe.obj ◁ conjHom (cutι xL hxL W' iL sL ≫ u)) ≫
        (shoreDataT SR QR u hu hu' hseed hs).matePassage.map =
      wireMate (d := bimMonoidalDagger (F := F)) (adj (cutObj xL hxL W' iL sL).dualEv)
        (adj (cutObj xL hxL W' iL sL).dualCoev) (shoreDataT SR QR u hu hu' hseed hs).G.cornerPass ≫
        (conjHom (cutι xL hxL W' iL sL ≫ u) ▷ (shoreDataT SR QR u hu hu' hseed hs).probe.obj) :=
  wireMate_conj_pad (shoreDataT SR QR u hu hu' hseed hs).chainPassage.map
    (shoreDataT SR QR u hu hu' hseed hs).G.cornerPass (cutι xL hxL W' iL sL ≫ u)
    (cutι_comp_iso u hu)
    (shoreDataT_whiskerLeft_chain SR QR u hu hu' hseed hs) (shoreDataT_chain_cut_comm SR QR u hu hu' hseed hs)
    ⟨(shoreDataT SR QR u hu hu' hseed hs).chainPassage.unitary_left,
      (shoreDataT SR QR u hu hu' hseed hs).chainPassage.unitary_right⟩
    ⟨(shoreDataT SR QR u hu hu' hseed hs).matePassage.unitary_left,
      (shoreDataT SR QR u hu hu' hseed hs).matePassage.unitary_right⟩
    (shoreDataT_mate_cupPass SR QR u hu hu' hseed hs)

/-- **The genuine mate of the chain of the mirror shore on the conjugate of its pad**, read on `W` along `u`. -/
theorem shoreDataT_mate_pad :
    ((shoreDataT SR QR u hu hu' hseed hs).probe.obj ◁ conjHom (cutι xL hxL W' iL sL ≫ u)) ≫
        (shoreDataT SR QR u hu hu' hseed hs).matePassage.map =
      wireMate (d := bimMonoidalDagger (F := F)) (adj (shoreDataT SR QR u hu hu' hseed hs).A.ev)
        (adj (shoreDataT SR QR u hu hu' hseed hs).A.unit) (shoreDataT SR QR u hu hu' hseed hs).G.cornerPass ≫
        (conjHom (cutι xL hxL W' iL sL ≫ u) ▷ (shoreDataT SR QR u hu hu' hseed hs).probe.obj) :=
  (shoreDataT_mate_pad_dual SR QR u hu hu' hseed hs).trans
    (congrArg (· ≫ (conjHom (cutι xL hxL W' iL sL ≫ u) ▷ (shoreDataT SR QR u hu hu' hseed hs).probe.obj))
      (wireMate_dualEnd SR.hc (shoreDataT SR QR u hu hu' hseed hs).G.cornerPass).symm)

/-- **The cable of the chain of the mirror shore and its mate through `W Wᵛ` on the seed gauge and a host chart**,
read on `W` along `u` (Lemma 15.16, (g)). -/
theorem shoreDataT_host_cable
    (jA : (shoreDataT SR QR u hu hu' hseed hs).X.DF.obj ⟶
      (shoreDataT SR QR u hu hu' hseed hs).A.M ⊗ (shoreDataT SR QR u hu hu' hseed hs).A.Md)
    (g : (shoreDataT SR QR u hu hu' hseed hs).X.DF.obj ⊗ (shoreDataT SR QR u hu hu' hseed hs).X.DF.obj ⟶
      (shoreDataT SR QR u hu hu' hseed hs).X.DF.obj ⊗ (shoreDataT SR QR u hu hu' hseed hs).X.DF.obj)
    (hjA : (jA ▷ (shoreDataT SR QR u hu hu' hseed hs).X.DF.obj) ≫ (shoreDataT SR QR u hu hu' hseed hs).X.c.map =
      g ≫ ((shoreDataT SR QR u hu hu' hseed hs).X.DF.obj ◁ jA))
    (hg : adj g ≫ g = 𝟙 _) :
    ((shoreDataT SR QR u hu hu' hseed hs).G.gauge ⊗ₘ
        (jA ≫ ((cutι xL hxL W' iL sL ≫ u) ⊗ₘ conjHom (cutι xL hxL W' iL sL ≫ u)))) ≫
        ((shoreDataT SR QR u hu hu' hseed hs).chainPassage.cable (shoreDataT SR QR u hu hu' hseed hs).matePassage).map =
      adj g ≫ ((jA ≫ ((cutι xL hxL W' iL sL ≫ u) ⊗ₘ conjHom (cutι xL hxL W' iL sL ≫ u))) ⊗ₘ
        (shoreDataT SR QR u hu hu' hseed hs).G.gauge) :=
  gauge_host_cable (shoreDataT SR QR u hu hu' hseed hs).G (cutEnd_snakeDual SR.hc)
    (shoreDataT SR QR u hu hu' hseed hs).chainPassage.map (shoreDataT SR QR u hu hu' hseed hs).matePassage.map
    (shoreDataT_whiskerLeft_chain SR QR u hu hu' hseed hs) (shoreDataT_mate_pad SR QR u hu hu' hseed hs) jA g hjA hg

/-- **The corner `e calD` read into the probe of the mirror shore factors through its seed gauge** (Lemma 15.16). -/
theorem shoreDataT_probeFineIncl_gauge {e : 𝟙_ (BimCat F) ⟶ 𝟙_ (BimCat F)} (SD : CentralSplit SR.probe.DF)
    (SP : CentralSplit (SR.probe.toFrobeniusP' (cutEnd_evNorm SR.htr SR.hca SR.hc))) (SZ : CentralSplit SR.H.cA)
    (rD : adj SD.j ≫ SD.j = unitLeft e SR.probe.DF.obj) (rP : adj SP.j ≫ SP.j = unitLeft e SR.probe.P) :
    probeFineIncl (cutEnd_evNorm SR.htr SR.hca SR.hc) SR.seedData SD SP SZ (k := SR.H.k) =
      (SZ.j ≫ adj SR.H.k ≫ unitLeft e (shoreDataT SR QR u hu hu' hseed hs).X.DF.obj) ≫
        (shoreDataT SR QR u hu hu' hseed hs).G.gauge :=
  (probeFineIncl_eq_gauge (cutEnd_evNorm SR.htr SR.hca SR.hc) SR.seedData SD SP SZ (k := SR.H.k) rD rP).trans
    (congrArg (fun t : (shoreDataT SR QR u hu hu' hseed hs).X.DF.obj ⟶
        (shoreDataT SR QR u hu hu' hseed hs).X.DF.obj =>
      (SZ.j ≫ adj SR.H.k ≫ t) ≫ (shoreDataT SR QR u hu hu' hseed hs).G.gauge) rD)

/-- **The cable of the chain of the mirror shore and its mate through `W Wᵛ`, read on the corner `e calA` of its probe
and of its host chart, is the cut of the self-passage**, read on `W` along `u` (Lemma 15.16, (g)). -/
theorem shoreDataT_own_corner (jA : (shoreDataT SR QR u hu hu' hseed hs).X.DF.obj ⟶ SR.A.M ⊗ SR.A.Md)
    (R : Passage (bimMonoidalDagger (F := F)) SR.H.cA.obj SR.H.cA.obj)
    (hjA : (jA ▷ (shoreDataT SR QR u hu hu' hseed hs).X.DF.obj) ≫ (shoreDataT SR QR u hu hu' hseed hs).X.c.map =
      SR.H.cornerR (adj R.map) ≫ ((shoreDataT SR QR u hu hu' hseed hs).X.DF.obj ◁ jA))
    {e : 𝟙_ (BimCat F) ⟶ 𝟙_ (BimCat F)} (SD : CentralSplit SR.probe.DF)
    (SP : CentralSplit (SR.probe.toFrobeniusP' (cutEnd_evNorm SR.htr SR.hca SR.hc))) (SZ : CentralSplit SR.H.cA)
    (rD : adj SD.j ≫ SD.j = unitLeft e SR.probe.DF.obj) (rP : adj SP.j ≫ SP.j = unitLeft e SR.probe.P)
    (rZ : adj SZ.j ≫ SZ.j = unitLeft e SR.H.cA.obj) (hpe : SR.H.p ≫ e = e) (he : e ≫ e = e)
    (hZ : UnitCommutes e SR.H.cA.obj) :
    (probeFineIncl (cutEnd_evNorm SR.htr SR.hca SR.hc) SR.seedData SD SP SZ (k := SR.H.k) ⊗ₘ
        ((SZ.j ≫ adj SR.H.k ≫ unitLeft e (shoreDataT SR QR u hu hu' hseed hs).X.DF.obj) ≫ jA ≫
          ((cutι xL hxL W' iL sL ≫ u) ⊗ₘ conjHom (cutι xL hxL W' iL sL ≫ u)))) ≫
        ((shoreDataT SR QR u hu hu' hseed hs).chainPassage.cable (shoreDataT SR QR u hu hu' hseed hs).matePassage).map =
      ((SZ.j ⊗ₘ SZ.j) ≫ R.map ≫ (adj SZ.j ⊗ₘ adj SZ.j)) ≫
        (((SZ.j ≫ adj SR.H.k ≫ unitLeft e (shoreDataT SR QR u hu hu' hseed hs).X.DF.obj) ≫ jA ≫
          ((cutι xL hxL W' iL sL ≫ u) ⊗ₘ conjHom (cutι xL hxL W' iL sL ≫ u))) ⊗ₘ
          probeFineIncl (cutEnd_evNorm SR.htr SR.hca SR.hc) SR.seedData SD SP SZ (k := SR.H.k)) := by
  have hg : adj (SR.H.cornerR (adj R.map)) ≫ SR.H.cornerR (adj R.map) = 𝟙 _ :=
    (SR.H.cornerR_unitary _
      (by change adj R.map ≫ adj (adj R.map) = 𝟙 _; rw [adj_adj_host]; exact R.unitary_right)
      (by change adj (adj R.map) ≫ adj R.map = 𝟙 _; rw [adj_adj_host]; exact R.unitary_left)).2
  have ec : adj (SR.H.cornerR (adj R.map)) = (SR.H.k ⊗ₘ SR.H.k) ≫ R.map ≫ (adj SR.H.k ⊗ₘ adj SR.H.k) := by
    rw [show adj (SR.H.cornerR (adj R.map)) = SR.H.cornerR (adj (adj R.map)) from SR.H.adjoint_cornerR _,
      adj_adj_host]
    unfold ShoreHost.cornerR
    rw [MonoidalCategory.tensorHom_def, MonoidalCategory.tensorHom_def]
    simp only [Category.assoc]
    rfl
  have hinc := shoreDataT_probeFineIncl_gauge SR QR u hu hu' hseed hs SD SP SZ rD rP
  exact cable_corner_of_host (d := bimMonoidalDagger (F := F)) SR.H.k SZ.j R.map
    (shoreDataT SR QR u hu hu' hseed hs).G.gauge
    (jA ≫ ((cutι xL hxL W' iL sL ≫ u) ⊗ₘ conjHom (cutι xL hxL W' iL sL ≫ u))) _ _ (SR.H.cornerR (adj R.map))
    SR.H.krange hpe he rZ SZ.iso hZ hinc
    (shoreDataT_host_cable SR QR u hu hu' hseed hs jA (SR.H.cornerR (adj R.map)) hjA hg) ec

end BimCat

end SymPlGH.Evaluation.Odd.Chains
