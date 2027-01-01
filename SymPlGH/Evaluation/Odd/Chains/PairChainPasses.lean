module

public import SymPlGH.Evaluation.Odd.Chains.PairChainCable
public import SymPlGH.Evaluation.Odd.Chains.PaddingTwo
public import SymPlGH.Evaluation.Odd.Chains.ChainAssembly

/-!
# The descended map of two letters passes the chain and its mate (Lemma 15.16)

Lemma 15.16 and its proof (`P_B` passes the S-host and the seed cables, so in the representative of the
descended probe it induces a projection by acting on the probe in the middle, and the curry square and the
left action extension carry it through `b` and `χ`), with the seed gauge `u : D ≅ pP`, the right-action
passage `b` with `χ(1 ⊗ r) = (r ⊗ 1)(1 ⊗ b)(χ ⊗ 1)`, the chain `R` through `W ≅ Np ⊗_A M`, and its genuine
mate.

For a map `g` of the two letters `D D` of the probe commuting with the cabled host passage (`HostComm₂`), with
`G := descend₂ (g ⊗ 1_M)` its descent to `P P`:

* `SeedData.gauge₂_descend₂`: the seed gauge on two letters intertwines `g` with `G`
  (`g (u ⊗ u) = (u ⊗ u) G`), and `descend₂_gauge₂Adj` the adjoint form;
* `SeedData.cornerPass_cable_comm`: `G` passes the cable over `P P` of the corner passage `(u^* ⊗ 1) χ`
  through `M`;
* `RightActionData.b_cable_comm`: `G` passes the cable over `P P` of `b` through `N` (the uniqueness of the
  twist of the right action, `RAct.transfer`);
* `ChainSquares.chain_cable_comm`, `ChainSquares.mate_cable_comm`: `G` passes the cables over `P P` of the
  chain `R` through `W` and of its genuine mate through `Wᵛ`;
* `ShoreData.pair_chain_comm`, `ShoreData.pair_mate_comm`: the same for the chain and the mate of a shore.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Chains

open CategoryTheory MonoidalCategory SymPlGH.Evaluation.Odd.Structure

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C}

/-- A map commuting with a unitary commutes with its adjoint in the other order. -/
theorem comm_adjoint_of_unitary {P Q : C} {T : P ⟶ Q} (hT : T ≫ d.adjoint T = 𝟙 _ ∧ d.adjoint T ≫ T = 𝟙 _)
    {a : P ⟶ P} {b : Q ⟶ Q} (h : a ≫ T = T ≫ b) : b ≫ d.adjoint T = d.adjoint T ≫ a := by
  calc b ≫ d.adjoint T = d.adjoint T ≫ (T ≫ b) ≫ d.adjoint T := by
        rw [← Category.assoc, ← Category.assoc, hT.2, Category.id_comp]
    _ = d.adjoint T ≫ a := by rw [← h, Category.assoc, hT.1, Category.comp_id]

namespace EndAlgebra

namespace FrobeniusProbe

variable {A : EndAlgebra d} {hl : A.Laws} {hs : A.Snake} {X : A.FrobeniusProbe hl hs}

namespace SeedData

variable (G : X.SeedData)

/-- **The seed gauge on two letters**, `u ⊗ u : D D → P P`. -/
def gauge₂ : X.DF.obj ⊗ X.DF.obj ⟶ X.P ⊗ X.P := (X.DF.obj ◁ G.gauge) ≫ (G.gauge ▷ X.P)

/-- The adjoint of the two-letter gauge is the adjoint gauge on the first letter followed by the
    adjoint gauge on the second letter. -/
theorem adjoint_gauge₂ :
    d.adjoint G.gauge₂ = (d.adjoint G.gauge ▷ X.P) ≫ (X.DF.obj ◁ d.adjoint G.gauge) := by
  rw [gauge₂, d.adjoint_comp, d.adjoint_whiskerRight, d.adjoint_whiskerLeft]

/-- **The seed gauge intertwines a map of the two letters with its descent** (Lemma 15.16: `χ(d ⊗ p v) = p v ⊗ u(d)`
on each letter): `g (u ⊗ u) = (u ⊗ u) descend₂ (g ⊗ 1_M)`. -/
theorem gauge₂_descend₂ (he : A.EvNorm) {g : X.DF.obj ⊗ X.DF.obj ⟶ X.DF.obj ⊗ X.DF.obj}
    (hg : X.HostComm₂ g) : g ≫ G.gauge₂ = G.gauge₂ ≫ X.descend₂ (X.letters₂ g) := by
  have hr : MoritaDict.Rel (MoritaDict.tens X.chiL X.chiL) (MoritaDict.tens X.chiL X.chiL) g
      (X.descend₂ (X.letters₂ g)) := X.passCable_descend₂ he hg
  have h := MoritaDict.Rel.seed G.v_norm hr (G.gauge_seed.tensor G.gauge_seed) (G.gauge_seed.tensor G.gauge_seed)
  calc g ≫ G.gauge₂ = g ≫ G.gauge₂ ≫ unitLeft G.p (X.P ⊗ X.P) := by rw [gauge₂, G.tens_gauge_supp]
    _ = G.gauge₂ ≫ X.descend₂ (X.letters₂ g) ≫ unitLeft G.p (X.P ⊗ X.P) := h
    _ = (G.gauge₂ ≫ unitLeft G.p (X.P ⊗ X.P)) ≫ X.descend₂ (X.letters₂ g) := by
        rw [← unitLeft_natural, Category.assoc]
    _ = G.gauge₂ ≫ X.descend₂ (X.letters₂ g) := by rw [gauge₂, G.tens_gauge_supp]

/-- **The adjoint form**: `descend₂ (g ⊗ 1_M) (u ⊗ u)^* = (u ⊗ u)^* g`. -/
theorem descend₂_gauge₂Adj (he : A.EvNorm) {g : X.DF.obj ⊗ X.DF.obj ⟶ X.DF.obj ⊗ X.DF.obj}
    (hg : X.HostComm₂ g) :
    X.descend₂ (X.letters₂ g) ≫ d.adjoint G.gauge₂ = d.adjoint G.gauge₂ ≫ g := by
  have hg' : X.HostComm₂ (d.adjoint g) := X.hostComm₂_adjoint hg
  have hG : X.ActComm₂ (X.letters₂ g) := X.actComm₂_of_hostComm₂ hg
  have hG' : X.ActComm₂ (d.adjoint (X.letters₂ g)) := by
    rw [← X.letters₂_adjoint]; exact X.actComm₂_of_hostComm₂ hg'
  have h := congrArg d.adjoint (G.gauge₂_descend₂ he hg')
  rw [d.adjoint_comp, d.adjoint_comp, d.adjoint_adjoint, X.letters₂_adjoint, X.descend₂_adjoint he hG hG',
    d.adjoint_adjoint] at h
  exact h.symm

/-- **The cable over `P P` of the corner passage** `(u^* ⊗ 1_M) χ` is `(u ⊗ u)^*` followed by the cable of `χ`. -/
theorem passCable_cornerPass :
    passCable G.cornerPass G.cornerPass = (d.adjoint G.gauge₂ ▷ A.M) ≫ passCable X.chiL X.chiL := by
  rw [adjoint_gauge₂, ← whisker_exchange]
  unfold passCable cornerPass
  simp only [MonoidalCategory.whiskerLeft_comp, MonoidalCategory.comp_whiskerRight, Category.assoc]
  rw [← associator_inv_naturality_left_assoc, whisker_exchange_assoc]
  monoidal

/-- **The descended map passes the cable of the corner passage** over `P P`. -/
theorem cornerPass_cable_comm (he : A.EvNorm) {g : X.DF.obj ⊗ X.DF.obj ⟶ X.DF.obj ⊗ X.DF.obj}
    (hg : X.HostComm₂ g) :
    (X.descend₂ (X.letters₂ g) ▷ A.M) ≫ passCable G.cornerPass G.cornerPass =
      passCable G.cornerPass G.cornerPass ≫ (A.M ◁ X.descend₂ (X.letters₂ g)) := by
  rw [passCable_cornerPass]
  calc (X.descend₂ (X.letters₂ g) ▷ A.M) ≫ (d.adjoint G.gauge₂ ▷ A.M) ≫ passCable X.chiL X.chiL
      = ((X.descend₂ (X.letters₂ g) ≫ d.adjoint G.gauge₂) ▷ A.M) ≫ passCable X.chiL X.chiL := by
        rw [comp_whiskerRight, Category.assoc]
    _ = (d.adjoint G.gauge₂ ▷ A.M) ≫ (g ▷ A.M) ≫ passCable X.chiL X.chiL := by
        rw [G.descend₂_gauge₂Adj he hg, comp_whiskerRight, Category.assoc]
    _ = ((d.adjoint G.gauge₂ ▷ A.M) ≫ passCable X.chiL X.chiL) ≫ (A.M ◁ X.descend₂ (X.letters₂ g)) := by
        rw [X.passCable_descend₂ he hg, Category.assoc]

end SeedData

namespace RightActionData

variable (Rd : X.RightActionData)

/-- **The descended map passes the cable of `b`** over `P P` (Lemma 15.16: the uniqueness of the twist of the right
action, read through the cable of `χ`). -/
theorem b_cable_comm (he : A.EvNorm) {g : X.DF.obj ⊗ X.DF.obj ⟶ X.DF.obj ⊗ X.DF.obj} (hg : X.HostComm₂ g) :
    (X.descend₂ (X.letters₂ g) ▷ Rd.N.obj) ≫ passCable Rd.b Rd.b =
      passCable Rd.b Rd.b ≫ (Rd.N.obj ◁ X.descend₂ (X.letters₂ g)) :=
  RightMorita.RAct.transfer (R := Rd.morita) (MoritaDict.tens_unitary X.chiL_dictUnitary X.chiL_dictUnitary)
    (show MoritaDict.Rel (MoritaDict.tens X.chiL X.chiL) (MoritaDict.tens X.chiL X.chiL) g
      (X.descend₂ (X.letters₂ g)) from X.passCable_descend₂ he hg) (Rd.rAct.tens Rd.rAct) (Rd.rAct.tens Rd.rAct)

end RightActionData

namespace ChainSquares

variable {G : X.SeedData} {Rd : X.RightActionData} {Wi : WireData d} (CS : ChainSquares G Rd Wi)

/-- **The descended map passes the cable of the chain** `R` over `P P` (Lemma 15.16). -/
theorem chain_cable_comm (he : A.EvNorm) (pP : UnitCommutes G.p X.P)
    (hu : Rd.b ≫ d.adjoint Rd.b = 𝟙 _ ∧ d.adjoint Rd.b ≫ Rd.b = 𝟙 _)
    {g : X.DF.obj ⊗ X.DF.obj ⟶ X.DF.obj ⊗ X.DF.obj} (hg : X.HostComm₂ g) :
    (X.descend₂ (X.letters₂ g) ▷ Wi.W) ≫ passCable CS.chain CS.chain =
      passCable CS.chain CS.chain ≫ (Wi.W ◁ X.descend₂ (X.letters₂ g)) :=
  passCable_restrictSplit_comm CS.ι (chainPass G Rd) CS.ι_iso (CS.comm pP hu)
    (passCable_pass2_comm Rd.b G.cornerPass (Rd.b_cable_comm he hg) (G.cornerPass_cable_comm he hg))

/-- **The descended map passes the cable of the genuine mate of the chain** over `P P`: the mate of the cable is
the cable of the mates (`wireMate_unique`), and the mate is natural in the passing object. -/
theorem mate_cable_comm (he : A.EvNorm) (pP : UnitCommutes G.p X.P) (M_supp : unitLeft G.p A.M = 𝟙 A.M)
    (hu : Rd.b ≫ d.adjoint Rd.b = 𝟙 _ ∧ d.adjoint Rd.b ≫ Rd.b = 𝟙 _)
    {g : X.DF.obj ⊗ X.DF.obj ⟶ X.DF.obj ⊗ X.DF.obj} (hg : X.HostComm₂ g) :
    (X.descend₂ (X.letters₂ g) ▷ Wi.Wd) ≫
        passCable (wireMate (d := d) Wi.cup Wi.cap CS.chain) (wireMate (d := d) Wi.cup Wi.cap CS.chain) =
      passCable (wireMate (d := d) Wi.cup Wi.cap CS.chain) (wireMate (d := d) Wi.cup Wi.cap CS.chain) ≫
        (Wi.Wd ◁ X.descend₂ (X.letters₂ g)) := by
  have hR := CS.chain_unitary pP M_supp hu
  have hT : passCable CS.chain CS.chain ≫ d.adjoint (passCable CS.chain CS.chain) = 𝟙 _ ∧
      d.adjoint (passCable CS.chain CS.chain) ≫ passCable CS.chain CS.chain = 𝟙 _ :=
    passA2_unitary (A := X.toFrobeniusP' he) hR
  have e : passCable (wireMate (d := d) Wi.cup Wi.cap CS.chain) (wireMate (d := d) Wi.cup Wi.cap CS.chain) =
      wireMate (d := d) Wi.cup Wi.cap (passCable CS.chain CS.chain) :=
    wireMate_unique Wi.cup Wi.cap Wi.snake_Wd (passA2 (A := X.toFrobeniusP' he) CS.chain) hT.1
      (passA2 (A := X.toFrobeniusP' he) (wireMate (d := d) Wi.cup Wi.cap CS.chain))
      (cupPass_passA2 (A := X.toFrobeniusP' he) Wi.cup (wireMate_cup Wi.cup Wi.cap Wi.snake_W CS.chain hR.2))
  rw [e]
  exact wireMate_natural Wi.cup Wi.cap _ _ _
    (comm_adjoint_of_unitary hT (CS.chain_cable_comm he pP hu hg))

end ChainSquares

end FrobeniusProbe

end EndAlgebra

namespace ShoreData

open EndAlgebra EndAlgebra.FrobeniusProbe

variable {act : ActualClass d} {Wi : WireData d} {dim : DimData d} {ho hp : ℕ}
  {own : Fin ho → (𝟙_ C ⟶ 𝟙_ C)} {opp : Fin hp → (𝟙_ C ⟶ 𝟙_ C)} (S : ShoreData act Wi dim own opp)

/-- **A map of the two letters of the probe passing the S-host descends to a map of `P P` passing the cable of
the chain** (Lemma 15.16). -/
theorem pair_chain_comm {g : S.X.DF.obj ⊗ S.X.DF.obj ⟶ S.X.DF.obj ⊗ S.X.DF.obj} (hg : S.X.HostComm₂ g) :
    (S.X.descend₂ (S.X.letters₂ g) ▷ Wi.W) ≫ passCable S.chainPassage.map S.chainPassage.map =
      passCable S.chainPassage.map S.chainPassage.map ≫ (Wi.W ◁ S.X.descend₂ (S.X.letters₂ g)) :=
  S.CS.chain_cable_comm S.he S.p_commutes S.b_unitary hg

/-- **The same map passes the cable of the genuine mate of the chain.** -/
theorem pair_mate_comm {g : S.X.DF.obj ⊗ S.X.DF.obj ⟶ S.X.DF.obj ⊗ S.X.DF.obj} (hg : S.X.HostComm₂ g) :
    (S.X.descend₂ (S.X.letters₂ g) ▷ Wi.Wd) ≫ passCable S.matePassage.map S.matePassage.map =
      passCable S.matePassage.map S.matePassage.map ≫ (Wi.Wd ◁ S.X.descend₂ (S.X.letters₂ g)) :=
  S.CS.mate_cable_comm S.he S.p_commutes S.M_supp S.b_unitary hg

end ShoreData

end SymPlGH.Evaluation.Odd.Chains
