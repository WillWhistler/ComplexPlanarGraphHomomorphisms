module

public import SymPlGH.Evaluation.Odd.Record.Shore.ShoreFamActual
public import SymPlGH.Evaluation.Odd.Chains.ShoreRealize
public import SymPlGH.Evaluation.Odd.Structure.ShoreSideSquares
public import SymPlGH.Evaluation.Odd.Detectors.Alpha.NestedCup
public import SymPlGH.Evaluation.Odd.Record.Shore.ShorePairCharts
public import SymPlGH.Evaluation.Odd.Detectors.PairCoordinatesFam

@[expose] public section

attribute [local simp] Function.swap

/-!
# The realized units of the probes of all the shores (Section 15)

Lemma 15.16 (in the S-host chart the left action embeds `D_b` isometrically into
`M_b M_b^v`; this chart realises `Q` within an independent word on `W` and `W^v` through an actual isometric
inclusion; up to the fixed normalisation, the unit is sent to the coevaluation `K → M_b^v M_b` with the unit
of `M_b M_b^v` inserted in the middle, whose squared norm on `K` is a positive scalar because the multiplicity
of the chain is constant).

At a side of a shore (`ShoreSide`), at the position of a slot:

* `ShoreSide.unitAR_gram`, `unitB`, `unitB_iso`: the unit of `B = F(A)` has Gram `q`; its normalization;
* `ShoreSide.sideRealize`, `sideRealize_iso`, `side_unit`, `side_gram'`: **the realization of the descended probe of
  the side in the words of a wire `Y`** along an identification `v` of its wire with `Y` (R1 at the packages of the
  side, with the S-host tensor comparison `hostZeta` and the normalized unit of `F(A)`): an isometry carrying the unit
  to a nonzero multiple of the nested cup of the cup and coevaluation of `Y` cut by the position, of Gram `q |S|`;
* `ChainData.pairWords_actual`, `pairWords_iso`, `UnitRealization.ofPair`, `UnitRealization.ofPairInl`: a realization
  of a probe from such an isometry into `(Wᵛ W)(Wᵛ W)`, also read on the words with more letters;
* `ShoreSideInputs.sideRealize_actual`: the realization is a supported actual map;
* `JointBase.scalarClosed_qScale`, `JointBase.rangeActual_unitAR`, `JointBase.rangeActual_unitAL`,
  `JointBase.rangeActual_srcWire`, `JointBase.rangeActual_conjCarryR`: over every actual class with the base
  memberships, the closure under `q^(-1/2)`, the units of `F(A_R)` and `F(A_L)`, the source identification of the
  mirror wire and the conjugate of the cut mirror wire carried into the wire are actual (at the joint opening:
  `pairAct_qScale`, `rangeActual_unitAR`, `rangeActual_unitAL`, `rangeActual_srcWire`, `rangeActual_conjCarryR`);
* `famLeftReal`, `famRightReal`: **the realized units of the probes of all the shores** on the chain datum of a cell
  with the projection letters (`famExt`), cut by the positions `z^R_j`, `z^L_l` of the shores.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.ShoreSide

open CategoryTheory MonoidalCategory Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.TwoSorted

variable {σ' : Type} [Fintype σ'] [DecidableEq σ'] {F : CodeFamily σ'} {e : Bool → σ'} {pt : ∀ b, F.X (e b)}
  {q : ℕ} (σ : ShoreSide F e pt q) (O : OuterOpening F) {r : ℕ} {V : Matrix (Fin O.k) (Fin r) ℂ}
  (hV : CornerData O.res.refAlg V) (hp : V * Vᴴ ∈ O.res.refAlg) (i : Fin (O.n + 2))
  (pD : CPass O.res V σ.D) (pA : CPass O.res V σ.A) (pW : CPass O.res V σ.W) (pWv : CPass O.res V σ.Wv)

/-- The unit of `F(A)` has Gram `q`. -/
theorem unitAR_gram : σ.unitAR O hV hp pA ≫ BimCat.adj (σ.unitAR O hV hp pA) = (q : ℂ) • 𝟙 _ := by
  have e := letterUnit_eq O.res σ.A coordinateCopy_specialDaggerFrobenius hV hp
    (Carrier.hom_copy_of_carrierMagic σ.A σ.A_magic) (hom_onesCol σ.A σ.A_rowUnit) pA
    (passesCarrier_unitC O.res hV hp)
  have h := letterUnit_norm O.res σ.A coordinateCopy_specialDaggerFrobenius hV hp
    (Carrier.hom_copy_of_carrierMagic σ.A σ.A_magic) (hom_onesCol σ.A σ.A_rowUnit) pA
    (passesCarrier_unitC O.res hV hp)
  rw [e, OddSupportPair.ShoreMatrices.unitNormSq_onesCol] at h
  exact h

include σ in
/-- The number of points `q` is nonzero. -/
theorem q_ne_zero : q ≠ 0 := by
  obtain ⟨⟨x, _⟩⟩ := σ.nonemptyS
  exact (Fin.pos x).ne'

include σ in
/-- The Hadamard class scale of `Fin q` is nonzero. -/
theorem qScale_ne : hadamardClassScale (Fin q) ≠ 0 := fun h => by
  have e := hadamardClassScale_mul_self (D := Fin q)
  rw [h, zero_mul, Fintype.card_fin] at e
  exact inv_ne_zero (Nat.cast_ne_zero.2 σ.q_ne_zero) e.symm

/-- **The normalized unit of `B = F(A)`**. -/
abbrev unitB : 𝟙_ (BimCat (cornerRefFrobenius hV)) ⟶ (carrierData O.res σ.A hV hp pA).letter :=
  hadamardClassScale (Fin q) • σ.unitAR O hV hp pA

/-- The unit of the side is an isometry. -/
theorem unitB_iso : σ.unitB O hV hp pA ≫ BimCat.adj (σ.unitB O hV hp pA) = 𝟙 _ := by
  have hs : BimCat.adj (σ.unitB O hV hp pA) =
      star (hadamardClassScale (Fin q)) • BimCat.adj (σ.unitAR O hV hp pA) := by
    apply BimCat.mat_injective
    rw [BimCat.mat_adj, BimCat.mat_smul_bim, BimCat.mat_smul_bim, BimCat.mat_adj, Matrix.conjTranspose_smul]
  rw [hs, Linear.smul_comp, Linear.comp_smul, σ.unitAR_gram O hV hp pA, smul_smul, smul_smul,
    hadamardClassScale_adjoint, hadamardClassScale_mul_self, Fintype.card_fin,
    inv_mul_cancel₀ (Nat.cast_ne_zero.2 σ.q_ne_zero), one_smul]

section Realize

variable (pN : CPass O.res V σ.N) (hi : O.sort i = e σ.s) (hcpi : σ.HcPi O hV hp i pD pA pW pWv pN hi)
  {Y : BimCat (cornerRefFrobenius hV)} (v : (carrierData O.res σ.W hV hp pW).letter ⟶ Y)

local notation "Sp" => σ.shorePkgs O hV hp i pD pA pW pWv pN hi hcpi

/-- The cut wire carried into `Y` along `v`. -/
abbrev carryCut : (Sp).A.M ⟶ Y :=
  BimCat.cutι (σ.pos O hV i) (σ.pos_central O hV i) (carrierData O.res σ.W hV hp pW).letter (σ.pos_idem O hV i)
    (σ.pos_star O hV i) ≫ v

/-- **The realization of the descended probe of the side in the words of `Y`** (Section 15): the representative of
the probe, the corner probe embedded into `M Mᵛ` by the left action in the S-host chart with the normalized unit of
`F(A)`, and the cut wire carried into `Y` along `v`. -/
abbrev sideRealize : (Sp).probe.P ⟶ (BimCat.dualObj Y ⊗ Y) ⊗ (BimCat.dualObj Y ⊗ Y) :=
  (Sp).realize (σ.hostZeta O hV hp pD pA) (σ.unitB O hV hp pA) (σ.carryCut O hV hp i pD pA pW pWv pN hi hcpi v)

/-- Cutting then carrying along an isometry `v` is an isometry. -/
theorem cutCarry_iso (hv : v ≫ BimCat.adj v = 𝟙 _) :
    (BimCat.cutι (σ.pos O hV i) (σ.pos_central O hV i) (carrierData O.res σ.W hV hp pW).letter
      (σ.pos_idem O hV i) (σ.pos_star O hV i) ≫ v) ≫ BimCat.adj (BimCat.cutι (σ.pos O hV i) (σ.pos_central O hV i)
        (carrierData O.res σ.W hV hp pW).letter (σ.pos_idem O hV i) (σ.pos_star O hV i) ≫ v) = 𝟙 _ := by
  rw [BimCat.adj_comp_bim', Category.assoc, reassoc_of% hv, BimCat.cutι_iso]

/-- The range of cutting then carrying along a coisometry `v` is the central cut. -/
theorem cutCarry_range (hv' : BimCat.adj v ≫ v = 𝟙 _) :
    BimCat.adj (BimCat.cutι (σ.pos O hV i) (σ.pos_central O hV i) (carrierData O.res σ.W hV hp pW).letter
      (σ.pos_idem O hV i) (σ.pos_star O hV i) ≫ v) ≫ (BimCat.cutι (σ.pos O hV i) (σ.pos_central O hV i)
        (carrierData O.res σ.W hV hp pW).letter (σ.pos_idem O hV i) (σ.pos_star O hV i) ≫ v) =
      unitLeft (BimCat.centralUnit (σ.pos O hV i) (σ.pos_central O hV i)) Y := by
  have hc : BimCat.adj (BimCat.cutι (σ.pos O hV i) (σ.pos_central O hV i) (carrierData O.res σ.W hV hp pW).letter
      (σ.pos_idem O hV i) (σ.pos_star O hV i)) ≫ BimCat.cutι (σ.pos O hV i) (σ.pos_central O hV i)
        (carrierData O.res σ.W hV hp pW).letter (σ.pos_idem O hV i) (σ.pos_star O hV i) =
      unitLeft (BimCat.centralUnit (σ.pos O hV i) (σ.pos_central O hV i)) (carrierData O.res σ.W hV hp pW).letter :=
    BimCat.cutι_range _ _ _ _ _
  rw [BimCat.adj_comp_bim', Category.assoc, ← Category.assoc (BimCat.adj (BimCat.cutι _ _ _ _ _)), hc,
    unitLeft_natural, ← Category.assoc, hv', Category.id_comp]

/-- Carrying then cutting along an isometry `v` is an isometry. -/
theorem carryCut_iso (hv : v ≫ BimCat.adj v = 𝟙 _) :
    σ.carryCut O hV hp i pD pA pW pWv pN hi hcpi v ≫ BimCat.adj (σ.carryCut O hV hp i pD pA pW pWv pN hi hcpi v) =
      𝟙 _ :=
  σ.cutCarry_iso O hV hp i pW v hv

/-- The range of carrying then cutting along a coisometry `v` is the central cut. -/
theorem carryCut_range (hv' : BimCat.adj v ≫ v = 𝟙 _) :
    BimCat.adj (σ.carryCut O hV hp i pD pA pW pWv pN hi hcpi v) ≫ σ.carryCut O hV hp i pD pA pW pWv pN hi hcpi v =
      unitLeft (BimCat.centralUnit (σ.pos O hV i) (σ.pos_central O hV i)) Y :=
  σ.cutCarry_range O hV hp i pW v hv'

/-- **The realization of the probe of the side is an isometry** (Section 15). -/
theorem sideRealize_iso (hv : v ≫ BimCat.adj v = 𝟙 _) :
    σ.sideRealize O hV hp i pD pA pW pWv pN hi hcpi v ≫
      BimCat.adj (σ.sideRealize O hV hp i pD pA pW pWv pN hi hcpi v) = 𝟙 _ :=
  (Sp).realize_iso _ _ _ (σ.hostZeta_iso O hV hp pD pA) (σ.unitB_iso O hV hp pA)
    (σ.carryCut_iso O hV hp i pD pA pW pWv pN hi hcpi v hv)

/-- **The realized unit of the probe of the side** (Section 15): `|q|^(-1/2)` times the nested cup carried into `Y`. -/
theorem sideRealize_unit :
    (Sp).probe.unitP ≫ σ.sideRealize O hV hp i pD pA pW pWv pN hi hcpi v =
      hadamardClassScale (Fin q) • (Sp).nestedCup (σ.carryCut O hV hp i pD pA pW pWv pN hi hcpi v) := by
  refine (Sp).realize_unit _ _ _ ?_
  have h := σ.hostZeta_unit O hV hp i pD pA pW pWv hi
  have ht : (σ.shoreHost O hV hp i pD pA pW pWv hi).cA.unit ⊗ₘ σ.unitB O hV hp pA =
      hadamardClassScale (Fin q) • ((σ.shoreHost O hV hp i pD pA pW pWv hi).cA.unit ⊗ₘ σ.unitAR O hV hp pA) :=
    Chains.tensorHom_smul_comm _ _ _
  exact (congrArg (fun x => (λ_ (𝟙_ (BimCat (cornerRefFrobenius hV)))).inv ≫ x ≫ σ.hostZeta O hV hp pD pA) ht).trans
    ((congrArg ((λ_ (𝟙_ (BimCat (cornerRefFrobenius hV)))).inv ≫ ·) (Linear.smul_comp _ _ _ _ _ _)).trans
      ((Linear.comp_smul _ _ _ _ _ _).trans (congrArg (hadamardClassScale (Fin q) • ·) h)))

/-- **The nested cup of the side carried into `Y` is a multiple of the nested cup of the cut cups of `Y`**
(Section 15): the cup of `Yᵛ Y` and the coevaluation of `Y Yᵛ`, each cut by the position on its letter `Y`. -/
theorem side_nestedCup (hv : v ≫ BimCat.adj v = 𝟙 _) (hv' : BimCat.adj v ≫ v = 𝟙 _) :
    (Sp).nestedCup (σ.carryCut O hV hp i pD pA pW pWv pN hi hcpi v) =
      ((star (chartUnitScale (Fin q) σ.S))⁻¹ * chartUnitScale (Fin q) σ.S) •
        Detectors.nestCup
          (BimCat.adj Y.dualEv ≫ (BimCat.dualObj Y ◁ unitLeft (BimCat.centralUnit (σ.pos O hV i)
            (σ.pos_central O hV i)) Y))
          (Y.dualCoev ≫ (unitLeft (BimCat.centralUnit (σ.pos O hV i) (σ.pos_central O hV i)) Y ▷ BimCat.dualObj Y)) :=
  (Sp).nestedCup_eq _ (σ.carryCut_iso O hV hp i pD pA pW pWv pN hi hcpi v hv)
    (σ.carryCut_range O hV hp i pD pA pW pWv pN hi hcpi v hv')

include hi in
/-- **The Gram of the nested cup of the cut cups of `Y`** (Lemma 15.16; a positive scalar squared norm on `K` by the
constant multiplicity): `q |S|`, from the left trace `q τ` of the wire and the rank fraction `|S|` of the
position on it. -/
theorem side_gram (hv : v ≫ BimCat.adj v = 𝟙 _) (hv' : BimCat.adj v ≫ v = 𝟙 _) :
    Detectors.nestCup
        (BimCat.adj Y.dualEv ≫ (BimCat.dualObj Y ◁ unitLeft (BimCat.centralUnit (σ.pos O hV i)
          (σ.pos_central O hV i)) Y))
        (Y.dualCoev ≫ (unitLeft (BimCat.centralUnit (σ.pos O hV i) (σ.pos_central O hV i)) Y ▷ BimCat.dualObj Y)) ≫
      BimCat.adj (Detectors.nestCup
        (BimCat.adj Y.dualEv ≫ (BimCat.dualObj Y ◁ unitLeft (BimCat.centralUnit (σ.pos O hV i)
          (σ.pos_central O hV i)) Y))
        (Y.dualCoev ≫ (unitLeft (BimCat.centralUnit (σ.pos O hV i) (σ.pos_central O hV i)) Y ▷
          BimCat.dualObj Y))) = ((q : ℂ) * (σ.S.card : ℂ)) • 𝟙 _ := by
  have hW : ∀ x, ((carrierData O.res σ.W hV hp pW).letter.bim.left x).trace =
      (q : ℂ) * (cornerRefFrobenius hV).τ x := fun x =>
    ((carrierData O.res σ.W hV hp pW).trace_letter_left x).trans
      (congrArg (· * _) (congrArg Nat.cast (Fintype.card_fin q)))
  have hMl := BimCat.cut_coev_gram (σ.pos O hV i) (σ.pos_central O hV i) (carrierData O.res σ.W hV hp pW).letter
    (σ.pos_idem O hV i) (σ.pos_star O hV i) hW
  have hMr := (BimCat.cutObj (σ.pos O hV i) (σ.pos_central O hV i) (carrierData O.res σ.W hV hp pW).letter
    (σ.pos_idem O hV i) (σ.pos_star O hV i)).dualEv_gram (a := (σ.S.card : ℂ)) (fun k => by
      rw [BimCat.trace_cutObj_right]
      exact σ.shore_trace O hV hp i pW hi k)
  exact BimCat.cutNestCup_gram (σ.pos_central O hV i) (σ.pos_idem O hV i) (σ.pos_star O hV i)
    (BimCat.cutι (σ.pos O hV i) (σ.pos_central O hV i) (carrierData O.res σ.W hV hp pW).letter (σ.pos_idem O hV i)
      (σ.pos_star O hV i) ≫ v) (σ.cutCarry_iso O hV hp i pW v hv) (σ.cutCarry_range O hV hp i pW v hv') hMl hMr

/-- **The realized unit of the probe of the side is a nonzero multiple of the nested cup of the wire cut by the
position** (Section 15), with the cup `ev_Y^*` and the adjoint cap `coev_Y` of the wire. -/
theorem side_unit (hv : v ≫ BimCat.adj v = 𝟙 _) (hv' : BimCat.adj v ≫ v = 𝟙 _) :
    (Sp).probe.unitP ≫ σ.sideRealize O hV hp i pD pA pW pWv pN hi hcpi v =
      (hadamardClassScale (Fin q) * ((star (chartUnitScale (Fin q) σ.S))⁻¹ * chartUnitScale (Fin q) σ.S)) •
        Detectors.nestCup
          (BimCat.adj Y.dualEv ≫ (BimCat.dualObj Y ◁ unitLeft (BimCat.centralUnit (σ.pos O hV i)
            (σ.pos_central O hV i)) Y))
          (BimCat.adj (BimCat.adj Y.dualCoev) ≫ (unitLeft (BimCat.centralUnit (σ.pos O hV i) (σ.pos_central O hV i)) Y ▷
            BimCat.dualObj Y)) := by
  rw [σ.sideRealize_unit O hV hp i pD pA pW pWv pN hi hcpi v,
    σ.side_nestedCup O hV hp i pD pA pW pWv pN hi hcpi v hv hv', smul_smul, BimCat.adj_adj_host]

/-- The side unit scale is nonzero. -/
theorem side_unit_ne : hadamardClassScale (Fin q) * ((star (chartUnitScale (Fin q) σ.S))⁻¹ *
    chartUnitScale (Fin q) σ.S) ≠ 0 :=
  mul_ne_zero σ.qScale_ne (mul_ne_zero (inv_ne_zero (star_ne_zero.2 σ.scale_ne)) σ.scale_ne)

include hi in
/-- The Gram of the nested cup of the wire cut by the position, with the adjoint cap `coev_Y`. -/
theorem side_gram' (hv : v ≫ BimCat.adj v = 𝟙 _) (hv' : BimCat.adj v ≫ v = 𝟙 _) :
    Detectors.nestCup
        (BimCat.adj Y.dualEv ≫ (BimCat.dualObj Y ◁ unitLeft (BimCat.centralUnit (σ.pos O hV i)
          (σ.pos_central O hV i)) Y))
        (BimCat.adj (BimCat.adj Y.dualCoev) ≫ (unitLeft (BimCat.centralUnit (σ.pos O hV i) (σ.pos_central O hV i)) Y ▷
          BimCat.dualObj Y)) ≫
      BimCat.adj (Detectors.nestCup
        (BimCat.adj Y.dualEv ≫ (BimCat.dualObj Y ◁ unitLeft (BimCat.centralUnit (σ.pos O hV i)
          (σ.pos_central O hV i)) Y))
        (BimCat.adj (BimCat.adj Y.dualCoev) ≫ (unitLeft (BimCat.centralUnit (σ.pos O hV i) (σ.pos_central O hV i)) Y ▷
          BimCat.dualObj Y))) = ((q : ℂ) * (σ.S.card : ℂ)) • 𝟙 _ := by
  rw [BimCat.adj_adj_host]
  exact σ.side_gram O hV hp i pW hi v hv hv'

end Realize

end SymPlGH.Evaluation.Odd.ShoreSide

namespace SymPlGH.Evaluation.Odd.Chains.ChainData

open CategoryTheory MonoidalCategory SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Detectors

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C} {act : ActualClass d} (D : ChainData d act)

/-- The pair words are actual. -/
theorem pairWords_actual : D.pairWords ∈ act.actual := by
  have hr : (ρ_ D.W).inv ∈ act.actual := by
    have := act.adjoint_mem (act.rightUnitor_mem D.W)
    rwa [d.adjoint_rightUnitor] at this
  unfold pairWords
  refine act.comp_mem ?_ (D.appendIso_inv_actual [true, false] [true, false])
  rw [MonoidalCategory.tensorHom_def]
  exact act.comp_mem (act.whiskerRight_mem _ (act.whiskerLeft_mem _ hr))
    (act.whiskerLeft_mem _ (act.whiskerLeft_mem _ hr))

omit D in
/-- An isometry followed by the inverse of an isomorphism whose inverse is its adjoint is an isometry. -/
private theorem comp_inv_iso {X Y Z : C} (f : X ⟶ Y) (e : Z ≅ Y) (hf : f ≫ d.adjoint f = 𝟙 X)
    (he : d.adjoint e.inv = e.hom) : (f ≫ e.inv) ≫ d.adjoint (f ≫ e.inv) = 𝟙 X := by
  rw [d.adjoint_comp, he, Category.assoc, Iso.inv_hom_id_assoc, hf]

/-- The pair words map is an isometry. -/
theorem pairWords_iso : D.pairWords ≫ d.adjoint D.pairWords = 𝟙 _ := by
  have hA : ((D.Wd ◁ (ρ_ D.W).inv) ⊗ₘ (D.Wd ◁ (ρ_ D.W).inv)) ≫
      d.adjoint ((D.Wd ◁ (ρ_ D.W).inv) ⊗ₘ (D.Wd ◁ (ρ_ D.W).inv)) = 𝟙 _ := by
    rw [ReadWords.adjoint_tensorHom', tensorHom_comp_tensorHom, d.adjoint_whiskerLeft,
      ← MonoidalCategory.whiskerLeft_comp, adjoint_rightUnitor_inv_of, Iso.inv_hom_id, MonoidalCategory.whiskerLeft_id,
      id_tensorHom_id]
  exact comp_inv_iso _ (D.appendIso [true, false] [true, false]) hA (D.appendIso_adjoint_inv _ _)

/-- **A realization of a probe from an isometry into `(Wᵛ W)(Wᵛ W)`** (Section 15): an actual isometry carrying the
unit of the probe to a nonzero multiple of the nested cup of the cup of `Wᵛ W` and the adjoint cap of `W Wᵛ`, each
cut by `pos` on its letter `W`, whose Gram is a nonzero scalar, read in the word `Wᵛ W Wᵛ W`. -/
def UnitRealization.ofPair (s : D.ProbeSide) (r : s.probe.obj ⟶ (D.Wd ⊗ D.W) ⊗ (D.Wd ⊗ D.W))
    (hr : r ∈ act.actual) (hri : r ≫ d.adjoint r = 𝟙 _) (pos : 𝟙_ C ⟶ 𝟙_ C) (κ : ℂ) (hκ : κ ≠ 0)
    (hu : s.probe.unit ≫ r =
      κ • nestCup (D.cup ≫ (D.Wd ◁ unitLeft pos D.W)) (d.adjoint D.cap ≫ (unitLeft pos D.W ▷ D.Wd)))
    (n : ℂ) (hn : n ≠ 0)
    (hg : nestCup (D.cup ≫ (D.Wd ◁ unitLeft pos D.W)) (d.adjoint D.cap ≫ (unitLeft pos D.W ▷ D.Wd)) ≫
      d.adjoint (nestCup (D.cup ≫ (D.Wd ◁ unitLeft pos D.W)) (d.adjoint D.cap ≫ (unitLeft pos D.W ▷ D.Wd))) =
        n • 𝟙 _) :
    D.UnitRealization s where
  incl := r ≫ D.pairWords
  incl_actual := act.comp_mem hr D.pairWords_actual
  incl_iso := by rw [d.adjoint_comp, Category.assoc, reassoc_of% D.pairWords_iso, hri]
  pos := pos
  κ := κ
  κ_ne := hκ
  unit_eq := by
    rw [← Category.assoc, hu, Linear.smul_comp]
    rfl
  n := n
  n_ne := hn
  norm_eq := by
    change (nestCup (D.cup ≫ (D.Wd ◁ unitLeft pos D.W)) (d.adjoint D.cap ≫ (unitLeft pos D.W ▷ D.Wd)) ≫
      D.pairWords) ≫ d.adjoint (nestCup (D.cup ≫ (D.Wd ◁ unitLeft pos D.W))
        (d.adjoint D.cap ≫ (unitLeft pos D.W ▷ D.Wd)) ≫ D.pairWords) = _
    rw [d.adjoint_comp, Category.assoc, reassoc_of% D.pairWords_iso, hg]

section Inl

open ReadWords

variable {L Ξ : Type} {B : L → C} {B' : Ξ → C} {act₁ : ActualClass (dagger B d)} {D₁ : ChainData (dagger B d) act₁}
  (act' : ActualClass (dagger (Sum.elim B B') d))
  (hact : ∀ {u w : ReadWords.Words B} (f : u ⟶ w), f ∈ act₁.actual → inlHom (B' := B') f ∈ act'.actual)
  (finite' : ActualFiniteRays act')

omit D in
/-- The left unit insertion commutes with the inclusion of words. -/
theorem inlHom_unitLeft (z : 𝟙_ (ReadWords.Words B) ⟶ 𝟙_ (ReadWords.Words B)) (X : ReadWords.Words B) :
    inlHom (B' := B') (unitLeft z X) = unitLeft (inlHom (B' := B') z) (inlWord X) := by
  unfold unitLeft
  rw [inlHom_comp, inlHom_comp, inlHom_leftUnitor_inv, inlHom_whiskerRight, inlHom_leftUnitor_hom]
  rfl

omit D in
/-- **The nested cup of the wires of a chain datum on the words with more letters** is the image of the nested
cup. -/
theorem inlHom_cutNest (pos : 𝟙_ (ReadWords.Words B) ⟶ 𝟙_ (ReadWords.Words B)) :
    inlHom (B' := B') (nestCup (D₁.cup ≫ (D₁.Wd ◁ unitLeft pos D₁.W))
        ((dagger B d).adjoint D₁.cap ≫ (unitLeft pos D₁.W ▷ D₁.Wd))) =
      nestCup ((D₁.inl act' hact finite').cup ≫
          ((D₁.inl act' hact finite').Wd ◁ unitLeft (inlHom (B' := B') pos) (D₁.inl act' hact finite').W))
        ((dagger (Sum.elim B B') d).adjoint (D₁.inl act' hact finite').cap ≫
          (unitLeft (inlHom (B' := B') pos) (D₁.inl act' hact finite').W ▷ (D₁.inl act' hact finite').Wd)) := by
  rw [inlHom_nestCup, inlHom_comp, inlHom_comp, inlHom_whiskerLeft, inlHom_whiskerRight, inlHom_unitLeft,
    inlHom_adjoint]
  rfl

omit D in
/-- **A realization of a probe from an isometry into `(Wᵛ W)(Wᵛ W)`, on the words with more letters** (Section 15 and
Lemma 15.16): the data of `UnitRealization.ofPair` read on the words with more letters. -/
def UnitRealization.ofPairInl (s : D₁.ProbeSide) (r : s.probe.obj ⟶ (D₁.Wd ⊗ D₁.W) ⊗ (D₁.Wd ⊗ D₁.W))
    (hr : r ∈ act₁.actual) (hri : r ≫ (dagger B d).adjoint r = 𝟙 _)
    (pos : 𝟙_ (ReadWords.Words B) ⟶ 𝟙_ (ReadWords.Words B)) (κ : ℂ)
    (hκ : κ ≠ 0)
    (hu : s.probe.unit ≫ r =
      κ • nestCup (D₁.cup ≫ (D₁.Wd ◁ unitLeft pos D₁.W)) ((dagger B d).adjoint D₁.cap ≫ (unitLeft pos D₁.W ▷ D₁.Wd)))
    (n : ℂ) (hn : n ≠ 0)
    (hg : nestCup (D₁.cup ≫ (D₁.Wd ◁ unitLeft pos D₁.W)) ((dagger B d).adjoint D₁.cap ≫ (unitLeft pos D₁.W ▷ D₁.Wd)) ≫
      (dagger B d).adjoint (nestCup (D₁.cup ≫ (D₁.Wd ◁ unitLeft pos D₁.W))
        ((dagger B d).adjoint D₁.cap ≫ (unitLeft pos D₁.W ▷ D₁.Wd))) = n • 𝟙 _) :
    (D₁.inl act' hact finite').UnitRealization (s.inl act' hact finite') :=
  UnitRealization.ofPair _ _ (inlHom (B' := B') r) (hact _ hr)
    (by
      have h := congrArg (inlHom (B' := B')) hri
      simp only [inlHom_comp, inlHom_adjoint, inlHom_id] at h
      exact h)
    (inlHom (B' := B') pos) κ hκ
    (by
      have h := congrArg (inlHom (B' := B')) hu
      rw [inlHom_comp, show inlHom (B' := B') (κ • _) = κ • inlHom (B' := B') _ from (inlHomₗ _ _).map_smul _ _,
        inlHom_cutNest act' hact finite'] at h
      exact h)
    n hn
    (by
      have h := congrArg (inlHom (B' := B')) hg
      rw [inlHom_comp, inlHom_adjoint, inlHom_cutNest act' hact finite',
        show inlHom (B' := B') (n • _) = n • inlHom (B' := B') _ from (inlHomₗ _ _).map_smul _ _, inlHom_id] at h
      exact h)

end Inl

end SymPlGH.Evaluation.Odd.Chains.ChainData

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed
open scoped Kronecker

section SideActual

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀}
  {period : ℕ} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {charts : DoubleHadamardCharts D.presentation pair.rightSupport pair.leftSupport}
  {M : pair.ShoreMatrices C finite charts} {σ : M.Side}
  {O : OuterOpening (outerCodeFamily _ _ M.hL M.hR)} {r : ℕ} {V : Matrix (Fin O.k) (Fin r) ℂ}
  {hV : CornerData O.res.refAlg V} {hp : V * Vᴴ ∈ O.res.refAlg} {i : Fin (O.n + 2)}
  {pD : CPass O.res V σ.D} {pA : CPass O.res V σ.A} {pW : CPass O.res V σ.W}
  {pWv : CPass O.res V σ.Wv} {pN : CPass O.res V σ.N}
  {L₀ : Type} {read₀ : L₀ → BimCat (cornerRefFrobenius hV)}
  {act₀ : ActualClass (ReadWords.dagger read₀ (BimCat.bimMonoidalDagger (F := cornerRefFrobenius hV)))}
  {hi : O.sort i = σ.s} (G : ShoreSideInputs σ O hV hp i pD pA pW pWv pN act₀ hi)

/-- **The realization of the probe of a side is a supported actual map** (Lemma 15.16, by an actual isometric
inclusion): from the range-actuality of the identification `v` of the wire of the side with `Y`, of the conjugate
of the carried cut wire, and of the unit of `F(A)`, for an actual class closed under `q^(-1/2)`. -/
theorem ShoreSideInputs.sideRealize_actual (hcpi : σ.HcPi O hV hp i pD pA pW pWv pN hi)
    {Y : BimCat (cornerRefFrobenius hV)} (v : (carrierData O.res σ.W hV hp pW).letter ⟶ Y)
    {rY : ReadWords.RangeLetterData act₀ Y} {rYd : ReadWords.RangeLetterData act₀ (BimCat.dualObj Y)}
    (rv : RangeActual act₀ G.rW rY v)
    (rcj : RangeActual act₀ G.rangeMd rYd (BimCat.conjHom (σ.carryCut O hV hp i pD pA pW pWv pN hi hcpi v)))
    (ruA : RangeActual act₀ (rangeUnit act₀) G.rA (σ.unitAR O hV hp pA))
    (hsc : ScalarClosed act₀ (hadamardClassScale (Fin q))) :
    RangeActual act₀ G.rangeP (rangeTensor act₀ (rangeTensor act₀ rYd rY) (rangeTensor act₀ rYd rY))
      (σ.sideRealize O hV hp i pD pA pW pWv pN hi hcpi v) := by
  have hact : RangeActual act₀ G.rangeD (rangeTensor act₀ G.rangeM G.rangeMd)
      ((σ.shorePkgs O hV hp i pD pA pW pWv pN hi hcpi).actChart (σ.hostZeta O hV hp pD pA)
        (σ.unitB O hV hp pA)) :=
    G.j_d.comp ((RangeActual.rightUnitor_inv G.rD).comp (((ruA.smul hsc).whiskerLeft G.rD).comp
      (G.host_hom.comp G.hostMap.adjoint)))
  have hj : RangeActual act₀ G.rangeM rY (σ.carryCut O hV hp i pD pA pW pWv pN hi hcpi v) := G.jM.comp rv
  exact G.probeι.comp (((hact.whiskerRight G.rangeM).whiskerLeft G.rangeMd).comp
    (((RangeActual.assoc_hom G.rangeM G.rangeMd G.rangeM).whiskerLeft G.rangeMd).comp
      ((RangeActual.assoc_inv G.rangeMd G.rangeM (rangeTensor act₀ G.rangeMd G.rangeM)).comp
        ((rcj.tensor hj).tensor (rcj.tensor hj)))))

end SideActual

/-- The identity of a bimodule is an isometry. -/
theorem adj_id_iso {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] {F : RefFrobenius K} (X : BimCat F) :
    𝟙 X ≫ BimCat.adj (𝟙 X) = 𝟙 X := by
  rw [Category.id_comp]
  exact (BimCat.bimMonoidalDagger (F := F)).adjoint_id X

/-- The identity of a bimodule is a coisometry. -/
theorem adj_id_coiso {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] {F : RefFrobenius K} (X : BimCat F) :
    BimCat.adj (𝟙 X) ≫ 𝟙 X = 𝟙 X := by
  rw [Category.comp_id]
  exact (BimCat.bimMonoidalDagger (F := F)).adjoint_id X

section JointUnits

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] {M : pair.ShoreMatrices C finite S.charts}
  {hl : (FramedCyclicPresentation.localPalette D period).leftOrder ∣ M.X.palette.leftOrder}
  {hr : (FramedCyclicPresentation.localPalette D period).rightOrder ∣ M.X.palette.rightOrder}
  {xfer : FineToLocal D period M.X hl hr}
  {O : OuterOpening S.outer} {r : ℕ} {V : Matrix (Fin O.k) (Fin r) ℂ}
  {hV : CornerData O.res.refAlg V} {hp : V * Vᴴ ∈ O.res.refAlg}
  {pDL : CPass O.res V M.DL} {pAR : CPass O.res V M.AR} {pL1 : CPass O.res V M.L1}
  {pLv : CPass O.res V M.Lv} {pAL : CPass O.res V M.AL} {pR1 : CPass O.res V M.R1}
  {pRv : CPass O.res V M.Rv} {pDR : CPass O.res V M.DR} {positive : 0 < q}
  {conj : D.presentation.field.K →+* D.presentation.field.K}
  {keep : ∀ a, D.presentation.field.complexEmbedding (conj a) = star (D.presentation.field.complexEmbedding a)}
  {roots : ∀ n ≤ q, ∃ root : D.presentation.field.K,
    D.presentation.field.complexEmbedding root = balancedCopyScale n}
  {act : ActualClass (ReadWords.dagger (jointRead M xfer (mirrorR1 M) (mirrorRv M) (rightFine M xfer) O hV hp pDL pAR
    pL1 pLv pAL pR1 pRv pDR) BimCat.bimMonoidalDagger)}

/-- **A class with the base memberships is closed under `q^(-1/2)`**, the inverse of a root of `q` in the field. -/
theorem JointBase.scalarClosed_qScale
    (hb : JointBase M xfer (mirrorR1 M) (mirrorRv M) (rightFine M xfer) O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive
      conj keep roots act) :
    ScalarClosed act (hadamardClassScale (Fin q)) := fun hg => by
  obtain ⟨t, ht, rt⟩ := exists_root_sqrt roots (n := q) le_rfl positive
  have e : D.presentation.field.complexEmbedding t⁻¹ = hadamardClassScale (Fin q) := by
    rw [map_inv₀, rt]
    unfold hadamardClassScale
    rw [Fintype.card_fin, Complex.ofReal_inv]
  rw [← e]
  exact hb.smul (inv_ne_zero ht) hg

/-- **The unit of `F(A_R)` is actual** over a class with the base memberships: the unit of the neutral algebra of the
mirror shore. -/
theorem JointBase.rangeActual_unitAR
    (hb : JointBase M xfer (mirrorR1 M) (mirrorRv M) (rightFine M xfer) O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive
      conj keep roots act) :
    RangeActual act (rangeUnit _) (rangeBase _ (.letter (Sum.inl ShoreCharged.AR))) (M.leftSide.unitAR O hV hp pAR) :=
  hb.rangeActual_NunitR.congr
    (letterUnit_eq O.res M.AR coordinateCopy_specialDaggerFrobenius hV hp
      (Carrier.hom_copy_of_carrierMagic M.AR M.AR_magic) (hom_onesCol M.AR M.AR_rowUnit) pAR
      (passesCarrier_unitC O.res hV hp))

/-- **The unit of `F(A_L)` is actual** over a class with the base memberships: the unit of the neutral algebra of the
left shore. -/
theorem JointBase.rangeActual_unitAL
    (hb : JointBase M xfer (mirrorR1 M) (mirrorRv M) (rightFine M xfer) O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive
      conj keep roots act) :
    RangeActual act (rangeUnit _) (rangeBase _ (.letter (Sum.inl ShoreCharged.AL))) (M.rightSide.unitAR O hV hp pAL) :=
  hb.rangeActual_Nunit.congr
    (letterUnit_eq O.res M.AL coordinateCopy_specialDaggerFrobenius hV hp
      (Carrier.hom_copy_of_carrierMagic M.AL M.AL_magic) (hom_onesCol M.AL M.AL_rowUnit) pAL
      (passesCarrier_unitC O.res hV hp))

/-- **The identification `u : W' → W` of the wire of the mirror shore with the wire is actual** over a class with the
base memberships: the adjoint of the actual `u^*`. -/
theorem JointBase.rangeActual_srcWire
    (hb : JointBase M xfer (mirrorR1 M) (mirrorRv M) (rightFine M xfer) O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive
      conj keep roots act) :
    RangeActual act (rangeBase _ (.letter (Sum.inl ShoreCharged.R1))) (rangeBase _ (.letter (Sum.inl ShoreCharged.V)))
      (M.srcWire O hV hp pR1 pL1) :=
  hb.rangeActual_srcAdj.adjoint.congr (BimCat.adj_adj_host _)

/-- **The conjugate of the cut wire of the mirror shore carried into the wire is actual** over a class with the base
memberships, at a slot `i` of the left shore and a slot `i'` of the mirror shore, through the duality: the coevaluation
of the wire and the evaluation of the cut wire (`conjHom_mate`). -/
theorem JointBase.rangeActual_conjCarryR
    (hb : JointBase M xfer (mirrorR1 M) (mirrorRv M) (rightFine M xfer) O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive
      conj keep roots act)
    (hw : M.w ∈ (FramedCyclicPresentation.localPalette D period).currentCodeMapBank
      (shores (.empty : Word (Letter (FramedCyclicPresentation.localPalette D period))))
      (shores (leftWord D period 1))
      (currents (.empty : Word (Letter (FramedCyclicPresentation.localPalette D period))))
      (currents (leftWord D period 1)) (SymPlGH.Record.Direct.emptyChart q) (wordPinChart (leftWord D period 1)))
    (i : Fin (O.n + 2)) (hi : O.sort i = true)
    (posi : (InducedCategory.homMk (M.leftSide.posUnit O hV i) :
      @Quiver.Hom (ReadWords.Words (jointRead M xfer (mirrorR1 M) (mirrorRv M) (rightFine M xfer) O hV hp pDL pAR pL1
        pLv pAL pR1 pRv pDR)) _ .empty .empty) ∈ act.actual)
    (i' : Fin (O.n + 2)) (hi' : O.sort i' = false)
    (posi' : (InducedCategory.homMk (M.rightSide.posUnit O hV i') :
      @Quiver.Hom (ReadWords.Words (jointRead M xfer (mirrorR1 M) (mirrorRv M) (rightFine M xfer) O hV hp pDL pAR pL1
        pLv pAL pR1 pRv pDR)) _ .empty .empty) ∈ act.actual) :
    RangeActual act (hb.rightSideInputs hw i' hi' posi').rangeMd (hb.leftSideInputs hw i hi posi).rangeWd
      (BimCat.conjHom (M.rightSide.carryCut O hV hp i' pDR pAL pR1 pRv pAR hi'
        (M.shore_hcpiR O hV hp _ pDR pAL pR1 pRv pAR _) (M.srcWire O hV hp pR1 pL1))) := by
  have hcoev : RangeActual act (rangeUnit _)
      (rangeTensor _ (hb.leftSideInputs hw i hi posi).rW (hb.leftSideInputs hw i hi posi).rangeWd)
      (carrierData O.res M.L1 hV hp pL1).letter.dualCoev :=
    ((hb.leftSideInputs hw i hi posi).wire_cap.adjoint).congr (BimCat.adj_adj_host _)
  have hj : RangeActual act (hb.rightSideInputs hw i' hi' posi').rangeM (hb.leftSideInputs hw i hi posi).rW
      (M.rightSide.carryCut O hV hp i' pDR pAL pR1 pRv pAR hi' (M.shore_hcpiR O hV hp _ pDR pAL pR1 pRv pAR _)
        (M.srcWire O hV hp pR1 pL1)) :=
    (hb.rightSideInputs hw i' hi' posi').jM.comp hb.rangeActual_srcWire
  have hev : RangeActual act
      (rangeTensor _ (hb.rightSideInputs hw i' hi' posi').rangeMd (hb.rightSideInputs hw i' hi' posi').rangeM)
      (rangeUnit _)
      (BimCat.cutObj (M.rightSide.pos O hV i') (M.rightSide.pos_central O hV _)
        (carrierData O.res M.R1 hV hp pR1).letter (M.rightSide.pos_idem O hV _) (M.rightSide.pos_star O hV _)).dualEv :=
    ((hb.rightSideInputs hw i' hi' posi').endEv.smul (hb.rightSideInputs hw i' hi' posi').smul_scale).congr (by
      change chartUnitScale (Fin q) M.rightSide.S • ((chartUnitScale (Fin q) M.rightSide.S)⁻¹ • _) = _
      rw [smul_smul, mul_inv_cancel₀ M.rightSide.scale_ne, one_smul])
  exact ((RangeActual.rightUnitor_inv _).comp ((hcoev.whiskerLeft _).comp ((RangeActual.assoc_inv _ _ _).comp
    ((((hj.adjoint.whiskerLeft _).comp hev).whiskerRight _).comp (RangeActual.leftUnitor_hom _))))).congr
    (BimCat.conjHom_mate _).symm

end JointUnits

section Family

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (M : pair.ShoreMatrices C finite S.charts)
  {hl : (FramedCyclicPresentation.localPalette D period).leftOrder ∣ M.X.palette.leftOrder}
  {hr : (FramedCyclicPresentation.localPalette D period).rightOrder ∣ M.X.palette.rightOrder}
  (xfer : FineToLocal D period M.X hl hr)
  (O : OuterOpening S.outer) {r : ℕ} {V : Matrix (Fin O.k) (Fin r) ℂ}
  (hV : CornerData O.res.refAlg V) (hp : V * Vᴴ ∈ O.res.refAlg)
  (pDL : CPass O.res V M.DL) (pAR : CPass O.res V M.AR) (pL1 : CPass O.res V M.L1)
  (pLv : CPass O.res V M.Lv) (pAL : CPass O.res V M.AL) (pR1 : CPass O.res V M.R1)
  (pRv : CPass O.res V M.Rv) (pDR : CPass O.res V M.DR) (positive : 0 < q)
  (conj : D.presentation.field.K →+* D.presentation.field.K)
  (keep : ∀ a, D.presentation.field.complexEmbedding (conj a) = star (D.presentation.field.complexEmbedding a))
  (roots : ∀ n ≤ q, ∃ root : D.presentation.field.K,
    D.presentation.field.complexEmbedding root = balancedCopyScale n)
  (hw : M.w ∈ (FramedCyclicPresentation.localPalette D period).currentCodeMapBank
      (shores (.empty : Word (Letter (FramedCyclicPresentation.localPalette D period))))
      (shores (leftWord D period 1))
      (currents (.empty : Word (Letter (FramedCyclicPresentation.localPalette D period))))
      (currents (leftWord D period 1)) (SymPlGH.Record.Direct.emptyChart q) (wordPinChart (leftWord D period 1)))

local notation "Fm" => M.pairFam O hV hp pDL pDR pAL pAR pL1 pLv pR1 pRv

local notation "Act" => pairAct M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots C finite

local notation "FAct" => famAct M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw

include roots in
/-- The actual class of the joint opening is closed under `q^(-1/2)`. -/
theorem pairAct_qScale : ScalarClosed (Act) (hadamardClassScale (Fin q)) :=
  (jointBase_jointAct M xfer (mirrorR1 M) (mirrorRv M) (rightFine M xfer) O hV hp pDL pAR pL1 pLv pAL pR1 pRv
    pDR positive conj keep roots).scalarClosed_qScale

/-- The unit of `F(A_R)` is actual: the unit of the neutral algebra of the mirror shore. -/
theorem rangeActual_unitAR :
    RangeActual (Act) (rangeUnit _) (rangeBase _ (.letter (Sum.inl ShoreCharged.AR)))
      (M.leftSide.unitAR O hV hp pAR) :=
  (jointBase_jointAct M xfer (mirrorR1 M) (mirrorRv M) (rightFine M xfer) O hV hp pDL pAR pL1 pLv pAL pR1 pRv
    pDR positive conj keep roots).rangeActual_unitAR

/-- The unit of `F(A_L)` is actual: the unit of the neutral algebra of the left shore. -/
theorem rangeActual_unitAL :
    RangeActual (Act) (rangeUnit _) (rangeBase _ (.letter (Sum.inl ShoreCharged.AL)))
      (M.rightSide.unitAR O hV hp pAL) :=
  (jointBase_jointAct M xfer (mirrorR1 M) (mirrorRv M) (rightFine M xfer) O hV hp pDL pAR pL1 pLv pAL pR1 pRv
    pDR positive conj keep roots).rangeActual_unitAL

/-- The chains of all the shores on the chain datum of the cell `c₀`. -/
abbrev famChains (c₀ : Fin (Fm).hL × Fin (Fm).hR) :=
  (Fm).chains (FAct)
    (famCup_actual M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw c₀.2)
    (famCap_actual M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw c₀.2)
    (famSeed_actual M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw c₀.2)
    (famZL_actual M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw)
    (famZR_actual M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw)
    (fam_shore_actual M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw)
    (famAct_finite M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw) c₀

/-- The product of `q` and the size of the side support is nonzero. -/
theorem card_scale_ne (σ : M.Side) : ((q : ℂ) * (σ.S.card : ℂ)) ≠ 0 := by
  obtain ⟨⟨x, hx⟩⟩ := σ.nonemptyS
  exact mul_ne_zero (Nat.cast_ne_zero.2 σ.q_ne_zero) (Nat.cast_ne_zero.2 (Finset.card_pos.2 ⟨x, hx⟩).ne')

/-- The probe sides of all the shores on the chain datum of the cell `c₀` with the projection letters. -/
abbrev famSides (c₀ : Fin (Fm).hL × Fin (Fm).hR) :=
  Detectors.famExtSides (Fm) (Act)
    (famRangeM M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw)
    (famCup_actual M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw c₀.2)
    (famCap_actual M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw c₀.2)
    (famSeed_actual M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw c₀.2)
    (famZL_actual M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw)
    (famZR_actual M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw)
    (fam_shore_actual M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw)
    (pairAct_finite M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots) c₀

/-- **The realized unit of the left shore at the right position of the slot `j`** (Section 15), on the chain datum of
the cell `c₀` with the projection letters: the realization of its probe in the word `Wᵛ W Wᵛ W`, the unit going to a
nonzero multiple of the nested cup cut by the position `z^R_j`, of Gram `q |S|`. -/
def famLeftReal (c₀ : Fin (Fm).hL × Fin (Fm).hR) (j : Fin (M.outerFamily.slotCount O.sort true)) :
    (famExt M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw c₀).UnitRealization
      (famSides M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw c₀ (.inl j)) :=
  ChainData.UnitRealization.ofPairInl _ (fun f hf => ReadWords.extAct_inl _ _ _ _ _ f hf)
    (ReadWords.extAct_finite _ _ _ _ _
      (pairAct_finite M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots)) _
    (InducedCategory.homMk (M.leftSide.sideRealize O hV hp (M.outerFamily.slotAt O.sort true j) pDL pAR pL1 pLv pAL
      (M.outerFamily.sort_slotAt true j) (M.shore_hcpi O hV hp _ pDL pAR pL1 pLv pAL _) (𝟙 _)))
    (mem_rangeLetterAct_of_transport _
      ((famLeft M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw j).sideRealize_actual
        (M.shore_hcpi O hV hp _ pDL pAR pL1 pLv pAL _) (𝟙 _) (RangeActual.id _)
        ((famLeft M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw j).conjCut.congr
          (by exact congrArg BimCat.conjHom (Category.comp_id _).symm))
        (rangeActual_unitAR M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots)
        (pairAct_qScale M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots)))
    (by
      ext
      exact M.leftSide.sideRealize_iso O hV hp _ pDL pAR pL1 pLv pAL _ _ (𝟙 _) (adj_id_iso _))
    ((Fm).toShores.hmU ((Fm).zR j)) _ M.leftSide.side_unit_ne
    (by
      ext
      exact M.leftSide.side_unit O hV hp _ pDL pAR pL1 pLv pAL _ _ (𝟙 _) (adj_id_iso _)
        (adj_id_coiso _))
    _ (card_scale_ne M M.leftSide)
    (by
      ext
      exact M.leftSide.side_gram' O hV hp _ pL1 (M.outerFamily.sort_slotAt true j) (𝟙 _) (adj_id_iso _)
        (adj_id_coiso _))

/-- The identification `u : W' → W` of the wire of the mirror shore with the wire is actual. -/
theorem rangeActual_srcWire :
    RangeActual (Act) (rangeBase _ (.letter (Sum.inl ShoreCharged.R1))) (rangeBase _ (.letter (Sum.inl ShoreCharged.V)))
      (M.srcWire O hV hp pR1 pL1) :=
  (jointBase_jointAct M xfer (mirrorR1 M) (mirrorRv M) (rightFine M xfer) O hV hp pDL pAR pL1 pLv pAL pR1 pRv
    pDR positive conj keep roots).rangeActual_srcWire

/-- **The conjugate of the cut wire of the mirror shore carried into the wire is actual**, through the duality: the
coevaluation of the wire and the evaluation of the cut wire (`conjHom_mate`). -/
theorem rangeActual_conjCarryR (j₀ : Fin (M.outerFamily.slotCount O.sort true))
    (l : Fin (M.outerFamily.slotCount O.sort false)) :
    RangeActual (Act) (famRight M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw l).rangeMd
      (famLeft M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw j₀).rangeWd
      (BimCat.conjHom (M.rightSide.carryCut O hV hp (M.outerFamily.slotAt O.sort false l) pDR pAL pR1 pRv pAR
        (M.outerFamily.sort_slotAt false l) (M.shore_hcpiR O hV hp _ pDR pAL pR1 pRv pAR _)
        (M.srcWire O hV hp pR1 pL1))) :=
  (jointBase_jointAct M xfer (mirrorR1 M) (mirrorRv M) (rightFine M xfer) O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR
    positive conj keep roots).rangeActual_conjCarryR hw (M.outerFamily.slotAt O.sort true j₀)
    (M.outerFamily.sort_slotAt true j₀)
    (jointAct_posUnit M xfer (mirrorR1 M) (mirrorRv M) (rightFine M xfer) O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR
      positive conj keep roots (M.outerFamily.slotAt O.sort true j₀) (M.outerFamily.sort_slotAt true j₀))
    (M.outerFamily.slotAt O.sort false l) (M.outerFamily.sort_slotAt false l)
    (pairAct_posUnitL M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots
      (M.outerFamily.slotAt O.sort false l) (M.outerFamily.sort_slotAt false l))

/-- **The realized unit of the mirror shore at the left position of the slot `l`** (Section 15), on the chain datum of
the cell `c₀` with the projection letters: the realization of its probe in the word `Wᵛ W Wᵛ W` along the source
identification of its wire with the wire, the unit going to a nonzero multiple of the nested cup cut by the position
`z^L_l`, of Gram `q |T|`. -/
def famRightReal (c₀ : Fin (Fm).hL × Fin (Fm).hR) (l : Fin (M.outerFamily.slotCount O.sort false)) :
    (famExt M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw c₀).UnitRealization
      (famSides M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw c₀ (.inr l)) :=
  ChainData.UnitRealization.ofPairInl _ (fun f hf => ReadWords.extAct_inl _ _ _ _ _ f hf)
    (ReadWords.extAct_finite _ _ _ _ _
      (pairAct_finite M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots)) _
    (InducedCategory.homMk (M.rightSide.sideRealize O hV hp (M.outerFamily.slotAt O.sort false l) pDR pAL pR1 pRv pAR
      (M.outerFamily.sort_slotAt false l) (M.shore_hcpiR O hV hp _ pDR pAL pR1 pRv pAR _)
      (M.srcWire O hV hp pR1 pL1)))
    (mem_rangeLetterAct_of_transport _
      ((famRight M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw l).sideRealize_actual
        (M.shore_hcpiR O hV hp _ pDR pAL pR1 pRv pAR _) (M.srcWire O hV hp pR1 pL1)
        (rangeActual_srcWire M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots)
        (rangeActual_conjCarryR M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw c₀.2 l)
        (rangeActual_unitAL M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots)
        (pairAct_qScale M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots)))
    (by
      ext
      exact M.rightSide.sideRealize_iso O hV hp _ pDR pAL pR1 pRv pAR _ _ (M.srcWire O hV hp pR1 pL1)
        (M.srcWire_iso O hV hp pR1 pL1))
    ((Fm).toShores.hmU ((Fm).zL l)) _ M.rightSide.side_unit_ne
    (by
      ext
      exact M.rightSide.side_unit O hV hp _ pDR pAL pR1 pRv pAR _ _ (M.srcWire O hV hp pR1 pL1)
        (M.srcWire_iso O hV hp pR1 pL1) (M.srcWire_coiso O hV hp pR1 pL1))
    _ (card_scale_ne M M.rightSide)
    (by
      ext
      exact M.rightSide.side_gram' O hV hp _ pR1 (M.outerFamily.sort_slotAt false l) (M.srcWire O hV hp pR1 pL1)
        (M.srcWire_iso O hV hp pR1 pL1) (M.srcWire_coiso O hV hp pR1 pL1))

/-- **The realized units of the probes of all the shores** (Section 15), on the chain datum of the cell `c₀` with the
projection letters. -/
def famUnitReal (c₀ : Fin (Fm).hL × Fin (Fm).hR) : ∀ k,
    (famExt M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw c₀).UnitRealization
      (famSides M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw c₀ k)
  | .inl j => famLeftReal M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw c₀ j
  | .inr l => famRightReal M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw c₀ l

/-- The cut of every realized unit is a position: `z^R_j` at the left shore `j`, `z^L_l` at the mirror shore `l`. -/
theorem famUnitReal_atPosition (c₀ : Fin (Fm).hL × Fin (Fm).hR) :
    ∀ k, (famUnitReal M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw c₀ k).AtPosition
  | .inl j => Or.inr ⟨j, rfl⟩
  | .inr l => Or.inl ⟨l, rfl⟩

/-- **The realized units of the probes of all the shores are passed literally by the word passages of all the probes**
(Lemma 15.16: every full chain passes this unit literally, by the genuine mates and the positions; the hypothesis `hut`
of the lift detectors). -/
theorem famHut (c₀ : Fin (Fm).hL × Fin (Fm).hR) (a b : Fin (Fm).hR ⊕ Fin (Fm).hL) :
    ((famExt M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw c₀).probeWordPassage
        (famSides M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw c₀ a)
        (famUnitReal M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw c₀ b).toReal.word
      ).Transparent
      ((famSides M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw c₀ b).probe.unit ≫
        (famUnitReal M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw c₀ b).toReal.incl) :=
  ChainData.UnitRealization.hut_of_atPosition
    (famUnitReal M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw c₀)
    (famUnitReal_atPosition M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw c₀) a b

end Family

end SymPlGH.Evaluation.Odd.Record
