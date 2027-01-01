module

public import SymPlGH.Evaluation.Odd.Chains.ChainR

/-!
# The chain is a unitary passage natural for the structure of the probe (Lemma 15.16)

See Lemma 15.16 and its proof: `R` is well defined on the `A`-balanced product and unitary, as a composite of
unitaries on balanced ranges, and natural for the product, coproduct, unit and counit of `P`, since `b` and `χ`
are.

For `CS : ChainSquares G Rd`, with `p` commuting with `P`, `M = pM`, and the inputs of the
unitarity of `b`:
* `ChainSquares.balancedData`: `b` on `N` and the corner passage on `M`, twisted by `b`, form a
  passage through the balanced product (`BalancedPassageData`);
* `ChainSquares.chain_unitary`, `chain_mul`, `chain_unit`: the chain `R = CS.chain` is unitary and
  natural for the product and the unit of `P`;
* `ChainSquares.chain_mate_cup`: its genuine mate passes the cup of `(W, Wᵛ)`.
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

namespace EndAlgebra

namespace FrobeniusProbe

variable {A : EndAlgebra d} {hl : A.Laws} {hs : A.Snake} {X : A.FrobeniusProbe hl hs}
  {G : X.SeedData} {Rd : X.RightActionData}

namespace RightActionData

variable (Rd)

/-- **`b` is natural for the coproduct of `N`** (from its unitarity and the product square). -/
theorem b_comulN (hu : Rd.b ≫ d.adjoint Rd.b = 𝟙 _ ∧ d.adjoint Rd.b ≫ Rd.b = 𝟙 _) :
    Rd.b ≫ (d.adjoint Rd.N.mul ▷ X.P) =
      (X.P ◁ d.adjoint Rd.N.mul) ≫ pass2 Rd.b Rd.b := by
  have m : (X.P ◁ Rd.N.mul) ≫ Rd.b = pass2 Rd.b Rd.b ≫ (Rd.N.mul ▷ X.P) := by
    rw [Rd.b_mulN]; unfold pass2; simp only [Category.assoc]
  have ma := congrArg d.adjoint m
  simp only [d.adjoint_comp, d.adjoint_whiskerLeft, d.adjoint_whiskerRight] at ma
  have T := pass2_unitary (d := d) hu hu
  calc Rd.b ≫ (d.adjoint Rd.N.mul ▷ X.P)
      = Rd.b ≫ (d.adjoint Rd.N.mul ▷ X.P) ≫ d.adjoint (pass2 Rd.b Rd.b) ≫ pass2 Rd.b Rd.b := by
        rw [T.2, Category.comp_id]
    _ = Rd.b ≫ (d.adjoint Rd.b ≫ (X.P ◁ d.adjoint Rd.N.mul)) ≫ pass2 Rd.b Rd.b := by
        rw [ma]; simp only [Category.assoc]
    _ = _ := by rw [← Category.assoc, ← Category.assoc, hu.1, Category.id_comp]

end RightActionData

namespace ChainSquares

variable {Wi : WireData d} (CS : ChainSquares G Rd Wi)

/-- **The chain** `R : P W ⟶ W P`. -/
abbrev chain : X.P ⊗ Wi.W ⟶ Wi.W ⊗ X.P := chainMap G Rd CS.ι

/-- **The data of the passage through `Np ⊗_A M`** (Proof Step 7). -/
def balancedData (pP : UnitCommutes G.p X.P)
    (hu : Rd.b ≫ d.adjoint Rd.b = 𝟙 _ ∧ d.adjoint Rd.b ≫ Rd.b = 𝟙 _) : BalancedPassageData d where
  A := Rd.N
  P := X.P
  X := Rd.N.obj
  Y := A.M
  ra := cornerMul G Rd
  la := CS.Γ
  βX := Rd.b
  βY := G.cornerPass
  t := Rd.b
  hX := b_cornerMul pP
  hY := CS.hΓ
  t_unit := Rd.b_unitN
  t_comul := by rw [Rd.b_comulN hu]; rfl

/-- The chain passage commutes with the range projection of the cut wire. -/
theorem comm (pP : UnitCommutes G.p X.P)
    (hu : Rd.b ≫ d.adjoint Rd.b = 𝟙 _ ∧ d.adjoint Rd.b ≫ Rd.b = 𝟙 _) :
    (X.P ◁ (d.adjoint CS.ι ≫ CS.ι)) ≫ chainPass G Rd =
      chainPass G Rd ≫ ((d.adjoint CS.ι ≫ CS.ι) ▷ X.P) := by
  have c : (X.P ◁ balN G Rd CS.Γ) ≫ chainPass G Rd = chainPass G Rd ≫ (balN G Rd CS.Γ ▷ X.P) :=
    (CS.balancedData pP hu).balancedPass_comm
  rw [CS.ι_range, MonoidalLinear.whiskerLeft_smul, MonoidalLinear.smul_whiskerRight,
    Linear.smul_comp, Linear.comp_smul, c]

/-- **The chain is unitary** (Lemma 15.16). -/
theorem chain_unitary (pP : UnitCommutes G.p X.P) (M_supp : unitLeft G.p A.M = 𝟙 A.M)
    (hu : Rd.b ≫ d.adjoint Rd.b = 𝟙 _ ∧ d.adjoint Rd.b ≫ Rd.b = 𝟙 _) :
    CS.chain ≫ d.adjoint CS.chain = 𝟙 _ ∧ d.adjoint CS.chain ≫ CS.chain = 𝟙 _ :=
  restrictSplit_unitary CS.ι (chainPass G Rd) CS.ι_iso (CS.comm pP hu)
    (pass2_unitary hu (G.cornerPass_unitary pP M_supp))

/-- For a normalized evaluation, the comparison `b` is compatible with multiplication. -/
theorem b_passMul (he : A.EvNorm) : PassMul (A := X.toFrobeniusP' he) Rd.b := by
  have m := Rd.b_mulP he
  unfold RightMorita.tensTwist at m
  change (X.mulP ▷ Rd.N.obj) ≫ Rd.b = (α_ X.P X.P Rd.N.obj).hom ≫ (X.P ◁ Rd.b) ≫
    (α_ X.P Rd.N.obj X.P).inv ≫ (Rd.b ▷ X.P) ≫ (α_ Rd.N.obj X.P X.P).hom ≫ (Rd.N.obj ◁ X.mulP)
  rw [m]; simp only [Category.assoc]

/-- For a normalized evaluation, the comparison `b` is compatible with the unit. -/
theorem b_passUnit (he : A.EvNorm) : PassUnit (A := X.toFrobeniusP' he) Rd.b := by
  have m := Rd.b_unitP he
  unfold RightMorita.unitTwist at m
  change (λ_ Rd.N.obj).inv ≫ (X.unitP ▷ Rd.N.obj) ≫ Rd.b = (ρ_ Rd.N.obj).inv ≫ (Rd.N.obj ◁ X.unitP)
  rw [m]; simp

/-- **The chain is natural for the product of `P`** (Lemma 15.16). -/
theorem chain_mul (he : A.EvNorm) (pP : UnitCommutes G.p X.P)
    (hu : Rd.b ≫ d.adjoint Rd.b = 𝟙 _ ∧ d.adjoint Rd.b ≫ Rd.b = 𝟙 _) :
    PassMul (A := X.toFrobeniusP' he) CS.chain :=
  restrictSplit_mul (A := X.toFrobeniusP' he) CS.ι (chainPass G Rd) CS.ι_iso (CS.comm pP hu)
    (pass2_mul (b_passMul (Rd := Rd) he) (G.cornerPass_mul he pP))

/-- **The chain passes the unit of `P`** (Lemma 15.16). -/
theorem chain_unit (he : A.EvNorm) :
    PassUnit (A := X.toFrobeniusP' he) CS.chain :=
  restrictSplit_unit (A := X.toFrobeniusP' he) CS.ι (chainPass G Rd) CS.ι_iso
    (pass2_unit (b_passUnit (Rd := Rd) he) (G.cornerPass_unit he))

/-- **The genuine mate of the chain passes the cup** (Lemma 15.16, `CupPasses`). -/
theorem chain_mate_cup (pP : UnitCommutes G.p X.P) (M_supp : unitLeft G.p A.M = 𝟙 A.M)
    (hu : Rd.b ≫ d.adjoint Rd.b = 𝟙 _ ∧ d.adjoint Rd.b ≫ Rd.b = 𝟙 _) :
    (ρ_ X.P).inv ≫ (X.P ◁ Wi.cup) ≫ (α_ X.P Wi.Wd Wi.W).inv ≫
      (wireMate (d := d) Wi.cup Wi.cap CS.chain ▷ Wi.W) ≫ (α_ Wi.Wd X.P Wi.W).hom ≫
      (Wi.Wd ◁ CS.chain) ≫ (α_ Wi.Wd Wi.W X.P).inv = (λ_ X.P).inv ≫ (Wi.cup ▷ X.P) :=
  wireMate_cup Wi.cup Wi.cap Wi.snake_W CS.chain (CS.chain_unitary pP M_supp hu).2

/-- The corner passage reads the right action of `N` through the twist `b` (Lemma 15.16). -/
theorem cornerPass_rAct : (X.P ◁ Rd.r) ≫ G.cornerPass = (α_ X.P A.M Rd.N.obj).inv ≫
    (G.cornerPass ▷ Rd.N.obj) ≫ (α_ A.M X.P Rd.N.obj).hom ≫ Rd.morita.lift Rd.b := by
  have h := Rd.rAct
  unfold RightMorita.RAct at h
  unfold SeedData.cornerPass
  calc (X.P ◁ Rd.r) ≫ (d.adjoint G.gauge ▷ A.M) ≫ X.chiL
      = (d.adjoint G.gauge ▷ (A.M ⊗ Rd.N.obj)) ≫ ((X.DF.obj ◁ Rd.r) ≫ X.chiL) := by
        rw [← MonoidalCategory.whisker_exchange_assoc]
    _ = _ := by rw [h]; monoidal

/-- The corner passage passes the corner seed: `X̃ (x ⊗ p v) = p v ⊗ x`. -/
theorem cornerPass_seed : (ρ_ X.P).inv ≫ (X.P ◁ G.v) ≫ G.cornerPass =
    (λ_ X.P).inv ≫ (G.v ▷ X.P) := by
  have s := G.gauge_seed
  unfold MoritaDict.SeedPasses at s
  unfold SeedData.cornerPass
  calc (ρ_ X.P).inv ≫ (X.P ◁ G.v) ≫ (d.adjoint G.gauge ▷ A.M) ≫ X.chiL
      = d.adjoint G.gauge ≫ ((ρ_ X.DF.obj).inv ≫ (X.DF.obj ◁ G.v) ≫ X.chiL) := by
        rw [MonoidalCategory.whisker_exchange_assoc, ← MonoidalCategory.rightUnitor_inv_naturality_assoc]
    _ = (d.adjoint G.gauge ≫ G.gauge) ≫ (λ_ X.P).inv ≫ (G.v ▷ X.P) := by
        rw [s]; simp only [Category.assoc]
    _ = _ := by
        rw [G.gauge_range]; unfold unitLeft
        simp only [Category.assoc, Iso.hom_inv_id_assoc]
        rw [← MonoidalCategory.comp_whiskerRight, G.v_supp]

/-- On the seed generated part the corner passage is `b`: `X̃(x ⊗ (p v) n) = Σ (p v) n_i ⊗ x_i`. -/
theorem cornerPass_seedAct :
    (X.P ◁ ((λ_ Rd.N.obj).inv ≫ (G.v ▷ Rd.N.obj) ≫ Rd.r)) ≫ G.cornerPass =
      Rd.b ≫ (((λ_ Rd.N.obj).inv ≫ (G.v ▷ Rd.N.obj) ≫ Rd.r) ▷ X.P) := by
  have a := cornerPass_rAct (G := G) (Rd := Rd)
  have sd : (X.P ◁ G.v) ≫ G.cornerPass = (ρ_ X.P).hom ≫ (λ_ X.P).inv ≫ (G.v ▷ X.P) := by
    rw [← cornerPass_seed (G := G)]; simp
  calc (X.P ◁ ((λ_ Rd.N.obj).inv ≫ (G.v ▷ Rd.N.obj) ≫ Rd.r)) ≫ G.cornerPass
      = (X.P ◁ ((λ_ Rd.N.obj).inv ≫ (G.v ▷ Rd.N.obj))) ≫ ((X.P ◁ Rd.r) ≫ G.cornerPass) := by
        simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
    _ = (X.P ◁ (λ_ Rd.N.obj).inv) ≫ (α_ X.P (𝟙_ C) Rd.N.obj).inv ≫
          (((X.P ◁ G.v) ≫ G.cornerPass) ▷ Rd.N.obj) ≫ (α_ A.M X.P Rd.N.obj).hom ≫
          Rd.morita.lift Rd.b := by rw [a]; monoidal
    _ = (λ_ (X.P ⊗ Rd.N.obj)).inv ≫ (G.v ▷ (X.P ⊗ Rd.N.obj)) ≫ (A.M ◁ Rd.b) ≫
          (α_ A.M Rd.N.obj X.P).inv ≫ (Rd.r ▷ X.P) := by
        rw [sd]; unfold RightMorita.lift; monoidal
    _ = _ := by
        rw [← MonoidalCategory.whisker_exchange_assoc,
          ← MonoidalCategory.leftUnitor_inv_naturality_assoc]
        monoidal

/-- **The chain passes the seed literally** (Lemma 15.16: `R(I ⊗ v) = v ⊗ I`). -/
theorem chain_seed (pP : UnitCommutes G.p X.P)
    (hu : Rd.b ≫ d.adjoint Rd.b = 𝟙 _ ∧ d.adjoint Rd.b ≫ Rd.b = 𝟙 _) :
    (ρ_ X.P).inv ≫ (X.P ◁ Wi.seed) ≫ CS.chain = (λ_ X.P).inv ≫ (Wi.seed ▷ X.P) := by
  set g : Rd.N.obj ⟶ A.M := (λ_ Rd.N.obj).inv ≫ (G.v ▷ Rd.N.obj) ≫ Rd.r with hg
  have tc := (CS.balancedData pP hu).t_copUnit
  have tc' : (ρ_ X.P).inv ≫ (X.P ◁ (Rd.N.unit ≫ d.adjoint Rd.N.mul)) ≫ pass2 Rd.b Rd.b =
      (λ_ X.P).inv ≫ ((Rd.N.unit ≫ d.adjoint Rd.N.mul) ▷ X.P) := by
    unfold pass2; exact tc
  have nat := pass2_natR Rd.b g (cornerPass_seedAct (G := G) (Rd := Rd))
  have e : Wi.seed ≫ CS.ι ≫ d.adjoint CS.ι = Wi.seed := by rw [CS.ι_iso, Category.comp_id]
  calc (ρ_ X.P).inv ≫ (X.P ◁ Wi.seed) ≫ CS.chain
      = (ρ_ X.P).inv ≫ (X.P ◁ (Wi.seed ≫ CS.ι)) ≫ chainPass G Rd ≫ (d.adjoint CS.ι ▷ X.P) := by
        unfold chain chainMap restrictSplit
        simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
    _ = CS.sv • ((ρ_ X.P).inv ≫ (X.P ◁ (Rd.N.unit ≫ d.adjoint Rd.N.mul)) ≫
          ((X.P ◁ (Rd.N.obj ◁ g)) ≫ pass2 Rd.b G.cornerPass) ≫ (d.adjoint CS.ι ▷ X.P)) := by
        rw [CS.seed_rel, ← hg, MonoidalLinear.whiskerLeft_smul, Linear.smul_comp, Linear.comp_smul]
        unfold chainPass; simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
    _ = CS.sv • (((ρ_ X.P).inv ≫ (X.P ◁ (Rd.N.unit ≫ d.adjoint Rd.N.mul)) ≫
          pass2 Rd.b Rd.b) ≫ ((Rd.N.obj ◁ g) ▷ X.P) ≫ (d.adjoint CS.ι ▷ X.P)) := by
        rw [nat]; simp only [Category.assoc]
    _ = (λ_ X.P).inv ≫ ((CS.sv • ((Rd.N.unit ≫ d.adjoint Rd.N.mul) ≫ (Rd.N.obj ◁ g))) ≫
          d.adjoint CS.ι) ▷ X.P := by
        rw [tc']
        simp only [MonoidalLinear.smul_whiskerRight, Linear.smul_comp, Linear.comp_smul,
          MonoidalCategory.comp_whiskerRight, Category.assoc]
    _ = _ := by rw [hg, ← CS.seed_rel, Category.assoc, CS.ι_iso, Category.comp_id]

end ChainSquares

end FrobeniusProbe

end EndAlgebra

end SymPlGH.Evaluation.Odd.Chains
