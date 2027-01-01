module

public import SymPlGH.Evaluation.Odd.Record.Lift.LiftProductFamily
public import SymPlGH.Evaluation.Odd.Detectors.Supported
public import SymPlGH.Evaluation.Odd.Detectors.Alpha.CupFlip
public import SymPlGH.Evaluation.Odd.Detectors.Alpha.LiftDualPass
public import SymPlGH.Evaluation.Odd.Detectors.LetterFlip

@[expose] public section

attribute [local simp] Function.swap

/-!
# The passages of the piece over a fused letter (Lemma 15.17)

Lemma 15.17 (the crossings of the
lifts natural for their products and units), Section 15 (passages through supported ranges).

The lift of the piece over `b` is `X_I ⊗ X_J` with the cables of the passages of `X_I` and `X_J` as its passages. Its
cables pass the cups of the pieces when those of `X_I` and `X_J` do (`prod_cupPassB`), its passages pass its unit
(`prod_unitPassB`) and are natural for its product (`prod_mulPassB`) when those of `X_I` and `X_J` pass theirs and the
symmetry of `J` and `I` is natural. A lift `X_a` passing `[V^v, V]` and `[V, V^v]` through the compressed passages
`σ_{a,I}`, `σ_{a,J}` passes the product chart of `[b, b^v]` by `σ_{a,I}` and then `σ_{a,J}`
(`prodChart_passNatural`): the passages of `X_a` through `b` and `b^v` are those through `[V^v, V]` read through the
identifications of the fused letters, and the passage of `X_a` through `V` commutes with that of `X_J`.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Odd.Fine SymPlGH.Even.Record SymPlGH.Evaluation.Odd.Chains SymPlGH.Evaluation.Odd.Chains.BimCat
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped Kronecker

section Generic

open SymPlGH.Evaluation.Odd.Structure

variable {C : Type*} [Category C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C] [MonoidalPreadditive C]
  [MonoidalLinear ℂ C] {d : MonoidalDagger C}

/-- **Crossings of two objects with a third, natural for a letter, give the crossing of their product**: if the
crossings `G₁ : A ⊗ E → E ⊗ A` and `G₂ : B ⊗ E → E ⊗ B` are natural for the passages through `Z`, so is the crossing
`G₁ ⊗ G₂` of `A ⊗ B` with `E`. -/
theorem objNatural_tensorLeft_map {A B E Z : C} {p₁ : Passage d A Z} {p₂ : Passage d B Z} {q : Passage d E Z}
    {G₁ : Passage d A E} {G₂ : Passage d B E}
    (h₁ : Detectors.ObjNatural (p₁.tensorLeft q) (q.tensorLeft p₁) G₁.map)
    (h₂ : Detectors.ObjNatural (p₂.tensorLeft q) (q.tensorLeft p₂) G₂.map) :
    Detectors.ObjNatural ((p₁.tensorLeft p₂).tensorLeft q) (q.tensorLeft (p₁.tensorLeft p₂))
      (G₁.tensorLeft G₂).map :=
  (Detectors.ObjNatural.associator p₁ p₂ q).comp ((Detectors.ObjNatural.whiskerLeft p₁ h₂).comp
    ((Detectors.ObjNatural.associator_inv p₁ q p₂).comp ((Detectors.ObjNatural.whiskerRight p₂ h₁).comp
      (Detectors.ObjNatural.associator q p₁ p₂))))

/-- **An object crossing two others naturally for a letter crosses their product naturally**: if the crossings
`G₁ : E ⊗ A → A ⊗ E` and `G₂ : E ⊗ B → B ⊗ E` are natural for the passages through `Z`, so is their cable. -/
theorem objNatural_cable_map {A B E Z : C} {pa : Passage d E Z} {p₁ : Passage d A Z} {p₂ : Passage d B Z}
    {G₁ : Passage d E A} {G₂ : Passage d E B}
    (h₁ : Detectors.ObjNatural (pa.tensorLeft p₁) (p₁.tensorLeft pa) G₁.map)
    (h₂ : Detectors.ObjNatural (pa.tensorLeft p₂) (p₂.tensorLeft pa) G₂.map) :
    Detectors.ObjNatural (pa.tensorLeft (p₁.tensorLeft p₂)) ((p₁.tensorLeft p₂).tensorLeft pa)
      (G₁.cable G₂).map :=
  (Detectors.ObjNatural.associator_inv pa p₁ p₂).comp ((Detectors.ObjNatural.whiskerRight p₂ h₁).comp
    ((Detectors.ObjNatural.associator p₁ pa p₂).comp ((Detectors.ObjNatural.whiskerLeft p₁ h₂).comp
      (Detectors.ObjNatural.associator_inv p₁ p₂ pa))))

end Generic

section Tied

open RecordDatum

variable {L : ExactFieldPresentation} {R₀ : RecordDatum L} (laws : R₀.Laws)
  {σ : Type} [Fintype σ] [DecidableEq σ] {F : CodeFamily σ} {n : ℕ} {sort : Fin (n + 2) → σ}
  {Rs : F.SlotResolution sort R₀.rdim} {carrier : ∀ b : Fin R₀.letters, F.Carrier (Fin (R₀.letterDim b))}
  (hm : ∀ i a b, L.complexEmbedding (R₀.mul i (a, b)) = F.compMulOf sort Rs.ι i (a, b))
  (hη : ∀ i, Rs.unitCol i () = R₀.unitVecC i)
  (hpassC : ∀ b y' v u y,
    L.complexEmbedding (R₀.passage b (y', v) (u, y)) = F.compPass (carrier b) sort Rs.ι (y', v) (u, y))
  {W : R₀.WireLetters} (hW : W.Laws)
  {r : ℕ} {V : Matrix (Fin R₀.rdim) (Fin r) ℂ} (hV : CornerData Rs.refAlg V) (hp : V * Vᴴ ∈ Rs.refAlg)
  (pass : ∀ b, PassesCarrier (F.compMulOf sort Rs.ι) Rs.unitCol (F.compPass (carrier b) sort Rs.ι) (V * Vᴴ))
  (carrierV carrierVd : F.Carrier (Fin W.dim))
  (passV : PassesCarrier (F.compMulOf sort Rs.ι) Rs.unitCol (F.compPass carrierV sort Rs.ι) (V * Vᴴ))
  (passVd : PassesCarrier (F.compMulOf sort Rs.ι) Rs.unitCol (F.compPass carrierVd sort Rs.ι) (V * Vᴴ))
  (hpassV : ∀ y' v u y, L.complexEmbedding (W.pass (y', v) (u, y)) = F.compPass carrierV sort Rs.ι (y', v) (u, y))
  (hpassVd : ∀ y' v u y,
    L.complexEmbedding (W.passDual (y', v) (u, y)) = F.compPass carrierVd sort Rs.ι (y', v) (u, y))
  {b : Fin R₀.letters} (Fc : FusedCoordsAt laws W hW b)

local notation "𝒲" => supportFamily laws hm hη hpassC hW hV hp pass carrierV carrierVd passV passVd hpassV hpassVd

section Family

variable {XJ XI : BimCat (cornerRefFrobenius hV)}
  (ιJ : XJ ⟶ (supportFamily laws hm hη hpassC hW hV hp pass carrierV carrierVd passV passVd hpassV
    hpassVd).chainWord [.inr false, .inr true])
  (ιI : XI ⟶ (supportFamily laws hm hη hpassC hW hV hp pass carrierV carrierVd passV passVd hpassV
    hpassVd).chainWord [.inr true, .inr false])
  (pJ : ∀ c : Fin (R₀.letters + 2), Structure.Passage BimCat.bimMonoidalDagger XJ
    ((supportFamily laws hm hη hpassC hW hV hp pass carrierV carrierVd passV passVd hpassV hpassVd).chainWord
      [supportIdx c]))
  (pI : ∀ c : Fin (R₀.letters + 2), Structure.Passage BimCat.bimMonoidalDagger XI
    ((supportFamily laws hm hη hpassC hW hV hp pass carrierV carrierVd passV passVd hpassV hpassVd).chainWord
      [supportIdx c]))

local notation "𝒳" => prodFamily hV XJ XI
local notation "𝒾" => prodIota laws hm hη hpassC hW hV hp pass carrierV carrierVd passV passVd hpassV hpassVd Fc ιJ ιI pJ
local notation "𝓅" => prodPasses laws hm hη hpassC hW hV hp pass carrierV carrierVd passV passVd hpassV hpassVd pJ pI
local notation "𝓂" => supportMuls laws hm hη hpassC hW hV hp pass carrierV carrierVd passV passVd hpassV hpassVd b
local notation "𝒸" => supportCups laws hm hη hpassC hW hV hp pass carrierV carrierVd passV passVd hpassV hpassVd b

/-- **The range projection of a piece is natural for the cable of the passages of a lift through its pair word** (the
projection rule of `Passage.restrictCarrier`, Section 15). -/
abbrev prodRule (a c : Fin 3) : Prop :=
  Detectors.PassNatural ((𝓅 a (supportBase (R := R₀) b c)).cable
      (𝓅 a ((R₀.adjoinWire W).dual (supportBase (R := R₀) b c))))
    ((𝓅 a (supportBase (R := R₀) b c)).cable (𝓅 a ((R₀.adjoinWire W).dual (supportBase (R := R₀) b c))))
    (BimCat.bimMonoidalDagger.adjoint (𝒾 c ≫ ((𝒲).chainWordAppend [supportIdx (supportBase (R := R₀) b c)]
        [supportIdx ((R₀.adjoinWire W).dual (supportBase (R := R₀) b c))]).hom) ≫
      (𝒾 c ≫ ((𝒲).chainWordAppend [supportIdx (supportBase (R := R₀) b c)]
        [supportIdx ((R₀.adjoinWire W).dual (supportBase (R := R₀) b c))]).hom))

local notation "ℛ" => prodRule laws hm hη hpassC hW hV hp pass carrierV carrierVd passV passVd hpassV hpassVd Fc ιJ ιI pJ pI

end Family

end Tied

end SymPlGH.Evaluation.Odd.Record
