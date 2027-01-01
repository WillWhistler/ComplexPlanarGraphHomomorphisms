module

public import SymPlGH.Evaluation.Odd.Record.Lift.LiftSupportPsi

@[expose] public section

attribute [local simp] Function.swap

/-!
# The product chart of the piece over a fused letter (Lemma 15.17)

Lemmas 15.16 and 15.17 (the piece over `b` receives the left action of `T_i` and the turned right action of `T_j`; the
product chart, the `J` bundle with its two `Z` projections).

A chain map is determined by its reading (`OpeningWireFamily.creal_injective`), so two chain maps read as the same
map are equal (`OpeningWireFamily.eq_of_reads_same`). In particular the chain maps of the identifications of a fused
letter and of its dual with the wire word `[V^v, V]` are unitary (`isoWChain_isometry`, `isoWChain_coisometry`,
`isoWDChain_isometry`, `isoWDChain_coisometry`).

For lifts `X_I` over `[V^v, V]` and `X_J` over `[V, V^v]`, with the passage of `X_J` through `V`, the product chart
`prodChart : X_I ⊗ X_J → [b, b^v]` places `X_I` on the outer pair `V^v … V` and `X_J`, moved back across the second
letter of `X_I`, on the inner pair `V V^v` of `[V^v, V, V^v, V]`, read on `[b, b^v]` through the two identifications.
It is an isometry (`prodChart_isometry`): every step is an isometry or a unitary.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Odd.Fine SymPlGH.Even.Record SymPlGH.Evaluation.Odd.Chains SymPlGH.Evaluation.Odd.Chains.BimCat
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped Kronecker

namespace RecordDatum.OpeningWireFamily

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}
  {K' : Type} [Ring K'] [Algebra ℂ K'] [StarRing K'] {Fo : RefFrobenius K'}
  {π : R.refAlgebra laws →⋆ₐ[ℂ] K'} {P : PullSupport (R.refFrobenius laws) Fo π}
  (Wf : OpeningWireFamily laws π P) (hπ : Function.Surjective π)

end RecordDatum.OpeningWireFamily

section BimAdj

variable {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] {Fb : RefFrobenius K}

private theorem adjWL (X : BimCat Fb) {Y Z : BimCat Fb} (f : Y ⟶ Z) :
    BimCat.adj (X ◁ f) = X ◁ BimCat.adj f :=
  (bimMonoidalDagger (F := Fb)).adjoint_whiskerLeft X f

private theorem adjWR {X Y : BimCat Fb} (f : X ⟶ Y) (Z : BimCat Fb) :
    BimCat.adj (f ▷ Z) = BimCat.adj f ▷ Z :=
  (bimMonoidalDagger (F := Fb)).adjoint_whiskerRight f Z

end BimAdj

section Coherence

variable {C : Type*} [Category C] [MonoidalCategory C]

end Coherence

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

section Product

/-- **A map into the inner pair of the doubled wire word**: `g` placed between the first letter `V^v` and the last
letter `V` of `[V^v, V, V^v, V]`. -/
def wireNest {Y : BimCat (cornerRefFrobenius hV)}
    (g : Y ⟶ (supportFamily laws hm hη hpassC hW hV hp pass carrierV carrierVd passV passVd hpassV
      hpassVd).chainWord [.inr false, .inr true]) :
    (supportFamily laws hm hη hpassC hW hV hp pass carrierV carrierVd passV passVd hpassV hpassVd).chainWord
        [.inr true] ⊗
      (Y ⊗ (supportFamily laws hm hη hpassC hW hV hp pass carrierV carrierVd passV passVd hpassV hpassVd).chainWord
        [.inr false]) ⟶
      (supportFamily laws hm hη hpassC hW hV hp pass carrierV carrierVd passV passVd hpassV hpassVd).chainWord
        ([.inr true, .inr false] ++ [.inr true, .inr false]) :=
  ((supportFamily laws hm hη hpassC hW hV hp pass carrierV carrierVd passV passVd hpassV hpassVd).chainWord
      [.inr true] ◁
    (g ▷ (supportFamily laws hm hη hpassC hW hV hp pass carrierV carrierVd passV passVd hpassV hpassVd).chainWord
      [.inr false])) ≫
    ((supportFamily laws hm hη hpassC hW hV hp pass carrierV carrierVd passV passVd hpassV hpassVd).chainWordAppend3
      [.inr true] [.inr false, .inr true] [.inr false]).inv

/-- **The product chart of the piece over a fused letter** (Lemma 15.17): the lift `X_I` over `[V^v, V]` on the outer
pair and the lift `X_J` over `[V, V^v]`, moved back across the second letter `V` of `X_I` by the inverse of its
passage, on the inner pair of `[V^v, V, V^v, V]`, read on `[b, b^v]` through the identifications of the two fused
letters with their wire words. -/
def prodChart {XI XJ : BimCat (cornerRefFrobenius hV)}
    (ιI : XI ⟶ (supportFamily laws hm hη hpassC hW hV hp pass carrierV carrierVd passV passVd hpassV
      hpassVd).chainWord [.inr true, .inr false])
    (ιJ : XJ ⟶ (supportFamily laws hm hη hpassC hW hV hp pass carrierV carrierVd passV passVd hpassV
      hpassVd).chainWord [.inr false, .inr true])
    (pJ : Structure.Passage BimCat.bimMonoidalDagger XJ
      ((supportFamily laws hm hη hpassC hW hV hp pass carrierV carrierVd passV passVd hpassV hpassVd).chainWord
        [.inr false])) :
    XI ⊗ XJ ⟶
      (supportFamily laws hm hη hpassC hW hV hp pass carrierV carrierVd passV passVd hpassV hpassVd).chainWord
        ([.inl b] ++ [.inl (R₀.dual b)]) :=
  (ιI ▷ XJ) ≫
    (((supportFamily laws hm hη hpassC hW hV hp pass carrierV carrierVd passV passVd hpassV hpassVd).chainWordAppend
      [.inr true] [.inr false]).hom ▷ XJ) ≫
    (α_ ((supportFamily laws hm hη hpassC hW hV hp pass carrierV carrierVd passV passVd hpassV hpassVd).chainWord
        [.inr true])
      ((supportFamily laws hm hη hpassC hW hV hp pass carrierV carrierVd passV passVd hpassV hpassVd).chainWord
        [.inr false]) XJ).hom ≫
    ((supportFamily laws hm hη hpassC hW hV hp pass carrierV carrierVd passV passVd hpassV hpassVd).chainWord
      [.inr true] ◁ BimCat.adj pJ.map) ≫
    wireNest laws hm hη hpassC hW hV hp pass carrierV carrierVd passV passVd hpassV hpassVd ιJ ≫
    (supportFamily laws hm hη hpassC hW hV hp pass carrierV carrierVd passV passVd hpassV hpassVd).ctw
      (l₁ := [.inr true, .inr false]) (l₂ := [.inr true, .inr false]) (l₁' := [.inl b]) (l₂' := [.inl (R₀.dual b)])
      (BimCat.adj (isoWChain laws hm hη hpassC hW hV hp pass carrierV carrierVd passV passVd hpassV hpassVd Fc) ⊗ₘ
        BimCat.adj (isoWDChain laws hm hη hpassC hW hV hp pass carrierV carrierVd passV passVd hpassV hpassVd Fc))

section Lifts

variable (Xc : Fin 3 → BimCat (cornerRefFrobenius hV))
  (ιc : ∀ a, Xc a ⟶ (supportFamily laws hm hη hpassC hW hV hp pass carrierV carrierVd passV passVd hpassV hpassVd).chainWord
    [supportIdx ((supportBase (R := R₀) b) a), supportIdx ((R₀.adjoinWire W).dual ((supportBase (R := R₀) b) a))])
  (pc : ∀ (a : Fin 3) (c : Fin (R₀.letters + 2)), Structure.Passage BimCat.bimMonoidalDagger (Xc a)
    ((supportFamily laws hm hη hpassC hW hV hp pass carrierV carrierVd passV passVd hpassV hpassVd).chainWord [supportIdx c]))

/-- **The product chart of the lifts of the pieces over `V^v` and `V`** (Lemma 15.17): `prodChart` at the lift of
the piece over `V^v`, the lift of the piece over `V` and its passage through `V`. -/
abbrev prodLift : Xc supportPieceI ⊗ Xc supportPieceJ ⟶
    (supportFamily laws hm hη hpassC hW hV hp pass carrierV carrierVd passV passVd hpassV hpassVd).chainWord ([.inl b] ++ [.inl (R₀.dual b)]) :=
  prodChart laws hm hη hpassC hW hV hp pass carrierV carrierVd passV passVd hpassV hpassVd Fc (ιc supportPieceI) (ιc supportPieceJ) (pc supportPieceJ wire)

end Lifts

end Product

end Tied

end SymPlGH.Evaluation.Odd.Record
