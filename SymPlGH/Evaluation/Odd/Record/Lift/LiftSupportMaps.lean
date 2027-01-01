module

public import SymPlGH.Evaluation.Odd.Record.Lift.LiftSupportPsi

@[expose] public section

attribute [local simp] Function.swap

/-!
# The support maps on the chain lifts

Lemma 15.17 (the product chart `P(x, y) = ψ(x) χ(y)` of the supports, both units mapped
to the supported unit), Lemma 15.16 (neutral maps compressed by the neutral projections).

For chain lifts `X_a ⊂ [a, a^v]` of pieces with their products (`liftMul`) and symmetries (`liftSymm`), a chain map
`ψ : [a, a^v] → [c, c^v]` restricts to the map of lifts `ι_a ψ ι_c^* : X_a → X_c` (`OpeningWireFamily.liftMap`); its
compression `ι_a^* ι_a ψ ι_c^* ι_c` by the range projections is `ι_a^* (ι_a ψ ι_c^*) ι_c`.

* `OpeningWireFamily.SupportMapLaws`: the restrictions of two chain maps `ψ_j : J → B`, `ψ_i : I → B` to the lifts are
  multiplicative for the products of the lifts, and the images commute through the symmetry of the lifts of `J` and
  `I` (Lemma 15.17: `φ_I`, `φ_J` are algebra maps with commuting images).
* The chain forms of these laws for the compressions (`OpeningWireFamily.liftMap_mul_chain`,
  `OpeningWireFamily.liftMap_cross_chain`): multiplicativity of the compression between the compressed chain products,
  and the commutation of the compressions through the compressed chain symmetry. A compression lands in the range of
  its target and carries the range of its source into it (`OpeningWireFamily.compress_comp_chainProj`,
  `OpeningWireFamily.chainProj_comp_compress`), with no hypothesis on the chain map.
* The record laws of the compressed support maps from these chain forms and the unit laws of the chain lifts
  (`mapMulR_of_chain`, `mapMulL_of_chain`, `mapUnitR_of_chain`, `mapUnitL_of_chain`, `mapCross_of_chain`), through the
  readings of the projections, the products, the plane maps and the cable of the passages.
-/

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory SymPlGH.Evaluation.Odd.Chains SymPlGH.Evaluation.Odd.Chains.BimCat
open PlanarCounting.Statement (ExactFieldPresentation)

namespace RecordDatum.OpeningWireFamily

section Maps

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}
  {K' : Type} [Ring K'] [Algebra ℂ K'] [StarRing K'] {Fo : RefFrobenius K'}
  {π : R.refAlgebra laws →⋆ₐ[ℂ] K'} {P : PullSupport (R.refFrobenius laws) Fo π}
  (Wf : OpeningWireFamily laws π P)
  {p : ℕ} {base : Fin p → Fin R.letters} (ic : Fin R.letters → Wf.ι)
  (Xc : Fin p → BimCat Fo) (ιc : ∀ a, Xc a ⟶ Wf.chainWord [ic (base a), ic (R.dual (base a))])
  (pc : ∀ (a : Fin p) (c : Fin R.letters), Structure.Passage bimMonoidalDagger (Xc a) (Wf.chainWord [ic c]))
  (μc : ∀ a : Fin p, Wf.chainWord ([ic (base a), ic (R.dual (base a))] ++ [ic (base a), ic (R.dual (base a))]) ⟶
    Wf.chainWord [ic (base a), ic (R.dual (base a))])

/-- **The restriction of a chain map to the lifts**: `ι_a ψ ι_c^* : X_a → X_c`. -/
def liftMap {a c : Fin p}
    (ψ : Wf.chainWord [ic (base a), ic (R.dual (base a))] ⟶ Wf.chainWord [ic (base c), ic (R.dual (base c))]) :
    Xc a ⟶ Xc c :=
  ιc a ≫ ψ ≫ BimCat.adj (ιc c)

/-- **The laws of the support maps on the lifts** (Lemma 15.17): for chain maps `ψ_j : J → B`, `ψ_i : I → B`
between the chain words of the pairs of three pieces, the restrictions `φ_J`, `φ_I` to the lifts are multiplicative
for the products of the lifts, and their images commute through the symmetry of the lifts of `J` and `I`:
`(φ_J ⊗ φ_I) μ_B = σ_{J,I} (φ_I ⊗ φ_J) μ_B`. -/
structure SupportMapLaws (J I B : Fin p)
    (ψR : Wf.chainWord [ic (base J), ic (R.dual (base J))] ⟶ Wf.chainWord [ic (base B), ic (R.dual (base B))])
    (ψL : Wf.chainWord [ic (base I), ic (R.dual (base I))] ⟶ Wf.chainWord [ic (base B), ic (R.dual (base B))]) :
    Prop where
  mulR : (Wf.liftMap ic Xc ιc ψR ⊗ₘ Wf.liftMap ic Xc ιc ψR) ≫ Wf.liftMul ic Xc ιc μc B =
    Wf.liftMul ic Xc ιc μc J ≫ Wf.liftMap ic Xc ιc ψR
  mulL : (Wf.liftMap ic Xc ιc ψL ⊗ₘ Wf.liftMap ic Xc ιc ψL) ≫ Wf.liftMul ic Xc ιc μc B =
    Wf.liftMul ic Xc ιc μc I ≫ Wf.liftMap ic Xc ιc ψL
  cross : (Wf.liftMap ic Xc ιc ψR ⊗ₘ Wf.liftMap ic Xc ιc ψL) ≫ Wf.liftMul ic Xc ιc μc B =
    Wf.liftSymm ic Xc ιc pc J I ≫ (Wf.liftMap ic Xc ιc ψL ⊗ₘ Wf.liftMap ic Xc ιc ψR) ≫ Wf.liftMul ic Xc ιc μc B

variable (hιc : ∀ a, ιc a ≫ BimCat.adj (ιc a) = 𝟙 (Xc a))

end Maps

section ReadsMaps

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}
  {K' : Type} [Ring K'] [Algebra ℂ K'] [StarRing K'] {Fo : RefFrobenius K'}
  {π : R.refAlgebra laws →⋆ₐ[ℂ] K'} {P : PullSupport (R.refFrobenius laws) Fo π}
  (Wf : OpeningWireFamily laws π P) (hπ : Function.Surjective π) (hpp : P.p * P.p = P.p)

/-- A reading of an opened map is a reading of every equal opened map. -/
theorem Reads.of_eq {l l' : List Wf.ι} {u v : List (Fin R.letters)} {hu : Wf.letterWord l = u}
    {hv : Wf.letterWord l' = v} {X : Wf.chainWord l ⟶ Wf.chainWord l'} {f g : R.OMap u v} {hf : R.OBimod laws f}
    (hg : R.OBimod laws g) (e : f = g) (h : Wf.Reads hπ hu hv X (R.openedHom laws f hf)) :
    Wf.Reads hπ hu hv X (R.openedHom laws g hg) := by
  subst e
  exact h

end ReadsMaps

end RecordDatum.OpeningWireFamily

section Cuts

open RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L} (laws : R.Laws)
  (z : 𝟙_ (BimCat (R.refFrobenius laws)) ⟶ 𝟙_ (BimCat (R.refFrobenius laws)))

end Cuts

section Tied

open RecordDatum
open Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Fine SymPlGH.Even.Record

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
variable (Xc : Fin 3 → BimCat (cornerRefFrobenius hV))
  (ιc : ∀ a, Xc a ⟶
    (supportFamily laws hm hη hpassC hW hV hp pass carrierV carrierVd passV passVd hpassV hpassVd).chainWord
      [supportIdx (supportBase (R := R₀) b a), supportIdx ((R₀.adjoinWire W).dual (supportBase (R := R₀) b a))])
  (pc : ∀ (a : Fin 3) (c : Fin (R₀.letters + 2)), Structure.Passage BimCat.bimMonoidalDagger (Xc a)
    ((supportFamily laws hm hη hpassC hW hV hp pass carrierV carrierVd passV passVd hpassV hpassVd).chainWord
      [supportIdx c]))
variable (Pp : (R₀.adjoinWire W).LetterProjections (supportBase (R := R₀) b))
  (hPb : ∀ a, (R₀.adjoinWire W).OBimod (adjoinWire_laws laws hW) (Pp a))
  (hP : ∀ a, (R₀.adjoinWire W).openedHom (adjoinWire_laws laws hW) (Pp a) (hPb a) =
    (supportFamily laws hm hη hpassC hW hV hp pass carrierV carrierVd passV passVd hpassV hpassVd).realPhat
      (openingStarHom_surjective (adjoinWire_laws laws hW) Rs.specialDaggerFrobenius hm hV) supportIdx
      (supportIdx_letter laws hm hη hpassC hW hV hp pass carrierV carrierVd passV passVd hpassV hpassVd) Xc ιc a)

local notation "𝒲" => supportFamily laws hm hη hpassC hW hV hp pass carrierV carrierVd passV passVd hpassV hpassVd
local notation "xl" => adjoinWire_laws laws hW

end Tied

end SymPlGH.Evaluation.Odd.Record
