module

public import SymPlGH.Evaluation.Odd.Record.Lift.LiftProductLaws
public import SymPlGH.Evaluation.Odd.Record.Lift.LiftSupportMaps

@[expose] public section

attribute [local simp] Function.swap

/-!
# The lifts of the three support pieces at a fused letter and the laws of the support maps (Lemma 15.17)

Lemma 15.17 (the piece over `b` receives the left action of `T_i` and the turned right action of `T_j`; the product
chart).

For lifts `X_J ⊂ [V, V^v]` and `X_I ⊂ [V^v, V]` with their passages through the letters, the lift of the piece over
`b` is `X_I ⊗ X_J` with the product chart (`prodFamily`, `prodIota`, `prodPasses`). The chain product of a support
piece compresses to the pair product of its lift (`OpeningWireFamily.liftMul_ctw_cap`), and the product of the piece
over `b` is the product of `X_I ⊗ X_J` braided by the symmetry of the lifts of `J` and `I` (`prod_liftMul`). The
restrictions of the compressed maps `P_J ψ_j P_B`, `P_I ψ_i P_B` to the lifts are `φ_J = y ↦ u_I ⊗ y` and
`φ_I = x ↦ x ⊗ u_J` (`prod_liftMapR`, `prod_liftMapL`), so the laws of the support maps hold
(`prod_supportMapLaws`). The unit of the piece over `b` is `u_I ⊗ u_J` (`prod_liftUnitB`) and is a unit of its product
(`prod_unit_left`, `prod_unit_right`); the compressed maps carry the cut chain cups of `V` and `V^v` to the cut chain
cup of `b` (`prod_psiR_unit`, `prod_psiL_unit`).

The inputs are the laws of the lifts of `J` and `I` themselves: the inclusions are isometries; the passages of `X_J`
through `V` and `V^v` pass the unit of `X_J`, the product of `X_J` and, as a cable, the cup of `V^v` and the range
projection of `X_I`; `u_I` and `u_J` are two-sided units of the products of `X_I` and `X_J`.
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

section Compress

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}
  {K' : Type} [Ring K'] [Algebra ℂ K'] [StarRing K'] {Fo : RefFrobenius K'}
  {π : R.refAlgebra laws →⋆ₐ[ℂ] K'} {P : PullSupport (R.refFrobenius laws) Fo π}
  (Wf : OpeningWireFamily laws π P)
  {p : ℕ} {base : Fin p → Fin R.letters} (ic : Fin R.letters → Wf.ι)
  (Xc : Fin p → BimCat Fo) (ιc : ∀ a, Xc a ⟶ Wf.chainWord [ic (base a), ic (R.dual (base a))])

end Compress

end RecordDatum.OpeningWireFamily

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

variable (XJ XI) in
/-- **The lifts of the three support pieces at a fused letter** (Lemma 15.17): `X_J` over `[V, V^v]`, `X_I` over
`[V^v, V]`, and their product `X_I ⊗ X_J` over `[b, b^v]`. -/
def prodFamily : Fin 3 → BimCat (cornerRefFrobenius hV) := ![XJ, XI, XI ⊗ XJ]

/-- **The inclusions of the lifts of the three support pieces** (Lemma 15.17): `ι_J`, `ι_I` and the product chart. -/
def prodIota : ∀ a : Fin 3, prodFamily hV XJ XI a ⟶
    (supportFamily laws hm hη hpassC hW hV hp pass carrierV carrierVd passV passVd hpassV hpassVd).chainWord
      [supportIdx (supportBase (R := R₀) b a), supportIdx ((R₀.adjoinWire W).dual (supportBase (R := R₀) b a))] :=
  Fin.cases ιJ (Fin.cases ιI (Fin.cases
    (prodChart laws hm hη hpassC hW hV hp pass carrierV carrierVd passV passVd hpassV hpassVd Fc ιI ιJ (pJ wire))
    fun i => Fin.elim0 i))

/-- **The passages of the lifts of the three support pieces** through the letters: those of `X_J` and of `X_I`, and
the cable of the two for the product `X_I ⊗ X_J`. -/
def prodPasses : ∀ (a : Fin 3) (c : Fin (R₀.letters + 2)), Structure.Passage BimCat.bimMonoidalDagger
    (prodFamily hV XJ XI a)
    ((supportFamily laws hm hη hpassC hW hV hp pass carrierV carrierVd passV passVd hpassV hpassVd).chainWord
      [supportIdx c]) :=
  Fin.cases pJ (Fin.cases pI (Fin.cases (fun c => (pI c).tensorLeft (pJ c)) fun i => Fin.elim0 i))

local notation "𝒳" => prodFamily hV XJ XI
local notation "𝒾" => prodIota laws hm hη hpassC hW hV hp pass carrierV carrierVd passV passVd hpassV hpassVd Fc ιJ ιI pJ
local notation "𝓅" => prodPasses laws hm hη hpassC hW hV hp pass carrierV carrierVd passV passVd hpassV hpassVd pJ pI
local notation "𝓂" => supportMuls laws hm hη hpassC hW hV hp pass carrierV carrierVd passV passVd hpassV hpassVd b

end Family

end Tied

end SymPlGH.Evaluation.Odd.Record
