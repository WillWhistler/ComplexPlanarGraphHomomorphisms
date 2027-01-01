module

public import SymPlGH.Evaluation.Odd.Record.Lift.LiftProductChart
public import SymPlGH.Evaluation.Odd.Record.ChainPairProduct
public import SymPlGH.Evaluation.Odd.Record.Support.SupportPsiMul
public import SymPlGH.Evaluation.Odd.Record.PassageCap
public import SymPlGH.Evaluation.Odd.Detectors.PassNatural

@[expose] public section

attribute [local simp] Function.swap

/-!
# The product of the piece over a fused letter (Lemma 15.17)

Lemmas 15.16 and 15.17 (the piece over `b` receives the left action of `T_i` and the turned right action of `T_j`; the
product chart).

The product chart of the lifts `X_I ⊂ [V^v, V]` and `X_J ⊂ [V, V^v]` is the nested chart of `NestedPair` read on
`[b, b^v]` through the identifications of the fused letters with their wire words (`prodChart_eq_nest`,
`adj_prodChart_eq`). The cap of `b`, read on the wire words, is the product of the piece over `V^v` followed by the
cap of `V` (`capOld_fused`, the chain form of `FusedCoordsAt.cap_isoW`), that is the nested cap (`capOld_nest`). The
chain cup and cap of `V^v` read as the opened ones (`reads_cupWD`, `reads_capWD`) and satisfy the snakes on the chain
words (`wireDual_zag`, `wireDual_zig`), so the passages of `X_J` pass the cap of `V^v` when their cable passes its cup
(`cap_pass_of_cup`, `capWD_pass`). With these, the chain product of `[b, b^v]` compressed by the product chart is the
product of `X_I ⊗ X_J` braided by the passage of `X_J` through the pair word of `X_I` (`prodChart_mul`, from
`NestedPair.product_formula`).
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Odd.Fine SymPlGH.Even.Record SymPlGH.Evaluation.Odd.Chains SymPlGH.Evaluation.Odd.Chains.BimCat
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped Kronecker

section BimNest

variable {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] {Fb : RefFrobenius K}

end BimNest

section CapPass

open SymPlGH.Evaluation.Odd.Structure

variable {C : Type*} [Category C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C] [MonoidalPreadditive C]
  [MonoidalLinear ℂ C] {d : MonoidalDagger C}

end CapPass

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

end Tied

end SymPlGH.Evaluation.Odd.Record
