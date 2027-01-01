module

public import SymPlGH.Paper.Section15CutsAlgebraBridge
public import SymPlGH.Paper.Section15CutsAlgebraBridgeTie

/-!
# Lemma 15.72(iii): the numberings of the coarse classes in the algebra `𝒩` of numberings of the family, at the shores

The algebra `𝒩` of numberings of the family (paragraph after Lemma 15.67) is the regular frame of the coarse classes
and the bundles, `frobRegAlg R'`; the chain `frameChainOf` of the old reference carries the numberings of the coarse
classes into it. With `coarseBridge` (`Section15CutsAlgebraBridge`):

* `bridge_unit_reg`, `bridge_prod_reg`, `leftMulR_bridge`, `rightMulR_bridge`, `frameProd_comm_of_regCentral`: for
  any chain into a regular algebra, the unit, the product, the two multiplications and the centre in the regular
  form;
* `bridge_overL`: a list over the record field goes to an element over the record field;
* `exists_bendBridge`, `frameProd_comm_of_bendCentral`: **at the bend datum**, every list over the record
  field gives an element `z'` of the record reference with `vecC z' = coarseBridge z`; if `z'` is central in the record
  datum and `z` is a numbering, `z` is central in `𝒩₀`;
* `numBridge`, `numBridge_unit`, `numBridge_prod`, `numBridge_eq_iff`, `numBridge_iso`, `leftMulR_numBridge`,
  `rightMulR_numBridge`, `frobRefPass_tie`: at the chain of the old reference into the regular frame of the family
  `F.toFrob.sum G Mx`, with the passages of a carrier tied by `K`;
* `shoreFamily_eq_outer`, `listCentral_of_numBridge_central`: at the shores, the family of the coarse label wires is
  the outer family `S.outer`, and an element of the numberings whose image is central in `𝒩` is central in the list
  algebra (`ListCentral`).

Paper: paragraph after Lemma 15.67; Lemma 15.72(iii); step 15.p.9.cuts.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 1024

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily
  SymPlGH.Evaluation.Odd SymPlGH.TwoSorted SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Typed
  SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Codes
  SymPlGH.Evaluation.Odd.Record.RecordDatum SymPlGH.Evaluation.Odd.Chains
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped Kronecker

/-! ### A chain into a regular algebra -/

section Reg

variable {σ : Type} [Fintype σ] [DecidableEq σ] {F : CodeFamily σ} {n : ℕ} {sort : Fin (n + 2) → σ} {k : ℕ}
  {R : F.SlotResolution sort k} {k' : ℕ} {m' : Matrix (Fin k') (Fin k' × Fin k') ℂ} {η' : Matrix (Fin k') Unit ℂ}
  (Ch : Fine.RefChain R m' η') {A : RegAlgebra (Fin k') ℂ} (hm : A.mul = m') (hu : ∀ i, A.unit i = η' i ())

include hu in
/-- **The bridge is unital.** -/
theorem bridge_unit_reg : coarseBridge Ch (F.frameUnit sort) = A.unit := by
  funext i
  rw [hu]
  exact congrFun (congrFun (bridge_unit_col Ch) i) ()

include hm in
/-- **The bridge is multiplicative**: `coarseBridge (z η) = coarseBridge z · coarseBridge η` in `𝒩`. -/
theorem bridge_prod_reg (z η : F.Tup sort → ℂ) :
    coarseBridge Ch (F.frameProd sort z η) = regAlgProd A (coarseBridge Ch z) (coarseBridge Ch η) := by
  funext i
  have e := congrFun (congrFun (bridge_prod_col Ch z η) i) ()
  simp only [colV, Matrix.of_apply, Matrix.mul_apply, Fintype.sum_prod_type, columnTensor_apply] at e
  rw [e, regAlgProd, hm]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  ring

include hm in
/-- **The left multiplication by the image, after `K`, is `K` after the left multiplication by the numbering.** -/
theorem leftMulR_bridge (z : F.Tup sort → ℂ) :
    leftMulR A (coarseBridge Ch z) * Ch.K = Ch.K * mulLeft (oldMul (R := R)) (R.ιᴴ *ᵥ z) := by
  have e : ∀ x, leftMulR A x = mulLeft m' x := fun x => by rw [← hm]; rfl
  rw [e]
  exact leftMul_bridge Ch _

include hm in
/-- **The right multiplication by the image, after `K`, is `K` after the right multiplication by the numbering.** -/
theorem rightMulR_bridge (z : F.Tup sort → ℂ) :
    rightMulR A (coarseBridge Ch z) * Ch.K = Ch.K * mulRight (oldMul (R := R)) (R.ιᴴ *ᵥ z) := by
  have e : ∀ x, rightMulR A x = mulRight m' x := fun x => by rw [← hm]; rfl
  rw [e]
  exact rightMul_bridge Ch _

include hm in
/-- **A numbering whose image is central in `𝒩` is central in `𝒩₀`.** -/
theorem frameProd_comm_of_regCentral {z : F.Tup sort → ℂ} (hz : F.regularProjectionOn sort *ᵥ z = z)
    (hc : RegAlgCentral A (coarseBridge Ch z)) (η : F.Tup sort → ℂ) :
    F.frameProd sort z η = F.frameProd sort η z := by
  have eL : ∀ x, leftMulR A x = mulLeft m' x := fun x => by rw [← hm]; rfl
  have eR : ∀ x, rightMulR A x = mulRight m' x := fun x => by rw [← hm]; rfl
  have e : mulLeft m' (coarseBridge Ch z) = mulRight m' (coarseBridge Ch z) := by
    rw [← eL, ← eR]; exact hc
  exact frameProd_comm_of_bridge_central Ch hz e η

/-- **A list over the record field goes to an element over the record field.** -/
theorem bridge_overL {L : ExactFieldPresentation} (conj : L.K →+* L.K)
    (hc : ∀ z, L.complexEmbedding (conj z) = starRingEnd ℂ (L.complexEmbedding z)) (hK : MatOverL L Ch.K)
    (hι : MatOverL L R.ι) {z : F.Tup sort → ℂ} (hz : ∀ x, z x ∈ L.complexEmbedding.range) :
    ∃ z' : Fin k' → L.K, (fun i => L.complexEmbedding (z' i)) = coarseBridge Ch z := by
  have hcol : MatOverL L (colV z) := fun x _ => hz x
  have h : MatOverL L (Ch.K * (R.ιᴴ * colV z)) := hK.mul ((hι.conjTranspose conj hc).mul hcol)
  refine ⟨fun i => (h i ()).choose, funext fun i => ?_⟩
  rw [(h i ()).choose_spec, ← colV_mulVec, ← colV_bridge]
  rfl

end Reg

/-! ### At the bend datum -/

section Bend

variable {qP : ℕ} {Pr : Presentation qP qP} {Rp : ResiduePalette Pr} {D : FramedProductData Pr Rp} {period : ℕ}
  [NeZero period] {ι : Type} [Fintype ι] [DecidableEq ι] {Fb : FrobCodeFamily ι} {Cd : Fb.Coords} {k : ℕ}
  (R' : Cd.FrameResolution k) {Lt : ResolvedLetters R'.toSlotFrame (2 * period) (fun _ => qP)}
  {letterSort : Fin (2 * period) → ι}
  {lrd : (a : Fin (2 * period)) → Fin (Fintype.card (Cd.X (letterSort a))) →
    Matrix (Fin k × Fin qP) (Fin k × Fin qP) ℂ}
  (X : ResolvedChargedData D period R'.toSlotFrame Lt letterSort lrd) (E : X.ExtendedReaders) (s : Bool)
  {σ : Type} [Fintype σ] [DecidableEq σ] {F : CodeFamily σ} {n : ℕ} {sort : Fin (n + 2) → σ} {k₀ : ℕ}
  {R : F.SlotResolution sort k₀} (Ch : Fine.RefChain R (Cd.compMul R'.ι) (Cd.compUnit R'.ι))
  (conj : X.L.K →+* X.L.K)
  (hc : ∀ z, X.L.complexEmbedding (conj z) = starRingEnd ℂ (X.L.complexEmbedding z)) (hK : MatOverL X.L Ch.K)
  (hι : MatOverL X.L R.ι)

include conj hc hK hι in
/-- **The element of the record reference of a list over the record field** (Lemma 15.72(iii)): an element `z'` of
the reference of the bend datum, over the record field, whose reading in `ℂ` is `coarseBridge z`. -/
theorem exists_bendBridge {z : F.Tup sort → ℂ} (hz : ∀ x, z x ∈ X.L.complexEmbedding.range) :
    ∃ z' : (X.bendWireDatum E s).Reg → X.L.K, (X.bendWireDatum E s).vecC z' = coarseBridge Ch z :=
  bridge_overL Ch conj hc hK hι hz

/-- **An element of the record reference reading as the image of a numbering, central in the bend datum, comes from
a central element of `𝒩₀`** (Lemma 15.72(iii)). -/
theorem frameProd_comm_of_bendCentral {z : F.Tup sort → ℂ} (hz : F.regularProjectionOn sort *ᵥ z = z)
    {z' : (X.bendWireDatum E s).Reg → X.L.K} (hv : (X.bendWireDatum E s).vecC z' = coarseBridge Ch z)
    (hcen : (X.bendWireDatum E s).IsCentral z') (η : F.Tup sort → ℂ) :
    F.frameProd sort z η = F.frameProd sort η z := by
  have h := (isCentral_iff_regAlgCentral (X.bendWireDatum_laws E s) z').1 hcen
  rw [bendWire_regC R' X E s, hv] at h
  exact frameProd_comm_of_regCentral Ch (A := frobRegAlg R') rfl hz h η

end Bend

/-! ### The chain of the old reference into the regular frame of the family -/

section Chain

variable {σ τ : Type} [Fintype σ] [DecidableEq σ] [Fintype τ] [DecidableEq τ]
  (F : CodeFamily σ) (G : FrobCodeFamily τ) (Mx : FrobMixedCrossing F.toFrob G) (C : (F.toFrob.sum G Mx).Coords)
  (O : OuterOpening F) {k' : ℕ} (R'' : C.FrameResolution k')

/-- The chain of the old reference into `𝒩`. -/
abbrev numChain : Fine.RefChain O.res (C.compMul R''.ι) (C.compUnit R''.ι) :=
  FrameChain.frameChainOf F G Mx C O R''

/-- **The numberings of the coarse classes in `𝒩`**: a list of `𝒩₀`, cut to the numberings and carried by the chain
of the old reference into the regular frame of the family. -/
def numBridge (z : F.Tup O.sort → ℂ) : Fin k' → ℂ := coarseBridge (numChain F G Mx C O R'') z

theorem numBridge_unit : numBridge F G Mx C O R'' (F.frameUnit O.sort) = (frobRegAlg R'').unit :=
  bridge_unit_reg (numChain F G Mx C O R'') (A := frobRegAlg R'') (fun _ => rfl)

theorem numBridge_prod (z η : F.Tup O.sort → ℂ) :
    numBridge F G Mx C O R'' (F.frameProd O.sort z η) =
      regAlgProd (frobRegAlg R'') (numBridge F G Mx C O R'' z) (numBridge F G Mx C O R'' η) :=
  bridge_prod_reg (numChain F G Mx C O R'') (A := frobRegAlg R'') rfl z η

theorem numBridge_eq_iff (z η : F.Tup O.sort → ℂ) :
    numBridge F G Mx C O R'' z = numBridge F G Mx C O R'' η ↔
      F.regularProjectionOn O.sort *ᵥ z = F.regularProjectionOn O.sort *ᵥ η :=
  bridge_eq_iff (numChain F G Mx C O R'') z η

/-- **`K^* K` is a nonzero multiple of the identity.** -/
theorem numBridge_iso :
    (numChain F G Mx C O R'').Kᴴ * (numChain F G Mx C O R'').K = (numChain F G Mx C O R'').c • 1 ∧
      (numChain F G Mx C O R'').c ≠ 0 :=
  ⟨(numChain F G Mx C O R'').iso, (numChain F G Mx C O R'').c_ne⟩

theorem leftMulR_numBridge (z : F.Tup O.sort → ℂ) :
    leftMulR (frobRegAlg R'') (numBridge F G Mx C O R'' z) * (numChain F G Mx C O R'').K =
      (numChain F G Mx C O R'').K * mulLeft (F.compMulOf O.sort O.res.ι) (O.res.ιᴴ *ᵥ z) :=
  leftMulR_bridge (numChain F G Mx C O R'') (A := frobRegAlg R'') rfl z

theorem rightMulR_numBridge (z : F.Tup O.sort → ℂ) :
    rightMulR (frobRegAlg R'') (numBridge F G Mx C O R'' z) * (numChain F G Mx C O R'').K =
      (numChain F G Mx C O R'').K * mulRight (F.compMulOf O.sort O.res.ι) (O.res.ιᴴ *ᵥ z) :=
  rightMulR_bridge (numChain F G Mx C O R'') (A := frobRegAlg R'') rfl z

/-- **The passage of `𝒩` through a carrier is tied by `K` to the compressed passage of the old frame** (Lemmas 13.19
and 15.17). -/
theorem frobRefPass_tie {Y : Type} [Fintype Y] [DecidableEq Y] (V : F.Carrier Y) (W : (F.toFrob.sum G Mx).Carrier Y)
    (hW : ∀ c, W.pass (Sum.inl c) = V.pass c) :
    Tie (numChain F G Mx C O R'').K (frobRefPass R'' W).c (F.compPass V O.sort O.res.ι) :=
  FrameChain.frameChainOf_pass F G Mx C O R'' V W hW

end Chain

/-! ### At the shores -/

section Shore

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  (M : pair.ShoreMatrices C finite S.charts)

/-- **The family of the coarse label wires at the shores is the outer family of the support pair.** -/
theorem shoreFamily_eq_outer : shoreFamily M = S.outer := rfl

variable {τ : Type} [Fintype τ] [DecidableEq τ] (G : FrobCodeFamily τ) (Mx : FrobMixedCrossing S.outer.toFrob G)
  (Cd : (S.outer.toFrob.sum G Mx).Coords) (O : OuterOpening S.outer) {k' : ℕ} (R'' : Cd.FrameResolution k')

/-- **An element of the numberings whose image is central in `𝒩` is central in the list algebra**
(Lemma 15.72(iii)). -/
theorem listCentral_of_numBridge_central {z : (shoreFamily M).Tup O.sort → ℂ}
    (hz : S.outer.regularProjectionOn O.sort *ᵥ z = z)
    (hc : RegAlgCentral (frobRegAlg R'') (numBridge S.outer G Mx Cd O R'' z)) :
    ListCentral M O.sort z :=
  fun η => frameProd_comm_of_regCentral (numChain S.outer G Mx Cd O R'') (A := frobRegAlg R'') rfl hz hc η

end Shore

end SymPlGH.Paper.Section15Steps
