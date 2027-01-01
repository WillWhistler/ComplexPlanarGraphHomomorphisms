module

public import SymPlGH.Evaluation.Odd.Record.ChainStrandPassages
public import SymPlGH.Evaluation.Odd.Record.Lift.LiftFusedSupports
public import SymPlGH.Evaluation.Odd.Record.Lift.LiftSupportReadings
public import SymPlGH.Evaluation.Odd.Fine.OpenedDualUnitary
public import SymPlGH.Evaluation.Odd.Fine.ShoreHostOpen
public import SymPlGH.Evaluation.Odd.Chains.BimSplitDual
public import SymPlGH.Evaluation.Odd.Record.Lift.LiftWireChargedCup
public import SymPlGH.Evaluation.Odd.Record.Fused.FusedSlotTies
public import SymPlGH.Evaluation.Frames.CarrierHom
public import SymPlGH.Evaluation.Frames.CoordCategory
public import SymPlGH.Evaluation.Odd.Record.ChargedFrame
public import SymPlGH.Evaluation.Odd.Record.ChargedBent
public import SymPlGH.Evaluation.Odd.Detectors.Alpha.NestedCup
public import SymPlGH.Evaluation.Odd.Fine.OpenedHom
public import SymPlGH.Evaluation.Odd.Fine.HostOpened
public import SymPlGH.Evaluation.Odd.Fine.EndIso
public import SymPlGH.Evaluation.Odd.Structure.AlgebraChartR

@[expose] public section

attribute [local simp] Function.swap

/-!
# The passages of the strands of the chains through the letters of the fused charged datum with a wire adjoined
(Section 11)

Lemma 15.16 (the wire `V = l(s, −e)` with its dual `l(s, e)`; the fused letters, the pairs
`l(t, e) l(t, −e)` of the two shores; the passage of such a word through `C` is the cable of the fine
passages), Section 15 (one wire `W`, with the same seed and duality at both shores; `Wᵛ :=
F(Vᵛ)`, the genuine dual; the source `U = q^(−1/2) H : V_(R,−1) → V_(L,1)`), Lemma 15.16 (the chains and their genuine
mates), Lemma 15.16 (the passages through every independent word in `W` and `Wᵛ`, defined by the
chains).

* `ChainData.OnWire`: the wire of the chains is the genuine dual pair of an object `L` up to unitaries `ψ : L → W`,
  `ψᵛ : Lᵛ → Wᵛ`, which carry the genuine evaluation and coevaluation of `L` to the cup and the cap of the chains.
* `ChargedInputData.basicLetter`, `basicCarrier`: the four letters, the wire `l(t, −e)` and its dual `l(t, e)` at the
  two shores `t` (`e = 1` on the shore `true`, `e = −1` on the shore `false`), with their carriers; `basicPass`: the
  component passes the four carriers, those of the shore `s` by hypothesis and those of the other shore through the
  source `U` at grade one and its conjugate at grade `N − 1` (Section 15 and Lemma 15.16, with the source
  identification).
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Chains.ChainData

open CategoryTheory MonoidalCategory SymPlGH.Evaluation.Odd.Structure

variable {K' : Type} [Ring K'] [Algebra ℂ K'] [StarRing K'] {Fo : RefFrobenius K'}
  {act : ActualClass (BimCat.bimMonoidalDagger (F := Fo))}

/-- **The wire of the chains is the genuine dual pair of an object, up to unitaries** (Section 15: one wire `W`, with
the same seed and duality at both shores, `Wᵛ := F(Vᵛ)` the genuine dual): unitaries `ψ : L → W` and
`ψᵛ : Lᵛ → Wᵛ` carrying the adjoint of the genuine evaluation of `L` to the cup of the chains and the genuine
coevaluation of `L` to the adjoint of their cap. -/
structure OnWire (CD : ChainData (BimCat.bimMonoidalDagger (F := Fo)) act) (L : BimCat Fo) where
  /-- The identification of `L` with the wire. -/
  ψ : L ⟶ CD.W
  /-- The identification of the genuine dual of `L` with the dual wire. -/
  ψd : BimCat.dualObj L ⟶ CD.Wd
  ψ_iso : ψ ≫ BimCat.adj ψ = 𝟙 L
  ψ_coiso : BimCat.adj ψ ≫ ψ = 𝟙 CD.W
  ψd_iso : ψd ≫ BimCat.adj ψd = 𝟙 (BimCat.dualObj L)
  ψd_coiso : BimCat.adj ψd ≫ ψd = 𝟙 CD.Wd
  /-- The cup of the chains is the adjoint of the genuine evaluation of `L`. -/
  cup_eq : BimCat.adj L.dualEv ≫ (ψd ⊗ₘ ψ) = CD.cup
  /-- The adjoint of the cap of the chains is the genuine coevaluation of `L`. -/
  cap_eq : L.dualCoev ≫ (ψ ⊗ₘ ψd) = BimCat.adj CD.cap

end SymPlGH.Evaluation.Odd.Chains.ChainData

namespace SymPlGH.Evaluation.Odd.Structure.Passage

open CategoryTheory MonoidalCategory

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C}

end SymPlGH.Evaluation.Odd.Structure.Passage

namespace SymPlGH.Evaluation.Odd.Record.RecordDatum.OpeningWireFamily.StrandBasicPassages

open CategoryTheory MonoidalCategory SymPlGH.Evaluation.Odd.Chains SymPlGH.Evaluation.Odd.Chains.BimCat
  SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Detectors

end SymPlGH.Evaluation.Odd.Record.RecordDatum.OpeningWireFamily.StrandBasicPassages

namespace SymPlGH.Evaluation.Odd.Record.RecordDatum.OpeningWireFamily

open CategoryTheory MonoidalCategory SymPlGH.Evaluation.Odd.Chains SymPlGH.Evaluation.Odd.Chains.BimCat
  SymPlGH.Evaluation.Odd.Detectors
open PlanarCounting.Statement (ExactFieldPresentation)

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}
  {K' : Type} [Ring K'] [Algebra ℂ K'] [StarRing K'] {Fo : RefFrobenius K'}
  {π : R.refAlgebra laws →⋆ₐ[ℂ] K'} {Ps : PullSupport (R.refFrobenius laws) Fo π}
  {Wf : OpeningWireFamily laws π Ps} {p : ℕ} {base : Fin p → Fin R.letters} {ic : Fin R.letters → Wf.ι}

/-- **The cup of a pair read on the words**: the chain cup followed by the identifications of the two chain words
with words in the objects. -/
def cupState {ω : Type} {Y : ω → BimCat Fo} {word : Fin R.letters → List ω}
    (φ : ∀ c, Wf.chainWord [ic c] ⟶ basicWord Y (word c))
    (κ : ∀ c : Fin p, Wf.chainWord [] ⟶ Wf.chainWord [ic (base c)] ⊗ Wf.chainWord [ic (R.dual (base c))])
    (c : Fin p) : Wf.chainWord [] ⟶ basicWord Y (word (base c)) ⊗ basicWord Y (word (R.dual (base c))) :=
  κ c ≫ (φ (base c) ⊗ₘ φ (R.dual (base c)))

end SymPlGH.Evaluation.Odd.Record.RecordDatum.OpeningWireFamily

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Chains SymPlGH.Evaluation.Odd.Structure
open PlanarCounting.Statement (ExactFieldPresentation)

section AdjoinDual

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

end AdjoinDual

end SymPlGH.Evaluation.Odd.Record

namespace SymPlGH.Evaluation.Odd.Record.ChargedInputData

open CategoryTheory MonoidalCategory Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Chains
  SymPlGH.Evaluation.Odd.Structure

section Basic

variable {qP : ℕ} (period : ℕ) [NeZero period] {σ : Type} [Fintype σ] [DecidableEq σ] {F : CodeFamily σ}
  (V W : ℕ → F.Carrier (Fin qP))

/-- **The four basic letters** (Lemma 15.16): at each shore `t` the wire letter `l(t, −e)` (`false`) and its dual
`l(t, e)` (`true`): `l(L, 1)` and `l(L, −1)` on the left shore, `l(R, −1)` and `l(R, 1)` on the right shore. -/
def basicLetter (x : Bool × Bool) : Fin (Charged.dLetters period) :=
  cond x.2 (Charged.ddual period (Charged.dletter period x.1 (ExpansionTable.pairDegV period x.1)))
    (Charged.dletter period x.1 (ExpansionTable.pairDegV period x.1))

/-- The carrier of a basic letter. -/
abbrev basicCarrier (x : Bool × Bool) : F.Carrier (Fin qP) := chargedDCarrier period V W (basicLetter period x)

/-- The carrier of a left letter is the left carrier at its charge. -/
theorem chargedCarrier_letter_false (u : ZMod period) :
    chargedCarrier period V W (Charged.letter period false u) = W u.val := by
  simp [chargedCarrier, Charged.letterEquiv_letter]

/-- The carrier of a right letter is the right carrier at the grade of its charge. -/
theorem chargedCarrier_letter_true (u : ZMod period) :
    chargedCarrier period V W (Charged.letter period true u) = V (Charged.grade period u) := by
  simp [chargedCarrier, Charged.letterEquiv_letter]

/-- The value of `-1` in `ZMod period` is `period - 1`. -/
alias zmod_val_neg_one := SymPlGH.Evaluation.Odd.Record.Charged.negOne_val

/-- The value of `1` in `ZMod period` is `1` for `period > 1`. -/
theorem zmod_val_one (hper : 1 < period) : ((1 : ZMod period)).val = 1 := by
  have : Fact (1 < period) := ⟨hper⟩
  exact ZMod.val_one period

/-- `L₁`: the carrier of the wire letter `l(L, 1)` is the left carrier of grade one. -/
theorem basicCarrier_L1 (hper : 1 < period) : basicCarrier period V W (false, false) = W 1 := by
  rw [basicCarrier, basicLetter, Bool.cond_false, chargedDCarrier_dletter,
    show ExpansionTable.pairDegV period false = Degree.one from rfl, Degree.charge_one, chargedCarrier_letter_false,
    zmod_val_one period hper]

/-- `Lᵛ`: the carrier of the dual letter `l(L, −1)` is the left carrier of grade `N − 1`. -/
theorem basicCarrier_Lv : basicCarrier period V W (false, true) = W (period - 1) := by
  rw [basicCarrier, basicLetter, Bool.cond_true, dual_letter, ExpansionTable.neg_pairDegV, chargedDCarrier_dletter,
    show ExpansionTable.pairDeg period false = Degree.negOne from rfl, Degree.charge_negOne,
    chargedCarrier_letter_false, zmod_val_neg_one]

/-- `R₁`: the carrier of the wire letter `l(R, −1)` is the right carrier of grade one. -/
theorem basicCarrier_R1 (hper : 1 < period) : basicCarrier period V W (true, false) = V 1 := by
  rw [basicCarrier, basicLetter, Bool.cond_false, chargedDCarrier_dletter,
    show ExpansionTable.pairDegV period true = Degree.negOne from rfl, Degree.charge_negOne,
    chargedCarrier_letter_true, Charged.grade, neg_neg, zmod_val_one period hper]

/-- `Rᵛ`: the carrier of the dual letter `l(R, 1)` is the right carrier of grade `N − 1`. -/
theorem basicCarrier_Rv : basicCarrier period V W (true, true) = V (period - 1) := by
  rw [basicCarrier, basicLetter, Bool.cond_true, dual_letter, ExpansionTable.neg_pairDegV, chargedDCarrier_dletter,
    show ExpansionTable.pairDeg period true = Degree.one from rfl, Degree.charge_one, chargedCarrier_letter_true,
    Charged.grade, zmod_val_neg_one]

variable {period V W} {U : Matrix (Fin qP) (Fin qP) ℂ}

/-- **The source at grade one is a map of the basic carriers** `R₁ → L₁` (for Theorem 11.1). -/
theorem basicHom_one (hper : 1 < period) (h₁ : Carrier.Hom (V 1) (W 1) U) :
    Carrier.Hom (basicCarrier period V W (true, false)) (basicCarrier period V W (false, false)) U := by
  rw [basicCarrier_R1 period V W hper, basicCarrier_L1 period V W hper]
  exact h₁

/-- **The conjugate source at grade `N − 1` is a map of the basic carriers** `Rᵛ → Lᵛ` (for Theorem 11.1). -/
theorem basicHom_neg (h₂ : Carrier.Hom (V (period - 1)) (W (period - 1)) (U.map star)) :
    Carrier.Hom (basicCarrier period V W (true, true)) (basicCarrier period V W (false, true)) (U.map star) := by
  rw [basicCarrier_Rv period V W, basicCarrier_Lv period V W]
  exact h₂

variable {n : ℕ} {sort : Fin (n + 2) → σ} {k : ℕ} (R : F.SlotResolution sort k) {r : ℕ}
  {Vc : Matrix (Fin k) (Fin r) ℂ}

end Basic

section Opened

variable {σ : Type} [Fintype σ] [DecidableEq σ] {F : CodeFamily σ} {n : ℕ} {sort : Fin (n + 2) → σ} {k : ℕ}
  (R : F.SlotResolution sort k) {r : ℕ} {Vc : Matrix (Fin k) (Fin r) ℂ} (hV : CornerData R.refAlg Vc)
  (hp : Vc * Vcᴴ ∈ R.refAlg) {Y Z : Type} [Fintype Y] [DecidableEq Y] [Fintype Z] [DecidableEq Z]
  {P : F.Carrier Y} {Q : F.Carrier Z}

/-- **The opening of a unitary map of carriers** (Lemma 13.19): an isomorphism of the opened carriers, with the opening
of the adjoint map as its inverse. -/
def carrierUnitaryIso {M : Matrix Z Y ℂ} (hM : Carrier.Hom P Q M) (iso : Mᴴ * M = 1) (coiso : M * Mᴴ = 1)
    (pP : CPass R Vc P) (pQ : CPass R Vc Q) : FO R hV hp P pP ≅ FO R hV hp Q pQ where
  hom := carrierHom R hV hp hM pP pQ
  inv := carrierHom R hV hp hM.adjoint pQ pP
  hom_inv_id := by
    rw [carrierHom_comp, carrierHom_congr R hV hp _ (Carrier.Hom.id P) iso, carrierHom_id]
  inv_hom_id := by
    rw [carrierHom_comp, carrierHom_congr R hV hp _ (Carrier.Hom.id Q) coiso, carrierHom_id]

/-! ### Unitary isomorphisms of bimodules -/

section UnitaryIso

variable {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] {Fb : RefFrobenius K}

end UnitaryIso

end Opened

section Fused

open RecordDatum SymPlGH.TwoSorted SymPlGH.Evaluation.Odd.Detectors

variable {qP : ℕ} {Pq : Presentation qP qP} {Rp : ResiduePalette Pq} {D : FramedProductData Pq Rp} {period : ℕ}
  [NeZero period] {σ : Type} [Fintype σ] [DecidableEq σ] {F : CodeFamily σ} {n : ℕ} {sort : Fin (n + 2) → σ}
  {k : ℕ} {R : F.SlotResolution sort k} {V W : ℕ → F.Carrier (Fin qP)} {letterSort : Fin (2 * period) → σ}
  {rd : ∀ a, F.Reader (chargedCarrier period V W a) (letterSort a)}
  (X : ChargedInputData D period R V W letterSort rd) (srt : Fin 2 → X.base.sorts)
  (reader : ∀ k, Fin (X.base.slots (srt k)) →
    Matrix (Fin X.base.rdim × WordIdx X.base.letterDim (X.pairOf k))
      (Fin X.base.rdim × WordIdx X.base.letterDim (X.pairOf k)) X.L.K)
  (hR : ((X.pairGrouping srt reader).fuseData).ReaderLaws) (s : Bool)
  {r : ℕ} {Vc : Matrix (Fin k) (Fin r) ℂ} (hV : CornerData R.refAlg Vc) (hp : Vc * Vcᴴ ∈ R.refAlg)
  (pass : ∀ j, PassesCarrier (F.compMulOf sort R.ι) R.unitCol
    (F.compPass ((pairCarrier period V W j).ofEquiv ((X.pairGrouping srt reader).fuseData.coord j)) sort R.ι)
    (Vc * Vcᴴ))
  (passV : PassesCarrier (F.compMulOf sort R.ι) R.unitCol
    (F.compPass (chargedDCarrier period V W (Charged.dletter period s (ExpansionTable.pairDegV period s))) sort R.ι)
    (Vc * Vcᴴ))
  (passVd : PassesCarrier (F.compMulOf sort R.ι) R.unitCol
    (F.compPass
      (chargedDCarrier period V W (Charged.ddual period (Charged.dletter period s (ExpansionTable.pairDegV period s))))
      sort R.ι)
    (Vc * Vcᴴ))
  (cp : ∀ x, CPass R Vc (basicCarrier period V W x))

/-- **The opened basic letters** at a component passing the four basic carriers. -/
abbrev basicObj (x : Bool × Bool) : BimCat (cornerRefFrobenius hV) := FO R hV hp (basicCarrier period V W x) (cp x)

/-- **The words of the letters in the basic letters** (Lemma 15.16): the wire `l(s, −e)`, its dual `l(s, e)`, and at
the fused letter `j` the pair `l(t, e) l(t, −e)` of its shore `t`. -/
def shoreWord : Fin ((X.fused srt reader).letters + 2) → List (Bool × Bool) :=
  Fin.cases [(s, false)] (Fin.cases [(s, true)] fun j : Fin 2 => [(decide (j = 1), true), (decide (j = 1), false)])

section Ident

variable (hcapL : Carrier.Hom ((basicCarrier period V W (false, true)).tensor (basicCarrier period V W (false, false)))
    (Carrier.unitC F) (Carrier.onesRow (Fin qP) * (coordinateCopy (C := Fin qP))ᴴ))
  (hcupL : Carrier.Hom (Carrier.unitC F)
    ((basicCarrier period V W (false, false)).tensor (basicCarrier period V W (false, true)))
    (coordinateCopy (C := Fin qP) * (Carrier.onesRow (Fin qP))ᴴ))

/-- **The unitary identification of the genuine dual of `L₁` with `Lᵛ`** (Lemma 13.19 and
Section 15: `Wᵛ := F(Vᵛ)`): the
unitary part of the canonical isomorphism, for the coordinate cup and cap of the pair. -/
abbrev dualL : BimCat.dualObj (basicObj hV hp cp (false, false)) ⟶ basicObj hV hp cp (false, true) :=
  dualCarrierHom R hV hp (basicCarrier period V W (false, false)) (basicCarrier period V W (false, true)) hcapL hcupL
    (cp _) (cp _) (passesCarrier_unitC R hV hp) (passesCarrier_tensor R hV hp _ _ (cp _) (cp _))
    (passesCarrier_tensor R hV hp _ _ (cp _) (cp _))
    (passesCarrier_tensor R hV hp _ _ (passesCarrier_unitC R hV hp) (cp _))
    (passesCarrier_tensor R hV hp _ _ (cp _) (passesCarrier_unitC R hV hp))
    (passesCarrier_tensor R hV hp _ _ (passesCarrier_unitC R hV hp) (cp _))
    (passesCarrier_tensor R hV hp _ _ (cp _) (passesCarrier_unitC R hV hp))
    (passesCarrier_tensor R hV hp _ _ (passesCarrier_tensor R hV hp _ _ (cp _) (cp _)) (cp _))
    (passesCarrier_tensor R hV hp _ _ (cp _) (passesCarrier_tensor R hV hp _ _ (cp _) (cp _)))
    (passesCarrier_tensor R hV hp _ _ (passesCarrier_tensor R hV hp _ _ (cp _) (cp _)) (cp _))
    (passesCarrier_tensor R hV hp _ _ (cp _) (passesCarrier_tensor R hV hp _ _ (cp _) (cp _)))
    copy_snake_left copy_snake_right

variable {U : Matrix (Fin qP) (Fin qP) ℂ} (hper : 1 < period) (h₁ : Carrier.Hom (V 1) (W 1) U)
  (h₂ : Carrier.Hom (V (period - 1)) (W (period - 1)) (U.map star)) (hU : Uᴴ * U = 1 ∧ U * Uᴴ = 1)

/-- The conjugate transpose of the entrywise conjugate is the entrywise conjugate of the conjugate
transpose. -/
theorem conjTranspose_map_star_eq (A : Matrix (Fin qP) (Fin qP) ℂ) : (A.map star)ᴴ = (Aᴴ).map star := by
  ext i j
  simp [conjTranspose_apply]

include hcupL hper h₁ h₂ hU in
/-- The coordinate cup of `R₁ Rᵛ`, carried from that of `L₁ Lᵛ` by the adjoint sources. -/
theorem hcup_r : Carrier.Hom (Carrier.unitC F)
    ((basicCarrier period V W (true, false)).tensor (basicCarrier period V W (true, true)))
    (coordinateCopy (C := Fin qP) * (Carrier.onesRow (Fin qP))ᴴ) := by
  have h := hcupL.comp ((basicHom_one hper h₁).adjoint.kron (basicHom_neg h₂).adjoint)
  rwa [conjTranspose_map_star_eq, ← Matrix.mul_assoc,
    kron_star_copy_ones _ (by rw [conjTranspose_conjTranspose]; exact hU.1)] at h

variable {act : ActualClass (BimCat.bimMonoidalDagger (F := cornerRefFrobenius hV))}
  (CD : ChainData (BimCat.bimMonoidalDagger (F := cornerRefFrobenius hV)) act)
  (hCD : CD.OnWire (basicObj hV hp cp (false, false)))

variable (v : ∀ q, (CD.side q).probe.obj ⟶ (CD.side q).probe.obj)
  (hv : ∀ q b, ObjNatural ((CD.side q).letterPassage b) ((CD.side q).letterPassage b) (v q))
  (τ : (CD.side false).probe.obj ⊗ (CD.side true).probe.obj ⟶ (CD.side true).probe.obj ⊗ (CD.side false).probe.obj)
  (hτ : ∀ b, ObjNatural (((CD.side false).letterPassage b).tensorLeft ((CD.side true).letterPassage b))
    (((CD.side true).letterPassage b).tensorLeft ((CD.side false).letterPassage b)) τ)

end Ident

end Fused

end SymPlGH.Evaluation.Odd.Record.ChargedInputData
