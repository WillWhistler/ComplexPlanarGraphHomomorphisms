module

public import SymPlGH.Evaluation.Odd.Record.Wire.WireTies
public import SymPlGH.Evaluation.Odd.Record.Wire.WireDatum
public import SymPlGH.Evaluation.Odd.Record.Lift.LiftRealizeLaws
public import SymPlGH.Evaluation.Odd.Record.Support.SupportGens
public import SymPlGH.Evaluation.Odd.Fine.WordPassing
public import SymPlGH.Evaluation.Odd.Record.Slot.SlotPassTie

/-!
# The chain cups and products of the support letters, read on the record

Lemmas 13.19, 15.16 and 15.17.

Let `R₀` be a record datum whose product, unit and passages are those of a slot resolution and of carriers of its
code family (the ties of the member frame: the record datum on old letters, `oldRecord_hm`, `oldRecord_hη`,
`oldRecord_hpass`, and the fused charged datum, `datum_mul_tie`, `ComplexRecordData.emb_unit`, `fused_passage_emb`),
with wire letters whose passages are those of two more carriers. At a component passing the carriers, the opened
carriers of all letters of `R₀` and of the two wire letters are letters with wires into `R₀` with the wire letters
adjoined (`supportFamily`), indexed so that every letter is the letter of its index (`supportIdx`).

* The chain cup at a letter is the opening at the corner of the record cup read on the carriers, through the seed of
  the unit carrier and the comparison of the openings of the pair (`chainMapNilPair`, `cupChain`); its reading is the
  cut by the support of the opened cup (`creal_chainMapNilPair`). So the cups of the chain laws of the lifts are
  readings of chain cups (`supportCupRead`).
* The chain cap at a letter is the opening at the corner of the record cap, read in the same way (`chainMapPairNil`,
  `capChain`, `creal_chainMapPairNil`, `supportCapRead`).
* The chain product at a piece is `1 ⊗ ε ⊗ 1` on the doubled pair of its letter, with `ε` the chain cap of the letter
  (`supportMuls`). The product of a letter algebra is `1 ⊗ cap ⊗ 1` on the opened words (`openedHom_letterMul`), and
  the reading of `1 ⊗ ε ⊗ 1` is `1 ⊗ Y ⊗ 1` cut by the support when the reading of `ε` is `Y` cut by the support
  (`OpeningWireFamily.creal_ctw_mid`: the support passes the first part of the word). So the products of the chain laws
  of the lifts are readings of chain products (`OpeningWireFamily.mulRead_of_capRead`, `supportMulRead`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Odd.Fine SymPlGH.Even.Record SymPlGH.Evaluation.Odd.Chains
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped Kronecker

namespace RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L} (laws : R.Laws)
  {m : Matrix R.Reg (R.Reg × R.Reg) ℂ} {η : Matrix R.Reg Unit ℂ}
  {lawsC : SpecialDaggerFrobeniusMatrix m η 1}
  {r : ℕ} {V : Matrix R.Reg (Fin r) ℂ} {hV : CornerData (regularAlg m lawsC) V}
  {hp : V * Vᴴ ∈ regularAlg m lawsC} {std : ∀ a, (ηᴴ * a) () () = (frobeniusLeftAction m a).trace}
  (hm : ∀ i a b, L.complexEmbedding (R.mul i (a, b)) = m i (a, b))
  {ι : Type} {D : ι → OpenedCarrierData lawsC std hV hp} {w : ι → Fin R.letters}
  {e : ∀ i, Fin (R.letterDim (w i)) ≃ (D i).Y}
  (hpass : ∀ i y' v u y, L.complexEmbedding (R.passage (w i) (y', v) (u, y)) = (D i).c (e i y', v) (u, e i y))
  (hη : ∀ i, η i () = R.unitVecC i) (hπ : Function.Surjective (openingStarHom laws lawsC hm hV))

/-- **The chain map of a natural map from the empty word to a pair word**: the opening at the corner of the map read
on the carriers, through the seed of an opened carrier with one coordinate and the comparison of the openings of the
pair, on the tensor product of the chain words of the two letters. -/
def chainMapNilPair (i j : ι) {Du : OpenedCarrierData lawsC std hV hp} (hcard : Fintype.card Du.Y = 1)
    {wu : Matrix Du.Y Unit ℂ} (hw : Du.PassesLiterally wu) (hn : (wuᴴ * wu) () () = 1)
    (eu : WordIdx R.letterDim [] ≃ Du.Y) (hlit : ∀ s t, Du.c (eu (), s) (t, eu ()) = if s = t then 1 else 0)
    (c₃ : Matrix (((D i).Y × (D j).Y) × R.Reg) (R.Reg × ((D i).Y × (D j).Y)) ℂ)
    (hc : c₃ = successiveCarrierPassage (D i).c (D j).c)
    (passMul : ∀ y' v x y'' y, ∑ t, c₃ (y', v) (t, y) * m t (x, y'') =
      ∑ y₁, ∑ s, ∑ t, c₃ (y₁, s) (y'', y) * c₃ (y', t) (x, y₁) * m v (t, s))
    (pass : PassesCarrier m η c₃ (V * Vᴴ))
    (g : Matrix (WordIdx R.letterDim [w i, w j]) (WordIdx R.letterDim []) L.K)
    (hg : ∀ (q : WordIdx R.letterDim [w i, w j] × R.Reg) (p : R.Reg × WordIdx R.letterDim []),
      ∑ x, (wordPassage (R.refPassage laws) [w i, w j]).c q (p.1, x) * g x p.2 =
        ∑ y, g q.1 y * (wordPassage (R.refPassage laws) []).c (y, q.2) p) :
    (openingWireFamily laws lawsC hm D w e hpass hη).chainWord [] ⟶
      (openingWireFamily laws lawsC hm D w e hpass hη).chainWord [i] ⊗
        (openingWireFamily laws lawsC hm D w e hpass hη).chainWord [j] :=
  ((nilIso laws hm hpass hη hcard hw hn).hom ≫
    OpenedCarrierData.openedHom (D₁ := Du) (D₂ := OpenedCarrierData.tensor (D i) (D j) c₃ hc passMul pass)
      ((g.map L.complexEmbedding).submatrix (pairWordEquiv i j).symm eu.symm)
      (passNatural_of_record laws (wordTie_nil laws eu hlit) (pair_tie laws hpass i j c₃ hc passMul pass) g hg) ≫
    (pairIso laws hm hpass hη i j c₃ hc passMul pass).inv) ≫
  ((openingWireFamily laws lawsC hm D w e hpass hη).chainWordAppend [i] [j]).hom

/-- **The chain map of a natural map from a pair word to the empty word**: the opening at the corner of the map read on
the carriers, through the comparison of the openings of the pair and the seed of an opened carrier with one
coordinate. -/
def chainMapPairNil (i j : ι) {Du : OpenedCarrierData lawsC std hV hp} (hcard : Fintype.card Du.Y = 1)
    {wu : Matrix Du.Y Unit ℂ} (hw : Du.PassesLiterally wu) (hn : (wuᴴ * wu) () () = 1)
    (eu : WordIdx R.letterDim [] ≃ Du.Y) (hlit : ∀ s t, Du.c (eu (), s) (t, eu ()) = if s = t then 1 else 0)
    (c₃ : Matrix (((D i).Y × (D j).Y) × R.Reg) (R.Reg × ((D i).Y × (D j).Y)) ℂ)
    (hc : c₃ = successiveCarrierPassage (D i).c (D j).c)
    (passMul : ∀ y' v x y'' y, ∑ t, c₃ (y', v) (t, y) * m t (x, y'') =
      ∑ y₁, ∑ s, ∑ t, c₃ (y₁, s) (y'', y) * c₃ (y', t) (x, y₁) * m v (t, s))
    (pass : PassesCarrier m η c₃ (V * Vᴴ))
    (g : Matrix (WordIdx R.letterDim []) (WordIdx R.letterDim [w i, w j]) L.K)
    (hg : ∀ (q : WordIdx R.letterDim [] × R.Reg) (p : R.Reg × WordIdx R.letterDim [w i, w j]),
      ∑ x, (wordPassage (R.refPassage laws) []).c q (p.1, x) * g x p.2 =
        ∑ y, g q.1 y * (wordPassage (R.refPassage laws) [w i, w j]).c (y, q.2) p) :
    (openingWireFamily laws lawsC hm D w e hpass hη).chainWord [i, j] ⟶
      (openingWireFamily laws lawsC hm D w e hpass hη).chainWord [] :=
  (pairIso laws hm hpass hη i j c₃ hc passMul pass).hom ≫
    OpenedCarrierData.openedHom (D₁ := OpenedCarrierData.tensor (D i) (D j) c₃ hc passMul pass) (D₂ := Du)
      ((g.map L.complexEmbedding).submatrix eu.symm (pairWordEquiv i j).symm)
      (passNatural_of_record laws (pair_tie laws hpass i j c₃ hc passMul pass) (wordTie_nil laws eu hlit) g hg) ≫
    (nilIso laws hm hpass hη hcard hw hn).inv

/-- **The left action of the support on a concatenation is its left action on the first word.** -/
theorem ptmap_unitLeft_id (z : 𝟙_ (BimCat (R.refFrobenius laws)) ⟶ 𝟙_ _) (u₁ u₂ : List (Fin R.letters)) :
    ptmap laws (unitLeft z (R.openedObj laws u₁)) (𝟙 (R.openedObj laws u₂)) =
      unitLeft z (R.openedObj laws (u₁ ++ u₂)) := by
  have hnat : unitLeft z (R.openedObj laws u₁ ⊗ R.openedObj laws u₂) ≫ (R.openedTensorIso laws u₁ u₂).hom =
      (R.openedTensorIso laws u₁ u₂).hom ≫ unitLeft z (R.openedObj laws (u₁ ++ u₂)) :=
    unitLeft_natural z (R.openedTensorIso laws u₁ u₂).hom
  unfold ptmap
  rw [MonoidalCategory.tensorHom_id, unitLeft_whiskerRight, hnat, Iso.inv_hom_id_assoc]

namespace OpeningWireFamily

variable {laws} {K' : Type} [Ring K'] [Algebra ℂ K'] [StarRing K'] {Fo : RefFrobenius K'}
  {π : R.refAlgebra laws →⋆ₐ[ℂ] K'} {P : PullSupport (R.refFrobenius laws) Fo π}
  (Wf : OpeningWireFamily laws π P) (hπ' : Function.Surjective π) (hpp : P.p * P.p = P.p)

end OpeningWireFamily

end RecordDatum

section Adjoin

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

/-- The opened carriers of the letters of a datum tied to the carriers of a slot resolution, and of the two wire
letters. -/
def tiedWireCarriers :
    Fin R₀.letters ⊕ Bool → OpenedCarrierData Rs.specialDaggerFrobenius Rs.unitValue_eq_leftTrace hV hp
  | .inl b => carrierData Rs (carrier b) hV hp (pass b)
  | .inr false => carrierData Rs carrierV hV hp passV
  | .inr true => carrierData Rs carrierVd hV hp passVd

variable (R₀) in
/-- The letters of the datum with the wire letters adjoined, indexed by the letters of the datum and the two wire
letters. -/
def tiedWireLetters : Fin R₀.letters ⊕ Bool → Fin (R₀.letters + 2)
  | .inl b => wemb (R := R₀) b
  | .inr false => wire (R := R₀)
  | .inr true => wireDual (R := R₀)

/-- The identifications of the letter dimensions with the index types of the opened carriers. -/
def tiedWireEquiv : ∀ j : Fin R₀.letters ⊕ Bool,
    Fin ((R₀.adjoinWire W).letterDim (tiedWireLetters R₀ j)) ≃
      (tiedWireCarriers hV hp pass carrierV carrierVd passV passVd j).Y
  | .inl _ => Equiv.refl _
  | .inr false => Equiv.refl _
  | .inr true => Equiv.refl _

include hpassC hpassV hpassVd in
/-- The passages of the datum with the wire letters adjoined, read in `ℂ`, are the compressed passages of the
carriers. -/
theorem tiedWire_hpass : ∀ j y' v u y, L.complexEmbedding
      ((R₀.adjoinWire W).passage (tiedWireLetters R₀ j) (y', v) (u, y)) =
    (tiedWireCarriers hV hp pass carrierV carrierVd passV passVd j).c
      (tiedWireEquiv hV hp pass carrierV carrierVd passV passVd j y', v)
      (u, tiedWireEquiv hV hp pass carrierV carrierVd passV passVd j y)
  | .inl b, y', v, u, y => hpassC b y' v u y
  | .inr false, y', v, u, y => hpassV y' v u y
  | .inr true, y', v, u, y => hpassVd y' v u y

/-- **The opened carriers of all letters and of the two wire letters, with their wires** (Lemma 15.17): at a
datum whose product, unit and passages are those of a slot resolution and of carriers of its code family (the ties
of the member frame), the opened carriers passing a component are letters with wires into the datum with the wire
letters adjoined. -/
def supportFamily :
    OpeningWireFamily (adjoinWire_laws laws hW)
      (openingStarHom (adjoinWire_laws laws hW) Rs.specialDaggerFrobenius hm hV)
      (openingSupport (adjoinWire_laws laws hW) Rs.specialDaggerFrobenius hm hV hp) :=
  openingWireFamily (adjoinWire_laws laws hW) Rs.specialDaggerFrobenius hm
    (tiedWireCarriers hV hp pass carrierV carrierVd passV passVd) (tiedWireLetters R₀)
    (tiedWireEquiv hV hp pass carrierV carrierVd passV passVd)
    (tiedWire_hpass hpassC hV hp pass carrierV carrierVd passV passVd hpassV hpassVd) hη

/-- The index among the opened carriers of a letter of the datum with the wire letters adjoined. -/
def supportIdx {N : ℕ} : Fin (N + 2) → Fin N ⊕ Bool :=
  Fin.cases (.inr false) (Fin.cases (.inr true) Sum.inl)

/-- Every letter is the letter of its index. -/
theorem supportIdx_letter (c : Fin (R₀.letters + 2)) :
    (supportFamily laws hm hη hpassC hW hV hp pass carrierV carrierVd passV passVd hpassV hpassVd).letter
      (supportIdx c) = c := by
  refine Fin.cases rfl (fun c' => ?_) c
  exact Fin.cases rfl (fun b => rfl) c'

/-- The opened unit carrier at the component. -/
abbrev unitCarrierData := carrierData Rs (CodeFamily.Carrier.unitC F) hV hp (passesCarrier_unitC Rs hV hp)

/-- The unit carrier is normalised: `(1ᴴ 1) () () = 1`. -/
theorem unitCarrier_hn : (((1 : Matrix Unit Unit ℂ))ᴴ * (1 : Matrix Unit Unit ℂ)) () () = 1 := by simp

/-- **The chain cup at the wire letter**. -/
def cupChainWire :
    (supportFamily laws hm hη hpassC hW hV hp pass carrierV carrierVd passV passVd hpassV hpassVd).chainWord [] ⟶
      (supportFamily laws hm hη hpassC hW hV hp pass carrierV carrierVd passV passVd hpassV hpassVd).chainWord
          [.inr false] ⊗
        (supportFamily laws hm hη hpassC hW hV hp pass carrierV carrierVd passV passVd hpassV hpassVd).chainWord
          [.inr true] :=
  RecordDatum.chainMapNilPair (adjoinWire_laws laws hW) hm
    (tiedWire_hpass hpassC hV hp pass carrierV carrierVd passV passVd hpassV hpassVd) hη
    (.inr false) (.inr true) (Du := unitCarrierData hV hp) Fintype.card_unit
    (compPass_unitC_passesLiterally Rs hV hp (passesCarrier_unitC Rs hV hp)) unitCarrier_hn (Equiv.refl _)
    (fun s t => compPass_unitC_apply Rs s t)
    (F.compPass (carrierV.tensor carrierVd) sort Rs.ι) (CodeFamily.compPass_tensor Rs carrierV carrierVd)
    (Rs.compPass_mul' _) (passesCarrier_tensor Rs hV hp carrierV carrierVd passV passVd)
    ((R₀.adjoinWire W).cup wire)
    (fun q p => by
      rw [wordPassage_c, wordPassage_c]
      exact (adjoinWire_laws laws hW).cup_natural wire p q)

/-- **The chain cup at the dual wire letter**. -/
def cupChainWireDual :
    (supportFamily laws hm hη hpassC hW hV hp pass carrierV carrierVd passV passVd hpassV hpassVd).chainWord [] ⟶
      (supportFamily laws hm hη hpassC hW hV hp pass carrierV carrierVd passV passVd hpassV hpassVd).chainWord
          [.inr true] ⊗
        (supportFamily laws hm hη hpassC hW hV hp pass carrierV carrierVd passV passVd hpassV hpassVd).chainWord
          [.inr false] :=
  RecordDatum.chainMapNilPair (adjoinWire_laws laws hW) hm
    (tiedWire_hpass hpassC hV hp pass carrierV carrierVd passV passVd hpassV hpassVd) hη
    (.inr true) (.inr false) (Du := unitCarrierData hV hp) Fintype.card_unit
    (compPass_unitC_passesLiterally Rs hV hp (passesCarrier_unitC Rs hV hp)) unitCarrier_hn (Equiv.refl _)
    (fun s t => compPass_unitC_apply Rs s t)
    (F.compPass (carrierVd.tensor carrierV) sort Rs.ι) (CodeFamily.compPass_tensor Rs carrierVd carrierV)
    (Rs.compPass_mul' _) (passesCarrier_tensor Rs hV hp carrierVd carrierV passVd passV)
    ((R₀.adjoinWire W).cup wireDual)
    (fun q p => by
      rw [wordPassage_c, wordPassage_c]
      exact (adjoinWire_laws laws hW).cup_natural wireDual p q)

/-- **The chain cup at a letter of the datum**. -/
def cupChainOld (b : Fin R₀.letters) :
    (supportFamily laws hm hη hpassC hW hV hp pass carrierV carrierVd passV passVd hpassV hpassVd).chainWord [] ⟶
      (supportFamily laws hm hη hpassC hW hV hp pass carrierV carrierVd passV passVd hpassV hpassVd).chainWord
          [.inl b] ⊗
        (supportFamily laws hm hη hpassC hW hV hp pass carrierV carrierVd passV passVd hpassV hpassVd).chainWord
          [.inl (R₀.dual b)] :=
  RecordDatum.chainMapNilPair (adjoinWire_laws laws hW) hm
    (tiedWire_hpass hpassC hV hp pass carrierV carrierVd passV passVd hpassV hpassVd) hη
    (.inl b) (.inl (R₀.dual b)) (Du := unitCarrierData hV hp) Fintype.card_unit
    (compPass_unitC_passesLiterally Rs hV hp (passesCarrier_unitC Rs hV hp)) unitCarrier_hn (Equiv.refl _)
    (fun s t => compPass_unitC_apply Rs s t)
    (F.compPass ((carrier b).tensor (carrier (R₀.dual b))) sort Rs.ι)
    (CodeFamily.compPass_tensor Rs (carrier b) (carrier (R₀.dual b)))
    (Rs.compPass_mul' _) (passesCarrier_tensor Rs hV hp (carrier b) (carrier (R₀.dual b)) (pass b) (pass (R₀.dual b)))
    ((R₀.adjoinWire W).cup (wemb b))
    (fun q p => by
      rw [wordPassage_c, wordPassage_c]
      exact (adjoinWire_laws laws hW).cup_natural (wemb b) p q)

/-- **The chain cups at the letters of the datum with the wire letters adjoined** (Lemma 15.17): the openings at the
corner of the record cups read on the carriers. -/
def cupChain : ∀ x : Fin (R₀.letters + 2),
    (supportFamily laws hm hη hpassC hW hV hp pass carrierV carrierVd passV passVd hpassV hpassVd).chainWord [] ⟶
      (supportFamily laws hm hη hpassC hW hV hp pass carrierV carrierVd passV passVd hpassV hpassVd).chainWord
          [supportIdx x] ⊗
        (supportFamily laws hm hη hpassC hW hV hp pass carrierV carrierVd passV passVd hpassV hpassVd).chainWord
          [supportIdx ((R₀.adjoinWire W).dual x)] :=
  Fin.cases (cupChainWire laws hm hη hpassC hW hV hp pass carrierV carrierVd passV passVd hpassV hpassVd)
    (Fin.cases (cupChainWireDual laws hm hη hpassC hW hV hp pass carrierV carrierVd passV passVd hpassV hpassVd)
      (fun b => cupChainOld laws hm hη hpassC hW hV hp pass carrierV carrierVd passV passVd hpassV hpassVd b))

/-- **The chain cups at the support pieces**. -/
abbrev supportCups (b : Fin R₀.letters) (c : Fin 3) :=
  cupChain laws hm hη hpassC hW hV hp pass carrierV carrierVd passV passVd hpassV hpassVd (supportBase (R := R₀) b c)

/-- **The chain cap at the wire letter**. -/
def capChainWire :
    (supportFamily laws hm hη hpassC hW hV hp pass carrierV carrierVd passV passVd hpassV hpassVd).chainWord
        [.inr true, .inr false] ⟶
      (supportFamily laws hm hη hpassC hW hV hp pass carrierV carrierVd passV passVd hpassV hpassVd).chainWord [] :=
  RecordDatum.chainMapPairNil (adjoinWire_laws laws hW) hm
    (tiedWire_hpass hpassC hV hp pass carrierV carrierVd passV passVd hpassV hpassVd) hη
    (.inr true) (.inr false) (Du := unitCarrierData hV hp) Fintype.card_unit
    (compPass_unitC_passesLiterally Rs hV hp (passesCarrier_unitC Rs hV hp)) unitCarrier_hn (Equiv.refl _)
    (fun s t => compPass_unitC_apply Rs s t)
    (F.compPass (carrierVd.tensor carrierV) sort Rs.ι) (CodeFamily.compPass_tensor Rs carrierVd carrierV)
    (Rs.compPass_mul' _) (passesCarrier_tensor Rs hV hp carrierVd carrierV passVd passV)
    ((R₀.adjoinWire W).cap wire)
    (fun q p => by
      rw [wordPassage_c, wordPassage_c]
      exact (adjoinWire_laws laws hW).cap_natural wire p q)

/-- **The chain cap at the dual wire letter**. -/
def capChainWireDual :
    (supportFamily laws hm hη hpassC hW hV hp pass carrierV carrierVd passV passVd hpassV hpassVd).chainWord
        [.inr false, .inr true] ⟶
      (supportFamily laws hm hη hpassC hW hV hp pass carrierV carrierVd passV passVd hpassV hpassVd).chainWord [] :=
  RecordDatum.chainMapPairNil (adjoinWire_laws laws hW) hm
    (tiedWire_hpass hpassC hV hp pass carrierV carrierVd passV passVd hpassV hpassVd) hη
    (.inr false) (.inr true) (Du := unitCarrierData hV hp) Fintype.card_unit
    (compPass_unitC_passesLiterally Rs hV hp (passesCarrier_unitC Rs hV hp)) unitCarrier_hn (Equiv.refl _)
    (fun s t => compPass_unitC_apply Rs s t)
    (F.compPass (carrierV.tensor carrierVd) sort Rs.ι) (CodeFamily.compPass_tensor Rs carrierV carrierVd)
    (Rs.compPass_mul' _) (passesCarrier_tensor Rs hV hp carrierV carrierVd passV passVd)
    ((R₀.adjoinWire W).cap wireDual)
    (fun q p => by
      rw [wordPassage_c, wordPassage_c]
      exact (adjoinWire_laws laws hW).cap_natural wireDual p q)

/-- **The chain cap at a letter of the datum**. -/
def capChainOld (b : Fin R₀.letters) :
    (supportFamily laws hm hη hpassC hW hV hp pass carrierV carrierVd passV passVd hpassV hpassVd).chainWord
        [.inl (R₀.dual b), .inl b] ⟶
      (supportFamily laws hm hη hpassC hW hV hp pass carrierV carrierVd passV passVd hpassV hpassVd).chainWord [] :=
  RecordDatum.chainMapPairNil (adjoinWire_laws laws hW) hm
    (tiedWire_hpass hpassC hV hp pass carrierV carrierVd passV passVd hpassV hpassVd) hη
    (.inl (R₀.dual b)) (.inl b) (Du := unitCarrierData hV hp) Fintype.card_unit
    (compPass_unitC_passesLiterally Rs hV hp (passesCarrier_unitC Rs hV hp)) unitCarrier_hn (Equiv.refl _)
    (fun s t => compPass_unitC_apply Rs s t)
    (F.compPass ((carrier (R₀.dual b)).tensor (carrier b)) sort Rs.ι)
    (CodeFamily.compPass_tensor Rs (carrier (R₀.dual b)) (carrier b))
    (Rs.compPass_mul' _) (passesCarrier_tensor Rs hV hp (carrier (R₀.dual b)) (carrier b) (pass (R₀.dual b)) (pass b))
    ((R₀.adjoinWire W).cap (wemb b))
    (fun q p => by
      rw [wordPassage_c, wordPassage_c]
      exact (adjoinWire_laws laws hW).cap_natural (wemb b) p q)

/-- **The chain caps at the letters of the datum with the wire letters adjoined** (Lemma 15.17): the openings at the
corner of the record caps read on the carriers. -/
def capChain : ∀ x : Fin (R₀.letters + 2),
    (supportFamily laws hm hη hpassC hW hV hp pass carrierV carrierVd passV passVd hpassV hpassVd).chainWord
        [supportIdx ((R₀.adjoinWire W).dual x), supportIdx x] ⟶
      (supportFamily laws hm hη hpassC hW hV hp pass carrierV carrierVd passV passVd hpassV hpassVd).chainWord [] :=
  Fin.cases (capChainWire laws hm hη hpassC hW hV hp pass carrierV carrierVd passV passVd hpassV hpassVd)
    (Fin.cases (capChainWireDual laws hm hη hpassC hW hV hp pass carrierV carrierVd passV passVd hpassV hpassVd)
      (fun b => capChainOld laws hm hη hpassC hW hV hp pass carrierV carrierVd passV passVd hpassV hpassVd b))

/-- **The chain products at the support pieces** (Lemma 15.17): on the doubled pair of the letter of a piece, the
identity of the letter, the chain cap of the letter and the identity of its dual. -/
def supportMuls (b : Fin R₀.letters) (a : Fin 3) :
    (supportFamily laws hm hη hpassC hW hV hp pass carrierV carrierVd passV passVd hpassV hpassVd).chainWord
        ([supportIdx (supportBase (R := R₀) b a), supportIdx ((R₀.adjoinWire W).dual (supportBase (R := R₀) b a))] ++
          [supportIdx (supportBase (R := R₀) b a), supportIdx ((R₀.adjoinWire W).dual (supportBase (R := R₀) b a))]) ⟶
      (supportFamily laws hm hη hpassC hW hV hp pass carrierV carrierVd passV passVd hpassV hpassVd).chainWord
        [supportIdx (supportBase (R := R₀) b a), supportIdx ((R₀.adjoinWire W).dual (supportBase (R := R₀) b a))] :=
  (supportFamily laws hm hη hpassC hW hV hp pass carrierV carrierVd passV passVd hpassV hpassVd).ctw
    (𝟙 ((supportFamily laws hm hη hpassC hW hV hp pass carrierV carrierVd passV passVd hpassV hpassVd).chainWord
        [supportIdx (supportBase (R := R₀) b a)]) ⊗ₘ
      (supportFamily laws hm hη hpassC hW hV hp pass carrierV carrierVd passV passVd hpassV hpassVd).ctw
        (capChain laws hm hη hpassC hW hV hp pass carrierV carrierVd passV passVd hpassV hpassVd
            (supportBase (R := R₀) b a) ⊗ₘ
          𝟙 ((supportFamily laws hm hη hpassC hW hV hp pass carrierV carrierVd passV passVd hpassV hpassVd).chainWord
            [supportIdx ((R₀.adjoinWire W).dual (supportBase (R := R₀) b a))])))

end Adjoin

end SymPlGH.Evaluation.Odd.Record
