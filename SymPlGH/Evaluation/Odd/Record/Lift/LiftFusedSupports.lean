module

public import SymPlGH.Evaluation.Odd.Record.Lift.LiftSupportPsi
public import SymPlGH.Evaluation.Odd.Record.Lift.LiftSupportMaps
public import SymPlGH.Evaluation.Odd.Record.Lift.LiftRealizeLaws
public import SymPlGH.Evaluation.Odd.Record.Support.SupportProjections
public import SymPlGH.Evaluation.Odd.Record.Lift.LiftSupportCharts
public import SymPlGH.Evaluation.Odd.Record.Support.SupportChartSep
public import SymPlGH.Evaluation.Odd.Record.Lift.LiftProjRuleCut
public import SymPlGH.Evaluation.Odd.Record.Lift.LiftCentre
public import SymPlGH.Evaluation.Odd.Record.ChainBlockChart
public import SymPlGH.Evaluation.Odd.Record.LegsX.FusedLetterSupports
public import SymPlGH.Evaluation.Odd.Record.Fused.FusedReaders
public import SymPlGH.Evaluation.Odd.Record.ChargedFrameTies

/-!
# The inputs and the supports of the piece of a shore of the fused charged datum from chain lifts

Lemmas 15.16, 15.17 and 15.21.

The chain laws of the lifts of three pieces `J`, `I`, `B` (`OpeningWireFamily.SupportChainLaws`) are the passage laws of
the lifts, each lift closed under the chain product of its pair with its copairing invariant, and two chain maps
`ψ_j : J → B`, `ψ_i : I → B` carrying the cut chain cups of `J` and `I` to that of `B`. With the readings of the record
cups and products they give the chain laws of the lifts at the corner (`SupportChainLaws.chainLaws`). A central element
acting equally on both sides of every lift passes the record projections read as the realised projections
(`ocut_eq_rcut_of_realize`). A block chart of a chain lift whose central support is the image of a central element `k`
of the reference is an algebra chart of the range of the realised projection (`ChainBlockChart.blockChart`), with the
separability of its block for a self-crossing of the letter algebra read as the compressed chain symmetry
(`ChainBlockChart.blockSep`).

At a datum tied to a slot resolution with the wire letters adjoined, the projection rule at the pieces over `V` and
`V^v` gives the naturality of the cable of the support passages for the left support projection (`cable_of_chainAt`).

At the fused charged datum with the wire of a shore adjoined, for chain lifts of the three support pieces at a corner
(`ChargedInputData.shoreFamily`) with their chain laws at the compressions `P_J ψ_j P_B`, `P_I ψ_i P_B` of the chain
maps of the inclusions (`ChargedInputData.shorePsiRComp`, `ChargedInputData.shorePsiLComp`), the laws of the support
maps on the lifts (`OpeningWireFamily.SupportMapLaws`), and opened passages and projections reading as the realised
ones, the inputs of the support generators of the piece of the shore are those of the realised lifts
(`ChargedInputData.fusedSupportInputsOfChains`), and block charts of the three chain lifts give the supports of the
letter algebra of the piece (`ChargedInputData.letterSupportsOfChains`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open SymPlGH.Evaluation.Odd.Record.ExpansionTable (pairDegV)
open CategoryTheory MonoidalCategory Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Odd.Fine SymPlGH.Even.Record SymPlGH.Evaluation.Odd.Chains SymPlGH.Evaluation.Symmetric
open PlanarCounting.Statement (ExactFieldPresentation)

namespace RecordDatum.OpeningWireFamily

section Laws

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}
  {K' : Type} [Ring K'] [Algebra ℂ K'] [StarRing K'] {Fo : RefFrobenius K'}
  {π : R.refAlgebra laws →⋆ₐ[ℂ] K'} {P : PullSupport (R.refFrobenius laws) Fo π}
  (Wf : OpeningWireFamily laws π P)
  {p : ℕ} {base : Fin p → Fin R.letters} (ic : Fin R.letters → Wf.ι)
  (Xc : Fin p → BimCat Fo) (ιc : ∀ a, Xc a ⟶ Wf.chainWord [ic (base a), ic (R.dual (base a))])
  (pc : ∀ (a : Fin p) (c : Fin R.letters), Structure.Passage BimCat.bimMonoidalDagger (Xc a) (Wf.chainWord [ic c]))
  (κ : ∀ c : Fin p, Wf.chainWord [] ⟶ Wf.chainWord [ic (base c)] ⊗ Wf.chainWord [ic (R.dual (base c))])
  (μc : ∀ a : Fin p, Wf.chainWord ([ic (base a), ic (R.dual (base a))] ++ [ic (base a), ic (R.dual (base a))]) ⟶
    Wf.chainWord [ic (base a), ic (R.dual (base a))])

/-- **The chain laws of the lifts of the support pieces** (Lemmas 15.16 and 15.17), for chain
lifts of pieces with their passages, two pieces `J`, `I` of the support letters and a piece `B` of the letter, and
chain maps `ψ_j : J → B`, `ψ_i : I → B`:
* the chain cups pass the cabled passages of every lift, and the passages are natural for the compressed chain
  products, units and symmetries of the lifts (the passage fields of `ChainLaws`);
* every lift is closed under the chain product of its pair, and the chain copairing of its pair is invariant under its
  range projection;
* `ψ_j` and `ψ_i` carry the chain cups of their pieces cut by their range projections to the chain cup of `B` cut by its
  range projection. -/
structure SupportChainLaws (J I B : Fin p)
    (ψR : Wf.chainWord [ic (base J), ic (R.dual (base J))] ⟶ Wf.chainWord [ic (base B), ic (R.dual (base B))])
    (ψL : Wf.chainWord [ic (base I), ic (R.dual (base I))] ⟶ Wf.chainWord [ic (base B), ic (R.dual (base B))]) :
    Prop where
  cup_pass : ∀ a c : Fin p, ((pc a (base c)).cable (pc a (R.dual (base c)))).Transparent (κ c)
  mul_pass : ∀ (a : Fin p) (x : Fin R.letters),
    Detectors.ObjNatural ((pc a x).tensorLeft (pc a x)) (pc a x) (Wf.liftMul ic Xc ιc μc a)
  unit_pass : ∀ (a : Fin p) (x : Fin R.letters),
    Detectors.ObjNatural (Structure.Passage.ofUnit (Wf.chainWord [ic x])) (pc a x) (Wf.liftUnit ic Xc ιc κ a)
  symm_pass : ∀ (a c : Fin p) (x : Fin R.letters),
    Detectors.ObjNatural ((pc a x).tensorLeft (pc c x)) ((pc c x).tensorLeft (pc a x)) (Wf.liftSymm ic Xc ιc pc a c)
  sub : ∀ a, Wf.ctw (Wf.chainProj ic Xc ιc a ⊗ₘ Wf.chainProj ic Xc ιc a) ≫ μc a ≫ Wf.chainProj ic Xc ιc a =
    Wf.ctw (Wf.chainProj ic Xc ιc a ⊗ₘ Wf.chainProj ic Xc ιc a) ≫ μc a
  copair : ∀ a, Wf.chainCup ic κ a ≫ BimCat.adj (μc a) ≫
      Wf.ctw (Wf.chainProj ic Xc ιc a ⊗ₘ 𝟙 (Wf.chainWord [ic (base a), ic (R.dual (base a))])) =
    Wf.chainCup ic κ a ≫ BimCat.adj (μc a) ≫
      Wf.ctw (𝟙 (Wf.chainWord [ic (base a), ic (R.dual (base a))]) ⊗ₘ Wf.chainProj ic Xc ιc a)
  psiR_unit : Wf.chainCup ic κ J ≫ Wf.chainProj ic Xc ιc J ≫ ψR = Wf.chainCup ic κ B ≫ Wf.chainProj ic Xc ιc B
  psiL_unit : Wf.chainCup ic κ I ≫ Wf.chainProj ic Xc ιc I ≫ ψL = Wf.chainCup ic κ B ≫ Wf.chainProj ic Xc ιc B

end Laws

section Centre

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}
  {K' : Type} [Ring K'] [Algebra ℂ K'] [StarRing K'] {Fo : RefFrobenius K'}
  {π : R.refAlgebra laws →⋆ₐ[ℂ] K'} {P : PullSupport (R.refFrobenius laws) Fo π}
  {Wf : OpeningWireFamily laws π P} (hπ : Function.Surjective π)
  {p : ℕ} {base : Fin p → Fin R.letters} {ic : Fin R.letters → Wf.ι} (hic : ∀ c, Wf.letter (ic c) = c)
  {Xc : Fin p → BimCat Fo} {ιc : ∀ a, Xc a ⟶ Wf.chainWord [ic (base a), ic (R.dual (base a))]}

end Centre

namespace ChainBlockChart

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}
  {K' : Type} [Ring K'] [Algebra ℂ K'] [StarRing K'] {Fo : RefFrobenius K'}
  {π : R.refAlgebra laws →⋆ₐ[ℂ] K'} {P : PullSupport (R.refFrobenius laws) Fo π}
  {Wf : OpeningWireFamily laws π P} (hπ : Function.Surjective π) (hpp : P.p * P.p = P.p)
  {p : ℕ} {base : Fin p → Fin R.letters} {ic : Fin R.letters → Wf.ι} (hic : ∀ c, Wf.letter (ic c) = c)
  {Xc : Fin p → BimCat Fo} {ιc : ∀ a, Xc a ⟶ Wf.chainWord [ic (base a), ic (R.dual (base a))]}
  (hιc : ∀ a, ιc a ≫ BimCat.adj (ιc a) = 𝟙 (Xc a))
  {pc : ∀ (a : Fin p) (c : Fin R.letters), Structure.Passage BimCat.bimMonoidalDagger (Xc a) (Wf.chainWord [ic c])}
  {κ : ∀ c : Fin p, Wf.chainWord [] ⟶ Wf.chainWord [ic (base c)] ⊗ Wf.chainWord [ic (R.dual (base c))]}
  {μc : ∀ a : Fin p, Wf.chainWord ([ic (base a), ic (R.dual (base a))] ++ [ic (base a), ic (R.dual (base a))]) ⟶
    Wf.chainWord [ic (base a), ic (R.dual (base a))]}
  {a : Fin p} {q : ℕ} (C : Wf.ChainBlockChart ic Xc ιc pc κ μc a q)
  (hcup : unitLeft (supportUnit laws P) (R.openedObj laws []) ≫
      R.openedHom laws (ocup laws (base a)) (obimod_ocup laws _) =
    Wf.creal hπ Wf.letterWord_nil (Wf.letterWord_ic_pair ic hic _ _) (Wf.chainCup ic κ a))
  (hmr : unitLeft (supportUnit laws P) (R.openedObj laws (R.jflat base [a, a])) ≫
      R.openedHom laws (letterMul laws a) (obimod_letterMul' laws a) =
    Wf.creal hπ (Wf.letterWord_jflat_two ic hic a a) (Wf.letterWord_jflat_one ic hic a) (μc a))
  {Pr : R.LetterProjections base} (hPb : ∀ a, R.OBimod laws (Pr a))
  (hP : ∀ a, R.openedHom laws (Pr a) (hPb a) = Wf.realPhat hπ ic hic Xc ιc a)
  {k : R.Reg → L.K} (hk : R.IsCentral k)
  (hsupp : C.supp = BimCat.centralUnit (π (R.refCentral laws k)) (map_central hπ (refCentral_comm hk)))
  (hkp : P.p * R.refCentral laws k = R.refCentral laws k) {δL : L.K} (hδ : L.complexEmbedding δL = (C.δ : ℂ))

include hpp hιc in
/-- **The algebra chart of the range of a realised projection from a block chart of its chain lift**
(Lemma 15.17): `chartOfChain` at the block, the product, the unit and the chart of the block chart, when the central
support of the block is the image of a central element `k` of the reference under the support of the compression. -/
def blockChart : BlockChart laws (base a) (Pr a) (hPb a) k hk C.m δL :=
  Wf.chartOfChain hπ hpp ic hic Xc ιc hιc C.mul C.unit C.j μc κ hδ C.loop hk (by rw [← hsupp]; exact C.norm) C.isom
    C.range C.mul_hom C.unit_hom hcup hmr hPb hP hkp

end ChainBlockChart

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
  {b : Fin R₀.letters}

variable (Xc : Fin 3 → BimCat (cornerRefFrobenius hV))
  (ιc : ∀ a, Xc a ⟶
    (supportFamily laws hm hη hpassC hW hV hp pass carrierV carrierVd passV passVd hpassV hpassVd).chainWord
      [supportIdx (supportBase (R := R₀) b a), supportIdx ((R₀.adjoinWire W).dual (supportBase (R := R₀) b a))])
  (pc : ∀ (a : Fin 3) (c : Fin (R₀.letters + 2)), Structure.Passage BimCat.bimMonoidalDagger (Xc a)
    ((supportFamily laws hm hη hpassC hW hV hp pass carrierV carrierVd passV passVd hpassV hpassVd).chainWord
      [supportIdx c]))
  (Pp : (R₀.adjoinWire W).LetterProjections (supportBase (R := R₀) b)) (hPb : ∀ a, (R₀.adjoinWire W).OBimod
      (adjoinWire_laws laws hW) (Pp a))
  (hP : ∀ a, (R₀.adjoinWire W).openedHom (adjoinWire_laws laws hW) (Pp a) (hPb a) =
      (supportFamily laws hm hη hpassC hW hV hp pass carrierV carrierVd passV passVd hpassV hpassVd).realPhat
      (openingStarHom_surjective (adjoinWire_laws laws hW) Rs.specialDaggerFrobenius hm hV) supportIdx
      (supportIdx_letter laws hm hη hpassC hW hV hp pass carrierV carrierVd passV passVd hpassV hpassVd) Xc ιc a)

end Tied

section Fused

open RecordDatum
open CategoryTheory.Idempotents SymPlGH.TwoSorted
open SymPlGH.ComplexDagger SymPlGH.CompactOpening
open SymPlGH.Decision.Spaces SymPlGH.Decision.Spaces.Words SymPlGH.Decision.Spaces.Sharp
  SymPlGH.Decision.Spaces.Pair SymPlGH.Tensor.Symmetry

attribute [local instance] karoubiLinear IdempotentCompletion.monoidal CompactOpening.karoubi_monoidal_preadditive
  CompactOpening.karoubi_monoidal_linear IdempotentCompletion.symmetric

namespace ChargedInputData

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
    (F.compPass (chargedDCarrier period V W (Charged.dletter period s (pairDegV period s))) sort R.ι) (Vc * Vcᴴ))
  (passVd : PassesCarrier (F.compMulOf sort R.ι) R.unitCol
    (F.compPass (chargedDCarrier period V W (Charged.ddual period (Charged.dletter period s (pairDegV period s))))
      sort R.ι)
    (Vc * Vcᴴ))

/-- **The opening wire family of a shore of the fused charged datum at a corner**: the opened carriers of the fused
letters, of the wire `l(s, −e)` and of its dual at a corner passing them, as letters with wires into the fused datum
with the wire of the shore adjoined. -/
abbrev shoreFamily := supportFamily (X.fused_laws srt reader hR) X.datum_mul_tie (fun i =>
    (ComplexRecordData.emb_unit X.complexData X.L X.f X.hf i).symm) (X.fused_passage_emb srt reader)
    (X.fusedWire_laws srt reader s) hV hp pass
    (chargedDCarrier period V W (Charged.dletter period s (pairDegV period s)))
    (chargedDCarrier period V W (Charged.ddual period (Charged.dletter period s (pairDegV period s)))) passV passVd
    (fun y' v u y => X.datum_passage_tie _ y' v u y) (fun y' v u y => X.datum_passage_tie _ y' v u y)

/-- The compression of the opening of the shore is onto. -/
theorem shore_surjective : Function.Surjective (openingStarHom (adjoinWire_laws (X.fused_laws srt reader hR)
    (X.fusedWire_laws srt reader s)) R.specialDaggerFrobenius X.datum_mul_tie hV) :=
  openingStarHom_surjective (adjoinWire_laws (X.fused_laws srt reader hR)
      (X.fusedWire_laws srt reader s)) R.specialDaggerFrobenius X.datum_mul_tie hV

/-- Every letter of the fused datum with the wire adjoined is the letter of its index. -/
theorem shore_letter (c : Fin ((X.fused srt reader).letters + 2)) :
    (X.shoreFamily srt reader hR s hV hp pass passV passVd).letter (supportIdx c) = c :=
  supportIdx_letter (X.fused_laws srt reader hR) X.datum_mul_tie (fun i =>
      (ComplexRecordData.emb_unit X.complexData X.L X.f X.hf i).symm) (X.fused_passage_emb srt reader)
      (X.fusedWire_laws srt reader s) hV hp pass
      (chargedDCarrier period V W (Charged.dletter period s (pairDegV period s)))
      (chargedDCarrier period V W (Charged.ddual period (Charged.dletter period s (pairDegV period s)))) passV passVd
      (fun y' v u y => X.datum_passage_tie _ y' v u y) (fun y' v u y => X.datum_passage_tie _ y' v u y) c

variable (Xc : Fin 3 → BimCat (cornerRefFrobenius hV))
  (ιc : ∀ a, Xc a ⟶ (X.shoreFamily srt reader hR s hV hp pass passV passVd).chainWord [supportIdx ((supportBase (R :=
      X.fused srt reader) (shoreIdx s)) a), supportIdx (((X.fused srt reader).adjoinWire
      (X.fusedWire srt reader s)).dual ((supportBase (R := X.fused srt reader) (shoreIdx s)) a))])
  (hιc : ∀ a, ιc a ≫ BimCat.adj (ιc a) = 𝟙 (Xc a))
  (pc : ∀ (a : Fin 3) (c : Fin ((X.fused srt reader).letters + 2)), Structure.Passage BimCat.bimMonoidalDagger (Xc a)
    ((X.shoreFamily srt reader hR s hV hp pass passV passVd).chainWord [supportIdx c]))

variable (ρ : ((X.fused srt reader).adjoinWire (X.fusedWire srt reader s)).Passages (supportBase (R :=
    X.fused srt reader) (shoreIdx s))) (hρb : ∀ a c, ((X.fused srt reader).adjoinWire
    (X.fusedWire srt reader s)).OBimod (adjoinWire_laws (X.fused_laws srt reader hR) (X.fusedWire_laws srt reader s))
    (ρ a c))
  (hρ : ∀ a c, ((X.fused srt reader).adjoinWire (X.fusedWire srt reader s)).openedHom (adjoinWire_laws
      (X.fused_laws srt reader hR) (X.fusedWire_laws srt reader s)) (ρ a c) (hρb a c) =
      (X.shoreFamily srt reader hR s hV hp pass passV passVd).realρhat
      (X.shore_surjective srt reader hR s hV) supportIdx (X.shore_letter srt reader hR s hV hp pass passV passVd) Xc ιc
      pc a c)
  (Pp : ((X.fused srt reader).adjoinWire (X.fusedWire srt reader s)).LetterProjections (supportBase (R :=
      X.fused srt reader) (shoreIdx s))) (hPb : ∀ a, ((X.fused srt reader).adjoinWire
      (X.fusedWire srt reader s)).OBimod (adjoinWire_laws (X.fused_laws srt reader hR) (X.fusedWire_laws srt reader s))
      (Pp a))
  (hP : ∀ a, ((X.fused srt reader).adjoinWire (X.fusedWire srt reader s)).openedHom (adjoinWire_laws
      (X.fused_laws srt reader hR) (X.fusedWire_laws srt reader s)) (Pp a) (hPb a) =
      (X.shoreFamily srt reader hR s hV hp pass passV passVd).realPhat
      (X.shore_surjective srt reader hR s hV) supportIdx (X.shore_letter srt reader hR s hV hp pass passV passVd) Xc ιc
      a)

end ChargedInputData

end Fused

end SymPlGH.Evaluation.Odd.Record
