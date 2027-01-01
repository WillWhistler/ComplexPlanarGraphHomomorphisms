module

public import SymPlGH.Evaluation.Odd.Record.Lift.LiftSupportReadings
public import SymPlGH.Evaluation.Odd.Record.Support.SupportPsiLeft
public import SymPlGH.Evaluation.Odd.Record.Support.SupportPsiLaws
public import SymPlGH.Evaluation.Odd.Chains.CutWire
public import SymPlGH.Evaluation.Odd.Record.Lift.LiftProjRule
public import SymPlGH.Evaluation.Odd.Record.Support.SupportGensLifts
public import SymPlGH.Evaluation.Odd.Record.Support.SupportPsiCross

/-!
# The readings of the maps ψ of the supports, and the laws of the supports from their chain forms

Lemma 15.17 (`ψ_i`, `ψ_j`: the support letters turned into the letter algebra of the piece),
Lemmas 13.19, 15.16 and 15.17.

A chain map `X` *reads as* a map `x` of opened words when the reading of `X` is `x` cut by the support
(`OpeningWireFamily.Reads`). Reading is compatible with composition, with tensor products and, for a self-adjoint
support, with adjoints (`Reads.comp`, `Reads.tensor`, `Reads.adj`), and maps cut by the support are determined by what
they read as (`eq_of_reads`). The chain map of a natural map from a one-letter word to a pair word reads as its opened
completion (`chainMapSinglePair`, `reads_chainMapSinglePair`).

At a datum tied to a slot resolution with the wire letters adjoined (`LiftSupportReadings`), and fused coordinates at a
letter `b`:
* the identifications of the fused letters with their wire words, the cup of `V` in the middle of `V^v V`, `ψ_i` and,
  for chain lifts of the support pieces, `ψ_j` are readings of chain maps (`reads_isoW`, `reads_isoWD`, `reads_wireB`,
  `reads_psiL`, `reads_psiR`); `ψ_j` is cut by the support (`cut_psiR`);
* for opened projections and passages reading as the realised ones, the laws of the supports of the piece follow from
  their chain forms: the output of `ψ_j` lies in the range of the piece (`psiR_out_of_chain`), `ψ_j` is unital onto
  that range (`rightUnit_of_chain`), `ψ_i` carries the range of the left support into it (`psiL_compressed_of_chain`),
  the copairings are invariant under the projections (`copair_of_chain`), and the cable of the passages of the piece
  over `V` past `[V^v, V]` is natural for the projection of the piece over `V^v` (`cable_of_chain`).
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

/-- **A map followed by a map cut by the support on its input is cut by the support.** -/
theorem unitLeft_comp_cut {C : Type*} [Category C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
    [MonoidalPreadditive C] [MonoidalLinear ℂ C] (z : 𝟙_ C ⟶ 𝟙_ C) {X Y Z : C} (f : X ⟶ Y)
    (g : Y ⟶ Z) (hg : unitLeft z Y ≫ g = g) : unitLeft z X ≫ f ≫ g = f ≫ g := by
  rw [← Category.assoc, unitLeft_natural, Category.assoc, hg]

namespace RecordDatum

namespace OpeningWireFamily

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}
  {K' : Type} [Ring K'] [Algebra ℂ K'] [StarRing K'] {Fo : RefFrobenius K'}
  {π : R.refAlgebra laws →⋆ₐ[ℂ] K'} {P : PullSupport (R.refFrobenius laws) Fo π}
  (Wf : OpeningWireFamily laws π P) (hπ : Function.Surjective π) (hpp : P.p * P.p = P.p)

/-- **A chain map reads as a map of opened words** when its reading is the map cut by the support. -/
def Reads {l l' : List Wf.ι} {u v : List (Fin R.letters)} (hu : Wf.letterWord l = u) (hv : Wf.letterWord l' = v)
    (X : Wf.chainWord l ⟶ Wf.chainWord l') (x : R.openedObj laws u ⟶ R.openedObj laws v) : Prop :=
  Wf.creal hπ hu hv X = unitLeft (supportUnit laws P) (R.openedObj laws u) ≫ x

include hpp in
/-- **Reading is compatible with composition.** -/
theorem Reads.comp {l l' l'' : List Wf.ι} {u v w : List (Fin R.letters)} {hu : Wf.letterWord l = u}
    {hv : Wf.letterWord l' = v} {hw : Wf.letterWord l'' = w} {X : Wf.chainWord l ⟶ Wf.chainWord l'}
    {Y : Wf.chainWord l' ⟶ Wf.chainWord l''} {x : R.openedObj laws u ⟶ R.openedObj laws v}
    {y : R.openedObj laws v ⟶ R.openedObj laws w} (hX : Wf.Reads hπ hu hv X x) (hY : Wf.Reads hπ hv hw Y y) :
    Wf.Reads hπ hu hw (X ≫ Y) (x ≫ y) := by
  unfold Reads at *
  rw [← Wf.creal_comp hπ hu hv hw X Y, hY, ← Category.assoc, Wf.creal_unitLeft hπ hpp, hX, Category.assoc]

include hpp in
/-- **Reading is compatible with the tensor products of chain words.** -/
theorem Reads.tensor {l₁ l₁' l₂ l₂' : List Wf.ι} {u₁ v₁ u₂ v₂ : List (Fin R.letters)}
    {h₁ : Wf.letterWord l₁ = u₁} {k₁ : Wf.letterWord l₁' = v₁} {h₂ : Wf.letterWord l₂ = u₂}
    {k₂ : Wf.letterWord l₂' = v₂} {X : Wf.chainWord l₁ ⟶ Wf.chainWord l₁'} {Y : Wf.chainWord l₂ ⟶ Wf.chainWord l₂'}
    {x : R.openedObj laws u₁ ⟶ R.openedObj laws v₁} {y : R.openedObj laws u₂ ⟶ R.openedObj laws v₂}
    (hX : Wf.Reads hπ h₁ k₁ X x) (hY : Wf.Reads hπ h₂ k₂ Y y) (hu : Wf.letterWord (l₁ ++ l₂) = u₁ ++ u₂)
    (hv : Wf.letterWord (l₁' ++ l₂') = v₁ ++ v₂) :
    Wf.Reads hπ hu hv (Wf.ctw (X ⊗ₘ Y)) (ptmap laws x y) := by
  unfold Reads at *
  have e : ptmap laws (unitLeft (supportUnit laws P) (R.openedObj laws u₁) ≫ x) y =
      ptmap laws (unitLeft (supportUnit laws P) (R.openedObj laws u₁)) (𝟙 (R.openedObj laws u₂)) ≫ ptmap laws x y := by
    rw [← ptmap_comp, Category.id_comp]
  rw [← Wf.ptmap_creal hπ h₁ k₁ h₂ k₂ X Y, hY, Wf.ptmap_creal_unitLeft hπ hpp h₁ k₁ X y, hX, e,
    ptmap_unitLeft_id laws]

include hpp in
/-- **Reading is compatible with adjoints**, for a self-adjoint support. -/
theorem Reads.adj (hps : Star.star P.p = P.p) {l l' : List Wf.ι} {u v : List (Fin R.letters)}
    {hu : Wf.letterWord l = u} {hv : Wf.letterWord l' = v} {X : Wf.chainWord l ⟶ Wf.chainWord l'}
    {x : R.openedObj laws u ⟶ R.openedObj laws v} (hX : Wf.Reads hπ hu hv X x) :
    Wf.Reads hπ hv hu (BimCat.adj X) (BimCat.adj x) := by
  unfold Reads at *
  have hz : BimCat.adj (supportUnit laws P) = supportUnit laws P := BimCat.adj_centralUnit P.p P.central hps
  have hadj : BimCat.adj (unitLeft (supportUnit laws P) (R.openedObj laws u)) =
      unitLeft (supportUnit laws P) (R.openedObj laws u) := by
    rw [show BimCat.adj (unitLeft (supportUnit laws P) (R.openedObj laws u)) =
      unitLeft (BimCat.adj (supportUnit laws P)) (R.openedObj laws u) from
        unitLeft_adjoint (d := BimCat.bimMonoidalDagger) _ _, hz]
  rw [← Wf.adj_creal, hX, BimCat.adj_comp_bim', hadj, unitLeft_natural]

end OpeningWireFamily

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

/-- **The chain map of a natural map from a one-letter word to a pair word**: the opening at the corner of the map
read on the carriers, through the right unitor of the letter and the comparison of the openings of the pair. -/
def chainMapSinglePair (i j k : ι) (c₃ : Matrix (((D j).Y × (D k).Y) × R.Reg) (R.Reg × ((D j).Y × (D k).Y)) ℂ)
    (hc : c₃ = successiveCarrierPassage (D j).c (D k).c)
    (passMul : ∀ y' v x y'' y, ∑ t, c₃ (y', v) (t, y) * m t (x, y'') =
      ∑ y₁, ∑ s, ∑ t, c₃ (y₁, s) (y'', y) * c₃ (y', t) (x, y₁) * m v (t, s))
    (pass : PassesCarrier m η c₃ (V * Vᴴ))
    (g : Matrix (WordIdx R.letterDim [w j, w k]) (WordIdx R.letterDim [w i]) L.K)
    (hg : ∀ (q : WordIdx R.letterDim [w j, w k] × R.Reg) (p : R.Reg × WordIdx R.letterDim [w i]),
      ∑ x, (wordPassage (R.refPassage laws) [w j, w k]).c q (p.1, x) * g x p.2 =
        ∑ y, g q.1 y * (wordPassage (R.refPassage laws) [w i]).c (y, q.2) p) :
    (openingWireFamily laws lawsC hm D w e hpass hη).chainWord [i] ⟶
      (openingWireFamily laws lawsC hm D w e hpass hη).chainWord [j, k] :=
  (singleIso laws hm hpass hη i).hom ≫
    OpenedCarrierData.openedHom (D₁ := D i) (D₂ := OpenedCarrierData.tensor (D j) (D k) c₃ hc passMul pass)
      ((g.map L.complexEmbedding).submatrix (pairWordEquiv j k).symm (wordCarrierEquiv (D i) (w i) (e i)).symm)
      (passNatural_of_record laws (wordTie_single laws (hpass i)) (pair_tie laws hpass j k c₃ hc passMul pass) g hg) ≫
    (pairIso laws hm hpass hη j k c₃ hc passMul pass).inv

end RecordDatum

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

/-- **The chain map of the identification of a fused letter with its wire word** (`FusedCoordsAt.isoW`). -/
def isoWChain :
    (supportFamily laws hm hη hpassC hW hV hp pass carrierV carrierVd passV passVd hpassV hpassVd).chainWord
        [.inl b] ⟶
      (supportFamily laws hm hη hpassC hW hV hp pass carrierV carrierVd passV passVd hpassV hpassVd).chainWord
        [.inr true, .inr false] :=
  RecordDatum.chainMapSinglePair (adjoinWire_laws laws hW) hm
    (tiedWire_hpass hpassC hV hp pass carrierV carrierVd passV passVd hpassV hpassVd) hη
    (.inl b) (.inr true) (.inr false)
    (F.compPass (carrierVd.tensor carrierV) sort Rs.ι) (CodeFamily.compPass_tensor Rs carrierVd carrierV)
    (Rs.compPass_mul' _) (passesCarrier_tensor Rs hV hp carrierVd carrierV passVd passV)
    (RecordDatum.permMat (L := L) Fc.e) Fc.pass_natural

/-- **The chain map of the identification of the dual fused letter with its wire word** (`FusedCoordsAt.isoWD`). -/
def isoWDChain :
    (supportFamily laws hm hη hpassC hW hV hp pass carrierV carrierVd passV passVd hpassV hpassVd).chainWord
        [.inl (R₀.dual b)] ⟶
      (supportFamily laws hm hη hpassC hW hV hp pass carrierV carrierVd passV passVd hpassV hpassVd).chainWord
        [.inr true, .inr false] :=
  RecordDatum.chainMapSinglePair (adjoinWire_laws laws hW) hm
    (tiedWire_hpass hpassC hV hp pass carrierV carrierVd passV passVd hpassV hpassVd) hη
    (.inl (R₀.dual b)) (.inr true) (.inr false)
    (F.compPass (carrierVd.tensor carrierV) sort Rs.ι) (CodeFamily.compPass_tensor Rs carrierVd carrierV)
    (Rs.compPass_mul' _) (passesCarrier_tensor Rs hV hp carrierVd carrierV passVd passV)
    (RecordDatum.permMat (L := L) Fc.eD) Fc.pass_naturalD

section Lifts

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

end Lifts

end Tied

end SymPlGH.Evaluation.Odd.Record
