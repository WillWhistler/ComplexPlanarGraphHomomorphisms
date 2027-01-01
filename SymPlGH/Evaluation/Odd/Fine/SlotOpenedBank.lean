module

public import SymPlGH.Evaluation.Odd.Structure.SlotReadingAlgebra
public import SymPlGH.Evaluation.Odd.Fine.FrameCentralUnits
public import SymPlGH.Evaluation.Odd.Record.CompressionScalars

/-!
# The actual maps whose transports read only a set of slots (Lemma 13.19 and Section 15)

Section 15 (the actual maps: composites of openings of natural members of the palette, the
positions, the coherence maps and adjoints), Lemma 13.19 (the tensor rules of opened maps).

At an outer opening `O`, for an opened bank `B` on the words and a set `I` of slots of every sort:

* `slotBank O hV hp P pass I B`: **the members of `B` that lie in the span of the readings of `I`**
  (`slotSpan O I`), again an opened bank: the span is closed under products, adjoints and the two tensor rules;
* `slotAct`: its actual class on the words, inside the actual class of `B` (`slotAct_le`), with the transports of its
  maps in the span (`slotAct_transport`);
* for the compression of a frame bank: the openings of natural members (`frameSlotAct_wordHom`), the central units of
  member frame states whose compression is a reading algebra element (`frameSlotAct_centralUnit`), and the scalar
  multiples (`frameSlotAct_smul_mem`) are maps of the class.

So every construction that only uses openings of members, positions at the slots of `I`, the coherence maps,
composites, tensor products and adjoints has its transport in `slotSpan O I`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Fine

open CategoryTheory MonoidalCategory Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces
open scoped Kronecker

variable {σ : Type} [Fintype σ] [DecidableEq σ] {F : CodeFamily σ} (O : OuterOpening F) {r : ℕ}
  {V : Matrix (Fin O.k) (Fin r) ℂ} (hV : CornerData O.res.refAlg V) (hp : V * Vᴴ ∈ O.res.refAlg)
  {L : Type} {Y : L → Type} [∀ a, Fintype (Y a)] [∀ a, DecidableEq (Y a)] (P : ∀ a, F.Carrier (Y a))
  (pass : ∀ w : Word L, PassesCarrier (F.compMulOf O.sort O.res.ι) O.res.unitCol
    (F.compPass (wordCar P w) O.sort O.res.ι) (V * Vᴴ))
  (I : ∀ s : σ, Set (Fin (F.slotCount O.sort s)))

/-- **The members of an opened bank that read only the slots `I`**: the members in the span of the readings of `I`.
-/
def slotBank (B : OpenedBank O.res hV hp P pass) : OpenedBank O.res hV hp P pass where
  mem u v := {g | g ∈ B.mem u v ∧ g ∈ slotSpan O I (wordTy Y u) (wordTy Y v)}
  bim hg := B.bim hg.1
  id_mem u := ⟨B.id_mem u, slotSpan_one⟩
  comp_mem hg hh := ⟨B.comp_mem hg.1 hh.1, slotSpan_mul hh.2 hg.2⟩
  adjoint_mem hg := ⟨B.adjoint_mem hg.1, slotSpan_conjTranspose hg.2⟩
  rtensor_mem w _ hg := ⟨B.rtensor_mem w hg.1, slotSpan_rtensor (wordTy Y w) hg.2⟩
  ltensor_mem w _ hg := ⟨B.ltensor_mem w hg.1, slotSpan_ltensor (wordCar P w) hg.2⟩
  assoc_mem u v w := ⟨B.assoc_mem u v w, one_kron_mem_slotSpan _⟩
  leftUnitor_mem u := ⟨B.leftUnitor_mem u, one_kron_mem_slotSpan _⟩
  rightUnitor_mem u := ⟨B.rightUnitor_mem u, one_kron_mem_slotSpan _⟩
  finite u v := (B.finite u v).subset fun _ ⟨g, hg, h0, e⟩ => ⟨g, hg.1, h0, e⟩

/-- **The actual class of the maps whose transports read only the slots `I`.** -/
abbrev slotAct (B : OpenedBank O.res hV hp P pass) :
    ActualClass (ReadWords.dagger (letterRead O.res hV hp P pass) (BimCat.bimMonoidalDagger)) :=
  wordAct O.res hV hp P pass (slotBank O hV hp P pass I B)

variable {O hV hp P pass I}

/-- **The transport of a map of the class is the compression of a member of the span of the readings of `I`.** -/
theorem slotAct_transport {B : OpenedBank O.res hV hp P pass} {u v : Word L}
    {f : @Quiver.Hom (ReadWords.Words (letterRead O.res hV hp P pass)) _ u v}
    (hf : f ∈ (slotAct O hV hp P pass I B).actual) :
    ∃ (g : Matrix (Fin O.k × wordTy Y v) (Fin O.k × wordTy Y u) ℂ)
      (hg : OpenedCarrierData.IsBimMat (wordData O.res hV hp P pass u) (wordData O.res hV hp P pass v) g),
      g ∈ slotSpan O I (wordTy Y u) (wordTy Y v) ∧
        wordTransport O.res hV hp P pass f.hom = OpenedCarrierData.cmpHom g hg := by
  obtain ⟨g, hg, ef⟩ := hf
  exact ⟨g, B.bim hg.1, hg.2, ef⟩

/-- **The opening of a natural map of word carriers reads no slot**: when `1 ⊗ g` is a member of the frame bank, the map
of word readings whose transport is `F(g)` is a map of the class. -/
theorem frameSlotAct_wordHom (B : FrameBank (sort := O.sort) (Y := Y) P) {u v : Word L}
    {g : Matrix (wordTy Y v) (wordTy Y u) ℂ} (hg : CodeFamily.Carrier.Hom (wordCar P u) (wordCar P v) g)
    (mem : ((1 : Matrix (F.Tup O.sort) (F.Tup O.sort) ℂ) ⊗ₖ g) ∈ B.mem u v) :
    (InducedCategory.homMk ((wordIso O.res hV hp P pass u).hom ≫ wordHom O.res hV hp P pass hg ≫
        (wordIso O.res hV hp P pass v).inv) : @Quiver.Hom (ReadWords.Words (letterRead O.res hV hp P pass)) _ u v) ∈
      (slotAct O hV hp P pass I (FrameBank.compress O.res hV hp P pass B)).actual := by
  refine ⟨(1 : Matrix (Fin O.k) (Fin O.k) ℂ) ⊗ₖ g,
    ⟨⟨OpenedCarrierData.isBimMat_opening (passNatural_of_hom O.res hV hp hg (pass u) (pass v)), _, mem,
      FrameBank.regular_one_kron _, (FrameBank.cmp_one_kron _).symm⟩, one_kron_mem_slotSpan g⟩, ?_⟩
  change (wordIso O.res hV hp P pass u).inv ≫ ((wordIso O.res hV hp P pass u).hom ≫ wordHom O.res hV hp P pass hg ≫
      (wordIso O.res hV hp P pass v).inv) ≫ (wordIso O.res hV hp P pass v).hom = _
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id, Iso.inv_hom_id_assoc]
  exact (OpenedCarrierData.cmpHom_opening _).symm

/-- **A central unit of a member frame state reads the slots `I`** when the compressed left multiplication by the
state lies in the algebra of the readings of `I`. -/
theorem frameSlotAct_centralUnit (B : FrameBank (sort := O.sort) (Y := Y) P) (w : Matrix (F.Tup O.sort) Unit ℂ)
    (mem : (frobeniusLeftAction (F.frameMul O.sort) w ⊗ₖ (1 : Matrix Unit Unit ℂ)) ∈ B.mem .empty .empty)
    (central : ∀ A ∈ O.res.refAlg, frobeniusLeftAction (F.compMulOf O.sort O.res.ι) (O.res.ιᴴ * w) * A =
      A * frobeniusLeftAction (F.compMulOf O.sort O.res.ι) (O.res.ιᴴ * w))
    (hI : frobeniusLeftAction (F.compMulOf O.sort O.res.ι) (O.res.ιᴴ * w) ∈ slotAlg O I)
    (c : cornerAlg hV) (hc : ∀ a, c * a = a * c)
    (hcz : (c : Matrix (Fin r) (Fin r) ℂ) = Vᴴ * frobeniusLeftAction (F.compMulOf O.sort O.res.ι) (O.res.ιᴴ * w) * V) :
    (InducedCategory.homMk (BimCat.centralUnit c hc) :
        @Quiver.Hom (ReadWords.Words (letterRead O.res hV hp P pass)) _ .empty .empty) ∈
      (slotAct O hV hp P pass I (FrameBank.compress O.res hV hp P pass B)).actual := by
  have hz : frobeniusLeftAction (F.compMulOf O.sort O.res.ι) (O.res.ιᴴ * w) ∈ O.res.refAlg :=
    frobeniusLeftAction_intertwines _ _ O.res.specialDaggerFrobenius.assoc
  have hreg : FrameBank.Regular (R := O.res)
      (frobeniusLeftAction (F.frameMul O.sort) w ⊗ₖ (1 : Matrix Unit Unit ℂ)) := by
    change frobeniusLeftAction (F.frameMul O.sort) w ⊗ₖ (1 : Matrix Unit Unit ℂ) *
        ((O.res.ι * O.res.ιᴴ) ⊗ₖ (1 : Matrix Unit Unit ℂ)) =
      ((O.res.ι * O.res.ιᴴ) ⊗ₖ (1 : Matrix Unit Unit ℂ)) *
        frobeniusLeftAction (F.frameMul O.sort) w ⊗ₖ (1 : Matrix Unit Unit ℂ)
    rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, frameLeft_regular, Matrix.mul_one]
  have hcmp : frobeniusLeftAction (F.compMulOf O.sort O.res.ι) (O.res.ιᴴ * w) ⊗ₖ (1 : Matrix Unit Unit ℂ) =
      FrameBank.cmp (R := O.res) (frobeniusLeftAction (F.frameMul O.sort) w ⊗ₖ (1 : Matrix Unit Unit ℂ)) := by
    change _ = O.res.ιᴴ ⊗ₖ (1 : Matrix Unit Unit ℂ) * (frobeniusLeftAction (F.frameMul O.sort) w ⊗ₖ
        (1 : Matrix Unit Unit ℂ)) * (O.res.ι ⊗ₖ (1 : Matrix Unit Unit ℂ))
    rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.mul_one, compress_frameLeft]
  exact ⟨frobeniusLeftAction (F.compMulOf O.sort O.res.ι) (O.res.ιᴴ * w) ⊗ₖ (1 : Matrix Unit Unit ℂ),
    ⟨⟨OpenedCarrierData.isBimMat_left _ hz central, _, mem, hreg, hcmp⟩, kron_mem_slotSpan hI _⟩,
    wordTransport_centralUnit O.res hV hp P pass c hc hz central hcz⟩

/-- **The class is closed under the scalars for which the frame bank is.** -/
theorem frameSlotAct_smul_mem (B : FrameBank (sort := O.sort) (Y := Y) P) {c : ℂ}
    (hB : ∀ {u v : Word L} {M}, M ∈ B.mem u v → c • M ∈ B.mem u v) {u v : Word L}
    {f : @Quiver.Hom (ReadWords.Words (letterRead O.res hV hp P pass)) _ u v}
    (hf : f ∈ (slotAct O hV hp P pass I (FrameBank.compress O.res hV hp P pass B)).actual) :
    c • f ∈ (slotAct O hV hp P pass I (FrameBank.compress O.res hV hp P pass B)).actual := by
  obtain ⟨g, ⟨⟨hgb, M, hM, rM, rfl⟩, hs⟩, ef⟩ := hf
  have hbim : OpenedCarrierData.IsBimMat (wordData O.res hV hp P pass u) (wordData O.res hV hp P pass v)
      (c • FrameBank.cmp (R := O.res) M) := Record.isBimMat_smul hgb c
  refine ⟨c • FrameBank.cmp (R := O.res) M, ⟨⟨hbim, c • M, hB hM, ?_, ?_⟩, Submodule.smul_mem _ c hs⟩, ?_⟩
  · unfold FrameBank.Regular
    rw [Matrix.smul_mul, Matrix.mul_smul, rM]
  · unfold FrameBank.cmp
    rw [Matrix.mul_smul, Matrix.smul_mul]
  · change wordTransport O.res hV hp P pass (c • f.hom) = _
    have e : wordTransport O.res hV hp P pass (c • f.hom) = c • wordTransport O.res hV hp P pass f.hom := by
      unfold wordTransport
      rw [CategoryTheory.Linear.smul_comp, CategoryTheory.Linear.comp_smul]
    rw [e, ef]
    exact (Record.cmpHom_smul hgb c).symm

end SymPlGH.Evaluation.Odd.Fine
