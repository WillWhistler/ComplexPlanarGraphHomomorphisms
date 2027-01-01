module

public import SymPlGH.Evaluation.Odd.Fine.LiftBentReader
public import SymPlGH.Evaluation.Odd.Fine.LiftOpenedHom
public import SymPlGH.Evaluation.Odd.Fine.FineBankTransport

@[expose] public section

attribute [local simp] Function.swap

/-!
# The opened bent reader and the opened total-zero projection of `D D` (Lemmas 13.19 and 15.16)

Lemma 13.19 (the bimodule opening; `F` is a strong monoidal dagger functor that keeps the separability
idempotent of `A_L`, and the opening of a map natural for the codes), Lemma 15.16 (the
bent reader and the total-zero projections).

On the words in carriers opened at a passing component (`CarrierWords`), a natural map `g` between
word carriers reads between the readings of the words as `ι_u F(g) ι_v⁻¹` (`wordRead`), `ι` the
comparison of a word reading with the opening of its carrier. The reading is functorial: it takes
composites to composites, Kronecker products to tensor products, adjoints to adjoints, the
reassociation and the unit maps of the carriers to the associator and the unitors
(`wordRead_comp`, `wordRead_tensor`, `wordRead_adjoint`, `wordRead_associator`, `wordRead_leftUnitor`,
`wordRead_rightUnitor_inv`); this is Lemma 13.19 in the form of the coherence of the opened comparison.

At a `FineCodeData`, on the words in the strands and the lines of the codes:

* `FineCodeData.bentRead_eq`: the reading of the bent reader is the reading of the reader bent by the
  reading of the COPY cup of the strand and its adjoint;
* `FineCodeData.totalZeroPairRead_eq`: the reading of `P_DD` is `(Bᴴ ▷ D) α (D ◁ ρ)` with `B`, `ρ` the
  readings of the bent reader and the reader (`totalZeroPair_eq_readers`).
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Evaluation.Odd.Fine

open CategoryTheory MonoidalCategory Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.TwoSorted
open SymPlGH.Decision.Spaces.Pair.BimWordRealization (adj_comp adj_adj adj_tensorHom)
open scoped Kronecker

section WordRead

variable {σ : Type} [Fintype σ] [DecidableEq σ] {F : CodeFamily σ} {n : ℕ} {sort : Fin (n + 2) → σ}
  {k : ℕ} (R : F.SlotResolution sort k) {r : ℕ} {V : Matrix (Fin k) (Fin r) ℂ}
  (hV : CornerData R.refAlg V) (hp : V * Vᴴ ∈ R.refAlg)
  {L : Type} {Y : L → Type} [∀ a, Fintype (Y a)] [∀ a, DecidableEq (Y a)] (P : ∀ a, F.Carrier (Y a))
  (pass : ∀ w : Word L, PassesCarrier (F.compMulOf sort R.ι) R.unitCol
    (F.compPass (wordCar P w) sort R.ι) (V * Vᴴ))

local notation "rd" => Words.real (letterRead R hV hp P pass)
local notation "ι" => wordIso R hV hp P pass

/-- **The reading of a natural map between word carriers** on the readings of the words: its opening
read through the comparisons of the word readings with the openings of the carriers. -/
def wordRead {u v : Word L} {g : Matrix (wordTy Y v) (wordTy Y u) ℂ}
    (hg : CodeFamily.Carrier.Hom (wordCar P u) (wordCar P v) g) : rd u ⟶ rd v :=
  (ι u).hom ≫ wordHom R hV hp P pass hg ≫ (ι v).inv

variable {R hV hp P pass}

/-- Transporting the read of a carrier morphism `g` between words gives the word morphism of `g`. -/
theorem wordTransport_wordRead {u v : Word L} {g : Matrix (wordTy Y v) (wordTy Y u) ℂ}
    (hg : CodeFamily.Carrier.Hom (wordCar P u) (wordCar P v) g) :
    wordTransport R hV hp P pass (wordRead R hV hp P pass hg) = wordHom R hV hp P pass hg := by
  simp [wordTransport, wordRead]

/-- Word transport is injective on morphisms between two fixed words. -/
theorem wordTransport_injective {u v : Word L} :
    Function.Injective (wordTransport R hV hp P pass (u := u) (v := v)) := by
  intro f f' h
  have e := congrArg (fun t => (ι u).hom ≫ t ≫ (ι v).inv) h
  simpa [wordTransport] using e

/-- The word read of a carrier morphism depends only on its matrix, not on the proof that it is a
    morphism. -/
theorem wordRead_congr {u v : Word L} {g g' : Matrix (wordTy Y v) (wordTy Y u) ℂ}
    (hg : CodeFamily.Carrier.Hom (wordCar P u) (wordCar P v) g)
    (hg' : CodeFamily.Carrier.Hom (wordCar P u) (wordCar P v) g') (e : g = g') :
    wordRead R hV hp P pass hg = wordRead R hV hp P pass hg' := by
  subst e
  rfl

/-- Readings of carrier maps of words compose. -/
theorem wordRead_comp {u v w : Word L} {g : Matrix (wordTy Y v) (wordTy Y u) ℂ}
    {h : Matrix (wordTy Y w) (wordTy Y v) ℂ} (hg : CodeFamily.Carrier.Hom (wordCar P u) (wordCar P v) g)
    (hh : CodeFamily.Carrier.Hom (wordCar P v) (wordCar P w) h) :
    wordRead R hV hp P pass hg ≫ wordRead R hV hp P pass hh = wordRead R hV hp P pass (hg.comp hh) := by
  apply wordTransport_injective
  rw [wordTransport_comp, wordTransport_wordRead, wordTransport_wordRead, wordTransport_wordRead,
    wordHom_comp']

/-- Word read sends composition of carrier morphisms to composition of read morphisms. -/
theorem wordRead_comp_assoc {u v w : Word L} {g : Matrix (wordTy Y v) (wordTy Y u) ℂ}
    {h : Matrix (wordTy Y w) (wordTy Y v) ℂ} (hg : CodeFamily.Carrier.Hom (wordCar P u) (wordCar P v) g)
    (hh : CodeFamily.Carrier.Hom (wordCar P v) (wordCar P w) h) {Z : BimCat (cornerRefFrobenius hV)}
    (f : rd w ⟶ Z) :
    wordRead R hV hp P pass hg ≫ wordRead R hV hp P pass hh ≫ f =
      wordRead R hV hp P pass (hg.comp hh) ≫ f := by
  rw [← Category.assoc, wordRead_comp]

/-- The reading of the identity carrier map is the identity. -/
theorem wordRead_id (u : Word L) :
    wordRead R hV hp P pass (CodeFamily.Carrier.Hom.id (wordCar P u)) = 𝟙 (rd u) := by
  apply wordTransport_injective
  rw [wordTransport_wordRead, wordTransport_id, wordHom_id']

/-- The reading of the adjoint carrier map is the adjoint reading. -/
theorem wordRead_adjoint {u v : Word L} {g : Matrix (wordTy Y v) (wordTy Y u) ℂ}
    (hg : CodeFamily.Carrier.Hom (wordCar P u) (wordCar P v) g) :
    wordRead R hV hp P pass hg.adjoint = BimCat.adj (wordRead R hV hp P pass hg) := by
  apply wordTransport_injective
  rw [wordTransport_adj, wordTransport_wordRead, wordTransport_wordRead, adj_wordHom']

/-- The tensor product of readings is the reading of the tensor carrier map. -/
theorem wordRead_tensor {u v u' v' : Word L} {g : Matrix (wordTy Y v) (wordTy Y u) ℂ}
    {h : Matrix (wordTy Y v') (wordTy Y u') ℂ} (hg : CodeFamily.Carrier.Hom (wordCar P u) (wordCar P v) g)
    (hh : CodeFamily.Carrier.Hom (wordCar P u') (wordCar P v') h) :
    (wordRead R hV hp P pass hg ⊗ₘ wordRead R hV hp P pass hh) =
      wordRead R hV hp P pass (u := .tensor u u') (v := .tensor v v') (hg.kron hh) := by
  refine wordTransport_injective (u := .tensor u u') (v := .tensor v v') ?_
  exact (wordTransport_tensor_hom _ _ hg hh (wordTransport_wordRead hg) (wordTransport_wordRead hh)).trans
    (wordTransport_wordRead _).symm

/-- Left whiskering a word read by the read of a word `w` is the word read of the left-tensored
    morphism. -/
theorem whiskerLeft_wordRead (w : Word L) {u v : Word L} {g : Matrix (wordTy Y v) (wordTy Y u) ℂ}
    (hg : CodeFamily.Carrier.Hom (wordCar P u) (wordCar P v) g) :
    rd w ◁ wordRead R hV hp P pass hg =
      wordRead R hV hp P pass (u := .tensor w u) (v := .tensor w v)
        ((CodeFamily.Carrier.Hom.id (wordCar P w)).kron hg) := by
  calc rd w ◁ wordRead R hV hp P pass hg =
        wordRead R hV hp P pass (CodeFamily.Carrier.Hom.id (wordCar P w)) ⊗ₘ wordRead R hV hp P pass hg := by
        rw [wordRead_id, id_tensorHom]
    _ = _ := wordRead_tensor _ _

/-- Right whiskering a word read by the read of a word `w` is the word read of the right-tensored
    morphism. -/
theorem wordRead_whiskerRight {u v : Word L} {g : Matrix (wordTy Y v) (wordTy Y u) ℂ}
    (hg : CodeFamily.Carrier.Hom (wordCar P u) (wordCar P v) g) (w : Word L) :
    wordRead R hV hp P pass hg ▷ rd w =
      wordRead R hV hp P pass (u := .tensor u w) (v := .tensor v w)
        (hg.kron (CodeFamily.Carrier.Hom.id (wordCar P w))) := by
  calc wordRead R hV hp P pass hg ▷ rd w =
        wordRead R hV hp P pass hg ⊗ₘ wordRead R hV hp P pass (CodeFamily.Carrier.Hom.id (wordCar P w)) := by
        rw [wordRead_id, tensorHom_id]
    _ = _ := wordRead_tensor _ _

/-- The word read of the carrier associator is the associator of the read words. -/
theorem wordRead_associator (u v w : Word L) :
    wordRead R hV hp P pass (u := .tensor (.tensor u v) w) (v := .tensor u (.tensor v w))
      (CodeFamily.Carrier.Hom.assoc (wordCar P u) (wordCar P v) (wordCar P w)).adjoint =
    (α_ (rd u) (rd v) (rd w)).hom := by
  refine wordTransport_injective ?_
  exact (wordTransport_wordRead _).trans
    (wordTransport_associator (word_coherence R hV hp P pass) u v w).symm

/-- The word read of the inverse carrier associator is the inverse associator of the read words. -/
theorem wordRead_associator_inv (u v w : Word L) :
    wordRead R hV hp P pass (u := .tensor u (.tensor v w)) (v := .tensor (.tensor u v) w)
      (CodeFamily.Carrier.Hom.assoc (wordCar P u) (wordCar P v) (wordCar P w)) =
    (α_ (rd u) (rd v) (rd w)).inv := by
  calc _ = wordRead R hV hp P pass (u := .tensor u (.tensor v w)) (v := .tensor (.tensor u v) w)
        (CodeFamily.Carrier.Hom.assoc (wordCar P u) (wordCar P v) (wordCar P w)).adjoint.adjoint :=
        wordRead_congr (u := .tensor u (.tensor v w)) (v := .tensor (.tensor u v) w) _ _
          (conjTranspose_conjTranspose _).symm
    _ = BimCat.adj (wordRead R hV hp P pass (u := .tensor (.tensor u v) w) (v := .tensor u (.tensor v w))
        (CodeFamily.Carrier.Hom.assoc (wordCar P u) (wordCar P v) (wordCar P w)).adjoint) :=
        wordRead_adjoint (u := .tensor (.tensor u v) w) (v := .tensor u (.tensor v w)) _
    _ = BimCat.adj (α_ (rd u) (rd v) (rd w)).hom := congrArg BimCat.adj (wordRead_associator u v w)
    _ = _ := BimCat.bimMonoidalDagger.adjoint_associator _ _ _

/-- The left unitor of the opened words is a reading of a carrier map. -/
theorem wordRead_leftUnitor (u : Word L) :
    wordRead R hV hp P pass (u := .tensor .empty u) (v := u)
      (CodeFamily.Carrier.hom_unitor (wordCar P u)) = (λ_ (rd u)).hom := by
  refine wordTransport_injective ?_
  exact (wordTransport_wordRead _).trans (wordTransport_leftUnitor (word_coherence R hV hp P pass) u).symm

/-- The word read of the inverse carrier right unitor is the inverse right unitor. -/
theorem wordRead_rightUnitor_inv (u : Word L) :
    wordRead R hV hp P pass (u := u) (v := .tensor u .empty)
      (CodeFamily.Carrier.hom_rightUnitor (wordCar P u)).adjoint = (ρ_ (rd u)).inv := by
  have h : wordRead R hV hp P pass (u := .tensor u .empty) (v := u)
      (CodeFamily.Carrier.hom_rightUnitor (wordCar P u)) = (ρ_ (rd u)).hom := by
    refine wordTransport_injective ?_
    exact (wordTransport_wordRead _).trans (wordTransport_rightUnitor (word_coherence R hV hp P pass) u).symm
  calc _ = BimCat.adj (wordRead R hV hp P pass (u := .tensor u .empty) (v := u)
        (CodeFamily.Carrier.hom_rightUnitor (wordCar P u))) :=
        wordRead_adjoint (u := .tensor u .empty) (v := u) _
    _ = BimCat.adj (ρ_ (rd u)).hom := congrArg BimCat.adj h
    _ = _ := BimCat.bimMonoidalDagger.adjoint_rightUnitor _

end WordRead

variable {q : ℕ} {H : Matrix (Fin q) (Fin q) ℂ} {S T : Finset (Fin q)}
  {X : SupportFinePalette H S T}
  {CR : MaskedHadamardClassNumbering H S} {CL : MaskedHadamardClassNumbering Hᵀ T}

namespace FineCodeData

/-- The word of a strand. -/
abbrev strandWord (p : Bool) : Word (Bool ⊕ Bool) := .letter (.inl p)

/-- The word of the line of a code. -/
abbrev lineWord (p : Bool) : Word (Bool ⊕ Bool) := .letter (.inr p)

variable (d : FineCodeData X CR CL) {n : ℕ} {sort : Fin (n + 2) → Bool} {k : ℕ}
  (R : d.codeFamily.SlotResolution sort k) {r : ℕ} {V : Matrix (Fin k) (Fin r) ℂ}
  (hV : CornerData R.refAlg V) (hp : V * Vᴴ ∈ R.refAlg)
  (pass : ∀ p : Bool, PassesCarrier (d.codeFamily.compMulOf sort R.ι) R.unitCol
      (d.codeFamily.compPass (d.strandCarrier p) sort R.ι) (V * Vᴴ))
  (full : ∀ s, d.codeFamily.slotCount sort s = Fintype.card (d.codeFamily.X s)) (p : Bool)

local notation "rdF" => Words.real (letterRead R hV hp d.lineCar (d.line_word_pass R hV hp pass full))

/-- **The reader of the atoms of a strand, read on the words.** -/
def readerRead : rdF (.tensor (lineWord p) (strandWord p)) ⟶ rdF (strandWord p) :=
  wordRead R hV hp d.lineCar (d.line_word_pass R hV hp pass full)
    (u := .tensor (lineWord p) (strandWord p)) (v := strandWord p) (hom_codeReaderMat (d.strandReader p))

/-- **The bent reader of the atoms of a strand, read on the words.** -/
def bentRead : rdF (.tensor (strandWord p) (lineWord p)) ⟶ rdF (strandWord p) :=
  wordRead R hV hp d.lineCar (d.line_word_pass R hV hp pass full)
    (u := .tensor (strandWord p) (lineWord p)) (v := strandWord p)
    (hom_bentReaderMat (d.strandCarrier_magic p) (d.strandCarrier_rowUnit p) (d.strandReader p))

/-- **The COPY cup of a strand, read on the words.** -/
def cupRead : rdF .empty ⟶ rdF (.tensor (strandWord p) (strandWord p)) :=
  wordRead R hV hp d.lineCar (d.line_word_pass R hV hp pass full)
    (u := .empty) (v := .tensor (strandWord p) (strandWord p))
    (hom_copyCupMat (P := d.strandCarrier p) (d.strandCarrier_magic p) (d.strandCarrier_rowUnit p))

local notation "lp" => d.line_word_pass R hV hp pass full

/-- **The opened bent reader is the opened reader bent by the opened COPY cup and its adjoint**
(Lemma 15.16, Lemma 13.19). -/
theorem bentRead_eq :
    d.bentRead R hV hp pass full p =
      (ρ_ (rdF (.tensor (strandWord p) (lineWord p)))).inv ≫
        (rdF (.tensor (strandWord p) (lineWord p)) ◁ d.cupRead R hV hp pass full p) ≫
        (α_ (rdF (strandWord p)) (rdF (lineWord p)) (rdF (.tensor (strandWord p) (strandWord p)))).hom ≫
        (rdF (strandWord p) ◁ (α_ (rdF (lineWord p)) (rdF (strandWord p)) (rdF (strandWord p))).inv) ≫
        (rdF (strandWord p) ◁ (d.readerRead R hV hp pass full p ▷ rdF (strandWord p))) ≫
        (α_ (rdF (strandWord p)) (rdF (strandWord p)) (rdF (strandWord p))).inv ≫
        (BimCat.adj (d.cupRead R hV hp pass full p) ▷ rdF (strandWord p)) ≫
        (λ_ (rdF (strandWord p))).hom := by
  set D := strandWord p
  set K := lineWord p
  have hcup : CodeFamily.Carrier.Hom (wordCar d.lineCar .empty) (wordCar d.lineCar (.tensor D D))
      (copyCupMat (FineProbeLabel S T p)) :=
    hom_copyCupMat (P := d.strandCarrier p) (d.strandCarrier_magic p) (d.strandCarrier_rowUnit p)
  have hρ : CodeFamily.Carrier.Hom (wordCar d.lineCar (.tensor K D)) (wordCar d.lineCar D)
      (codeReaderMat (d.strandReader p)) := hom_codeReaderMat (d.strandReader p)
  have h1 := (CodeFamily.Carrier.hom_rightUnitor (wordCar d.lineCar (.tensor D K))).adjoint
  have h2 := (CodeFamily.Carrier.Hom.id (wordCar d.lineCar (.tensor D K))).kron hcup
  have h3 := (CodeFamily.Carrier.Hom.assoc (wordCar d.lineCar D) (wordCar d.lineCar K)
    (wordCar d.lineCar (.tensor D D))).adjoint
  have h4 := (CodeFamily.Carrier.Hom.id (wordCar d.lineCar D)).kron
    (CodeFamily.Carrier.Hom.assoc (wordCar d.lineCar K) (wordCar d.lineCar D) (wordCar d.lineCar D))
  have h5 := (CodeFamily.Carrier.Hom.id (wordCar d.lineCar D)).kron
    (hρ.kron (CodeFamily.Carrier.Hom.id (wordCar d.lineCar D)))
  have h6 := CodeFamily.Carrier.Hom.assoc (wordCar d.lineCar D) (wordCar d.lineCar D) (wordCar d.lineCar D)
  have h7 := hcup.adjoint.kron (CodeFamily.Carrier.Hom.id (wordCar d.lineCar D))
  have h8 := CodeFamily.Carrier.hom_unitor (wordCar d.lineCar D)
  have e1 : wordRead R hV hp d.lineCar lp (u := .tensor D K) (v := .tensor (.tensor D K) .empty) h1 =
      (ρ_ (rdF (.tensor D K))).inv := wordRead_rightUnitor_inv (.tensor D K)
  have e2 : wordRead R hV hp d.lineCar lp (u := .tensor (.tensor D K) .empty)
      (v := .tensor (.tensor D K) (.tensor D D)) h2 = rdF (.tensor D K) ◁ d.cupRead R hV hp pass full p :=
    (whiskerLeft_wordRead (.tensor D K) (u := .empty) (v := .tensor D D) hcup).symm
  have e3 : wordRead R hV hp d.lineCar lp (u := .tensor (.tensor D K) (.tensor D D))
      (v := .tensor D (.tensor K (.tensor D D))) h3 = (α_ (rdF D) (rdF K) (rdF (.tensor D D))).hom :=
    wordRead_associator D K (.tensor D D)
  have e4 : wordRead R hV hp d.lineCar lp (u := .tensor D (.tensor K (.tensor D D)))
      (v := .tensor D (.tensor (.tensor K D) D)) h4 = rdF D ◁ (α_ (rdF K) (rdF D) (rdF D)).inv :=
    (whiskerLeft_wordRead D (u := .tensor K (.tensor D D)) (v := .tensor (.tensor K D) D) _).symm.trans
      (congrArg (fun t => rdF D ◁ t) (wordRead_associator_inv K D D))
  have e5 : wordRead R hV hp d.lineCar lp (u := .tensor D (.tensor (.tensor K D) D))
      (v := .tensor D (.tensor D D)) h5 = rdF D ◁ (d.readerRead R hV hp pass full p ▷ rdF D) :=
    (whiskerLeft_wordRead D (u := .tensor (.tensor K D) D) (v := .tensor D D) _).symm.trans
      (congrArg (fun t => rdF D ◁ t) (wordRead_whiskerRight (u := .tensor K D) (v := D) hρ D).symm)
  have e6 : wordRead R hV hp d.lineCar lp (u := .tensor D (.tensor D D)) (v := .tensor (.tensor D D) D) h6 =
      (α_ (rdF D) (rdF D) (rdF D)).inv := wordRead_associator_inv D D D
  have e7 : wordRead R hV hp d.lineCar lp (u := .tensor (.tensor D D) D) (v := .tensor .empty D) h7 =
      BimCat.adj (d.cupRead R hV hp pass full p) ▷ rdF D :=
    (wordRead_whiskerRight (u := .tensor D D) (v := .empty) hcup.adjoint D).symm.trans
      (congrArg (fun t => t ▷ rdF D) (wordRead_adjoint (u := .empty) (v := .tensor D D) hcup))
  have e8 : wordRead R hV hp d.lineCar lp (u := .tensor .empty D) (v := D) h8 = (λ_ (rdF D)).hom :=
    wordRead_leftUnitor D
  rw [← e1, ← e2, ← e3, ← e4, ← e5, ← e6, ← e7, ← e8]
  erw [wordRead_comp_assoc (u := .tensor D K) (v := .tensor (.tensor D K) .empty)
      (w := .tensor (.tensor D K) (.tensor D D)) h1 h2,
    wordRead_comp_assoc (u := .tensor D K) (v := .tensor (.tensor D K) (.tensor D D))
      (w := .tensor D (.tensor K (.tensor D D))) (h1.comp h2) h3,
    wordRead_comp_assoc (u := .tensor D K) (v := .tensor D (.tensor K (.tensor D D)))
      (w := .tensor D (.tensor (.tensor K D) D)) ((h1.comp h2).comp h3) h4,
    wordRead_comp_assoc (u := .tensor D K) (v := .tensor D (.tensor (.tensor K D) D))
      (w := .tensor D (.tensor D D)) (((h1.comp h2).comp h3).comp h4) h5,
    wordRead_comp_assoc (u := .tensor D K) (v := .tensor D (.tensor D D))
      (w := .tensor (.tensor D D) D) ((((h1.comp h2).comp h3).comp h4).comp h5) h6,
    wordRead_comp_assoc (u := .tensor D K) (v := .tensor (.tensor D D) D)
      (w := .tensor .empty D) (((((h1.comp h2).comp h3).comp h4).comp h5).comp h6) h7,
    wordRead_comp (u := .tensor D K) (v := .tensor .empty D) (w := D)
      ((((((h1.comp h2).comp h3).comp h4).comp h5).comp h6).comp h7) h8]
  exact wordRead_congr (u := .tensor D K) (v := D) _ _ (bentReaderMat_eq (d.strandReader p))

/-- **The opened total-zero projection of `D D` through the opened bent reader and reader**
(Lemma 15.16, Lemma 13.19): `F(P_DD) = (F(B)ᴴ ▷ F(D)) α (F(D) ◁ F(ρ))` on the readings of the words. -/
theorem totalZeroPairRead_eq :
    wordRead R hV hp d.lineCar (d.line_word_pass R hV hp pass full)
        (u := .tensor (strandWord p) (strandWord p)) (v := .tensor (strandWord p) (strandWord p))
        (d.totalZeroPair_hom p) =
      (BimCat.adj (d.bentRead R hV hp pass full p) ▷ rdF (strandWord p)) ≫
        (α_ (rdF (strandWord p)) (rdF (lineWord p)) (rdF (strandWord p))).hom ≫
        (rdF (strandWord p) ◁ d.readerRead R hV hp pass full p) := by
  set D := strandWord p
  set K := lineWord p
  have hB : CodeFamily.Carrier.Hom (wordCar d.lineCar (.tensor D K)) (wordCar d.lineCar D)
      (bentReaderMat (d.strandReader p)) :=
    hom_bentReaderMat (d.strandCarrier_magic p) (d.strandCarrier_rowUnit p) (d.strandReader p)
  have hρ : CodeFamily.Carrier.Hom (wordCar d.lineCar (.tensor K D)) (wordCar d.lineCar D)
      (codeReaderMat (d.strandReader p)) := hom_codeReaderMat (d.strandReader p)
  have g1 := hB.adjoint.kron (CodeFamily.Carrier.Hom.id (wordCar d.lineCar D))
  have g2 := (CodeFamily.Carrier.Hom.assoc (wordCar d.lineCar D) (wordCar d.lineCar K)
    (wordCar d.lineCar D)).adjoint
  have g3 := (CodeFamily.Carrier.Hom.id (wordCar d.lineCar D)).kron hρ
  have e1 : wordRead R hV hp d.lineCar lp (u := .tensor D D) (v := .tensor (.tensor D K) D) g1 =
      BimCat.adj (d.bentRead R hV hp pass full p) ▷ rdF D :=
    (wordRead_whiskerRight (u := D) (v := .tensor D K) hB.adjoint D).symm.trans
      (congrArg (fun t => t ▷ rdF D) (wordRead_adjoint (u := .tensor D K) (v := D) hB))
  have e2 : wordRead R hV hp d.lineCar lp (u := .tensor (.tensor D K) D) (v := .tensor D (.tensor K D)) g2 =
      (α_ (rdF D) (rdF K) (rdF D)).hom := wordRead_associator D K D
  have e3 : wordRead R hV hp d.lineCar lp (u := .tensor D (.tensor K D)) (v := .tensor D D) g3 =
      rdF D ◁ d.readerRead R hV hp pass full p :=
    (whiskerLeft_wordRead D (u := .tensor K D) (v := D) hρ).symm
  rw [← e1, ← e2, ← e3]
  erw [wordRead_comp_assoc (u := .tensor D D) (v := .tensor (.tensor D K) D) (w := .tensor D (.tensor K D)) g1 g2,
    wordRead_comp (u := .tensor D D) (v := .tensor D (.tensor K D)) (w := .tensor D D) (g1.comp g2) g3]
  refine wordRead_congr (u := .tensor D D) (v := .tensor D D) _ _ ?_
  rw [d.totalZeroPair_eq_readers p]
  simp only [Matrix.mul_assoc]
  rfl

end FineCodeData

end SymPlGH.Evaluation.Odd.Fine
