module

public import SymPlGH.Even.Direct.Table.TableBankDecoders
public import SymPlGH.Even.Direct.ProductCompress
public import SymPlGH.Even.Direct.BentMaps
public import SymPlGH.Even.Direct.Table.TableTransfer
public import SymPlGH.Problem.FixedBankCurrentProduct
public import SymPlGH.Even.Direct.Table.TableOldCatalogue

/-!
# The current products of the replay table

See Section 14. For two currents
`M₁`, `M₂` of a bank the actual product row (`exists_bankCurrentProduct`) gives the product current `M₁₂`, the
coisometry `R₁₂` and the placed product. Read in the coordinates of the letters, the placed product is the map
`κ B₁₂ R₁₂ (B₁ ⊗ B₂)ᴴ` (`B` the comparisons of the letter coordinates with the charts of the currents), natural
for both strands because `R₁₂` intertwines the own and the opposite passages (Section 14). Bent along its output
it is an actual state on `[(M₁, false), (M₂, false), (M₁₂, true)]`, natural for both strands.

* `IsNaturalMap.congr_blocks`: naturality depends on the blocks in range only.
* `EvenTableLetters.passMatrix`: the blocks of a letter read in `ℂ` as one matrix.
* `EvenTableLetters.isNaturalMap_of_passMatrix`: naturality over `ℂ` gives naturality in the table field.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.CopyPartition SymPlGH.TwoSorted SymPlGH.TwoSorted.MarkedRectangularOperator
  FieldReaderCycle
open scoped BigOperators Matrix Kronecker

section Congr

variable {K : Type} [CommRing K] {dim : ℕ → ℕ} {n : ℕ} {h h' : Blocks K}

/-- The word block depends only on the blocks of the letters in range. -/
theorem wordBlock_congr_blocks :
    ∀ (W : Word), (∀ x ∈ W, ∀ j i, j < n → i < n → ∀ a b, a < dim x.1 → b < dim x.1 → h x j i a b = h' x j i a b) →
      ∀ j i, i < n → ∀ y' y, Valid dim W y' → Valid dim W y → wordBlock n h W j i y' y = wordBlock n h' W j i y' y
  | [], _, j, i, _, y', y, vy', vy => by cases vy'; cases vy; rfl
  | x :: W, agree, j, i, hi, y', y, vy', vy => by
      rcases vy' with _ | ⟨ha', vy'⟩
      rcases vy with _ | ⟨ha, vy⟩
      simp only [wordBlock]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [agree x (List.mem_cons_self ..) k i k.isLt hi _ _ ha' ha,
        wordBlock_congr_blocks W (fun z hz => agree z (List.mem_cons_of_mem _ hz)) j k k.isLt _ _ vy' vy]

/-- Naturality transfers to blocks agreeing in range. -/
theorem IsNaturalMap.congr_blocks {X Y : Word} {f : List ℕ → List ℕ → K}
    (agree : ∀ x ∈ X ++ Y, ∀ j i, j < n → i < n → ∀ a b, a < dim x.1 → b < dim x.1 → h x j i a b = h' x j i a b)
    (nat : IsNaturalMap dim n h X Y f) : IsNaturalMap dim n h' X Y f := by
  intro i j hi hj y' x vy' vx
  have aX := fun z (hz : z ∈ X) => agree z (List.mem_append_left _ hz)
  have aY := fun z (hz : z ∈ Y) => agree z (List.mem_append_right _ hz)
  have e := nat i j hi hj y' x vy' vx
  rw [sumOver_congr dim Y (fun y vy => by rw [← wordBlock_congr_blocks Y aY j i hi y' y vy' vy]),
    sumOver_congr dim X (fun x' vx' => by rw [← wordBlock_congr_blocks X aX j i hi x' x vx' vx])]
  exact e

end Congr

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}

/-- A function equal to a list composed with a cast is the get of the list. -/
theorem comp_cast_of_ofFn {α : Type} {k : ℕ} (l : List α) (f : Fin k → α) (hl : l = List.ofFn f)
    (h : l.length = k) : f ∘ Fin.cast h = l.get := by
  subst hl
  apply List.ofFn_injective
  rw [ofFn_comp_cast, List.ofFn_get]

/-- A current family equal to a list composed with a cast reads the list. -/
theorem currentAt_comp_cast_ofFn {q₀ : ℕ} {P : Presentation q₀ q₀} {R : ResiduePalette P} {n : ℕ}
    (c : Fin n → R.PortCurrent) (cs : List R.PortCurrent) (hl : cs = List.ofFn c) {m : ℕ} (h : m = n) :
    c ∘ Fin.cast h = (currentAt R cs : Fin m → R.PortCurrent) := by
  subst hl h
  funext k
  simp [currentAt]

/-- **A proportionality read in `ℂ` is a proportionality by a unit of the field**: if `φ (f i) = c φ (g i)` on
a set of indices, `c ≠ 0`, and `g` does not vanish there, then `f = σ g` there for a unit `σ`. -/
theorem exists_unit_of_proportional {K : Type} [Field K] {φ : K →+* ℂ} (inj : Function.Injective φ) {α : Type}
    (S : α → Prop) (f g : α → K) (c : ℂ) (hc : c ≠ 0) (h : ∀ i, S i → φ (f i) = c * φ (g i)) (i₀ : α)
    (hi₀ : S i₀) (hg : g i₀ ≠ 0) : ∃ σ : Kˣ, ∀ i, S i → f i = σ * g i := by
  have hσ : φ (f i₀ / g i₀) = c := by
    rw [map_div₀, h i₀ hi₀, mul_div_assoc, div_self ((map_ne_zero φ).mpr hg), mul_one]
  have ne : f i₀ / g i₀ ≠ 0 := fun e => hc (by rw [← hσ, e, map_zero])
  refine ⟨Units.mk0 _ ne, fun i hi => inj ?_⟩
  rw [map_mul, Units.val_mk0, hσ, h i hi]

/-- Every column of an isometry has a nonzero entry. -/
theorem exists_ne_zero_of_iso {S A : Type} [Fintype S] [DecidableEq A] (B : Matrix S A ℂ) (iso : Bᴴ * B = 1)
    (r : A) : ∃ s, B s r ≠ 0 := by
  by_contra h
  push Not at h
  have e := congrFun (congrFun iso r) r
  simp [Matrix.mul_apply, h] at e

namespace EvenTableLetters

variable (E : EvenTableLetters D DL DR C)

/-- The blocks of the passage of the strand `s` through a letter, read in `ℂ` as one matrix: the entry at
`(a, j), (i, b)` is the entry `(a, b)` of the block `h_(j i)`. -/
def passMatrix (s : Bool) (x : Letter) : Matrix (Fin (E.dim x.1) × Fin q) (Fin q × Fin (E.dim x.1)) ℂ :=
  Matrix.of fun p r => E.K.complexEmbedding (E.pass s x p.2.val r.1.val p.1.val r.2.val)

/-- The natural block of the pass matrix in range is the embedded pass entry. -/
theorem natBlock_passMatrix (s : Bool) (x : Letter) (j i a b : ℕ) (hj : j < q) (hi : i < q) (ha : a < E.dim x.1)
    (hb : b < E.dim x.1) : natBlock (E.passMatrix s x) j i a b = E.K.complexEmbedding (E.pass s x j i a b) := by
  rw [natBlock_lt _ hj hi ha hb]
  rfl

/-- **Naturality over `ℂ` is naturality in the table field**: a map whose image is natural for the blocks
read in `ℂ` is natural for the blocks of the table. -/
theorem isNaturalMap_of_passMatrix (s : Bool) {U V : Word} {f : List ℕ → List ℕ → E.K.K}
    (nat : IsNaturalMap E.dim q (fun x => natBlock (E.passMatrix s x)) U V (fun y x => E.K.complexEmbedding (f y x))) :
    IsNaturalMap E.dim q (E.pass s) U V f :=
  IsNaturalMap.of_map E.K.complexEmbedding_injective
    (nat.congr_blocks fun x _ j i hj hi a b ha hb => by
      rw [natBlock_passMatrix E s x j i a b hj hi ha hb]
      rfl)

/-- The comparison of the coordinates of the letter of a current of `Bank_L` with the chart of the current,
on the numbered coordinates. -/
def bankTL (M : TableBank DL DR false) : Matrix (Fin (E.dim (E.bankN false M))) (Fin L.split.blockCount) ℂ :=
  Matrix.of fun a x => ((E.bankJL M)ᴴ * (DL.labelPacketCut M).chart)
    ((E.eX (bankKey (period := period) (phasePeriod := phasePeriod) DL DR false M)).symm
      (Fin.cast (E.dim_index (bankKey DL DR false M)) a)) x

/-- **The own passage of a current of `Bank_L` in the table** is the transport of the own passage of its
selected packet (Theorem 14.1). -/
theorem bankOwnTransportL (M : TableBank DL DR false) :
    IsBlockTransport (E.passMatrix false (E.bankN false M, false)) (bankPacketL (C := C) M).own.operator (E.bankTL M) :=
  IsBlockTransport.ofNatBlock (E.dim_index (bankKey DL DR false M)) _ (E.bank_iso_l M) _ _ _
    (fun j i a b => E.bank_own_l M j i a b)

/-- **The opposite passage of a current of `Bank_L` in the table** is the transport of the opposite passage of
its selected packet. -/
theorem bank_opp_transport_l (M : TableBank DL DR false) :
    IsBlockTransport (E.passMatrix true (E.bankN false M, false)) (bankPacketL (C := C) M).opposite.operator
      (E.bankTL M) :=
  IsBlockTransport.ofNatBlock (E.dim_index (bankKey DL DR false M)) _ (E.bank_iso_l M) _ _ _
    (fun j i a b => E.bank_opp_l M j i a b)

/-- The source crossing of the shore L at the source one. -/
abbrev srcL (_E : EvenTableLetters D DL DR C) := C.source DL.control (nativeSourceOne (phasePeriod := phasePeriod) C.large)

/-- **The product row of two currents of `Bank_L`** (for Lemma 14.13): the product current, the coisometry and the
placed product, with the laws of Lemma 14.13 at the source one. -/
def bankProductL (M₁ M₂ : TableBank DL DR false) :
    BankCurrentProduct L DL.control DL.root DL.classes (show DL.Label from M₁) (show DL.Label from M₂)
      E.srcL E.srcL E.srcL :=
  (L.exists_bankCurrentProduct DL.control DL.finiteHost DL.finiteSite DL.root DL.line DL.classes DL.size
    DL.sizeLive DL.sizes DL.average M₁ M₂ E.srcL E.srcL E.srcL DR.control.wire DR.control.wireScale
    (MarkedCheckerboardWrapper.table_map_encoderControlWire DR.control)).some

/-- The fine word of a left bank letter is the neutral channel word. -/
theorem bank_fine_l (M : TableBank DL DR false) :
    E.fine (E.bankN false M) = List.ofFn (neutralChannelWord false) :=
  E.fine_key (bankKey DL DR false M)

/-- The current of a left bank letter is zero. -/
theorem bank_current_l (M : TableBank DL DR false) :
    E.current (E.bankN false M) = List.ofFn (0 : Fin 2 → D.residuePalette.PortCurrent) :=
  E.current_key (bankKey DL DR false M)

/-- The fine word of a left bank letter has length two. -/
theorem bank_fine_length (M : TableBank DL DR false) : (E.fine (E.bankN false M)).length = 2 := by
  rw [E.bank_fine_l M, List.length_ofFn]

/-- The fine word of two left bank letters is the appended channel words. -/
theorem wordFine_pairL (M₁ M₂ : TableBank DL DR false) :
    wordFine E.fine [(E.bankN false M₁, false), (E.bankN false M₂, false)] =
      List.ofFn (Fin.append (neutralChannelWord false) (neutralChannelWord false)) := by
  have e : wordFine E.fine [(E.bankN false M₁, false), (E.bankN false M₂, false)] =
      E.fine (E.bankN false M₁) ++ E.fine (E.bankN false M₂) := by
    simp only [wordFine, orFine, List.flatMap_cons, List.flatMap_nil, List.append_nil, Bool.false_eq_true,
      ite_false]
  rw [e, E.bank_fine_l, E.bank_fine_l]
  exact (List.ofFn_fin_append _ _).symm

/-- The fine word of one left bank letter is its channel word. -/
theorem wordFine_singleL (M : TableBank DL DR false) :
    wordFine E.fine [(E.bankN false M, false)] = List.ofFn (neutralChannelWord false) := by
  simp [wordFine, orFine, E.bank_fine_l]

/-- The current word of two left bank letters is zero. -/
theorem wordCurrent_pairL (M₁ M₂ : TableBank DL DR false) :
    wordCurrent D.residuePalette E.current [(E.bankN false M₁, false), (E.bankN false M₂, false)] =
      List.ofFn (0 : Fin (2 + 2) → D.residuePalette.PortCurrent) := by
  have e : wordCurrent D.residuePalette E.current [(E.bankN false M₁, false), (E.bankN false M₂, false)] =
      E.current (E.bankN false M₁) ++ E.current (E.bankN false M₂) := by
    simp only [wordCurrent, orCurrent, List.flatMap_cons, List.flatMap_nil, List.append_nil, Bool.false_eq_true,
      ite_false]
  rw [e, E.bank_current_l, E.bank_current_l, ← List.ofFn_fin_append]
  congr 1
  funext i
  refine Fin.addCases (fun k => ?_) (fun k => ?_) i
  · rw [Fin.append_left]; rfl
  · rw [Fin.append_right]; rfl

/-- The current word of one left bank letter is zero. -/
theorem wordCurrent_singleL (M : TableBank DL DR false) :
    wordCurrent D.residuePalette E.current [(E.bankN false M, false)] =
      List.ofFn (0 : Fin 2 → D.residuePalette.PortCurrent) := by
  simp [wordCurrent, orCurrent, E.bank_current_l]

/-- The fine word of two left bank letters has length four. -/
theorem length_pairL (M₁ M₂ : TableBank DL DR false) :
    (wordFine E.fine [(E.bankN false M₁, false), (E.bankN false M₂, false)]).length = 2 + 2 := by
  rw [E.wordFine_pairL, List.length_ofFn]

/-- The fine word of one left bank letter has length two. -/
theorem length_singleL (M : TableBank DL DR false) :
    (wordFine E.fine [(E.bankN false M, false)]).length = 2 := by
  rw [E.wordFine_singleL, List.length_ofFn]

/-- **The placed product of two currents of `Bank_L` on the words of the table** (Section 14): the actual
product gadget read from the physical word of `[M₁, M₂]` to that of `[M₁₂]`. -/
def productGadgetL (M₁ M₂ : TableBank DL DR false) :
    MarkedRectangularOperator D.residuePalette
      (wordFine E.fine [(E.bankN false M₁, false), (E.bankN false M₂, false)]).get
      (wordFine E.fine [(E.bankN false (E.bankProductL M₁ M₂).output, false)]).get
      (currentAt D.residuePalette (wordCurrent D.residuePalette E.current
        [(E.bankN false M₁, false), (E.bankN false M₂, false)]))
      (currentAt D.residuePalette (wordCurrent D.residuePalette E.current
        [(E.bankN false (E.bankProductL M₁ M₂).output, false)])) :=
  recastOperator (L.markedBankCurrentProduct DL.control (show DL.Label from M₁).selected
      (show DL.Label from M₂).selected (E.bankProductL M₁ M₂).output.selected)
    (E.length_pairL M₁ M₂) (E.length_singleL _)
    (comp_cast_of_ofFn _ _ (E.wordFine_pairL M₁ M₂) _) (comp_cast_of_ofFn _ _ (E.wordFine_singleL _) _)
    (currentAt_comp_cast_ofFn _ _ (E.wordCurrent_pairL M₁ M₂) _) (currentAt_comp_cast_ofFn _ _ (E.wordCurrent_singleL _) _)

/-- The comparison of the coordinates of a current of `Bank_L` with its chart. -/
abbrev bankBL (M : TableBank DL DR false) : Matrix (E.S (bankKey (period := period) (phasePeriod := phasePeriod) DL DR false M))
    (Fin L.split.blockCount) ℂ :=
  (E.bankJL M)ᴴ * (DL.labelPacketCut M).chart

omit [Nonempty (Fin q)] in
/-- The unnormalized left atom chart is the scaled label packet chart. -/
theorem unnormalized_chart_l (M : TableBank DL DR false) :
    L.unnormalizedPhysicalAtomChart (show DL.Label from M).selected.representative DL.root =
      L.codeAtomLength DL.root • (DL.labelPacketCut M).chart := by
  rw [DL.labelPacketCut_chart]
  unfold NativeUniformCodeModel.unnormalizedPhysicalAtomChart NativeUniformCodeModel.physicalCarriedAtomChart
  rw [Matrix.mul_smul]

/-- The scale of the product of two currents of `Bank_L` read in the letter coordinates. -/
def productScaleL (M₁ M₂ : TableBank DL DR false) : ℂ :=
  D.presentation.field.complexEmbedding ((E.bankProductL M₁ M₂).scale : D.presentation.field.K) *
    L.codeAtomLength DL.root * star (L.codeAtomLength DL.root) * star (L.codeAtomLength DL.root)

/-- **The compressed placed product** (Section 14): in the letter coordinates the placed product of two
currents of `Bank_L` is `κ B₁₂ R₁₂ (B₁ ⊗ B₂)ᴴ`. -/
theorem productReadL (M₁ M₂ : TableBank DL DR false) (a b n : ℕ)
    (ha : a < (E.letter (bankKey DL DR false M₁)).dim) (hb : b < (E.letter (bankKey DL DR false M₂)).dim)
    (hn : n < (E.letter (bankKey DL DR false (E.bankProductL M₁ M₂).output)).dim) :
    E.K.complexEmbedding (compress E.ι E.fine E.embed [(E.bankN false M₁, false), (E.bankN false M₂, false)]
        [(E.bankN false (E.bankProductL M₁ M₂).output, false)] (E.productGadgetL M₁ M₂).table [n] [a, b]) =
      E.productScaleL M₁ M₂ * (E.bankBL (E.bankProductL M₁ M₂).output * (E.bankProductL M₁ M₂).product *
        (E.bankBL M₁ ⊗ₖ E.bankBL M₂)ᴴ) ((E.eX (bankKey DL DR false (E.bankProductL M₁ M₂).output)).symm ⟨n, hn⟩)
        ((E.eX (bankKey DL DR false M₁)).symm ⟨a, ha⟩, (E.eX (bankKey DL DR false M₂)).symm ⟨b, hb⟩) := by
  let G := L.markedBankCurrentProduct DL.control (show DL.Label from M₁).selected
      (show DL.Label from M₂).selected (E.bankProductL M₁ M₂).output.selected
  have hTab : ∀ y x, D.presentation.field.complexEmbedding ((E.productGadgetL M₁ M₂).table y x) =
      (Matrix.of fun y x => D.presentation.field.complexEmbedding (G.table y x))
        (y ∘ Fin.cast (E.length_singleL _).symm) (x ∘ Fin.cast (E.length_pairL M₁ M₂).symm) := by
    intro y x
    unfold productGadgetL
    rw [recastOperator_table]
    rfl
  rw [compress_pairSingle E.ι E.ι_emb E.star_emb E.fine E.embed (E.bank_fine_length M₁) (E.bank_fine_length M₂)
    (E.bank_fine_length (E.bankProductL M₁ M₂).output) (E.bankJL M₁) (E.bankJL M₂) (E.bankJL (E.bankProductL M₁ M₂).output)
    (E.eX (bankKey DL DR false M₁)) (E.eX (bankKey DL DR false M₂))
    (E.eX (bankKey DL DR false (E.bankProductL M₁ M₂).output))
    (E.embed_read (bankKey DL DR false M₁)) (E.embed_read (bankKey DL DR false M₂))
    (E.embed_read (bankKey DL DR false (E.bankProductL M₁ M₂).output)) _
    (Matrix.of fun y x => D.presentation.field.complexEmbedding (G.table y x)) (E.length_singleL _) (E.length_pairL M₁ M₂) hTab
    a b n ha hb hn]
  have read := (E.bankProductL M₁ M₂).read.1
  have hF : (Matrix.of fun y x => D.presentation.field.complexEmbedding (G.table y x)) =
      D.presentation.field.complexEmbedding ((E.bankProductL M₁ M₂).scale : D.presentation.field.K) •
        (L.unnormalizedPhysicalAtomChart (E.bankProductL M₁ M₂).output.selected.representative DL.root *
          (E.bankProductL M₁ M₂).product *
          (orderedProductChart (L.unnormalizedPhysicalAtomChart (show DL.Label from M₁).selected.representative DL.root)
            (L.unnormalizedPhysicalAtomChart (show DL.Label from M₂).selected.representative DL.root))ᴴ) := by
    rw [← read]
    rfl
  rw [hF, pairSingle_chartSum, unnormalized_chart_l (DR := DR) M₁, unnormalized_chart_l (DR := DR) M₂,
    unnormalized_chart_l (DR := DR) (show TableBank DL DR false from (E.bankProductL M₁ M₂).output)]
  simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.kronecker_smul, Matrix.smul_kronecker,
    Matrix.conjTranspose_smul, Matrix.smul_apply, smul_eq_mul, productScaleL]
  ring

/-- The product map of two currents of `Bank_L` in the table: the compression of the placed product. -/
def productMapL (M₁ M₂ : TableBank DL DR false) (y x : List ℕ) : E.K.K :=
  compress E.ι E.fine E.embed [(E.bankN false M₁, false), (E.bankN false M₂, false)]
    [(E.bankN false (E.bankProductL M₁ M₂).output, false)] (E.productGadgetL M₁ M₂).table y x

/-- The passage of the strand `s` through a current of `Bank_L`: own for `s = false`, opposite for `s = true`. -/
def bankStrandL (s : Bool) (M : TableBank DL DR false) : Matrix (Fin L.split.blockCount × Fin q) (Fin q × Fin L.split.blockCount) ℂ :=
  if s then (bankPacketL (C := C) M).opposite.operator else (bankPacketL (C := C) M).own.operator

/-- The pass matrix of a left bank letter transports the bank strand. -/
theorem bank_transport_l (s : Bool) (M : TableBank DL DR false) :
    IsBlockTransport (E.passMatrix s (E.bankN false M, false)) (bankStrandL (C := C) s M) (E.bankTL M) := by
  cases s
  · exact E.bankOwnTransportL M
  · exact E.bank_opp_transport_l M

/-- **The product intertwines the passages** (Section 14): `R₁₂` intertwines the successive passage of
`M₁ ⊗ M₂` with the passage of `M₁₂`, for the own and the opposite strand. -/
theorem product_intertwineL (s : Bool) (M₁ M₂ : TableBank DL DR false) :
    bankStrandL (C := C) s (E.bankProductL M₁ M₂).output *
        ((1 : Matrix (Fin q) (Fin q) ℂ) ⊗ₖ (E.bankProductL M₁ M₂).product) =
      ((E.bankProductL M₁ M₂).product ⊗ₖ (1 : Matrix (Fin q) (Fin q) ℂ)) *
        successiveCarrierPassage (bankStrandL (C := C) s M₁) (bankStrandL (C := C) s M₂) := by
  cases s
  · simp only [bankStrandL, Bool.false_eq_true, ite_false]
    rw [(bankPacketL (C := C) (E.bankProductL M₁ M₂).output).ownRead, (bankPacketL (C := C) M₁).ownRead,
      (bankPacketL (C := C) M₂).ownRead]
    exact (E.bankProductL M₁ M₂).own.1
  · simp only [bankStrandL, ite_true]
    rw [(bankPacketL (C := C) (E.bankProductL M₁ M₂).output).oppositeRead, (bankPacketL (C := C) M₁).oppositeRead,
      (bankPacketL (C := C) M₂).oppositeRead]
    exact (E.bankProductL M₁ M₂).opposite.1

/-- **The product of two currents of `Bank_L` is natural for both strands** (Section 14), read in the table. -/
theorem productMapL_natural (s : Bool) (M₁ M₂ : TableBank DL DR false) :
    IsNaturalMap E.dim q (E.pass s) [(E.bankN false M₁, false), (E.bankN false M₂, false)]
      [(E.bankN false (E.bankProductL M₁ M₂).output, false)] (E.productMapL M₁ M₂) := by
  apply E.isNaturalMap_of_passMatrix s
  refine isNaturalMap_of_transport (E.passMatrix s) _ _
    (isBlockTransport_single _ (E.bank_transport_l s (E.bankProductL M₁ M₂).output))
    (isBlockTransport_pair _ (E.bank_transport_l s M₁) (E.bank_transport_l s M₂))
    (E.productScaleL M₁ M₂ • (E.bankProductL M₁ M₂).product) (fun j i => ?_) _ (fun y x => ?_)
  · rw [Matrix.smul_mul, Matrix.mul_smul, passageBlock_mul_of_intertwine _ _ _ (E.product_intertwineL s M₁ M₂)]
  · obtain ⟨n, ⟨⟩⟩ := y
    obtain ⟨a, b, ⟨⟩⟩ := x
    have hn : n.val < (E.letter (bankKey DL DR false (E.bankProductL M₁ M₂).output)).dim :=
      (E.dim_index _) ▸ n.isLt
    have ha : a.val < (E.letter (bankKey DL DR false M₁)).dim := (E.dim_index _) ▸ a.isLt
    have hb : b.val < (E.letter (bankKey DL DR false M₂)).dim := (E.dim_index _) ▸ b.isLt
    change E.K.complexEmbedding (E.productMapL M₁ M₂ [n.val] [a.val, b.val]) = _
    unfold productMapL
    rw [E.productReadL M₁ M₂ a.val b.val n.val ha hb hn]
    rw [transport_pairSingle (E.bankN false M₁, false) (E.bankN false M₂, false)
      (E.bankN false (E.bankProductL M₁ M₂).output, false) (E.bankTL M₁) (E.bankTL M₂)
      (E.bankTL (E.bankProductL M₁ M₂).output) _ _ n a b]
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply, bankTL, Matrix.of_apply]
    rfl

/-- An old letter has as many currents as fine letters. -/
theorem currentLength_old (x : ℕ) (hx : x ∈ E.oldLetters) : (E.current x).length = (E.fine x).length := by
  obtain ⟨k, rfl⟩ := (E.mem_oldLetters x).mp hx
  rw [E.current_key k, E.fine_key k, List.length_ofFn, List.length_ofFn]

/-- **A placed map between words of old letters, bent along its output, is an actual state** (Theorem 14.1):
the state `bendState X f` of the compressed map `f` on `X ++ dualWord Y`. -/
theorem actualState_bend (Mi : MarkedMirrorPlacement D.residuePalette)
    (edge : ∀ x y, D.presentation.field.complexEmbedding (D.presentation.block x y ^ (Mi.period - 1)) =
      star (D.presentation.field.complexEmbedding (D.presentation.block x y)))
    (left : ∀ m x, D.presentation.field.complexEmbedding (D.presentation.leftFields.get (Mi.leftLabel m) x) =
      star (D.presentation.field.complexEmbedding (D.presentation.leftFields.get m x)))
    (right : ∀ m y, D.presentation.field.complexEmbedding (D.presentation.rightFields.get (Mi.rightLabel m) y) =
      star (D.presentation.field.complexEmbedding (D.presentation.rightFields.get m y)))
    (X Y : Word) (hXY : ∀ a ∈ X ++ Y, a.1 ∈ E.oldLetters)
    (G : MarkedRectangularOperator D.residuePalette (wordFine E.fine X).get (wordFine E.fine Y).get
      (currentAt D.residuePalette (wordCurrent D.residuePalette E.current X))
      (currentAt D.residuePalette (wordCurrent D.residuePalette E.current Y))) :
    E.ActualState (X ++ WordNode.dualWord Y)
      (bendState X (fun y x => compress E.ι E.fine E.embed X Y G.table y x)) := by
  obtain ⟨G', hG'⟩ := exists_bentCoupon E.K.complexEmbedding_injective E.star_emb E.ι E.ι_emb Mi edge left right
    E.fine E.embed E.current E.dim X Y (fun a ha => E.currentLength_old a.1 (hXY a ha)) G
  refine ⟨G', 1, one_ne_zero, fun o vo => ?_⟩
  have vu := valid_take_of_append vo
  have vw := valid_reverse_of_dualWord (valid_drop_of_append vo)
  have lu := List.Forall₂.length_eq vu
  have split : o = o.take X.length ++ (o.drop X.length).reverse.reverse := by simp
  rw [one_mul, split, hG' _ _ vu vw, bendState_append X _ _ _ (by simpa using lu.symm)]
  simp

/-- The placed vacuum of a current of `Bank_L` (for Lemma 14.20) with its field scale. -/
def vacNativeL (M : TableBank DL DR false) :
    Σ' G : MarkedRectangularOperator D.residuePalette Fin.elim0 (neutralChannelWord false) 0 0,
      { s : D.presentation.field.Kˣ // ∀ y x, D.presentation.field.complexEmbedding (G.table y x) =
        D.presentation.field.complexEmbedding (s : D.presentation.field.K) *
          L.unnormalizedPhysicalAtomChart (show DL.Label from M).selected.representative DL.root y DL.root } :=
  let h := L.exists_markedBankVacuum DL.control DL.typed DL.line (show DL.Label from M).selected
  ⟨h.choose, h.choose_spec.choose, h.choose_spec.choose_spec⟩

/-- **The placed vacuum of a current of `Bank_L` on the words of the table**: a placed map from the empty word
to the physical word of `[M]`. -/
def vacGadgetL (M : TableBank DL DR false) :
    MarkedRectangularOperator D.residuePalette (wordFine E.fine []).get (wordFine E.fine [(E.bankN false M, false)]).get
      (currentAt D.residuePalette (wordCurrent D.residuePalette E.current []))
      (currentAt D.residuePalette (wordCurrent D.residuePalette E.current [(E.bankN false M, false)])) :=
  recastOperator (vacNativeL M).1 rfl (E.length_singleL M) (funext fun k => k.elim0)
    (comp_cast_of_ofFn _ _ (E.wordFine_singleL M) _) (funext fun k => k.elim0)
    (currentAt_comp_cast_ofFn _ _ (E.wordCurrent_singleL M) _)

/-- The vacuum map of a current of `Bank_L`: the compression of its placed vacuum, a map from the empty word. -/
def vacMapL (M : TableBank DL DR false) (y x : List ℕ) : E.K.K :=
  compress E.ι E.fine E.embed [] [(E.bankN false M, false)] (E.vacGadgetL M).table y x

/-- The scale of the vacuum of a current of `Bank_L` read in the letter coordinates. -/
def vacScaleL (M : TableBank DL DR false) : ℂ :=
  D.presentation.field.complexEmbedding (((vacNativeL M).2 : D.presentation.field.Kˣ) : D.presentation.field.K) *
    L.codeAtomLength DL.root

/-- The left vacuum map, as a sum over colourings. -/
theorem vacMapL_sum (M : TableBank DL DR false) (a : ℕ) :
    E.vacMapL M [a] [] = ∑ y : Fin 2 → Fin q ⊕ Fin q,
      star (E.embed (E.bankN false M) a (List.ofFn y)) * E.ι ((vacNativeL M).1.table y Fin.elim0) := by
  unfold vacMapL
  refine compress_nil_single_recast E.ι E.fine E.embed _ 2 (E.length_singleL M) _ _ (fun y x => ?_) a
  unfold vacGadgetL
  rw [recastOperator_table]
  congr 1
  funext k
  exact k.elim0

/-- **The compressed vacuum** (for Lemma 14.20): `κ_M B_M(a, root)`. -/
theorem vacMapL_read (M : TableBank DL DR false) (a : ℕ) (ha : a < (E.letter (bankKey DL DR false M)).dim) :
    E.K.complexEmbedding (E.vacMapL M [a] []) =
      vacScaleL M * E.bankBL M ((E.eX (bankKey DL DR false M)).symm ⟨a, ha⟩) DL.root := by
  rw [E.vacMapL_sum, map_sum]
  simp only [map_mul, E.star_emb, E.ι_emb, (vacNativeL M).2.2]
  have e := fun y => E.embed_read (bankKey DL DR false M) ⟨a, ha⟩ y
  simp only at e
  simp only [unnormalized_chart_l (DR := DR) M, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply,
    Matrix.conjTranspose_apply, vacScaleL, Finset.mul_sum]
  exact Finset.sum_congr rfl fun y _ => by erw [e y]; ring

/-- **The flagged vacuum of a current of `Bank_L` is natural for the opposite strand** (Lemma 14.13). -/
theorem vacStateL_natural (M : TableBank DL DR false) :
    IsNaturalState E.dim q (E.pass true) [(E.bankN false M, true)] (bendState [] (E.vacMapL M)) := by
  have nat := isNaturalState_placed E.K.complexEmbedding_injective E.star_emb E.ι E.ι_emb
    (DL.labelPacketCut M).chart (E.bankJL M) (E.eX (bankKey DL DR false M)) (E.bank_iso_l M)
    (E.embed (E.bankN false M)) (E.embed_read (bankKey DL DR false M)) (x := (E.bankN false M, false))
    (E.dim_index (bankKey DL DR false M)) (E.pass true) (bankPacketL (C := C) M).opposite.operator
    (fun j i a b => E.bank_opp_l M j i a b) (fun y => (vacNativeL M).1.table y Fin.elim0) (vacScaleL M)
    (Pi.single DL.root 1) (fun y => ?_) (fun j i => ?_)
  · have sa : ∀ j i a b, star (E.pass true (E.bankN false M, false) j i a b) = E.pass true (E.bankN false M, false) j i b a :=
      fun j i a b => (E.magic true).selfAdjoint _ (E.bankKey_mem false M) j i a b
    refine IsNaturalState.congr_valid (fun l vl => ?_) (IsNaturalState.flag sa
      (fun j i a b => E.mate true (E.bankN false M, false) (E.bankKey_mem false M) j i a b) nat)
    obtain ⟨a, rfl⟩ : ∃ a, l = [a] := by
      rcases vl with _ | ⟨_, hrest⟩
      rcases hrest
      exact ⟨_, rfl⟩
    simp only [bendState, List.drop_zero, List.take_zero, List.reverse_singleton, List.length_nil]
    rw [E.vacMapL_sum]
    rfl
  · have hu := congrFun (congrFun (unnormalized_chart_l (DR := DR) M) y) DL.root
    rw [Matrix.smul_apply, smul_eq_mul] at hu
    rw [(vacNativeL M).2.2, hu, Matrix.mulVec_single_one, vacScaleL]
    simp only [Matrix.col_apply]
    ring
  · rw [(bankPacketL (C := C) M).oppositeRead]
    exact DL.opposite_vacuum_natural DR.control M E.srcL j i

/-- **The placed adjoint product of two currents of `Bank_L` on the words of the table** (Section 14): the
mirror adjoint of the placed product, from the physical word of `[M₁₂]` to that of `[M₁, M₂]`. -/
def productAdjGadgetL (M₁ M₂ : TableBank DL DR false) :
    MarkedRectangularOperator D.residuePalette
      (wordFine E.fine [(E.bankN false (E.bankProductL M₁ M₂).output, false)]).get
      (wordFine E.fine [(E.bankN false M₁, false), (E.bankN false M₂, false)]).get
      (currentAt D.residuePalette (wordCurrent D.residuePalette E.current
        [(E.bankN false (E.bankProductL M₁ M₂).output, false)]))
      (currentAt D.residuePalette (wordCurrent D.residuePalette E.current
        [(E.bankN false M₁, false), (E.bankN false M₂, false)])) :=
  recastOperator ((L.markedBankCurrentProduct DL.control (show DL.Label from M₁).selected
      (show DL.Label from M₂).selected (E.bankProductL M₁ M₂).output.selected).adjoint DL.control.mirror)
    (E.length_singleL _) (E.length_pairL M₁ M₂)
    (comp_cast_of_ofFn _ _ (E.wordFine_singleL _) _) (comp_cast_of_ofFn _ _ (E.wordFine_pairL M₁ M₂) _)
    (currentAt_comp_cast_ofFn _ _ (E.wordCurrent_singleL _) _) (currentAt_comp_cast_ofFn _ _ (E.wordCurrent_pairL M₁ M₂) _)

/-- The scale of the adjoint product of two currents of `Bank_L` read in the letter coordinates. -/
def productAdjScaleL (M₁ M₂ : TableBank DL DR false) : ℂ :=
  D.presentation.field.complexEmbedding (DL.control.conjugate ((E.bankProductL M₁ M₂).scale : D.presentation.field.K)) *
    L.codeAtomLength DL.root * L.codeAtomLength DL.root * star (L.codeAtomLength DL.root)

/-- **The compressed adjoint product** (Section 14): `κ' (B₁ ⊗ B₂) R₁₂ᴴ B₁₂ᴴ`. -/
theorem productAdjReadL (M₁ M₂ : TableBank DL DR false) (a b n : ℕ)
    (ha : a < (E.letter (bankKey DL DR false M₁)).dim) (hb : b < (E.letter (bankKey DL DR false M₂)).dim)
    (hn : n < (E.letter (bankKey DL DR false (E.bankProductL M₁ M₂).output)).dim) :
    E.K.complexEmbedding (compress E.ι E.fine E.embed [(E.bankN false (E.bankProductL M₁ M₂).output, false)]
        [(E.bankN false M₁, false), (E.bankN false M₂, false)] (E.productAdjGadgetL M₁ M₂).table [a, b] [n]) =
      E.productAdjScaleL M₁ M₂ * ((E.bankBL M₁ ⊗ₖ E.bankBL M₂) * (E.bankProductL M₁ M₂).productᴴ *
        (E.bankBL (E.bankProductL M₁ M₂).output)ᴴ)
        ((E.eX (bankKey DL DR false M₁)).symm ⟨a, ha⟩, (E.eX (bankKey DL DR false M₂)).symm ⟨b, hb⟩)
        ((E.eX (bankKey DL DR false (E.bankProductL M₁ M₂).output)).symm ⟨n, hn⟩) := by
  let G := (L.markedBankCurrentProduct DL.control (show DL.Label from M₁).selected
      (show DL.Label from M₂).selected (E.bankProductL M₁ M₂).output.selected).adjoint DL.control.mirror
  have hTab : ∀ x y, D.presentation.field.complexEmbedding ((E.productAdjGadgetL M₁ M₂).table x y) =
      (Matrix.of fun x y => D.presentation.field.complexEmbedding (G.table x y))
        (x ∘ Fin.cast (E.length_pairL M₁ M₂).symm) (y ∘ Fin.cast (E.length_singleL _).symm) := by
    intro x y
    unfold productAdjGadgetL
    rw [recastOperator_table]
    rfl
  rw [compress_singlePair E.ι E.ι_emb E.star_emb E.fine E.embed (E.bank_fine_length M₁) (E.bank_fine_length M₂)
    (E.bank_fine_length (E.bankProductL M₁ M₂).output) (E.bankJL M₁) (E.bankJL M₂) (E.bankJL (E.bankProductL M₁ M₂).output)
    (E.eX (bankKey DL DR false M₁)) (E.eX (bankKey DL DR false M₂))
    (E.eX (bankKey DL DR false (E.bankProductL M₁ M₂).output))
    (E.embed_read (bankKey DL DR false M₁)) (E.embed_read (bankKey DL DR false M₂))
    (E.embed_read (bankKey DL DR false (E.bankProductL M₁ M₂).output)) _
    (Matrix.of fun x y => D.presentation.field.complexEmbedding (G.table x y)) (E.length_singleL _) (E.length_pairL M₁ M₂)
    hTab a b n ha hb hn]
  have read := (E.bankProductL M₁ M₂).read.2
  have hF : (Matrix.of fun x y => D.presentation.field.complexEmbedding (G.table x y)) =
      D.presentation.field.complexEmbedding (DL.control.conjugate ((E.bankProductL M₁ M₂).scale : D.presentation.field.K)) •
        (orderedProductChart (L.unnormalizedPhysicalAtomChart (show DL.Label from M₁).selected.representative DL.root)
            (L.unnormalizedPhysicalAtomChart (show DL.Label from M₂).selected.representative DL.root) *
          (E.bankProductL M₁ M₂).productᴴ *
          (L.unnormalizedPhysicalAtomChart (E.bankProductL M₁ M₂).output.selected.representative DL.root)ᴴ) := by
    rw [← read]
    rfl
  rw [hF, singlePair_chartSum, unnormalized_chart_l (DR := DR) M₁, unnormalized_chart_l (DR := DR) M₂,
    unnormalized_chart_l (DR := DR) (show TableBank DL DR false from (E.bankProductL M₁ M₂).output)]
  simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.kronecker_smul, Matrix.smul_kronecker,
    Matrix.conjTranspose_smul, Matrix.smul_apply, smul_eq_mul, productAdjScaleL]
  ring

/-- The adjoint product map of two currents of `Bank_L` in the table. -/
def productAdjMapL (M₁ M₂ : TableBank DL DR false) (y x : List ℕ) : E.K.K :=
  compress E.ι E.fine E.embed [(E.bankN false (E.bankProductL M₁ M₂).output, false)]
    [(E.bankN false M₁, false), (E.bankN false M₂, false)] (E.productAdjGadgetL M₁ M₂).table y x

/-- **The adjoint product intertwines the passages** (Section 14). -/
theorem productAdj_intertwineL (s : Bool) (M₁ M₂ : TableBank DL DR false) :
    successiveCarrierPassage (bankStrandL (C := C) s M₁) (bankStrandL (C := C) s M₂) *
        ((1 : Matrix (Fin q) (Fin q) ℂ) ⊗ₖ (E.bankProductL M₁ M₂).productᴴ) =
      ((E.bankProductL M₁ M₂).productᴴ ⊗ₖ (1 : Matrix (Fin q) (Fin q) ℂ)) *
        bankStrandL (C := C) s (E.bankProductL M₁ M₂).output := by
  cases s
  · simp only [bankStrandL, Bool.false_eq_true, ite_false]
    rw [(bankPacketL (C := C) (E.bankProductL M₁ M₂).output).ownRead, (bankPacketL (C := C) M₁).ownRead,
      (bankPacketL (C := C) M₂).ownRead]
    exact (E.bankProductL M₁ M₂).own.2
  · simp only [bankStrandL, ite_true]
    rw [(bankPacketL (C := C) (E.bankProductL M₁ M₂).output).oppositeRead, (bankPacketL (C := C) M₁).oppositeRead,
      (bankPacketL (C := C) M₂).oppositeRead]
    exact (E.bankProductL M₁ M₂).opposite.2

/-- **The adjoint product is natural for both strands** (Section 14), read in the table. -/
theorem productAdjMapL_natural (s : Bool) (M₁ M₂ : TableBank DL DR false) :
    IsNaturalMap E.dim q (E.pass s) [(E.bankN false (E.bankProductL M₁ M₂).output, false)]
      [(E.bankN false M₁, false), (E.bankN false M₂, false)] (E.productAdjMapL M₁ M₂) := by
  apply E.isNaturalMap_of_passMatrix s
  refine isNaturalMap_of_transport (E.passMatrix s) _ _
    (isBlockTransport_pair _ (E.bank_transport_l s M₁) (E.bank_transport_l s M₂))
    (isBlockTransport_single _ (E.bank_transport_l s (E.bankProductL M₁ M₂).output))
    (E.productAdjScaleL M₁ M₂ • (E.bankProductL M₁ M₂).productᴴ) (fun j i => ?_) _ (fun y x => ?_)
  · rw [Matrix.smul_mul, Matrix.mul_smul, passageBlock_mul_of_intertwine _ _ _ (E.productAdj_intertwineL s M₁ M₂)]
  · obtain ⟨a, b, ⟨⟩⟩ := y
    obtain ⟨n, ⟨⟩⟩ := x
    have hn : n.val < (E.letter (bankKey DL DR false (E.bankProductL M₁ M₂).output)).dim :=
      (E.dim_index _) ▸ n.isLt
    have ha : a.val < (E.letter (bankKey DL DR false M₁)).dim := (E.dim_index _) ▸ a.isLt
    have hb : b.val < (E.letter (bankKey DL DR false M₂)).dim := (E.dim_index _) ▸ b.isLt
    change E.K.complexEmbedding (E.productAdjMapL M₁ M₂ [a.val, b.val] [n.val]) = _
    unfold productAdjMapL
    rw [E.productAdjReadL M₁ M₂ a.val b.val n.val ha hb hn]
    rw [transport_singlePair (E.bankN false M₁, false) (E.bankN false M₂, false)
      (E.bankN false (E.bankProductL M₁ M₂).output, false) (E.bankTL M₁) (E.bankTL M₂)
      (E.bankTL (E.bankProductL M₁ M₂).output) _ _ n a b]
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply, bankTL, Matrix.of_apply]
    rfl

/-- The numbered coordinates of a letter as the coordinates of its key. -/
def coordEquiv (k : EntranceTableKey D period phasePeriod DL DR) : Fin (E.dim (tableLetterIndex D DL DR k)) ≃ E.S k :=
  (finCongr (E.dim_index k)).trans (E.eX k).symm

/-- The inverse key equivalence at a value is the coordinate equivalence. -/
theorem coordEquiv_apply (k : EntranceTableKey D period phasePeriod DL DR) (a : Fin (E.dim (tableLetterIndex D DL DR k)))
    (ha : a.val < (E.letter k).dim) : (E.eX k).symm ⟨a.val, ha⟩ = E.coordEquiv k a := rfl

/-- The product state of two currents of `Bank_L`: the product map bent along its output, on
`[(M₁, false), (M₂, false), (M₁₂, true)]`. -/
def productStateL (M₁ M₂ : TableBank DL DR false) : List ℕ → E.K.K :=
  bendState [(E.bankN false M₁, false), (E.bankN false M₂, false)] (E.productMapL M₁ M₂)

/-- The adjoint product state: the adjoint product map bent along its output, on
`[(M₁₂, false), (M₂, true), (M₁, true)]`. -/
def productAdjStateL (M₁ M₂ : TableBank DL DR false) : List ℕ → E.K.K :=
  bendState [(E.bankN false (E.bankProductL M₁ M₂).output, false)] (E.productAdjMapL M₁ M₂)

/-- The flagged vacuum of a current of `Bank_L`, on `[(M, true)]`. -/
def vacStateL (M : TableBank DL DR false) : List ℕ → E.K.K := bendState [] (E.vacMapL M)

/-- The embedded left vacuum state at a coordinate is the conjugate of the scaled left bank entry
    at the root. -/
theorem vacStateL_read (M : TableBank DL DR false) (a : Fin (E.dim (E.bankN false M))) :
    E.K.complexEmbedding (E.vacStateL M [a.val]) =
      star (vacScaleL M * E.bankBL M (E.coordEquiv (bankKey DL DR false M) a) DL.root) := by
  have ha : a.val < (E.letter (bankKey DL DR false M)).dim := (E.dim_index _) ▸ a.isLt
  rw [vacStateL, show [a.val] = ([] : List ℕ) ++ [a.val] from rfl, bendState_append [] _ [] [a.val] rfl,
    E.star_emb, List.reverse_singleton, E.vacMapL_read M a.val ha, E.coordEquiv_apply _ a ha]

/-- The left product state read through the embedding. -/
theorem productStateL_read (M₁ M₂ : TableBank DL DR false) (a : Fin (E.dim (E.bankN false M₁)))
    (b : Fin (E.dim (E.bankN false M₂))) (n : Fin (E.dim (E.bankN false (E.bankProductL M₁ M₂).output))) :
    E.K.complexEmbedding (E.productStateL M₁ M₂ [a.val, b.val, n.val]) =
      star (E.productScaleL M₁ M₂ * (E.bankBL (E.bankProductL M₁ M₂).output * (E.bankProductL M₁ M₂).product *
        (E.bankBL M₁ ⊗ₖ E.bankBL M₂)ᴴ) (E.coordEquiv (bankKey DL DR false (E.bankProductL M₁ M₂).output) n)
        (E.coordEquiv (bankKey DL DR false M₁) a, E.coordEquiv (bankKey DL DR false M₂) b)) := by
  have ha : a.val < (E.letter (bankKey DL DR false M₁)).dim := (E.dim_index _) ▸ a.isLt
  have hb : b.val < (E.letter (bankKey DL DR false M₂)).dim := (E.dim_index _) ▸ b.isLt
  have hn : n.val < (E.letter (bankKey DL DR false (E.bankProductL M₁ M₂).output)).dim := (E.dim_index _) ▸ n.isLt
  rw [productStateL, show [a.val, b.val, n.val] = [a.val, b.val] ++ [n.val] from rfl,
    bendState_append _ _ [a.val, b.val] [n.val] rfl, E.star_emb, List.reverse_singleton]
  unfold productMapL
  rw [E.productReadL M₁ M₂ a.val b.val n.val ha hb hn, E.coordEquiv_apply _ a ha, E.coordEquiv_apply _ b hb,
    E.coordEquiv_apply _ n hn]

/-- The left product adjoint state read through the embedding. -/
theorem productAdjStateL_read (M₁ M₂ : TableBank DL DR false) (a : Fin (E.dim (E.bankN false M₁)))
    (b : Fin (E.dim (E.bankN false M₂))) (n : Fin (E.dim (E.bankN false (E.bankProductL M₁ M₂).output))) :
    E.K.complexEmbedding (E.productAdjStateL M₁ M₂ [n.val, b.val, a.val]) =
      star (E.productAdjScaleL M₁ M₂ * ((E.bankBL M₁ ⊗ₖ E.bankBL M₂) * (E.bankProductL M₁ M₂).productᴴ *
        (E.bankBL (E.bankProductL M₁ M₂).output)ᴴ)
        (E.coordEquiv (bankKey DL DR false M₁) a, E.coordEquiv (bankKey DL DR false M₂) b)
        (E.coordEquiv (bankKey DL DR false (E.bankProductL M₁ M₂).output) n)) := by
  have ha : a.val < (E.letter (bankKey DL DR false M₁)).dim := (E.dim_index _) ▸ a.isLt
  have hb : b.val < (E.letter (bankKey DL DR false M₂)).dim := (E.dim_index _) ▸ b.isLt
  have hn : n.val < (E.letter (bankKey DL DR false (E.bankProductL M₁ M₂).output)).dim := (E.dim_index _) ▸ n.isLt
  rw [productAdjStateL, show [n.val, b.val, a.val] = [n.val] ++ [b.val, a.val] from rfl,
    bendState_append _ _ [n.val] [b.val, a.val] rfl, E.star_emb]
  simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append]
  unfold productAdjMapL
  rw [E.productAdjReadL M₁ M₂ a.val b.val n.val ha hb hn, E.coordEquiv_apply _ a ha, E.coordEquiv_apply _ b hb,
    E.coordEquiv_apply _ n hn]

/-- The left vacuum scale is nonzero. -/
theorem vacScaleL_ne_zero (M : TableBank DL DR false) : vacScaleL (DR := DR) M ≠ 0 :=
  mul_ne_zero ((map_ne_zero _).mpr (Units.ne_zero _)) (L.atomChartLength_live DL.root)

/-- The left product scale is nonzero. -/
theorem productScaleL_ne_zero (M₁ M₂ : TableBank DL DR false) : E.productScaleL M₁ M₂ ≠ 0 := by
  have h := L.atomChartLength_live DL.root
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero ((map_ne_zero _).mpr (Units.ne_zero _)) h) (star_ne_zero.mpr h))
    (star_ne_zero.mpr h)

/-- The left product adjoint scale is nonzero. -/
theorem productAdjScaleL_ne_zero (M₁ M₂ : TableBank DL DR false) : E.productAdjScaleL M₁ M₂ ≠ 0 := by
  have h := L.atomChartLength_live DL.root
  refine mul_ne_zero (mul_ne_zero (mul_ne_zero ((map_ne_zero _).mpr ?_) h) h) (star_ne_zero.mpr h)
  exact (map_ne_zero _).mpr (Units.ne_zero _)

/-- The left vacuum state has a nonzero entry. -/
theorem vacStateL_exists_ne (M : TableBank DL DR false) :
    ∃ n : Fin (E.dim (E.bankN false M)), E.vacStateL M [n.val] ≠ 0 := by
  obtain ⟨s, hs⟩ := exists_ne_zero_of_iso (E.bankBL M) (E.bank_iso_l M) DL.root
  refine ⟨(E.coordEquiv (bankKey DL DR false M)).symm s, fun h => ?_⟩
  have e := E.vacStateL_read M ((E.coordEquiv (bankKey DL DR false M)).symm s)
  rw [h, map_zero, Equiv.apply_symm_apply] at e
  exact (mul_ne_zero (vacScaleL_ne_zero M) hs) (star_eq_zero.mp e.symm)

/-- **`R₁₂(ω₁ ⊗ ω₂) = ω₁₂` in the table** (Section 14), read on the flagged vacua, up to a unit of the table
field. -/
theorem productVacuumL (M₁ M₂ : TableBank DL DR false) :
    ∃ σ : E.K.Kˣ, ∀ n, n < E.dim (E.bankN false (E.bankProductL M₁ M₂).output) →
      ∑ a : Fin (E.dim (E.bankN false M₁)), ∑ b : Fin (E.dim (E.bankN false M₂)),
          E.productStateL M₁ M₂ [a.val, b.val, n] * (E.vacStateL M₁ [a.val] * E.vacStateL M₂ [b.val]) =
        σ * E.vacStateL (E.bankProductL M₁ M₂).output [n] := by
  obtain ⟨n₀, hn₀⟩ := E.vacStateL_exists_ne (E.bankProductL M₁ M₂).output
  refine exists_unit_of_proportional E.K.complexEmbedding_injective
    (fun n => n < E.dim (E.bankN false (E.bankProductL M₁ M₂).output)) _ _
    (star (E.productScaleL M₁ M₂ * vacScaleL (DR := DR) M₁ * vacScaleL (DR := DR) M₂) /
      star (vacScaleL (DR := DR) (E.bankProductL M₁ M₂).output))
    (div_ne_zero (star_ne_zero.mpr (mul_ne_zero (mul_ne_zero (E.productScaleL_ne_zero M₁ M₂)
      (vacScaleL_ne_zero M₁)) (vacScaleL_ne_zero M₂))) (star_ne_zero.mpr (vacScaleL_ne_zero _)))
    (fun n hn => ?_) n₀.val n₀.isLt hn₀
  let nf : Fin (E.dim (E.bankN false (E.bankProductL M₁ M₂).output)) := ⟨n, hn⟩
  change E.K.complexEmbedding (∑ a : Fin (E.dim (E.bankN false M₁)), ∑ b : Fin (E.dim (E.bankN false M₂)),
      E.productStateL M₁ M₂ [a.val, b.val, nf.val] * (E.vacStateL M₁ [a.val] * E.vacStateL M₂ [b.val])) =
    _ * E.K.complexEmbedding (E.vacStateL (E.bankProductL M₁ M₂).output [nf.val])
  simp only [map_sum, map_mul, E.productStateL_read, E.vacStateL_read]
  set X := E.bankBL (E.bankProductL M₁ M₂).output * (E.bankProductL M₁ M₂).product * (E.bankBL M₁ ⊗ₖ E.bankBL M₂)ᴴ
  have sum : ∑ a : Fin (E.dim (E.bankN false M₁)), ∑ b : Fin (E.dim (E.bankN false M₂)),
      X (E.coordEquiv _ nf) (E.coordEquiv (bankKey DL DR false M₁) a, E.coordEquiv (bankKey DL DR false M₂) b) *
        (E.bankBL M₁ (E.coordEquiv (bankKey DL DR false M₁) a) DL.root *
          E.bankBL M₂ (E.coordEquiv (bankKey DL DR false M₂) b) DL.root) =
      E.bankBL (E.bankProductL M₁ M₂).output (E.coordEquiv _ nf) DL.root := by
    rw [← chartProduct_vacuum (E.bankBL M₁) (E.bankBL M₂) (E.bankBL (E.bankProductL M₁ M₂).output) (E.bank_iso_l M₁)
      (E.bank_iso_l M₂) (E.bankProductL M₁ M₂).product DL.root DL.root DL.root (E.bankProductL M₁ M₂).vacuum]
    rw [← (E.coordEquiv (bankKey DL DR false M₁)).sum_comp]
    exact Finset.sum_congr rfl fun a _ => Equiv.sum_comp (E.coordEquiv (bankKey DL DR false M₂))
      (fun s₂ => X (E.coordEquiv _ nf) (E.coordEquiv (bankKey DL DR false M₁) a, s₂) *
        (E.bankBL M₁ (E.coordEquiv (bankKey DL DR false M₁) a) DL.root * E.bankBL M₂ s₂ DL.root))
  have hk := star_ne_zero.mpr (vacScaleL_ne_zero (DR := DR) (E.bankProductL M₁ M₂).output)
  calc _ = star (E.productScaleL M₁ M₂ * vacScaleL (DR := DR) M₁ * vacScaleL (DR := DR) M₂) *
        star (∑ a : Fin (E.dim (E.bankN false M₁)), ∑ b : Fin (E.dim (E.bankN false M₂)),
          X (E.coordEquiv _ nf) (E.coordEquiv (bankKey DL DR false M₁) a, E.coordEquiv (bankKey DL DR false M₂) b) *
            (E.bankBL M₁ (E.coordEquiv (bankKey DL DR false M₁) a) DL.root *
              E.bankBL M₂ (E.coordEquiv (bankKey DL DR false M₂) b) DL.root)) := by
        simp only [star_sum, star_mul', Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
        ring
    _ = _ := by
        rw [sum, star_mul' (vacScaleL (DR := DR) (E.bankProductL M₁ M₂).output)]
        field_simp

/-- **`R₁₂^* ω₁₂ = ω₁ ⊗ ω₂` read in `ℂ`** (Section 14): on the flagged vacua the adjoint product state read at
`[n, b, a]` and contracted with the vacuum of `M₁₂` is `conj (κ' c₁₂) / conj (c₁ c₂)` times the vacua of `M₁` and `M₂`,
`κ'` the scale of the compressed adjoint product and `c` the scales of the vacua. -/
theorem productAdjointVacuumL_emb (M₁ M₂ : TableBank DL DR false) (a b : ℕ) (ha : a < E.dim (E.bankN false M₁))
    (hb : b < E.dim (E.bankN false M₂)) :
    E.K.complexEmbedding (∑ n : Fin (E.dim (E.bankN false (E.bankProductL M₁ M₂).output)),
        E.productAdjStateL M₁ M₂ [n.val, b, a] * E.vacStateL (E.bankProductL M₁ M₂).output [n.val]) =
      (star (E.productAdjScaleL M₁ M₂ * vacScaleL (DR := DR) (E.bankProductL M₁ M₂).output) /
        star (vacScaleL (DR := DR) M₁ * vacScaleL (DR := DR) M₂)) *
        E.K.complexEmbedding (E.vacStateL M₁ [a] * E.vacStateL M₂ [b]) := by
  let af : Fin (E.dim (E.bankN false M₁)) := ⟨a, ha⟩
  let bf : Fin (E.dim (E.bankN false M₂)) := ⟨b, hb⟩
  change E.K.complexEmbedding (∑ n : Fin (E.dim (E.bankN false (E.bankProductL M₁ M₂).output)),
      E.productAdjStateL M₁ M₂ [n.val, bf.val, af.val] * E.vacStateL (E.bankProductL M₁ M₂).output [n.val]) =
    _ * E.K.complexEmbedding (E.vacStateL M₁ [af.val] * E.vacStateL M₂ [bf.val])
  simp only [map_sum, map_mul, E.productAdjStateL_read, E.vacStateL_read]
  set Y := (E.bankBL M₁ ⊗ₖ E.bankBL M₂) * (E.bankProductL M₁ M₂).productᴴ *
    (E.bankBL (E.bankProductL M₁ M₂).output)ᴴ
  have sum : ∑ n : Fin (E.dim (E.bankN false (E.bankProductL M₁ M₂).output)),
      Y (E.coordEquiv (bankKey DL DR false M₁) af, E.coordEquiv (bankKey DL DR false M₂) bf)
          (E.coordEquiv (bankKey DL DR false (E.bankProductL M₁ M₂).output) n) *
        E.bankBL (E.bankProductL M₁ M₂).output
          (E.coordEquiv (bankKey DL DR false (E.bankProductL M₁ M₂).output) n) DL.root =
      E.bankBL M₁ (E.coordEquiv (bankKey DL DR false M₁) af) DL.root *
        E.bankBL M₂ (E.coordEquiv (bankKey DL DR false M₂) bf) DL.root := by
    rw [← chartAdjoint_vacuum (E.bankBL M₁) (E.bankBL M₂) (E.bankBL (E.bankProductL M₁ M₂).output)
      (E.bank_iso_l _) (E.bankProductL M₁ M₂).product DL.root DL.root DL.root (E.bankProductL M₁ M₂).adjointVacuum]
    exact Equiv.sum_comp (E.coordEquiv (bankKey DL DR false (E.bankProductL M₁ M₂).output))
      (fun s => Y (E.coordEquiv (bankKey DL DR false M₁) af, E.coordEquiv (bankKey DL DR false M₂) bf) s *
        E.bankBL (E.bankProductL M₁ M₂).output s DL.root)
  have hk := star_ne_zero.mpr (mul_ne_zero (vacScaleL_ne_zero (DR := DR) M₁) (vacScaleL_ne_zero (DR := DR) M₂))
  calc _ = star (E.productAdjScaleL M₁ M₂ * vacScaleL (DR := DR) (E.bankProductL M₁ M₂).output) *
        star (∑ n : Fin (E.dim (E.bankN false (E.bankProductL M₁ M₂).output)),
          Y (E.coordEquiv (bankKey DL DR false M₁) af, E.coordEquiv (bankKey DL DR false M₂) bf)
              (E.coordEquiv (bankKey DL DR false (E.bankProductL M₁ M₂).output) n) *
            E.bankBL (E.bankProductL M₁ M₂).output
              (E.coordEquiv (bankKey DL DR false (E.bankProductL M₁ M₂).output) n) DL.root) := by
        simp only [star_sum, star_mul', Finset.mul_sum]
        refine Finset.sum_congr rfl fun n _ => ?_
        ring
    _ = _ := by
        rw [sum]
        field_simp
        simp only [star_mul']
        ring

/-- **`R₁₂^* ω₁₂ = ω₁ ⊗ ω₂` in the table** (Section 14), read on the flagged vacua, up to a unit of the table
field; the adjoint product state is read at `[n, b, a]` (its plane type `[(M₁₂, false), (M₂, true), (M₁, true)]`). -/
theorem productAdjointVacuumL (M₁ M₂ : TableBank DL DR false) :
    ∃ σ : E.K.Kˣ, ∀ a b, a < E.dim (E.bankN false M₁) → b < E.dim (E.bankN false M₂) →
      ∑ n : Fin (E.dim (E.bankN false (E.bankProductL M₁ M₂).output)),
          E.productAdjStateL M₁ M₂ [n.val, b, a] * E.vacStateL (E.bankProductL M₁ M₂).output [n.val] =
        σ * E.vacStateL M₁ [a] * E.vacStateL M₂ [b] := by
  obtain ⟨a₀, ha₀⟩ := E.vacStateL_exists_ne M₁
  obtain ⟨b₀, hb₀⟩ := E.vacStateL_exists_ne M₂
  have key : ∀ p : ℕ × ℕ, (p.1 < E.dim (E.bankN false M₁) ∧ p.2 < E.dim (E.bankN false M₂)) →
      E.K.complexEmbedding (∑ n : Fin (E.dim (E.bankN false (E.bankProductL M₁ M₂).output)),
        E.productAdjStateL M₁ M₂ [n.val, p.2, p.1] * E.vacStateL (E.bankProductL M₁ M₂).output [n.val]) =
      (star (E.productAdjScaleL M₁ M₂ * vacScaleL (DR := DR) (E.bankProductL M₁ M₂).output) /
        star (vacScaleL (DR := DR) M₁ * vacScaleL (DR := DR) M₂)) *
        E.K.complexEmbedding (E.vacStateL M₁ [p.1] * E.vacStateL M₂ [p.2]) :=
    fun p hp => E.productAdjointVacuumL_emb M₁ M₂ p.1 p.2 hp.1 hp.2
  obtain ⟨σ, hσ⟩ := exists_unit_of_proportional E.K.complexEmbedding_injective
    (fun p : ℕ × ℕ => p.1 < E.dim (E.bankN false M₁) ∧ p.2 < E.dim (E.bankN false M₂))
    (fun p => ∑ n : Fin (E.dim (E.bankN false (E.bankProductL M₁ M₂).output)),
      E.productAdjStateL M₁ M₂ [n.val, p.2, p.1] * E.vacStateL (E.bankProductL M₁ M₂).output [n.val])
    (fun p => E.vacStateL M₁ [p.1] * E.vacStateL M₂ [p.2])
    (star (E.productAdjScaleL M₁ M₂ * vacScaleL (DR := DR) (E.bankProductL M₁ M₂).output) /
      star (vacScaleL (DR := DR) M₁ * vacScaleL (DR := DR) M₂))
    (div_ne_zero (star_ne_zero.mpr (mul_ne_zero (E.productAdjScaleL_ne_zero M₁ M₂) (vacScaleL_ne_zero _)))
      (star_ne_zero.mpr (mul_ne_zero (vacScaleL_ne_zero M₁) (vacScaleL_ne_zero M₂))))
    key (a₀.val, b₀.val) ⟨a₀.isLt, b₀.isLt⟩ (mul_ne_zero ha₀ hb₀)
  exact ⟨σ, fun a b ha hb => by rw [hσ (a, b) ⟨ha, hb⟩, mul_assoc]⟩

/-- The left bank letters are old letters. -/
theorem bankLetters_old (M : TableBank DL DR false) : (E.bankN false M) ∈ E.oldLetters := E.bankKey_mem false M

/-- **The product state is natural for both strands** (Section 14). -/
theorem productStateL_natural (s : Bool) (M₁ M₂ : TableBank DL DR false) :
    IsNaturalState E.dim q (E.pass s)
      [(E.bankN false M₁, false), (E.bankN false M₂, false), (E.bankN false (E.bankProductL M₁ M₂).output, true)]
      (E.productStateL M₁ M₂) :=
  isNaturalState_bend (E.magic s) (E.mate s) [(E.bankN false M₁, false), (E.bankN false M₂, false)]
    [(E.bankN false (E.bankProductL M₁ M₂).output, false)]
    (by intro a ha; simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
        rcases ha with rfl | rfl <;> exact E.bankLetters_old _)
    (by intro a ha; simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
        rcases ha with rfl; exact E.bankLetters_old _)
    _ (E.productMapL_natural s M₁ M₂)

/-- **The product state is actual** (Theorem 14.1). -/
theorem productStateL_actual (M₁ M₂ : TableBank DL DR false) :
    E.ActualState
      [(E.bankN false M₁, false), (E.bankN false M₂, false), (E.bankN false (E.bankProductL M₁ M₂).output, true)]
      (E.productStateL M₁ M₂) :=
  E.actualState_bend DL.control.mirror DL.control.edge DL.control.left DL.control.right
    [(E.bankN false M₁, false), (E.bankN false M₂, false)] [(E.bankN false (E.bankProductL M₁ M₂).output, false)]
    (by intro a ha; simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at ha
        rcases ha with rfl | rfl | rfl <;> exact E.bankLetters_old _)
    (E.productGadgetL M₁ M₂)

/-- **The adjoint product state is natural for both strands** (Section 14). -/
theorem productAdjStateL_natural (s : Bool) (M₁ M₂ : TableBank DL DR false) :
    IsNaturalState E.dim q (E.pass s)
      [(E.bankN false (E.bankProductL M₁ M₂).output, false), (E.bankN false M₂, true), (E.bankN false M₁, true)]
      (E.productAdjStateL M₁ M₂) :=
  isNaturalState_bend (E.magic s) (E.mate s) [(E.bankN false (E.bankProductL M₁ M₂).output, false)]
    [(E.bankN false M₁, false), (E.bankN false M₂, false)]
    (by intro a ha; simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
        rcases ha with rfl; exact E.bankLetters_old _)
    (by intro a ha; simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
        rcases ha with rfl | rfl <;> exact E.bankLetters_old _)
    _ (E.productAdjMapL_natural s M₁ M₂)

/-- **The adjoint product state is actual** (Theorem 14.1). -/
theorem productAdjStateL_actual (M₁ M₂ : TableBank DL DR false) :
    E.ActualState
      [(E.bankN false (E.bankProductL M₁ M₂).output, false), (E.bankN false M₂, true), (E.bankN false M₁, true)]
      (E.productAdjStateL M₁ M₂) :=
  E.actualState_bend DL.control.mirror DL.control.edge DL.control.left DL.control.right
    [(E.bankN false (E.bankProductL M₁ M₂).output, false)] [(E.bankN false M₁, false), (E.bankN false M₂, false)]
    (by intro a ha; simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at ha
        rcases ha with rfl | rfl | rfl <;> exact E.bankLetters_old _)
    (E.productAdjGadgetL M₁ M₂)

/-- **The flagged vacuum is actual** (Lemma 14.13). -/
theorem vacStateL_actual (M : TableBank DL DR false) :
    E.ActualState [(E.bankN false M, true)] (E.vacStateL M) :=
  E.actualState_bend DL.control.mirror DL.control.edge DL.control.left DL.control.right
    [] [(E.bankN false M, false)]
    (by intro a ha; simp only [List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at ha
        rcases ha with rfl; exact E.bankLetters_old _)
    (E.vacGadgetL M)

end EvenTableLetters

end SymPlGH.Record.Direct
