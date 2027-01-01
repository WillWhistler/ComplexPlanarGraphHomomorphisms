module

public import SymPlGH.Paper.Section14RecordPlusEntryProbeMembers

/-!
# The crossings of the expansion are zero or bank members

A coupon whose words are those of a coupon exchanged and whose entries are the conjugate transposes of its entries is
its adjoint on colourings (`physOf_adjoint`), so it reads zero or is a bank member when the coupon does, the bank of
the local palette being closed under adjoints (`couponMem_adjoint`).

Every crossing of the colour wire of a side, or of its dual, with a letter of a name of the route is zero or a bank
member (`plusCross_mem_of`, Section 14.10, 'The expansion of the closed diagram'): off the old letters its entries are
blocks of the passage of a strand through a letter that is not old, hence zero. At an old letter the crossing of the
colour from the left is the rail passage of the strand, the crossing of the colour from the right is the rotated
passage, the two crossings of the dual colour are, by the mate law of the passages, the rotated passage at the dual
rail and the rail passage read on the dual colour, whose physical word, current and coordinates are those of the
colour; and a crossing by the inverse passage is the adjoint of the crossing from the other side.
-/

@[expose] public section


noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Record
  SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle SymPlGH.NativeOwner SymPlGH.Evaluation.Odd
  SymPlGH.Evaluation.Odd.Typed SymPlGH.TwoSorted.MarkedRectangularOperator
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped BigOperators Matrix

/-! ## Adjoint coupons -/

section Adjoint

variable {q : ℕ} {P : Presentation q q} (R₀ : ResiduePalette P) {L : ExactFieldPresentation} [StarRing L.K]
  (ι : P.field.K →+* L.K) (period : ℕ) {names : List ℕ} {dimOf : ℕ → ℕ}
  (C : EvenDatumCore L.K L.complexEmbedding names dimOf) (f : ℂ → L.K) (conj : L.K →+* L.K)

/-- **The reading on colourings of a coupon with given words and entries** (the form of `couponPhys`). -/
def couponPhysWords (W : Word × Word) (t : List ℕ → List ℕ → L.K) (fine : ℕ → List Bool)
    (embed : ℕ → ℕ → List (Fin q ⊕ Fin q) → ℂ) (m m' : ℕ) :
    Matrix (Fin m' → Fin q ⊕ Fin q) (Fin m → Fin q ⊕ Fin q) ℂ := fun z' z =>
  ∑ o : SymPlGH.Decision.Spaces.Word.Index (C.fullDim f conj) (listWord (W.2.map C.lo)),
    ∑ i : SymPlGH.Decision.Spaces.Word.Index (C.fullDim f conj) (listWord (W.1.map C.lo)),
      wordEmbed fine embed W.2 (listWordIdx (C.fullDim f conj) (W.2.map C.lo) o) (List.ofFn z') *
        L.complexEmbedding (t (listWordIdx (C.fullDim f conj) (W.2.map C.lo) o)
          (listWordIdx (C.fullDim f conj) (W.1.map C.lo) i)) *
        star (wordEmbed fine embed W.1 (listWordIdx (C.fullDim f conj) (W.1.map C.lo) i) (List.ofFn z))

omit [StarRing L.K] in
theorem couponPhys_eq_physOf (k : Fin C.coupons) (fine : ℕ → List Bool) (embed : ℕ → ℕ → List (Fin q ⊕ Fin q) → ℂ)
    (m m' : ℕ) :
    C.couponPhys f conj k fine embed m m' =
      couponPhysWords C f conj (C.couponWords k) (C.couponTable k) fine embed m m' :=
  rfl

/-- **The reading of the adjoint coupon is the adjoint of the reading**: the words exchanged and the entries
conjugated and transposed. -/
theorem physOf_adjoint (star_emb : ∀ z : L.K, L.complexEmbedding (star z) = star (L.complexEmbedding z))
    (W : Word × Word) (t : List ℕ → List ℕ → L.K) (fine : ℕ → List Bool)
    (embed : ℕ → ℕ → List (Fin q ⊕ Fin q) → ℂ) (m m' : ℕ) :
    couponPhysWords C f conj (W.2, W.1) (fun o i => star (t i o)) fine embed m' m =
      (couponPhysWords C f conj W t fine embed m m')ᴴ := by
  ext z' z
  simp only [couponPhysWords, Matrix.conjTranspose_apply, star_sum, star_mul', star_star, star_emb]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun o _ => Finset.sum_congr rfl fun i _ => ?_
  ring

/-- **A coupon adjoint to a coupon reads zero or is a bank member when the coupon does** (Lemma 6.4: the mirror image
of a local tensor): its words are those of the coupon exchanged, its entries the conjugate transposes, the letters are
physical letters, and the bank of the local palette is closed under adjoints. -/
theorem couponMem_adjoint (hf : ∀ z ∈ C.complexData.entries, L.complexEmbedding (f z) = z)
    (star_emb : ∀ z : L.K, L.complexEmbedding (star z) = star (L.complexEmbedding z))
    (adj : (localExt R₀ period ι).AdjointClosed)
    (codePl : ∀ s, PortPlacement (localExt R₀ period ι) (C.family.X s))
    (pl : ∀ i : Fin names.length, PortPlacement (localExt R₀ period ι) (Fin (dimOf names[i])))
    {fine : ℕ → List Bool} {embed : ℕ → ℕ → List (Fin q ⊕ Fin q) → ℂ}
    {cur : ℕ → List (localExt R₀ period ι).PortCurrent} (k k' : Fin C.coupons)
    (hU : ∀ a ∈ (C.couponWords k).1, PhysicalLetter (C.fullBankLetters f conj codePl pl) C.lo fine embed cur a)
    (hV : ∀ a ∈ (C.couponWords k).2, PhysicalLetter (C.fullBankLetters f conj codePl pl) C.lo fine embed cur a)
    (hw : C.couponWords k' = ((C.couponWords k).2, (C.couponWords k).1))
    (ht : ∀ o i, C.couponTable k' o i = star (C.couponTable k i o)) :
    ((C.datum f conj).alph.read (DatumTensors.Gen.coupon k) = 0 →
        (C.datum f conj).alph.read (DatumTensors.Gen.coupon k') = 0) ∧
      (C.CouponMem R₀ ι period f conj codePl pl k → C.CouponMem R₀ ι period f conj codePl pl k') := by
  have htab : C.couponTable k' = fun o i => star (C.couponTable k i o) := funext fun o => funext fun i => ht o i
  have hphys : ∀ m m', C.couponPhys f conj k' fine embed m' m = (C.couponPhys f conj k fine embed m m')ᴴ := by
    intro m m'
    rw [couponPhys_eq_physOf, couponPhys_eq_physOf, hw, htab]
    exact physOf_adjoint C f conj star_emb _ _ fine embed m m'
  have hU' : ∀ a ∈ (C.couponWords k').1, PhysicalLetter (C.fullBankLetters f conj codePl pl) C.lo fine embed cur a :=
    by rw [hw]; exact hV
  have hV' : ∀ a ∈ (C.couponWords k').2, PhysicalLetter (C.fullBankLetters f conj codePl pl) C.lo fine embed cur a :=
    by rw [hw]; exact hU
  refine ⟨fun h0 => C.read_eq_zero_of_couponPhys R₀ ι period f conj hf codePl pl k' hU' hV' ?_, fun h => ?_⟩
  · rw [hphys, C.couponPhys_eq_zero f conj hf k h0, Matrix.conjTranspose_zero]
  · rw [C.couponMem_iff_phys R₀ ι period f conj hf codePl pl k hU hV rfl rfl rfl rfl] at h
    rw [C.couponMem_iff_phys R₀ ι period f conj hf codePl pl k' hU' hV' (fU := wordFine fine (C.couponWords k).2)
      (fV := wordFine fine (C.couponWords k).1) (by rw [hw]) (by rw [hw]) (by rw [hw]) (by rw [hw]), hphys]
    exact adj h

end Adjoint

/-! ## The crossings at the route -/

section Route

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]
  (R : RouteTyping) (ex : List PlusKey)

set_option quotPrecheck false
set_option hygiene false

/-- The section of the field of the letters. -/
local notation "𝐟" => rangeSection (routeLetters X).K
/-- The conjugation of the field of the letters. -/
local notation "𝐜" => starRingEnd (routeLetters X).K.K
/-- The placements of the names of the route. -/
local notation "𝐏𝐋" => routeNamePl₀ X R (routeLetters X).ι (routeLetters X).ι_emb

/-- **The bank of the local palette of the route is closed under adjoints.** -/
theorem routeLocal_adjointClosed :
    (localExt D.residuePalette period (routeLetters X).ι).AdjointClosed :=
  localExt_adjointClosed period (routeLetters X).ι (routeLetters X).ι_emb X.M X.edge X.left X.right
    (starRingEnd (routeLetters X).K.K) (routeLetters X).star_emb

set_option maxHeartbeats 1600000 in
/-- **The adjoint of a coupon of the expansion reads zero or is a bank member when the coupon does**, at the
placements of the codes and of the names of the route. -/
theorem plusAdjoint_mem (k k' : Fin (plusCore X R ex).coupons)
    (hw : (plusCore X R ex).couponWords k' = (((plusCore X R ex).couponWords k).2, ((plusCore X R ex).couponWords k).1))
    (ht : ∀ o i, (plusCore X R ex).couponTable k' o i = star ((plusCore X R ex).couponTable k i o))
    (h : ((plusCore X R ex).datum 𝐟 𝐜).alph.read (DatumTensors.Gen.coupon k) = 0 ∨
      (plusCore X R ex).CouponMem D.residuePalette (routeLetters X).ι period 𝐟 𝐜 (routeFamilyPl X R)
        (namePl D.residuePalette (routeLetters X).ι period 𝐏𝐋) k) :
    ((plusCore X R ex).datum 𝐟 𝐜).alph.read (DatumTensors.Gen.coupon k') = 0 ∨
      (plusCore X R ex).CouponMem D.residuePalette (routeLetters X).ι period 𝐟 𝐜 (routeFamilyPl X R)
        (namePl D.residuePalette (routeLetters X).ι period 𝐏𝐋) k' := by
  have hplaced := routeNamePl₀_placedAs X R
  have A := couponMem_adjoint D.residuePalette (routeLetters X).ι period (plusCore X R ex) 𝐟 𝐜
    (plusCore_rangeSection X R ex) (routeLetters X).star_emb (routeLocal_adjointClosed X) (routeFamilyPl X R)
    (namePl D.residuePalette (routeLetters X).ι period 𝐏𝐋) k k'
    (fun a _ => physicalLetter_named (plusCore X R ex) 𝐟 𝐜 hplaced (routeFamilyPl X R) a)
    (fun a _ => physicalLetter_named (plusCore X R ex) 𝐟 𝐜 hplaced (routeFamilyPl X R) a) hw ht
  rcases h with h | h
  · exact Or.inl (A.1 h)
  · exact Or.inr (A.2 h)

/-- **A coupon whose entries vanish reads zero.** -/
theorem plusRead_zero (k : Fin (plusCore X R ex).coupons) (h : ∀ o i, (plusCore X R ex).couponTable k o i = 0) :
    ((plusCore X R ex).datum 𝐟 𝐜).alph.read (DatumTensors.Gen.coupon k) = 0 :=
  (plusCore X R ex).alphRead_coupon_eq_zero 𝐟 𝐜 (plusCore_rangeSection X R ex) k h

/-- **A crossing with a letter that is not old has zero entries**: its entries are blocks of the passages of a strand
through the letter or through its dual. -/
theorem crossEntry_of_not_old (s c dir inv : Bool) (y : Letter) (hy : y.1 ∉ (routeTable X R).oldLetters)
    (o i : List ℕ) : crossEntry (routeTable X R) s c dir inv y o i = 0 := by
  have h0 := routeTable_pass_of_not_old X R s y hy
  have h1 := routeTable_pass_of_not_old X R s (dualLetter y) hy
  cases c <;> cases dir <;> cases inv <;> simp [crossEntry, plusPassEntry, h0, h1]

/-- The physical word of the colour of a side is one port of its shore, in both orientations. -/
theorem routeNameFine_strand (s : Bool) :
    ∃ b, routeNameFine X R (canonName (routeKeyData X R).names ((routeTable X R).L.strand s)) = [b] := by
  rw [canonName_of_mem (routeStrand_names X R s).1]
  unfold routeNameFine
  exact ⟨_, ite_eq_right (routeStrand_names X R s).2⟩

theorem routeNameCur_strand (s : Bool) :
    routeNameCur X R (canonName (routeKeyData X R).names ((routeTable X R).L.strand s)) = [0] := by
  rw [canonName_of_mem (routeStrand_names X R s).1]
  simp [routeNameCur, (routeStrand_names X R s).2]

theorem routeNameEmbed_strand (s : Bool) :
    ∃ b, routeNameEmbed X R (canonName (routeKeyData X R).names ((routeTable X R).L.strand s)) = railEmbed b := by
  rw [canonName_of_mem (routeStrand_names X R s).1]
  unfold routeNameEmbed
  exact ⟨_, ite_eq_right (routeStrand_names X R s).2⟩

omit [Nonempty (Fin q)] in
theorem railEmbed_reverse_star (b : Bool) (a : ℕ) (w : List (Fin q ⊕ Fin q)) :
    star (railEmbed b a w.reverse) = railEmbed b a w := by
  unfold railEmbed
  have hiff : (∃ h : a < q, w.reverse = [strandColour b ⟨a, h⟩]) ↔ ∃ h : a < q, w = [strandColour b ⟨a, h⟩] := by
    refine exists_congr fun h => ?_
    constructor
    · intro e
      have := congrArg List.reverse e
      simpa using this
    · intro e
      rw [e]
      rfl
  by_cases hw : ∃ h : a < q, w = [strandColour b ⟨a, h⟩]
  · rw [ite_eq_left (hiff.mpr hw), ite_eq_left hw, star_one]
  · rw [ite_eq_right (fun h => hw (hiff.mp h)), ite_eq_right hw, star_zero]

/-- The physical data of the dual colour of a side are those of the colour. -/
theorem strand_or_dual (s : Bool) :
    orFine (fun n => routeNameFine X R (canonName (routeKeyData X R).names n)) ((routeTable X R).L.strand s, true) =
        orFine (fun n => routeNameFine X R (canonName (routeKeyData X R).names n))
          ((routeTable X R).L.strand s, false) ∧
      orCurrent (localExt D.residuePalette period (routeLetters X).ι)
          (fun n => routeNameCur X R (canonName (routeKeyData X R).names n)) ((routeTable X R).L.strand s, true) =
        orCurrent (localExt D.residuePalette period (routeLetters X).ι)
          (fun n => routeNameCur X R (canonName (routeKeyData X R).names n)) ((routeTable X R).L.strand s, false) ∧
      ∀ a c, orEmbed (fun n => routeNameEmbed X R (canonName (routeKeyData X R).names n))
          ((routeTable X R).L.strand s, true) a c =
        orEmbed (fun n => routeNameEmbed X R (canonName (routeKeyData X R).names n))
          ((routeTable X R).L.strand s, false) a c := by
  obtain ⟨b, hb⟩ := routeNameFine_strand X R s
  obtain ⟨b', hb'⟩ := routeNameEmbed_strand X R s
  refine ⟨by simp [orFine, hb], by simp [orCurrent, routeNameCur_strand], fun a c => ?_⟩
  simp only [orEmbed, hb', ↓reduceIte, Bool.false_eq_true]
  exact railEmbed_reverse_star b' a c

set_option maxHeartbeats 800000 in
/-- **A crossing by the forward or the dual passage with an old letter is a bank member** (Section 14.10): the rail
passage, the rotated passage, the rotated passage of the dual rail, and the rail passage on the dual colour. -/
theorem plusCrossFwd_mem (s c dir : Bool) (y : Letter) (hy : y.1 ∈ (routeTable X R).oldLetters)
    (k : Fin (plusCore X R ex).coupons)
    (hw : (plusCore X R ex).couponWords k =
      plusWords (routeTable X R) (routeKeyData X R) (.cross s c dir false y))
    (ht : (plusCore X R ex).couponTable k = plusTable (routeTable X R) (routeKeyData X R) (.cross s c dir false y)) :
    (plusCore X R ex).CouponMem D.residuePalette (routeLetters X).ι period 𝐟 𝐜 (routeFamilyPl X R)
      (namePl D.residuePalette (routeLetters X).ι period 𝐏𝐋) k := by
  have hplaced := routeNamePl₀_placedAs X R
  have hplO : ∀ x ∈ (routeTable X R).oldLetters,
      (namePl D.residuePalette (routeLetters X).ι period 𝐏𝐋 ((plusCore X R ex).nameIdx x)).PlacedAs
        ((routeLetters X).fine x) (((routeLetters X).current x).map (D.residuePalette.loosenCurrent period))
        (fun a c => (routeLetters X).K.complexEmbedding ((routeLetters X).embed x a c)) := fun x hx => by
    rw [plusCore_nameIdx]; exact routePlaced_old hplaced x hx
  have hplA : (namePl D.residuePalette (routeLetters X).ι period 𝐏𝐋
      ((plusCore X R ex).nameIdx ((routeTable X R).L.strand s))).PlacedAs [s] [0] (railEmbed s) := by
    rw [plusCore_nameIdx]; exact routePlaced_strand hplaced s
  have AL := (routeActualFor X R).letter y.1 hy
  cases c <;> cases dir
  · -- the crossing of the colour from the left: the rail passage
    exact EvenDatumCore.couponMem_rail D.residuePalette (routeLetters X).ι period (routeLetters X).ι_emb
      (routeLetters X).star_emb (routeTable X R) (plusCore X R ex) 𝐟 𝐜 (plusCore_rangeSection X R ex)
      (routeActualFor X R) (routeFamilyPl X R) (namePl D.residuePalette (routeLetters X).ι period 𝐏𝐋) hplO
      (routeNames_old X R) s (routeStrand_names X R s).1 hplA rfl y hy k (by rw [hw]; rfl)
      (fun o i => by rw [ht]; rfl)
  · -- the crossing of the colour from the right: the rotated passage
    exact couponMem_rotForward D.residuePalette (routeLetters X).ι period (routeLetters X).ι_emb
      (routeLetters X).star_emb (routeTable X R) (plusCore X R ex) 𝐟 𝐜 (plusCore_rangeSection X R ex)
      (routeActualFor X R) (routeFamilyPl X R) (namePl D.residuePalette (routeLetters X).ι period 𝐏𝐋) hplO
      (routeNames_old X R) s (routeStrand_names X R s).1 hplA rfl y hy k (by rw [hw]; rfl)
      (fun o i => by rw [ht]; rfl)
  · -- the crossing of the dual colour from the left: the rail passage on the dual colour
    have hk₀ := cross_mem_plusKeys (routeTable X R) (routeKeyData X R) ex s false false false
      (routeNames_old X R _ hy)
    have M₀ := EvenDatumCore.couponMem_rail D.residuePalette (routeLetters X).ι period (routeLetters X).ι_emb
      (routeLetters X).star_emb (routeTable X R) (plusCore X R ex) 𝐟 𝐜 (plusCore_rangeSection X R ex)
      (routeActualFor X R) (routeFamilyPl X R) (namePl D.residuePalette (routeLetters X).ι period 𝐏𝐋) hplO
      (routeNames_old X R) s (routeStrand_names X R s).1 hplA rfl y hy (plusKeyIdx X R ex _ hk₀)
      (by rw [plusKeyIdx_words]; rfl) (fun o i => by rw [plusKeyIdx_table]; rfl)
    have hw₀ : (plusCore X R ex).couponWords (plusKeyIdx X R ex _ hk₀) =
        ([((routeTable X R).L.strand s, false), y], [y, ((routeTable X R).L.strand s, false)]) := by
      rw [plusKeyIdx_words]; rfl
    have hw₁ : (plusCore X R ex).couponWords k =
        ([((routeTable X R).L.strand s, true), y], [y, ((routeTable X R).L.strand s, true)]) := by
      rw [hw]; rfl
    obtain ⟨eF, eC, eE⟩ := strand_or_dual X R s
    have hdim : ∀ a : Letter, (plusCore X R ex).fullDim 𝐟 𝐜 (some ((plusCore X R ex).lo a)) =
        (plusCore X R ex).fullDim 𝐟 𝐜 (some ((plusCore X R ex).lo (a.1, !a.2))) := fun a =>
      ((plusCore X R ex).dim_lo_canon a).trans ((plusCore X R ex).dim_lo_canon (a.1, !a.2)).symm
    have T := (plusCore X R ex).couponMem_transfer D.residuePalette (routeLetters X).ι period 𝐟 𝐜 (plusCore X R ex)
      (plusCore_rangeSection X R ex) (plusCore_rangeSection X R ex) (routeFamilyPl X R)
      (namePl D.residuePalette (routeLetters X).ι period 𝐏𝐋) (routeFamilyPl X R)
      (namePl D.residuePalette (routeLetters X).ι period 𝐏𝐋) (plusKeyIdx X R ex _ hk₀) k
      (fun a _ => physicalLetter_named (plusCore X R ex) 𝐟 𝐜 hplaced (routeFamilyPl X R) a)
      (fun a _ => physicalLetter_named (plusCore X R ex) 𝐟 𝐜 hplaced (routeFamilyPl X R) a)
      (fun a _ => physicalLetter_named (plusCore X R ex) 𝐟 𝐜 hplaced (routeFamilyPl X R) a)
      (fun a _ => physicalLetter_named (plusCore X R ex) 𝐟 𝐜 hplaced (routeFamilyPl X R) a)
      (by rw [hw₀, hw₁]; simp only [wordFine, List.flatMap_cons, List.flatMap_nil, eF])
      (by rw [hw₀, hw₁]; simp only [wordFine, List.flatMap_cons, List.flatMap_nil, eF])
      (by rw [hw₀, hw₁]; simp only [wordCurrent, List.flatMap_cons, List.flatMap_nil, eC])
      (by rw [hw₀, hw₁]; simp only [wordCurrent, List.flatMap_cons, List.flatMap_nil, eC])
      (fun l c => by
        rw [hw₀, hw₁]
        rcases l with _ | ⟨a, l⟩
        · rfl
        · simp only [wordEmbed, eF, eE])
      (fun l c => by
        rw [hw₀, hw₁]
        rcases l with _ | ⟨a, _ | ⟨b, l⟩⟩
        · rfl
        · simp only [wordEmbed]
        · simp only [wordEmbed, eF, eE])
      (by
        rw [hw₀, hw₁]
        exact List.Forall₂.cons (hdim _) (List.Forall₂.cons rfl List.Forall₂.nil))
      (by
        rw [hw₀, hw₁]
        exact List.Forall₂.cons rfl (List.Forall₂.cons (hdim _) List.Forall₂.nil))
      (fun o i => by
        rw [ht, plusKeyIdx_table]
        show plusPassEntry (routeTable X R) s (dualLetter y) _ _ _ _ = plusPassEntry (routeTable X R) s y _ _ _ _
        exact rotRailEntry_mate AL s y.2 _ _ _ _)
    exact T.2 M₀
  · -- the crossing of the dual colour from the right: the rotated passage of the dual rail
    exact EvenDatumCore.couponMem_rot D.residuePalette (routeLetters X).ι period (routeLetters X).ι_emb
      (routeLetters X).star_emb (routeTable X R) (plusCore X R ex) 𝐟 𝐜 (plusCore_rangeSection X R ex)
      (routeActualFor X R) (routeFamilyPl X R) (namePl D.residuePalette (routeLetters X).ι period 𝐏𝐋) hplO
      (routeNames_old X R) s (routeStrand_names X R s).1 hplA rfl y hy k (by rw [hw]; rfl)
      (fun o i => by
        rw [ht]
        show plusPassEntry (routeTable X R) s y _ _ _ _ = (routeTable X R).pass s (dualLetter y) _ _ _ _
        exact (rotRailEntry_mate AL s y.2 _ _ _ _).symm)

/-- **Every crossing of the colour wire of a side, or of its dual, with a letter of a name is zero or a bank member**
(Section 14.10, 'The expansion of the closed diagram'), at the placements of the codes and of the names of the route:
zero off the old letters; at an old letter a member for the forward and the dual passages, and the adjoint of the
crossing from the other side for the inverse passage. -/
theorem plusCross_mem_of (s c dir inv : Bool) (y : Letter) (hy : y.1 ∈ (routeKeyData X R).names)
    (k : Fin (plusCore X R ex).coupons)
    (hw : (plusCore X R ex).couponWords k = plusWords (routeTable X R) (routeKeyData X R) (.cross s c dir inv y))
    (ht : (plusCore X R ex).couponTable k = plusTable (routeTable X R) (routeKeyData X R) (.cross s c dir inv y)) :
    ((plusCore X R ex).datum 𝐟 𝐜).alph.read (DatumTensors.Gen.coupon k) = 0 ∨
      (plusCore X R ex).CouponMem D.residuePalette (routeLetters X).ι period 𝐟 𝐜 (routeFamilyPl X R)
        (namePl D.residuePalette (routeLetters X).ι period 𝐏𝐋) k := by
  by_cases ho : y.1 ∈ (routeTable X R).oldLetters
  · cases inv
    · exact Or.inr (plusCrossFwd_mem X R ex s c dir y ho k hw ht)
    · have hk₀ := cross_mem_plusKeys (routeTable X R) (routeKeyData X R) ex s c (!dir) false hy
      have M₀ := plusCrossFwd_mem X R ex s c (!dir) y ho (plusKeyIdx X R ex _ hk₀) (plusKeyIdx_words X R ex _ hk₀)
        (plusKeyIdx_table X R ex _ hk₀)
      refine plusAdjoint_mem X R ex (plusKeyIdx X R ex _ hk₀) k ?_ (fun o i => ?_) (Or.inr M₀)
      · rw [hw, plusKeyIdx_words]
        cases dir <;> rfl
      · rw [ht, plusKeyIdx_table]
        cases c <;> cases dir <;> rfl
  · exact Or.inl (plusRead_zero X R ex k fun o i => by
      rw [ht]
      exact crossEntry_of_not_old X R s c dir inv y ho o i)

end Route

end SymPlGH.Paper.Section14Record
