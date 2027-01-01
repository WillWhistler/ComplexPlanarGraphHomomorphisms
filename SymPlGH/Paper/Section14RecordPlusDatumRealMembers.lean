module

public import SymPlGH.Paper.Section14RecordPlusDatumCrossMembers
public import SymPlGH.Paper.WireSystemRealisableBoxes

/-!
# The realisable coupons of the expansion are zero or bank members

A coupon of the datum of the expansion on two words of letters with coordinates (old letters and strands) whose entries
agree on the valid index lists with a realisable map (Lemma 14.13, Step 7: zero, or a map whose physical kernel is a
nonzero multiple of the table of an actual placed gadget) reads zero or is a bank member at the placements of the
codes and of the names of the route (`plusMem_of_realisable`): the compression of the gadget by the coordinates of
the two words is the map. A coupon whose entries vanish on the valid index lists reads zero
(`read_zero_of_valid`).

So are: the equality tensor of a rail letter with two legs, the identity on its chart (`plusEq2_mem`); the equality
tensor of the colour of a side with two legs on `A^∨ A`, the genuine cap (`plusEqCap_mem`); and the adjoint of a coupon
of the route (`plusAdj_mem`), by the closure of the bank under adjoints.
-/

@[expose] public section


noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Record
  SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle SymPlGH.NativeOwner SymPlGH.Evaluation.Odd
  SymPlGH.Evaluation.Odd.Typed SymPlGH.TwoSorted.MarkedRectangularOperator SymPlGH.Paper.WireSystemRoute
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped BigOperators Matrix

/-! ## Coupons vanishing on the valid index lists -/

section Zero

variable {q : ℕ} {P : Presentation q q} (R₀ : ResiduePalette P) {L : ExactFieldPresentation}
  (ι : P.field.K →+* L.K) (period : ℕ) {names : List ℕ} {dimOf : ℕ → ℕ}
  (C : EvenDatumCore L.K L.complexEmbedding names dimOf) (f : ℂ → L.K) (conj : L.K →+* L.K)

/-- **A coupon of physical letters of the names whose entries vanish on the valid index lists reads zero.** -/
theorem read_zero_of_valid (hf : ∀ z ∈ C.complexData.entries, L.complexEmbedding (f z) = z)
    (codePl : ∀ s, PortPlacement (localExt R₀ period ι) (C.family.X s))
    (pl : ∀ i : Fin names.length, PortPlacement (localExt R₀ period ι) (Fin (dimOf names[i])))
    {fine : ℕ → List Bool} {embed : ℕ → ℕ → List (Fin q ⊕ Fin q) → ℂ}
    {cur : ℕ → List (localExt R₀ period ι).PortCurrent} (k : Fin C.coupons)
    (hU : ∀ a ∈ (C.couponWords k).1, PhysicalLetter (C.fullBankLetters f conj codePl pl) C.lo fine embed cur a)
    (hV : ∀ a ∈ (C.couponWords k).2, PhysicalLetter (C.fullBankLetters f conj codePl pl) C.lo fine embed cur a)
    (hNU : ∀ a ∈ (C.couponWords k).1, a.1 ∈ names) (hNV : ∀ a ∈ (C.couponWords k).2, a.1 ∈ names)
    (h : ∀ o i, Valid dimOf (C.couponWords k).2 o → Valid dimOf (C.couponWords k).1 i → C.couponTable k o i = 0) :
    (C.datum f conj).alph.read (DatumTensors.Gen.coupon k) = 0 := by
  refine C.read_eq_zero_of_couponPhys R₀ ι period f conj hf codePl pl k hU hV ?_
  ext z' z
  refine Finset.sum_eq_zero fun o _ => Finset.sum_eq_zero fun i _ => ?_
  rw [h _ _ (C.valid_listWordIdx f conj _ hNV o) (C.valid_listWordIdx f conj _ hNU i), map_zero, mul_zero,
    zero_mul]

end Zero

/-! ## Realisable coupons at the route -/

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

/-- **A coupon of the expansion whose entries vanish on the valid index lists reads zero**, when the letters of its
words are letters of the names. -/
theorem plusRead_zero_valid (k : Fin (plusCore X R ex).coupons)
    (hNU : ∀ a ∈ ((plusCore X R ex).couponWords k).1, a.1 ∈ (routeKeyData X R).names)
    (hNV : ∀ a ∈ ((plusCore X R ex).couponWords k).2, a.1 ∈ (routeKeyData X R).names)
    (h : ∀ o i, Valid (routeTable X R).alphabet.dim ((plusCore X R ex).couponWords k).2 o →
      Valid (routeTable X R).alphabet.dim ((plusCore X R ex).couponWords k).1 i →
        (plusCore X R ex).couponTable k o i = 0) :
    ((plusCore X R ex).datum 𝐟 𝐜).alph.read (DatumTensors.Gen.coupon k) = 0 := by
  have hplaced := routeNamePl₀_placedAs X R
  exact read_zero_of_valid D.residuePalette (routeLetters X).ι period (plusCore X R ex) 𝐟 𝐜
    (plusCore_rangeSection X R ex) (routeFamilyPl X R) (namePl D.residuePalette (routeLetters X).ι period 𝐏𝐋) k
    (fun a _ => physicalLetter_named (plusCore X R ex) 𝐟 𝐜 hplaced (routeFamilyPl X R) a)
    (fun a _ => physicalLetter_named (plusCore X R ex) 𝐟 𝐜 hplaced (routeFamilyPl X R) a) hNU hNV h

/-- **The equality tensor of a rail letter with two legs is a bank member**: the identity on the chart of the letter. -/
theorem plusEq2_mem (a : Letter) (k : Fin (plusCore X R ex).coupons)
    (hw : (plusCore X R ex).couponWords k = plusWords (routeTable X R) (routeKeyData X R) (.eq2 a))
    (ht : (plusCore X R ex).couponTable k = plusTable (routeTable X R) (routeKeyData X R) (.eq2 a)) :
    (plusCore X R ex).CouponMem D.residuePalette (routeLetters X).ι period 𝐟 𝐜 (routeFamilyPl X R)
      (namePl D.residuePalette (routeLetters X).ι period 𝐏𝐋) k := by
  have hplaced := routeNamePl₀_placedAs X R
  exact (plusCore X R ex).couponMem_of_identity D.residuePalette (routeLetters X).ι period 𝐟 𝐜
    (plusCore_rangeSection X R ex) (routeFamilyPl X R) (namePl D.residuePalette (routeLetters X).ι period 𝐏𝐋) k
    (fun b _ => physicalLetter_named (plusCore X R ex) 𝐟 𝐜 hplaced (routeFamilyPl X R) b) (by rw [hw]; rfl)
    (fun o i => by rw [ht]; rfl)

/-- **The adjoint of a coupon of the route is zero or a bank member** (Lemma 6.4): the coupon of the route is zero or
a bank member, and the bank is closed under adjoints. -/
theorem plusAdj_mem (key : CouponKey) (hkey : key ∈ (routeKeyData X R).keys (T := routeTable X R))
    (k : Fin (plusCore X R ex).coupons)
    (hw : (plusCore X R ex).couponWords k = plusWords (routeTable X R) (routeKeyData X R) (.adj key))
    (ht : (plusCore X R ex).couponTable k = plusTable (routeTable X R) (routeKeyData X R) (.adj key)) :
    ((plusCore X R ex).datum 𝐟 𝐜).alph.read (DatumTensors.Gen.coupon k) = 0 ∨
      (plusCore X R ex).CouponMem D.residuePalette (routeLetters X).ι period 𝐟 𝐜 (routeFamilyPl X R)
        (namePl D.residuePalette (routeLetters X).ι period 𝐏𝐋) k := by
  set j := (routeCouponsAt X R).idx key hkey
  have hw₀ : (plusCore X R ex).couponWords (plusOldIdxD X R ex j) = (routeKeyData X R).words (T := routeTable X R) key :=
    (EvenDatumCore'.oldIdx_words _ _ _ _ _).trans ((routeCouponsAt X R).idx_words _ _)
  have ht₀ : (plusCore X R ex).couponTable (plusOldIdxD X R ex j) = (routeKeyData X R).table (T := routeTable X R) key :=
    (EvenDatumCore'.oldIdx_table _ _ _ _ _).trans ((routeCouponsAt X R).idx_table _ _)
  refine plusAdjoint_mem X R ex (plusOldIdxD X R ex j) k ?_ (fun o i => ?_) (plusOld_mem X R ex j _ rfl)
  · rw [hw, hw₀]; rfl
  · rw [ht, ht₀]; rfl

variable {X}

/-- The replay table of the route at its typing. -/
local notation "𝕋" => routeTable X (routeTyping X)

theorem railLetters_cases {n : ℕ} (h : n ∈ railLetters X) :
    n ∈ (𝕋).oldLetters ∨ ∃ s, n = (𝕋).L.strand s := by
  rcases List.mem_append.mp h with h | h
  · exact Or.inl h
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · exact Or.inr ⟨false, rfl⟩
    · exact Or.inr ⟨true, rfl⟩

variable (X)

set_option maxHeartbeats 800000 in
/-- **A coupon of the expansion with the entries of a realisable map is zero or a bank member** (Lemma 14.13, Step
7): on words of old letters and strands, a realisable map is zero on the valid index lists, or the compression of an
actual placed gadget between the physical words by the coordinates of the words. -/
theorem plusMem_of_realisable (k : Fin (plusCore X (routeTyping X) ex).coupons) {U V : Word}
    (hw : (plusCore X (routeTyping X) ex).couponWords k = (U, V)) (hU : ∀ a ∈ U, a.1 ∈ railLetters X)
    (hV : ∀ a ∈ V, a.1 ∈ railLetters X) {M : List ℕ → List ℕ → (routeLetters X).K.K}
    (hM : IsRealisableMap X U V M)
    (ht : ∀ o i, Valid (𝕋).alphabet.dim V o → Valid (𝕋).alphabet.dim U i →
      (plusCore X (routeTyping X) ex).couponTable k o i = M o i) :
    ((plusCore X (routeTyping X) ex).datum 𝐟 𝐜).alph.read (DatumTensors.Gen.coupon k) = 0 ∨
      (plusCore X (routeTyping X) ex).CouponMem D.residuePalette (routeLetters X).ι period 𝐟 𝐜
        (routeFamilyPl X (routeTyping X))
        (namePl D.residuePalette (routeLetters X).ι period (routeNamePl₀ X (routeTyping X) (routeLetters X).ι
          (routeLetters X).ι_emb)) k := by
  have hplaced := routeNamePl₀_placedAs X (routeTyping X)
  have hpl : ∀ W : Word, (∀ a ∈ W, a.1 ∈ railLetters X) → ∀ a ∈ W,
      a.1 ∈ (routeKeyData X (routeTyping X)).names ∧
        (namePl D.residuePalette (routeLetters X).ι period
          (routeNamePl₀ X (routeTyping X) (routeLetters X).ι (routeLetters X).ι_emb)
          ((plusCore X (routeTyping X) ex).nameIdx a.1)).PlacedAs
        (tableRailFine (𝕋).L (routeLetters X).fine a.1)
        ((tableRailCurrent D.residuePalette (𝕋).L (routeLetters X).current a.1).map
          (D.residuePalette.loosenCurrent period))
        (fun b c => (routeLetters X).K.complexEmbedding (tableRailEmbed (𝕋).L (routeLetters X).embed a.1 b c)) :=
    fun W hW a ha => by
      rw [plusCore_nameIdx]
      exact routePlaced_rail hplaced (railLetters_cases (hW a ha))
  rcases hM with ⟨G, c, hc, hG⟩ | hz
  · refine Or.inr (EvenDatumCore.couponMem_compressWith D.residuePalette (routeLetters X).ι period
      (routeLetters X).ι_emb (routeLetters X).star_emb (plusCore X (routeTyping X) ex) 𝐟 𝐜
      (plusCore_rangeSection X (routeTyping X) ex) (tableRailFine (𝕋).L (routeLetters X).fine)
      (tableRailEmbed (𝕋).L (routeLetters X).embed) (tableRailCurrent D.residuePalette (𝕋).L (routeLetters X).current)
      (routeFamilyPl X (routeTyping X))
      (namePl D.residuePalette (routeLetters X).ι period
        (routeNamePl₀ X (routeTyping X) (routeLetters X).ι (routeLetters X).ι_emb)) k U V (by rw [hw]) (by rw [hw])
      (hpl U hU) (hpl V hV) G c⁻¹ (inv_ne_zero hc) fun o i vo vi => ?_)
    rw [ht o i vo vi]
    unfold compress
    simp only [hG]
    rw [← compress_rangeKernel (routeRailCoords X).iso hU hV M o i vo vi, Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    field_simp
  · refine Or.inl (plusRead_zero_valid X (routeTyping X) ex k ?_ ?_ ?_)
    · rw [hw]; exact fun a ha => (hpl U hU a ha).1
    · rw [hw]; exact fun a ha => (hpl V hV a ha).1
    · rw [hw]
      exact fun o i vo vi => (ht o i vo vi).trans (hz o i vo vi)

/-- **The equality tensor of the colour of a side with two legs is a bank member**: on `A^∨ A`, the genuine cap of the
colour letter. -/
theorem plusEqCap_mem (s : Bool) (k : Fin (plusCore X (routeTyping X) ex).coupons)
    (hw : (plusCore X (routeTyping X) ex).couponWords k =
      plusWords (𝕋) (routeKeyData X (routeTyping X)) (.eqCap ((𝕋).L.strand s, false)))
    (ht : (plusCore X (routeTyping X) ex).couponTable k =
      plusTable (𝕋) (routeKeyData X (routeTyping X)) (.eqCap ((𝕋).L.strand s, false))) :
    ((plusCore X (routeTyping X) ex).datum 𝐟 𝐜).alph.read (DatumTensors.Gen.coupon k) = 0 ∨
      (plusCore X (routeTyping X) ex).CouponMem D.residuePalette (routeLetters X).ι period 𝐟 𝐜
        (routeFamilyPl X (routeTyping X))
        (namePl D.residuePalette (routeLetters X).ι period (routeNamePl₀ X (routeTyping X) (routeLetters X).ι
          (routeLetters X).ι_emb)) k := by
  have hA : ∀ a ∈ [((𝕋).L.strand s, false)], a.1 ∈ railLetters X := fun a ha => by
    rw [List.mem_singleton.mp ha]
    exact (routeRailCoords X).strand s
  have hcap := RangeMap.cap (routeRailCoords X).empty (routeRailCoords X).currentLength
    (routeRailCoords X).projection [((𝕋).L.strand s, false)] hA
  have hdw : WordNode.dualWord [((𝕋).L.strand s, false)] = [((𝕋).L.strand s, true)] := by
    simp [WordNode.dualWord]
  rw [hdw] at hcap
  refine plusMem_of_realisable X ex k (U := [((𝕋).L.strand s, true), ((𝕋).L.strand s, false)]) (V := [])
    (by rw [hw]; rfl) ?_ (by simp) (Or.inl hcap) fun o i vo vi => ?_
  · intro a ha
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl <;> exact (routeRailCoords X).strand s
  · rw [ht]
    have ho : o = [] := by cases vo; rfl
    obtain ⟨i₀, i₁, rfl⟩ : ∃ i₀ i₁, i = [i₀, i₁] := by
      have hl := vi.length_eq
      rcases i with _ | ⟨i₀, _ | ⟨i₁, _ | ⟨i₂, i⟩⟩⟩
      · simp at hl
      · simp at hl
      · exact ⟨i₀, i₁, rfl⟩
      · simp at hl
    subst ho
    show (if [] = [] ∧ i₀ = i₁ then (1 : (routeLetters X).K.K) else 0) =
      if [] = [] ∧ [i₁] = [i₀].reverse then 1 else 0
    simp only [List.reverse_singleton, List.cons.injEq, and_true, true_and]
    exact if_congr ⟨fun h => h.symm, fun h => h.symm⟩ rfl rfl

end Route

end SymPlGH.Paper.Section14Record
