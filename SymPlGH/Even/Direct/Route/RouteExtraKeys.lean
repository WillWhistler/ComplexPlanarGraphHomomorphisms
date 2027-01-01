module

public import SymPlGH.Even.Direct.Route.RouteTDCouponMem
public import SymPlGH.Even.Direct.Even.EvenChartActual
public import SymPlGH.Even.Direct.Route.RouteCopyWire
public import SymPlGH.Problem.Marked.MarkedRectangularParallel

/-!
# The occurrences of the further labels of the route are bank members

Lemma 14.35 (the coupons of the probe bank are actual), Lemmas 14.13, 14.20 and 14.21 (the decoders), Lemma 14.37 (the
closures of the charts), Theorem 14.1.

A coupon actual at its type, a nonzero multiple of the compression of a placed gadget between the physical words of
its words with the strands on one port each, is a bank member at the charts of its words when its letters are old
letters and strands (`EvenDatumCore.couponMem_compressWith`, `routeMem_of_actualAt`). The decoders of the route are
actual at their types: the field decoders by the choice of the inputs of the seed (`routeInputs_spec`), the decoders of
the bank currents and the constant decoders by the bent duplication and the unit state of a strand
(`EvenTableInputs.vacuumDecoder_actualAt`, `EvenTableInputs.unitDecoder_actualAt`): `routeDecoder_mem`. The closure of
the chart of a bank current `M`, at `[Mᵛ] → [Aᵛ, A]`, is the inverse unit of the vacuum of `M` times the conjugate
coordinate of `M` (`routeClosure_entry`), a nonzero multiple of the compression of two straight wires of the shore
(`routeClosure_mem`). So every occurrence of a further label at a listed type is a bank member (`routeExtraMem`), and
every coupon of the datum of the typed names of the route reads zero or is a bank member, the names placed at
placements placed as their physical words (`routeTD_couponsZeroOrMem_placed`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Even.Record SymPlGH.TwoSorted
  SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Odd.Typed SymPlGH.Evaluation.Odd.Record
  SymPlGH.TwoSorted.MarkedRectangularOperator
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Decision.Even.Exist (SeedCat)
open scoped BigOperators Matrix Kronecker

/-! ## Coupons actual at their types -/

section Compress

variable {q : ℕ} {P : Presentation q q} (R₀ : ResiduePalette P) {L : ExactFieldPresentation} [StarRing L.K]
  (ι : P.field.K →+* L.K) (period : ℕ)
  (ι_emb : ∀ z, L.complexEmbedding (ι z) = P.field.complexEmbedding z)
  (star_emb : ∀ z : L.K, L.complexEmbedding (star z) = star (L.complexEmbedding z))

include ι_emb star_emb in
/-- **A coupon whose entries are a multiple of the compression of an actual gadget between the physical words of its
words is a bank member at the charts of its words** (Lemmas 14.21 and 14.35 and Section 14), when every letter of its
words is
the letter of a name placed as its physical word. -/
theorem EvenDatumCore.couponMem_compressWith {names : List ℕ} {dimOf : ℕ → ℕ}
    (C : EvenDatumCore L.K L.complexEmbedding names dimOf) (f : ℂ → L.K) (conj : L.K →+* L.K)
    (hf : ∀ z ∈ C.complexData.entries, L.complexEmbedding (f z) = z)
    (fine : ℕ → List Bool) (embed : ℕ → ℕ → List (Fin q ⊕ Fin q) → L.K) (current : ℕ → List R₀.PortCurrent)
    (codePl : ∀ s, PortPlacement (localExt R₀ period ι) (C.family.X s))
    (pl : ∀ i : Fin names.length, PortPlacement (localExt R₀ period ι) (Fin (dimOf names[i])))
    (k : Fin C.coupons) (U V : Word) (hwU : (C.couponWords k).1 = U) (hwV : (C.couponWords k).2 = V)
    (hU : ∀ a ∈ U, a.1 ∈ names ∧ (pl (C.nameIdx a.1)).PlacedAs (fine a.1)
      ((current a.1).map (R₀.loosenCurrent period)) (fun b c => L.complexEmbedding (embed a.1 b c)))
    (hV : ∀ a ∈ V, a.1 ∈ names ∧ (pl (C.nameIdx a.1)).PlacedAs (fine a.1)
      ((current a.1).map (R₀.loosenCurrent period)) (fun b c => L.complexEmbedding (embed a.1 b c)))
    (G : MarkedRectangularOperator R₀ (wordFine fine U).get (wordFine fine V).get
      (currentAt R₀ (wordCurrent R₀ current U)) (currentAt R₀ (wordCurrent R₀ current V)))
    (s : L.K) (hs : s ≠ 0)
    (hE : ∀ o i, Valid dimOf V o → Valid dimOf U i →
      C.couponTable k o i = s * compress ι fine embed U V G.table o i) :
    C.CouponMem R₀ ι period f conj codePl pl k := by
  have hN := ResiduePalette.currentCodeMapBank_coefficientExtend ι ι_emb
    (ResiduePalette.currentCodeMapBank_phaseLoosened period (R₀.table_mem G))
  have e1 : ∀ W : Word, (fun j : Fin (wordFine fine W).length => (wordFine fine W).getD j.val false) =
      (wordFine fine W).get := fun W => funext fun j => by rw [List.get_eq_getElem, List.getD_eq_getElem]
  have e3 : ∀ W : Word, (fun j : Fin (wordFine fine W).length => currentAt (localExt R₀ period ι)
      (wordCurrent (localExt R₀ period ι) (fun x => (current x).map (R₀.loosenCurrent period)) W) j) =
      R₀.loosenCurrent period ∘ currentAt R₀ (wordCurrent R₀ current W) := fun W => funext fun j => by
    show (wordCurrent (R₀.phaseLoosened period) (fun x => (current x).map (R₀.loosenCurrent period)) W).getD j.val 0 =
      R₀.loosenCurrent period ((wordCurrent R₀ current W).getD j.val 0)
    rw [wordCurrent_loosen]
    exact (currentAt_map R₀ _ (R₀.loosenCurrent_zero period) _ j).symm
  refine C.couponMem_of_physical R₀ ι period f conj hf codePl pl fine
    (fun x a c => L.complexEmbedding (embed x a c)) (fun x => (current x).map (R₀.loosenCurrent period)) k U V hwU hwV
    hU hV (N := G.table.map P.field.complexEmbedding) (by rw [e1, e1, e3, e3]; exact hN) s hs ?_
  intro o i ho hi
  rw [hE o i ho hi]
  exact compress_read ι ι_emb star_emb _ _ _ _ _ _ _ _

end Compress

/-! ## The route -/

section Route

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  {X : RouteEntrance D DL DR C} [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]
  {R : RouteTyping}
  {plN : ∀ n ∈ (routeKeyData X R).names,
    PortPlacement (localExt D.residuePalette period (routeLetters X).ι) (Fin ((routeTable X R).alphabet.dim n))}

/-- **The old letters and the strands are placed as their physical words** (Theorem 14.1): at the placements
of their names, in the coordinates of the letters with each strand on one port of its shore. -/
theorem routePlaced_rail (hplaced : ∀ n hn, (plN n hn).PlacedAs (routeNameFine X R n) (routeNameCur X R n)
      (routeNameEmbed X R n)) {n : ℕ}
    (hn : n ∈ (routeTable X R).oldLetters ∨ ∃ s, n = (routeTable X R).L.strand s) :
    n ∈ (routeKeyData X R).names ∧
      (namePl D.residuePalette (routeLetters X).ι period plN ((routeDatumAt X R).nameIdx n)).PlacedAs
        (tableRailFine (routeTable X R).L (routeLetters X).fine n)
        ((tableRailCurrent D.residuePalette (routeTable X R).L (routeLetters X).current n).map
          (D.residuePalette.loosenCurrent period))
        (fun b c => (routeLetters X).K.complexEmbedding
          (tableRailEmbed (routeTable X R).L (routeLetters X).embed n b c)) := by
  rcases hn with ho | ⟨s, rfl⟩
  · have h1 : n ≠ (routeTable X R).L.strandL := fun e => (routeTable X R).physicalLetters.1 (e ▸ ho)
    have h2 : n ≠ (routeTable X R).L.strandR := fun e => (routeTable X R).physicalLetters.2.1 (e ▸ ho)
    refine ⟨routeNames_old X R n ho, (routePlaced_old hplaced n ho).congr_data ?_ ?_ ?_⟩
    · simp [tableRailFine, h1, h2]
    · simp [tableRailCurrent, h1, h2]
    · funext b c
      simp [tableRailEmbed, h1, h2]
  · refine ⟨(routeStrand_names X R s).1, (routePlaced_strand hplaced s).congr_data ?_ ?_ ?_⟩
    · cases s
      · simp [tableRailFine, PhysicalLabels.strand]
      · simp [tableRailFine, PhysicalLabels.strand, (routeStrands_ne X R).symm]
    · have hs : (routeTable X R).L.strand s = (routeTable X R).L.strandL ∨
          (routeTable X R).L.strand s = (routeTable X R).L.strandR := by
        cases s
        · exact Or.inl rfl
        · exact Or.inr rfl
      simp [tableRailCurrent, hs, D.residuePalette.loosenCurrent_zero]
    · funext b c
      cases s
      · simp only [tableRailEmbed, PhysicalLabels.strand, Bool.false_eq_true, ↓reduceIte, railEmbed]
        split_ifs <;> simp
      · simp only [tableRailEmbed, PhysicalLabels.strand, ↓reduceIte, (routeStrands_ne X R).symm, railEmbed]
        split_ifs <;> simp

/-- **A coupon actual at its type is a bank member** (Lemmas 14.21 and 14.35 and Section 14): a
coupon of the datum of the
route on a type of old letters and strands, at which the table is actual, at placements placed as the physical words of
the names. -/
theorem routeMem_of_actualAt (hplaced : ∀ n hn, (plN n hn).PlacedAs (routeNameFine X R n) (routeNameCur X R n)
      (routeNameEmbed X R n)) (l : ℕ) (t : Word × Word)
    (hact : (routeTable X R).ActualAt D.residuePalette (routeLetters X).ι (routeLetters X).fine (routeLetters X).embed
      (routeLetters X).current l t)
    (hlet : ∀ a ∈ t.1 ++ t.2, a.1 ∈ (routeTable X R).oldLetters ∨ ∃ s, a.1 = (routeTable X R).L.strand s)
    (k : Fin (routeDatumAt X R).coupons) (hwk : (routeDatumAt X R).couponWords k = t)
    (htk : (routeDatumAt X R).couponTable k = (routeTable X R).alphabet.coupon l t.1 t.2) :
    (routeDatumAt X R).CouponMem D.residuePalette (routeLetters X).ι period (rangeSection (routeLetters X).K)
      (starRingEnd (routeLetters X).K.K) (routeFamilyPl X R) (namePl D.residuePalette (routeLetters X).ι period plN)
      k := by
  obtain ⟨G, c, hc, hG⟩ := hact
  refine (routeDatumAt X R).couponMem_compressWith D.residuePalette (routeLetters X).ι period (routeLetters X).ι_emb
    (routeLetters X).star_emb (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K)
    (routeDatum_rangeSection X R) (tableRailFine (routeTable X R).L (routeLetters X).fine)
    (tableRailEmbed (routeTable X R).L (routeLetters X).embed)
    (tableRailCurrent D.residuePalette (routeTable X R).L (routeLetters X).current) (routeFamilyPl X R)
    (namePl D.residuePalette (routeLetters X).ι period plN) k t.1 t.2 (by rw [hwk]) (by rw [hwk])
    (fun a ha => routePlaced_rail hplaced (hlet a (List.mem_append_left _ ha)))
    (fun a ha => routePlaced_rail hplaced (hlet a (List.mem_append_right _ ha))) G c hc fun o i ho hi => ?_
  rw [htk]
  exact hG o i ho hi

/-- **The decoders of the route are bank members at their types** (Lemmas 14.13, 14.20 and 14.21): the field decoders
by the choice of the inputs of the seed, the decoders of the bank currents by the bent duplication of the strand, the
constant decoders by the unit state of the strand. -/
theorem routeDecoder_mem (hplaced : ∀ n hn, (plN n hn).PlacedAs (routeNameFine X R n) (routeNameCur X R n)
      (routeNameEmbed X R n)) (s : Bool) (l : ℕ) (hl : l ∈ (routeTable X R).decoders s) (t : Word × Word)
    (ht : t ∈ (routeTableInputs X).decoderTypes l) (k : Fin (routeDatumAt X R).coupons)
    (hwk : (routeDatumAt X R).couponWords k = t)
    (htk : (routeDatumAt X R).couponTable k = (routeTable X R).alphabet.coupon l t.1 t.2) :
    (routeDatumAt X R).CouponMem D.residuePalette (routeLetters X).ι period (rangeSection (routeLetters X).K)
      (starRingEnd (routeLetters X).K.K) (routeFamilyPl X R) (namePl D.residuePalette (routeLetters X).ι period plN)
      k := by
  have fit := (routeTableInputs X).replayTable_fit (route_fd X) R
  have hstr : ∀ s', ((routeLetters X).strandLetter s', false).1 = (routeTable X R).L.strand s' :=
    fun s' => (fit.strand s').symm
  have hl' : l ∈ TableLabel.numbersWhere
      (TableLabel.IsDecoder (Bank := TableBank DL DR) (St := NormalState D period) (Cat := SeedCat D period) s) := hl
  obtain ⟨x, hx, rfl⟩ := (TableLabel.mem_numbersWhere _ l).mp hl'
  cases x with
  | fieldDecoder s' m =>
    rw [(routeTableInputs X).decoderTypes_fieldDecoder, List.mem_singleton] at ht
    subst ht
    refine routeMem_of_actualAt hplaced _ _ ((routeInputs_spec X R).1 s' m) ?_ k hwk htk
    intro a ha
    simp only [List.nil_append, List.mem_append, List.mem_singleton] at ha
    rcases ha with ha | rfl
    · obtain ⟨b, hb, hab⟩ := mem_dualWord_fst ha
      exact Or.inl (hab ▸ ((routeDD X) s' m).old b hb)
    · exact Or.inr ⟨s', hstr s'⟩
  | vacuumDecoder s' M =>
    rw [(routeTableInputs X).decoderTypes_vacuumDecoder, List.mem_singleton] at ht
    subst ht
    refine routeMem_of_actualAt hplaced _ _
      ((routeTableInputs X).vacuumDecoder_actualAt (routeTable X R) fit rfl (fun _ => rfl) s' M) ?_ k hwk htk
    intro a ha
    simp only [List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl
    · exact Or.inl ((routeLetters X).bankKey_mem s' M)
    · exact Or.inr ⟨s', hstr s'⟩
  | unitDecoder s' =>
    rw [(routeTableInputs X).decoderTypes_unitDecoder, List.mem_singleton] at ht
    subst ht
    refine routeMem_of_actualAt hplaced _ _
      ((routeTableInputs X).unitDecoder_actualAt (routeTable X R) fit rfl (fun _ => rfl) s') ?_ k hwk htk
    intro a ha
    simp only [List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at ha
    subst ha
    exact Or.inr ⟨s', hstr s'⟩
  | _ => simp [TableLabel.IsDecoder] at hx

/-- **A closure type of the route is the closure of the chart of a bank current** (Lemmas 14.22 and 14.37): a type
listed at a closure label is `[Mᵛ] → [Aᵛ, A]` for a current `M` of the bank of the shore of the label, the label of
the closure of the unnormalised chart of `M`. -/
theorem routeClosure_type {l : ℕ} {t : Word × Word}
    (ht : t ∈ closureTypes (routeTable X R) (routeTable X R).islandLabel (routeChartTypes X R) l) :
    ∃ (s : Bool) (M : TableBank DL DR s), l = (routeTable X R).islandLabel (.cl ((routeTable X R).L.strand s) 0
        (EvenTableInputs.labelNumber
          (.chartRaw s M : TableLabel (TableBank DL DR) (NormalState D period) (SeedCat D period)))) ∧
      t = ([((routeLetters X).bankN s M, true)],
        [((routeTable X R).L.strand s, true), ((routeTable X R).L.strand s, false)]) := by
  have fit := (routeTableInputs X).replayTable_fit (route_fd X) R
  unfold closureTypes at ht
  obtain ⟨s, -, hs⟩ := List.mem_flatMap.mp ht
  obtain ⟨ch, hch, hc⟩ := List.mem_flatMap.mp hs
  by_cases hl : (routeTable X R).islandLabel (.cl ((routeTable X R).L.strand s) 0 ch) = l
  · rw [ite_eq_left hl] at hc
    obtain ⟨tp, htp, hcl⟩ := List.mem_filterMap.mp hc
    unfold routeChartTypes at htp
    obtain ⟨s'', -, hs''⟩ := List.mem_flatMap.mp htp
    obtain ⟨ω, hω, hωt⟩ := List.mem_filterMap.mp hs''
    by_cases hω' : EvenTableInputs.atVacuum (St := NormalState D period) (Cat := SeedCat D period) s''
        (fun M => EvenTableInputs.labelNumber
          (.chartRaw s'' M : TableLabel (TableBank DL DR) (NormalState D period) (SeedCat D period))) 0 ω = ch
    · rw [ite_eq_left hω'] at hωt
      cases hωt
      obtain ⟨M, rfl⟩ := EvenTableInputs.mem_vacua fit s'' _ hω
      rw [closureType_chart] at hcl
      have hch' : ch = EvenTableInputs.labelNumber
          (.chartRaw s'' M : TableLabel (TableBank DL DR) (NormalState D period) (SeedCat D period)) := by
        rw [← hω', EvenTableInputs.atVacuum_number]
      have hss : s'' = s := by
        rw [fit.charts s, hch'] at hch
        obtain ⟨x, hx, hxn⟩ := (TableLabel.mem_numbersWhere _ _).mp hch
        cases TableLabel.number_injective hxn
        simpa [TableLabel.isChart] using hx
      subst hss
      refine ⟨s'', M, ?_, ?_⟩
      · rw [← hl, hch']
      · rw [← Option.some.inj hcl, (routeTableInputs X).foldVacLetter_vacuum]
    · rw [ite_eq_right hω'] at hωt
      cases hωt
  · rw [ite_eq_right hl] at hc
    exact absurd hc List.not_mem_nil

/-- A sum over two-letter colourings is a double sum. -/
theorem sum_fin_two_append {q : ℕ} (F : (Fin (1 + 1) → Fin q ⊕ Fin q) → ℂ) :
    ∑ X, F X = ∑ x0, ∑ x1, F (Fin.append (fun _ : Fin 1 => x0) (fun _ : Fin 1 => x1)) := by
  rw [sum_fin_cons]
  refine Finset.sum_congr rfl fun x0 _ => ?_
  rw [← (Equiv.funUnique (Fin 1) (Fin q ⊕ Fin q)).symm.sum_comp]
  refine Finset.sum_congr rfl fun x1 _ => ?_
  first | refine congrArg (HMul.hMul _) ?_ | refine congrArg (HSMul.hSMul _) ?_ | congr 1
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · rw [Fin.append_left, Subsingleton.elim j 0]
    rfl
  · rw [Fin.append_right, Subsingleton.elim j 0]
    rfl

/-- The list of an appended pair is the pair. -/
theorem ofFn_append_pair {α : Type} (x0 x1 : α) :
    List.ofFn (Fin.append (fun _ : Fin 1 => x0) (fun _ : Fin 1 => x1)) = [x0, x1] := by
  rw [List.ofFn_fin_append]
  simp

/-- Summing the closure sum against the Kronecker deltas at `cz` and `cx`, both in `S`, gives `κ *
    κ * g cz cx`. -/
theorem collapse_closure {α : Type} [Fintype α] [DecidableEq α] (cz cx : α) (S : α → Prop) [DecidablePred S]
    (hz : S cz) (hx : S cx) (κ : ℂ) (g : α → α → ℂ) :
    ∑ x0, ∑ x1, (∑ y0, ∑ y1, star ((if y0 = cz then (1 : ℂ) else 0) * (if y1 = cx then 1 else 0)) *
      ((if y0 = x0 ∧ S x0 then κ else 0) * (if y1 = x1 ∧ S x1 then κ else 0))) * g x0 x1 = κ * κ * g cz cx := by
  have inner : ∀ x0 x1, (∑ y0, ∑ y1, star ((if y0 = cz then (1 : ℂ) else 0) * (if y1 = cx then 1 else 0)) *
      ((if y0 = x0 ∧ S x0 then κ else 0) * (if y1 = x1 ∧ S x1 then κ else 0))) =
      (if cz = x0 ∧ S x0 then κ else 0) * (if cx = x1 ∧ S x1 then κ else 0) := by
    intro x0 x1
    rw [Finset.sum_eq_single cz (fun y _ hy => by simp [hy]) (by simp)]
    rw [Finset.sum_eq_single cx (fun y _ hy => by simp [hy]) (by simp)]
    simp
  simp only [inner]
  rw [Finset.sum_eq_single cz (fun y _ hy => by simp [Ne.symm hy]) (by simp)]
  rw [Finset.sum_eq_single cx (fun y _ hy => by simp [Ne.symm hy]) (by simp)]
  simp [hz, hx]

/-- **The closure of the chart of a bank current is a bank member** (Lemmas 14.22 and 14.37 and
Section 14): its entry at
the
rails `[z, x]` and the dual current at `t` is the inverse unit of the vacuum times the conjugate coordinate of the
current at `(x, z)`, a nonzero multiple of the compression of two straight wires of the shore. -/
theorem routeClosure_mem (hplaced : ∀ n hn, (plN n hn).PlacedAs (routeNameFine X R n) (routeNameCur X R n)
      (routeNameEmbed X R n)) (s : Bool) (M : TableBank DL DR s) (k : Fin (routeDatumAt X R).coupons)
    (hwk : (routeDatumAt X R).couponWords k = ([((routeLetters X).bankN s M, true)],
      [((routeTable X R).L.strand s, true), ((routeTable X R).L.strand s, false)]))
    (htk : (routeDatumAt X R).couponTable k = (routeTable X R).alphabet.coupon
      ((routeTable X R).islandLabel (.cl ((routeTable X R).L.strand s) 0
        (EvenTableInputs.labelNumber
          (.chartRaw s M : TableLabel (TableBank DL DR) (NormalState D period) (SeedCat D period)))))
      [((routeLetters X).bankN s M, true)]
      [((routeTable X R).L.strand s, true), ((routeTable X R).L.strand s, false)]) :
    (routeDatumAt X R).CouponMem D.residuePalette (routeLetters X).ι period (rangeSection (routeLetters X).K)
      (starRingEnd (routeLetters X).K.K) (routeFamilyPl X R) (namePl D.residuePalette (routeLetters X).ι period plN)
      k := by
  obtain ⟨W, c, hc, hW⟩ : ∃ (G : MarkedRectangularOperator D.residuePalette (fun _ : Fin 1 => s)
      (fun _ : Fin 1 => s) 0 0) (c : D.presentation.field.K), c ≠ 0 ∧
      ∀ y x : Fin 1 → Fin q ⊕ Fin q, G.table y x = if y 0 = x 0 ∧ shoreSide (x 0) = s then c else 0 := by
    cases s
    · exact wireGadget_of_control DL.control
    · exact wireGadget_of_control DR.control
  have hNo : (routeLetters X).bankN s M ∈ (routeTable X R).oldLetters := (routeLetters X).bankKey_mem s M
  have hN1 : (routeLetters X).bankN s M ≠ (routeTable X R).L.strandL :=
    fun e => (routeTable X R).physicalLetters.1 (e ▸ hNo)
  have hN2 : (routeLetters X).bankN s M ≠ (routeTable X R).L.strandR :=
    fun e => (routeTable X R).physicalLetters.2.1 (e ▸ hNo)
  have hAs : (routeTable X R).L.strand s = (routeTable X R).L.strandL ∨
      (routeTable X R).L.strand s = (routeTable X R).L.strandR := by
    cases s
    · exact Or.inl rfl
    · exact Or.inr rfl
  have hfA : tableRailFine (routeTable X R).L (routeLetters X).fine ((routeTable X R).L.strand s) = [s] := by
    cases s
    · simp [tableRailFine, PhysicalLabels.strand]
    · simp [tableRailFine, PhysicalLabels.strand, (routeStrands_ne X R).symm]
  have hfN : tableRailFine (routeTable X R).L (routeLetters X).fine ((routeLetters X).bankN s M) = [s, s] := by
    simp only [tableRailFine, hN1, hN2, ↓reduceIte]
    exact EvenTableInputs.bank_fine (E := routeLetters X) s M
  have hcN : (routeLetters X).current ((routeLetters X).bankN s M) = [0, 0] :=
    EvenTableInputs.bank_current (E := routeLetters X) s M
  have hfU : wordFine (tableRailFine (routeTable X R).L (routeLetters X).fine)
      [((routeLetters X).bankN s M, true)] = [s, s] := by simp [wordFine, orFine, hfN]
  have hfV : wordFine (tableRailFine (routeTable X R).L (routeLetters X).fine)
      [((routeTable X R).L.strand s, true), ((routeTable X R).L.strand s, false)] = [s, s] := by
    simp [wordFine, orFine, hfA]
  have hX : (wordFine (tableRailFine (routeTable X R).L (routeLetters X).fine)
      [((routeLetters X).bankN s M, true)]).length = 1 + 1 := by rw [hfU]; rfl
  have hY : (wordFine (tableRailFine (routeTable X R).L (routeLetters X).fine)
      [((routeTable X R).L.strand s, true), ((routeTable X R).L.strand s, false)]).length = 1 + 1 := by
    rw [hfV]; rfl
  have hconst : ∀ j : Fin (1 + 1), Fin.append (fun _ : Fin 1 => s) (fun _ : Fin 1 => s) j = s := fun j =>
    Fin.addCases (fun i => by rw [Fin.append_left]) (fun i => by rw [Fin.append_right]) j
  have hzero : ∀ j : Fin (1 + 1), Fin.append (0 : Fin 1 → D.residuePalette.PortCurrent) 0 j = 0 := fun j =>
    Fin.addCases (fun i => by rw [Fin.append_left]; rfl) (fun i => by rw [Fin.append_right]; rfl) j
  have hgU : ∀ m < (wordFine (tableRailFine (routeTable X R).L (routeLetters X).fine)
      [((routeLetters X).bankN s M, true)]).length, (wordFine (tableRailFine (routeTable X R).L (routeLetters X).fine)
        [((routeLetters X).bankN s M, true)]).getD m false = s := by
    intro m hm
    rw [hfU] at hm ⊢
    have hm2 : m < 2 := by simpa using hm
    interval_cases m <;> rfl
  have hgV : ∀ m < (wordFine (tableRailFine (routeTable X R).L (routeLetters X).fine)
      [((routeTable X R).L.strand s, true), ((routeTable X R).L.strand s, false)]).length,
      (wordFine (tableRailFine (routeTable X R).L (routeLetters X).fine)
        [((routeTable X R).L.strand s, true), ((routeTable X R).L.strand s, false)]).getD m false = s := by
    intro m hm
    rw [hfV] at hm ⊢
    have hm2 : m < 2 := by simpa using hm
    interval_cases m <;> rfl
  have hwU0 : wordCurrent (localExt D.residuePalette period (routeLetters X).ι)
      (fun n => (tableRailCurrent D.residuePalette (routeTable X R).L (routeLetters X).current n).map
        (D.residuePalette.loosenCurrent period)) [((routeLetters X).bankN s M, true)] = [0, 0] := by
    simp [wordCurrent, orCurrent, tableRailCurrent, hN1, hN2, hcN, D.residuePalette.loosenCurrent_zero]
  have hwV0 : wordCurrent (localExt D.residuePalette period (routeLetters X).ι)
      (fun n => (tableRailCurrent D.residuePalette (routeTable X R).L (routeLetters X).current n).map
        (D.residuePalette.loosenCurrent period))
      [((routeTable X R).L.strand s, true), ((routeTable X R).L.strand s, false)] = [0, 0] := by
    simp [wordCurrent, orCurrent, tableRailCurrent, hAs, D.residuePalette.loosenCurrent_zero]
  have getD00 : ∀ m : ℕ,
      ([0, 0] : List (localExt D.residuePalette period (routeLetters X).ι).PortCurrent).getD m 0 = 0 := by
    intro m
    rcases m with _ | _ | m <;> rfl
  have uEq : (Fin.append (fun _ : Fin 1 => s) (fun _ : Fin 1 => s)) ∘ Fin.cast hX =
      fun j => (wordFine (tableRailFine (routeTable X R).L (routeLetters X).fine)
        [((routeLetters X).bankN s M, true)]).getD j.val false :=
    funext fun j => by rw [Function.comp_apply, hconst, hgU j.val j.isLt]
  have vEq : (Fin.append (fun _ : Fin 1 => s) (fun _ : Fin 1 => s)) ∘ Fin.cast hY =
      fun j => (wordFine (tableRailFine (routeTable X R).L (routeLetters X).fine)
        [((routeTable X R).L.strand s, true), ((routeTable X R).L.strand s, false)]).getD j.val false :=
    funext fun j => by rw [Function.comp_apply, hconst, hgV j.val j.isLt]
  have pEq : (D.residuePalette.loosenCurrent period ∘ Fin.append (0 : Fin 1 → D.residuePalette.PortCurrent) 0) ∘
      Fin.cast hX = fun j => currentAt (localExt D.residuePalette period (routeLetters X).ι)
        (wordCurrent (localExt D.residuePalette period (routeLetters X).ι)
          (fun n => (tableRailCurrent D.residuePalette (routeTable X R).L (routeLetters X).current n).map
            (D.residuePalette.loosenCurrent period)) [((routeLetters X).bankN s M, true)]) j :=
    funext fun j => by
      rw [Function.comp_apply, Function.comp_apply, hzero, D.residuePalette.loosenCurrent_zero]
      unfold currentAt
      rw [hwU0, getD00]
  have qEq : (D.residuePalette.loosenCurrent period ∘ Fin.append (0 : Fin 1 → D.residuePalette.PortCurrent) 0) ∘
      Fin.cast hY = fun j => currentAt (localExt D.residuePalette period (routeLetters X).ι)
        (wordCurrent (localExt D.residuePalette period (routeLetters X).ι)
          (fun n => (tableRailCurrent D.residuePalette (routeTable X R).L (routeLetters X).current n).map
            (D.residuePalette.loosenCurrent period))
          [((routeTable X R).L.strand s, true), ((routeTable X R).L.strand s, false)]) j :=
    funext fun j => by
      rw [Function.comp_apply, Function.comp_apply, hzero, D.residuePalette.loosenCurrent_zero]
      unfold currentAt
      rw [hwV0, getD00]
  have hG1 := ResiduePalette.currentCodeMapBank_coefficientExtend (routeLetters X).ι (routeLetters X).ι_emb
    (ResiduePalette.currentCodeMapBank_phaseLoosened period (D.residuePalette.table_mem (W.parallel W)))
  have hN := (localExt D.residuePalette period (routeLetters X).ι).currentCodeMapBank_recastCuts hG1 hX hY uEq vEq
    pEq qEq (colouringCast hX) (colouringCast hY) (Matrix.submatrix_one_equiv (colouringCast hX))
    (Matrix.submatrix_one_equiv (colouringCast hY))
  have hletN : (routeLetters X).bankN s M ∈ (routeTable X R).oldLetters ∨
      ∃ s', (routeLetters X).bankN s M = (routeTable X R).L.strand s' := Or.inl hNo
  have hletA : (routeTable X R).L.strand s ∈ (routeTable X R).oldLetters ∨
      ∃ s', (routeTable X R).L.strand s = (routeTable X R).L.strand s' := Or.inr ⟨s, rfl⟩
  have hιc : (routeLetters X).ι c ≠ 0 := (map_ne_zero _).mpr hc
  refine (routeDatumAt X R).couponMem_of_physical D.residuePalette (routeLetters X).ι period
    (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K) (routeDatum_rangeSection X R)
    (routeFamilyPl X R) (namePl D.residuePalette (routeLetters X).ι period plN)
    (tableRailFine (routeTable X R).L (routeLetters X).fine)
    (fun n b c => (routeLetters X).K.complexEmbedding (tableRailEmbed (routeTable X R).L (routeLetters X).embed n b c))
    (fun n => (tableRailCurrent D.residuePalette (routeTable X R).L (routeLetters X).current n).map
      (D.residuePalette.loosenCurrent period)) k [((routeLetters X).bankN s M, true)]
    [((routeTable X R).L.strand s, true), ((routeTable X R).L.strand s, false)] (by rw [hwk]) (by rw [hwk])
    (fun a ha => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
      subst ha
      exact routePlaced_rail hplaced hletN)
    (fun a ha => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl <;> exact routePlaced_rail hplaced hletA)
    hN ((((routeLetters X).vacUnit s M)⁻¹ : (routeLetters X).K.Kˣ) * ((routeLetters X).ι c * (routeLetters X).ι c)⁻¹)
    (mul_ne_zero (Units.ne_zero _) (inv_ne_zero (mul_ne_zero hιc hιc))) ?_
  intro o i ho hi
  obtain ⟨z, x, rfl, hz, hx⟩ := valid_pair ho
  obtain ⟨tt, rfl, -⟩ : ∃ tt, i = [tt] ∧ tt < (routeTable X R).alphabet.dim ((routeLetters X).bankN s M) := by
    rcases hi with _ | ⟨h1, _ | _⟩
    exact ⟨_, rfl, h1⟩
  have dimA : (routeTable X R).alphabet.dim ((routeTable X R).L.strand s) = q := (routeTable X R).dim_strand s
  have hzq : z < q := dimA ▸ hz
  have hxq : x < q := dimA ▸ hx
  have eA : (fun b c => (routeLetters X).K.complexEmbedding
      (tableRailEmbed (routeTable X R).L (routeLetters X).embed ((routeTable X R).L.strand s) b c)) = railEmbed s := by
    funext b' c'
    cases s
    · simp only [tableRailEmbed, PhysicalLabels.strand, Bool.false_eq_true, ↓reduceIte, railEmbed]
      split_ifs <;> simp
    · simp only [tableRailEmbed, PhysicalLabels.strand, ↓reduceIte, (routeStrands_ne X R).symm, railEmbed]
      split_ifs <;> simp
  have eEA : ∀ (b : Bool) (j : ℕ) (hj : j < q) (y : Fin q ⊕ Fin q),
      orEmbed (fun n b c => (routeLetters X).K.complexEmbedding
        (tableRailEmbed (routeTable X R).L (routeLetters X).embed n b c)) ((routeTable X R).L.strand s, b) j [y] =
        if y = strandColour s ⟨j, hj⟩ then 1 else 0 := by
    intro b j hj y
    have e' : orEmbed (fun n b c => (routeLetters X).K.complexEmbedding
        (tableRailEmbed (routeTable X R).L (routeLetters X).embed n b c)) ((routeTable X R).L.strand s, b) =
        orEmbed (fun _ => railEmbed s) ((routeTable X R).L.strand s, b) := by
      funext j' w
      cases b
      · exact congrFun (congrFun eA j') w
      · exact congrArg star (congrFun (congrFun eA j') w.reverse)
    rw [e', orEmbed_rail s _ b hj y]
  have wU : ∀ x0 x1 : Fin q ⊕ Fin q, wordEmbed (tableRailFine (routeTable X R).L (routeLetters X).fine)
      (fun n b c => (routeLetters X).K.complexEmbedding
        (tableRailEmbed (routeTable X R).L (routeLetters X).embed n b c)) [((routeLetters X).bankN s M, true)]
      [tt] [x0, x1] = star ((routeLetters X).K.complexEmbedding
        ((routeLetters X).embed ((routeLetters X).bankN s M) tt [x1, x0])) := by
    intro x0 x1
    have hl2 : (orFine (tableRailFine (routeTable X R).L (routeLetters X).fine)
        ((routeLetters X).bankN s M, true)).length = 2 := by simp [orFine, hfN]
    simp only [wordEmbed, hl2, List.take_succ_cons, List.take_zero, List.drop_succ_cons, List.drop_zero]
    simp [orEmbed, tableRailEmbed, hN1, hN2]
  have wV : ∀ y0 y1 : Fin q ⊕ Fin q, wordEmbed (tableRailFine (routeTable X R).L (routeLetters X).fine)
      (fun n b c => (routeLetters X).K.complexEmbedding
        (tableRailEmbed (routeTable X R).L (routeLetters X).embed n b c))
      [((routeTable X R).L.strand s, true), ((routeTable X R).L.strand s, false)] [z, x] [y0, y1] =
      (if y0 = strandColour s ⟨z, hzq⟩ then 1 else 0) * (if y1 = strandColour s ⟨x, hxq⟩ then 1 else 0) := by
    intro y0 y1
    have hl1 : ∀ b, (orFine (tableRailFine (routeTable X R).L (routeLetters X).fine)
        ((routeTable X R).L.strand s, b)).length = 1 := fun b => by cases b <;> simp [orFine, hfA]
    simp only [wordEmbed, hl1, List.take_succ_cons, List.take_zero, List.drop_succ_cons, List.drop_zero,
      eEA true z hzq, eEA false x hxq]
    simp
  have hφ : ∀ (p p' : Prop) [Decidable p] [Decidable p'],
      D.presentation.field.complexEmbedding ((if p then c else 0) * (if p' then c else 0)) =
        (if p then D.presentation.field.complexEmbedding c else 0) *
          (if p' then D.presentation.field.complexEmbedding c else 0) := by
    intro p p' _ _
    split_ifs <;> simp
  rw [htk, routeClosure_entry X R s M tt z x hzq hxq, sum_colouringCast hX, sum_fin_two_append]
  simp only [sum_colouringCast hY, Matrix.submatrix_apply, Equiv.apply_symm_apply, Matrix.map_apply,
    ofFn_colouringCast_symm, sum_fin_two_append, ofFn_append_pair, table_parallel, hW, wU, wV, hφ]
  rw [collapse_closure (strandColour s ⟨z, hzq⟩) (strandColour s ⟨x, hxq⟩) (fun y => shoreSide y = s)
    (shoreSide_strandColour s _) (shoreSide_strandColour s _) (D.presentation.field.complexEmbedding c)
    (fun x0 x1 => star ((routeLetters X).K.complexEmbedding
      ((routeLetters X).embed ((routeLetters X).bankN s M) tt [x1, x0])))]
  rw [EvenTableInputs.bankCoord_colour (E := routeLetters X) s M tt ⟨x, hxq⟩ ⟨z, hzq⟩]
  have hφc : D.presentation.field.complexEmbedding c ≠ 0 := (map_ne_zero _).mpr hc
  simp only [map_mul, map_inv₀, (routeLetters X).ι_emb, (routeLetters X).star_emb]
  field_simp

/-- **The occurrences of the further labels of the route are bank members**
(Lemmas 14.13, 14.20, 14.21, 14.35 and 14.37):
the decoders at their decoder types and the closures of the charts at their closure types. -/
theorem routeExtraMem (hplaced : ∀ n hn, (plN n hn).PlacedAs (routeNameFine X R n) (routeNameCur X R n)
      (routeNameEmbed X R n)) : RouteExtraMem X R plN := by
  intro l _ hlo t ht k hwk htk
  have ht' : t ∈ decoderTypesAt (routeTable X R) (routeTableInputs X).decoderTypes l ∨
      t ∈ closureTypes (routeTable X R) (routeTable X R).islandLabel (routeChartTypes X R) l := by
    have h := ht
    change t ∈ ([] ++ decoderTypesAt (routeTable X R) (routeTableInputs X).decoderTypes l) ++
      closureTypes (routeTable X R) (routeTable X R).islandLabel (routeChartTypes X R) l at h
    rw [List.nil_append, List.mem_append] at h
    exact h
  rcases ht' with hd | hcl
  · unfold decoderTypesAt at hd
    by_cases hdl : l ∈ decoderLabels (routeTable X R)
    · rw [ite_eq_left hdl] at hd
      obtain ⟨s, hs⟩ : ∃ s, l ∈ (routeTable X R).decoders s := by
        rcases List.mem_append.mp hdl with h | h
        · exact ⟨false, h⟩
        · exact ⟨true, h⟩
      exact routeDecoder_mem hplaced s l hs t hd k hwk htk
    · rw [ite_eq_right hdl] at hd
      exact absurd hd List.not_mem_nil
  · obtain ⟨s, M, rfl, rfl⟩ := routeClosure_type hcl
    exact routeClosure_mem hplaced s M k hwk htk

include X in
/-- **The coupons of the datum of the typed names of the route read zero or are bank members** (Lemmas 14.24 and 14.35),
the names placed at placements placed as their physical words. -/
theorem routeTD_couponsZeroOrMem_placed (hplaced : ∀ n hn, (plN n hn).PlacedAs (routeNameFine X R n)
      (routeNameCur X R n) (routeNameEmbed X R n)) :
    (routeTD X R).CouponsZeroOrMem D.residuePalette (routeLetters X).ι period (rangeSection (routeLetters X).K)
      (starRingEnd (routeLetters X).K.K) (routeCodePl X R (routeLetters X).ι (routeLetters X).ι_emb)
      (typedNamePl D.residuePalette (routeLetters X).ι period plN) :=
  routeTD_couponsZeroOrMem_of X R plN hplaced (routeExtraMem hplaced)

end Route

end SymPlGH.Record.Direct
