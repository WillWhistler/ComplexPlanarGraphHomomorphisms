module

public import SymPlGH.Paper.Section14RecordPlusEntryEvalAdjoint
public import SymPlGH.Paper.Section14RecordPlusEntryFactsGates
public import SymPlGH.Paper.Section14RecordPlusDatumData
public import SymPlGH.Even.Direct.Route.RouteTypedImage
public import SymPlGH.Even.Direct.Route.RouteTypedLift

/-!
# The crossings of the expansion `D⁺` are natural at the typed datum (Section 14.10)

A crossing of the colour (or of its dual) of a side with an old letter `y` is a swap of the forward rail (or of the
dual rail) of the side past `y`. From the right, `[y, A] → [A, y]`, its entries are the strand blocks of the table at
`y`, so at every right lift it has the gate data of the swap at every code (`typedDatum_swapGateDataF`,
`typedDatum_swapGateData`) and is natural for every code (`plusTD_codeNatural_crossR`). From the left,
`[A, y] → [y, A]`, its matrix is the adjoint of that of the crossing from the right (the strand blocks are
self-adjoint), so it is natural too (`plusTD_codeNatural_crossL`, `codeNatural_adjoint`). Hence every crossing with an
old letter is natural at the typed datum at every lift (`plusCross_liftNatural`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Record
  SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle SymPlGH.NativeOwner

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]
  (R : RouteTyping) (ex : List PlusKey)

set_option hygiene false in
local notation "𝐍" => (routeKeyData X R).names
set_option hygiene false in
local notation "𝐬" => tablePerm D DL DR C X.fixed X.finite

/-- The colour letters have permutation one. -/
theorem tablePerm_colourAt (s c : Bool) : 𝐬 (colourAt X R s c) = 1 :=
  tablePerm_strand D DL DR C X.fixed X.finite s c

/-- The canonical letter of a letter of the names is the letter. -/
theorem canonLetter_of_mem {y : Letter} (hy : y.1 ∈ 𝐍) : canonLetter 𝐍 y = y :=
  Prod.ext (canonName_of_mem hy) rfl

/-- The entries of a crossing are those of its key. -/
theorem plusCross_table (s c dir inv : Bool) (y : Letter) (h : PlusKey.cross s c dir inv y ∈ plusKeysAt X R ex)
    (o i : List ℕ) : (plusCore X R ex).couponTable (plusKeyIdx X R ex (.cross s c dir inv y) h) o i =
      crossEntry (routeTable X R) s c dir inv y o i := by
  rw [plusKeyIdx_table]
  rfl

/-- The strand blocks of the table are those of the letters of the route. -/
theorem routeTable_pass (s : Bool) : (routeTable X R).pass s = (routeLetters X).pass s :=
  congrFun ((routeTableInputs X).replayTable_fit (route_fd X) R).pass s

/-- **The entries of a crossing from the right are the strand blocks at its letter** (the mates of the dual
letters for the colour, the blocks themselves for the dual colour). -/
theorem plusCrossR_entry (s c : Bool) (y : Letter) (hy : y.1 ∈ (routeLetters X).oldLetters)
    (h : PlusKey.cross s c true false y ∈ plusKeysAt X R ex) (m a' a i : ℕ) :
    (routeLetters X).K.complexEmbedding ((plusCore X R ex).couponTable
      (plusKeyIdx X R ex (.cross s c true false y) h) [m, a'] [a, i]) =
      (routeLetters X).K.complexEmbedding ((routeLetters X).pass s y i m a' a) := by
  rw [plusCross_table]
  cases c
  · show (routeLetters X).K.complexEmbedding ((routeTable X R).pass s (dualLetter y) m i a a') = _
    rw [routeTable_pass]
    exact congrArg (routeLetters X).K.complexEmbedding ((routeLetters X).mate s y hy m i a a')
  · show (routeLetters X).K.complexEmbedding ((routeTable X R).pass s y i m a' a) = _
    rw [routeTable_pass]

/-- **The entries of a crossing from the left are the conjugates of those of the crossing from the right read
across** (the strand blocks are self-adjoint). -/
theorem plusCrossL_entry (s c : Bool) (y : Letter) (hy : y.1 ∈ (routeLetters X).oldLetters)
    (hL : PlusKey.cross s c false false y ∈ plusKeysAt X R ex) (hR : PlusKey.cross s c true false y ∈ plusKeysAt X R ex)
    (o i : List ℕ) :
    (routeLetters X).K.complexEmbedding ((plusCore X R ex).couponTable
      (plusKeyIdx X R ex (.cross s c false false y) hL) o i) =
      star ((routeLetters X).K.complexEmbedding ((plusCore X R ex).couponTable
        (plusKeyIdx X R ex (.cross s c true false y) hR) i o)) := by
  rw [plusCross_table, plusCross_table, ← (routeLetters X).star_emb]
  cases c
  · show (routeLetters X).K.complexEmbedding ((routeTable X R).pass s y (o.getD 1 0) (i.headD 0) (o.headD 0)
        (i.getD 1 0)) = (routeLetters X).K.complexEmbedding (star ((routeTable X R).pass s (dualLetter y) (i.headD 0)
        (o.getD 1 0) (o.headD 0) (i.getD 1 0)))
    rw [routeTable_pass]
    congr 1
    rw [show dualLetter y = (y.1, !y.2) from rfl, (routeLetters X).mate s y hy,
      ((routeLetters X).magic s).selfAdjoint y hy]
  · show (routeLetters X).K.complexEmbedding ((routeTable X R).pass s (dualLetter y) (i.headD 0) (o.getD 1 0)
        (i.getD 1 0) (o.headD 0)) = (routeLetters X).K.complexEmbedding (star ((routeTable X R).pass s y (o.getD 1 0)
        (i.headD 0) (i.getD 1 0) (o.headD 0)))
    rw [routeTable_pass]
    congr 1
    rw [show dualLetter y = (y.1, !y.2) from rfl, (routeLetters X).mate s y hy,
      ((routeLetters X).magic s).selfAdjoint y hy]

/-- **The words of a typed crossing from the right**: the typed letter of `y` at `(s y)⁻¹ ρ` and the colour at
`s y (s y)⁻¹ ρ`, to the colour and the typed letter at `(s y)⁻¹ ρ`. -/
theorem plusTD_crossR_words (s c : Bool) (y : Letter) (hy : y.1 ∈ 𝐍)
    (h : PlusKey.cross s c true false y ∈ plusKeysAt X R ex) (ρ : Equiv.Perm (ClassVariant D DL DR C)) :
    (plusTD X R ex).couponWords ((plusTypedCouponsOf X R ex).num (.inl (plusKeyIdx X R ex (.cross s c true false y) h,
      ρ))) =
      ([typedLetter 𝐬 y ((𝐬 y)⁻¹ * ρ), typedLetter 𝐬 (colourAt X R s c) (𝐬 y * ((𝐬 y)⁻¹ * ρ))],
        [typedLetter 𝐬 (colourAt X R s c) ((𝐬 y)⁻¹ * ρ), typedLetter 𝐬 y ((𝐬 y)⁻¹ * ρ)]) := by
  have h1 := tablePerm_colourAt X R s c
  have hcy := canonLetter_of_mem X R hy
  have hca := canonLetter_of_mem X R (y := colourAt X R s c) (routeStrand_names X R s).1
  rw [((plusTypedCouponsOf X R ex).num_spec _).1]
  simp only [typedCouponWords, plusKeyIdx_words, plusWords, ↓reduceIte, List.map_cons, List.map_nil, hcy, hca,
    LiftedCodes.walk, typedWord, h1, one_mul, mul_one]

/-- **The words of a typed crossing from the left** are those of the crossing from the right exchanged. -/
theorem plusTD_crossL_words (s c : Bool) (y : Letter) (hy : y.1 ∈ 𝐍)
    (h : PlusKey.cross s c false false y ∈ plusKeysAt X R ex) (ρ : Equiv.Perm (ClassVariant D DL DR C)) :
    (plusTD X R ex).couponWords ((plusTypedCouponsOf X R ex).num (.inl (plusKeyIdx X R ex (.cross s c false false y) h,
      ρ))) =
      ([typedLetter 𝐬 (colourAt X R s c) ((𝐬 y)⁻¹ * ρ), typedLetter 𝐬 y ((𝐬 y)⁻¹ * ρ)],
        [typedLetter 𝐬 y ((𝐬 y)⁻¹ * ρ), typedLetter 𝐬 (colourAt X R s c) (𝐬 y * ((𝐬 y)⁻¹ * ρ))]) := by
  have h1 := tablePerm_colourAt X R s c
  have hcy := canonLetter_of_mem X R hy
  have hca := canonLetter_of_mem X R (y := colourAt X R s c) (routeStrand_names X R s).1
  rw [((plusTypedCouponsOf X R ex).num_spec _).1]
  simp only [typedCouponWords, plusKeyIdx_words, plusWords, Bool.false_eq_true, ↓reduceIte, List.map_cons,
    List.map_nil, hcy, hca, LiftedCodes.walk, typedWord, h1, one_mul, mul_one]

/-- **The entries of a typed crossing are those of the crossing.** -/
theorem plusTD_cross_table (key : PlusKey) (h : key ∈ plusKeysAt X R ex) (ρ : Equiv.Perm (ClassVariant D DL DR C))
    (o i : List ℕ) :
    (plusTD X R ex).couponTable ((plusTypedCouponsOf X R ex).num (.inl (plusKeyIdx X R ex key h, ρ))) o i =
      (plusCore X R ex).couponTable (plusKeyIdx X R ex key h) o i := by
  rw [((plusTypedCouponsOf X R ex).num_spec _).2]
  rfl

/-- **A crossing from the right with an old letter is natural for every code of the typed datum**: the swap of the forward rail (the colour) or of the dual rail (the dual colour). -/
theorem plusTD_codeNatural_crossR (s c : Bool) (y : Letter) (hy : y.1 ∈ (routeLetters X).oldLetters)
    (h : PlusKey.cross s c true false y ∈ plusKeysAt X R ex) (ρ : Equiv.Perm (ClassVariant D DL DR C)) :
    (plusTD X R ex).CodeNatural ((plusTypedCouponsOf X R ex).num
      (.inl (plusKeyIdx X R ex (.cross s c true false y) h, ρ))) := by
  have hyn : y.1 ∈ 𝐍 := routeNames_old X R _ hy
  obtain ⟨hAn, hAold⟩ := routeStrand_names X R s
  have hG : ∀ m a' a i, (routeLetters X).K.complexEmbedding ((plusTD X R ex).couponTable
      ((plusTypedCouponsOf X R ex).num (.inl (plusKeyIdx X R ex (.cross s c true false y) h, ρ))) [m, a'] [a, i]) =
      (routeLetters X).K.complexEmbedding ((routeLetters X).pass s y i m a' a) := fun m a' a i => by
    rw [plusTD_cross_table]
    exact plusCrossR_entry X R ex s c y hy h m a' a i
  cases c
  · refine EvenDatumCore.codeNatural_swapF _ (plusTD_crossR_words X R ex s false y hyn h ρ) fun t => ?_
    exact (routeLetters X).typedDatum_swapGateDataF X.ex X.opposite X.fixes X.probes X.fixed X.M X.edge X.left
      X.right X.conjK X.keep X.finite (fun n => 𝐬 (n, false)) (routeNameSort X)
      (routeLabelledName X R) (routeNames_pos X R) (routeSort X) (routeResolution X) (routeSort_full X)
      (routeFamily_cross_algebraic X) (routeResolution_algebraic X) (routeLabelled_carrier_algebraic X R)
      (routeLabelled_reader_algebraic X R) (routeLabelled_readerDual_algebraic X R)
      (Fintype.card (TypedCoupon (ClassVariant D DL DR C) (plusCore X R ex).coupons 𝐍))
      (fun c => typedCouponWords 𝐬 (plusCore X R ex).couponWords
        (typedCouponNumbering (ClassVariant D DL DR C) (plusCore X R ex).coupons 𝐍 c))
      (fun c => typedCouponTable (plusCore X R ex).couponTable
        (typedCouponNumbering (ClassVariant D DL DR C) (plusCore X R ex).coupons 𝐍 c))
      (plusCore X R ex).table_algebraic (routeActualsAt X) 𝐬 (fun _ => rfl)
      (fun _ => rfl) (tablePerm_dual D DL DR C X.fixed X.finite) (routeLabelledName_identified X R) s
      ((routeTable X R).L.strand s) hAn (fun w => by rw [tablePerm_of_not_old X hAold false]; rfl)
      (routeLabelledName_railIdentified X R _ hAn s (Or.inl rfl))
      ((routeTable X R).dim_strand s) y hyn hy (routeTable_dim_old X R hy)
      ((𝐬 y)⁻¹ * ρ) _ hG t
  · refine EvenDatumCore.codeNatural_swap _ (plusTD_crossR_words X R ex s true y hyn h ρ) fun t => ?_
    exact (routeLetters X).typedDatum_swapGateData X.ex X.opposite X.fixes X.probes X.fixed X.M X.edge X.left
      X.right X.conjK X.keep X.finite (fun n => 𝐬 (n, false)) (routeNameSort X)
      (routeLabelledName X R) (routeNames_pos X R) (routeSort X) (routeResolution X) (routeSort_full X)
      (routeFamily_cross_algebraic X) (routeResolution_algebraic X) (routeLabelled_carrier_algebraic X R)
      (routeLabelled_reader_algebraic X R) (routeLabelled_readerDual_algebraic X R)
      (Fintype.card (TypedCoupon (ClassVariant D DL DR C) (plusCore X R ex).coupons 𝐍))
      (fun c => typedCouponWords 𝐬 (plusCore X R ex).couponWords
        (typedCouponNumbering (ClassVariant D DL DR C) (plusCore X R ex).coupons 𝐍 c))
      (fun c => typedCouponTable (plusCore X R ex).couponTable
        (typedCouponNumbering (ClassVariant D DL DR C) (plusCore X R ex).coupons 𝐍 c))
      (plusCore X R ex).table_algebraic (routeActualsAt X) 𝐬 (fun _ => rfl)
      (fun _ => rfl) (tablePerm_dual D DL DR C X.fixed X.finite) (routeLabelledName_identified X R) s
      ((routeTable X R).L.strand s) hAn (fun w => by rw [tablePerm_of_not_old X hAold false]; rfl)
      (routeLabelledName_railIdentified X R _ hAn s (Or.inl rfl))
      ((routeTable X R).dim_strand s) y hyn hy (routeTable_dim_old X R hy)
      ((𝐬 y)⁻¹ * ρ) _ hG t

/-- **A crossing from the left with an old letter is natural for every code of the typed datum**: its
matrix is the adjoint of that of the crossing from the right. -/
theorem plusTD_codeNatural_crossL (s c : Bool) (y : Letter) (hy : y.1 ∈ (routeLetters X).oldLetters)
    (hL : PlusKey.cross s c false false y ∈ plusKeysAt X R ex) (hR : PlusKey.cross s c true false y ∈ plusKeysAt X R ex)
    (ρ : Equiv.Perm (ClassVariant D DL DR C)) :
    (plusTD X R ex).CodeNatural ((plusTypedCouponsOf X R ex).num
      (.inl (plusKeyIdx X R ex (.cross s c false false y) hL, ρ))) := by
  have hyn : y.1 ∈ 𝐍 := routeNames_old X R _ hy
  refine codeNatural_adjoint (plusTD X R ex) (plusTD_crossR_words X R ex s c y hyn hR ρ)
    (plusTD_crossL_words X R ex s c y hyn hL ρ) (fun o i => ?_) (plusTD_codeNatural_crossR X R ex s c y hy hR ρ)
  rw [plusTD_cross_table, plusTD_cross_table]
  exact plusCrossL_entry X R ex s c y hy hL hR o i

/-- **A crossing with an old letter is natural for every code of the typed datum**, from either side. -/
theorem plusTD_codeNatural_cross (s c dir : Bool) (y : Letter) (hy : y.1 ∈ (routeLetters X).oldLetters)
    (h : PlusKey.cross s c dir false y ∈ plusKeysAt X R ex) (ρ : Equiv.Perm (ClassVariant D DL DR C)) :
    (plusTD X R ex).CodeNatural ((plusTypedCouponsOf X R ex).num
      (.inl (plusKeyIdx X R ex (.cross s c dir false y) h, ρ))) := by
  cases dir
  · exact plusTD_codeNatural_crossL X R ex s c y hy h
      (cross_mem_plusKeys _ _ _ s c true false (routeNames_old X R _ hy)) ρ
  · exact plusTD_codeNatural_crossR X R ex s c y hy h ρ

end SymPlGH.Paper.Section14Record
