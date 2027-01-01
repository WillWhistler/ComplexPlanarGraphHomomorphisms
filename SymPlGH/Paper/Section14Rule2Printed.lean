module

public import SymPlGH.Paper.Section14Rule2Lemma
public import SymPlGH.Paper.Section14RecordPlusEntryPrivWalkSIsland
public import SymPlGH.Paper.Section14RecordPlusEntryEvalLift
public import SymPlGH.Paper.Section14RecordPlusEntryTablesLines
public import SymPlGH.Paper.Section14RecordTableLedgerEntriesLifts
public import SymPlGH.Even.Direct.Route.RouteIslandZHyps
public import SymPlGH.Even.Direct.Route.RouteGateFactsZ

/-!
# Lemma 14.51 (Rule 2) at the expansion `D⁺`

The wraps of the family of discs of `D⁺` are the word subdivisions of the cores of its islands: the data of the island
cores of `D⁺` (`plusIslandC`), whose gates are the strip gates of the route read over the datum of `D⁺` at its old rail
coupons. At the typed datum of `D⁺` the facts of the wraps hold: the coupon image of the lifts reads the typed coupons
(`plusTypedImage`), the passages of the dual rails have gate data and carry the code readers of the letters (those of
the route, the old rail coupons of `D⁺` having the tables of the route), the rails have the entries of the table, the
leg ports of the two shores differ, the strands are names of permutation one, the letters of the gates of good letters
are old line letters with line duals, and the twists satisfy the twist laws and twist the typed letters and readers.

* `lemma_14_51_printed`: **Lemma 14.51 (Rule 2)** at a matched pair of a strip of `D⁺`;
* `lemma_14_51_family`: **Lemma 14.51 at every wrap of the family of `D⁺`**: every strip entry of the island table is
  the read gate of a word of good letters at a leg port, and Rule 2 holds at every letter of the word with its port,
  with the image of every station (`Rule2At`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Record
  SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle SymPlGH.NativeOwner SymPlGH.Paper.Section14RecordKit
  SymPlGH.Paper.StepsDiscs

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]
  (B : KitBlocks X) (V : KitBanks B)

set_option quotPrecheck false
set_option hygiene false

/-- The section of the field of the letters. -/
local notation "𝐟" => rangeSection (routeLetters X).K
/-- The conjugation of the field of the letters. -/
local notation "𝐜" => starRingEnd (routeLetters X).K.K
/-- The typing of the route. -/
local notation "𝐑" => routeTyping X
/-- The keys of the kit. -/
local notation "𝐱" => kitExtra X B V
/-- The table of the route. -/
local notation "𝕋" => routeTable X (routeTyping X)
/-- The readers of the typed letters at the lifts. -/
local notation "𝐡𝐫" => fun l a => plusTD_readerCount_lifted X (routeTyping X) (kitExtra X B V)
  (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K) (routePerm X) l a
/-- The readers of the untyped letters. -/
local notation "𝐫𝐝" => fun a => (plusRD X (routeTyping X) (kitExtra X B V)).readerCount a

section Typed

variable (R : RouteTyping)

/-- **The typed datum of the names of the route with given coupons**: the frame, the typed names and the readers of the
route, and the coupons `cw`, `ct`. -/
noncomputable abbrev tdWith (n : ℕ) (cw : Fin n → Word × Word) (ct : Fin n → List ℕ → List ℕ → (routeLetters X).K.K)
    (alg : ∀ x, IsAlgebraic ℚ ((routeLetters X).K.complexEmbedding x)) :
    EvenDatumCore (routeLetters X).K.K (routeLetters X).K.complexEmbedding
      (typedNames (ClassVariant D DL DR C) (routeKeyData X R).names) (typedDimOf (routeTable X R).alphabet.dim) :=
  typedDatum (fun n => tablePerm D DL DR C X.fixed X.finite (n, false)) (routeNameSort X) (routeLabelledName X R)
    (routeNames_pos X R) (routeSort X) (routeResolution X) (routeSort_full X) (routeFamily_cross_algebraic X)
    (routeResolution_algebraic X) (routeLabelled_carrier_algebraic X R) (routeLabelled_reader_algebraic X R)
    (routeLabelled_readerDual_algebraic X R) n cw ct alg (routeActualsAt X)

/-- The gate data of a swap do not depend on the coupons of the typed datum. -/
theorem tdWith_swap_iff {n₁ n₂ : ℕ} (w₁ : Fin n₁ → Word × Word) (w₂ : Fin n₂ → Word × Word)
    (c₁ : Fin n₁ → List ℕ → List ℕ → (routeLetters X).K.K) (c₂ : Fin n₂ → List ℕ → List ℕ → (routeLetters X).K.K)
    (a₁ a₂ : ∀ x, IsAlgebraic ℚ ((routeLetters X).K.complexEmbedding x)) (t : VariantCode D DL DR C)
    (x ain aout : Letter) (G : List ℕ → List ℕ → (routeLetters X).K.K) :
    (tdWith X R n₁ w₁ c₁ a₁).SwapGateData t x ain aout G ↔ (tdWith X R n₂ w₂ c₂ a₂).SwapGateData t x ain aout G :=
  Iff.rfl

/-- The code readers of the passage of a rail do not depend on the coupons of the typed datum, at rail coupons with
equal tables. -/
theorem tdWith_letterCode_iff {n₁ n₂ : ℕ} (w₁ : Fin n₁ → Word × Word) (w₂ : Fin n₂ → Word × Word)
    (c₁ : Fin n₁ → List ℕ → List ℕ → (routeLetters X).K.K) (c₂ : Fin n₂ → List ℕ → List ℕ → (routeLetters X).K.K)
    (a₁ a₂ : ∀ x, IsAlgebraic ℚ ((routeLetters X).K.complexEmbedding x))
    (C₁ C₂ : EvenDatumCore (routeLetters X).K.K (routeLetters X).K.complexEmbedding (routeKeyData X R).names
      (routeTable X R).alphabet.dim) (rot₁ : Letter → Fin C₁.coupons) (rot₂ : Letter → Fin C₂.coupons)
    (htab : ∀ z, C₁.couponTable (rot₁ z) = C₂.couponTable (rot₂ z)) (s : Letter → Equiv.Perm (ClassVariant D DL DR C))
    (a z : Letter) (ρ : Equiv.Perm (ClassVariant D DL DR C)) :
    (tdWith X R n₁ w₁ c₁ a₁).LetterCode
        ((tdWith X R n₁ w₁ c₁ a₁).lo (typedLetter s (canonLetter (routeKeyData X R).names z)
          (railLineLift s (routeKeyData X R).names z ρ)))
        ((tdWith X R n₁ w₁ c₁ a₁).lo (typedLetter s a ρ))
        ((tdWith X R n₁ w₁ c₁ a₁).lo (typedLetter s a (railLineLift s (routeKeyData X R).names z ρ)))
        ((railSwapMatrix (tdWith X R n₁ w₁ c₁ a₁) C₁ s rot₁ a z ρ).map (routeLetters X).K.complexEmbedding) ↔
      (tdWith X R n₂ w₂ c₂ a₂).LetterCode
        ((tdWith X R n₂ w₂ c₂ a₂).lo (typedLetter s (canonLetter (routeKeyData X R).names z)
          (railLineLift s (routeKeyData X R).names z ρ)))
        ((tdWith X R n₂ w₂ c₂ a₂).lo (typedLetter s a ρ))
        ((tdWith X R n₂ w₂ c₂ a₂).lo (typedLetter s a (railLineLift s (routeKeyData X R).names z ρ)))
        ((railSwapMatrix (tdWith X R n₂ w₂ c₂ a₂) C₂ s rot₂ a z ρ).map (routeLetters X).K.complexEmbedding) := by
  unfold railSwapMatrix
  simp only [htab]
  exact Iff.rfl

end Typed

section CouponImage

variable {V' : Type} [Fintype V'] [DecidableEq V'] {K' : Type} [Field K'] {e : K' →+* ℂ} {names : List ℕ}
  {dimOf : ℕ → ℕ} {L' : PlanarCounting.Statement.ExactFieldPresentation}
  {TD : EvenDatumCore K' e (typedNames V' names) (typedDimOf dimOf)} {s : Letter → Equiv.Perm V'}
  {C₀ : EvenDatumCore K' e names dimOf} {f : ℂ → L'.K} {conj : L'.K →+* L'.K}

/-- **The coupon image of the lifts of a route reads its typed coupons.** -/
theorem routeCouponImage_coupon (hTC : TypedCouponsOf TD s C₀) (mate : ∀ x : Letter, s (x.1, !x.2) = (s x)⁻¹)
    (hf₀ : ∀ z ∈ C₀.complexData.entries, L'.complexEmbedding (f z) = z)
    (hf : ∀ z ∈ TD.complexData.entries, L'.complexEmbedding (f z) = z) (φ : K' →+* L'.K)
    (hφ : ∀ x, L'.complexEmbedding (φ x) = e x) :
    (routeCouponImage (conj := conj) hTC mate hf₀ hf φ hφ).coupon = routeTypedCoupon hTC :=
  rfl

end CouponImage

/-- The old rail coupons of `D⁺` have the tables of the rail coupons of the route. -/
theorem plusRot_table (sh : Bool) (z : Letter) :
    (plusCore X (𝐑) (𝐱)).couponTable (plusRotIdx X (𝐑) (𝐱) sh z) =
      (routeDatumAt X (𝐑)).couponTable (routeRotIdx X (𝐑) sh z) :=
  EvenDatumCore'.oldIdx_table _ _ _ _ _

/-- **The passages of the dual rails of `D⁺` have gate data** (Lemma 14.18): those of the route. -/
theorem plusZ_data : ∀ sh z ρ (t : VariantCode D DL DR C),
    (plusTD X (𝐑) (𝐱)).SwapGateData t
      (typedLetter (routePerm X) (canonLetter (routeKeyData X (𝐑)).names z)
        (railLineLift (routePerm X) (routeKeyData X (𝐑)).names z ρ))
      (typedLetter (routePerm X) ((𝕋).L.strand sh, true) ρ)
      (typedLetter (routePerm X) ((𝕋).L.strand sh, true)
        (railLineLift (routePerm X) (routeKeyData X (𝐑)).names z ρ))
      ((plusCore X (𝐑) (𝐱)).couponTable (plusRotIdx X (𝐑) (𝐱) sh z)) := by
  intro sh z ρ t
  rw [plusRot_table]
  exact (tdWith_swap_iff X (𝐑) _ _ _ _ _ _ t _ _ _ _).mp (routeZ_data X (𝐑) sh z ρ t)

/-- **The passages of the dual rails of `D⁺` carry the code readers of the letters**: those of the route. -/
theorem plusZ_hcode : ∀ sh z (ρ : Equiv.Perm (ClassVariant D DL DR C)),
    (plusTD X (𝐑) (𝐱)).LetterCode
      ((plusTD X (𝐑) (𝐱)).lo (typedLetter (routePerm X) (canonLetter (routeKeyData X (𝐑)).names z)
        (railLineLift (routePerm X) (routeKeyData X (𝐑)).names z ρ)))
      ((plusTD X (𝐑) (𝐱)).lo (typedLetter (routePerm X) ((𝕋).L.strand sh, true) ρ))
      ((plusTD X (𝐑) (𝐱)).lo (typedLetter (routePerm X) ((𝕋).L.strand sh, true)
        (railLineLift (routePerm X) (routeKeyData X (𝐑)).names z ρ)))
      ((railSwapMatrix (plusTD X (𝐑) (𝐱)) (plusCore X (𝐑) (𝐱)) (routePerm X) (plusRotIdx X (𝐑) (𝐱) sh)
        ((𝕋).L.strand sh, true) z ρ).map (routeLetters X).K.complexEmbedding) :=
  fun sh z ρ => (tdWith_letterCode_iff X (𝐑) _ _ _ _ _ _ (routeDatumAt X (𝐑)) (plusCore X (𝐑) (𝐱))
    (routeRotIdx X (𝐑) sh) (plusRotIdx X (𝐑) (𝐱) sh) (fun z => (plusRot_table X B V sh z).symm) (routePerm X)
    ((𝕋).L.strand sh, true) z ρ).mp (routeZ_hcode X (𝐑) sh z ρ)

/-- **The rails of `D⁺` have the entries of the table of the route.** -/
theorem plusZ_rotTable : ∀ sh, ∀ z : Letter, z.1 ∈ (routeKeyData X (𝐑)).names → ∀ o i,
    (plusCore X (𝐑) (𝐱)).couponTable (plusRotIdx X (𝐑) (𝐱) sh z) o i = rotRailEntry (𝕋) sh z o i := by
  intro sh z hz o i
  rw [plusRot_table]
  exact routeRotTable X (𝐑) sh z hz o i

/-- **The datum letters of the names of `D⁺` have the dimensions of their names.** -/
theorem plusZ_hdim : ∀ a : Letter, a.1 ∈ (routeKeyData X (𝐑)).names →
    ((plusCore X (𝐑) (𝐱)).datum (𝐟) (𝐜)).letterDim (loD (plusCore X (𝐑) (𝐱)) (𝐟) (𝐜) a) = (𝕋).alphabet.dim a.1 :=
  fun _ ha => (plusCore X (𝐑) (𝐱)).letterDim_lo ha

/-- **The coupon image of the lifts of `D⁺` reads the typed coupons.** -/
theorem plusZ_hI : (plusTypedImage X (𝐑) (𝐱)).coupon =
    routeTypedCoupon (f := 𝐟) (conj := 𝐜) (plusTypedCouponsOf X (𝐑) (𝐱)) :=
  routeCouponImage_coupon (plusTypedCouponsOf X (𝐑) (𝐱)) (tablePerm_dual D DL DR C X.fixed X.finite)
    (plusCore_rangeSection X (𝐑) (𝐱)) (plusTD_rangeSection X (𝐑) (𝐱)) (RingHom.id _) (fun _ => rfl)

/-- **The gates of the island cores of `D⁺` are the strip gates.** -/
theorem plusIslandC_gate (NT : NodeTables (plusRD X (𝐑) (𝐱)).signature) :
    ∀ a Q, (⟨_, _, (plusIslandC X B V NT).gate a Q⟩ : Σ u v, OExpr ((plusCore X (𝐑) (𝐱)).datum (𝐟) (𝐜)).signature u v) =
      ⟨_, _, stripGate (plusCore X (𝐑) (𝐱)) (𝐟) (𝐜) (routeNames_nodup X (𝐑)) (𝕋) (plusRotIdx X (𝐑) (𝐱))
        (plusRotIn X (𝐑) (𝐱)) (plusRotOut X (𝐑) (𝐱)) (routeLine X (𝐑)) (plusGateL₀ X (𝐑)) a Q⟩ :=
  fun _ _ => rfl

/-- **Lemma 14.51 (Rule 2: a wrap) at the expansion `D⁺`.** Let the disc `Δ` of the family of `D⁺` be obtained by
(C2) from a disc `Δ'` and the factor of a matched pair `(a, Q)` of a strip of an island core: its letter enters at the
left end of the front as `far a` and leaves at the right end as `dualL a`, and the gate is the cup of the letter beside
the port with the crossings of the letter with the strands of the port. Then, at the numbers of the front (a string of
numbered letters), `val_Δ(z, ω) = Ω(val_Δ'(z, ω'))` with `ω'` the image of `ω` under the matching of the letter at the
right end; `Ω`, at the labels of the gate, is injective on the space `𝓜` of the station where `x = g_{Δ'}(x')`; and the
maps `Ω` come from a finite list (`Rule2Clauses`). -/
theorem lemma_14_51_printed (NT : NodeTables (plusRD X (𝐑) (𝐱)).signature)
    (a : Fin (plusRD X (𝐑) (𝐱)).letters) (Q : List (Fin (plusRD X (𝐑) (𝐱)).letters))
    (hgood : (plusIslandC X B V NT).StripGood a Q) :
    Rule2Clauses (plusIslandC X B V NT) (plusAct X (𝐑) (𝐱)) (𝐫𝐝) (𝐡𝐫) (plusMLs X (𝐑) (𝐱)) a Q := by
  have hgate := plusIslandC_gate X B V NT
  have hne : legW (plusCore X (𝐑) (𝐱)) (𝐟) (𝐜) (𝕋) false ≠ legW (plusCore X (𝐑) (𝐱)) (𝐟) (𝐜) (𝕋) true :=
    legW_ne (routeStrands_ne X (𝐑)) (routeZ_hA X (𝐑))
  have hold := (plusIslandC X B V NT).gateLetter_old_of_good hgate (fun _ ha => ha)
  have hlines := (plusIslandC X B V NT).gateLetter_lines hgate
  have hT := plusTD_twistsLetters X (𝐑) (𝐱) (routePerm X) (fun _ => rfl) (tablePerm_dual D DL DR C X.fixed X.finite)
  have hR := plusTD_twistsReaders X (𝐑) (𝐱) (routePerm X) (𝐫𝐝) (𝐡𝐫)
  have hI := plusZ_hI X B V
  exact lemma_14_51 (plusIslandC X B V NT) hI (tablePerm_dual D DL DR C X.fixed X.finite)
    (plusTD_rangeSection X (𝐑) (𝐱)) (routeLetters X).conj_emb hgate hne (routeZ_hA X (𝐑)) (routeZ_hrail X (𝐑))
    (plusZ_data X B V) (plusZ_hcode X B V) (plusCore_rangeSection X (𝐑) (𝐱)) (plusZ_rotTable X B V)
    (plusZ_hdim X B V) (plusMLs X (𝐑) (𝐱)) (plusML_row X (𝐑) (𝐱)) hold hlines.1 hlines.2
    (plusTwist_lawsAct X (𝐑) (𝐱)) hT hR a Q hgood

/-- A property of the letters of a word with their ports is inherited by a weaker property. -/
theorem goodWord_mono {α π : Type} {nextPort : α → π → π} {p p' : α → π → Prop} (h : ∀ a Q, p a Q → p' a Q) :
    ∀ (W : List α) (Q : π), GoodWord nextPort p W Q → GoodWord nextPort p' W Q
  | [], _, _ => trivial
  | a :: W, Q, hw => ⟨h a Q hw.1, goodWord_mono h W (nextPort a Q) hw.2⟩

/-- **Every leg port of the island cores of `D⁺` is the leg port of a shore.** -/
theorem plusIslandC_hleg (NT : NodeTables (plusRD X (𝐑) (𝐱)).signature) :
    ∀ P, (plusIslandC X B V NT).leg P → ∃ sh, P = legW (plusCore X (𝐑) (𝐱)) (𝐟) (𝐜) (𝕋) sh := by
  intro P hP
  change P ∈ SymPlGH.Record.Direct.legPorts (plusCore X (𝐑) (𝐱)) (𝐟) (𝐜) (𝕋) at hP
  simp only [SymPlGH.Record.Direct.legPorts, List.mem_cons, List.not_mem_nil, or_false] at hP
  rcases hP with rfl | rfl
  · exact ⟨false, rfl⟩
  · exact ⟨true, rfl⟩

/-- **Rule 2 at a wrap of `D⁺`, with the image of the station**: the clauses of Lemma 14.51 at the matched pair
`(a, Q)`, and the image `ω'` of every station `ω` under the matching of the letter at the right end exists when that
letter is a line at every lift (Step 10: the matching is a bijection of the summands). -/
def Rule2At (NT : NodeTables (plusRD X (𝐑) (𝐱)).signature) (a : Fin (plusRD X (𝐑) (𝐱)).letters)
    (Q : List (Fin (plusRD X (𝐑) (𝐱)).letters)) : Prop :=
  Rule2Clauses (plusIslandC X B V NT) (plusAct X (𝐑) (𝐱)) (𝐫𝐝) (𝐡𝐫) (plusMLs X (𝐑) (𝐱)) a Q ∧
    ∀ (ρ : Equiv.Perm (ClassVariant D DL DR C)) (j : Fin ((𝐫𝐝) ((plusIslandC X B V NT).dualL a))),
      (∀ l, (plusML X (𝐑) (𝐱)).isLine
        ((routeLifted (plusTD X (𝐑) (𝐱)) (𝐟) (𝐜) (routePerm X)).lo l ((plusIslandC X B V NT).dualL a))) →
      ∀ c : Fin (plusML X (𝐑) (𝐱)).blocks, ∃ c₂, (plusML X (𝐑) (𝐱)).leftOf
        [wrapSlot (routeLifted (plusTD X (𝐑) (𝐱)) (𝐟) (𝐜) (routePerm X)) (𝐫𝐝) (𝐡𝐫)
          (leftLift (routeLifted (plusTD X (𝐑) (𝐱)) (𝐟) (𝐜) (routePerm X)).σ [(plusIslandC X B V NT).dualL a] ρ)
          ((plusIslandC X B V NT).dualL a) j] c = some c₂

/-- **Lemma 14.51 at every wrap of the family of `D⁺`** (the constructions (C2) of the family): every strip entry of
the island table of `D⁺` is the read gate of a word `W` of good letters at a leg port, and at every letter of `W` with
its port, Rule 2 holds with the image of the station (`Rule2At`). -/
theorem lemma_14_51_family (NT : NodeTables (plusRD X (𝐑) (𝐱)).signature) :
    ∀ (l : ℕ) (us vs : Word)
      (e' : OExpr (plusRD X (𝐑) (𝐱)).signature (us.map (plusCore X (𝐑) (𝐱)).lo) (vs.map (plusCore X (𝐑) (𝐱)).lo)),
      (plusIslandC X B V NT).stripL l = true → plusIslandTableI X B V l us vs = some e' →
      ∃ W, (∀ a ∈ W, (plusIslandC X B V NT).good a) ∧
        (plusIslandC X B V NT).stripOf l us vs = some W ∧ (plusIslandC X B V NT).leg (us.map (plusCore X (𝐑) (𝐱)).lo) ∧
        (∃ hv : W.map (plusIslandC X B V NT).far ++ (innerPort (plusIslandC X B V NT).nextPort W
            (us.map (plusCore X (𝐑) (𝐱)).lo) ++ (W.map (plusIslandC X B V NT).dualL).reverse) =
              vs.map (plusCore X (𝐑) (𝐱)).lo,
          e' = castTarget hv (readFold (plusIslandC X B V NT).far (plusIslandC X B V NT).dualL
            (plusIslandC X B V NT).nextPort (plusIslandC X B V NT).gate W (us.map (plusCore X (𝐑) (𝐱)).lo))) ∧
        GoodWord (plusIslandC X B V NT).nextPort (Rule2At X B V NT) W (us.map (plusCore X (𝐑) (𝐱)).lo) := by
  intro l us vs e' hl he
  obtain ⟨W, hW, hs, hP, hv, he'⟩ := (plusIslandC X B V NT).strip l us vs e' hl he
  refine ⟨W, hW, hs, hP, ⟨hv, he'⟩, goodWord_mono (fun a Q hg => ⟨lemma_14_51_printed X B V NT a Q hg, ?_⟩) W _
    ((plusIslandC X B V NT).goodWord_stripGood (plusIslandC_hleg X B V NT) W _ hW hP)⟩
  intro ρ j hline c
  exact leftOf_lines_total (plusML_row X (𝐑) (𝐱)) _ (fun x hx => by
    rw [List.mem_singleton] at hx
    subst hx
    exact hline _) c

end SymPlGH.Paper.Section14Record
