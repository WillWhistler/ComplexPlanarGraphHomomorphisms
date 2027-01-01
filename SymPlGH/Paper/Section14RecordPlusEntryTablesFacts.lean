module

public import SymPlGH.Paper.Section14RecordPlusEntryTablesLedger
public import SymPlGH.Paper.Section14RecordPlusEntryCouponOutputs

/-!
# The facts of the tables of the entries of the expansion

On a ledger covering the factors of the tables of the entries of `D⁺` (`plusEntryF`; Lemma 14.37, Section 14.10, 'The
table'):

* the banks of the stored lists lie in the row bank of the tables (`plusTabs_hidBank`);
* the tables hold the full rows at the lifts of the consistent nodes keeping the selected parts with line outputs
  (`plusTabs_inLinesL`), and the full rows of the consistent nodes of the typed datum keeping the selected parts on
  words of line letters (`plusTabs_inLinesT`, the hypothesis `hbankT` of the entry tuple);
* the ledger pays the coefficients of the rows of the leaves of the typed datum (`plusTabs_leafScales`), so the leaf
  handle of the typed datum represents the row of every leaf (`plusTabs_leafRep`, the hypothesis `hleafT`);
* the table of the occurrences holds the rows of its keys (`plusTabs_hrep`, the hypothesis `hrep`) and the table of the
  occurrences read at their output the rows of its keys (`plusTabs_hrepR`, the hypothesis `hrepR`);
* the nonzero scalars of the identity rows at the lifts of the empty word and of one letter are ledger values
  (`plusTabs_hidValL`, `plusTabs_hidValE`).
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

set_option quotPrecheck false
set_option hygiene false

local notation "𝐇" => Equiv.Perm (ClassVariant D DL DR C)
local notation "𝐑𝐓" => plusTDatum X R ex
local notation "𝐟" => rangeSection (routeLetters X).K
local notation "𝐜" => starRingEnd (routeLetters X).K.K
local notation "𝐓𝐋𝐔" => routeLiftedU (plusTD X R ex) (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routePerm X) (plusCore X R ex)
local notation "𝐫𝐝" => fun a => (plusRD X R ex).readerCount a
local notation "𝐡𝐫" => fun l a => plusTD_readerCount_lifted X R ex (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routePerm X) l a
local notation "𝐦𝐚𝐭" => routeMat (plusCore X R ex) (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K)
local notation "𝐚𝐜𝐭" => copySlotConj (routeSort X) (slotCount_relabel_of_full (routeSort X) (routeCodes X)
  (routeSort_full X))
/-- The twists of the typed letters of the expansion. -/
local notation "𝐡𝐓" => plusTD_twistsLetters X R ex (routePerm X) (fun _ => rfl) (tablePerm_dual D DL DR C X.fixed X.finite)
/-- The twists of the readers of the typed letters of the expansion. -/
local notation "𝐡𝐑" => plusTD_twistsReaders X R ex (routePerm X) (𝐫𝐝) (𝐡𝐫)

/-! ## The bank of the stored lists -/

/-- **The bank of the stored lists holds the full rows at the lifts of the consistent nodes keeping the selected
parts** with the output selected word of line letters at its left lift (`inLines_fullRowOfL`). -/
theorem plusBankRep_inLinesL {couponOutL : 𝐇 → Fin (plusRD X R ex).signature.coupons → (𝐑𝐓).Perms →
      TSel (𝐫𝐝) → TSel (𝐫𝐝)} :
    type_of% ((plusWL X R ex).inLines_fullRowOfL (𝐓𝐋𝐔) (𝐫𝐝) (𝐡𝐫) (mat := 𝐦𝐚𝐭) (couponOutL := couponOutL)
      (plusML_size_pos X R ex) (plusTwist_laws X R ex) 𝐡𝐓 𝐡𝐑 (plusBankRep X R ex) (plusBankRep_bank X R ex)) :=
  (plusWL X R ex).inLines_fullRowOfL (𝐓𝐋𝐔) (𝐫𝐝) (𝐡𝐫) (mat := 𝐦𝐚𝐭) (couponOutL := couponOutL)
    (plusML_size_pos X R ex) (plusTwist_laws X R ex) 𝐡𝐓 𝐡𝐑 (plusBankRep X R ex) (plusBankRep_bank X R ex)

/-- **The bank of the stored lists holds the full rows of the consistent nodes of the typed datum keeping the selected
parts on words of line letters** (`inLines_fullRowOf` at the lift `1`). -/
theorem plusBankRep_inLinesT {couponOut : Fin (𝐑𝐓).signature.coupons → (𝐑𝐓).Perms → SelWord (𝐑𝐓) → SelWord (𝐑𝐓)} :
    ∀ {u v : List (Fin (𝐑𝐓).letters)} (e : SymPlGH.Evaluation.Odd.Record.Expr (𝐑𝐓).signature u v)
      (ℓ : SymPlGH.Evaluation.Odd.Record.Expr.Labels (𝐑𝐓).Perms (𝐑𝐓).readerCount e) (h : (𝐑𝐓).Perms)
      (su sv : SelWord (𝐑𝐓)) (eu : su.letters = u) (ev : sv.letters = v) (c : Fin (plusML X R ex).blocks),
      (𝐑𝐓).ConsistentNode (plusTD_laws X R ex) e ℓ →
      KeepsSel (plusTD_laws X R ex) couponOut e → LineExpr (plusML X R ex) e →
      sv = outSel couponOut e ℓ (SelWord.move h su) →
      InLines (plusBankRep X R ex) ((plusWL X R ex).fullRowOf (plusML_size_pos X R ex) e ℓ h su sv eu ev c) := by
  have hs : ∀ g, storedList (𝐑𝐓) (plusTwist X R ex) g 1 = (𝐑𝐓).slotAction g := fun g => by
    rw [storedList, (plusTwist_laws X R ex).one, Matrix.mul_one]
  intro u₀ v₀ e₀ ℓ₀ h₀ su₀ sv₀ eu₀ ev₀ c₀
  refine (plusWL X R ex).inLines_fullRowOf (plusML_size_pos X R ex) (plusBankRep X R ex) ?_ e₀ ℓ₀ h₀ su₀ sv₀ eu₀ ev₀
    c₀
  intro u v e ℓ su sv hv eu ev h b c k sel
  rcases (plusWL X R ex).fullRow_twisted su sv hv eu ev ((𝐑𝐓).unitOf (plusTD_laws X R ex) e ℓ)
      ((𝐑𝐓).topLabel e ℓ) (fun x => (𝐑𝐓).term_twistedLeft (plusTD_laws X R ex) e ℓ x)
      ((𝐑𝐓).term_rightLin (plusTD_laws X R ex) e ℓ) h b c k sel with
    h0 | ⟨μ, j₀, x, z, hμ⟩
  · exact Or.inl h0
  · have h1 := plusBankRep_bank X R ex ((𝐑𝐓).topLabel e ℓ * h) 1 h 1 ⟨b, j₀⟩ ⟨c, k⟩ x z μ
    rw [hs, hs, ← MoritaLines.fullBankVec_eq_fullBankVecM] at h1
    rw [hμ]
    exact h1

/-! ## The facts on a covering ledger -/

variable {mG : ℕ} (Gx : Fin mG → Σ u v, OExpr (𝐑𝐓).signature u v)
  {Λ : Type} [CommGroup Λ] (val : Λ →* (routeLetters X).K.Kˣ)
  (hval : ∀ c ∈ plusEntryF X R ex Gx, ∃ g : Λ, ((val g : (routeLetters X).K.Kˣ) : (routeLetters X).K.K) = c)

/-- The chosen tables. -/
local notation "𝐓𝐛" => plusTabsAt X R ex Gx val hval

/-- **The banks of the stored lists lie in the row bank of the tables of the entries** (the hypothesis `hidBank`). -/
theorem plusTabs_hidBank (g₁ : (𝐑𝐓).Perms) (t₁ : 𝐇) (g₂ : (𝐑𝐓).Perms) (t₂ : 𝐇)
    (x₀ z₀ x z : (plusML X R ex).UnitIdx) (μ : (routeLetters X).K.K) :
    InRowBank (𝐓𝐛).rep (μ • (plusML X R ex).fullBankVecM (storedList (𝐑𝐓) (plusTwist X R ex) g₁ t₁)
      (storedList (𝐑𝐓) (plusTwist X R ex) g₂ t₂) x₀ z₀ x z) :=
  (plusTabsAt_spec X R ex Gx val hval).2.2.2.1 _ (plusBankRep_bank X R ex g₁ t₁ g₂ t₂ x₀ z₀ x z μ)

/-- **The tables of the entries hold the full rows at the lifts of the consistent nodes keeping the selected parts**
with the output selected word of line letters at its left lift. -/
theorem plusTabs_inLinesL {couponOutL : 𝐇 → Fin (plusRD X R ex).signature.coupons → (𝐑𝐓).Perms →
      TSel (𝐫𝐝) → TSel (𝐫𝐝)} :
    ∀ (ρ : 𝐇) {u v : List (Fin (plusRD X R ex).letters)}
      (e : SymPlGH.Evaluation.Odd.Record.Expr (plusRD X R ex).signature u v)
      (ℓ : SymPlGH.Evaluation.Odd.Record.Expr.Labels (𝐑𝐓).Perms (𝐫𝐝) e) (h : (𝐑𝐓).Perms) (s : 𝐇)
      (tu tv : TSel (𝐫𝐝)) (eu : tu.letters = u) (ev : tv.letters = v) (c : Fin (plusML X R ex).blocks),
      (𝐑𝐓).LiftConsistentNode (plusTD_laws X R ex) (𝐓𝐋𝐔).dim (𝐓𝐋𝐔).σ ((𝐓𝐋𝐔).passage (plusTD_laws X R ex)) (𝐦𝐚𝐭)
        (plusTwist X R ex) 𝐚𝐜𝐭 (𝐫𝐝) ρ e ℓ →
      (𝐓𝐋𝐔).KeepsSelL (𝐫𝐝) (𝐡𝐫) couponOutL (plusTD_laws X R ex) (𝐦𝐚𝐭) (plusTwist X R ex) 𝐚𝐜𝐭 e →
      (∀ x ∈ (𝐓𝐋𝐔).selWord (𝐫𝐝) (𝐡𝐫) tv (leftLift (𝐓𝐋𝐔).σ v ρ), (plusML X R ex).isLine x.1) →
      tv = (𝐓𝐋𝐔).outSelL (𝐫𝐝) (𝐡𝐫) couponOutL ρ e ℓ ((𝐓𝐋𝐔).moveSel (𝐫𝐝) (𝐡𝐫) h (leftLift (𝐓𝐋𝐔).σ u ρ) tu) →
      InLines (𝐓𝐛).rep ((plusWL X R ex).fullRowOfL (𝐓𝐋𝐔) (𝐫𝐝) (𝐡𝐫) (𝐦𝐚𝐭) (plusTwist X R ex)
        (plusML_size_pos X R ex) ρ e ℓ h s tu tv eu ev c) := by
  intro ρ u v e ℓ h s tu tv eu ev c hc hk hl htv
  exact (plusTabsAt_spec X R ex Gx val hval).2.2.2.1 _ (plusBankRep_inLinesL X R ex ρ e ℓ h s tu tv eu ev c hc hk hl htv)

/-- **The tables of the entries hold the full rows of the consistent nodes of the typed datum keeping the selected
parts on words of line letters** (the hypothesis `hbankT` of the entry tuple). -/
theorem plusTabs_inLinesT {couponOut : Fin (𝐑𝐓).signature.coupons → (𝐑𝐓).Perms → SelWord (𝐑𝐓) → SelWord (𝐑𝐓)} :
    ∀ {u v : List (Fin (𝐑𝐓).letters)} (e : SymPlGH.Evaluation.Odd.Record.Expr (𝐑𝐓).signature u v)
      (ℓ : SymPlGH.Evaluation.Odd.Record.Expr.Labels (𝐑𝐓).Perms (𝐑𝐓).readerCount e) (h : (𝐑𝐓).Perms)
      (su sv : SelWord (𝐑𝐓)) (eu : su.letters = u) (ev : sv.letters = v) (c : Fin (plusML X R ex).blocks),
      (𝐑𝐓).ConsistentNode (plusTD_laws X R ex) e ℓ →
      KeepsSel (plusTD_laws X R ex) couponOut e → LineExpr (plusML X R ex) e →
      sv = outSel couponOut e ℓ (SelWord.move h su) →
      InLines (𝐓𝐛).rep ((plusWL X R ex).fullRowOf (plusML_size_pos X R ex) e ℓ h su sv eu ev c) := by
  intro u v e ℓ h su sv eu ev c hc hk hl hsv
  exact (plusTabsAt_spec X R ex Gx val hval).2.2.2.1 _ (plusBankRep_inLinesT X R ex e ℓ h su sv eu ev c hc hk hl hsv)

/-- **The ledger pays the coefficients of the rows of the leaves of the typed datum** against the representatives of
the tables of the entries: those rows are rows paid by the ledger (`plusRowsAt`). -/
theorem plusTabs_leafScales :
    ∀ c ∈ routeLeafTDScales (plusWL X R ex) (plusML_size_pos X R ex) (𝐓𝐛).rep,
      ∃ g : Λ, ((val g : (routeLetters X).K.Kˣ) : (routeLetters X).K.K) = c := by
  intro c hc
  obtain ⟨hc0, x, hx, r, e⟩ := routeLeafTDScales_subset (plusWL X R ex) (plusML_size_pos X R ex) _ hc
  exact (plusTabsAt_spec X R ex Gx val hval).2.2.1 c ⟨hc0, x, Or.inl hx, r, e⟩

/-- **The leaf handle of the typed datum represents the row of every leaf on the tables of the entries** (the
hypothesis `hleafT` of the entry tuple; `routeLeafTD_rep`), for coupon outputs keeping the selected parts at the
carrying coupons with line outputs. -/
theorem plusTabs_leafRep
    {couponOut : Fin (𝐑𝐓).signature.coupons → (𝐑𝐓).Perms → SelWord (𝐑𝐓) → SelWord (𝐑𝐓)}
    {carries : Fin (𝐑𝐓).signature.coupons → Bool}
    (couponLetters : ∀ k g (su : SelWord (𝐑𝐓)), su.letters = (𝐑𝐓).signature.input k →
      (couponOut k g su).letters = (𝐑𝐓).signature.output k)
    (couponSel : CouponSelL (plusTD_laws X R ex) couponOut carries (plusML X R ex).isLine) :
    ∀ {u v : List (Fin (𝐑𝐓).letters)} (e : SymPlGH.Evaluation.Odd.Record.Expr (𝐑𝐓).signature u v)
      (ℓ : SymPlGH.Evaluation.Odd.Record.Expr.Labels (𝐑𝐓).Perms (𝐑𝐓).readerCount e) (h : (𝐑𝐓).Perms)
      (su sv : SelWord (𝐑𝐓)) (eu : su.letters = u) (ev : sv.letters = v) (c : Fin (plusML X R ex).blocks),
      e.IsLeaf carries → (𝐑𝐓).ConsistentNode (plusTD_laws X R ex) e ℓ → LineExpr (plusML X R ex) e →
      sv = outSel couponOut e ℓ (SelWord.move h su) →
      (𝐓𝐛).Represents (routeLeafTD (𝐓𝐛) (plusWL X R ex) couponOut e ℓ h su c)
        ((plusWL X R ex).fullRowOf (plusML_size_pos X R ex) e ℓ h su sv eu ev c) :=
  routeLeafTD_rep (𝐓𝐛) (plusWL X R ex) couponOut couponLetters couponSel
    (plusTabs_inLinesT X R ex Gx val hval) (plusTabs_leafScales X R ex Gx val hval)

/-- **No coupon carries positions**: the law of the carrying coupons holds vacuously. -/
theorem plusCouponSel_none
    {couponOut : Fin (𝐑𝐓).signature.coupons → (𝐑𝐓).Perms → SelWord (𝐑𝐓) → SelWord (𝐑𝐓)} :
    CouponSelL (plusTD_laws X R ex) couponOut (fun _ => false) (plusML X R ex).isLine :=
  fun _ hk => absurd hk Bool.false_ne_true

/-- **The ledger pays the coefficients of the rows of the occurrences read at their output** against the
representatives of the tables of the entries. -/
theorem plusTabs_occReadScales :
    ∀ c ∈ occReadScales (S := (plusRD X R ex).signature) (H := 𝐇) (readers := 𝐫𝐝) (plusRowL X R ex) (𝐓𝐛).rep,
      ∃ g : Λ, ((val g : (routeLetters X).K.Kˣ) : (routeLetters X).K.K) = c :=
  fun c hc => (plusTabsAt_spec X R ex Gx val hval).2.2.1 c
    ⟨hc.1, hc.2.choose, Or.inr (Or.inr hc.2.choose_spec.1), hc.2.choose_spec.2⟩

/-- **The ledger pays the coefficients of the rows of the coupons** against the representatives of the tables of the
entries. -/
theorem plusTabs_couponScales :
    ∀ c ∈ couponScales (plusRowL X R ex) (𝐓𝐛).rep,
      ∃ g : Λ, ((val g : (routeLetters X).K.Kˣ) : (routeLetters X).K.K) = c :=
  (plusTabsAt_spec X R ex Gx val hval).1

/-- **The table of the occurrences holds the rows of its keys** on the tables of the entries (the hypothesis `hrep` of
the entry tuple; `route_occ_rep`). -/
theorem plusTabs_hrep :
    type_of% (route_occ_rep (Tb := 𝐓𝐛) (mat := 𝐦𝐚𝐭) (hsize := plusML_size_pos X R ex) (𝐓𝐋𝐔) (𝐫𝐝) (𝐡𝐫)
      (plusCouponOutLS X R ex) (plusWL X R ex) (plusTwist X R ex) 𝐚𝐜𝐭 (plusTwist_laws X R ex) 𝐡𝐓 𝐡𝐑
      (plusTabs_hidBank X R ex Gx val hval) (plusTabs_couponScales X R ex Gx val hval)) :=
  route_occ_rep (Tb := 𝐓𝐛) (mat := 𝐦𝐚𝐭) (hsize := plusML_size_pos X R ex) (𝐓𝐋𝐔) (𝐫𝐝) (𝐡𝐫)
    (plusCouponOutLS X R ex) (plusWL X R ex) (plusTwist X R ex) 𝐚𝐜𝐭 (plusTwist_laws X R ex) 𝐡𝐓 𝐡𝐑
    (plusTabs_hidBank X R ex Gx val hval) (plusTabs_couponScales X R ex Gx val hval)

/-- **The table of the occurrences read at their output holds the rows of its keys** on the tables of the entries (the
hypothesis `hrepR` of the entry tuple; `route_occ_read_rep`). -/
theorem plusTabs_hrepR :
    type_of% (route_occ_read_rep (Tb := 𝐓𝐛) (mat := 𝐦𝐚𝐭) (hsize := plusML_size_pos X R ex) (𝐓𝐋𝐔) (𝐫𝐝) (𝐡𝐫)
      (plusCouponOutLS X R ex) (plusWL X R ex) (plusTwist X R ex) 𝐚𝐜𝐭 (plusTwist_laws X R ex) 𝐡𝐓 𝐡𝐑
      (plusCouponOutLS_letters X R ex) (plusTabs_hidBank X R ex Gx val hval)
      (plusTabs_occReadScales X R ex Gx val hval)) :=
  route_occ_read_rep (Tb := 𝐓𝐛) (mat := 𝐦𝐚𝐭) (hsize := plusML_size_pos X R ex) (𝐓𝐋𝐔) (𝐫𝐝) (𝐡𝐫)
    (plusCouponOutLS X R ex) (plusWL X R ex) (plusTwist X R ex) 𝐚𝐜𝐭 (plusTwist_laws X R ex) 𝐡𝐓 𝐡𝐑
    (plusCouponOutLS_letters X R ex) (plusTabs_hidBank X R ex Gx val hval) (plusTabs_occReadScales X R ex Gx val hval)

/-- **The nonzero scalars of the identity rows at the lifts of one letter are ledger values** (the hypothesis
`hidValL`). -/
theorem plusTabs_hidValL (l : 𝐇) (h : (𝐑𝐓).Perms) (s : 𝐇) (x : Σ a : Fin (plusRD X R ex).letters, Fin ((𝐫𝐝) a))
    (c₁ : Fin (plusML X R ex).blocks) (c : (routeLetters X).K.K) (r : Fin (𝐓𝐛).n) (hc : c ≠ 0)
    (he : (plusWL X R ex).idRowL (𝐓𝐋𝐔) (𝐫𝐝) (𝐡𝐫) (plusRD X R ex).signature (𝐦𝐚𝐭) (plusTwist X R ex)
      (plusML_size_pos X R ex) l h s [x] c₁ = c • (𝐓𝐛).rep r) :
    ∃ g : Λ, ((val g : (routeLetters X).K.Kˣ) : (routeLetters X).K.K) = c :=
  (plusTabsAt_spec X R ex Gx val hval).2.2.1 c ⟨hc, _, Or.inr (Or.inl (Or.inr ⟨(l, h, s, x, c₁), rfl⟩)), r, he⟩

/-- **The nonzero scalars of the identity rows at the lifts of the empty word are ledger values** (the hypothesis
`hidValE`). -/
theorem plusTabs_hidValE (l : 𝐇) (h : (𝐑𝐓).Perms) (s : 𝐇) (c₁ : Fin (plusML X R ex).blocks)
    (c : (routeLetters X).K.K) (r : Fin (𝐓𝐛).n) (hc : c ≠ 0)
    (he : (plusWL X R ex).idRowL (𝐓𝐋𝐔) (𝐫𝐝) (𝐡𝐫) (plusRD X R ex).signature (𝐦𝐚𝐭) (plusTwist X R ex)
      (plusML_size_pos X R ex) l h s [] c₁ = c • (𝐓𝐛).rep r) :
    ∃ g : Λ, ((val g : (routeLetters X).K.Kˣ) : (routeLetters X).K.K) = c :=
  (plusTabsAt_spec X R ex Gx val hval).2.2.1 c ⟨hc, _, Or.inr (Or.inl (Or.inl ⟨(l, h, s, c₁), rfl⟩)), r, he⟩

end SymPlGH.Paper.Section14Record
