module

public import SymPlGH.Paper.Section14RecordPlusEntryEvalHtrans
public import SymPlGH.Paper.Section14RecordPlusEntryEvalCross

/-!
# The strand states of the transports of `D⁺` (Section 14.10, Lemma 14.37)

A crossing of the colour of a side from the right with a word, `Y A → A Y`, is the transport of the strand `A`
through `Y`: the letter transports fix the strands (`routeTr_strand`), and the crossing of the colour with one letter
`y A → A y` is the coupon of the transport of `A` through `y`. So the transports of `D⁺` are read off one indexed
family of coupons (`plusTIdxS`): the crossings of the forward colours from the right at the strands, the transports of
the route at every other name. Its currents are the bank letters and the two strands (`plusCurS`), with permutation
one, closed under the letter transports; on them the letter transports at the states (`plusStateTpS`) have their
words, and are natural at the typed letters of old letters (`plusStateTpS_natural`).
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
set_option hygiene false in
local notation "𝐟" => rangeSection (routeLetters X).K
set_option hygiene false in
local notation "𝐜" => starRingEnd (routeLetters X).K.K

/-- **A letter transport is its coupon**, across the equalities of its words. -/
theorem heq_transportLeaf_coupon {n : ℕ} {S : CouponSignature n} (lo : Letter → Fin n) (cl : ℕ → Fin n)
    (tr : Letter → ℕ → ℕ) (tp : Letter → ℕ → Fin S.coupons) (tin : ∀ x M, S.input (tp x M) = [lo x, cl M])
    (tout : ∀ x M, S.output (tp x M) = [cl (tr x M), lo x]) (x : Letter) (M : ℕ) :
    HEq (transportLeaf lo cl tr tp tin tout x M) (SymPlGH.Evaluation.Odd.Record.Expr.coupon (S := S) (tp x M)) := by
  rw [transportLeaf_eq]
  exact (heq_castTarget _ _).trans (heq_castSource _ _)

/-- The name of the strand of a side. -/
abbrev plusStrandName (s : Bool) : ℕ := (routeTable X R).L.strand s

/-- **The letter transports fix the strands**: a strand is no bank current. -/
theorem routeTr_strand (x : Letter) (s : Bool) :
    routeTr (routeKeyData X R) x (plusStrandName X R s) = plusStrandName X R s := by
  unfold routeTr
  rw [canonName_of_mem (routeStrand_names X R s).1]
  show (routeLetters X).letterTr _ _ = _
  refine (routeLetters X).letterTr_of_not_mem _ _ ?_ ?_
  · rintro ⟨M, hM⟩
    exact (routeStrand_names X R s).2 (hM ▸ (routeLetters X).bankKey_mem false M)
  · rintro ⟨M, hM⟩
    exact (routeStrand_names X R s).2 (hM ▸ (routeLetters X).bankKey_mem true M)

/-- **The currents of the transports of `D⁺`**: the bank letters and the two strands. -/
def plusCurS (m : ℕ) : Prop := RouteCurTD X m ∨ m = plusStrandName X R false ∨ m = plusStrandName X R true

theorem plusCurS_strand (s : Bool) : plusCurS X R (plusStrandName X R s) := by
  cases s
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr rfl)

theorem plusCurS_m₀ : plusCurS X R (routeM₀ X) := Or.inl (routeM₀_mem X)

/-- A current of `D⁺` is a bank letter or a strand. -/
theorem plusCurS_cases {m : ℕ} (hm : plusCurS X R m) : RouteCurTD X m ∨ ∃ s, m = plusStrandName X R s := by
  rcases hm with h | h | h
  · exact Or.inl h
  · exact Or.inr ⟨false, h⟩
  · exact Or.inr ⟨true, h⟩

/-- **The currents of `D⁺` have permutation one.** -/
theorem plusCurS_perm (m : ℕ) (hm : plusCurS X R m) : 𝐬 (canonLetter 𝐍 (m, false)) = 1 := by
  rcases plusCurS_cases X R hm with h | ⟨s, rfl⟩
  · exact routeCur_perm X R m h
  · rw [canonLetter_of_mem X R (routeStrand_names X R s).1]
    exact tablePerm_colourAt X R s false

/-- **The letter transports keep the currents of `D⁺`.** -/
theorem plusCurS_tr (x : Letter) (m : ℕ) (hm : plusCurS X R m) : plusCurS X R (routeTr (routeKeyData X R) x m) := by
  rcases plusCurS_cases X R hm with h | ⟨s, rfl⟩
  · exact Or.inl (routeCur_tr X R x m h)
  · rw [routeTr_strand]
    exact plusCurS_strand X R s

/-- The currents of `D⁺` are their own canonical names. -/
theorem plusCurS_canon (m : ℕ) (hm : plusCurS X R m) : canonName 𝐍 m = m := by
  rcases plusCurS_cases X R hm with h | ⟨s, rfl⟩
  · exact routeCur_canon X R m h
  · exact canonName_of_mem (routeStrand_names X R s).1

/-! ## The family of the transports -/

/-- **The crossing of the forward colour of a side from the right with the canonical letter of a letter.** -/
def plusCrossIdx (s : Bool) (x : Letter) : Fin (plusCore X R ex).coupons :=
  plusKeyIdx X R ex (.cross s false true false (canonLetter 𝐍 x))
    (cross_mem_plusKeys _ _ _ s false true false (canonName_mem (routeNames_pos X R) x.1))

theorem plusCrossIdx_canon (s : Bool) (x : Letter) :
    plusCrossIdx X R ex s (canonLetter 𝐍 x) = plusCrossIdx X R ex s x := by
  have h := canonLetter_idem (routeNames_pos X R) x
  unfold plusCrossIdx
  congr 2

theorem plusCrossIdx_words (s : Bool) (x : Letter) :
    (plusCore X R ex).couponWords (plusCrossIdx X R ex s x) =
      ([canonLetter 𝐍 x, (canonName 𝐍 (plusStrandName X R s), false)],
        [(routeTr (routeKeyData X R) x (plusStrandName X R s), false), canonLetter 𝐍 x]) := by
  rw [plusCrossIdx, plusKeyIdx_words, canonName_of_mem (routeStrand_names X R s).1, routeTr_strand]
  rfl

open Classical in
/-- **The transports of `D⁺`**: at a strand the crossing of its forward colour from the right, at every other name the
transport of the route. -/
def plusTIdxS (x : Letter) (m : ℕ) : Fin (plusCore X R ex).coupons :=
  if m = plusStrandName X R false then plusCrossIdx X R ex false x
  else if m = plusStrandName X R true then plusCrossIdx X R ex true x
  else plusTIdx X R ex x m

theorem plusTIdxS_words (x : Letter) (m : ℕ) :
    (plusCore X R ex).couponWords (plusTIdxS X R ex x m) =
      ([canonLetter 𝐍 x, (canonName 𝐍 m, false)], [(routeTr (routeKeyData X R) x m, false), canonLetter 𝐍 x]) := by
  unfold plusTIdxS
  split_ifs with h h'
  · subst h
    exact plusCrossIdx_words X R ex false x
  · subst h'
    exact plusCrossIdx_words X R ex true x
  · exact plusTIdx_words X R ex x m

theorem plusTIdxS_canon (x : Letter) (m : ℕ) : plusTIdxS X R ex (canonLetter 𝐍 x) m = plusTIdxS X R ex x m := by
  simp only [plusTIdxS, plusCrossIdx_canon, plusTIdx_canon]

theorem plusTIdxS_strand (x : Letter) (s : Bool) :
    plusTIdxS X R ex x (plusStrandName X R s) = plusCrossIdx X R ex s x := by
  have hne := routeStrands_ne X R
  unfold plusTIdxS
  cases s
  · rw [if_pos rfl]
  · rw [if_neg, if_pos rfl]
    intro h
    exact hne (by simpa [PhysicalLabels.strand] using h.symm)

theorem plusTIdxS_cur (x : Letter) (m : ℕ) (hm : RouteCurTD X m) : plusTIdxS X R ex x m = plusTIdx X R ex x m := by
  have hn : ∀ s, m ≠ plusStrandName X R s := fun s e =>
    (routeStrand_names X R s).2 (by have e2 : m = (routeTable X R).L.strand s := e; rw [← e2]; exact routeBankLetter_old X R hm)
  unfold plusTIdxS
  rw [if_neg (hn false), if_neg (hn true)]

/-! ## The letter transports at the states -/

/-- **The letter transport at a state of a typed letter of `D⁺`**, at the currents of `D⁺`. -/
abbrev plusStateTpS : Letter → ℕ → Fin (plusTDatum X R ex).signature.coupons :=
  stateTpTI (plusTD X R ex) (plusTIdxS X R ex) 𝐬 (plusTypedCouponsOf X R ex) 𝐟 𝐜 (cur := plusCurS X R)
    (m₀ := routeM₀ X)

theorem plusStateTpS_input (y : Letter) (N : ℕ) :
    (plusTDatum X R ex).signature.input (plusStateTpS X R ex y N) =
      [stateLoT (plusTD X R ex) 𝐬 N y, stateCl (plusTD X R ex) 𝐬 (plusCurS X R) (routeM₀ X) N] :=
  stateTpTI_input (plusTD X R ex) (plusTIdxS X R ex) (plusTIdxS_words X R ex) 𝐬 (plusTypedCouponsOf X R ex) 𝐟 𝐜
    (plusCurS_perm X R) (plusCurS_m₀ X R) y N

theorem plusStateTpS_output (y : Letter) (N : ℕ) :
    (plusTDatum X R ex).signature.output (plusStateTpS X R ex y N) =
      [stateCl (plusTD X R ex) 𝐬 (plusCurS X R) (routeM₀ X) (stateTrT (routeKeyData X R) 𝐬 (plusCurS X R) (routeM₀ X)
        y N), stateLoT (plusTD X R ex) 𝐬 N y] :=
  stateTpTI_output (plusTD X R ex) (plusTIdxS X R ex) (plusTIdxS_words X R ex) 𝐬 (plusTypedCouponsOf X R ex) 𝐟 𝐜
    (plusCurS_perm X R) (plusCurS_tr X R) (plusCurS_m₀ X R) y N

/-- **The typed transports of `D⁺` at the states are natural for every code**: a transport of the route at a bank
current, a crossing from the right at a strand. -/
theorem plusTD_codeNatural_stateS (x : Letter) (hx : x.1 ∈ (routeTable X R).oldLetters) (M : ℕ)
    (hM : plusCurS X R M) (ρ : Equiv.Perm (ClassVariant D DL DR C)) :
    (plusTD X R ex).CodeNatural ((plusTypedCouponsOf X R ex).num (.inl (plusTIdxS X R ex x M, ρ))) := by
  rcases plusCurS_cases X R hM with h | ⟨s, rfl⟩
  · rw [plusTIdxS_cur X R ex x M h]
    exact plusTD_codeNatural_transport X R ex x hx M h ρ
  · rw [plusTIdxS_strand]
    have hc : canonLetter 𝐍 x = x := canonLetter_of_mem X R (routeNames_old X R _ hx)
    have key : ∀ (y : Letter) (h : PlusKey.cross s false true false y ∈ plusKeysAt X R ex), y = x →
        (plusTD X R ex).CodeNatural ((plusTypedCouponsOf X R ex).num
          (.inl (plusKeyIdx X R ex (.cross s false true false y) h, ρ))) := by
      intro y h e
      subst e
      exact plusTD_codeNatural_cross X R ex s false true y hx h ρ
    exact key _ _ hc

/-- **The letter transports at the states of typed letters of old letters are natural**, at the currents of
`D⁺`. -/
theorem plusStateTpS_natural :
    ∀ y, (∃ x : Letter, x.1 ∈ (routeTable X R).oldLetters ∧ untypeL y = canonLetter 𝐍 x) → ∀ N,
      (plusTDatum X R ex).NaturalCoupon (plusTD_laws X R ex) (plusStateTpS X R ex y N) :=
  natural_stateTpTI (plusTD X R ex) (plusTIdxS X R ex) 𝐬 (plusTypedCouponsOf X R ex) 𝐟 𝐜 (plusTIdxS_canon X R ex)
    (Q := fun x => x.1 ∈ (routeTable X R).oldLetters) fun x hx M =>
      (plusTD X R ex).naturalCoupon_tableCoupon (plusTD_rangeSection X R ex) (plusTD_laws X R ex) _
        (plusTD_codeNatural_stateS X R ex x hx _ (cur_stateCur (plusCurS_m₀ X R) M) _)

end SymPlGH.Paper.Section14Record
