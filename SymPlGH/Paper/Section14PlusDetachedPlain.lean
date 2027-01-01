module

public import SymPlGH.Paper.Section14PlusRotDenRegroupLaws
public import SymPlGH.Paper.Section14PlusTextDiscClose
public import SymPlGH.Paper.Section14PlusDetachedExpand
public import SymPlGH.Paper.Section14RecordPlusEntryIslandKitPlain
public import SymPlGH.Paper.Section14RecordPlusEntryIslandKitLeafValues
public import SymPlGH.Paper.Section14RecordPlusEntryEvalTrans
public import SymPlGH.Even.Direct.Route.RouteHLeaf
public import SymPlGH.Even.Direct.Route.RouteTableUntwisted
public import SymPlGH.Even.Direct.Route.RouteDatumFacts
public import SymPlGH.Even.Direct.Route.RouteCurrentFolds

/-!
# The free parts of the expansion act trivially on the register (proof of Lemma 14.36, with Lemmas 14.23 and 14.24)

With no prescribed code the summed term at the unit of a plain expression is `I ⊗ d`, `d` its value
(`PTData.den_noCodes_of_plainAt`), and `I ⊗ d` commutes with the left action of `R`. An expansion of a compressed
expression without occurrences has as coupons only coupons of the entries of the table and of the cups and caps of
words (`allCoupons_expand_of_occFree`). At the expansion `D⁺` these coupons are plain with their permutations
(Lemmas 14.23 and 14.24): the genuine cups and caps of the letters by the mate law, the crossings of the colours with
old letters, and the transports of the bank currents through old letters, whose currents do not move the lifts. So
every expansion of a compressed expression without occurrences over any program acts trivially on the register at
every lift (`plus_den_noCodes_of_occFree`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle
open scoped Kronecker

attribute [local instance] PTData.grp

/-! ## Plain expressions with no prescribed code -/

section Generic

variable {n : ℕ} {S : CouponSignature n} {d : ℕ} (Dt : PTData S d)

/-- **A plain expression with no prescribed code acts trivially on the register** at every lift: its summed term at
the unit is the identity of `R` beside its value. -/
theorem PTData.den_noCodes_of_plainAt {u v : List (Fin n)} {e : Expr S u v}
    (h : PlainAt Dt.dim Dt.σ Dt.P Dt.mat e) (ρ : Dt.H) :
    Dt.den ρ e (fun _ => none) = (1 : Matrix Dt.R.Reg Dt.R.Reg Dt.L.K) ⊗ₖ Expr.value Dt.dim Dt.mat e := by
  have h0 := Dt.den_free ρ e
  rw [conjugate_of_plain (h ρ)] at h0
  exact h0

/-- **The identity of `R` beside a map is twisted by the identity.** -/
theorem twistedBy_one_kron {V Y : Type} [Fintype V] [DecidableEq V] [Fintype Y] [DecidableEq Y]
    (M : Matrix V Y Dt.L.K) : Dt.R.TwistedBy Dt.laws 1 ((1 : Matrix Dt.R.Reg Dt.R.Reg Dt.L.K) ⊗ₖ M) := by
  intro x
  rw [Matrix.one_mulVec, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one,
    Matrix.one_mul, Matrix.mul_one]

end Generic

/-! ## The coupons of expansions without occurrences -/

section Coupons

variable {n : ℕ} {S : CouponSignature n} (p : Fin S.coupons → Prop)

/-- Every coupon of an expression has a property when every coupon of an equal expression has it. -/
theorem allCoupons_of_sigma {u v u' v' : List (Fin n)} {e : Expr S u v} {e' : Expr S u' v'}
    (h : (⟨u, v, e⟩ : Σ a b, Expr S a b) = ⟨u', v', e'⟩) (he : Expr.AllCoupons p e) : Expr.AllCoupons p e' := by
  cases h
  exact he

/-- **The coupons of an expression forced by a law up to read layers satisfy the law.** -/
theorem allCoupons_of_forcedBy : ∀ {u v : List (Fin n)} (e : OExpr S u v), ForcedBy p e → Expr.AllCoupons p e
  | _, _, .coupon _, h => h
  | _, _, .id _, _ => trivial
  | _, _, .read _, _ => trivial
  | _, _, .comp f g, h => ⟨allCoupons_of_forcedBy f h.1, allCoupons_of_forcedBy g h.2⟩
  | _, _, .tensor f g, h => ⟨allCoupons_of_forcedBy f h.1, allCoupons_of_forcedBy g h.2⟩

/-- A read layer has no coupon. -/
theorem allCoupons_of_isReadLayer : ∀ {u v : List (Fin n)} (e : OExpr S u v), Expr.IsReadLayer e →
    Expr.AllCoupons p e
  | _, _, .coupon _, h => h.elim
  | _, _, .id _, _ => trivial
  | _, _, .read _, _ => trivial
  | _, _, .comp _ _, h => h.elim
  | _, _, .tensor f g, h => ⟨allCoupons_of_isReadLayer f h.1, allCoupons_of_isReadLayer g h.2⟩

/-- **The coupons of an expression forced by a law up to read layers satisfy the law.** -/
theorem allCoupons_of_forcedRBy : ∀ {u v : List (Fin n)} (e : OExpr S u v), ForcedRBy p e → Expr.AllCoupons p e
  | _, _, .coupon _, h => h
  | _, _, .id _, _ => trivial
  | _, _, .read _, _ => trivial
  | _, _, .comp f g, h => by
      rcases h with ⟨hf, hg⟩ | ⟨hf, hg⟩ | ⟨hf, hg⟩
      · exact ⟨allCoupons_of_forcedRBy f hf, allCoupons_of_forcedRBy g hg⟩
      · exact ⟨allCoupons_of_forcedBy p f hf, allCoupons_of_isReadLayer p g hg⟩
      · exact ⟨allCoupons_of_isReadLayer p f hf, allCoupons_of_forcedBy p g hg⟩
  | _, _, .tensor f g, h => ⟨allCoupons_of_forcedRBy f h.1, allCoupons_of_forcedRBy g h.2⟩

variable (lo : Letter → Fin n)

/-- The coupons of the genuine cup of a word are those of the cups of its letters. -/
theorem allCoupons_wordCup (letterCup : ∀ a : Letter, OExpr S [] [lo a, lo (dualLetter a)])
    (h : ∀ a, Expr.AllCoupons p (letterCup a)) : ∀ w : Word, Expr.AllCoupons p (wordCup lo letterCup w)
  | [] => trivial
  | a :: w => (allCoupons_castTarget p _ _).mpr ⟨h a, ⟨trivial, allCoupons_wordCup letterCup h w⟩, trivial⟩

/-- The coupons of the genuine cap of a word are those of the caps of its letters. -/
theorem allCoupons_wordCap (letterCap : ∀ a : Letter, OExpr S [lo (dualLetter a), lo a] [])
    (h : ∀ a, Expr.AllCoupons p (letterCap a)) : ∀ w : Word, Expr.AllCoupons p (wordCap lo letterCap w)
  | [] => trivial
  | a :: w => (allCoupons_castSource p _ _).mpr
      ⟨⟨⟨trivial, h a⟩, trivial⟩, (allCoupons_castSource p _ _).mpr (allCoupons_wordCap letterCap h w)⟩

/-- The coupons of the genuine cup of a letter: the cup coupon of its datum letter. -/
theorem allCoupons_letterCupOf_gen {L : PlanarCounting.Statement.ExactFieldPresentation} {R : RecordDatum L}
    (p : Fin R.signature.coupons → Prop) (lo : Letter → Fin R.letters) (hdual : ∀ a, lo (dualLetter a) = R.dual (lo a))
    (a : Letter) (h : p (datumCup R (lo a))) : Expr.AllCoupons p (letterCupOf lo hdual a) :=
  (allCoupons_castTarget _ _ _).mpr ((allCoupons_castSource _ _ _).mpr h)

variable {X : CompressedExpansion S} {ws : WordProgram}

/-- **The coupons of an expansion of a compressed expression without occurrences** are coupons of the entries of the
table and of the cups and caps of words. -/
theorem allCoupons_expand_of_occFree (hT : ∀ l u v e, X.table l u v = some e → Expr.AllCoupons p e)
    (hU : ∀ w e, X.cup w = some e → Expr.AllCoupons p e) (hA : ∀ w e, X.cap w = some e → Expr.AllCoupons p e) :
    ∀ (c : CExpr S), OccFree c = true → ∀ {u v : List (Fin n)} {e : Expr S u v} {ps : List ℕ},
      CExpr.expandVars X ws c = some (⟨u, v, e⟩, ps) → Expr.AllCoupons p e
  | .occ _, h, _, _, _, _, _ => by simp [OccFree] at h
  | .read a, _, _, _, _, _, he => by
      simp only [CExpr.expandVars, Option.some.injEq, Prod.mk.injEq] at he
      exact allCoupons_of_sigma p he.1 trivial
  | .table l s t, _, _, _, _, _, he => by
      obtain ⟨e₀, h₀, he₀⟩ := Option.map_eq_some_iff.mp he
      exact allCoupons_of_sigma p (congrArg Prod.fst he₀) (hT _ _ _ _ h₀)
  | .identity w, _, _, _, _, _, he => by
      simp only [CExpr.expandVars, Option.some.injEq, Prod.mk.injEq] at he
      exact allCoupons_of_sigma p he.1 trivial
  | .cup w, _, _, _, _, _, he => by
      obtain ⟨e₀, h₀, he₀⟩ := Option.map_eq_some_iff.mp he
      exact allCoupons_of_sigma p (congrArg Prod.fst he₀) (hU _ _ h₀)
  | .cap w, _, _, _, _, _, he => by
      obtain ⟨e₀, h₀, he₀⟩ := Option.map_eq_some_iff.mp he
      exact allCoupons_of_sigma p (congrArg Prod.fst he₀) (hA _ _ h₀)
  | .select ls, _, _, _, _, _, he => by
      simp only [CExpr.expandVars, Option.some.injEq, Prod.mk.injEq] at he
      exact allCoupons_of_sigma p he.1 (allCoupons_readsOn p ls)
  | .comp f g, h, _, _, _, _, he => by
      obtain ⟨v, ef, eg, pf, pg, hf, hg, rfl, -⟩ := cexpand_comp_inv he
      simp only [OccFree, Bool.and_eq_true] at h
      exact ⟨allCoupons_expand_of_occFree hT hU hA f h.1 hf, allCoupons_expand_of_occFree hT hU hA g h.2 hg⟩
  | .tensor f g, h, _, _, _, _, he => by
      obtain ⟨u₁, v₁, u₂, v₂, ef, eg, pf, pg, rfl, rfl, hf, hg, hE, -⟩ := cexpand_tensor_inv he
      cases hE
      simp only [OccFree, Bool.and_eq_true] at h
      exact ⟨allCoupons_expand_of_occFree hT hU hA f h.1 hf, allCoupons_expand_of_occFree hT hU hA g h.2 hg⟩

end Coupons

/-! ## Compressed expressions of the catalogue without occurrences -/

section Catalogue

variable {P : PlusData} (Cat : PlusCatalogue P) (ws : WordProgram)

/-- **The crossing of a colour letter with the string of a list of ports from its left has no occurrence.** -/
theorem occFree_crossRight_ports (s c : Bool) : ∀ ps : List (ℕ × Bool), OccFree (Cat.crossRight ws s c ps) = true
  | [] => rfl
  | p :: ps => by
      simp only [PlusCatalogue.crossRight, PlusCatalogue.crossRight1, PlusCatalogue.crossPinv, OccFree,
        PlusCatalogue.crossProgram, occFree_idPorts, occFree_crossRight_ports s c ps, Bool.and_true]

end Catalogue

/-! ## The coupons of the expansion `D⁺` are plain -/

section Plus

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
local notation "𝐟" => rangeSection (routeLetters X).K
set_option hygiene false in
local notation "𝐜" => starRingEnd (routeLetters X).K.K
set_option hygiene false in
local notation "𝐋" => routeLifted (plusTD X R ex) (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K)
  (routePerm X)
set_option hygiene false in
local notation "𝐏𝐂" => PlainCoupon (routeLifted (plusTD X R ex) (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routePerm X)).dim (routeLifted (plusTD X R ex) (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routePerm X)).σ ((routeLifted (plusTD X R ex) (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routePerm X)).passage (plusTD_laws X R ex)) (plusRD X R ex).signatureMat

/-- **A bank current does not move the lifts** (Lemma 14.24). -/
theorem plusSigma_bankLetterLift {M : ℕ} (hM : M ∈ (routeLetters X).bankLetterList) : (𝐋).σ (plusLo X R ex (M, false)) = 1 := by
  rw [routeLifted_σ_lo_canon (plusTD X R ex) 𝐟 𝐜 (routePerm X) (plusCore X R ex)]
  have hc : canonLetter (routeKeyData X R).names (M, false) = (M, false) :=
    Prod.ext (canonName_of_mem (routeBank_name X R hM)) rfl
  rw [hc]
  exact (routeLetters X).tablePerm_bankLetter X.fixed X.finite hM

/-- **The transport of a bank current through an old letter is a plain coupon** (Lemmas 14.23 and 14.24). -/
theorem plusPlainCoupon_tr (x : Letter) (hx : x.1 ∈ (routeLetters X).oldLetters) {M : ℕ}
    (hM : M ∈ (routeLetters X).bankLetterList) : 𝐏𝐂 (plusTrCoupon X R ex x M) := by
  refine ⟨?_, plusPlainAt_coupon X R ex _ fun h ρ => ?_⟩
  · have key : ∀ {m : ℕ} {G : Type} [Group G] (σ' : Fin m → G) (a b c : Fin m), σ' b = 1 → σ' c = 1 →
        wordPerm σ' [a, b] = wordPerm σ' [c, a] := by
      intro m G _ σ' a b c hb hc
      simp [wordPerm, hb, hc]
    rw [plusTrCoupon_input, plusTrCoupon_output]
    exact key (𝐋).σ _ _ _ (plusSigma_bankLetterLift X R ex hM) (plusSigma_bankLetterLift X R ex (routeCur_closed X R M hM x))
  · exact plusTD_codeNatural_transport X R ex x hx M hM ρ

/-- The datum letters of a letter and of its dual have inverse permutations. -/
theorem plusSigma_dual (a : Letter) :
    (𝐋).σ (plusLo X R ex (dualLetter a)) = ((𝐋).σ (plusLo X R ex a))⁻¹ :=
  routeLifted_σ_lo_dual (plusTD X R ex) 𝐟 𝐜 (routePerm X) (plusCore X R ex)
    (tablePerm_dual D DL DR C X.fixed X.finite) a

/-- **The cup coupon of the datum letter of a letter is a plain coupon.** -/
theorem plusPlainCoupon_cup (a : Letter) : 𝐏𝐂 (datumCup (plusRD X R ex) (plusLo X R ex a)) := by
  refine ⟨?_, plusPlainAt_coupon X R ex _ fun h _ => ?_⟩
  swap
  · have e : (datumCup (plusRD X R ex) (plusLo X R ex a)).val =
        (plusCore X R ex).coupons + (plusLo X R ex a).val := rfl
    omega
  rw [datumCup_input, datumCup_output, ← (plusCore X R ex).lo_dual_datum (f := 𝐟) (conj := 𝐜) a]
  show (1 : Equiv.Perm (ClassVariant D DL DR C)) = (1 * (𝐋).σ (plusLo X R ex (dualLetter a))) * (𝐋).σ (plusLo X R ex a)
  rw [plusSigma_dual X R ex a, one_mul, inv_mul_cancel]

/-- **The cap coupon of the datum letter of a letter is a plain coupon.** -/
theorem plusPlainCoupon_cap (a : Letter) : 𝐏𝐂 (datumCap (plusRD X R ex) (plusLo X R ex a)) := by
  refine ⟨?_, plusPlainAt_coupon X R ex _ fun h _ => ?_⟩
  swap
  · have e : (datumCap (plusRD X R ex) (plusLo X R ex a)).val =
        (plusCore X R ex).coupons + (plusRD X R ex).letters + (plusLo X R ex a).val := rfl
    omega
  rw [datumCap_input, datumCap_output, ← (plusCore X R ex).lo_dual_datum (f := 𝐟) (conj := 𝐜) a]
  show (1 * (𝐋).σ (plusLo X R ex a)) * (𝐋).σ (plusLo X R ex (dualLetter a)) = (1 : Equiv.Perm (ClassVariant D DL DR C))
  rw [plusSigma_dual X R ex a, one_mul, mul_inv_cancel]

set_option maxHeartbeats 4000000 in
/-- **The genuine cup of a letter has plain coupons.** -/
theorem allCoupons_plusCupOf (a : Letter) :
    Expr.AllCoupons 𝐏𝐂 (letterCupOf (plusLo X R ex) ((plusCore X R ex).lo_dual_datum (f := 𝐟) (conj := 𝐜)) a) := by
  exact allCoupons_letterCupOf_gen _ _ _ a (plusPlainCoupon_cup X R ex a)

set_option maxHeartbeats 4000000 in
/-- **The genuine cap of a letter has plain coupons.** -/
theorem allCoupons_plusCapOf (a : Letter) :
    Expr.AllCoupons 𝐏𝐂 (letterCapOf (plusLo X R ex) ((plusCore X R ex).lo_dual_datum (f := 𝐟) (conj := 𝐜)) a) := by
  exact allCoupons_letterCapOf _ _ _ a (plusPlainCoupon_cap X R ex a)

/-- **The coupons of the cups of the words of the expansion are plain.** -/
theorem allCoupons_plusX_cup (w : Word) (e) (he : (plusX X R ex).cup w = some e) : Expr.AllCoupons 𝐏𝐂 e := by
  have he' := Option.some.inj he
  subst he'
  exact ⟨allCoupons_wordCup _ _ _ (allCoupons_plusCupOf X R ex) w, allCoupons_readsOn _ _⟩

/-- **The coupons of the caps of the words of the expansion are plain.** -/
theorem allCoupons_plusX_cap (w : Word) (e) (he : (plusX X R ex).cap w = some e) : Expr.AllCoupons 𝐏𝐂 e := by
  have he' := Option.some.inj he
  subst he'
  show Expr.AllCoupons _ (wordCapAt _ _ _ w)
  unfold wordCapAt
  split_ifs
  · exact allCoupons_wordCap _ _ _ (allCoupons_plusCapOf X R ex) w
  · exact ⟨allCoupons_readsOn _ _, allCoupons_wordCap _ _ _ (allCoupons_plusCapOf X R ex) w⟩

/-- **The coupons of the entries of the table of the expansion are plain**: the read crossings of the colours with
old letters and the transports of the bank currents through old letters. -/
theorem allCoupons_plusX_table (l : ℕ) (u v : Word) (e) (he : (plusX X R ex).table l u v = some e) :
    Expr.AllCoupons 𝐏𝐂 e := by
  obtain ⟨-, h⟩ := plusTableT_cases X R ex he
  rcases h with hc | ⟨-, ht⟩
  · obtain ⟨s, Y, rfl, rfl, hY, e', he', hee⟩ := crossTable_shape X R ex hc
    cases hee
    unfold crossReadR at he'
    obtain ⟨e₁, he₁, rfl⟩ := Option.map_eq_some_iff.mp he'
    refine ⟨?_, ⟨trivial, trivial⟩, trivial⟩
    exact allCoupons_crossWordR_of X R ex 𝐏𝐂 (fun s c y h hy => plusPlainCoupon_cross' X R ex s c true y hy h)
      s false Y hY e₁ he₁
  · unfold transTable at ht
    obtain ⟨Y, N, rfl, rfl, hg, hee⟩ := transportTableAt_guard _ _ _ _ _ _ _ ht
    refine allCoupons_of_heq _ _ _ (by rw [List.map_append]; rfl) rfl hee ?_
    refine allCoupons_of_forcedRBy _ _ (forcedRBy_transportRead_cur (Q := fun x => x.1 ∈ (routeLetters X).oldLetters)
      (P := fun M => (routeKeyData X R).isCurrent M = true) ?_ Y N hg.1
      fun Y₁ Y₂ h => RouteKeyData.isCurrent_of_transportRail (hg.2 Y₁ Y₂ h))
    intro x hx M hM
    rw [routeKeyData_isCurrent, decide_eq_true_iff] at hM
    exact plusPlainCoupon_tr X R ex x hx hM

variable {X R ex}

/-- **Every expansion of a compressed expression without occurrences is plain** at the expansion, over any program.
-/
theorem plus_plainAt_of_occFree {ws : WordProgram} (c : CExpr (plusRD X R ex).signature) (hc : OccFree c = true)
    {u v : List (Fin (plusRD X R ex).letters)} {e : Expr (plusRD X R ex).signature u v} {ps : List ℕ}
    (he : CExpr.expandVars (plusX X R ex) ws c = some (⟨u, v, e⟩, ps)) :
    PlainAt (𝐋).dim (𝐋).σ ((𝐋).passage (plusTD_laws X R ex)) (plusRD X R ex).signatureMat e :=
  (plainAt_of_coupons _ _ _ _ e (allCoupons_expand_of_occFree _ (allCoupons_plusX_table X R ex)
    (allCoupons_plusX_cup X R ex) (allCoupons_plusX_cap X R ex) c hc he)).2

set_option maxHeartbeats 4000000 in
/-- **Every expansion of a compressed expression without occurrences acts trivially on the register** at every lift
of the expansion, over any program. -/
theorem plus_den_noCodes_of_occFree {ws : WordProgram} (c : CExpr (plusRD X R ex).signature) (hc : OccFree c = true)
    {u v : List (Fin (plusRD X R ex).letters)} {e : Expr (plusRD X R ex).signature u v} {ps : List ℕ}
    (he : CExpr.expandVars (plusX X R ex) ws c = some (⟨u, v, e⟩, ps)) (ρ : Equiv.Perm (ClassVariant D DL DR C)) :
    (plusPTData X R ex).den ρ e (fun _ => none) =
      (1 : Matrix (plusPTData X R ex).R.Reg (plusPTData X R ex).R.Reg (plusPTData X R ex).L.K) ⊗ₖ
        Expr.value (plusPTData X R ex).dim (plusPTData X R ex).mat e :=
  (plusPTData X R ex).den_noCodes_of_plainAt (e := e) (by exact plus_plainAt_of_occFree c hc he) ρ

end Plus

end SymPlGH.Paper.Section14Record
