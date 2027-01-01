module

public import SymPlGH.Paper.Section14RecordPlusEntryPrivWalkSGateLaws
public import SymPlGH.Paper.Section14RecordPlusEntryCouponOutputs
public import SymPlGH.Even.Direct.TD.TDGateMid

/-!
# The gate law of the strips of `D⁺` off its summed letters (Section 14.10; Lemma 14.37)

The output selected word of an expression depends on the coupon outputs only at its coupons (`outSel_congr_of`), and
the coupons of a typed image are the typed coupons of its coupons (`couponsIn_typedImage`). So the gate law of the
strips (`GateMid`) passes between two coupon outputs that agree at the typed coupons of the gates
(`RouteIslandC.gateMid_congr`). At `D⁺` the coupon outputs off the summed letters (`plusCouponOutS`) are those by kind at
every typed coupon of the gates of the strips: the genuine cups and caps have an empty word, and a rail coupon
`[z, A] → [A, z]` passes the letter `z` at one lift through the rail of permutation one, so it leaks no slot of a summed
letter and is no mirrored passage (`plusStripGate_couponsKind`). The gate law of the strips of `D⁺` at the coupon
outputs off the summed letters follows from the gate law by kind (`plusGateMidS`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Record
  SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle SymPlGH.NativeOwner
open PlanarCounting.Statement (ExactFieldPresentation)

/-! ## The output selected words depend on the coupon outputs at the coupons -/

section Congr

variable {L₀ : ExactFieldPresentation} {RD : RecordDatum L₀}

/-- **The output selected word depends on the coupon outputs only at the coupons of the expression.** -/
theorem outSel_congr_of (c₁ c₂ : Fin RD.signature.coupons → RD.Perms → SelWord RD → SelWord RD) :
    ∀ {u v : List (Fin RD.letters)} (e : Expr RD.signature u v),
      Bend.CouponsIn (fun k => ∀ g su, c₁ k g su = c₂ k g su) e →
      ∀ (ℓ : Expr.Labels RD.Perms RD.readerCount e) (su : SelWord RD), outSel c₁ e ℓ su = outSel c₂ e ℓ su
  | _, _, .coupon _, h, g, su => h g su
  | _, _, .id _, _, _, _ => rfl
  | _, _, .read _, _, _, _ => rfl
  | _, _, .comp f g, h, ℓ, su => by
      simp only [outSel]
      rw [outSel_congr_of c₁ c₂ f h.1, outSel_congr_of c₁ c₂ g h.2]
  | _, _, .tensor f g, h, ℓ, su => by
      simp only [outSel]
      rw [outSel_congr_of c₁ c₂ f h.1, outSel_congr_of c₁ c₂ g h.2]

/-- The output selected words of two equal expressions in the sigma type agree when the coupon outputs agree at the
coupons of one of them. -/
theorem outSel_congr_sigma (c₁ c₂ : Fin RD.signature.coupons → RD.Perms → SelWord RD → SelWord RD)
    {u v u' v' : List (Fin RD.letters)} {e₁ : Expr RD.signature u v} {e₂ : Expr RD.signature u' v'}
    (h : (⟨u, v, e₁⟩ : Σ a b, Expr RD.signature a b) = ⟨u', v', e₂⟩)
    (hc : Bend.CouponsIn (fun k => ∀ g su, c₁ k g su = c₂ k g su) e₂)
    (ℓ : Expr.Labels RD.Perms RD.readerCount e₁) (su : SelWord RD) : outSel c₁ e₁ ℓ su = outSel c₂ e₁ ℓ su := by
  obtain ⟨rfl, h₂⟩ := Sigma.mk.inj_iff.mp h
  obtain ⟨rfl, h₃⟩ := Sigma.mk.inj_iff.mp (eq_of_heq h₂)
  obtain rfl := eq_of_heq h₃
  exact outSel_congr_of c₁ c₂ e₁ hc ℓ su

variable {n : ℕ} {S : CouponSignature n} {H : Type} [Group H] {T : LiftedLetters RD n H}
  {mat : ∀ k, Matrix (WordIdx T.dim (S.output k)) (WordIdx T.dim (S.input k)) L₀.K}

/-- **The coupons of a typed image are the typed coupons of its coupons.** -/
theorem couponsIn_typedImage (I : LiftedLetters.CouponImage T mat) (P : Fin RD.signature.coupons → Prop) :
    ∀ (ρ : H) {u v : List (Fin n)} (e : Expr S u v) (h : Expr.Untwisted T.σ e),
      Bend.CouponsIn (fun k => ∀ ρ', P (I.coupon ρ' k)) e → Bend.CouponsIn P (LiftedLetters.typedImage I ρ e h)
  | ρ, _, _, .coupon k, _, hk => (Bend.couponsIn_castExpr _ _ _).mpr (hk ρ)
  | _, _, _, .id _, _, _ => trivial
  | _, _, _, .read _, _, _ => trivial
  | ρ, _, _, .comp f g, h, hk =>
      ⟨couponsIn_typedImage I P ρ f h.1 hk.1, couponsIn_typedImage I P ρ g h.2 hk.2⟩
  | ρ, _, _, .tensor (v' := v') f g, h, hk =>
      (Bend.couponsIn_castExpr _ _ _).mpr ⟨couponsIn_typedImage I P (leftLift T.σ v' ρ) f h.1 hk.1,
        couponsIn_typedImage I P ρ g h.2 hk.2⟩

end Congr

/-- An expression forced by a law of its coupons has its coupons satisfying the law. -/
theorem couponsIn_of_forcedBy {n : ℕ} {S : CouponSignature n} {P : Fin S.coupons → Prop} :
    ∀ {u v : List (Fin n)} (e : OExpr S u v), ForcedBy P e → Bend.CouponsIn P e
  | _, _, .coupon _, h => h
  | _, _, .id _, _ => trivial
  | _, _, .read _, h => h.elim
  | _, _, .comp f g, h => ⟨couponsIn_of_forcedBy f h.1, couponsIn_of_forcedBy g h.2⟩
  | _, _, .tensor f g, h => ⟨couponsIn_of_forcedBy f h.1, couponsIn_of_forcedBy g h.2⟩

/-! ## The gate law between two coupon outputs -/

section Island

variable {V : Type} [Fintype V] [DecidableEq V] {K' : Type} [Field K'] {e : K' →+* ℂ} {names : List ℕ}
  {dimOf : ℕ → ℕ} {L : ExactFieldPresentation} [StarRing L.K]
  {C : EvenDatumCore K' e names dimOf} {TD : EvenDatumCore K' e (typedNames V names) (typedDimOf dimOf)}
  {f : ℂ → L.K} {conj : L.K →+* L.K} {s : Letter → Equiv.Perm V} {laws : (TD.datum f conj).Laws}
  {B : Equiv.Perm V → Matrix (TD.datum f conj).Reg (TD.datum f conj).Reg L.K}
  {M : MoritaLines (TD.datum f conj) laws} {rail : Letter → Bool}
  {table : ℕ → (u v : Word) → Option (OExpr (C.datum f conj).signature (u.map C.lo) (v.map C.lo))}
  {T : ReplayTable L.K} {NT : NodeTables (C.datum f conj).signature} {states : Set MacroState}

namespace RouteIslandC

variable (D : RouteIslandC C TD f conj s laws B M rail table T NT states)
  (I : (routeLifted TD f conj s).CouponImage (routeMat C f conj))
  (readers : Fin (C.datum f conj).letters → ℕ)
  (hreaders : ∀ l a, (TD.datum f conj).readerCount ((routeLifted TD f conj s).lo l a) = readers a)
  (un : Fin (TD.datum f conj).letters → Fin (C.datum f conj).letters)
  (hun : ∀ x, (TD.datum f conj).readerCount x = readers (un x))

/-- **The gate law of the strips passes between two coupon outputs that agree at the typed coupons of the gates.** -/
theorem gateMid_congr (c₁ c₂ : Fin (TD.datum f conj).signature.coupons → (TD.datum f conj).Perms →
      SelWord (TD.datum f conj) → SelWord (TD.datum f conj))
    (hc : ∀ a, D.good a → ∀ P, D.leg P →
      Bend.CouponsIn (fun k => ∀ ρ g su, c₂ (I.coupon ρ k) g su = c₁ (I.coupon ρ k) g su) (D.gate a P))
    (h : D.GateMid I c₁ readers hreaders un hun) : D.GateMid I c₂ readers hreaders un hun := by
  intro a ha P hP l ℓg su hcon hs
  have hσ := D.gateLaws.sigma_typedGate_matched (ℓ₀T := D.ℓ₀) I hP ha l
  exact (congrArg (fun z => (z.drop 1).take P.length)
    (outSel_congr_sigma c₂ c₁ hσ (couponsIn_typedImage I _ l (D.gate a P) _ (hc a ha P hP)) ℓg su)).trans
    (h a ha P hP l ℓg su hcon hs)

end RouteIslandC

end Island

/-! ## At `D⁺` -/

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
local notation "𝐓𝐋𝐔" => routeLiftedU (plusTD X R ex) (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K)
  (routePerm X) (plusCore X R ex)

/-- **The outputs off the summed letters and by kind agree at a typed coupon** -/
abbrev PlusKindAt (k : Fin (plusRD X R ex).signature.coupons) : Prop :=
  ∀ ρ g su, plusCouponOutS X R ex ((plusTypedImage X R ex).coupon ρ k) g su =
    kindCouponOut (plusTDatum X R ex) (plusTD_readerCount_posT X R ex) ((plusTypedImage X R ex).coupon ρ k) g su

theorem plusKindAt_of {k : Fin (plusRD X R ex).signature.coupons}
    (h : ∀ ρ, summedLeak (plusTDatum X R ex) (plusSmT X R ex)
        ((plusTDatum X R ex).signature.input ((plusTypedImage X R ex).coupon ρ k))
        ((plusTDatum X R ex).signature.output ((plusTypedImage X R ex).coupon ρ k)) = false ∧
      mirrorPair (plusTDatum X R ex) ((plusTDatum X R ex).signature.input ((plusTypedImage X R ex).coupon ρ k))
        ((plusTDatum X R ex).signature.output ((plusTypedImage X R ex).coupon ρ k)) = false) :
    PlusKindAt X R ex k := fun ρ _ su =>
  summedOutSel_of_not_leak (plusTDatum X R ex) (plusTD_readerCount_posT X R ex) (plusSmT X R ex) (h ρ).1 (h ρ).2 su

/-- At a coupon whose typed words leak no slot of a summed letter and are no mirrored passage at every right lift, the
outputs off the summed letters and by kind agree. -/
theorem plusKindAt_of_words (k : Fin (plusRD X R ex).signature.coupons)
    (h : ∀ ρ, summedLeak (plusTDatum X R ex) (plusSmT X R ex)
        ((𝐓𝐋𝐔).word ((plusRD X R ex).signature.input k) (leftLift (𝐓𝐋𝐔).σ ((plusRD X R ex).signature.input k) ρ))
        ((𝐓𝐋𝐔).word ((plusRD X R ex).signature.output k) (leftLift (𝐓𝐋𝐔).σ ((plusRD X R ex).signature.output k) ρ))
          = false ∧
      mirrorPair (plusTDatum X R ex)
        ((𝐓𝐋𝐔).word ((plusRD X R ex).signature.input k) (leftLift (𝐓𝐋𝐔).σ ((plusRD X R ex).signature.input k) ρ))
        ((𝐓𝐋𝐔).word ((plusRD X R ex).signature.output k) (leftLift (𝐓𝐋𝐔).σ ((plusRD X R ex).signature.output k) ρ))
          = false) :
    PlusKindAt X R ex k := by
  refine plusKindAt_of X R ex fun ρ => ?_
  have hi : (plusTDatum X R ex).signature.input ((plusTypedImage X R ex).coupon ρ k) =
      (𝐓𝐋𝐔).word ((plusRD X R ex).signature.input k) (leftLift (𝐓𝐋𝐔).σ ((plusRD X R ex).signature.input k) ρ) :=
    (plusTypedImage X R ex).input ρ k
  have ho : (plusTDatum X R ex).signature.output ((plusTypedImage X R ex).coupon ρ k) =
      (𝐓𝐋𝐔).word ((plusRD X R ex).signature.output k) (leftLift (𝐓𝐋𝐔).σ ((plusRD X R ex).signature.output k) ρ) :=
    (plusTypedImage X R ex).output ρ k
  rw [hi, ho]
  exact h ρ

theorem plusKindAt_cup (b : Fin (plusRD X R ex).letters) : PlusKindAt X R ex (datumCup (plusRD X R ex) b) := by
  refine plusKindAt_of_words X R ex _ fun ρ => ?_
  rw [datumCup_input, datumCup_output]
  simp [LiftedLetters.word, summedLeak, mirrorPair]

theorem plusKindAt_cap (b : Fin (plusRD X R ex).letters) : PlusKindAt X R ex (datumCap (plusRD X R ex) b) := by
  refine plusKindAt_of_words X R ex _ fun ρ => ?_
  rw [datumCap_input, datumCap_output]
  simp [LiftedLetters.word, summedLeak, mirrorPair]

/-- A passage of a letter at one lift through another letter leaks no slot of a summed letter and is no mirrored
passage. -/
theorem plusPass_kind (l₁ l₂ l₃ : Equiv.Perm (ClassVariant D DL DR C))
    (z A : Fin (2 * (routeKeyData X R).names.length)) :
    summedLeak (plusTDatum X R ex) (plusSmT X R ex) [(𝐓𝐋𝐔).lo l₁ z, (𝐓𝐋𝐔).lo l₂ A] [(𝐓𝐋𝐔).lo l₃ A, (𝐓𝐋𝐔).lo l₁ z]
        = false ∧
      mirrorPair (plusTDatum X R ex) [(𝐓𝐋𝐔).lo l₁ z, (𝐓𝐋𝐔).lo l₂ A] [(𝐓𝐋𝐔).lo l₃ A, (𝐓𝐋𝐔).lo l₁ z] = false := by
  have hr := plusTD_readerCount_lifted X R ex 𝐟 𝐜 (routePerm X)
  refine ⟨?_, ?_⟩
  · simp only [summedLeak]
    rw [plusSmT_lo X R ex l₂ A, plusSmT_lo X R ex l₃ A, plusSmT_lo X R ex l₁ z]
    cases plusSm X R ex A <;> cases plusSm X R ex z <;> rfl
  · simp only [mirrorPair]
    refine decide_eq_false fun h => h.1 ?_
    exact ⟨trivial, (hr l₃ A).trans (hr l₂ A).symm⟩

theorem plusKindAt_rot (sh : Bool) (z : Letter) :
    PlusKindAt X R ex ((plusCore X R ex).tableCoupon 𝐟 𝐜 (plusRotIdx X R ex sh z)) := by
  refine plusKindAt_of_words X R ex _ fun ρ => ?_
  have hA : (𝐓𝐋𝐔).σ ((plusCore X R ex).lo ((routeTable X R).L.strand sh, true)) = 1 :=
    (routeLifted_σ_lo (C := plusCore X R ex) (routeStrand_names X R sh).1).trans
      (tablePerm_of_not_old X (routeStrand_names X R sh).2 true)
  rw [(plusCore X R ex).rot_input (routeTable X R) sh (plusRotIdx X R ex sh) (plusRotIn X R ex sh) z,
    (plusCore X R ex).rot_output (routeTable X R) sh (plusRotIdx X R ex sh) (plusRotOut X R ex sh) z]
  have hw : ∀ a b : Fin (2 * (routeKeyData X R).names.length), (𝐓𝐋𝐔).σ b = 1 →
      wordPerm (𝐓𝐋𝐔).σ [b, a] = wordPerm (𝐓𝐋𝐔).σ [a, b] := fun a b hb => by
    show (1 * (𝐓𝐋𝐔).σ a) * (𝐓𝐋𝐔).σ b = (1 * (𝐓𝐋𝐔).σ b) * (𝐓𝐋𝐔).σ a
    simp [hb]
  have key := plusPass_kind X R ex (leftLift (𝐓𝐋𝐔).σ [(plusCore X R ex).lo z,
    (plusCore X R ex).lo ((routeTable X R).L.strand sh, true)] ρ) ((𝐓𝐋𝐔).σ ((plusCore X R ex).lo z) *
      leftLift (𝐓𝐋𝐔).σ [(plusCore X R ex).lo z, (plusCore X R ex).lo ((routeTable X R).L.strand sh, true)] ρ)
    (leftLift (𝐓𝐋𝐔).σ [(plusCore X R ex).lo z, (plusCore X R ex).lo ((routeTable X R).L.strand sh, true)] ρ)
    ((plusCore X R ex).lo z) ((plusCore X R ex).lo ((routeTable X R).L.strand sh, true))
  have hl : leftLift (𝐓𝐋𝐔).σ ([(plusCore X R ex).lo ((routeTable X R).L.strand sh, true), (plusCore X R ex).lo z] :
        List (Fin (plusRD X R ex).letters)) ρ =
      leftLift (𝐓𝐋𝐔).σ ([(plusCore X R ex).lo z, (plusCore X R ex).lo ((routeTable X R).L.strand sh, true)] :
        List (Fin (plusRD X R ex).letters)) ρ := by
    unfold leftLift
    rw [hw _ _ hA]
  have hl' : (𝐓𝐋𝐔).σ ((plusCore X R ex).lo ((routeTable X R).L.strand sh, true)) *
      leftLift (𝐓𝐋𝐔).σ ([(plusCore X R ex).lo ((routeTable X R).L.strand sh, true), (plusCore X R ex).lo z] :
        List (Fin (plusRD X R ex).letters)) ρ =
      leftLift (𝐓𝐋𝐔).σ ([(plusCore X R ex).lo z, (plusCore X R ex).lo ((routeTable X R).L.strand sh, true)] :
        List (Fin (plusRD X R ex).letters)) ρ := by
    rw [hA, one_mul]
    exact hl
  have ho : (𝐓𝐋𝐔).word ([(plusCore X R ex).lo ((routeTable X R).L.strand sh, true), (plusCore X R ex).lo z] :
        List (Fin (plusRD X R ex).letters))
      (leftLift (𝐓𝐋𝐔).σ ([(plusCore X R ex).lo ((routeTable X R).L.strand sh, true), (plusCore X R ex).lo z] :
        List (Fin (plusRD X R ex).letters)) ρ) =
      [(𝐓𝐋𝐔).lo (leftLift (𝐓𝐋𝐔).σ ([(plusCore X R ex).lo z,
        (plusCore X R ex).lo ((routeTable X R).L.strand sh, true)] : List (Fin (plusRD X R ex).letters)) ρ)
          ((plusCore X R ex).lo ((routeTable X R).L.strand sh, true)),
       (𝐓𝐋𝐔).lo (leftLift (𝐓𝐋𝐔).σ ([(plusCore X R ex).lo z,
        (plusCore X R ex).lo ((routeTable X R).L.strand sh, true)] : List (Fin (plusRD X R ex).letters)) ρ)
          ((plusCore X R ex).lo z)] := by
    show [(𝐓𝐋𝐔).lo _ _, (𝐓𝐋𝐔).lo _ _] = _
    exact congrArg₂ List.cons (congrArg₂ (𝐓𝐋𝐔).lo hl rfl) (congrArg₂ List.cons (congrArg₂ (𝐓𝐋𝐔).lo hl' rfl) rfl)
  rw [← ho] at key
  exact key

/-- **At `D⁺` the coupon outputs off the summed letters are those by kind at every typed coupon of the gates of the
strips.** -/
theorem plusStripGate_couponsKind (a : Fin (plusRD X R ex).letters) (Q : List (Fin (plusRD X R ex).letters)) :
    Bend.CouponsIn (PlusKindAt X R ex) (plusStripGate X R ex a Q) :=
  couponsIn_of_forcedBy _ (forcedBy_stripGate (plusKindAt_cup X R ex) (plusKindAt_cap X R ex)
    (plusKindAt_rot X R ex) a Q)

end Plus

end SymPlGH.Paper.Section14Record
