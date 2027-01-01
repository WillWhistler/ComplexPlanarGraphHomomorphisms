module

public import SymPlGH.Paper.Section14RecordPlusEntryProbeDatum
public import SymPlGH.Paper.Section14RecordPlusEntryGatesIndexed
public import SymPlGH.Paper.Section14RecordPlusEntryStrandStates
public import SymPlGH.Paper.Section14RecordPlusEntryTablesLedger

/-!
# The strip banks of the transports of the expansion

The gates of the transports of the states of `D⁺` (Lemma 14.37) are made of a genuine cup, identities and the letter
transport at the state, a typed coupon of a coupon read by the transports (`plusStateTpS_probe`): their coupons are
probe coupons (`couponsIn_plusGate`). So the probe bank of the transports, held by the probe tables of the entries
(`plusPtAt_probeBank`) and holding the probe rows of the expressions of probe coupons at the input words of length at
most `3` at a finite raw type of the cyclic presentation (`plusProbeRowBankIn`), gives the bank of the levels of the
word subdivision of every transport at the one-letter port of its current (`plusStripBank`, from
`PortNest.stripBank_of_bankIn` at ports of length `1`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Record
  SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle SymPlGH.NativeOwner

/-! ## The coupons of the gates -/

section Gates

variable {L₀ : PlanarCounting.Statement.ExactFieldPresentation} {RD : RecordDatum L₀}
  {P : Fin RD.signature.coupons → Prop}

theorem couponsIn_castTarget' {u v v' : List (Fin RD.letters)} (h : v = v') (e : OExpr RD.signature u v) :
    Bend.CouponsIn P (castTarget h e) ↔ Bend.CouponsIn P e := by
  subst h
  rfl

theorem couponsIn_castSource' {u u' v : List (Fin RD.letters)} (h : u = u') (e : OExpr RD.signature u v) :
    Bend.CouponsIn P (castSource h e) ↔ Bend.CouponsIn P e := by
  subst h
  rfl

/-- The genuine cup of a letter has its coupon in a class containing the cups. -/
theorem couponsIn_letterCupOf (lo : Letter → Fin RD.letters) (hd : ∀ a, lo (dualLetter a) = RD.dual (lo a))
    (hP : ∀ b, P (datumCup RD b)) (a : Letter) : Bend.CouponsIn P (letterCupOf (R := RD) lo hd a) := by
  unfold letterCupOf
  rw [couponsIn_castTarget', couponsIn_castSource']
  exact hP _

/-- The cup of a gate at its current has its coupon in a class containing the cups of the letters. -/
theorem couponsIn_cupAtCur (lo : ℕ → Letter → Fin RD.letters) (tr : Letter → ℕ → ℕ) (lo' : Letter → Fin RD.letters)
    (ty : ℕ → Letter → Letter) (hlo : ∀ M y, lo M y = lo' (ty M y))
    (hfar : ∀ M y, lo (tr y M) (dualLetter y) = lo' (dualLetter (ty M y)))
    (letterCup : ∀ a : Letter, OExpr RD.signature [] [lo' a, lo' (dualLetter a)])
    (hc : ∀ a, Bend.CouponsIn P (letterCup a)) (M : ℕ) (y : Letter) :
    Bend.CouponsIn P (cupAtCur lo tr lo' ty hlo hfar letterCup M y) := by
  unfold cupAtCur
  rw [couponsIn_castTarget']
  exact hc _

/-- A letter transport of a family has its coupon in a class containing the transports. -/
theorem couponsIn_transportLeafS (lo : ℕ → Letter → Fin RD.letters) (cl : ℕ → Fin RD.letters) (tr : Letter → ℕ → ℕ)
    (tp : Letter → ℕ → Fin RD.signature.coupons) (tin : ∀ x M, RD.signature.input (tp x M) = [lo M x, cl M])
    (tout : ∀ x M, RD.signature.output (tp x M) = [cl (tr x M), lo M x]) (x : Letter) (M : ℕ) (hp : P (tp x M)) :
    Bend.CouponsIn P (transportLeafS lo cl tr tp tin tout x M) := by
  have key : ∀ (u v : List (Fin RD.letters)) (h1 : RD.signature.input (tp x M) = u)
      (h2 : RD.signature.output (tp x M) = v),
      Bend.CouponsIn P (h2 ▸ h1 ▸ (SymPlGH.Evaluation.Odd.Record.Expr.coupon (tp x M)) :
        SymPlGH.Evaluation.Odd.Record.Expr RD.signature u v) := by
    intro u v h1 h2
    subst h1 h2
    exact hp
  exact key _ _ (tin x M) (tout x M)

/-- **A gate of a transport has its coupons in a class** containing its cup and its letter transport. -/
theorem couponsIn_trGate (lo : ℕ → Letter → Fin RD.letters) (cl : ℕ → Fin RD.letters) (tr : Letter → ℕ → ℕ)
    (tp : Letter → ℕ → Fin RD.signature.coupons) (tin : ∀ x M, RD.signature.input (tp x M) = [lo M x, cl M])
    (tout : ∀ x M, RD.signature.output (tp x M) = [cl (tr x M), lo M x])
    (cupG : ∀ (N : ℕ) (y : Letter), OExpr RD.signature [] [lo (tr y N) (dualLetter y), lo N y])
    (hcup : ∀ N y, Bend.CouponsIn P (cupG N y)) (htp : ∀ y N, P (tp y N)) (y : Letter) (N : ℕ) :
    Bend.CouponsIn P (trGate lo cl tr tp tin tout cupG y N) :=
  ⟨⟨hcup N y, trivial⟩, trivial, couponsIn_transportLeafS lo cl tr tp tin tout y N (htp y N)⟩

end Gates

section StateCups

variable {L₁ : PlanarCounting.Statement.ExactFieldPresentation} [StarRing L₁.K] {κ : RouteKeyData (K := L₁.K)}
  {dimOf : ℕ → ℕ} {V : Type} [Fintype V] [DecidableEq V]
  (TD : EvenDatumCore L₁.K L₁.complexEmbedding (typedNames V κ.names) (typedDimOf dimOf))
  (s : Letter → Equiv.Perm V) (f : ℂ → L₁.K) (conj : L₁.K →+* L₁.K) (cur : ℕ → Prop) (m₀ : ℕ)

/-- **The cup of a gate of a typed letter at a state has its coupon in a class containing the cups.** -/
theorem couponsIn_stateCupG (mate : ∀ x : Letter, s (x.1, !x.2) = (s x)⁻¹)
    {P : Fin (TD.datum f conj).signature.coupons → Prop} (hP : ∀ b, P (datumCup (TD.datum f conj) b)) (M : ℕ)
    (y : Letter) : Bend.CouponsIn P (stateCupG (cur := cur) (m₀ := m₀) TD s f conj mate M y) :=
  couponsIn_cupAtCur _ _ _ _ _ _ _ (couponsIn_letterCupOf _ _ hP) M y

end StateCups

/-- The coupons of the datum of an even datum are its coupons. -/
theorem datum_coupons_eq {K' : PlanarCounting.Statement.ExactFieldPresentation} {names : List ℕ} {dimOf : ℕ → ℕ}
    (C : EvenDatumCore K'.K K'.complexEmbedding names dimOf) (f : ℂ → K'.K) (conj : K'.K →+* K'.K) :
    (C.datum f conj).coupons = C.coupons := rfl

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
/-- The permutations of the lifts of the letters. -/
local notation "𝐬" => tablePerm D DL DR C X.fixed X.finite

/-- **The coupons of the transports of the states are read by the transports.** -/
theorem plusTIdxS_probe (x : Letter) (m : ℕ) : PlusProbeIdx X R ex (plusTIdxS X R ex x m) := by
  unfold plusTIdxS
  split_ifs
  · exact Or.inr ⟨false, _, _, rfl⟩
  · exact Or.inr ⟨true, _, _, rfl⟩
  · exact Or.inl ⟨_, rfl⟩

/-- **The letter transports at the states are probe coupons.** -/
theorem plusStateTpS_probe (y : Letter) (N : ℕ) : PlusProbeCoupon X R ex (plusStateTpS X R ex y N) :=
  Or.inr ⟨_, _, plusTIdxS_probe X R ex _ _, rfl⟩

/-- **The genuine cups are probe coupons.** -/
theorem plusDatumCup_probe (b : Fin (plusTDatum X R ex).letters) :
    PlusProbeCoupon X R ex (datumCup (plusTDatum X R ex) b) := by
  refine Or.inl ?_
  show (plusTD X R ex).coupons ≤ (plusTDatum X R ex).coupons + b.val
  rw [datum_coupons_eq]
  exact Nat.le_add_right _ _

/-- **The gates of the transports of the states of `D⁺` have probe coupons.** -/
theorem couponsIn_plusGate (mate : ∀ x : Letter, 𝐬 (x.1, !x.2) = (𝐬 x)⁻¹) (y : Letter) (N : ℕ) :
    Bend.CouponsIn (PlusProbeCoupon X R ex)
      (trGate (stateLoT (plusTD X R ex) 𝐬) (stateCl (plusTD X R ex) 𝐬 (plusCurS X R) (routeM₀ X))
        (stateTrT (routeKeyData X R) 𝐬 (plusCurS X R) (routeM₀ X)) (plusStateTpS X R ex)
        (plusStateTpS_input X R ex) (plusStateTpS_output X R ex)
        (stateCupG (cur := plusCurS X R) (m₀ := routeM₀ X) (plusTD X R ex) 𝐬 𝐟 𝐜 mate) y N) := by
  refine couponsIn_trGate _ _ _ _ _ _ _ (fun N y => ?_) (plusStateTpS_probe X R ex) y N
  exact couponsIn_stateCupG (plusTD X R ex) 𝐬 𝐟 𝐜 (plusCurS X R) (routeM₀ X) mate (plusDatumCup_probe X R ex) N y

variable {mG : ℕ} (Gx : Fin mG → Σ u v, OExpr (plusTDatum X R ex).signature u v)
  {Λ : Type} [CommGroup Λ] (val : Λ →* (routeLetters X).K.Kˣ)
  (hval : ∀ c ∈ plusEntryF X R ex Gx, ∃ g : Λ, ((val g : (routeLetters X).K.Kˣ) : (routeLetters X).K.K) = c)

/-- **The strip banks of the transports of the states of `D⁺`** (Lemma 14.37): at a finite raw
type of the cyclic presentation, the levels of the word subdivision of every transport, at the one-letter port of its
current, have their banks in the probe tables of the entries. -/
theorem plusStripBank (Cp : FramedCyclicPresentation D period) (finite : Cp.HasFiniteRawType)
    (mate : ∀ x : Letter, 𝐬 (x.1, !x.2) = (𝐬 x)⁻¹) (Y : Word) (N : ℕ) :
    PortNest.StripBank
      (fun y M => stateLoT (plusTD X R ex) 𝐬 (stateTrT (routeKeyData X R) 𝐬 (plusCurS X R) (routeM₀ X) y M)
        (dualLetter y))
      (fun y M => stateLoT (plusTD X R ex) 𝐬 M y) (stateTrT (routeKeyData X R) 𝐬 (plusCurS X R) (routeM₀ X))
      (portW := fun M => [stateCl (plusTD X R ex) 𝐬 (plusCurS X R) (routeM₀ X) M])
      (trGate (stateLoT (plusTD X R ex) 𝐬) (stateCl (plusTD X R ex) 𝐬 (plusCurS X R) (routeM₀ X))
        (stateTrT (routeKeyData X R) 𝐬 (plusCurS X R) (routeM₀ X)) (plusStateTpS X R ex)
        (plusStateTpS_input X R ex) (plusStateTpS_output X R ex)
        (stateCupG (cur := plusCurS X R) (m₀ := routeM₀ X) (plusTD X R ex) 𝐬 𝐟 𝐜 mate))
      (plusMLs X R ex) (plusPtAt X R ex Gx val hval) Y.reverse N
      (SymPlGH.Evaluation.Odd.Record.Expr.id [stateCl (plusTD X R ex) 𝐬 (plusCurS X R) (routeM₀ X)
        (innerPort (stateTrT (routeKeyData X R) 𝐬 (plusCurS X R) (routeM₀ X)) Y.reverse N)]) 1 :=
  PortNest.stripBank_of_bankIn _ _ _ _ (plusMLs X R ex) (plusPtAt X R ex Gx val hval)
    (couponsIn_plusGate X R ex mate) 1 (fun _ _ => True) (fun _ _ _ _ _ => ⟨trivial, le_rfl⟩)
    (fun e ℓ hu he hc h sv ev hl c => plusPtAt_probeBank X R ex Gx val hval _
      (plusProbeBank_bank X R ex (plusProbeRowBankIn X R ex Cp finite) e ℓ hu he hc h sv ev hl c))
    Y.reverse N _ 1 trivial trivial le_rfl

end SymPlGH.Paper.Section14Record
