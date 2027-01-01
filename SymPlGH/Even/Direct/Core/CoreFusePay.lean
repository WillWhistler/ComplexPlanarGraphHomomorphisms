module

public import SymPlGH.Even.Direct.Core.CoreFuseWords

/-!
# The payloads of the fusion with ledgers of their scales

Lemmas 14.20, 14.23 and 14.37 (Section 14): a node of the fusion carries a payload, its
map, its two factors and its scale (`NFPay`); a rotation transports the two factors across the word of the rotated
port (`rotPay`), a juxtaposition normalises the four factors of the two nodes (`tensorPay`), a cap closes two ports
(`capNFPay`). Read off the context of the fusion and the tables, every operation has a form whose scale is a ledger
(`PayL`): the transport of a factor across the word of a crossing entry is read off the tables of the words
(`crossFL`), the ledger of its scale is the quotient of the strand ledgers of the current before and after the word
(`tauL`), and the ledgers of the joins are the adjoint ledgers (`vjoinLL`). When the context reads the extraction at the
addresses of the fusion (`EnvOK`), the words at the crossing addresses are old and based, and the factors are vacua of
their shores, these forms are the operations of the fusion with the value of the ledger for the scale (`rotPayL_rep`,
`tensorPayL_rep`, `capPayL_rep`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Record.Direct.CoreProg

open SymPlGH SymPlGH.NativeOwner SymPlGH.UnitEquation
open SymPlGH.Record SymPlGH.Record.Direct

/-- **A payload with the ledger of its scale**: its map, its two factors and the ledger. -/
abbrev PayL (G : Type) [CommGroup G] (k : ℕ) := Expr × (Option ℕ × (Option ℕ × ScalarLedger G k))

section Mirror

variable (tab : FuseTables) {G : Type} [CommGroup G] {k : ℕ} (lt : ScaleLedgers G k) (c : FCtx)

/-- The shore of a vacuum in the tables. -/
def vacShore (ω : ℕ) : Bool := decide (ω ∈ tab.vacT)

/-- The addresses of the fusion read off the context. -/
abbrev addrsL : FuseAddrs := c.addrs tab.vacLetters

/-- **The factor after its current crosses the word of the entry of `x`**; the empty word keeps it. -/
def crossFL (x : ℕ) (o : Option ℕ) : Option ℕ :=
  if c.emptyAt x then o else o.map fun ω => tab.vacOf (c.tr tab (c.entryOf x) (tab.letterOf ω))

/-- **The ledger of the scale of the transport of a factor** across the word of the entry of `x`; across the empty
word it is `1`. -/
def tauL (x : ℕ) : Option ℕ → ScalarLedger G k
  | none => 1
  | some ω => if c.emptyAt x then 1 else (lt.strandOf (vacShore tab ω) (tab.letterOf ω) *
      (lt.strandOf (vacShore tab ω) (c.tr tab (c.entryOf x) (tab.letterOf ω)))⁻¹)⁻¹

/-- The identity of the word of a factor. -/
def idOptL : Option ℕ → Expr
  | none => .identity (addrsL tab c).e₀
  | some ω => .identity ((addrsL tab c).letter (tab.letterOf ω) true)

/-- The vacuum of a factor as a recipe. -/
def vexprL : Option ℕ → Expr
  | none => .identity (addrsL tab c).e₀
  | some ω => .coupon ω (addrsL tab c).e₀ ((addrsL tab c).letter (tab.letterOf ω) true)

/-- The bent transport of a current through the word at `x` (`ReplayTable.tauE`). -/
def tauEL (e₀ x a b c' m c'' m' : ℕ) : Expr :=
  bendOutE e₀ c'' m' [x, m] (bendInE e₀ c' m [x] (.coupon tab.transportLabel a b))

/-- **The transport of a factor across the word at `x`**, its current legs bent; across the empty word the identity of
the word of the factor. -/
def tauOptL (x : ℕ) : Option ℕ → Expr
  | none => .identity x
  | some ω => if c.emptyAt x then .identity ((addrsL tab c).letter (tab.letterOf ω) true) else
      tauEL tab (addrsL tab c).e₀ x ((addrsL tab c).transCut x (tab.letterOf ω))
      ((addrsL tab c).transWord x (tab.letterOf ω)) ((addrsL tab c).letter (tab.letterOf ω) false)
      ((addrsL tab c).letter (tab.letterOf ω) true)
      ((addrsL tab c).letter (c.tr tab (c.entryOf x) (tab.letterOf ω)) false)
      ((addrsL tab c).letter (c.tr tab (c.entryOf x) (tab.letterOf ω)) true)

/-- The transport of the two factors across the word at `x`. -/
def pairTransL (x : ℕ) (fb fa : Option ℕ) : Expr :=
  .comp (.tensor (idOptL tab c (crossFL tab c x fb)) (tauOptL tab c x fa))
    (.tensor (tauOptL tab c x fb) (idOptL tab c fa))

/-- The addresses of the word of a factor. -/
def vacAddrsL : Option ℕ → List ℕ
  | none => []
  | some ω => [(addrsL tab c).letter (tab.letterOf ω) true]

/-- **The rotation of the first port of a node to the end**, with the ledger of its scale. -/
def rotPayL (p : ℕ × Bool) (rest : List (ℕ × Bool)) (pay : PayL G k) : PayL G k :=
  let x := c.pa (p.1, !p.2)
  (rotPastE (addrsL tab c).e₀ (c.pa p) x (vacAddrsL tab c (crossFL tab c x pay.2.1) ++
      vacAddrsL tab c (crossFL tab c x pay.2.2.1)) (rest.map c.pa) (pairTransL tab c x pay.2.1 pay.2.2.1) pay.1,
    crossFL tab c x pay.2.1, crossFL tab c x pay.2.2.1,
    pay.2.2.2 * (tauL tab lt c x pay.2.1 * tauL tab lt c x pay.2.2.1)⁻¹)

/-- The factor after a vacuum joins a factor of its shore. -/
def vjoinFL (ω : ℕ) : Option ℕ → Option ℕ
  | none => some ω
  | some ω₂ => some (tab.vacOf (tab.prodL (tab.letterOf ω₂) (tab.letterOf ω)))

/-- The ledger of the scale of a join. -/
def vjoinLL (ω : ℕ) : Option ℕ → ScalarLedger G k
  | none => 1
  | some ω₂ => lt.adjointOf (tab.letterOf ω₂) (tab.letterOf ω)

/-- The splitting of a joined factor. -/
def vjoinEL (ω : ℕ) : Option ℕ → Expr
  | none => idOptL tab c (some ω)
  | some ω₂ => ReplayTable.currentSplitE (addrsL tab c).e₀
      ((addrsL tab c).letter (tab.prodL (tab.letterOf ω₂) (tab.letterOf ω)) true)
      ((addrsL tab c).letter (tab.prodL (tab.letterOf ω₂) (tab.letterOf ω)) false)
      ((addrsL tab c).prodWord (tab.letterOf ω) (tab.letterOf ω₂)) ((addrsL tab c).letter (tab.letterOf ω) true)
      ((addrsL tab c).letter (tab.letterOf ω₂) true) (tab.prodA (tab.letterOf ω₂) (tab.letterOf ω))

/-- The address of the flagged one-letter word of the current of a vacuum. -/
def flagAddrL (ω : ℕ) : ℕ := (addrsL tab c).letter (tab.letterOf ω) true

/-- Prepending a factor of the shore `s`. -/
def vprependEL (o : Option ℕ) (s : Bool) (fb fa : Option ℕ) : Expr :=
  match o with
  | none => .tensor (idOptL tab c fb) (idOptL tab c fa)
  | some ω => if s then .tensor (vjoinEL tab c ω fb) (idOptL tab c fa)
      else .comp (.tensor (idOptL tab c (crossFL tab c (flagAddrL tab c ω) fb)) (vjoinEL tab c ω fa))
        (.tensor (tauOptL tab c (flagAddrL tab c ω) fb) (idOptL tab c fa))

/-- The two factors after prepending. -/
def vprependFL (o : Option ℕ) (s : Bool) (fb fa : Option ℕ) : Option ℕ × Option ℕ :=
  match o with
  | none => (fb, fa)
  | some ω => if s then (vjoinFL tab ω fb, fa) else (crossFL tab c (flagAddrL tab c ω) fb, vjoinFL tab ω fa)

/-- The ledger of the scale of prepending. -/
def vprependLL (o : Option ℕ) (s : Bool) (fb fa : Option ℕ) : ScalarLedger G k :=
  match o with
  | none => 1
  | some ω => if s then vjoinLL tab lt ω fb else tauL tab lt c (flagAddrL tab c ω) fb * vjoinLL tab lt ω fa

/-- The two factors of the normal form of a list of factors. -/
def vnormFL : List (Option ℕ × Bool) → Option ℕ × Option ℕ
  | [] => (none, none)
  | (o, s) :: fs => vprependFL tab c o s (vnormFL fs).1 (vnormFL fs).2

/-- The normalization of a list of factors. -/
def vnormEL : List (Option ℕ × Bool) → Expr
  | [] => .identity (addrsL tab c).e₀
  | (o, s) :: fs => .comp (vprependEL tab c o s (vnormFL tab c fs).1 (vnormFL tab c fs).2)
      (.tensor (idOptL tab c o) (vnormEL fs))

/-- The ledger of the scale of the normalization. -/
def vnormLL : List (Option ℕ × Bool) → ScalarLedger G k
  | [] => 1
  | (o, s) :: fs => vprependLL tab lt c o s (vnormFL tab c fs).1 (vnormFL tab c fs).2 * vnormLL fs

/-- **The juxtaposition of two nodes**, with the ledger of its scale. -/
def tensorPayL (pay₁ pay₂ : PayL G k) : PayL G k :=
  let fs : List (Option ℕ × Bool) := [(pay₁.2.1, true), (pay₁.2.2.1, false), (pay₂.2.1, true), (pay₂.2.2.1, false)]
  (.comp (vnormEL tab c fs) (.tensor pay₁.1 pay₂.1), (vnormFL tab c fs).1, (vnormFL tab c fs).2,
    pay₁.2.2.2 * pay₂.2.2.2 * (vnormLL tab lt c fs)⁻¹)

/-- **A cap of two adjacent ports**: the ledger of the scale is kept. -/
def capPayL (q' : ℕ × Bool) (L R : List (ℕ × Bool)) (pay : PayL G k) : PayL G k :=
  (capAtE (addrsL tab c).e₀ (c.pa q') (L.map c.pa) (R.map c.pa) pay.1, pay.2)

/-- The owner recipe of a final payload. -/
def ownerRecipeL (pay : PayL G k) : Expr := .comp (.tensor (vexprL tab c pay.2.1) (vexprL tab c pay.2.2.1)) pay.1

end Mirror

/-! ## The forms are the operations of the fusion -/

section Rep

variable {K : Type} [Field K] [StarRing K] {T : ReplayTable K} (X : T.FoldedExtraction)
  {G : Type} [CommGroup G] {k : ℕ} (val : ScalarLedger G k →* K)

/-- **A payload with a ledger represents a payload of the fusion**: the same map and factors, the value of the ledger
the scale. -/
def PayRep (p : PayL G k) (pay : NFPay K) : Prop :=
  p.1 = pay.map ∧ p.2.1 = pay.fb ∧ p.2.2.1 = pay.fa ∧ val p.2.2.2 = pay.scale

variable (tab : FuseTables) (c : FCtx) (F : FuseAddrs) (ws : WordProgram) (pa : ℕ × Bool → ℕ) (cross : List ℕ)

/-- **The context reads the extraction at the addresses of a fusion**: its addresses and port addresses are those of
the fusion, the current after the word of the entry of a crossing address is the transport through the word at the
address, and the context reads which words at the crossing addresses are empty. -/
structure EnvOK : Prop where
  tabOK : tab.Correct T X
  addrs : c.addrs tab.vacLetters = F
  pa : c.pa = pa
  tr : ∀ x ∈ cross, ∀ L ∈ tab.currents, c.tr tab (c.entryOf x) L = X.transported (ws.word x) L
  empty : ∀ x ∈ cross, (c.emptyAt x = true ↔ ws.word x = [])

variable {X tab c F ws pa cross}

/-- Under an admissible environment, a crossing is empty exactly when its word is empty. -/
theorem EnvOK.emptyAt_eq (env : EnvOK X tab c F ws pa cross) {x : ℕ} (hx : x ∈ cross) :
    c.emptyAt x = decide (ws.word x = []) := by
  rw [Bool.eq_iff_iff, decide_eq_true_iff]
  exact env.empty x hx

/-- The shore of a vacuum is a side at which it is a vacuum. -/
theorem vacShore_mem (h : tab.Correct T X) {s : Bool} {ω : ℕ} (hω : ω ∈ T.vacua s) :
    ω ∈ T.vacua (vacShore tab ω) := by
  by_cases ht : ω ∈ tab.vacT
  · have e : vacShore tab ω = true := by simp [vacShore, ht]
    rw [e, ← h.vacT]
    exact ht
  · have e : vacShore tab ω = false := by simp [vacShore, ht]
    have hs : s = false := by
      cases s
      · rfl
      · rw [← h.vacT] at hω
        exact absurd hω ht
    rw [e, ← hs]
    exact hω

/-- Under an admissible environment, the table crossing factor is the crossing factor of the
extraction. -/
theorem EnvOK.crossFL_eq (env : EnvOK X tab c F ws pa cross) (fits : T.FuseFits X F ws cross) {x : ℕ}
    (hx : x ∈ cross) {s : Bool} {o : Option ℕ} (ho : T.FactorOK s o) :
    crossFL tab c x o = X.crossF (ws.word x) o := by
  by_cases hE : ws.word x = []
  · rw [hE, X.crossF_nil]
    simp only [crossFL, env.emptyAt_eq hx, hE, decide_true, ↓reduceIte]
  rw [X.crossF_of_ne hE]
  simp only [crossFL, env.emptyAt_eq hx, hE, decide_false, Bool.false_eq_true, ↓reduceIte]
  cases o with
  | none => rfl
  | some ω =>
      have hω := ho ω rfl
      have hL := env.tabOK.currentsVac s ω hω
      have hold := (fits.crossOld x hx).1
      have hmem := (env.tabOK.trW_eq _ hold _ hL).2
      simp only [Option.map_some, env.tabOK.letterOf_eq hω, env.tr x hx _ hL, env.tabOK.vacOf_eq hmem]

/-- Under an admissible environment, the ledger of the transition is its scale. -/
theorem EnvOK.tauL_eq (env : EnvOK X tab c F ws pa cross) (fits : T.FuseFits X F ws cross)
    {lt : ScaleLedgers G k} (hlt : lt.Correct X val) {x : ℕ} (hx : x ∈ cross) {s : Bool} {o : Option ℕ}
    (ho : T.FactorOK s o) : val (tauL tab lt c x o) = X.tauScale (ws.word x) o := by
  cases o with
  | none => simp [tauL, ReplayTable.FoldedExtraction.tauScale]
  | some ω =>
      by_cases hE : ws.word x = []
      · simp only [tauL, ReplayTable.FoldedExtraction.tauScale, env.emptyAt_eq hx, hE, decide_true, ↓reduceIte,
          map_one]
      have hω := ho ω rfl
      have hL := env.tabOK.currentsVac s ω hω
      have hs := vacShore_mem env.tabOK hω
      obtain ⟨hold, hbased⟩ := fits.crossOld x hx
      have e := hlt.transport _ ω hs (ws.word x) hold hbased
      simp only [tauL, ReplayTable.FoldedExtraction.tauScale, env.emptyAt_eq hx, hE, decide_false,
        Bool.false_eq_true, ↓reduceIte, map_inv, map_mul, env.tabOK.letterOf_eq hω, env.tr x hx _ hL,
        Units.val_inv_eq_inv_val, e]

/-- Under an admissible environment, the table optional identity is that of the extraction. -/
theorem EnvOK.idOptL_eq (env : EnvOK X tab c F ws pa cross) {s : Bool} {o : Option ℕ} (ho : T.FactorOK s o) :
    idOptL tab c o = X.idOpt F o := by
  cases o with
  | none => simp [idOptL, ReplayTable.FoldedExtraction.idOpt, addrsL, env.addrs]
  | some ω => simp [idOptL, ReplayTable.FoldedExtraction.idOpt, addrsL, env.addrs, env.tabOK.letterOf_eq (ho ω rfl)]

/-- Under an admissible environment, the table vacuum expression is that of the extraction. -/
theorem EnvOK.vexprL_eq (env : EnvOK X tab c F ws pa cross) {s : Bool} {o : Option ℕ} (ho : T.FactorOK s o) :
    vexprL tab c o = X.vexprE F o := by
  cases o with
  | none => simp [vexprL, ReplayTable.FoldedExtraction.vexprE, addrsL, env.addrs]
  | some ω => simp [vexprL, ReplayTable.FoldedExtraction.vexprE, addrsL, env.addrs, env.tabOK.letterOf_eq (ho ω rfl)]

/-- Under an admissible environment, the table optional transition is that of the extraction. -/
theorem EnvOK.tauOptL_eq (env : EnvOK X tab c F ws pa cross) {x : ℕ} (hx : x ∈ cross) {s : Bool} {o : Option ℕ}
    (ho : T.FactorOK s o) : tauOptL tab c x o = X.tauOpt F ws x o := by
  cases o with
  | none => rfl
  | some ω =>
      have hω := ho ω rfl
      have hL := env.tabOK.currentsVac s ω hω
      by_cases hE : ws.word x = []
      · rw [X.tauOpt_nil hE]
        simp only [tauOptL, env.emptyAt_eq hx, hE, decide_true, ↓reduceIte, addrsL, env.addrs,
          env.tabOK.letterOf_eq hω]
      rw [X.tauOpt_of_ne hE]
      simp only [tauOptL, env.emptyAt_eq hx, hE, decide_false, Bool.false_eq_true, ↓reduceIte, tauEL,
        ReplayTable.tauE, addrsL, env.addrs, env.tabOK.letterOf_eq hω, env.tr x hx _ hL, env.tabOK.transportLabel]

/-- Under an admissible environment, the table pair transition is that of the extraction. -/
theorem EnvOK.pairTransL_eq (env : EnvOK X tab c F ws pa cross) (fits : T.FuseFits X F ws cross) {x : ℕ}
    (hx : x ∈ cross) {fb fa : Option ℕ} (hb : T.FactorOK true fb) (ha : T.FactorOK false fa) :
    pairTransL tab c x fb fa = X.pairTransE F ws x fb fa := by
  have hob := fits.crossOld x hx
  have hb' := X.factorOK_crossF hb hob.1 hob.2
  simp only [pairTransL, ReplayTable.FoldedExtraction.pairTransE, env.crossFL_eq fits hx hb, env.idOptL_eq hb',
    env.tauOptL_eq hx ha, env.tauOptL_eq hx hb, env.idOptL_eq ha]

/-- Under an admissible environment, the table vacuum addresses are those of the extraction. -/
theorem EnvOK.vacAddrsL_eq (env : EnvOK X tab c F ws pa cross) {s : Bool} {o : Option ℕ} (ho : T.FactorOK s o) :
    vacAddrsL tab c o = X.vacAddrs F o := by
  cases o with
  | none => rfl
  | some ω => simp [vacAddrsL, ReplayTable.FoldedExtraction.vacAddrs, addrsL, env.addrs,
      env.tabOK.letterOf_eq (ho ω rfl)]

/-- **The rotation of a node, with the ledger of its scale**, is the rotation of the fusion. -/
theorem EnvOK.rotPayL_rep (env : EnvOK X tab c F ws pa cross) (fits : T.FuseFits X F ws cross)
    {lt : ScaleLedgers G k} (hlt : lt.Correct X val) {p : ℕ × Bool} (hp : pa (p.1, !p.2) ∈ cross)
    (rest : List (ℕ × Bool)) {q : PayL G k} {pay : NFPay K} (hq : PayRep val q pay)
    (hb : T.FactorOK true pay.fb) (ha : T.FactorOK false pay.fa) :
    PayRep val (rotPayL tab lt c p rest q) (X.rotPay F ws pa p rest pay) := by
  obtain ⟨h1, h2, h3, h4⟩ := hq
  have hx : c.pa (p.1, !p.2) ∈ cross := by rw [env.pa]; exact hp
  have hob := fits.crossOld _ hp
  have hb' := X.factorOK_crossF hb hob.1 hob.2
  have ha' := X.factorOK_crossF ha hob.1 hob.2
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [rotPayL, ReplayTable.FoldedExtraction.rotPay, h1, h2, h3]
    rw [env.crossFL_eq fits hx hb, env.crossFL_eq fits hx ha, env.pa, env.vacAddrsL_eq hb', env.vacAddrsL_eq ha',
      ← env.pa, env.pairTransL_eq fits hx hb ha, env.pa]
    simp [addrsL, env.addrs]
  · simp only [rotPayL, ReplayTable.FoldedExtraction.rotPay, h2]
    rw [env.crossFL_eq fits hx hb, env.pa]
  · simp only [rotPayL, ReplayTable.FoldedExtraction.rotPay, h3]
    rw [env.crossFL_eq fits hx ha, env.pa]
  · simp only [rotPayL, ReplayTable.FoldedExtraction.rotPay, map_mul, map_inv, h4, h2, h3]
    rw [env.tauL_eq val fits hlt hx hb, env.tauL_eq val fits hlt hx ha, env.pa]

/-- **A cap, with the ledger of its scale**, is the cap of the fusion. -/
theorem EnvOK.capPayL_rep (env : EnvOK X tab c F ws pa cross) (q' : ℕ × Bool)
    (L R : List (ℕ × Bool)) {q : PayL G k} {pay : NFPay K} (hq : PayRep val q pay) :
    PayRep val (capPayL tab c q' L R q) (ReplayTable.FoldedExtraction.capNFPay F pa q' L R pay) := by
  obtain ⟨h1, h2, h3, h4⟩ := hq
  refine ⟨?_, h2, h3, h4⟩
  simp only [capPayL, ReplayTable.FoldedExtraction.capNFPay, h1, addrsL, env.addrs, env.pa]

/-- The address of the flagged one-letter word of the current of a vacuum is that of the fusion. -/
theorem EnvOK.flagAddrL_eq (env : EnvOK X tab c F ws pa cross) {s : Bool} {ω : ℕ} (hω : ω ∈ T.vacua s) :
    flagAddrL tab c ω = F.letter (X.vacLetter ω) true := by
  simp only [flagAddrL, addrsL, env.addrs, env.tabOK.letterOf_eq hω]

/-- Under an admissible environment, the table vacuum join factor is that of the extraction. -/
theorem EnvOK.vjoinFL_eq (env : EnvOK X tab c F ws pa cross) {s : Bool} {ω : ℕ} (hω : ω ∈ T.vacua s)
    {o : Option ℕ} (ho : T.FactorOK s o) : vjoinFL tab ω o = X.vjoinF ω o := by
  cases o with
  | none => rfl
  | some ω₂ =>
      have h₂ := ho ω₂ rfl
      obtain ⟨hC, lC⟩ := X.productMem s ω₂ h₂ ω hω
      have hP : X.productLetter (X.vacLetter ω₂) (X.vacLetter ω) ∈ tab.currents := by
        rw [← lC]; exact env.tabOK.currentsVac s _ hC
      simp only [vjoinFL, ReplayTable.FoldedExtraction.vjoinF, env.tabOK.letterOf_eq h₂, env.tabOK.letterOf_eq hω,
        env.tabOK.prodL_eq (env.tabOK.currentsVac s ω₂ h₂) (env.tabOK.currentsVac s ω hω), env.tabOK.vacOf_eq hP]

/-- Under an admissible environment, the ledger of the vacuum join is its scale. -/
theorem EnvOK.vjoinLL_eq (env : EnvOK X tab c F ws pa cross) {lt : ScaleLedgers G k} (hlt : lt.Correct X val)
    {s : Bool} {ω : ℕ} (hω : ω ∈ T.vacua s) {o : Option ℕ} (ho : T.FactorOK s o) :
    val (vjoinLL tab lt ω o) = X.vjoinScale ω o := by
  cases o with
  | none => simp [vjoinLL, ReplayTable.FoldedExtraction.vjoinScale]
  | some ω₂ =>
      have h₂ := ho ω₂ rfl
      simp only [vjoinLL, ReplayTable.FoldedExtraction.vjoinScale, env.tabOK.letterOf_eq h₂,
        env.tabOK.letterOf_eq hω, hlt.adjoint s ω₂ h₂ ω hω]

/-- Under an admissible environment, the table vacuum join expression is that of the extraction. -/
theorem EnvOK.vjoinEL_eq (env : EnvOK X tab c F ws pa cross) {s : Bool} {ω : ℕ} (hω : ω ∈ T.vacua s)
    {o : Option ℕ} (ho : T.FactorOK s o) : vjoinEL tab c ω o = X.vjoinE F ω o := by
  cases o with
  | none => exact env.idOptL_eq (s := s) (fun _ e => (Option.some.inj e) ▸ hω)
  | some ω₂ =>
      have h₂ := ho ω₂ rfl
      have hL₂ := env.tabOK.currentsVac s ω₂ h₂
      have hL := env.tabOK.currentsVac s ω hω
      simp only [vjoinEL, ReplayTable.FoldedExtraction.vjoinE, addrsL, env.addrs, env.tabOK.letterOf_eq h₂,
        env.tabOK.letterOf_eq hω, env.tabOK.prodL_eq hL₂ hL, env.tabOK.prodA_eq hL₂ hL]

/-- Under an admissible environment, the table vacuum prepend factor is that of the extraction. -/
theorem EnvOK.vprependFL_eq (env : EnvOK X tab c F ws pa cross) (fits : T.FuseFits X F ws cross)
    {o : Option ℕ} {s : Bool} (ho : T.FactorOK s o) {fb fa : Option ℕ} (hb : T.FactorOK true fb)
    (ha : T.FactorOK false fa) : vprependFL tab c o s fb fa = X.vprependF F ws o s fb fa := by
  cases o with
  | none => rfl
  | some ω =>
      have hω := ho ω rfl
      cases s with
      | true =>
          show (vjoinFL tab ω fb, fa) = (X.vjoinF ω fb, fa)
          rw [env.vjoinFL_eq hω hb]
      | false =>
          show (crossFL tab c (flagAddrL tab c ω) fb, vjoinFL tab ω fa) =
            (X.crossF (ws.word (F.letter (X.vacLetter ω) true)) fb, X.vjoinF ω fa)
          rw [env.flagAddrL_eq hω, env.crossFL_eq fits (fits.crossLetter false ω hω) hb, env.vjoinFL_eq hω ha]

/-- Under an admissible environment, the table vacuum prepend expression is that of the extraction. -/
theorem EnvOK.vprependEL_eq (env : EnvOK X tab c F ws pa cross) (fits : T.FuseFits X F ws cross)
    {o : Option ℕ} {s : Bool} (ho : T.FactorOK s o) {fb fa : Option ℕ} (hb : T.FactorOK true fb)
    (ha : T.FactorOK false fa) : vprependEL tab c o s fb fa = X.vprependE F ws o s fb fa := by
  cases o with
  | none =>
      show Expr.tensor (idOptL tab c fb) (idOptL tab c fa) = .tensor (X.idOpt F fb) (X.idOpt F fa)
      rw [env.idOptL_eq hb, env.idOptL_eq ha]
  | some ω =>
      have hω := ho ω rfl
      cases s with
      | true =>
          show Expr.tensor (vjoinEL tab c ω fb) (idOptL tab c fa) = .tensor (X.vjoinE F ω fb) (X.idOpt F fa)
          rw [env.vjoinEL_eq hω hb, env.idOptL_eq ha]
      | false =>
          have hx := fits.crossLetter false ω hω
          have hob := fits.crossOld _ hx
          have hb' := X.factorOK_crossF hb hob.1 hob.2
          show Expr.comp (.tensor (idOptL tab c (crossFL tab c (flagAddrL tab c ω) fb)) (vjoinEL tab c ω fa))
              (.tensor (tauOptL tab c (flagAddrL tab c ω) fb) (idOptL tab c fa)) =
            .comp (.tensor (X.idOpt F (X.crossF (ws.word (F.letter (X.vacLetter ω) true)) fb)) (X.vjoinE F ω fa))
              (.tensor (X.tauOpt F ws (F.letter (X.vacLetter ω) true) fb) (X.idOpt F fa))
          rw [env.flagAddrL_eq hω, env.crossFL_eq fits hx hb, env.idOptL_eq hb', env.vjoinEL_eq hω ha,
            env.tauOptL_eq hx hb, env.idOptL_eq ha]

/-- Under an admissible environment, the ledger of the vacuum prepend is its scale. -/
theorem EnvOK.vprependLL_eq (env : EnvOK X tab c F ws pa cross) (fits : T.FuseFits X F ws cross)
    {lt : ScaleLedgers G k} (hlt : lt.Correct X val) {o : Option ℕ} {s : Bool} (ho : T.FactorOK s o)
    {fb fa : Option ℕ} (hb : T.FactorOK true fb) (ha : T.FactorOK false fa) :
    val (vprependLL tab lt c o s fb fa) = X.vprependScale F ws o s fb fa := by
  cases o with
  | none => exact map_one val
  | some ω =>
      have hω := ho ω rfl
      cases s with
      | true => exact env.vjoinLL_eq val hlt hω hb
      | false =>
          show val (tauL tab lt c (flagAddrL tab c ω) fb * vjoinLL tab lt ω fa) =
            X.tauScale (ws.word (F.letter (X.vacLetter ω) true)) fb * X.vjoinScale ω fa
          rw [map_mul, env.flagAddrL_eq hω, env.tauL_eq val fits hlt (fits.crossLetter false ω hω) hb,
            env.vjoinLL_eq val hlt hω ha]

/-- Under an admissible environment, the table vacuum normal form factors are those of the
extraction. -/
theorem EnvOK.vnormFL_eq (env : EnvOK X tab c F ws pa cross) (fits : T.FuseFits X F ws cross) :
    ∀ fs : List (Option ℕ × Bool), ReplayTable.FoldedExtraction.FactorsOK T fs →
      vnormFL tab c fs = X.vnormF F ws fs
  | [], _ => rfl
  | (o, s) :: fs, h => by
      have hfs : ReplayTable.FoldedExtraction.FactorsOK T fs := fun p hp => h p (List.mem_cons_of_mem _ hp)
      obtain ⟨hb, ha⟩ := X.factorOK_vnormF fits fs hfs
      show vprependFL tab c o s (vnormFL tab c fs).1 (vnormFL tab c fs).2 =
        X.vprependF F ws o s (X.vnormF F ws fs).1 (X.vnormF F ws fs).2
      rw [EnvOK.vnormFL_eq env fits fs hfs]
      exact env.vprependFL_eq fits (h (o, s) List.mem_cons_self) hb ha

/-- Under an admissible environment, the table vacuum normal form expression is that of the
extraction. -/
theorem EnvOK.vnormEL_eq (env : EnvOK X tab c F ws pa cross) (fits : T.FuseFits X F ws cross) :
    ∀ fs : List (Option ℕ × Bool), ReplayTable.FoldedExtraction.FactorsOK T fs →
      vnormEL tab c fs = X.vnormE F ws fs
  | [], _ => by simp only [vnormEL, ReplayTable.FoldedExtraction.vnormE, addrsL, env.addrs]
  | (o, s) :: fs, h => by
      have ho : T.FactorOK s o := h (o, s) List.mem_cons_self
      have hfs : ReplayTable.FoldedExtraction.FactorsOK T fs := fun p hp => h p (List.mem_cons_of_mem _ hp)
      obtain ⟨hb, ha⟩ := X.factorOK_vnormF fits fs hfs
      show Expr.comp (vprependEL tab c o s (vnormFL tab c fs).1 (vnormFL tab c fs).2)
          (.tensor (idOptL tab c o) (vnormEL tab c fs)) =
        .comp (X.vprependE F ws o s (X.vnormF F ws fs).1 (X.vnormF F ws fs).2)
          (.tensor (X.idOpt F o) (X.vnormE F ws fs))
      rw [env.vnormFL_eq fits fs hfs, env.vprependEL_eq fits ho hb ha, env.idOptL_eq ho,
        EnvOK.vnormEL_eq env fits fs hfs]

/-- Under an admissible environment, the ledger of the vacuum normal form is its scale. -/
theorem EnvOK.vnormLL_eq (env : EnvOK X tab c F ws pa cross) (fits : T.FuseFits X F ws cross)
    {lt : ScaleLedgers G k} (hlt : lt.Correct X val) :
    ∀ fs : List (Option ℕ × Bool), ReplayTable.FoldedExtraction.FactorsOK T fs →
      val (vnormLL tab lt c fs) = X.vnormScale F ws fs
  | [], _ => map_one val
  | (o, s) :: fs, h => by
      have ho : T.FactorOK s o := h (o, s) List.mem_cons_self
      have hfs : ReplayTable.FoldedExtraction.FactorsOK T fs := fun p hp => h p (List.mem_cons_of_mem _ hp)
      obtain ⟨hb, ha⟩ := X.factorOK_vnormF fits fs hfs
      show val (vprependLL tab lt c o s (vnormFL tab c fs).1 (vnormFL tab c fs).2 * vnormLL tab lt c fs) =
        X.vprependScale F ws o s (X.vnormF F ws fs).1 (X.vnormF F ws fs).2 * X.vnormScale F ws fs
      rw [map_mul, env.vnormFL_eq fits fs hfs, env.vprependLL_eq val fits hlt ho hb ha,
        EnvOK.vnormLL_eq env fits hlt fs hfs]

/-- **The juxtaposition of two nodes, with the ledger of its scale**, is the juxtaposition of the fusion. -/
theorem EnvOK.tensorPayL_rep (env : EnvOK X tab c F ws pa cross) (fits : T.FuseFits X F ws cross)
    {lt : ScaleLedgers G k} (hlt : lt.Correct X val) {q₁ q₂ : PayL G k} {pay₁ pay₂ : NFPay K}
    (hq₁ : PayRep val q₁ pay₁) (hq₂ : PayRep val q₂ pay₂) (hb₁ : T.FactorOK true pay₁.fb)
    (ha₁ : T.FactorOK false pay₁.fa) (hb₂ : T.FactorOK true pay₂.fb) (ha₂ : T.FactorOK false pay₂.fa) :
    PayRep val (tensorPayL tab lt c q₁ q₂) (X.tensorPay F ws pay₁ pay₂) := by
  obtain ⟨a₁, b₁, c₁, d₁⟩ := hq₁
  obtain ⟨a₂, b₂, c₂, d₂⟩ := hq₂
  have hL : ReplayTable.FoldedExtraction.FactorsOK T
      [(pay₁.fb, true), (pay₁.fa, false), (pay₂.fb, true), (pay₂.fa, false)] := by
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · exact hb₁
    · exact ha₁
    · exact hb₂
    · exact ha₂
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [tensorPayL, ReplayTable.FoldedExtraction.tensorPay, a₁, a₂, b₁, c₁, b₂, c₂]
    rw [env.vnormEL_eq fits _ hL]
  · simp only [tensorPayL, ReplayTable.FoldedExtraction.tensorPay, b₁, c₁, b₂, c₂]
    rw [env.vnormFL_eq fits _ hL]
  · simp only [tensorPayL, ReplayTable.FoldedExtraction.tensorPay, b₁, c₁, b₂, c₂]
    rw [env.vnormFL_eq fits _ hL]
  · simp only [tensorPayL, ReplayTable.FoldedExtraction.tensorPay, map_mul, map_inv, d₁, d₂, b₁, c₁, b₂, c₂]
    rw [env.vnormLL_eq val fits hlt _ hL]

/-- **The owner of a final payload** is the owner of the fusion. -/
theorem EnvOK.ownerRecipeL_eq (env : EnvOK X tab c F ws pa cross) {q : PayL G k} {pay : NFPay K}
    (hq : PayRep val q pay) (hb : T.FactorOK true pay.fb) (ha : T.FactorOK false pay.fa) :
    ownerRecipeL tab c q = X.ownerRecipe F pay := by
  obtain ⟨h1, h2, h3, -⟩ := hq
  simp only [ownerRecipeL, ReplayTable.FoldedExtraction.ownerRecipe, h1, h2, h3, env.vexprL_eq hb, env.vexprL_eq ha]

end Rep

end SymPlGH.Record.Direct.CoreProg
