module

public import SymPlGH.Even.Direct.Route.RouteVisitPositions
public import SymPlGH.Even.Direct.Route.RouteBentReads

/-!
# The codes of the selected output words of the nodes of the walk combine

Lemmas 14.36 and 14.37 (the positions of the letters are slot images of group
words, commuting with phi_kappa), (Lemmas 13.27 and 14.35).

At a node reached by the walk of the text from its root the codes of the positions of the letters of its output
selected word, read on the output letters of its expansion, combine under the operation (`routeVisit_posCodeOut`), so
do the codes of the selected letters of that word at the left lift of those letters (`routeVisit_outSel_slotsCombine`,
through `LiftedLetters.slotsCombine_orFirst`). Read through a map of the tuples commuting with the operation, codes that
combine still combine (`slotsCombine_comap`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open PlanarCounting.Statement (ExactFieldPresentation)

section Comap

variable {L : ExactFieldPresentation} {R : RecordDatum L} {q : ℕ} {hq : R.slotWidth ≤ q} {N N' : ℕ}
  {op : Fin q → Fin q → Fin q → Fin q}

/-- **Codes that combine combine when read through a map of the tuples commuting with the operation.** -/
theorem slotsCombine_comap {D : (Fin N → Fin q) → Prop} {s : (Fin N → Fin q) → SelWord R}
    (φ : (Fin N' → Fin q) → Fin N → Fin q)
    (hφ : ∀ a₁ a₂ a₃, φ (fun i => op (a₁ i) (a₂ i) (a₃ i)) = fun j => op (φ a₁ j) (φ a₂ j) (φ a₃ j))
    (h : SlotsCombine hq op D s) : SlotsCombine hq op (fun a => D (φ a)) (fun a => s (φ a)) := by
  intro a₁ a₂ a₃ d₁ d₂ d₃ j h₀ h₁ h₂ h₃
  have e := h (φ a₁) (φ a₂) (φ a₃) d₁ d₂ d₃ j (by rw [← hφ]; exact h₀) h₁ h₂ h₃
  have e₀ : s (φ fun i => op (a₁ i) (a₂ i) (a₃ i)) = s fun x => op (φ a₁ x) (φ a₂ x) (φ a₃ x) := by rw [hφ]
  rw [List.getElem_of_eq e₀]
  exact e

end Comap

end SymPlGH.Evaluation.Odd.Record

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Summation
open PlanarCounting.Statement (ExactFieldPresentation)

section Visits

attribute [local instance] Classical.propDecidable

variable {L : ExactFieldPresentation} {R R' : RecordDatum L} [R'.PrincipalReaders] {H : Type} [Group H]
  (T : LiftedLetters R' R.letters H) (laws : R'.Laws) (M : MoritaLines R' laws)
  (mat : ∀ k, Matrix (WordIdx T.dim (R.signature.output k)) (WordIdx T.dim (R.signature.input k)) L.K)
  (A : H → Matrix R'.Reg R'.Reg L.K) (act : H → R'.Perms → R'.Perms) {readers : Fin R.letters → ℕ}
  (hreaders : ∀ l a, R'.readerCount (T.lo l a) = readers a) (hpos : ∀ a, 0 < readers a)
  (hcount : ∀ x, 0 < R'.readerCount x) {q d : ℕ} (hq : R'.slotWidth ≤ q) (code : R'.Perms ↪ Fin d)
  (hr : ∀ a, R'.readerCount a ≤ d) (hrL : ∀ a, readers a ≤ d) {τ : H → Equiv.Perm (Σ s, Fin (R'.slots s))}
  (hτ : SlotTwist T A act readers hreaders τ) (X : CompressedExpansion R.signature) (ws : WordProgram)
  (wp : CExpr R.signature → List ℕ) (Asel : SymPlGH.Evaluation.Odd.Record.SelAlg R')
  (inProgram outP : CExpr R.signature → H)
  (hinP : ∀ (c : CExpr R.signature) {E : Σ u v, OExpr R.signature u v} {ps : List ℕ},
    CExpr.expandVars X ws c = some (E, ps) → inProgram c = wordPerm T.σ E.1)
  (houtP : ∀ (c : CExpr R.signature) {E : Σ u v, OExpr R.signature u v} {ps : List ℕ},
    CExpr.expandVars X ws c = some (E, ps) → outP c = wordPerm T.σ E.2.1)
  {c : CExpr R.signature} {e : OExpr R.signature [] []} {ps : List ℕ}
  (hE : CExpr.expandVars X ws c = some (⟨[], [], e⟩, ps)) (Φ : Finset R'.sorts)
  (π : Fin (Fintype.card (T.OccVar e (CExpr.selectOf X ws hE))) → Equiv.Perm R'.sorts)
  (hτπ : ∀ f x, (τ (occTwist T X ws outP hE M f) x).1 = π f x.1) (hπ : ∀ f s, π f s ∈ Φ ↔ s ∈ Φ)
  (G : Fin (Fintype.card (T.OccVar e (CExpr.selectOf X ws hE))) → Set R'.Perms)
  (hΦ : ∀ r, R'.letterSort (T.rdLetter e (CExpr.selectOf X ws hE) r) ∈ Φ) (words : List GroupWordNode)
  (hΦall : ∀ x, R'.letterSort x ∈ Φ) (hτΦ : ∀ t x, (τ t x).1 ∈ Φ ↔ x.1 ∈ Φ) {op : Fin q → Fin q → Fin q → Fin q}
  (hop : TwistOperation (R'.sortFrame hq Φ) op)
  (closed : hop.Closed (T.textLayout laws hq e (CExpr.selectOf X ws hE) Φ τ (occTwist T X ws outP hE M) π hτπ hπ G hΦ
    words))
  (dflt : (s : Fin (Fintype.card (T.RdVar e (CExpr.selectOf X ws hE)))) →
    Fin (R'.slots (R'.sortFrameSort Φ (R'.sortFrameCode Φ _ (hΦ s)))))

set_option hygiene false in
/-- The tuples of the text. -/
local notation "𝒵" => Fin (∑ j, LiftedLetters.textWidth T laws hq e (CExpr.selectOf X ws hE) j) → Fin q

variable (D : 𝒵 → Prop) (hD : PreservesRelation op D)
  (hDt : ∀ z, D z → T.TextDomain laws hq e (CExpr.selectOf X ws hE) Φ τ (occTwist T X ws outP hE M) π hτπ hπ G hΦ
    words z)
  (cz : 𝒵 → Fin ps.length → Fin d)
  (hdec : ∀ z, D z → Decodes (T.textWidth laws hq e (CExpr.selectOf X ws hE))
    (fun j => (RecordCodeLegs.ofSlots R' hq laws).kindBlocks code
      (T.liftKindAt 1 e (CExpr.selectOf X ws hE j)).kindIndex) (cz z) z)

set_option hygiene false in
/-- The leaves of the root read from the codes. -/
local notation "𝓁" => fun z => liftLeaf T code outP c (List.ofFn (cz z))
set_option hygiene false in
/-- The starts of the reader variables of the text. -/
local notation "𝓈" =>
  LiftedLetters.textStart T laws hq e (CExpr.selectOf X ws hE) Φ τ (occTwist T X ws outP hE M) π hτπ hπ G hΦ words dflt

variable (AL : 𝒵 → LiftSelAlg R.letters readers R'.Perms H (T.moveSel readers hreaders))
  (HoutL : (z : 𝒵) → CExpr R.signature → List (Fin d) → ℕ → H → (AL z).Sel → (AL z).Sel)
  (couponOutL : H → Fin R.signature.coupons → R'.Perms → TSel readers → TSel readers)
  (couponLetters : ∀ ρ k g (tu : TSel readers), tu.letters = R.signature.input k →
    (couponOutL ρ k g tu).letters = R.signature.output k)
  (O : 𝒵 → ℕ → Asel.Sel) (Qo : CExpr R.signature → Asel.Sel → Prop)
  (Q : (z : 𝒵) → H → CExpr R.signature → List (Fin d) → ℕ → (AL z).Sel → Prop)
  (hQc : ∀ z, D z → ∀ (ρ : H) (f g : CExpr R.signature) (y : List (Fin d)) (off : ℕ) (σ : (AL z).Sel),
    Q z ρ (.comp f g) y off σ → Q z ρ f (y.take (nVars f)) off σ ∧
      Q z ρ g (y.drop (nVars f)) (off + nWord f)
        (outOL code act inProgram outP ws (AL z) (HoutL z) f (y.take (nVars f)) off ρ σ))
  (hQt : ∀ z, D z → ∀ (ρ : H) (f g : CExpr R.signature) (y : List (Fin d)) (off : ℕ) (σ : (AL z).Sel),
    Q z ρ (.tensor f g) y off σ →
      Q z (permLift (outP g) ρ) f (y.take (nVars f)) off ((AL z).move (topCL code act inProgram outP g (y.drop (nVars f)) ρ)
        (permLift (inProgram f) (permLift (outP g) ρ)) ((AL z).take (inLen ws f) σ)) ∧
      Q z ρ g (y.drop (nVars f)) (off + nWord f) ((AL z).drop (inLen ws f) σ))
  (hQ1 : ∀ z, D z → ∀ (ρ : H) (c : CExpr R.signature) (y : List (Fin d)) (off : ℕ) (σ : (AL z).Sel),
    Q z ρ c y off σ → Q z ρ c y off ((AL z).move 1 (permLift (inProgram c) ρ) σ))
  (hact1 : ∀ t, act t 1 = 1)
  (hwb : ∀ c : CExpr R.signature, IsWordNode c → ∀ {E : Σ u v, OExpr R.signature u v} {ps : List ℕ},
    CExpr.expandVars X ws c = some (E, ps) → ∀ p ∈ wp c, p < SymPlGH.Evaluation.Odd.Record.Expr.arity E.2.2)
  (hout : ∀ z, D z → ∀ c : CExpr R.signature, IsLeafC c → ∀ {E : Σ u v, OExpr R.signature u v} {ps : List ℕ},
    CExpr.expandVars X ws c = some (E, ps) → ∀ (ρ : H) (y : List (Fin d)) (off : ℕ) (σ : (AL z).Sel)
      (ℓ : SymPlGH.Evaluation.Odd.Record.Expr.Labels R'.Perms readers E.2.2), Q z ρ c y off σ →
      R'.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat A act readers ρ E.2.2 ℓ →
      Agrees code hrL E.2.2 ℓ ps y → OracleFits wp Asel (O z) Qo c off →
      Agrees code hrL E.2.2 ℓ (wordCoords ws X wp c) (oracleTurns hr Asel (O z) c off) →
      ((AL z).den σ).map Sigma.fst = E.1 →
      (AL z).den (HoutL z c y off ρ σ) = T.outSelL readers hreaders couponOutL ρ E.2.2 ℓ ((AL z).den σ))
  (hcoup : ∀ (ρ : H) (k : Fin R.signature.coupons)
    (ℓ : 𝒵 → SymPlGH.Evaluation.Odd.Record.Expr.Labels R'.Perms readers
      (SymPlGH.Evaluation.Odd.Record.Expr.coupon (S := R.signature) k)), CExpr.CouponOccurs X ws c k →
    PosNodes T hreaders couponOutL τ 𝓁 𝓈 D ρ (SymPlGH.Evaluation.Odd.Record.Expr.coupon k) ℓ)
  (hnat : ∀ c : CExpr R.signature, IsLeafC c → (∀ k, c ≠ .occ k) → ∀ {E : Σ u v, OExpr R.signature u v}
    {ps : List ℕ}, CExpr.expandVars X ws c = some (E, ps) → CouponsAll (NaturalAll T A laws mat) E.2.2)
  (hunt : ∀ c : CExpr R.signature, IsLeafC c → (∀ k, c ≠ .occ k) → ∀ {E : Σ u v, OExpr R.signature u v}
    {ps : List ℕ}, CExpr.expandVars X ws c = some (E, ps) → SymPlGH.Evaluation.Odd.Record.Expr.Untwisted T.σ E.2.2)
  (off₀ : ℕ) (σ₀ : ∀ z, (AL z).Sel) (hQ₀ : ∀ z, D z → Q z 1 c (List.ofFn (cz z)) off₀ (σ₀ z))
  (hden₀ : ∀ z, D z → ((AL z).den (σ₀ z)).map Sigma.fst = [])
  (hfit₀ : ∀ z, D z → OracleFits wp Asel (O z) Qo c off₀)
  (ℓ₀ : 𝒵 → SymPlGH.Evaluation.Odd.Record.Expr.Labels R'.Perms readers e)
  (hℓ₀ : ∀ z, D z → R'.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat A act readers 1 e (ℓ₀ z) ∧
    Agrees code hrL e (ℓ₀ z) ps (List.ofFn (cz z)) ∧
    Agrees code hrL e (ℓ₀ z) (wordCoords ws X wp c) (oracleTurns hr Asel (O z) c off₀))
  (sv : ℕ → ℕ) (Wm : ℕ → FreeGroup ℕ) (lit : ℕ → Option (Σ a : Fin R'.letters, Fin (R'.readerCount a)))
  (refOK : ℕ → Prop)
  (htv : ∀ z, D z → TurnValuesAtK refOK (fun j => T.kindAt 1 e j) (wordCoords ws X wp c) ps sv
    (fun m => listValue τ 𝓁 z (Wm m)) lit (List.ofFn (cz z)) (oracleTurns hr Asel (O z) c off₀))
  (hrail : ∀ m (hm : m < (wordCoords ws X wp c).length), lit m = none → ¬ refOK m →
    ∃ p : FreeGroup ℕ × (Fin (Fintype.card (T.RdVar e (CExpr.selectOf X ws hE))) ⊕ Σ s, Fin (R'.slots s)),
      ∀ z, D z → ∀ (t : Fin d) (x : Fin R'.letters) (i : Fin (R'.readerCount x)),
        (oracleTurns hr Asel (O z) c off₀)[m]? = some t → T.kindAt 1 e (wordCoords ws X wp c)[m] = .reader x →
          t.val = i.val → (⟨R'.letterSort x, R'.readerSlot x i⟩ : Σ s, Fin (R'.slots s)) =
            listValue τ 𝓁 z p.1 (p.2.elim (𝓈 z) id))
  (hcover : ∀ j, j < SymPlGH.Evaluation.Odd.Record.Expr.arity e →
    (j ∈ ps ∨ j ∈ wordCoords ws X wp c) ∨ T.FreeCoord laws mat A 1 e j)
  (carries : Fin R.signature.coupons → Bool) (island : CExpr R.signature → Bool)


include hcount hτ hinP houtP hDt hdec couponLetters hact1 hcoup hnat hunt hQ₀ hden₀ hfit₀ hℓ₀ htv hrail hcover hD hΦall
  hτΦ closed hQc hQt hQ1 hwb hout in
/-- **The codes of the selected letters of the output of a node reached by the walk combine**
(Lemmas 14.35, 14.36 and 14.37): read on the output letters of its expansion at their left lift,
from the combination of the
codes of their positions (`routeVisit_posCodeOut`, `LiftedLetters.slotsCombine_orFirst`). -/
theorem routeVisit_outSel_slotsCombine {S' : CouponSignature R.letters}
    {v : RowVisit R.signature H 𝒵 (fun z => (AL z).Sel) d}
    (hv : RowVisits code act inProgram outP ws AL HoutL carries island ⟨c, off₀, 1, fun z => List.ofFn (cz z), σ₀⟩ v)
    {E : Σ u v, OExpr R.signature u v} {ps' : List ℕ} (hE' : CExpr.expandVars X ws v.node = some (E, ps')) :
    SlotsCombine hq op D (fun z => T.selWord readers hreaders
      (TSel.orFirst hpos E.2.1 (v.outSel readers code act inProgram outP ws AL HoutL z)) (leftLift T.σ E.2.1 v.ρ)) :=
  T.slotsCombine_orFirst (S := S') hreaders hq op D hpos E.2.1 (leftLift T.σ E.2.1 v.ρ)
    (fun z => v.outSel readers code act inProgram outP ws AL HoutL z)
    (routeVisit_posCodeOut (T := T) (laws := laws) (M := M) (mat := mat) (A := A) (act := act)
      (hreaders := hreaders) (hpos := hpos) (hcount := hcount) (hq := hq) (code := code) (hr := hr) (hrL := hrL)
      (hτ := hτ) (X := X) (ws := ws) (wp := wp) (Asel := Asel) (inProgram := inProgram) (outP := outP) (hinP := hinP)
      (houtP := houtP) (hE := hE) (Φ := Φ) (π := π) (hτπ := hτπ) (hπ := hπ) (G := G) (hΦ := hΦ) (words := words)
      (hΦall := hΦall) (hτΦ := hτΦ) (hop := hop) (closed := closed) (dflt := dflt) (D := D) (hD := hD) (hDt := hDt)
      (cz := cz) (hdec := hdec) (AL := AL) (HoutL := HoutL) (couponOutL := couponOutL) (couponLetters := couponLetters)
      (O := O) (Qo := Qo) (Q := Q) (hQc := hQc) (hQt := hQt) (hQ1 := hQ1) (hact1 := hact1) (hwb := hwb) (hout := hout)
      (hcoup := hcoup) (hnat := hnat)
      (hunt := hunt) (off₀ := off₀) (σ₀ := σ₀) (hQ₀ := hQ₀) (hden₀ := hden₀)
      (hfit₀ := hfit₀) (ℓ₀ := ℓ₀) (hℓ₀ := hℓ₀) (sv := sv) (Wm := Wm) (lit := lit) (refOK := refOK) (htv := htv)
      (hrail := hrail) (hcover := hcover) (carries := carries) (island := island) (S' := S') hv hE').2

end Visits

end SymPlGH.Record.Direct
