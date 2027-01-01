module

public import SymPlGH.Even.Direct.Route.RouteVisitPositions

/-!
# The labels of the root at the route are label congruences

Lemma 14.36 (the root definition reads the top label of the root),
Section 13, with the quotient lemma (Lemma 12.4).

The slot permutation of the top label of the root, read from the codes of a point of the domain, is the stored list
of the root word at the leaves (`routeRoot_listValue`), so the image of a slot of a sort of the frame under it is the
value at the lists of a fixed free word, whose codes combine under the operation (`slotCode_combine`). So every label
of the root is a label congruence on the domain (`routeRoot_label_congruent`, the field `rootCong` of the fold).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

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
      (SymPlGH.Evaluation.Odd.Record.Expr.coupon (S := R.signature) k)),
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


include hτ hinP houtP hunt hDt hdec hD closed hτΦ dflt in
/-- **The labels of the root are label congruences on the domain** (Lemma 14.36; the field `rootCong` of the
fold): the label `i` of the root is the label of the image of the global slot `i` under the top label of the root,
the value at the lists of the root word (`routeRoot_listValue`), whose code combines under the operation when the
slot is of a sort of the frame (`slotCode_combine`). -/
theorem routeRoot_label_congruent {r : ℕ} (hqr : q ≤ r) (dfl : Fin r)
    (hΦslot : ∀ i : Fin R'.slotWidth, (slotOf R' i).1 ∈ Φ) (i : Fin R'.slotWidth) :
    SymPlGH.Core.LabelCongruence op D
      (fun z => (rootLabels hq hqr (topCL code act inProgram outP c (List.ofFn (cz z)) 1)).getD i dfl) := by
  have hleaf := fun z (hz : D z) => textLeaves_liftLeaf T X ws outP houtP hE code M hq Φ τ hτΦ π hτπ hπ G hΦ words
    (hdec z hz) (hDt z hz)
  have hval : ∀ z, D z → (rootLabels hq hqr (topCL code act inProgram outP c (List.ofFn (cz z)) 1)).getD i dfl =
      slotLabel hq hqr (listValue τ (𝓁) z (CExpr.rootListAt c FreeGroup.of 0) (slotOf R' i)) := by
    intro z hz
    rw [routeRoot_listValue T laws A act hreaders hq code hτ X ws inProgram outP hinP houtP hE D cz hunt z hz, rootLabels,
      List.getD_eq_getElem _ _ (by simp), List.getElem_ofFn]
  have hΦp : ∀ z, D z → (listValue τ (𝓁) z (CExpr.rootListAt c FreeGroup.of 0)
      ((Sum.inr (slotOf R' i) : Fin (Fintype.card (T.RdVar e (CExpr.selectOf X ws hE))) ⊕ _).elim
        (T.textStart laws hq e (CExpr.selectOf X ws hE) Φ τ (occTwist T X ws outP hE M) π hτπ hπ G hΦ words dflt z)
        id)).1 ∈ Φ := by
    intro z hz
    obtain ⟨-, -, g, -, -, hocc, hoff⟩ := hleaf z hz
    exact (T.listValue_keepSorts e (CExpr.selectOf X ws hE) Φ τ (occTwist T X ws outP hE M) π hτπ hπ hτ.one (𝓁) z g
      hocc hoff _ _).mpr (hΦslot i)
  have hcomb := T.slotCode_combine laws hq e (CExpr.selectOf X ws hE) Φ τ (occTwist T X ws outP hE M) π hτπ hπ G hΦ
    words hτ.one hop closed dflt D hD (𝓁) hleaf (CExpr.rootListAt c FreeGroup.of 0, Sum.inr (slotOf R' i)) hΦp
  intro a b c' a' b' c'' ha hb hc ha' hb' hc' e₁ e₂ e₃
  have hD₁ : D (SymPlGH.Core.tupleTernaryOperation op a b c') := hD a b c' ha hb hc
  have hD₂ : D (SymPlGH.Core.tupleTernaryOperation op a' b' c'') := hD a' b' c'' ha' hb' hc'
  simp only at e₁ e₂ e₃ ⊢
  rw [hval a ha, hval a' ha'] at e₁
  rw [hval b hb, hval b' hb'] at e₂
  rw [hval c' hc, hval c'' hc'] at e₃
  rw [hval _ hD₁, hval _ hD₂]
  have k₁ := Fin.castLE_injective hqr e₁
  have k₂ := Fin.castLE_injective hqr e₂
  have k₃ := Fin.castLE_injective hqr e₃
  unfold slotLabel
  congr 1
  refine (hcomb a b c' ha hb hc).trans ?_
  refine Eq.trans ?_ (hcomb a' b' c'' ha' hb' hc').symm
  simp only [Sum.elim_inr, id] at k₁ k₂ k₃ ⊢
  rw [k₁, k₂, k₃]

end Visits

end SymPlGH.Record.Direct
