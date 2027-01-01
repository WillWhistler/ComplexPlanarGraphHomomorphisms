module

public import SymPlGH.Even.Direct.Route.RouteVisitPositions
public import SymPlGH.Evaluation.Odd.Record.Row.RowWalkCongruence

/-!
# The readings of the nodes of the walk are label congruences at the route

Lemma 14.36 (in its proof the position of a letter is the slot image of a group word, which commutes with phi_kappa,
so equality of its values is a congruence; at a local map the readings at the local legs are positions and lists,
whose fibres are computed in the same way), with Lemma 12.4.

At the walk of the text from its root, read at any islands, the readings of a node are label congruences on the domain:

* `routeRoot_turns_congruent`: the turns of the oracle at the root, legs of its labellings at reader coordinates whose
  codes combine under the operation (`routeRoot_labelled`, `commutingLegs_congruent`);
* `routeVisit_turns_congruent`: the turns at every node reached by the walk, a segment of those of the root
  (`RowVisits.turns_eq`);
* `routeVisit_y_congruent`: the codes of the variables of every node, codes of fixed variables of the root, which
  decode their blocks (`labelCongruence_decodes`);
* `routeVisit_outSel_congruent`, `routeVisit_inSel_congruent`: the letters of the selected output and input words of
  every node, whose position codes combine under the operation (`routeVisit_posCodeOut`, `routeVisit_posCodeIn`,
  through `selEntries_congruent`);
* `routeVisit_selWord_congruent`, `routeVisit_inLetter_congruent`: the letters of the words of the datum read off them
  at a fixed lift (`selWordEntries_congruent`), in particular the input letter of a node with one input letter;
* `routeVisit_length_y`: the codes of every node have the length of its variables.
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
    CExpr.CouponOccurs X ws c k →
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


include hcount hDt hdec hℓ₀ htv hrail hcover hτ houtP hτΦ hD closed hΦall hwb dflt AL σ₀ in
/-- **The turns of the oracle at the root are label congruences** (Lemmas 12.4 and 14.36): a turn is the leg of the
labelling of the root at a reader coordinate (`htv`), not fixed by consistency, whose code combines under the
operation (`routeRoot_labelled`). -/
theorem routeRoot_turns_congruent (m : ℕ) :
    SymPlGH.Core.LabelCongruence op D fun z => (oracleTurns hr Asel (O z) c off₀)[m]? := by
  have h₀ := routeRoot_labelled (T := T) (laws := laws) (M := M) (mat := mat) (A := A) (act := act)
    (hreaders := hreaders) (hcount := hcount) (hq := hq) (code := code) (hr := hr) (hrL := hrL) (hτ := hτ) (X := X)
    (ws := ws) (wp := wp) (Asel := Asel) (outP := outP) (houtP := houtP) (hE := hE) (Φ := Φ) (π := π) (hτπ := hτπ)
    (hπ := hπ) (G := G) (hΦ := hΦ) (words := words) (hΦall := hΦall) (hτΦ := hτΦ) (hop := hop) (closed := closed)
    (dflt := dflt) (D := D) (hD := hD) (hDt := hDt) (cz := cz) (hdec := hdec) (AL := AL) (O := O) (hwb := hwb)
    (off₀ := off₀) (σ₀ := σ₀) (ℓ₀ := ℓ₀) (hℓ₀ := hℓ₀) (sv := sv) (Wm := Wm) (lit := lit) (refOK := refOK) (htv := htv)
    (hrail := hrail) (hcover := hcover)
  unfold RowVisit.Labelled NodeLabelled at h₀
  obtain ⟨E, ps', hE', ℓ, hℓ, hcomm⟩ := h₀
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (hE.symm.trans hE'))
  by_cases hm : m < (wordCoords ws X wp c).length
  · have hj : (wordCoords ws X wp c)[m] < SymPlGH.Evaluation.Odd.Record.Expr.arity e :=
      wordCoords_lt ws hwb c hE _ (List.getElem_mem hm)
    have hturn : ∀ z, D z → (oracleTurns hr Asel (O z) c off₀)[m]? =
        (SymPlGH.Evaluation.Odd.Record.Expr.encode code hrL e (ℓ z))[(wordCoords ws X wp c)[m]]? := by
      intro z hz
      have hag := (hℓ z hz).2.2
      have hlen := (List.forall₂_iff_get.mp hag).1
      have h1 := (List.forall₂_iff_get.mp hag).2 m hm (by rw [← hlen]; exact hm)
      simp only [List.get_eq_getElem] at h1
      rw [h1, List.getElem?_eq_getElem (by rw [← hlen]; exact hm)]
    intro a b c' a' b' c'' ha hb hc ha' hb' hc' e₁ e₂ e₃
    obtain ⟨-, x, -, -, hx, -⟩ := (htv a ha).2 m hm
    have hnf : ¬ T.FreeCoord laws mat A 1 e (wordCoords ws X wp c)[m] := fun hf => by
      have h := LiftedLetters.kindAt_eq_perm_of_freeCoord T 1 e _ hf
      have hx' : T.kindAt 1 e (wordCoords ws X wp c)[m] = .reader x := hx
      rw [hx'] at h
      cases h
    exact labelCongruence_congr hD hturn (commutingLegs_congruent T hcomm hD hj hnf) a b c' a' b' c'' ha hb hc ha'
      hb' hc' e₁ e₂ e₃
  · refine labelCongruence_congr hD (g := fun _ => (none : Option (Fin d))) (fun z hz => ?_)
      (labelCongruence_const none)
    have hlen : (wordCoords ws X wp c).length = (oracleTurns hr Asel (O z) c off₀).length :=
      (List.forall₂_iff_get.mp (hℓ z hz).2.2).1
    exact List.getElem?_eq_none (by omega)

include hD in
/-- **The letters of a selected word whose position codes combine under the operation are label congruences**
(Lemmas 12.4 and 14.36): on the domain its letters are fixed, and a letter is determined by the code of its
position. -/
theorem selEntries_congruent {S' : CouponSignature R.letters} (u : List (Fin R.letters)) (l : H)
    (sel : 𝒵 → TSel readers) (hlet : ∀ z, D z → TSel.letters (sel z) = u)
    (hcomb : ∀ z₁ z₂ z₃, D z₁ → D z₂ → D z₃ → ∀ j,
      posCode hq (T.word u l) (T.posOfReads hreaders u l (SymPlGH.Evaluation.Odd.Record.Expr.selReadsLabelsOn (S := S')
        u (TSel.orFirst hpos u (sel fun x => op (z₁ x) (z₂ x) (z₃ x))) (TSel.letters_orFirst hpos u _))) j =
      op (posCode hq (T.word u l) (T.posOfReads hreaders u l (SymPlGH.Evaluation.Odd.Record.Expr.selReadsLabelsOn
            (S := S') u (TSel.orFirst hpos u (sel z₁)) (TSel.letters_orFirst hpos u _))) j)
        (posCode hq (T.word u l) (T.posOfReads hreaders u l (SymPlGH.Evaluation.Odd.Record.Expr.selReadsLabelsOn
            (S := S') u (TSel.orFirst hpos u (sel z₂)) (TSel.letters_orFirst hpos u _))) j)
        (posCode hq (T.word u l) (T.posOfReads hreaders u l (SymPlGH.Evaluation.Odd.Record.Expr.selReadsLabelsOn
            (S := S') u (TSel.orFirst hpos u (sel z₃)) (TSel.letters_orFirst hpos u _))) j))
    (j : ℕ) : SymPlGH.Core.LabelCongruence op D fun z => (sel z)[j]? := by
  have hlen : ∀ z, D z → (sel z).length = u.length := by
    intro z hz
    have := congrArg List.length (hlet z hz)
    simpa [TSel.letters] using this
  by_cases hin : j < u.length
  · have hidx : j < (T.word u l).length := by
      rw [T.length_word]
      exact hin
    have hor : ∀ z, D z → TSel.orFirst hpos u (sel z) = sel z := fun z hz => TSel.orFirst_of_letters hpos (hlet z hz)
    have hpc : ∀ z z', (TSel.orFirst hpos u (sel z))[j]? = (TSel.orFirst hpos u (sel z'))[j]? ↔
        posCode hq (T.word u l) (T.posOfReads hreaders u l (SymPlGH.Evaluation.Odd.Record.Expr.selReadsLabelsOn
          (S := S') u (TSel.orFirst hpos u (sel z)) (TSel.letters_orFirst hpos u _))) ⟨j, hidx⟩ =
        posCode hq (T.word u l) (T.posOfReads hreaders u l (SymPlGH.Evaluation.Odd.Record.Expr.selReadsLabelsOn
          (S := S') u (TSel.orFirst hpos u (sel z')) (TSel.letters_orFirst hpos u _))) ⟨j, hidx⟩ := by
      intro z z'
      rw [← T.posOfReads_selReadsLabels_eq_iff (S := S') hreaders l (TSel.letters_orFirst hpos u (sel z))
        (TSel.letters_orFirst hpos u (sel z')) ⟨j, hidx⟩]
      constructor
      · intro e'
        unfold posCode
        rw [e']
      · intro e'
        unfold posCode at e'
        have e'' := R'.globalSlot_injective (Fin.castLE_injective hq e')
        exact Fin.ext (by
          simpa only [R'.readerSlot_val] using congrArg Fin.val (eq_of_heq (Sigma.mk.inj_iff.mp e'').2))
    intro a b c' a' b' c'' ha hb hc ha' hb' hc' e₁ e₂ e₃
    have hD₁ : D (SymPlGH.Core.tupleTernaryOperation op a b c') := hD a b c' ha hb hc
    have hD₂ : D (SymPlGH.Core.tupleTernaryOperation op a' b' c'') := hD a' b' c'' ha' hb' hc'
    simp only at e₁ e₂ e₃ ⊢
    rw [← hor _ hD₁, ← hor _ hD₂, hpc]
    have p₁ := (hpc a a').mp (by rw [hor a ha, hor a' ha']; exact e₁)
    have p₂ := (hpc b b').mp (by rw [hor b hb, hor b' hb']; exact e₂)
    have p₃ := (hpc c' c'').mp (by rw [hor c' hc, hor c'' hc']; exact e₃)
    refine (hcomb a b c' ha hb hc ⟨j, hidx⟩).trans ?_
    rw [p₁, p₂, p₃]
    exact (hcomb a' b' c'' ha' hb' hc' ⟨j, hidx⟩).symm
  · refine labelCongruence_congr hD (g := fun _ => none) (fun z hz => ?_) (labelCongruence_const none)
    exact List.getElem?_eq_none (by rw [hlen z hz]; omega)

include hpos hcount hτ hinP houtP hDt hdec couponLetters hact1 hcoup hnat hunt hQ₀ hden₀ hfit₀ hℓ₀ htv hrail hcover hD
  hΦall hτΦ closed hQc hQt hQ1 hwb hout in
/-- **The letters of the selected output word of every node reached by the walk are label congruences**
(Lemmas 12.4 and 14.36): on the domain the letters of the word are those of the output of the expansion, and a
letter is determined by the code of its position, which combines under the operation (`routeVisit_posCodeOut`). -/
theorem routeVisit_outSel_congruent {S' : CouponSignature R.letters}
    {v : RowVisit R.signature H 𝒵 (fun z => (AL z).Sel) d}
    (hv : RowVisits code act inProgram outP ws AL HoutL carries island ⟨c, off₀, 1, fun z => List.ofFn (cz z), σ₀⟩ v)
    {E : Σ u v, OExpr R.signature u v} {ps' : List ℕ} (hE' : CExpr.expandVars X ws v.node = some (E, ps')) (j : ℕ) :
    SymPlGH.Core.LabelCongruence op D fun z => (v.outSel readers code act inProgram outP ws AL HoutL z)[j]? := by
  obtain ⟨hlet, hcomb⟩ := routeVisit_posCodeOut (T := T) (laws := laws) (M := M) (mat := mat) (A := A) (act := act)
    (hreaders := hreaders) (hpos := hpos) (hcount := hcount) (hq := hq) (code := code) (hr := hr) (hrL := hrL)
    (hτ := hτ) (X := X) (ws := ws) (wp := wp) (Asel := Asel) (inProgram := inProgram) (outP := outP) (hinP := hinP)
    (houtP := houtP) (hE := hE) (Φ := Φ) (π := π) (hτπ := hτπ) (hπ := hπ) (G := G) (hΦ := hΦ) (words := words)
    (hΦall := hΦall) (hτΦ := hτΦ) (hop := hop) (closed := closed) (dflt := dflt) (D := D) (hD := hD) (hDt := hDt)
    (cz := cz) (hdec := hdec) (AL := AL) (HoutL := HoutL) (couponOutL := couponOutL) (couponLetters := couponLetters)
    (O := O) (Qo := Qo) (Q := Q) (hQc := hQc) (hQt := hQt) (hQ1 := hQ1) (hact1 := hact1) (hwb := hwb) (hout := hout)
    (hcoup := hcoup) (hnat := hnat) (hunt := hunt) (off₀ := off₀) (σ₀ := σ₀) (hQ₀ := hQ₀) (hden₀ := hden₀)
    (hfit₀ := hfit₀) (ℓ₀ := ℓ₀) (hℓ₀ := hℓ₀) (sv := sv) (Wm := Wm) (lit := lit) (refOK := refOK) (htv := htv)
    (hrail := hrail) (hcover := hcover) (carries := carries) (island := island) (S' := S') hv hE'
  exact selEntries_congruent (T := T) (laws := laws) (hq := hq) (X := X) (ws := ws) (hE := hE) (hreaders := hreaders)
    (hpos := hpos) (D := D) (hD := hD) (S' := S')
    E.2.1 (leftLift T.σ E.2.1 v.ρ) (fun z => v.outSel readers code act inProgram outP ws AL HoutL z) hlet hcomb j

include hpos hcount hτ hinP houtP hDt hdec couponLetters hact1 hcoup hnat hunt hQ₀ hden₀ hfit₀ hℓ₀ htv hrail hcover hD
  hΦall hτΦ closed hQc hQt hQ1 hwb hout in
/-- **The letters of the input selected word of every node reached by the walk are label congruences**
(Lemmas 12.4 and 14.36): on the domain the letters of the word are those of the input of the expansion, and a letter
is determined by the code of its position, which combines under the operation (`routeVisit_posCodeIn`). -/
theorem routeVisit_inSel_congruent {S' : CouponSignature R.letters}
    {v : RowVisit R.signature H 𝒵 (fun z => (AL z).Sel) d}
    (hv : RowVisits code act inProgram outP ws AL HoutL carries island ⟨c, off₀, 1, fun z => List.ofFn (cz z), σ₀⟩ v)
    {E : Σ u v, OExpr R.signature u v} {ps' : List ℕ} (hE' : CExpr.expandVars X ws v.node = some (E, ps')) (j : ℕ) :
    SymPlGH.Core.LabelCongruence op D fun z => ((AL z).den (v.σ z))[j]? := by
  obtain ⟨hlet, hcomb⟩ := routeVisit_posCodeIn (T := T) (laws := laws) (M := M) (mat := mat) (A := A) (act := act)
    (hreaders := hreaders) (hpos := hpos) (hcount := hcount) (hq := hq) (code := code) (hr := hr) (hrL := hrL)
    (hτ := hτ) (X := X) (ws := ws) (wp := wp) (Asel := Asel) (inProgram := inProgram) (outP := outP) (hinP := hinP)
    (houtP := houtP) (hE := hE) (Φ := Φ) (π := π) (hτπ := hτπ) (hπ := hπ) (G := G) (hΦ := hΦ) (words := words)
    (hΦall := hΦall) (hτΦ := hτΦ) (hop := hop) (closed := closed) (dflt := dflt) (D := D) (hD := hD) (hDt := hDt)
    (cz := cz) (hdec := hdec) (AL := AL) (HoutL := HoutL) (couponOutL := couponOutL) (couponLetters := couponLetters)
    (O := O) (Qo := Qo) (Q := Q) (hQc := hQc) (hQt := hQt) (hQ1 := hQ1) (hact1 := hact1) (hwb := hwb) (hout := hout)
    (hcoup := hcoup) (hnat := hnat) (hunt := hunt) (off₀ := off₀) (σ₀ := σ₀) (hQ₀ := hQ₀) (hden₀ := hden₀)
    (hfit₀ := hfit₀) (ℓ₀ := ℓ₀) (hℓ₀ := hℓ₀) (sv := sv) (Wm := Wm) (lit := lit) (refOK := refOK) (htv := htv)
    (hrail := hrail) (hcover := hcover) (carries := carries) (island := island) (S' := S') hv hE'
  exact selEntries_congruent (T := T) (laws := laws) (hq := hq) (X := X) (ws := ws) (hE := hE) (hreaders := hreaders)
    (hpos := hpos) (D := D) (hD := hD) (S' := S')
    E.1 (leftLift T.σ E.1 v.ρ) (fun z => (AL z).den (v.σ z)) hlet hcomb j

end Visits

end SymPlGH.Record.Direct
