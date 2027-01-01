module

public import SymPlGH.Evaluation.Odd.Record.Row.RowVisitCodes

/-!
# The codes of the positions of the outputs of the leaves at their inputs

Lemmas 12.9 and 15.23, read in the labelled frame of Lemmas 13.25 and 13.27.

When the root of the walk reads its input at positions of the text, every leaf reached by the walk reads its input at
positions (`rowVisits_positions`), and the output of its handle at that input is at positions
(`hleafP`). So on a preserved domain read by the layout of the text the codes of the positions of the output of the
handle at the input of the leaf combine under the operation (`RowVisit.posCode_leafOut_combine`; the output selected
word of `posCode_output_combine` reads the handle at the input moved by `1`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Record.Direct (CExpr CompressedExpansion OExpr WordProgram TwistOperation GroupWordNode)

attribute [local instance] Classical.propDecidable

namespace RowVisit


variable {L : ExactFieldPresentation} {R : RecordDatum L} [R.PrincipalReaders] {n : ℕ} {S : CouponSignature n}
    {H : Type} [Group H]
  (T : LiftedLetters R n H) (laws : R.Laws) {q : ℕ} (hq : R.slotWidth ≤ q) (e : Expr S [] []) {m : ℕ}
  (sel : Fin m ↪ Fin (Expr.arity e)) (Φ : Finset R.sorts) (τ : H → Equiv.Perm (Σ s, Fin (R.slots s)))
  (tw : Fin (Fintype.card (T.OccVar e sel)) → H) (π : Fin (Fintype.card (T.OccVar e sel)) → Equiv.Perm R.sorts)
  (hτπ : ∀ f x, (τ (tw f) x).1 = π f x.1) (hπ : ∀ f s, π f s ∈ Φ ↔ s ∈ Φ)
  (G : Fin (Fintype.card (T.OccVar e sel)) → Set R.Perms)
  (hΦ : ∀ r, R.letterSort (T.rdLetter e sel r) ∈ Φ) (words : List GroupWordNode)
  (h1 : τ 1 = 1) {op : Fin q → Fin q → Fin q → Fin q} (hop : TwistOperation (R.sortFrame hq Φ) op)
  (closed : hop.Closed (T.textLayout laws hq e sel Φ τ tw π hτπ hπ G hΦ words))
  (dflt : (s : Fin (Fintype.card (T.RdVar e sel))) →
    Fin (R.slots (R.sortFrameSort Φ (R.sortFrameCode Φ _ (hΦ s)))))
  (D : (Fin (∑ j, T.textWidth laws hq e sel j) → Fin q) → Prop) (hD : PreservesRelation op D)
  (leafV : (Fin (∑ j, T.textWidth laws hq e sel j) → Fin q) → ℕ → R.Perms × H)
  (hleaf : ∀ z, D z → ∃ (lists : Fin (Fintype.card (T.OccVar e sel)) → Equiv.Perm (R.sortFrame hq Φ).Slot)
    (pos : (r : Fin (Fintype.card (T.RdVar e sel))) →
      Fin (R.slots (R.sortFrameSort Φ (R.sortFrameCode Φ _ (hΦ r)))))
    (g : Fin (Fintype.card (T.OccVar e sel)) → R.Perms),
    (T.textLayout laws hq e sel Φ τ tw π hτπ hπ G hΦ words).Reads z lists pos ∧
    (∀ f, lists f = R.sortFrameList hq Φ (twSlotList τ (g f) (tw f))
      (twSlotList_mem_iff τ (g f) (tw f) (twist_mem_iff R Φ τ tw π hτπ hπ f))) ∧
    (∀ f, leafV z (T.occIdx e sel f) = (g f, tw f)) ∧ ∀ j, T.occOf e sel j = none → leafV z j = (1, 1))
  {readers : Fin n → ℕ} (hreaders : ∀ l a, R.readerCount (T.lo l a) = readers a) (hpos : ∀ a, 0 < readers a)
  (hΦall : ∀ x, R.letterSort x ∈ Φ) {d : ℕ} (code : R.Perms ↪ Fin d) (act : H → R.Perms → R.Perms)
  (inProgram outP : CExpr S → H) (X : CompressedExpansion S) (ws : WordProgram)
  (AL : (Fin (∑ j, T.textWidth laws hq e sel j) → Fin q) → LiftSelAlg n readers R.Perms H (T.moveSel readers hreaders))
  (HoutL : (z : Fin (∑ j, T.textWidth laws hq e sel j) → Fin q) → CExpr S → List (Fin d) → ℕ → H → (AL z).Sel →
    (AL z).Sel)
  {A : H → Matrix R.Reg R.Reg L.K} (hτ : SlotTwist T A act readers hreaders τ)
  (Q : (z : Fin (∑ j, T.textWidth laws hq e sel j) → Fin q) → H → CExpr S → List (Fin d) → ℕ → (AL z).Sel → Prop)
  (hQc : ∀ z, D z → ∀ (ρ : H) (f g : CExpr S) (y : List (Fin d)) (off : ℕ) (σ : (AL z).Sel),
    Q z ρ (.comp f g) y off σ → Q z ρ f (y.take (nVars f)) off σ ∧
      Q z ρ g (y.drop (nVars f)) (off + nWord f)
        (outOL code act inProgram outP ws (AL z) (HoutL z) f (y.take (nVars f)) off ρ σ))
  (hQt : ∀ z, D z → ∀ (ρ : H) (f g : CExpr S) (y : List (Fin d)) (off : ℕ) (σ : (AL z).Sel),
    Q z ρ (.tensor f g) y off σ →
      Q z (permLift (outP g) ρ) f (y.take (nVars f)) off ((AL z).move (topCL code act inProgram outP g (y.drop (nVars f)) ρ)
        (permLift (inProgram f) (permLift (outP g) ρ)) ((AL z).take (inLen ws f) σ)) ∧
      Q z ρ g (y.drop (nVars f)) (off + nWord f) ((AL z).drop (inLen ws f) σ))
  (J : H → CExpr S → ((Fin (∑ j, T.textWidth laws hq e sel j) → Fin q) → List (Fin d)) → ℕ → ℕ → Prop)
  (hJc : ∀ (ρ : H) (f g : CExpr S) (y : (Fin (∑ j, T.textWidth laws hq e sel j) → Fin q) → List (Fin d))
    (off vb : ℕ), J ρ (.comp f g) y off vb →
    J ρ f (fun z => (y z).take (nVars f)) off vb ∧
      J ρ g (fun z => (y z).drop (nVars f)) (off + nWord f) (vb + nVars f))
  (hJt : ∀ (ρ : H) (f g : CExpr S) (y : (Fin (∑ j, T.textWidth laws hq e sel j) → Fin q) → List (Fin d))
    (off vb : ℕ), J ρ (.tensor f g) y off vb →
    J (permLift (outP g) ρ) f (fun z => (y z).take (nVars f)) off vb ∧
      J ρ g (fun z => (y z).drop (nVars f)) (off + nWord f) (vb + nVars f))
  (hJL : ∀ (ρ : H) (c : CExpr S) (y : (Fin (∑ j, T.textWidth laws hq e sel j) → Fin q) → List (Fin d))
    (off vb : ℕ), J ρ c y off vb → LeavesAt T code outP leafV D c ρ y vb)
  (hinP : ∀ (c : CExpr S) {E : Σ u v, OExpr S u v} {ps : List ℕ}, CExpr.expandVars X ws c = some (E, ps) →
    inProgram c = wordPerm T.σ E.1)
  (houtP : ∀ (c : CExpr S) {E : Σ u v, OExpr S u v} {ps : List ℕ}, CExpr.expandVars X ws c = some (E, ps) →
    outP c = wordPerm T.σ E.2.1)
  (hleafU : ∀ c : CExpr S, IsLeafC c → (∀ k, c ≠ .occ k) → ∀ {E : Σ u v, OExpr S u v} {ps : List ℕ},
    CExpr.expandVars X ws c = some (E, ps) → wordPerm T.σ E.1 = wordPerm T.σ E.2.1)
  (hleafP : ∀ c : CExpr S, IsLeafC c → ∀ {E : Σ u v, OExpr S u v} {ps : List ℕ},
    CExpr.expandVars X ws c = some (E, ps) →
    ∀ (y : (Fin (∑ j, T.textWidth laws hq e sel j) → Fin q) → List (Fin d)) (off : ℕ) (ρ : H)
      (σ : ∀ z, (AL z).Sel) (vb : ℕ)
      (pd : List (FreeGroup ℕ × (Fin (Fintype.card (T.RdVar e sel)) ⊕ Σ s, Fin (R.slots s)))),
      (∀ z, D z → Q z ρ c (y z) off (σ z)) → J ρ c y off vb →
      (∀ z, D z → ((AL z).den (σ z)).map Sigma.fst = E.1 ∧
        SelPositions (listValue τ leafV z) (T.textStart laws hq e sel Φ τ tw π hτπ hπ G hΦ words dflt z)
          (T.selWord readers hreaders ((AL z).den (σ z)) (permLift (inProgram c) ρ)) pd) →
      ∃ pd' : List (FreeGroup ℕ × (Fin (Fintype.card (T.RdVar e sel)) ⊕ Σ s, Fin (R.slots s))), ∀ z, D z →
        ((AL z).den (HoutL z c (y z) off ρ (σ z))).map Sigma.fst = E.2.1 ∧
        SelPositions (listValue τ leafV z) (T.textStart laws hq e sel Φ τ tw π hτπ hπ G hΦ words dflt z)
          (T.selWord readers hreaders ((AL z).den (HoutL z c (y z) off ρ (σ z))) (permLift (outP c) ρ)) pd')
  (hQ1 : ∀ z, D z → ∀ (ρ : H) (c : CExpr S) (y : List (Fin d)) (off : ℕ) (σ : (AL z).Sel),
    Q z ρ c y off σ → Q z ρ c y off ((AL z).move 1 (permLift (inProgram c) ρ) σ))
  (hact1 : ∀ t, act t 1 = 1) (carries : Fin S.coupons → Bool) (island : CExpr S → Bool)
  {v₀ : RowVisit S H (Fin (∑ j, T.textWidth laws hq e sel j) → Fin q) (fun z => (AL z).Sel) d}
  (h₀ : VisitPositions T hreaders inProgram X ws AL τ leafV
    (T.textStart laws hq e sel Φ τ tw π hτπ hπ G hΦ words dflt) D Q J v₀)

include h1 hop closed hD hleaf hΦall hτ hQc hQt hJc hJt hJL hinP houtP hleafU hleafP hQ1 hact1 h₀ in
/-- **The codes of the outputs of the handles at the inputs of the leaves reached by the walk
combine** (Lemmas 12.7, 12.9 and 15.23) when the root reads its input at positions of the text:
every leaf reached by the walk reads its input
at positions (`rowVisits_positions`), the handle outputs at positions there (`hleafP`), and the codes of these
positions combine on a domain read by the layout of the text (`LiftedLetters.posCode_combine_of_selPositions`). -/
theorem posCode_leafOut_combine {S' : CouponSignature n}
    {v : RowVisit S H (Fin (∑ j, T.textWidth laws hq e sel j) → Fin q) (fun z => (AL z).Sel) d}
    (hv : RowVisits code act inProgram outP ws AL HoutL carries island v₀ v) (hlf : IsLeafC v.node)
    {E : Σ u v, OExpr S u v} {ps : List ℕ} (hE : CExpr.expandVars X ws v.node = some (E, ps)) :
    (∀ z, D z → TSel.letters ((AL z).den (HoutL z v.node (v.y z) v.off v.ρ (v.σ z))) = E.2.1) ∧
      ∀ z₁ z₂ z₃, D z₁ → D z₂ → D z₃ → ∀ j,
        posCode hq (T.word E.2.1 (leftLift T.σ E.2.1 v.ρ))
            (T.posOfReads hreaders E.2.1 (leftLift T.σ E.2.1 v.ρ) (Expr.selReadsLabelsOn (S := S') E.2.1
              (TSel.orFirst hpos E.2.1 ((AL fun x => op (z₁ x) (z₂ x) (z₃ x)).den
                (HoutL (fun x => op (z₁ x) (z₂ x) (z₃ x)) v.node (v.y fun x => op (z₁ x) (z₂ x) (z₃ x)) v.off v.ρ
                  (v.σ fun x => op (z₁ x) (z₂ x) (z₃ x))))) (TSel.letters_orFirst hpos E.2.1 _))) j =
          op (posCode hq (T.word E.2.1 (leftLift T.σ E.2.1 v.ρ))
              (T.posOfReads hreaders E.2.1 (leftLift T.σ E.2.1 v.ρ) (Expr.selReadsLabelsOn (S := S') E.2.1
                (TSel.orFirst hpos E.2.1 ((AL z₁).den (HoutL z₁ v.node (v.y z₁) v.off v.ρ (v.σ z₁))))
                (TSel.letters_orFirst hpos E.2.1 _))) j)
            (posCode hq (T.word E.2.1 (leftLift T.σ E.2.1 v.ρ))
              (T.posOfReads hreaders E.2.1 (leftLift T.σ E.2.1 v.ρ) (Expr.selReadsLabelsOn (S := S') E.2.1
                (TSel.orFirst hpos E.2.1 ((AL z₂).den (HoutL z₂ v.node (v.y z₂) v.off v.ρ (v.σ z₂))))
                (TSel.letters_orFirst hpos E.2.1 _))) j)
            (posCode hq (T.word E.2.1 (leftLift T.σ E.2.1 v.ρ))
              (T.posOfReads hreaders E.2.1 (leftLift T.σ E.2.1 v.ρ) (Expr.selReadsLabelsOn (S := S') E.2.1
                (TSel.orFirst hpos E.2.1 ((AL z₃).den (HoutL z₃ v.node (v.y z₃) v.off v.ρ (v.σ z₃))))
                (TSel.letters_orFirst hpos E.2.1 _))) j) := by
  obtain ⟨E', ps', vb, pd, hE', hQ, hJ, hin⟩ := rowVisits_positions T hreaders code act inProgram outP X ws AL HoutL τ leafV
    _ D hτ Q hQc hQt J hJc hJt hJL hinP houtP hleafU hleafP hQ1 hact1 carries island hv h₀
  rw [hE] at hE'
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hE')
  obtain ⟨pd', hout⟩ := hleafP v.node hlf hE v.y v.off v.ρ v.σ vb pd hQ hJ hin
  rw [houtP v.node hE, permLift_wordPerm] at hout
  exact ⟨fun z hz => (hout z hz).1, T.posCode_combine_of_selPositions laws hq e sel Φ τ tw π hτπ hπ G hΦ words h1 hop
    closed dflt D hD leafV hleaf hreaders hpos E.2.1 (leftLift T.σ E.2.1 v.ρ) (fun x _ => hΦall x)
    (fun z => (AL z).den (HoutL z v.node (v.y z) v.off v.ρ (v.σ z))) pd' hout⟩

end RowVisit

end SymPlGH.Evaluation.Odd.Record
