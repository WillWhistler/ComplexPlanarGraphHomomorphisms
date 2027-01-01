module

public import SymPlGH.Evaluation.Odd.Record.LiftedStrandLive
public import SymPlGH.Evaluation.Odd.Record.Row.RowMapSig
public import SymPlGH.Even.Direct.RouteStrip.RouteStripGateReads

/-!
# Labellings fixed by their reader slots at the lifts

Sections 12 and 14, read in the labelled frame of Section 14, and along the embedding of a datum into the datum with
mirrors Lemma 17.24.

An expression has its labels **fixed by its reader slots at the lifts** (`LiftedLetters.SlotsFixL`) when two labellings
consistent at a right lift with the same codes at the reader slots are equal. This passes along a map of coupon types
keeping the words and the matrices (`LiftedLetters.slotsFixL_mapSig`): the labellings of the image are the images of the
labellings, with the consistency and the codes of the labellings.

When the word coordinates of the word nodes are their reader slots and the expansions of the word nodes have their
labels fixed by their reader slots, two labellings of an expansion consistent at a lift that agree at the variables of
the text and at the word coordinates are equal (`LiftedLetters.labels_eq_of_wordNodesL`, the form of
`LiftedLetters.labels_eq_of_agreesL` keyed by the word nodes). The node facts of the strands at the lifts fix the labels
of the expansions of the word nodes (`LiftedLetters.slotsFixL_wordNodes`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Record.Direct (CExpr CompressedExpansion WordProgram OExpr Letter Word readsSlots readCup wordCapAt
  dualLetter portWordAt)

namespace LiftedLetters

/-! ## Labels fixed by the reader slots -/

section Slots

variable {L : ExactFieldPresentation} {RT : RecordDatum L} {n : ℕ} {H : Type} [Group H]
  (T : LiftedLetters RT n H) (laws : RT.Laws) {S : CouponSignature n}
  (mat : ∀ k, Matrix (WordIdx T.dim (S.output k)) (WordIdx T.dim (S.input k)) L.K)
  (A : H → Matrix RT.Reg RT.Reg L.K) (act : H → RT.Perms → RT.Perms) (readers : Fin n → ℕ) {d : ℕ}
  (code : RT.Perms ↪ Fin d) (hr : ∀ a, readers a ≤ d)

/-- **The labels of an expression are fixed by its reader slots at the lifts**: two labellings consistent at a right
lift with the same codes at the reader slots are equal. -/
def SlotsFixL {u v : List (Fin n)} (e : Expr S u v) : Prop :=
  ∀ (ρ : H) (ℓ ℓ' : Expr.Labels RT.Perms readers e) (τ : List (Fin d)),
    RT.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat A act readers ρ e ℓ →
    RT.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat A act readers ρ e ℓ' →
    Agrees code hr e ℓ (readSlots e) τ → Agrees code hr e ℓ' (readSlots e) τ → ℓ = ℓ'

variable {S' : CouponSignature n} (f : Fin S.coupons → Fin S'.coupons) (hin : ∀ k, S'.input (f k) = S.input k)
  (hout : ∀ k, S'.output (f k) = S.output k)
  (mat' : ∀ k, Matrix (WordIdx T.dim (S'.output k)) (WordIdx T.dim (S'.input k)) L.K)

/-- **Labels fixed by the reader slots pass along a map of coupon types** keeping the words and the matrices: every
labelling of the image is the image of a labelling, consistent exactly when it is, with its codes and reader slots. -/
theorem slotsFixL_mapSig (hmat : ∀ k, HEq (mat' (f k)) (mat k)) {u v : List (Fin n)} (e : Expr S u v)
    (h : T.SlotsFixL laws mat A act readers code hr e) :
    T.SlotsFixL laws mat' A act readers code hr (Expr.mapSig f hin hout e) := by
  intro ρ ℓ₁ ℓ₂ τ hc₁ hc₂ hy₁ hy₂
  obtain ⟨m₁, rfl⟩ := Expr.exists_labelsMap f hin hout e ℓ₁
  obtain ⟨m₂, rfl⟩ := Expr.exists_labelsMap f hin hout e ℓ₂
  rw [T.cons_mapSig f hin hout hmat A ρ e m₁] at hc₁
  rw [T.cons_mapSig f hin hout hmat A ρ e m₂] at hc₂
  unfold Agrees at hy₁ hy₂
  rw [Expr.readSlots_mapSig, Expr.encode_mapSig] at hy₁ hy₂
  rw [h ρ m₁ m₂ τ hc₁ hc₂ hy₁ hy₂]

end Slots

/-! ## Labels fixed by the text and the word coordinates -/

section Labels

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H]
  {T : LiftedLetters RT R₀.letters H} {laws : RT.Laws}
  {mat : ∀ k, Matrix (WordIdx T.dim (R₀.signature.output k)) (WordIdx T.dim (R₀.signature.input k)) L.K}
  {A : H → Matrix RT.Reg RT.Reg L.K} {act : H → RT.Perms → RT.Perms}
  {X : CompressedExpansion R₀.signature} {ws : WordProgram} {wp : CExpr R₀.signature → List ℕ}
  {d : ℕ} {code : RT.Perms ↪ Fin d} {hr : ∀ a, R₀.readerCount a ≤ d}

/-- **Two labellings of an expansion consistent at a lift that agree at the variables of the text and at the word
coordinates are equal** (Lemma 14.34 in the labelled frame), when the word coordinates of every word node are the
reader slots of its expansion and the expansion has its labels fixed by its reader slots (`hW`): the labels of the
occurrences, readers and reader layers are fixed by the text, those of the word nodes by their slots, and the root
labels of the composites and tensor products by consistency. -/
theorem labels_eq_of_wordNodesL
    (hW : ∀ c : CExpr R₀.signature, IsWordNode c → ∀ {E : Σ u v, OExpr R₀.signature u v} {ps : List ℕ},
      CExpr.expandVars X ws c = some (E, ps) →
        wp c = readSlots E.2.2 ∧ T.SlotsFixL laws mat A act R₀.readerCount code hr E.2.2) :
    ∀ (c : CExpr R₀.signature) {E : Σ u v, OExpr R₀.signature u v} {ps : List ℕ},
      CExpr.expandVars X ws c = some (E, ps) → ∀ (ρ : H) (ℓ ℓ' : Expr.Labels RT.Perms R₀.readerCount E.2.2)
      (y : List (Fin d)),
      RT.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat A act R₀.readerCount ρ E.2.2 ℓ →
      RT.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat A act R₀.readerCount ρ E.2.2 ℓ' →
      Agrees code hr E.2.2 ℓ ps y → Agrees code hr E.2.2 ℓ' ps y →
      ∀ t : List (Fin d), Agrees code hr E.2.2 ℓ (wordCoords ws X wp c) t →
      Agrees code hr E.2.2 ℓ' (wordCoords ws X wp c) t → ℓ = ℓ'
  | .occ k, E, ps, hE, ρ, ℓ, ℓ', y, _, _, hy, hy', tt, _, _ => by
      simp only [CExpr.expandVars, Option.some.injEq, Prod.mk.injEq] at hE
      obtain ⟨rfl, rfl⟩ := hE
      unfold Agrees at hy hy'
      rcases hy with _ | ⟨hp, _⟩
      rcases hy' with _ | ⟨hp', _⟩
      simp only [Expr.encode, List.getElem?_cons_zero, Option.some.injEq] at hp hp'
      exact code.injective (hp.trans hp'.symm)
  | .read a, E, ps, hE, ρ, ℓ, ℓ', y, hc, hc', hy, hy', tt, _, _ => by
      simp only [CExpr.expandVars, Option.some.injEq, Prod.mk.injEq] at hE
      obtain ⟨rfl, rfl⟩ := hE
      unfold Agrees at hy hy'
      rcases hy with _ | ⟨hp, _⟩
      rcases hy' with _ | ⟨hp', _⟩
      simp only [Expr.encode, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at hp hp'
      have e2 : ℓ.2 = ℓ'.2 := by
        have := congrArg Fin.val (hp.trans hp'.symm)
        exact Fin.ext (by simpa [Expr.readerLetter] using this)
      exact Prod.ext ((show ℓ.1 = 1 from hc).trans (show ℓ'.1 = 1 from hc').symm) e2
  | .select ls, E, ps, hE, ρ, ℓ, ℓ', y, hc, hc', hy, hy', tt, _, _ => by
      simp only [CExpr.expandVars, Option.some.injEq, Prod.mk.injEq] at hE
      obtain ⟨rfl, rfl⟩ := hE
      exact T.readsOn_labels_eq ls ρ ℓ ℓ' hc hc'
        (Option.some.inj ((readsSel_of_agrees code hr ls ℓ y hy).symm.trans (readsSel_of_agrees code hr ls ℓ' y hy')))
  | .table l s t', E, ps, hE, ρ, ℓ, ℓ', _, hc, hc', _, _, tt, hw, hw' => by
      obtain ⟨hwp, hfix⟩ := hW (.table l s t') trivial hE
      simp only [wordCoords, hwp] at hw hw'
      exact hfix ρ ℓ ℓ' tt hc hc' hw hw'
  | .identity w, E, ps, hE, ρ, ℓ, ℓ', _, hc, hc', _, _, tt, hw, hw' => by
      obtain ⟨hwp, hfix⟩ := hW (.identity w) trivial hE
      simp only [wordCoords, hwp] at hw hw'
      exact hfix ρ ℓ ℓ' tt hc hc' hw hw'
  | .cup q, E, ps, hE, ρ, ℓ, ℓ', _, hc, hc', _, _, tt, hw, hw' => by
      obtain ⟨hwp, hfix⟩ := hW (.cup q) trivial hE
      simp only [wordCoords, hwp] at hw hw'
      exact hfix ρ ℓ ℓ' tt hc hc' hw hw'
  | .cap q, E, ps, hE, ρ, ℓ, ℓ', _, hc, hc', _, _, tt, hw, hw' => by
      obtain ⟨hwp, hfix⟩ := hW (.cap q) trivial hE
      simp only [wordCoords, hwp] at hw hw'
      exact hfix ρ ℓ ℓ' tt hc hc' hw hw'
  | .comp f g, E, ps, hE, ρ, ℓ, ℓ', y, hc, hc', hy, hy', tt, hw, hw' => by
      have hwb : ∀ c : CExpr R₀.signature, IsWordNode c → ∀ {E : Σ u v, OExpr R₀.signature u v} {ps : List ℕ},
          CExpr.expandVars X ws c = some (E, ps) → ∀ p ∈ wp c, p < Expr.arity E.2.2 := fun c hc' _ _ hE' p hp => by
        rw [(hW c hc' hE').1] at hp
        exact readSlots_lt _ p hp
      simp only [CExpr.expandVars] at hE
      split at hE
      · rename_i u v0 e pf v w e' pg hf hg
        split_ifs at hE with hv
        subst hv
        simp only [Option.some.injEq, Prod.mk.injEq] at hE
        obtain ⟨rfl, rfl⟩ := hE
        obtain ⟨hyf, hyg⟩ := agrees_arms code hr (CExpr.expandVars_spec X ws f hf).2 hy
        obtain ⟨hyf', hyg'⟩ := agrees_arms code hr (CExpr.expandVars_spec X ws f hf).2 hy'
        have hw2 := hw
        have hw2' := hw'
        simp only [wordCoords, arityC_eq ws hf] at hw2 hw2'
        obtain ⟨hwf, hwg⟩ := agrees_arms code hr (wordCoords_lt ws hwb f hf) hw2
        obtain ⟨hwf', hwg'⟩ := agrees_arms code hr (wordCoords_lt ws hwb f hf) hw2'
        have e1 := labels_eq_of_wordNodesL hW f hf ρ ℓ.2.1 ℓ'.2.1 _ hc.1 hc'.1 hyf hyf' _ hwf hwf'
        have e2 := labels_eq_of_wordNodesL hW g hg ρ ℓ.2.2 ℓ'.2.2 _ hc.2.1 hc'.2.1 hyg hyg' _ hwg hwg'
        have e0 : ℓ.1 = ℓ'.1 := by rw [hc.2.2, hc'.2.2, e1, e2]
        exact Prod.ext e0 (Prod.ext e1 e2)
      · exact absurd hE (by simp)
  | .tensor f g, E, ps, hE, ρ, ℓ, ℓ', y, hc, hc', hy, hy', tt, hw, hw' => by
      have hwb : ∀ c : CExpr R₀.signature, IsWordNode c → ∀ {E : Σ u v, OExpr R₀.signature u v} {ps : List ℕ},
          CExpr.expandVars X ws c = some (E, ps) → ∀ p ∈ wp c, p < Expr.arity E.2.2 := fun c hc' _ _ hE' p hp => by
        rw [(hW c hc' hE').1] at hp
        exact readSlots_lt _ p hp
      simp only [CExpr.expandVars] at hE
      split at hE
      · rename_i u v e pf u' v' e' pg hf hg
        simp only [Option.some.injEq, Prod.mk.injEq] at hE
        obtain ⟨rfl, rfl⟩ := hE
        obtain ⟨hyf, hyg⟩ := agrees_arms code hr (CExpr.expandVars_spec X ws f hf).2 hy
        obtain ⟨hyf', hyg'⟩ := agrees_arms code hr (CExpr.expandVars_spec X ws f hf).2 hy'
        have hw2 := hw
        have hw2' := hw'
        simp only [wordCoords, arityC_eq ws hf] at hw2 hw2'
        obtain ⟨hwf, hwg⟩ := agrees_arms code hr (wordCoords_lt ws hwb f hf) hw2
        obtain ⟨hwf', hwg'⟩ := agrees_arms code hr (wordCoords_lt ws hwb f hf) hw2'
        have e1 := labels_eq_of_wordNodesL hW f hf (leftLift T.σ v' ρ) ℓ.2.1 ℓ'.2.1 _ hc.1 hc'.1 hyf hyf' _ hwf
          hwf'
        have e2 := labels_eq_of_wordNodesL hW g hg ρ ℓ.2.2 ℓ'.2.2 _ hc.2.1 hc'.2.1 hyg hyg' _ hwg hwg'
        have e0 : ℓ.1 = ℓ'.1 := by rw [hc.2.2, hc'.2.2, e1, e2]
        exact Prod.ext e0 (Prod.ext e1 e2)
      · exact absurd hE (by simp)

end Labels

/-! ## The word nodes from the node facts of the strands -/

section Inputs

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H]
  {T : LiftedLetters RT R₀.letters H} {laws : RT.Laws} {sm : Fin R₀.letters → Bool}
  {hreaders : ∀ l a, RT.readerCount (T.lo l a) = R₀.readerCount a}
  {couponOutL : H → Fin R₀.signature.coupons → RT.Perms → TSel R₀.readerCount → TSel R₀.readerCount}
  {mat : ∀ k, Matrix (WordIdx T.dim (R₀.signature.output k)) (WordIdx T.dim (R₀.signature.input k)) L.K}
  {A : H → Matrix RT.Reg RT.Reg L.K} {act : H → RT.Perms → RT.Perms}
  {X : CompressedExpansion R₀.signature} {ws : WordProgram}
  {letterCup : ∀ a : Letter, OExpr R₀.signature [] [X.letterOf a, X.letterOf (dualLetter a)]}
  {letterCap : ∀ a : Letter, OExpr R₀.signature [X.letterOf (dualLetter a), X.letterOf a] []}
  {rail : Letter → Bool} {d : ℕ} {code : RT.Perms ↪ Fin d} {hr : ∀ a, R₀.readerCount a ≤ d}
  {carries : Fin R₀.signature.coupons → Bool} {isStrip : ℕ → Bool} {inProgram outP : CExpr R₀.signature → H}
  {tabC : ℕ → (ℕ × Bool) → (ℕ × Bool) → H → List (Fin d) → TSel R₀.readerCount → Prop}
  {tabF : ℕ → (ℕ × Bool) → (ℕ × Bool) → H → List (Fin d) → TSel R₀.readerCount → TSel R₀.readerCount}

end Inputs

end LiftedLetters

end SymPlGH.Evaluation.Odd.Record
