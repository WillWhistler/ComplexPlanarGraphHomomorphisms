module

public import SymPlGH.Evaluation.Odd.Record.StrandTurnCoords
public import SymPlGH.Evaluation.Odd.Record.LiftedSummedRules

/-!
# The carried positions of a compressed expression at the lifts

Section 12 (a position is carried along its strand, unchanged through the continuations and moved by the list of a
branch of the reference it crosses), Section 14, read in the labelled frame of Section 14: the expression is read at a
right lift, every node at the right lift of the recursion, and the first arm of a tensor product reads its part of the
input moved by the top label of the second arm at the lifts of its own input (the left word passing between its two
lifts).

The carried positions at the output of a node at a right lift (`LiftedLetters.flowCL`), read from the tuple `y` of the
variables of the text and the tuple `t` of the turn slots: an occurrence writes the output selected word of its coupon
at the top label read from the tuple (`topCL`); a reader writes its slot, and a reader layer its slots followed by what
remains of its input (`readsSel`); a table writes the output `tabF` of its entry at its slots, a read cup the slots of
its reader layer, a read cap nothing; a composite chains its arms at the right lift, and a tensor product reads its
first arm at the left lift of the output of the second. At a labelling consistent at the lift whose selected labels
and turn slots are the tuples, they are the output selected word of the expansion at the lifts
(`LiftedLetters.flowCL_spec`), when the top labels are read from the tuples and the tables output their entries (the
clauses `top` and `tableFlow` of `LiftedLetters.LiftedStrandInputs`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.NativeOwner
open SymPlGH.Record.Direct (CExpr CompressedExpansion WordProgram OExpr Letter Word readsOn readsSlots wordCup
  readCup readCap dualLetter portWordAt castSource)

/-! ## The reader layers at the lifts -/

section Reads

variable {n : ℕ} {S : CouponSignature n} {G : Type} {readers : Fin n → ℕ}

/-- **The selected word of the readers of a layer**, from its labels. -/
def readsTSel : ∀ (ls : List (Fin n)), Expr.Labels G readers (readsOn (S := S) ls) → TSel readers
  | [], _ => []
  | a :: w, ℓ => ⟨a, ℓ.2.1.2⟩ :: readsTSel w ℓ.2.2

variable {d : ℕ}

/-- **The selected word of the readers of a layer at a tuple of slots**: none when a slot is not a slot of its letter
or the tuple is short. -/
def readsSel : (ls : List (Fin n)) → List (Fin d) → Option (TSel readers)
  | [], _ => some []
  | a :: w, t :: y =>
      if ht : t.val < readers a then (readsSel w y).map fun tw => ⟨a, ⟨t.val, ht⟩⟩ :: tw else none
  | _ :: _, [] => none

variable (code : G ↪ Fin d) (hr : ∀ a, readers a ≤ d)

/-- **The slots of a layer of readers are the tuple at its slots.** -/
theorem readsSel_of_agrees : ∀ (ls : List (Fin n)) (ℓ : Expr.Labels G readers (readsOn (S := S) ls)) (y : List (Fin d)),
    Agrees code hr (readsOn (S := S) ls) ℓ (readsSlots ls) y → readsSel ls y = some (readsTSel ls ℓ)
  | [], _, y, h => by
      unfold Agrees at h
      cases h
      rfl
  | a :: w, ℓ, y, h => by
      unfold Agrees at h
      change List.Forall₂ _ (2 :: (readsSlots w).map (· + 3)) y at h
      rcases h with _ | ⟨hp, hrest⟩
      rename_i t y'
      have hpt : t = Expr.readerLetter hr ℓ.2.1.2 := by
        have hp' : some (Expr.readerLetter hr ℓ.2.1.2) = some t := hp
        exact (Option.some.inj hp').symm
      have hrest' : Agrees code hr (readsOn (S := S) w) ℓ.2.2 (readsSlots w) y' := by
        unfold Agrees
        rw [List.forall₂_map_left_iff] at hrest
        exact hrest.imp fun p s hps => hps
      have ih := readsSel_of_agrees w ℓ.2.2 y' hrest'
      have hlt : t.val < readers a := by rw [hpt]; exact (ℓ.2.1.2).isLt
      have htv : t.val = (ℓ.2.1.2 : Fin (readers a)).val := by rw [hpt]; rfl
      simp only [readsSel, hlt, ↓reduceDIte, ih, Option.map_some, readsTSel, Option.some.injEq, List.cons.injEq,
        and_true]
      exact Sigma.ext rfl (heq_of_eq (Fin.ext htv))

/-- The selected labels of the reader layer of a read cup, at any labels. -/
theorem agrees_readCupG {lo : Letter → Fin n} {letterCup : ∀ a : Letter, OExpr S [] [lo a, lo (dualLetter a)]}
    (w : Word) (ℓ : Expr.Labels G readers (readCup lo letterCup w)) (y : List (Fin d))
    (h : Agrees code hr (readCup lo letterCup w) ℓ ((readsSlots ((w ++ WordNode.dualWord w).map lo)).map
      (· + (1 + Expr.arity (wordCup lo letterCup w)))) y) :
    Agrees code hr (readsOn (S := S) ((w ++ WordNode.dualWord w).map lo)) ℓ.2.2
      (readsSlots ((w ++ WordNode.dualWord w).map lo)) y := by
  have hy : List.Forall₂ (fun p t => (code ℓ.1 :: (Expr.encode code hr (wordCup lo letterCup w) ℓ.2.1 ++
      Expr.encode code hr (readsOn (S := S) _) ℓ.2.2))[p]? = some t)
      (([] : List ℕ).map (· + 1) ++ (readsSlots ((w ++ WordNode.dualWord w).map lo)).map
        (· + (1 + Expr.arity (wordCup lo letterCup w)))) y := by
    unfold Agrees at h
    rw [List.map_nil, List.nil_append]
    exact h
  have := (agrees_arms code hr (fun p hp => absurd hp List.not_mem_nil) hy).2
  simpa using this

end Reads

namespace LiftedLetters

section ReadsLifted

variable {L : ExactFieldPresentation} {R : RecordDatum L} {n : ℕ} {H : Type} [Group H] (T : LiftedLetters R n H)
  (readers : Fin n → ℕ) (hreaders : ∀ l a, R.readerCount (T.lo l a) = readers a) {S : CouponSignature n}
  (couponOutL : H → Fin S.coupons → R.Perms → TSel readers → TSel readers)

/-- **The output of a reader layer at a lift** is its slots followed by what remains of its input. -/
theorem outSelL_readsOn : ∀ (ρ : H) (ls : List (Fin n)) (ℓ : Expr.Labels R.Perms readers (readsOn (S := S) ls))
    (tu : TSel readers), T.outSelL readers hreaders couponOutL ρ (readsOn ls) ℓ tu = readsTSel ls ℓ ++ tu.drop ls.length
  | _, [], _, tu => by simp [readsOn, outSelL, readsTSel]
  | ρ, a :: ls, ℓ, tu => by
      change [⟨a, ℓ.2.1.2⟩] ++ T.outSelL readers hreaders couponOutL ρ (readsOn ls) ℓ.2.2 (tu.drop [a].length) =
        ⟨a, ℓ.2.1.2⟩ :: readsTSel ls ℓ.2.2 ++ tu.drop (a :: ls).length
      rw [outSelL_readsOn ρ ls ℓ.2.2 (tu.drop [a].length)]
      simp

end ReadsLifted

/-! ## The flow at the lifts -/

section Flow

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H]
  (T : LiftedLetters RT R₀.letters H) (hreaders : ∀ l a, RT.readerCount (T.lo l a) = R₀.readerCount a)
  {d : ℕ} (code : RT.Perms ↪ Fin d) (act : H → RT.Perms → RT.Perms) (inProgram outP : CExpr R₀.signature → H)
  (X : CompressedExpansion R₀.signature) (ws : WordProgram)
  (letterCup : ∀ a : Letter, OExpr R₀.signature [] [X.letterOf a, X.letterOf (dualLetter a)])
  (couponOutL : H → Fin R₀.signature.coupons → RT.Perms → TSel R₀.readerCount → TSel R₀.readerCount)
  (tabF : ℕ → (ℕ × Bool) → (ℕ × Bool) → H → List (Fin d) → TSel R₀.readerCount → TSel R₀.readerCount)

/-- **The carried positions at the output of a node at a right lift** from the tuple of the text and the tuple of the
turn slots (Lemma 14.34 in the labelled frame of Section 14). -/
def flowCL : H → CExpr R₀.signature → List (Fin d) → List (Fin d) → TSel R₀.readerCount → TSel R₀.readerCount
  | ρ, .occ k, y, _, σ => couponOutL ρ k (topCL code act inProgram outP (.occ k) y ρ) σ
  | _, .read a, y, _, _ => (readsSel [a] y).getD []
  | _, .select ls, y, _, σ => ((readsSel ls y).map (· ++ σ.drop ls.length)).getD []
  | _, .identity _, _, _, σ => σ
  | _, .cup q, _, t, _ => (readsSel ((portWordAt ws q ++ WordNode.dualWord (portWordAt ws q)).map X.letterOf) t).getD []
  | _, .cap _, _, _, _ => []
  | ρ, .table l s t', _, τ, σ => tabF l s t' ρ τ σ
  | ρ, .comp f g, y, t, σ =>
      flowCL ρ g (y.drop (nVars f)) (t.drop (wordCoords ws X (turnCoords X letterCup ws) f).length)
        (flowCL ρ f (y.take (nVars f)) (t.take (wordCoords ws X (turnCoords X letterCup ws) f).length) σ)
  | ρ, .tensor f g, y, t, σ =>
      flowCL (permLift (outP g) ρ) f (y.take (nVars f)) (t.take (wordCoords ws X (turnCoords X letterCup ws) f).length)
          (T.moveSel R₀.readerCount hreaders (topCL code act inProgram outP g (y.drop (nVars f)) ρ)
            (permLift (inProgram f) (permLift (outP g) ρ)) (σ.take (inLen ws f))) ++
        flowCL ρ g (y.drop (nVars f)) (t.drop (wordCoords ws X (turnCoords X letterCup ws) f).length)
          (σ.drop (inLen ws f))

end Flow

section FlowSpec

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H]
  {T : LiftedLetters RT R₀.letters H} {laws : RT.Laws}
  {hreaders : ∀ l a, RT.readerCount (T.lo l a) = R₀.readerCount a}
  {couponOutL : H → Fin R₀.signature.coupons → RT.Perms → TSel R₀.readerCount → TSel R₀.readerCount}
  {mat : ∀ k, Matrix (WordIdx T.dim (R₀.signature.output k)) (WordIdx T.dim (R₀.signature.input k)) L.K}
  {A : H → Matrix RT.Reg RT.Reg L.K} {act : H → RT.Perms → RT.Perms}
  {X : CompressedExpansion R₀.signature} {ws : WordProgram}
  {letterCup : ∀ a : Letter, OExpr R₀.signature [] [X.letterOf a, X.letterOf (dualLetter a)]}
  {d : ℕ} {code : RT.Perms ↪ Fin d} {hr : ∀ a, R₀.readerCount a ≤ d} {inProgram outP : CExpr R₀.signature → H}
  {tabF : ℕ → (ℕ × Bool) → (ℕ × Bool) → H → List (Fin d) → TSel R₀.readerCount → TSel R₀.readerCount}

/-- **The carried positions are the output selected word of the expansion at the lifts** at a labelling consistent at
the right lift whose selected labels are the text tuple and whose turn slots are the turn tuple, when the coupons output
their letters, the top labels are read from the tuples (`htop`, as `LiftedStrandInputs.top`), the tables output their
entries (`tableFlow`, as `LiftedStrandInputs.tableFlow`) and the input and output permutations of the nodes are those of
their words (`hinP`, `houtP`). -/
theorem flowCL_spec
    (couponLetters : ∀ (ρ : H) k (g : RT.Perms) (tu : TSel R₀.readerCount), tu.letters = R₀.signature.input k →
      (couponOutL ρ k g tu).letters = R₀.signature.output k)
    (htop : ∀ (c : CExpr R₀.signature) {E : Σ u v, OExpr R₀.signature u v} {ps : List ℕ},
      CExpr.expandVars X ws c = some (E, ps) → ∀ (ρ : H) (ℓ : Expr.Labels RT.Perms R₀.readerCount E.2.2)
      (y : List (Fin d)),
      RT.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat A act R₀.readerCount ρ E.2.2 ℓ →
      Agrees code hr E.2.2 ℓ ps y → topCL code act inProgram outP c y ρ = Expr.top E.2.2 ℓ)
    (tableFlow : ∀ (l : ℕ) (s t : ℕ × Bool) {E : Σ u v, OExpr R₀.signature u v} {ps : List ℕ},
      CExpr.expandVars X ws (.table l s t) = some (E, ps) → ∀ (ρ : H)
      (ℓ : Expr.Labels RT.Perms R₀.readerCount E.2.2) (τ : List (Fin d)) (tu : TSel R₀.readerCount),
      RT.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat A act R₀.readerCount ρ E.2.2 ℓ →
      Agrees code hr E.2.2 ℓ (readSlots E.2.2) τ → tu.letters = E.1 →
      tabF l s t ρ τ tu = T.outSelL R₀.readerCount hreaders couponOutL ρ E.2.2 ℓ tu)
    (hcupX : ∀ w, X.cup w = some (readCup X.letterOf letterCup w))
    (hinP : ∀ (c : CExpr R₀.signature) {E : Σ u v, OExpr R₀.signature u v} {ps : List ℕ},
      CExpr.expandVars X ws c = some (E, ps) → inProgram c = wordPerm T.σ E.1)
    (houtP : ∀ (c : CExpr R₀.signature) {E : Σ u v, OExpr R₀.signature u v} {ps : List ℕ},
      CExpr.expandVars X ws c = some (E, ps) → outP c = wordPerm T.σ E.2.1) :
    ∀ (c : CExpr R₀.signature) {E : Σ u v, OExpr R₀.signature u v} {ps : List ℕ},
      CExpr.expandVars X ws c = some (E, ps) → ∀ (ρ : H) (ℓ : Expr.Labels RT.Perms R₀.readerCount E.2.2)
        (y t : List (Fin d)),
        RT.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat A act R₀.readerCount ρ E.2.2 ℓ →
        Agrees code hr E.2.2 ℓ ps y → Agrees code hr E.2.2 ℓ (wordCoords ws X (turnCoords X letterCup ws) c) t →
        ∀ tu : TSel R₀.readerCount, tu.letters = E.1 →
          T.flowCL hreaders code act inProgram outP X ws letterCup couponOutL tabF ρ c y t tu =
            T.outSelL R₀.readerCount hreaders couponOutL ρ E.2.2 ℓ tu
  | .occ k, E, ps, hE, ρ, ℓ, y, t, hc, hy, _, tu, _ => by
      have ht := htop (.occ k) hE ρ ℓ y hc hy
      simp only [CExpr.expandVars, Option.some.injEq, Prod.mk.injEq] at hE
      obtain ⟨rfl, rfl⟩ := hE
      change couponOutL ρ k (topCL code act inProgram outP (.occ k) y ρ) tu = couponOutL ρ k ℓ tu
      rw [ht]
      rfl
  | .read a, E, ps, hE, ρ, ℓ, y, t, hc, hy, _, tu, _ => by
      simp only [CExpr.expandVars, Option.some.injEq, Prod.mk.injEq] at hE
      obtain ⟨rfl, rfl⟩ := hE
      unfold Agrees at hy
      rcases hy with _ | ⟨hp, hrest⟩
      rcases hrest
      rename_i t0
      simp only [Expr.encode, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at hp
      have htv : t0.val = (ℓ.2 : ℕ) := by rw [← hp]; rfl
      have hlt : t0.val < R₀.readerCount a := htv ▸ ℓ.2.isLt
      simp only [flowCL, readsSel, hlt, ↓reduceDIte, Option.map_some, Option.getD_some]
      rw [show (⟨t0.val, hlt⟩ : Fin (R₀.readerCount a)) = ℓ.2 from Fin.ext htv]
      rfl
  | .select ls, E, ps, hE, ρ, ℓ, y, t, hc, hy, _, tu, _ => by
      simp only [CExpr.expandVars, Option.some.injEq, Prod.mk.injEq] at hE
      obtain ⟨rfl, rfl⟩ := hE
      simp only [flowCL, readsSel_of_agrees code hr ls ℓ y hy, Option.map_some, Option.getD_some]
      rw [outSelL_readsOn]
  | .identity w, E, ps, hE, ρ, ℓ, y, t, hc, _, _, tu, _ => by
      simp only [CExpr.expandVars, Option.some.injEq, Prod.mk.injEq] at hE
      obtain ⟨rfl, rfl⟩ := hE
      rfl
  | .table l s t', E, ps, hE, ρ, ℓ, y, t, hc, _, hw, tu, htu => by
      have hE' := hE
      simp only [CExpr.expandVars, Option.map_eq_some_iff, Prod.mk.injEq] at hE'
      obtain ⟨e, he, rfl, rfl⟩ := hE'
      simp only [wordCoords, turnCoords, he] at hw
      exact tableFlow l s t' hE ρ ℓ t tu hc hw htu
  | .cup q, E, ps, hE, ρ, ℓ, y, t, hc, _, hw, tu, htu => by
      simp only [CExpr.expandVars, hcupX, Option.map_some] at hE
      obtain ⟨rfl, rfl⟩ := hE
      have r := readsSel_of_agrees code hr _ ℓ.2.2 _ (agrees_readCupG code hr _ ℓ _ hw)
      simp only [flowCL, r, Option.getD_some]
      have htu' : tu = [] := List.map_eq_nil_iff.mp htu
      subst htu'
      change _ = T.outSelL R₀.readerCount hreaders couponOutL ρ (readsOn _) ℓ.2.2
        (T.outSelL R₀.readerCount hreaders couponOutL ρ (wordCup X.letterOf letterCup _) ℓ.2.1 [])
      rw [outSelL_readsOn, List.drop_eq_nil_of_le (by
          rw [← List.length_map (f := Sigma.fst), ← TSel.letters,
            T.letters_outSelL (hreaders := hreaders) couponLetters _ _ _ [] rfl]),
        List.append_nil]
  | .cap q, E, ps, hE, ρ, ℓ, y, t, hc, _, _, tu, htu => by
      simp only [CExpr.expandVars, Option.map_eq_some_iff, Prod.mk.injEq] at hE
      obtain ⟨e, -, rfl, rfl⟩ := hE
      exact (List.map_eq_nil_iff.mp (T.letters_outSelL (hreaders := hreaders) couponLetters ρ e ℓ tu htu)).symm
  | .comp f g, E, ps, hE, ρ, ℓ, y, t, hc, hy, hw, tu, htu => by
      simp only [CExpr.expandVars] at hE
      split at hE
      · rename_i u v0 e pf v w e' pg hf hg
        split_ifs at hE with hv
        subst hv
        simp only [Option.some.injEq, Prod.mk.injEq] at hE
        obtain ⟨rfl, rfl⟩ := hE
        obtain ⟨hyf, hyg⟩ := agrees_arms code hr (CExpr.expandVars_spec X ws f hf).2 hy
        have hwb := turnCoords_lt (ws := ws) (letterCup := letterCup) hcupX
        have hw2 := hw
        simp only [wordCoords, arityC_eq ws hf] at hw2
        obtain ⟨hwf, hwg⟩ := agrees_arms code hr (wordCoords_lt ws hwb f hf) hw2
        have nf : nVars f = pf.length := CExpr.length_varKinds X ws f hf
        have IHf := flowCL_spec couponLetters htop tableFlow hcupX hinP houtP f hf ρ ℓ.2.1 _ _ hc.1 hyf hwf tu htu
        have IHg := flowCL_spec couponLetters htop tableFlow hcupX hinP houtP g hg ρ ℓ.2.2 _ _ hc.2.1 hyg hwg _
          (T.letters_outSelL (hreaders := hreaders) couponLetters ρ e ℓ.2.1 tu htu)
        change T.flowCL hreaders code act inProgram outP X ws letterCup couponOutL tabF ρ g (y.drop (nVars f))
            (t.drop (wordCoords ws X (turnCoords X letterCup ws) f).length)
            (T.flowCL hreaders code act inProgram outP X ws letterCup couponOutL tabF ρ f (y.take (nVars f))
              (t.take (wordCoords ws X (turnCoords X letterCup ws) f).length) tu) = _
        rw [nf, IHf]
        exact IHg
      · exact absurd hE (by simp)
  | .tensor f g, E, ps, hE, ρ, ℓ, y, t, hc, hy, hw, tu, htu => by
      simp only [CExpr.expandVars] at hE
      split at hE
      · rename_i u v e pf u' v' e' pg hf hg
        simp only [Option.some.injEq, Prod.mk.injEq] at hE
        obtain ⟨rfl, rfl⟩ := hE
        obtain ⟨hyf, hyg⟩ := agrees_arms code hr (CExpr.expandVars_spec X ws f hf).2 hy
        have hwb := turnCoords_lt (ws := ws) (letterCup := letterCup) hcupX
        have hw2 := hw
        simp only [wordCoords, arityC_eq ws hf] at hw2
        obtain ⟨hwf, hwg⟩ := agrees_arms code hr (wordCoords_lt ws hwb f hf) hw2
        have nf : nVars f = pf.length := CExpr.length_varKinds X ws f hf
        have hlen : inLen ws f = u.length := (inLen_spec X ws f hf).symm
        have htopg : topCL code act inProgram outP g (y.drop (nVars f)) ρ = Expr.top e' ℓ.2.2 := by
          rw [nf]; exact htop g hg ρ ℓ.2.2 _ hc.2.1 hyg
        have e₁ : TSel.letters (tu.take u.length) = u := by
          rw [TSel.letters_take, htu, List.take_left' rfl]
        have e₂ : TSel.letters (tu.drop u.length) = u' := by
          rw [TSel.letters_drop, htu, List.drop_left' rfl]
        have hm₁ : TSel.letters (T.moveSel R₀.readerCount hreaders (Expr.top e' ℓ.2.2)
            (leftLift T.σ u (leftLift T.σ v' ρ)) (tu.take u.length)) = u := by
          rw [T.letters_moveSel, e₁]
        have IHf := flowCL_spec couponLetters htop tableFlow hcupX hinP houtP f hf (leftLift T.σ v' ρ) ℓ.2.1 _ _ hc.1
          hyf hwf _ hm₁
        have IHg := flowCL_spec couponLetters htop tableFlow hcupX hinP houtP g hg ρ ℓ.2.2 _ _ hc.2.1 hyg hwg _ e₂
        change T.flowCL hreaders code act inProgram outP X ws letterCup couponOutL tabF (permLift (outP g) ρ) f
            (y.take (nVars f)) (t.take (wordCoords ws X (turnCoords X letterCup ws) f).length)
            (T.moveSel R₀.readerCount hreaders (topCL code act inProgram outP g (y.drop (nVars f)) ρ)
              (permLift (inProgram f) (permLift (outP g) ρ)) (tu.take (inLen ws f))) ++
          T.flowCL hreaders code act inProgram outP X ws letterCup couponOutL tabF ρ g (y.drop (nVars f))
            (t.drop (wordCoords ws X (turnCoords X letterCup ws) f).length) (tu.drop (inLen ws f)) = _
        rw [htopg, hlen, houtP g hg, hinP f hf, permLift_wordPerm, permLift_wordPerm, nf, IHf, IHg]
        rfl
      · exact absurd hE (by simp)

end FlowSpec

end LiftedLetters

end SymPlGH.Evaluation.Odd.Record
