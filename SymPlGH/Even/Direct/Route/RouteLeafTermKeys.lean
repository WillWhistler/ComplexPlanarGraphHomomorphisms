module

public import SymPlGH.Even.Direct.Route.RouteLeafFields
public import SymPlGH.Even.Direct.TermRouteVisit
public import SymPlGH.Complexity.Structured.NaturalMultiplication

/-!
# The word-node keys of the leaves at the term tables

Lemmas 14.36 and 14.37, with the quotient lemma (Lemma 12.4).

The input and the output of a word node of the walk are terms whose members are read off the tuple; their tables are
definitions of the fold at fixed keys, the keys of the roots of their combs (`termIdx`), and each is the union over the
members of the fibres of the member readings with the word tables at those members. So the key of the table of a word
node at a token is a number free of the tuple: the base of the root of its comb at a word token, `0` elsewhere
(`termKeyBase`, read by the programs `termKeyBaseProgram` and, at a site, `termKeySiteProgram`). At that base the key of a column
and a class is the key of the term table (`wordKeyAt_termKeyBase`), and every key lies in the fold when the term keys of
the word tokens do and the fold has a row of keys (`wordKeyAt_termKeyBase_lt`). When the term tables at the visited word
nodes are the tables of their selected words on the domain under a condition `ok` that is reachability, the entries of
the leaves at these bases are the tables of the leaves (`routeLeaves_hIn_of_terms`, `routeLeaves_hOut_of_terms`): the
output of a word node is the output of its handle at its input moved by the label `1` (`outOL_leaf`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Summation SymPlGH.Problem.CaiChen SymPlGH.Statement
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Complexity SymPlGH.Complexity.Structured
open SymPlGH.Record.Direct.CompileProg (NB BB ifProgram ifProgram_run)
open SymPlGH.Evaluation.Odd.Record.EvenProg (addP addP_run)

/-! ## The bases of the keys -/

section Keys

/-- **The base of the keys of a word token**: at a word token the base `B + u n` of the root `u` of its comb among
entries of `n` keys, `0` elsewhere. -/
def termKeyBase (w : Bool) (B u n : ℕ) : ℕ := if w then B + u * n else 0

/-- **The base of the keys of a word token as a program.** -/
def termKeyBaseProgram {I : Type} {eI : BitEncoding I} (wP : Program I Bool eI BB) (BP uP : Program I ℕ eI NB) (n : ℕ) :
    Program I ℕ eI NB :=
  ifProgram wP (addP BP (multiplication.comp (uP.fanout (constant eI NB n)))) (constant eI NB 0)

/-- Running the program `termKeyBaseProgram wP BP uP n` on `i` returns `termKeyBase (wP.run i) (BP.run i)
(uP.run i) n`. -/
@[simp] theorem termKeyBaseProgram_run {I : Type} {eI : BitEncoding I} (wP : Program I Bool eI BB) (BP uP : Program I ℕ eI NB)
    (n : ℕ) (i : I) : (termKeyBaseProgram wP BP uP n).run i = termKeyBase (wP.run i) (BP.run i) (uP.run i) n := by
  simp only [termKeyBaseProgram, termKeyBase, ifProgram_run, addP_run, Program.comp_run, Program.fanout_run, constant_run,
    multiplication_run]

/-- **The base of the keys of a word token read at a site**: at a context paired with an environment and a site whose
first entry is the token. -/
def termKeySiteProgram {Ctx E S : Type} {eC : BitEncoding Ctx} {eE : BitEncoding E} {eS : BitEncoding S}
    (wP : Program (Ctx × ℕ) Bool (prodBitEncoding eC NB) BB) (BP : Program Ctx ℕ eC NB)
    (uP : Program (Ctx × ℕ) ℕ (prodBitEncoding eC NB) NB) (n : ℕ) :
    Program ((Ctx × E) × (ℕ × S)) ℕ (prodBitEncoding (prodBitEncoding eC eE) (prodBitEncoding NB eS)) NB :=
  let xP : Program ((Ctx × E) × (ℕ × S)) Ctx (prodBitEncoding (prodBitEncoding eC eE) (prodBitEncoding NB eS)) eC :=
    (projectFirst eC eE).comp (projectFirst _ _)
  let tP : Program ((Ctx × E) × (ℕ × S)) ℕ (prodBitEncoding (prodBitEncoding eC eE) (prodBitEncoding NB eS)) NB :=
    (projectFirst NB eS).comp (projectSecond _ _)
  termKeyBaseProgram (wP.comp (xP.fanout tP)) (BP.comp xP) (uP.comp (xP.fanout tP)) n

/-- Running the program `termKeySiteProgram wP BP uP n` on `((c, e), (t, s))` returns `termKeyBase (wP.run
(c, t)) (BP.run c) (uP.run (c, t)) n`. -/
@[simp] theorem termKeySiteProgram_run {Ctx E S : Type} {eC : BitEncoding Ctx} {eE : BitEncoding E} {eS : BitEncoding S}
    (wP : Program (Ctx × ℕ) Bool (prodBitEncoding eC NB) BB) (BP : Program Ctx ℕ eC NB)
    (uP : Program (Ctx × ℕ) ℕ (prodBitEncoding eC NB) NB) (n : ℕ) (c : Ctx) (e : E) (t : ℕ) (s : S) :
    (termKeySiteProgram (eE := eE) (eS := eS) wP BP uP n).run ((c, e), (t, s)) =
      termKeyBase (wP.run (c, t)) (BP.run c) (uP.run (c, t)) n := by
  simp only [termKeySiteProgram, termKeyBaseProgram_run, Program.comp_run, Program.fanout_run, projectFirst_run,
    projectSecond_run]

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {n : ℕ} {H : Type} [Group H]
  {T : LiftedLetters R n H} {M : MoritaLines R laws} (VC : WordClasses T M)

/-- **At the base of a word token the key of a column and a class is the key of the term table** of the root. -/
theorem wordKeyAt_termKeyBase (B u : ℕ) (c : Fin M.blocks) (K : Fin VC.classes) :
    wordKeyAt M.blocks VC.classes (termKeyBase true B u (termWidth VC)) c K = termIdx VC B u c K := by
  rw [termIdx_val]
  simp only [termKeyBase, wordKeyAt, ite_true]

/-- **The keys at the bases lie in the fold** when the term keys of the word tokens do and the fold has a row of
keys. -/
theorem wordKeyAt_termKeyBase_lt (w : Bool) (B u len : ℕ) (hw : w = true → ∀ c K, termIdx VC B u c K < len)
    (h0 : M.blocks * VC.classes ≤ len) (c : Fin M.blocks) (K : Fin VC.classes) :
    wordKeyAt M.blocks VC.classes (termKeyBase w B u (termWidth VC)) c K < len := by
  cases w with
  | true => rw [wordKeyAt_termKeyBase]; exact hw rfl c K
  | false =>
      simp only [termKeyBase, Bool.false_eq_true, ite_false, wordKeyAt, Nat.zero_add]
      have h1 : (c : ℕ) * VC.classes + K < ((c : ℕ) + 1) * VC.classes := by
        rw [Nat.succ_mul]
        exact Nat.add_lt_add_left K.2 _
      exact lt_of_lt_of_le h1 (le_trans (Nat.mul_le_mul_right _ c.2) h0)

end Keys

/-! ## The entries of the word nodes at the term tables -/

section Words

attribute [local instance] Classical.propDecidable

variable {V : Type} [Fintype V] [DecidableEq V] {K' : Type} [Field K'] {e : K' →+* ℂ} {names : List ℕ}
  {dimOf : ℕ → ℕ}
  (C : EvenDatumCore K' e (typedNames V names) (typedDimOf dimOf)) {L : ExactFieldPresentation} (f : ℂ → L.K)
  (conj : L.K →+* L.K) (s : Letter → Equiv.Perm V) (laws : (C.datum f conj).Laws) {q : ℕ}
  (C₀ : EvenDatumCore K' e names dimOf)
  (A : Equiv.Perm V → Matrix (C.datum f conj).Reg (C.datum f conj).Reg L.K)
  (act : Equiv.Perm V → (C.datum f conj).Perms → (C.datum f conj).Perms)
  (readers : Fin (C₀.datum f conj).letters → ℕ)
  (hreaders : ∀ l a, (C.datum f conj).readerCount ((routeLiftedU C f conj s C₀).lo l a) = readers a)
  (hq : (C.datum f conj).slotWidth ≤ q) (hrd : ∀ a, (C.datum f conj).readerCount a ≤ textLabelCount (C.datum f conj))
  (hrL : ∀ a, readers a ≤ textLabelCount (C.datum f conj)) (M : MoritaLines (C.datum f conj) laws)
  (τ : Equiv.Perm V → Equiv.Perm (Σ t, Fin ((C.datum f conj).slots t)))
  (X : CompressedExpansion (C₀.datum f conj).signature) (Asel : SymPlGH.Evaluation.Odd.Record.SelAlg (C.datum f conj))
  (Φ : Finset (C.datum f conj).sorts) (words : List GroupWordNode) (op : Fin q → Fin q → Fin q → Fin q)
  (hop : TwistOperation ((C.datum f conj).sortFrame hq Φ) op)
  (couponOutL : Equiv.Perm V → Fin (C₀.datum f conj).signature.coupons → (C.datum f conj).Perms → TSel readers →
    TSel readers)
  (carries : Fin (C₀.datum f conj).signature.coupons → Bool) (island : CExpr (C₀.datum f conj).signature → Bool)
  (wsOf : MacroState → WordProgram) (cOf : MacroState → CExpr (C₀.datum f conj).signature)
  {Context : Type} (st : Context → MacroState)
  (RW : Context → RouteWalkAt C f conj s laws C₀ A act readers hreaders hq (textLabelCode (C.datum f conj)) hrd hrL M τ
    X Asel Φ words op hop couponOutL carries island)
  (harity : ∀ x, textBlockArity C s C₀ laws (RecordCodeLegs.ofSlots (C.datum f conj) hq laws) X wsOf cOf (st x) =
    ∑ j, LiftedLetters.textWidth (routeLiftedU C f conj s C₀) laws hq (RW x).e₀
      (CExpr.selectOf X (RW x).ws (RW x).hE) j)
  (WL : WordLines M) (hsize : ∀ b, 0 < M.size b)
  (hA : TwistLaws (C.datum f conj) A act) (hT : TwistsLetters A (routeLifted C f conj s) laws)
  (mate : ∀ x : Letter, s (x.1, !x.2) = (s x)⁻¹) (hA1 : A 1 = 1)
  (hf₀ : ∀ z ∈ C₀.complexData.entries, L.complexEmbedding (f z) = z)
  (hf : ∀ z ∈ C.complexData.entries, L.complexEmbedding (f z) = z)
  {dual : Fin (2 * names.length) → Fin (2 * names.length)} (hL : (routeLifted C f conj s).TotalLines M dual)
  {r₀ : ℕ}


set_option hygiene false in
/-- The arity of the record of the text at a context. -/
local notation "𝔞" => fun x => textBlockArity C s C₀ laws (RecordCodeLegs.ofSlots (C.datum f conj) hq laws) X wsOf cOf
  (st x)
set_option hygiene false in
/-- The cast of a context. -/
local notation "𝕔" x => routeCast C f conj s laws C₀ A act readers hreaders hq (textLabelCode (C.datum f conj)) hrd hrL
  M τ X Asel Φ words op hop couponOutL carries island 𝔞 RW harity x
set_option hygiene false in
/-- The selection algebras at the cast tuples of a context. -/
local notation "𝔸" x => routeAL C f conj s laws C₀ A act readers hreaders hq (textLabelCode (C.datum f conj)) hrd hrL
  M τ X Asel Φ words op hop couponOutL carries island 𝔞 RW harity x
set_option hygiene false in
/-- The output handles at the cast tuples of a context. -/
local notation "ℍ" x => routeHoutL C f conj s laws C₀ A act readers hreaders hq (textLabelCode (C.datum f conj)) hrd hrL
  M τ X Asel Φ words op hop couponOutL carries island 𝔞 RW harity x
set_option hygiene false in
/-- The oracle at the cast tuples of a context. -/
local notation "𝕆" x => routeO C f conj s laws C₀ A act readers hreaders hq (textLabelCode (C.datum f conj)) hrd hrL
  M τ X Asel Φ words op hop couponOutL carries island 𝔞 RW harity x
set_option hygiene false in
/-- The domain at the cast tuples of a context. -/
local notation "𝔻" x => RouteD C f conj s laws C₀ A act readers hreaders hq (textLabelCode (C.datum f conj)) hrd hrL
  M τ X Asel Φ words op hop couponOutL carries island 𝔞 RW harity x
set_option hygiene false in
/-- The root at the cast tuples of a context. -/
local notation "ℝ" x => routeWalkRoot C f conj s laws C₀ A act readers hreaders hq (textLabelCode (C.datum f conj)) hrd
  hrL M τ X Asel Φ words op hop couponOutL carries island 𝔞 RW harity x
set_option hygiene false in
/-- The visible classes of the reached pairs of the route. -/
local notation "𝒱" => (routeLoopCaps C C₀ f conj s laws A mate hA1 hf₀ hf).visibleReached readers hreaders M hA hT hL

variable (lab : (x : Context) → ℕ → (Fin (𝔞 x) → Fin q) → Fin r₀) (pre : Context → FoldDefs r₀)

/-- **A word node is read by a handle at its output.** -/
theorem isLeafC_of_isWordNode {n : ℕ} {S : CouponSignature n} : ∀ c : CExpr S, IsWordNode c → IsLeafC c
  | .comp _ _, h => h.elim
  | .tensor _ _, h => h.elim
  | .select _, _ => trivial
  | .occ _, _ => trivial
  | .read _, _ => trivial
  | .table _ _ _, _ => trivial
  | .identity _, _ => trivial
  | .cup _, _ => trivial
  | .cap _, _ => trivial

section Rules

set_option hygiene false in
/-- The visited nodes of the walk at the cast tuples. -/
local notation "𝕍" x => RowVisit (C₀.datum f conj).signature (Equiv.Perm V) (Fin (𝔞 x) → Fin q)
  (fun z => ((𝔸 x) z).Sel) (textLabelCount (C.datum f conj))

variable (Bt : Context → ℕ) (tIn tOut : Context → ℕ → ℕ) (isW : Context → ℕ → Bool)
  (ok : Equiv.Perm V → Fin M.blocks → Bool)
  (hok : ∀ l c, ok l c = true ↔ (routeLiftedU C f conj s C₀).Reached M l c)
  (hvisW : ∀ x (v : 𝕍 x) t, RowVisitsAt (textLabelCode (C.datum f conj)) act (RW x).inProgram (RW x).outP (RW x).ws (𝔸 x)
    (ℍ x) carries island (ℝ x) v t → IsWordNode v.node → (∃ z, (𝔻 x) z) →
      isW x (EvenProg.rootAt t v.node) = true)

include hok hvisW in
/-- **The entries of the inputs of the word nodes at the term tables** (Lemma 14.36): when the term table at the root of
the input comb of every visited word node is the table of its selected input word on the domain under a condition that
is reachability, the entries at the bases of the word tokens are the tables of the leaves (the hypothesis `hIn` of the
leaves of the fold at `wordKeyAt` of `termKeyBase`). -/
theorem routeLeaves_hIn_of_terms
    (hTab : ∀ x (v : 𝕍 x) t, RowVisitsAt (textLabelCode (C.datum f conj)) act (RW x).inProgram (RW x).outP (RW x).ws (𝔸 x)
      (ℍ x) carries island (ℝ x) v t → IsWordNode v.node →
      ∀ {E : Σ u v, OExpr (C₀.datum f conj).signature u v} {qs : List ℕ},
        CExpr.expandVars X (RW x).ws v.node = some (E, qs) → ∀ col K z, (𝔻 x) z →
          (FoldRel (𝔻 x) (fun _ _ => False) (lab x) (pre x) (termIdx 𝒱 (Bt x) (tIn x (EvenProg.rootAt t v.node)) col K)
              z ↔
            ok v.ρ col = true ∧ (𝔻 x) z ∧
              (M.leftOf ((routeLiftedU C f conj s C₀).selWord readers hreaders (((𝔸 x) z).den (v.σ z))
                (leftLift (routeLiftedU C f conj s C₀).σ E.1 v.ρ)) col).bind
                  ((𝒱).classOf (leftLift (routeLiftedU C f conj s C₀).σ E.1 v.ρ)) = some K)) :
    ∀ x (v : 𝕍 x) t, RowVisitsAt (textLabelCode (C.datum f conj)) act (RW x).inProgram (RW x).outP (RW x).ws (𝔸 x)
      (ℍ x) carries island (ℝ x) v t → IsWordNode v.node →
    ∀ {E : Σ u v, OExpr (C₀.datum f conj).signature u v} {qs : List ℕ},
      CExpr.expandVars X (RW x).ws v.node = some (E, qs) → ∀ col K z, (𝔻 x) z →
        (FoldRel (𝔻 x) (fun _ _ => False) (lab x) (pre x)
            ((fun x t => wordKeyAt M.blocks (𝒱).classes (termKeyBase (isW x t) (Bt x) (tIn x t) (termWidth 𝒱))) x
              (EvenProg.rootAt t v.node) col K) z ↔
          (routeLiftedU C f conj s C₀).Reached M v.ρ col ∧ (𝔻 x) z ∧
            (M.leftOf ((routeLiftedU C f conj s C₀).selWord readers hreaders (((𝔸 x) z).den (v.σ z))
              (leftLift (routeLiftedU C f conj s C₀).σ E.1 v.ρ)) col).bind
                ((𝒱).classOf (leftLift (routeLiftedU C f conj s C₀).σ E.1 v.ρ)) = some K) := by
  intro x v t hv hw E qs hE col K z hz
  show FoldRel (𝔻 x) (fun _ _ => False) (lab x) (pre x)
    (wordKeyAt M.blocks (𝒱).classes (termKeyBase (isW x (EvenProg.rootAt t v.node)) (Bt x)
      (tIn x (EvenProg.rootAt t v.node)) (termWidth 𝒱)) col K) z ↔ _
  rw [hvisW x v t hv hw ⟨z, hz⟩, wordKeyAt_termKeyBase, hTab x v t hv hw hE col K z hz, hok]

include hok hvisW in
/-- **The entries of the outputs of the word nodes at the term tables** (Lemma 14.36): as `routeLeaves_hIn_of_terms` at
the root of the output comb, with the selected output word; the output of a word node is the output of its handle at
its input moved by the label `1` (`outOL_leaf`), which the handle reads as its input. -/
theorem routeLeaves_hOut_of_terms
    (hHm : ∀ x (v : 𝕍 x) t, RowVisitsAt (textLabelCode (C.datum f conj)) act (RW x).inProgram (RW x).outP (RW x).ws (𝔸 x)
      (ℍ x) carries island (ℝ x) v t → IsWordNode v.node → ∀ z, (𝔻 x) z →
        ((𝔸 x) z).den ((ℍ x) z v.node (v.y z) v.off v.ρ (((𝔸 x) z).move 1 (permLift ((RW x).inProgram v.node) v.ρ)
          (v.σ z))) = ((𝔸 x) z).den ((ℍ x) z v.node (v.y z) v.off v.ρ (v.σ z)))
    (hTab : ∀ x (v : 𝕍 x) t, RowVisitsAt (textLabelCode (C.datum f conj)) act (RW x).inProgram (RW x).outP (RW x).ws (𝔸 x)
      (ℍ x) carries island (ℝ x) v t → IsWordNode v.node →
      ∀ {E : Σ u v, OExpr (C₀.datum f conj).signature u v} {qs : List ℕ},
        CExpr.expandVars X (RW x).ws v.node = some (E, qs) → ∀ col K z, (𝔻 x) z →
          (FoldRel (𝔻 x) (fun _ _ => False) (lab x) (pre x) (termIdx 𝒱 (Bt x) (tOut x (EvenProg.rootAt t v.node)) col K)
              z ↔
            ok v.ρ col = true ∧ (𝔻 x) z ∧
              (M.leftOf ((routeLiftedU C f conj s C₀).selWord readers hreaders
                (((𝔸 x) z).den ((ℍ x) z v.node (v.y z) v.off v.ρ (v.σ z)))
                (leftLift (routeLiftedU C f conj s C₀).σ E.2.1 v.ρ)) col).bind
                  ((𝒱).classOf (leftLift (routeLiftedU C f conj s C₀).σ E.2.1 v.ρ)) = some K)) :
    ∀ x (v : 𝕍 x) t, RowVisitsAt (textLabelCode (C.datum f conj)) act (RW x).inProgram (RW x).outP (RW x).ws (𝔸 x)
      (ℍ x) carries island (ℝ x) v t → IsWordNode v.node →
    ∀ {E : Σ u v, OExpr (C₀.datum f conj).signature u v} {qs : List ℕ},
      CExpr.expandVars X (RW x).ws v.node = some (E, qs) → ∀ col K z, (𝔻 x) z →
        (FoldRel (𝔻 x) (fun _ _ => False) (lab x) (pre x)
            ((fun x t => wordKeyAt M.blocks (𝒱).classes (termKeyBase (isW x t) (Bt x) (tOut x t) (termWidth 𝒱))) x
              (EvenProg.rootAt t v.node) col K) z ↔
          (routeLiftedU C f conj s C₀).Reached M v.ρ col ∧ (𝔻 x) z ∧
            (M.leftOf ((routeLiftedU C f conj s C₀).selWord readers hreaders
              (v.outSel readers (textLabelCode (C.datum f conj)) act (RW x).inProgram (RW x).outP (RW x).ws (𝔸 x) (ℍ x) z)
              (leftLift (routeLiftedU C f conj s C₀).σ E.2.1 v.ρ)) col).bind
                ((𝒱).classOf (leftLift (routeLiftedU C f conj s C₀).σ E.2.1 v.ρ)) = some K) := by
  intro x v t hv hw E qs hE col K z hz
  have hO : v.outSel readers (textLabelCode (C.datum f conj)) act (RW x).inProgram (RW x).outP (RW x).ws (𝔸 x) (ℍ x) z =
      ((𝔸 x) z).den ((ℍ x) z v.node (v.y z) v.off v.ρ (v.σ z)) := by
    unfold RowVisit.outSel
    rw [outOL_leaf _ _ _ _ _ _ _ v.node (isLeafC_of_isWordNode _ hw)]
    exact hHm x v t hv hw z hz
  show FoldRel (𝔻 x) (fun _ _ => False) (lab x) (pre x)
    (wordKeyAt M.blocks (𝒱).classes (termKeyBase (isW x (EvenProg.rootAt t v.node)) (Bt x)
      (tOut x (EvenProg.rootAt t v.node)) (termWidth 𝒱)) col K) z ↔ _
  rw [hO, hvisW x v t hv hw ⟨z, hz⟩, wordKeyAt_termKeyBase, hTab x v t hv hw hE col K z hz, hok]

end Rules

end Words

end SymPlGH.Record.Direct
