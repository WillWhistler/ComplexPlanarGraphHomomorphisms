module

public import SymPlGH.Even.Direct.Route.RouteSupportData
public import SymPlGH.Evaluation.Odd.Record.Row.RowWordBlocks
public import SymPlGH.Evaluation.Odd.Record.Row.RowLeafDispatch
public import SymPlGH.Evaluation.Odd.Record.Row.RowLabelAssoc
public import SymPlGH.Evaluation.Odd.Record.Row.RowLeafGate

/-!
# The blocks of the word nodes of the walk at the route

Lemma 14.36 (the supports and the output classes of the identities, the read cups and the read caps of the walk
are word tables, the word read at its positions), with the quotient lemma (Lemma 12.4).

At a word node of the walk at the cast tuples, the word tables of its input and of its output are definitions before
the nodes (the entries `idxIn`, `idxOut` at its root token, a column and a class), whose relations at a reached column
and a class are, on the domain, the tuples at which the selected word carries the column into the class. The blocks of
the identities, of the read cups and of the read caps are the blocks of unions of these entries (`idBlock`,
`wordNodeBlock`), and they denote the supports and the output classes of these nodes by the rules of
the nodes (`routeLeaves_identity`, `routeLeaves_cup`, `routeLeaves_cap`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Summation SymPlGH.Problem.CaiChen SymPlGH.Statement
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Complexity.Structured

section Blocks

variable {r : ℕ} (nb nC : ℕ)

/-- **The block of an identity**: at a column the union over the classes of the entries `idx col K` of the word table
of its input, at a column and a class that entry. -/
def idBlock (idx : Fin nb → Fin nC → ℕ) : FoldDefs r :=
  unionBlock nb nC (fun col => (List.finRange nC).map fun K => (([] : List ℕ), [idx col K]))
    (fun col K => [(([] : List ℕ), [idx col K])])

/-- **The block of a word node with the word table `tIdx` of its support and `oIdx` of its output**: at a column the
union over the classes of the entries `tIdx col K`, at a column and a class the entry `oIdx col K`. -/
def wordNodeBlock (tIdx oIdx : Fin nb → Fin nC → ℕ) : FoldDefs r :=
  unionBlock nb nC (fun col => wordPieces nC (tIdx col) fun _ => [[]]) (fun col K => [([], [oIdx col K])])

/-- The block of a word node is the block of unions with one entry at every class. -/
theorem wordNodeBlock_eq (tIdx oIdx : Fin nb → Fin nC → ℕ) :
    wordNodeBlock (r := r) nb nC tIdx oIdx =
      unionBlock nb nC (fun col => (List.finRange nC).map fun K => (([] : List ℕ), [tIdx col K]))
        (fun col K => [(([] : List ℕ), [oIdx col K])]) := by
  unfold wordNodeBlock wordPieces
  congr 1
  funext col
  simp only [List.map_cons, List.map_nil]
  exact List.map_eq_flatMap.symm

/-- **The template of the blocks of the word nodes**: at a column, at every class, the key of the column and the class
in the table of the support (the second table when `bS`), at a column and a class the key in the table of the output
(the second when `bO`). -/
def wordTmpl (bS bO : Bool) : List (List (List (Bool × ℕ))) :=
  List.ofFn (fun col : Fin nb => (List.finRange nC).map fun K : Fin nC => [(bS, (col : ℕ) * nC + (K : ℕ))]) ++
    List.ofFn (fun p : Fin (nb * nC) => [[(bO, (outCol nb nC p : ℕ) * nC + (outCls nb nC p : ℕ))]])

/-- **The template of the blocks of the word nodes placed at the bases of two tables** is the block of unions with the
keys of the columns and the classes after the bases. -/
theorem placeTemplate_wordTmpl (bS bO : Bool) (a b : ℕ) :
    EvenProg.placeTemplate (r₀ := r) a b (wordTmpl nb nC bS bO) =
      unionBlock nb nC
        (fun col => (List.finRange nC).map fun K : Fin nC =>
          (([] : List ℕ), [(if bS then b else a) + ((col : ℕ) * nC + (K : ℕ))]))
        (fun col K => [(([] : List ℕ), [(if bO then b else a) + ((col : ℕ) * nC + (K : ℕ))])]) := by
  simp [EvenProg.placeTemplate, wordTmpl, unionBlock, List.map_append, List.map_ofFn, Function.comp_def]

end Blocks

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

variable (hpos : ∀ a, 0 < readers a) (hcount : ∀ x, 0 < (C.datum f conj).readerCount x)
  (hτ : SlotTwist (routeLiftedU C f conj s C₀) A act readers hreaders τ)
  (hΦall : ∀ x, (C.datum f conj).letterSort x ∈ Φ) (hτΦ : ∀ t x, (τ t x).1 ∈ Φ ↔ x.1 ∈ Φ)
  (couponLetters : ∀ ρ k g (tu : TSel readers), tu.letters = (C₀.datum f conj).signature.input k →
    (couponOutL ρ k g tu).letters = (C₀.datum f conj).signature.output k)
  (hact1 : ∀ t, act t 1 = 1) (hR : TwistsReaders A (routeLifted C f conj s) readers hreaders)
  (lab : (x : Context) → ℕ → (Fin (𝔞 x) → Fin q) → Fin r₀) (pre : Context → FoldDefs r₀)
  (idxIn idxOut : Context → ℕ → Fin M.blocks → Fin (𝒱).classes → ℕ)

section Rules

set_option hygiene false in
/-- The visited nodes of the walk at the cast tuples. -/
local notation "𝕍" x => RowVisit (C₀.datum f conj).signature (Equiv.Perm V) (Fin (𝔞 x) → Fin q)
  (fun z => ((𝔸 x) z).Sel) (textLabelCount (C.datum f conj))

variable
  (hIn : ∀ x (v : 𝕍 x) t, RowVisitsAt (textLabelCode (C.datum f conj)) act (RW x).inProgram (RW x).outP (RW x).ws (𝔸 x)
      (ℍ x) carries island (ℝ x) v t → IsWordNode v.node →
    ∀ {E : Σ u v, OExpr (C₀.datum f conj).signature u v} {qs : List ℕ},
      CExpr.expandVars X (RW x).ws v.node = some (E, qs) → ∀ col K z, (𝔻 x) z →
        (FoldRel (𝔻 x) (fun _ _ => False) (lab x) (pre x) (idxIn x (EvenProg.rootAt t v.node) col K) z ↔
          (routeLiftedU C f conj s C₀).Reached M v.ρ col ∧ (𝔻 x) z ∧
            (M.leftOf ((routeLiftedU C f conj s C₀).selWord readers hreaders (((𝔸 x) z).den (v.σ z))
              (leftLift (routeLiftedU C f conj s C₀).σ E.1 v.ρ)) col).bind
                ((𝒱).classOf (leftLift (routeLiftedU C f conj s C₀).σ E.1 v.ρ)) = some K))
  (hOut : ∀ x (v : 𝕍 x) t, RowVisitsAt (textLabelCode (C.datum f conj)) act (RW x).inProgram (RW x).outP (RW x).ws (𝔸 x)
      (ℍ x) carries island (ℝ x) v t → IsWordNode v.node →
    ∀ {E : Σ u v, OExpr (C₀.datum f conj).signature u v} {qs : List ℕ},
      CExpr.expandVars X (RW x).ws v.node = some (E, qs) → ∀ col K z, (𝔻 x) z →
        (FoldRel (𝔻 x) (fun _ _ => False) (lab x) (pre x) (idxOut x (EvenProg.rootAt t v.node) col K) z ↔
          (routeLiftedU C f conj s C₀).Reached M v.ρ col ∧ (𝔻 x) z ∧
            (M.leftOf ((routeLiftedU C f conj s C₀).selWord readers hreaders
              (v.outSel readers (textLabelCode (C.datum f conj)) act (RW x).inProgram (RW x).outP (RW x).ws (𝔸 x) (ℍ x) z)
              (leftLift (routeLiftedU C f conj s C₀).σ E.2.1 v.ρ)) col).bind
                ((𝒱).classOf (leftLift (routeLiftedU C f conj s C₀).σ E.2.1 v.ρ)) = some K))
  (hInLt : ∀ x t col K, idxIn x t col K < (pre x).length) (hOutLt : ∀ x t col K, idxOut x t col K < (pre x).length)

include hpos hcount WL hsize hτ hΦall hτΦ couponLetters hact1 hR hIn hInLt in
/-- **The block of an identity of the walk denotes its support and its output classes** (Lemma 14.36; the field
`leaves` of the fold at the identities): the entries of the word table of its input at its root token are the tables
of the class into which its selected input word carries a reached column (`hIn`), so the block of unions of these
entries denotes them (`routeSupport_identity`). -/
theorem routeLeaves_identity (x : Context) {v : 𝕍 x} {t : ℕ}
    (hv : RowVisitsAt (textLabelCode (C.datum f conj)) act (RW x).inProgram (RW x).outP (RW x).ws (𝔸 x) (ℍ x) carries island
      (ℝ x) v t) {w : ℕ × Bool} (hn : v.node = .identity w) {B : ℕ} {rel : ℕ → (Fin (𝔞 x) → Fin q) → Prop}
    (hrel : ∀ j < (pre x).length, rel j = FoldRel (𝔻 x) (fun _ _ => False) (lab x) (pre x) j)
    (hB : (pre x).length ≤ B)
    (hblk : BlockRel M.blocks (𝒱).classes (rel := rel) B
      (fun col z => v.suppAt WL (routeLiftedU C f conj s C₀) readers hreaders (routeMat C₀ f conj) A act couponOutL
        hsize (textLabelCode (C.datum f conj)) hrd hrL X (RW x).ws (RW x).wp Asel (𝕆 x) (𝔸 x) (𝔻 x) col z)
      (fun col K z => v.outCls (routeLiftedU C f conj s C₀) readers hreaders (textLabelCode (C.datum f conj)) act
        (RW x).inProgram (RW x).outP (RW x).ws (𝔸 x) (ℍ x) 𝒱 (𝔻 x) col K z)) :
    DenotesAt (𝔻 x) (lab x) B (idBlock M.blocks (𝒱).classes (idxIn x (EvenProg.rootAt t v.node))) rel := by
  have hE : CExpr.expandVars X (RW x).ws v.node =
      some (⟨_, _, SymPlGH.Evaluation.Odd.Record.Expr.id ((portWordAt (RW x).ws w).map X.letterOf)⟩, []) := by
    rw [hn]
    rfl
  refine routeSupport_identity (C := C) (f := f) (conj := conj) (s := s) (laws := laws) (C₀ := C₀) (A := A) (act := act)
      (readers := readers) (hreaders := hreaders) (hq := hq) (code := textLabelCode (C.datum f conj)) (hrd := hrd)
      (hrL := hrL) (M := M) (τ := τ) (X := X) (Asel := Asel) (Φ := Φ) (words := words) (op := op) (hop := hop)
      (couponOutL := couponOutL) (carries := carries) (island := island) (arity := 𝔞) (RW := RW) (harity := harity)
      (hpos := hpos) (hcount := hcount) (WL := WL) (hsize := hsize) (hτ := hτ) (hΦall := hΦall) (hτΦ := hτΦ)
      (couponLetters := couponLetters) (hact1 := hact1) (hA := hA) (hT := hT) (hR := hR) (mate := mate) (hA1 := hA1)
      (hf₀ := hf₀) (hf := hf) (hL := hL) x (lab x) hv hn (fun col K => idxIn x (EvenProg.rootAt t v.node) col K)
    (fun col K => lt_of_lt_of_le (hInLt x _ col K) hB) (fun col K z hz => ?_) hblk
  rw [hrel _ (hInLt x _ col K)]
  exact hIn x v t hv (by rw [hn]; trivial) hE col K z hz

include hOut hOutLt in
/-- **The block of a read cup of the walk denotes its support and its output classes on a domain `Dz` inside the
domain of the walk** (Lemma 14.36; the field `leaves` of the fold at the read cups): at a tuple of `Dz` the support
at a reached column is the union over the classes of the tables of the class into which its selected output word
carries the column (the rule of the read cups at the tuples of the gate `Zg`, `hRule`), the entries of the word table
of its output (`hOut`), and its output class is that entry. -/
theorem routeLeaves_cup (x : Context) (Dz : (x : Context) → (Fin (𝔞 x) → Fin q) → Prop)
    (Zg : ∀ x, RouteTuples C f conj s laws C₀ hq X (RW x).ws (RW x).hE → Prop)
    (hDzZ : ∀ z, Dz x z → (𝔻 x) z ∧ Zg x ((𝕔 x) z))
    (hRule : ∀ (v₁ : RowVisit (C₀.datum f conj).signature (Equiv.Perm V)
        (RouteTuples C f conj s laws C₀ hq X (RW x).ws (RW x).hE) (fun z => ((RW x).AL z).Sel)
        (textLabelCount (C.datum f conj))) t,
      RowVisitsAt (textLabelCode (C.datum f conj)) act (RW x).inProgram (RW x).outP (RW x).ws (RW x).AL (RW x).HoutL carries
        island (RW x).root v₁ t → ∀ {w : ℕ × Bool}, v₁.node = .cup w →
      ∀ {E : Σ u v, OExpr (C₀.datum f conj).signature u v} {qs : List ℕ},
        CExpr.expandVars X (RW x).ws v₁.node = some (E, qs) → ∀ col z, Zg x z →
          (v₁.suppAt WL (routeLiftedU C f conj s C₀) readers hreaders (routeMat C₀ f conj) A act couponOutL hsize
              (textLabelCode (C.datum f conj)) hrd hrL X (RW x).ws (RW x).wp Asel (RW x).O (RW x).AL (RW x).D col z ↔
            (RW x).D z ∧ ∃ K, (routeLiftedU C f conj s C₀).Reached M v₁.ρ col ∧ (RW x).D z ∧
              (M.leftOf ((routeLiftedU C f conj s C₀).selWord readers hreaders
                (v₁.outSel readers (textLabelCode (C.datum f conj)) act (RW x).inProgram (RW x).outP (RW x).ws (RW x).AL
                  (RW x).HoutL z)
                (leftLift (routeLiftedU C f conj s C₀).σ E.2.1 v₁.ρ)) col).bind
                  ((𝒱).classOf (leftLift (routeLiftedU C f conj s C₀).σ E.2.1 v₁.ρ)) = some K))
    {v : 𝕍 x} {t : ℕ}
    (hv : RowVisitsAt (textLabelCode (C.datum f conj)) act (RW x).inProgram (RW x).outP (RW x).ws (𝔸 x) (ℍ x) carries island
      (ℝ x) v t) {w : ℕ × Bool} (hn : v.node = .cup w) {B : ℕ} {rel : ℕ → (Fin (𝔞 x) → Fin q) → Prop}
    (hrel : ∀ j < (pre x).length, rel j = FoldRel (Dz x) (fun _ _ => False) (lab x) (pre x) j)
    (hB : (pre x).length ≤ B)
    (hblk : BlockRel M.blocks (𝒱).classes (rel := rel) B
      (fun col z => v.suppAt WL (routeLiftedU C f conj s C₀) readers hreaders (routeMat C₀ f conj) A act couponOutL
        hsize (textLabelCode (C.datum f conj)) hrd hrL X (RW x).ws (RW x).wp Asel (𝕆 x) (𝔸 x) (Dz x) col z)
      (fun col K z => v.outCls (routeLiftedU C f conj s C₀) readers hreaders (textLabelCode (C.datum f conj)) act
        (RW x).inProgram (RW x).outP (RW x).ws (𝔸 x) (ℍ x) 𝒱 (Dz x) col K z)) :
    DenotesAt (Dz x) (lab x) B (wordNodeBlock M.blocks (𝒱).classes (idxOut x (EvenProg.rootAt t v.node))
      (idxOut x (EvenProg.rootAt t v.node))) rel := by
  have hsub : ∀ z, Dz x z → (𝔻 x) z := fun z hz => (hDzZ z hz).1
  obtain ⟨v₁, hv₁, rfl⟩ := RowVisitsAt.exists_comap (𝕔 x) hv
  obtain ⟨E, qs, hE⟩ := expands_of_rowVisits (code := textLabelCode (C.datum f conj)) (act := act) (inProgram := (RW x).inProgram)
    (outP := (RW x).outP) (ws := (RW x).ws) (AL := (RW x).AL) (HoutL := (RW x).HoutL) (carries := carries)
    (island := island) (X := X) (v₀ := (RW x).root) ⟨_, _, (RW x).hE⟩ v₁ hv₁.row_visits
  have hlift : permLift ((RW x).outP v₁.node) v₁.ρ = leftLift (routeLiftedU C f conj s C₀).σ E.2.1 v₁.ρ := by
    rw [(RW x).houtP v₁.node hE]
    rfl
  refine denotesAt_wordBlock M.blocks (𝒱).classes _ _ (fun _ _ => [[]])
    (fun col K => lt_of_lt_of_le (hOutLt x _ col K) hB)
    (fun col K => lt_of_lt_of_le (hOutLt x _ col K) hB) (fun _ _ ex hex j hj => by
      rw [List.mem_singleton.mp hex] at hj
      exact absurd hj List.not_mem_nil) hblk (fun col z => ?_) (fun col K z => ?_)
  · by_cases hz : Dz x z
    swap
    · exact iff_of_false (fun h => hz h.2.1) (fun h => hz h.1)
    obtain ⟨h𝔻, hZ⟩ := hDzZ z hz
    have hr := hRule v₁ t hv₁ hn hE col ((𝕔 x) z) hZ
    simp only [RowVisit.suppAt, RowVisit.supp] at hr ⊢
    constructor
    · rintro ⟨hR, -, hnz⟩
      obtain ⟨-, K, hK⟩ := hr.mp ⟨hR, h𝔻, hnz⟩
      refine ⟨hz, K, ?_, [], List.mem_singleton_self _, fun j hj => absurd hj List.not_mem_nil⟩
      rw [hrel _ (hOutLt x _ col K)]
      exact (foldRel_sub hsub (pre x) _ z).mpr ⟨(hOut x _ t hv (by rw [hn]; trivial) hE col K z h𝔻).mpr hK, hz⟩
    · rintro ⟨-, K, hK, -⟩
      rw [hrel _ (hOutLt x _ col K)] at hK
      obtain ⟨hR, -, hnz⟩ := hr.mpr ⟨h𝔻, K,
        (hOut x _ t hv (by rw [hn]; trivial) hE col K z h𝔻).mp ((foldRel_sub hsub (pre x) _ z).mp hK).1⟩
      exact ⟨hR, hz, hnz⟩
  · rw [hrel _ (hOutLt x _ col K), foldRel_sub hsub (pre x) _ z]
    constructor
    · intro h
      refine ⟨h.1, (hOut x _ t hv (by rw [hn]; trivial) hE col K z (hsub z h.1)).mpr ⟨h.2.1, hsub z h.1, ?_⟩, h.1⟩
      have h3 := h.2.2
      dsimp only [RowVisit.comap] at h3
      rw [hlift] at h3
      exact h3
    · rintro ⟨hz, h, -⟩
      obtain ⟨hR, -, hK⟩ := (hOut x _ t hv (by rw [hn]; trivial) hE col K z (hsub z hz)).mp h
      refine ⟨hz, hR, ?_⟩
      dsimp only [RowVisit.comap]
      rw [hlift]
      exact hK

include hIn hOut hInLt hOutLt in
/-- **The block of a read cap of the walk denotes its support and its output classes on a domain `Dz` inside the
domain of the walk** (Lemma 14.36; the field `leaves` of the fold at the read caps): at a tuple of `Dz` the support
at a reached column is the union over the classes of the tables of the class into which its selected input word
carries the column (the rule of the read caps at the tuples of the gate `Zg`, `hRule`), the entries of the word table
of its input (`hIn`), and its output class is the entry of the word table of its output (`hOut`). -/
theorem routeLeaves_cap (x : Context) (Dz : (x : Context) → (Fin (𝔞 x) → Fin q) → Prop)
    (Zg : ∀ x, RouteTuples C f conj s laws C₀ hq X (RW x).ws (RW x).hE → Prop)
    (hDzZ : ∀ z, Dz x z → (𝔻 x) z ∧ Zg x ((𝕔 x) z))
    (hRule : ∀ (v₁ : RowVisit (C₀.datum f conj).signature (Equiv.Perm V)
        (RouteTuples C f conj s laws C₀ hq X (RW x).ws (RW x).hE) (fun z => ((RW x).AL z).Sel)
        (textLabelCount (C.datum f conj))) t,
      RowVisitsAt (textLabelCode (C.datum f conj)) act (RW x).inProgram (RW x).outP (RW x).ws (RW x).AL (RW x).HoutL carries
        island (RW x).root v₁ t → ∀ {w : ℕ × Bool}, v₁.node = .cap w →
      ∀ {E : Σ u v, OExpr (C₀.datum f conj).signature u v} {qs : List ℕ},
        CExpr.expandVars X (RW x).ws v₁.node = some (E, qs) → ∀ col z, Zg x z →
          (v₁.suppAt WL (routeLiftedU C f conj s C₀) readers hreaders (routeMat C₀ f conj) A act couponOutL hsize
              (textLabelCode (C.datum f conj)) hrd hrL X (RW x).ws (RW x).wp Asel (RW x).O (RW x).AL (RW x).D col z ↔
            (RW x).D z ∧ ∃ K, (routeLiftedU C f conj s C₀).Reached M v₁.ρ col ∧ (RW x).D z ∧
              (M.leftOf ((routeLiftedU C f conj s C₀).selWord readers hreaders (((RW x).AL z).den (v₁.σ z))
                (leftLift (routeLiftedU C f conj s C₀).σ E.1 v₁.ρ)) col).bind
                  ((𝒱).classOf (leftLift (routeLiftedU C f conj s C₀).σ E.1 v₁.ρ)) = some K))
    {v : 𝕍 x} {t : ℕ}
    (hv : RowVisitsAt (textLabelCode (C.datum f conj)) act (RW x).inProgram (RW x).outP (RW x).ws (𝔸 x) (ℍ x) carries island
      (ℝ x) v t) {w : ℕ × Bool} (hn : v.node = .cap w) {B : ℕ} {rel : ℕ → (Fin (𝔞 x) → Fin q) → Prop}
    (hrel : ∀ j < (pre x).length, rel j = FoldRel (Dz x) (fun _ _ => False) (lab x) (pre x) j)
    (hB : (pre x).length ≤ B)
    (hblk : BlockRel M.blocks (𝒱).classes (rel := rel) B
      (fun col z => v.suppAt WL (routeLiftedU C f conj s C₀) readers hreaders (routeMat C₀ f conj) A act couponOutL
        hsize (textLabelCode (C.datum f conj)) hrd hrL X (RW x).ws (RW x).wp Asel (𝕆 x) (𝔸 x) (Dz x) col z)
      (fun col K z => v.outCls (routeLiftedU C f conj s C₀) readers hreaders (textLabelCode (C.datum f conj)) act
        (RW x).inProgram (RW x).outP (RW x).ws (𝔸 x) (ℍ x) 𝒱 (Dz x) col K z)) :
    DenotesAt (Dz x) (lab x) B (wordNodeBlock M.blocks (𝒱).classes (idxIn x (EvenProg.rootAt t v.node))
      (idxOut x (EvenProg.rootAt t v.node))) rel := by
  have hsub : ∀ z, Dz x z → (𝔻 x) z := fun z hz => (hDzZ z hz).1
  obtain ⟨v₁, hv₁, rfl⟩ := RowVisitsAt.exists_comap (𝕔 x) hv
  obtain ⟨E, qs, hE⟩ := expands_of_rowVisits (code := textLabelCode (C.datum f conj)) (act := act) (inProgram := (RW x).inProgram)
    (outP := (RW x).outP) (ws := (RW x).ws) (AL := (RW x).AL) (HoutL := (RW x).HoutL) (carries := carries)
    (island := island) (X := X) (v₀ := (RW x).root) ⟨_, _, (RW x).hE⟩ v₁ hv₁.row_visits
  have hlift : permLift ((RW x).outP v₁.node) v₁.ρ = leftLift (routeLiftedU C f conj s C₀).σ E.2.1 v₁.ρ := by
    rw [(RW x).houtP v₁.node hE]
    rfl
  refine denotesAt_wordBlock M.blocks (𝒱).classes _ _ (fun _ _ => [[]])
    (fun col K => lt_of_lt_of_le (hInLt x _ col K) hB)
    (fun col K => lt_of_lt_of_le (hOutLt x _ col K) hB) (fun _ _ ex hex j hj => by
      rw [List.mem_singleton.mp hex] at hj
      exact absurd hj List.not_mem_nil) hblk (fun col z => ?_) (fun col K z => ?_)
  · by_cases hz : Dz x z
    swap
    · exact iff_of_false (fun h => hz h.2.1) (fun h => hz h.1)
    obtain ⟨h𝔻, hZ⟩ := hDzZ z hz
    have hr := hRule v₁ t hv₁ hn hE col ((𝕔 x) z) hZ
    simp only [RowVisit.suppAt, RowVisit.supp] at hr ⊢
    constructor
    · rintro ⟨hR, -, hnz⟩
      obtain ⟨-, K, hK⟩ := hr.mp ⟨hR, h𝔻, hnz⟩
      refine ⟨hz, K, ?_, [], List.mem_singleton_self _, fun j hj => absurd hj List.not_mem_nil⟩
      rw [hrel _ (hInLt x _ col K)]
      exact (foldRel_sub hsub (pre x) _ z).mpr ⟨(hIn x _ t hv (by rw [hn]; trivial) hE col K z h𝔻).mpr hK, hz⟩
    · rintro ⟨-, K, hK, -⟩
      rw [hrel _ (hInLt x _ col K)] at hK
      obtain ⟨hR, -, hnz⟩ := hr.mpr ⟨h𝔻, K,
        (hIn x _ t hv (by rw [hn]; trivial) hE col K z h𝔻).mp ((foldRel_sub hsub (pre x) _ z).mp hK).1⟩
      exact ⟨hR, hz, hnz⟩
  · rw [hrel _ (hOutLt x _ col K), foldRel_sub hsub (pre x) _ z]
    constructor
    · intro h
      refine ⟨h.1, (hOut x _ t hv (by rw [hn]; trivial) hE col K z (hsub z h.1)).mpr ⟨h.2.1, hsub z h.1, ?_⟩, h.1⟩
      have h3 := h.2.2
      dsimp only [RowVisit.comap] at h3
      rw [hlift] at h3
      exact h3
    · rintro ⟨hz, h, -⟩
      obtain ⟨hR, -, hK⟩ := (hOut x _ t hv (by rw [hn]; trivial) hE col K z (hsub z hz)).mp h
      refine ⟨hz, hR, ?_⟩
      dsimp only [RowVisit.comap]
      rw [hlift]
      exact hK

set_option hygiene false in
/-- The support of a visited node of the walk at the cast tuples on a domain. -/
local notation "𝕊" v => fun (D : (Fin (𝔞 x) → Fin q) → Prop) col z => RowVisit.suppAt WL (routeLiftedU C f conj s C₀)
  readers hreaders (routeMat C₀ f conj) A act couponOutL hsize (textLabelCode (C.datum f conj)) hrd hrL X (RW x).ws
  (RW x).wp Asel (𝕆 x) (𝔸 x) D v col z

set_option hygiene false in
/-- The third segment: the legs, then the further labels and the last labels. -/
local notation "𝔉" => (((uniformSegment markersP Vals labL queryP read).append TS).append RS)

include hpos hcount WL hsize hτ hΦall hτΦ couponLetters hact1 in
/-- **The blocks of the leaves of kind F of the walk denote their supports and their output classes** (Lemma 14.36, Kind
F; the field `leaves` of the fold at these leaves): the third segment of the labels is the segment of the legs, then
the further labels (`TS`) and the last labels (`RS`), grouped either way (`labelsLab_append_assoc`,
`labelsRds_append_assoc`), and at every visited leaf of kind F the legs of its token are its codes and the slots of its
input selection (`hlab`), so its template placed at the first fibre of its legs denotes them
(`routeSupport_leafF`). -/
theorem routeLeaves_kindF {bits : BitEncoding Context}
    (markersP : Program Context (List Unit) bits (listBitEncoding unitBitEncoding)) (Vals : List (Fin r₀))
    (labL : (x : Context) → ℕ → (Fin (𝔞 x) → Fin q) → Fin r₀)
    (queryP : Program ((Context × ℕ) × List (Fin q)) (Fin r₀) (labelQueryBits bits q) (finBitEncoding r₀))
    (read : ∀ x ℓ (a : Fin (𝔞 x) → Fin q), queryP.run ((x, ℓ), List.ofFn a) = labL x ℓ a)
    (W K TS RS : LabelSegment bits q r₀ 𝔞) (rest : Context → FoldDefs r₀) (hd : textLabelCount (C.datum f conj) ≤ r₀)
    (hs : Fintype.card (Σ a : Fin (C₀.datum f conj).letters, Fin (readers a)) ≤ r₀) (By Kd : ℕ) (dl : Fin r₀)
    (hBy : ∀ x (v : 𝕍 x) t, RowVisitsAt (textLabelCode (C.datum f conj)) act (RW x).inProgram
        (RW x).outP (RW x).ws (𝔸 x) (ℍ x) carries island (ℝ x) v t →
      ((∃ k, v.node = .occ k) ∨ IsReaderBlock carries island v.node) → nVars v.node ≤ By)
    (hKd : ∀ x (v : 𝕍 x) t, RowVisitsAt (textLabelCode (C.datum f conj)) act (RW x).inProgram
        (RW x).outP (RW x).ws (𝔸 x) (ℍ x) carries island (ℝ x) v t →
      ((∃ k, v.node = .occ k) ∨ IsReaderBlock carries island v.node) → inLen (RW x).ws v.node ≤ Kd)
    (hlegs : ∀ x (v : 𝕍 x) t, RowVisitsAt (textLabelCode (C.datum f conj)) act (RW x).inProgram
        (RW x).outP (RW x).ws (𝔸 x) (ℍ x) carries island (ℝ x) v t →
      ((∃ k, v.node = .occ k) ∨ IsReaderBlock carries island v.node) →
      EvenProg.rootAt t v.node * (By + Kd) + (By + Kd) ≤ (markersP.run x).length)
    (hlab : ∀ x (v : 𝕍 x) t, RowVisitsAt (textLabelCode (C.datum f conj)) act (RW x).inProgram
        (RW x).outP (RW x).ws (𝔸 x) (ℍ x) carries island (ℝ x) v t →
      ((∃ k, v.node = .occ k) ∨ IsReaderBlock carries island v.node) → ∀ j < By + Kd, ∀ z, (𝔻 x) z →
      labL x (EvenProg.rootAt t v.node * (By + Kd) + j) z =
        legValue By r₀ hd hs dl (v.y z) ((((𝔸 x) z).den (v.σ z)).take Kd) j)
    (hV : ∀ x (v : 𝕍 x) t, RowVisitsAt (textLabelCode (C.datum f conj)) act (RW x).inProgram
        (RW x).outP (RW x).ws (𝔸 x) (ℍ x) carries island (ℝ x) v t →
      ((∃ k, v.node = .occ k) ∨ IsReaderBlock carries island v.node) → ∀ j < By + Kd, ∀ z, (𝔻 x) z →
      labL x (EvenProg.rootAt t v.node * (By + Kd) + j) z ∈ Vals) :
    ∀ x (v : 𝕍 x) t, RowVisitsAt (textLabelCode (C.datum f conj)) act (RW x).inProgram
        (RW x).outP (RW x).ws (𝔸 x) (ℍ x) carries island (ℝ x) v t →
      ((∃ k, v.node = .occ k) ∨ IsReaderBlock carries island v.node) →
      ∀ (B : ℕ) (rel : ℕ → (Fin (𝔞 x) → Fin q) → Prop),
      (∀ j < (fibreDefs id (labelsRds W K 𝔉 x) ++ rest x).length,
        rel j = FoldRel (𝔻 x) (fun _ _ => False) (labelsLab W K 𝔉 x) (fibreDefs id (labelsRds W K 𝔉 x) ++ rest x) j) →
      (fibreDefs id (labelsRds W K 𝔉 x) ++ rest x).length ≤ B →
      BlockRel M.blocks (𝒱).classes (rel := rel) B
        (fun col z => v.suppAt WL (routeLiftedU C f conj s C₀) readers hreaders (routeMat C₀ f conj) A act couponOutL
          hsize (textLabelCode (C.datum f conj)) hrd hrL X (RW x).ws (RW x).wp Asel (𝕆 x) (𝔸 x) (𝔻 x) col z)
        (fun col K z => v.outCls (routeLiftedU C f conj s C₀) readers hreaders (textLabelCode (C.datum f conj)) act
          (RW x).inProgram (RW x).outP (RW x).ws (𝔸 x) (ℍ x) 𝒱 (𝔻 x) col K z) →
        DenotesAt (𝔻 x) (labelsLab W K 𝔉 x) B
          (EvenProg.placeTemplate ((thirdFibreBaseProgram W K).run x + EvenProg.rootAt t v.node * (By + Kd) * Vals.length) 0
            (leafTmplF WL (routeLiftedU C f conj s C₀) readers hreaders (routeMat C₀ f conj) A act couponOutL hsize
              (textLabelCode (C.datum f conj)) hrL X 𝒱 By v.ρ v.node Vals (By + Kd))) rel := by
  intro x v t hv hF B rel hrel hB hblk
  rw [labelsLab_append_assoc, labelsRds_append_assoc] at hrel
  rw [labelsRds_append_assoc] at hB
  rw [labelsLab_append_assoc]
  exact routeSupport_leafF (C := C) (f := f) (conj := conj) (s := s) (laws := laws) (C₀ := C₀) (A := A) (act := act)
      (readers := readers) (hreaders := hreaders) (hq := hq) (code := textLabelCode (C.datum f conj)) (hrd := hrd)
      (hrL := hrL) (M := M) (τ := τ) (X := X) (Asel := Asel) (Φ := Φ) (words := words) (op := op) (hop := hop)
      (couponOutL := couponOutL) (carries := carries) (island := island) (arity := 𝔞) (RW := RW) (harity := harity)
      (hpos := hpos) (hcount := hcount) (WL := WL) (hsize := hsize) (hτ := hτ) (hΦall := hΦall) (hτΦ := hτΦ)
      (couponLetters := couponLetters) (hact1 := hact1) markersP Vals labL queryP read W K (TS.append RS) 𝒱 x (rest x)
    hv hF hd hs By Kd dl (hBy x v t hv hF) (hKd x v t hv hF) (hlegs x v t hv hF) (hlab x v t hv hF) (hV x v t hv hF)
    hrel hB hblk

end Rules

end Words

end SymPlGH.Record.Direct
