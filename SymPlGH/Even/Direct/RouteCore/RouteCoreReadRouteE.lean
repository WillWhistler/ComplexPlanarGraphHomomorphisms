module

public import SymPlGH.Even.Direct.RouteCore.RouteCoreReadRouteC
public import SymPlGH.Even.Direct.Route.RouteEnvIn
public import SymPlGH.Even.Direct.Route.RouteUntypedWindows
public import SymPlGH.Even.Direct.RecordWordBridge
public import SymPlGH.Even.Direct.Route.RouteProbeProgTD
public import SymPlGH.Even.Direct.Typed.TypedProgramLetters
public import SymPlGH.Even.Direct.LetterFitEntries
public import SymPlGH.Even.Direct.Compile.CompileWordCaps
public import SymPlGH.Even.Direct.Route.RouteTokNamedAt
public import SymPlGH.Even.Direct.Route.RouteNamedPorts
public import SymPlGH.Even.Direct.Route.RouteHandleRouteKL
public import SymPlGH.Util.WithoutInfoTrees
public import SymPlGH.Even.Direct.RouteCore.Notation

/-!
# The places of the readings of an island core at the entries of the route

Lemmas 14.36 and 14.37, at the lifts of the
letters (Section 14).

At an entry of the route the environment of the walk is the program of the environment of the entry
(`routeEnvInP`): the expression with its addresses moved, the compact program, and the base program at the typed
program. Its base holds the windows of the typed program and the typed merged table of the turn slots
(`routeEnvIn_facts`), so the facts of `routeCoreLeafReads_routeC` on the base hold with the turns of the entry
(`entryTurns`) at the values of the group words at the leaves of the tuple (`entryVals`).

* The values of the word nodes follow the lifts of their turn coordinates when every entry of the table off the leaves
  reads one run from the left lift of its output and the values at the leaves have references of at most one letter
  (`routeLiftsFollow_tables`), so the kinds of the turn coordinates fit the typed letters of the data
  (`kindsFitC_of_follow`).
* The leaf entries of the route are finitely many and the port words of a leaf read letters with names of the datum, so
  one bound of the turn slots holds at every leaf (`RouteIslandC.leafTR`); the kept leaves have the bound
  `RouteIslandC.leafTRK`, and its maximum with the bound of the local entries bounds the turn coordinates of the local
  and leaf entries of every expression (`KT := turnKR`).
* When the words at the port addresses of the expression carry names of the datum, so do the tokens and the port words
  of its leaves and local coupons (`CExpr.tokNamed_of_addrsIn`, `CExpr.portWords_named_of_addrsIn`).

* The split of the values at the strips, the read cups and the read caps at their letter midpoints keeps their letters
  (`decoSelLetters_stripNorm`, `decoSelLetters_cupNorm_eq`, `decoSelLetters_capNorm_eq`) when the values are terms
  along one path and, at the read cups and caps, the midpoint lies on a reference boundary (`MidAligned`); so the
  letter fit at the merged table gives the letter fit at the turns of the entry (`wordNodesFit_letterFit_entryTurns`).

The places of the readings of a visited island core at an entry are those of `routeCoreLeafReads_routeE`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Record.Direct.CompileProg (PB NB BB tableB lensOf WInfo wIsB windowsOf nameLetterProgram)
open SymPlGH.Record.Direct.CutGraph (kPSB)
open SymPlGH.Evaluation.Odd.Record.EvenProg (LedgerOps Tok WEnvL wenvLBits WFrame wgFrBits LiftSt liftStBits
  SmallToks ntok WRes wgRsBits colBits plBits pcolBits svColBits NoDupRef letterBits permsBits swBits eBits TDBase
  envBaseProgram envBaseProgram_wins)

/-! ## The values of the word nodes following the lifts of their turn coordinates -/

section LiftsFollow

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H]
  (T : LiftedLetters RT R₀.letters H) (X : CompressedExpansion R₀.signature) (ws : WordProgram)
  (turns : List (ℕ × DecoSel R₀ ℕ)) (P : DecoProgram) (isLeaf : ℕ → Bool)
  (letterCup : ∀ a : Letter, OExpr R₀.signature [] [X.letterOf a, X.letterOf (dualLetter a)])
  (letterCap : ∀ a : Letter, OExpr R₀.signature [X.letterOf (dualLetter a), X.letterOf a] []) (rail : Letter → Bool)

/-- **The value of a word node follows the lifts of its turn coordinates** (Lemma 14.37) when every entry
of the table off the leaves reads one run from the left lift of its output: a read cup or cap reads one run, a table
entry off the leaves one run, and at a leaf the value has references of at most one letter. -/
theorem nodeLiftsFollow_tables (hcupX : ∀ w, X.cup w = some (readCup X.letterOf letterCup w))
    (hcapX : ∀ w, X.cap w = some (wordCapAt X.letterOf letterCap rail w))
    (hcup_r : ∀ a, readSlots (letterCup a) = []) (hcapR : ∀ a, readSlots (letterCap a) = [])
    (htab : ∀ l s t e, X.table l (portWordAt ws s) (portWordAt ws t) = some e → isLeaf l = false →
      ReadsInRunAt T e) (ρ : H) :
    ∀ (J : CExpr R₀.signature) (off : ℕ), (∃ E ps, CExpr.expandVars X ws J = some (E, ps)) →
      NodeLetterFit X ws (turnCoords X letterCup ws) turns P J off →
      (leafFlagOf isLeaf J = true → RefsOneLetter P ((turns.lookup off).getD (.lit []))) →
        NodeLiftsFollow T X ws (turnCoords X letterCup ws) turns P ρ J off
  | .table l s t, off, ⟨E, ps, hE⟩, hlet, hone => by
      have hE' := hE
      simp only [CExpr.expandVars, Option.map_eq_some_iff] at hE'
      obtain ⟨e, he, hEe⟩ := hE'
      cases hEe
      have hwp : turnCoords X letterCup ws (.table l s t) = readSlots e := by simp only [turnCoords, he]
      cases hl : isLeaf l
      · exact nodeLiftsFollow_of_run hE hwp hlet fun ρ' => ⟨_, htab l s t e he hl ρ'⟩
      · exact nodeLiftsFollow_of_oneLetter hE hlet (hone hl)
  | .identity q, off, ⟨E, ps, hE⟩, hlet, _ => by
      have hE' := hE
      simp only [CExpr.expandVars, Option.some.injEq] at hE'
      cases hE'
      exact nodeLiftsFollow_of_run hE rfl hlet (readsInRun_of_readSlots T rfl)
  | .cup q, off, ⟨E, ps, hE⟩, hlet, _ => by
      have hE' := hE
      simp only [CExpr.expandVars, hcupX, Option.map_some, Option.some.injEq] at hE'
      cases hE'
      refine nodeLiftsFollow_of_run hE ?_ hlet (readsInRun_readCup T X.letterOf letterCup hcup_r _)
      change _ = (readSlots (wordCup X.letterOf letterCup (portWordAt ws q))).map (· + 1) ++ _
      rw [readSlots_wordCup_of hcup_r, readSlots_readsOn]
      rfl
  | .cap q, off, ⟨E, ps, hE⟩, hlet, _ => by
      have hE' := hE
      simp only [CExpr.expandVars, hcapX, Option.map_some, Option.some.injEq] at hE'
      cases hE'
      exact nodeLiftsFollow_of_run hE (turnCoords_cap_of (hcapX _)) hlet
        (readsInRun_wordCapAt T X.letterOf letterCap hcapR rail _)
  | .comp f g, off, ⟨E, ps, hE⟩, hlet, _ => by
      have h := hlet E ps hE
      rw [show turnCoords X letterCup ws (.comp f g) = [] from rfl, List.forall₂_nil_left_iff] at h
      exact selLiftsFollow_of_run T X.letterOf P _ _ 1 (by rw [h]; rfl)
  | .tensor f g, off, ⟨E, ps, hE⟩, hlet, _ => by
      have h := hlet E ps hE
      rw [show turnCoords X letterCup ws (.tensor f g) = [] from rfl, List.forall₂_nil_left_iff] at h
      exact selLiftsFollow_of_run T X.letterOf P _ _ 1 (by rw [h]; rfl)
  | .occ k, off, ⟨E, ps, hE⟩, hlet, _ => by
      have h := hlet E ps hE
      rw [show turnCoords X letterCup ws (.occ k) = [] from rfl, List.forall₂_nil_left_iff] at h
      exact selLiftsFollow_of_run T X.letterOf P _ _ 1 (by rw [h]; rfl)
  | .read a, off, ⟨E, ps, hE⟩, hlet, _ => by
      have h := hlet E ps hE
      rw [show turnCoords X letterCup ws (.read a) = [] from rfl, List.forall₂_nil_left_iff] at h
      exact selLiftsFollow_of_run T X.letterOf P _ _ 1 (by rw [h]; rfl)
  | .select ls, off, ⟨E, ps, hE⟩, hlet, _ => by
      have h := hlet E ps hE
      rw [show turnCoords X letterCup ws (.select ls) = [] from rfl, List.forall₂_nil_left_iff] at h
      exact selLiftsFollow_of_run T X.letterOf P _ _ 1 (by rw [h]; rfl)

/-- **The values of the word nodes of an expression follow the lifts of their turn coordinates** (Section 14), from
the letters of the values at the turn coordinates (`NodeLetterFit`), the entries off the leaves reading one run, and
references of at most one letter at the leaves, at an expression with an expansion. -/
theorem routeLiftsFollow_tables (hcupX : ∀ w, X.cup w = some (readCup X.letterOf letterCup w))
    (hcapX : ∀ w, X.cap w = some (wordCapAt X.letterOf letterCap rail w))
    (hcup_r : ∀ a, readSlots (letterCup a) = []) (hcapR : ∀ a, readSlots (letterCap a) = [])
    (htab : ∀ l s t e, X.table l (portWordAt ws s) (portWordAt ws t) = some e → isLeaf l = false →
      ReadsInRunAt T e)
    (c : CExpr R₀.signature) (ρ : H) (off : ℕ) {E : Σ u v, OExpr R₀.signature u v} {ps : List ℕ}
    (hE : CExpr.expandVars X ws c = some (E, ps))
    (hlet : WordNodesFit T X ws (fun _ J off => NodeLetterFit X ws (turnCoords X letterCup ws) turns P J off) ρ c off)
    (hone : WordNodesFit T X ws (fun _ J off => leafFlagOf isLeaf J = true →
      RefsOneLetter P ((turns.lookup off).getD (.lit []))) ρ c off) :
    WordNodesFit T X ws (NodeLiftsFollow T X ws (turnCoords X letterCup ws) turns P) ρ c off :=
  WordNodesFit.mono (fun ρ J off h => nodeLiftsFollow_tables T X ws turns P isLeaf letterCup letterCap rail hcupX
      hcapX hcup_r hcapR htab ρ J off h.1.1 h.1.2 h.2) ρ c off
    (WordNodesFit.and ρ c off (WordNodesFit.and ρ c off (wordNodesFit_expands T X ws c ρ off hE) hlet) hone)

variable {T} in
/-- **A condition at the word nodes that reads neither the lift nor the expansion moves to any expansion and lift.** -/
theorem wordNodesFit_changeX {X₁ X₂ : CompressedExpansion R₀.signature} {Q Q' : CExpr R₀.signature → ℕ → Prop}
    (h : ∀ J o, IsWordNode J → Q J o → Q' J o) :
    ∀ (ρ ρ' : H) (c : CExpr R₀.signature) (off : ℕ), WordNodesFit T X₁ ws (fun _ J o => Q J o) ρ c off →
      WordNodesFit T X₂ ws (fun _ J o => Q' J o) ρ' c off
  | ρ, ρ', .comp f g, off, hc => ⟨wordNodesFit_changeX h ρ ρ' f off hc.1, wordNodesFit_changeX h ρ ρ' g _ hc.2⟩
  | _, _, .tensor f g, off, hc => ⟨wordNodesFit_changeX h _ _ f off hc.1, wordNodesFit_changeX h _ _ g _ hc.2⟩
  | _, _, .table _ _ _, off, hc => h _ off trivial hc
  | _, _, .identity _, off, hc => h _ off trivial hc
  | _, _, .cup _, off, hc => h _ off trivial hc
  | _, _, .cap _, off, hc => h _ off trivial hc
  | _, _, .occ _, _, _ => trivial
  | _, _, .read _, _, _ => trivial
  | _, _, .select _, _, _ => trivial

end LiftsFollow

/-! ## The letters of the values split at their letter midpoints -/

section SplitLetters

variable {L : ExactFieldPresentation} {R : RecordDatum L} {G : Type} (lo : Letter → Fin R.letters)
  (P : DecoProgram)

/-- The letters of a reference: the letters of the port word of its node in its orientation. -/
def selRefLetters (r : ℕ × G × Bool) : List (Fin R.letters) := ((decoWordAt P r.1 r.2.2).map Prod.fst).map lo

/-- **The midpoint of a term lies on a reference boundary**: the references within its letter midpoint carry half of
its letters. -/
def MidAligned (σ : DecoSel R G) : Prop :=
  2 * ((σ.refs.take (midRefs P.len σ)).map fun r => P.len r.1).sum = (σ.refs.map fun r => P.len r.1).sum

theorem length_selRefLetters (r : ℕ × G × Bool) : (selRefLetters lo P r).length = P.len r.1 := by
  simp [selRefLetters]

theorem length_flatten_selRefLetters (rs : List (ℕ × G × Bool)) :
    ((rs.map (selRefLetters lo P)).flatten).length = (rs.map fun r => P.len r.1).sum := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp [List.flatten_cons, length_selRefLetters, ih]

/-- **The letters of a term along one path are the letters of its references.** -/
theorem decoSelLetters_of_pathTerm : ∀ σ : DecoSel R G, PathTerm σ →
    decoSelLetters lo P σ = (σ.refs.map (selRefLetters lo P)).flatten
  | .lit s, h => by
      have hs : s = [] := h
      subst hs
      rfl
  | .ref j g b, _ => by simp [decoSelLetters, DecoSel.refs, selRefLetters]
  | .cat x y, h => by
      simp only [decoSelLetters, DecoSel.refs, List.map_append, List.flatten_append,
        decoSelLetters_of_pathTerm x h.1, decoSelLetters_of_pathTerm y h.2]
  | .dupRef _ _ _ _, h => h.elim

theorem decoSelLetters_catAll : ∀ xs : List (DecoSel R G),
    decoSelLetters lo P (DecoSel.catAll xs) = (xs.map (decoSelLetters lo P)).flatten
  | [] => rfl
  | x :: xs => by
      simp only [DecoSel.catAll, decoSelLetters, List.map_cons, List.flatten_cons, decoSelLetters_catAll xs]

variable {lo} in
/-- **A reference read in the other orientation reads the reversed dual letters.** -/
theorem selRefLetters_flip (hdual : ∀ a, lo (dualLetter a) = R.dual (lo a)) (j : ℕ) (g : G) (b : Bool) :
    selRefLetters lo P (j, g, !b) = (selRefLetters lo P (j, g, b)).reverse.map R.dual := by
  have hw : decoWordAt P j (!b) = (decoWordAt P j b).reverse.map DecoLetter.dual := by
    cases b <;> simp [decoWordAt, List.map_reverse, List.map_map, Function.comp_def, decoLetter_dual_dual]
  simp only [selRefLetters, hw, List.map_reverse, List.map_map]
  congr 1
  exact List.map_congr_left fun t _ => hdual t.1

theorem flatten_reverse_map {α β : Type} (f : α → List β) (d : β → β) : ∀ xs : List α,
    (xs.reverse.map fun r => (f r).reverse.map d).flatten = ((xs.map f).flatten.reverse).map d
  | [] => rfl
  | x :: xs => by
      have ih := flatten_reverse_map f d xs
      simp only [List.reverse_cons, List.map_append, List.flatten_append, List.map_cons, List.map_nil,
        List.flatten_cons, List.flatten_nil, List.append_nil, List.reverse_append, List.map_reverse] at ih ⊢
      rw [ih]

/-- The letters of the cup list of keys: each key in the other orientation, then the keys in the reverse order. -/
theorem decoSelLetters_cupSegs (ks : List (ℕ × Bool × G)) :
    decoSelLetters lo P (cupSegs ks) = (ks.map fun k => selRefLetters lo P (k.1, k.2.2, !k.2.1)).flatten ++
      (ks.reverse.map fun k => selRefLetters lo P (k.1, k.2.2, k.2.1)).flatten := by
  rw [cupSegs, decoSelLetters_catAll, List.map_append, List.flatten_append, List.map_map, List.map_map]
  rfl

/-- The letters of the cap list of keys: the keys in the reverse order, then each key in the other orientation. -/
theorem decoSelLetters_capSegs (ks : List (ℕ × Bool × G)) :
    decoSelLetters lo P (capSegs ks) = (ks.reverse.map fun k => selRefLetters lo P (k.1, k.2.2, k.2.1)).flatten ++
      (ks.map fun k => selRefLetters lo P (k.1, k.2.2, !k.2.1)).flatten := by
  rw [capSegs, decoSelLetters_catAll, List.map_append, List.flatten_append, List.map_map, List.map_map]
  rfl

variable {lo} in
/-- **The letters of a read cup value split at its letter midpoint**: the letters of the references before the
midpoint, then their reversed duals. -/
theorem decoSelLetters_cupNorm (hdual : ∀ a, lo (dualLetter a) = R.dual (lo a)) (σ : DecoSel R G) :
    decoSelLetters lo P (cupNorm P.len σ) =
      ((σ.refs.take (midRefs P.len σ)).map (selRefLetters lo P)).flatten ++
        (((σ.refs.take (midRefs P.len σ)).map (selRefLetters lo P)).flatten.reverse).map R.dual := by
  have h1 : ((fun k => selRefLetters lo P (k.1, k.2.2, !k.2.1)) ∘ fun r : ℕ × G × Bool => (r.1, !r.2.2, r.2.1)) =
      selRefLetters lo P := by
    funext r
    simp
  have h2 : ((fun k => selRefLetters lo P (k.1, k.2.2, k.2.1)) ∘ fun r : ℕ × G × Bool => (r.1, !r.2.2, r.2.1)) =
      fun r => (selRefLetters lo P r).reverse.map R.dual := by
    funext r
    exact selRefLetters_flip P hdual r.1 r.2.1 r.2.2
  rw [cupNorm, cupMidKeys, decoSelLetters_cupSegs, List.map_map, ← List.map_reverse, List.map_map, h1, h2,
    flatten_reverse_map]

variable {lo} in
/-- **The letters of a read cap value split at its letter midpoint**: the reversed duals of the letters of the
references after the midpoint, then those letters. -/
theorem decoSelLetters_capNorm (hdual : ∀ a, lo (dualLetter a) = R.dual (lo a)) (σ : DecoSel R G) :
    decoSelLetters lo P (capNorm P.len σ) =
      (((σ.refs.drop (midRefs P.len σ)).map (selRefLetters lo P)).flatten.reverse).map R.dual ++
        ((σ.refs.drop (midRefs P.len σ)).map (selRefLetters lo P)).flatten := by
  have h1 : ((fun k => selRefLetters lo P (k.1, k.2.2, !k.2.1)) ∘ fun r : ℕ × G × Bool => (r.1, !r.2.2, r.2.1)) =
      selRefLetters lo P := by
    funext r
    simp
  have h2 : ((fun k => selRefLetters lo P (k.1, k.2.2, k.2.1)) ∘ fun r : ℕ × G × Bool => (r.1, !r.2.2, r.2.1)) =
      fun r => (selRefLetters lo P r).reverse.map R.dual := by
    funext r
    exact selRefLetters_flip P hdual r.1 r.2.1 r.2.2
  rw [capNorm, capMidKeys, decoSelLetters_capSegs, List.map_map, ← List.map_reverse, List.map_map, h1, h2,
    flatten_reverse_map]

theorem decoSelLetters_refsCat (rs : List (ℕ × G × Bool)) :
    decoSelLetters lo P (refsCat (R := R) rs) = (rs.map (selRefLetters lo P)).flatten := by
  rw [refsCat, decoSelLetters_catAll, List.map_map]
  rfl

/-- **A strip value split at its letter midpoint keeps its letters**, at a term along one path. -/
theorem decoSelLetters_stripNorm {σ : DecoSel R G} (hσ : PathTerm σ) :
    decoSelLetters lo P (stripNorm P.len σ) = decoSelLetters lo P σ := by
  unfold stripNorm
  split_ifs
  · rfl
  · rw [decoSelLetters, decoSelLetters_refsCat, decoSelLetters_refsCat, ← List.flatten_append, ← List.map_append,
      List.take_append_drop, decoSelLetters_of_pathTerm lo P σ hσ]

variable {lo P} in
/-- The letters of the references before and after the midpoint of an aligned term with letters `A ++ B`, `A` and `B`
of one length, are `A` and `B`. -/
theorem midLetters_of_aligned {σ : DecoSel R G} (hσ : PathTerm σ) (ha : MidAligned P σ) {A B : List (Fin R.letters)}
    (hAB : A.length = B.length) (hl : decoSelLetters lo P σ = A ++ B) :
    ((σ.refs.take (midRefs P.len σ)).map (selRefLetters lo P)).flatten = A ∧
      ((σ.refs.drop (midRefs P.len σ)).map (selRefLetters lo P)).flatten = B := by
  have hsplit : decoSelLetters lo P σ = ((σ.refs.take (midRefs P.len σ)).map (selRefLetters lo P)).flatten ++
      ((σ.refs.drop (midRefs P.len σ)).map (selRefLetters lo P)).flatten := by
    rw [decoSelLetters_of_pathTerm lo P σ hσ, ← List.flatten_append, ← List.map_append, List.take_append_drop]
  have hall : (σ.refs.map fun r => P.len r.1).sum = ((σ.refs.take (midRefs P.len σ)).map fun r => P.len r.1).sum +
      ((σ.refs.drop (midRefs P.len σ)).map fun r => P.len r.1).sum := by
    rw [← List.sum_append, ← List.map_append, List.take_append_drop]
  have hU := length_flatten_selRefLetters lo P (σ.refs.take (midRefs P.len σ))
  have hV := length_flatten_selRefLetters lo P (σ.refs.drop (midRefs P.len σ))
  rw [hsplit] at hl
  have hlen := congrArg List.length hl
  simp only [List.length_append] at hlen
  unfold MidAligned at ha
  have hA : ((σ.refs.take (midRefs P.len σ)).map (selRefLetters lo P)).flatten.length = A.length := by omega
  exact List.append_inj hl hA

/-- The letters of a port word and of its dual word, at datum letters with duals. -/
theorem map_dualWord_lo {lo : Letter → Fin R.letters} (hdual : ∀ a, lo (dualLetter a) = R.dual (lo a)) (w : Word) :
    (WordNode.dualWord w).map lo = ((w.map lo).reverse).map R.dual := by
  rw [CompileProg.dualWord_eq, List.map_map, List.map_reverse, List.map_reverse, List.map_map]
  congr 1
  exact List.map_congr_left fun a _ => hdual a

variable {lo P} in
/-- **A read cup value split at an aligned midpoint keeps its letters**, the word and its dual word. -/
theorem decoSelLetters_cupNorm_eq (hdual : ∀ a, lo (dualLetter a) = R.dual (lo a)) {σ : DecoSel R G}
    (hσ : PathTerm σ) (ha : MidAligned P σ) (w : Word)
    (hl : decoSelLetters lo P σ = (w ++ WordNode.dualWord w).map lo) :
    decoSelLetters lo P (cupNorm P.len σ) = decoSelLetters lo P σ := by
  rw [List.map_append] at hl
  obtain ⟨hA, -⟩ := midLetters_of_aligned hσ ha (by simp [length_dualWord]) hl
  rw [decoSelLetters_cupNorm P hdual, hA, hl, map_dualWord_lo hdual]

variable {lo P} in
/-- **A read cap value split at an aligned midpoint keeps its letters**, the dual word and the word. -/
theorem decoSelLetters_capNorm_eq (hdual : ∀ a, lo (dualLetter a) = R.dual (lo a)) {σ : DecoSel R G}
    (hσ : PathTerm σ) (ha : MidAligned P σ) (w : Word)
    (hl : decoSelLetters lo P σ = (WordNode.dualWord w ++ w).map lo) :
    decoSelLetters lo P (capNorm P.len σ) = decoSelLetters lo P σ := by
  rw [List.map_append] at hl
  obtain ⟨-, hB⟩ := midLetters_of_aligned hσ ha (by simp [length_dualWord]) hl
  rw [decoSelLetters_capNorm P hdual, hB, hl, map_dualWord_lo hdual]

variable {lo P} in
/-- A split value with no letters keeps them. -/
theorem decoSelLetters_capNorm_nil (hdual : ∀ a, lo (dualLetter a) = R.dual (lo a)) {σ : DecoSel R G}
    (hσ : PathTerm σ) (ha : MidAligned P σ) (hl : decoSelLetters lo P σ = []) :
    decoSelLetters lo P (capNorm P.len σ) = decoSelLetters lo P σ := by
  obtain ⟨-, hB⟩ := midLetters_of_aligned (A := []) (B := []) hσ ha rfl hl
  rw [decoSelLetters_capNorm P hdual, hB, hl]
  rfl

end SplitLetters

/-! ## The letter fit at the split values -/

section NormFit

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H]
  (T : LiftedLetters RT R₀.letters H) (X : CompressedExpansion R₀.signature) (ws : WordProgram)
  (turns : List (ℕ × DecoSel R₀ ℕ)) (P : DecoProgram) (stripL : ℕ → Bool) (trLabel : ℕ)
  (letterCup : ∀ a : Letter, OExpr R₀.signature [] [X.letterOf a, X.letterOf (dualLetter a)])
  (letterCap : ∀ a : Letter, OExpr R₀.signature [X.letterOf (dualLetter a), X.letterOf a] []) (rail : Letter → Bool)

variable {T X ws} in
/-- A condition at every word node gives a condition implied by it at the word nodes. -/
theorem wordNodesFit_mono_isWord {Q Q' : H → CExpr R₀.signature → ℕ → Prop}
    (h : ∀ ρ J off, IsWordNode J → Q ρ J off → Q' ρ J off) :
    ∀ (ρ : H) (c : CExpr R₀.signature) (off : ℕ), WordNodesFit T X ws Q ρ c off → WordNodesFit T X ws Q' ρ c off
  | ρ, .comp f g, off, hc => ⟨wordNodesFit_mono_isWord h ρ f off hc.1, wordNodesFit_mono_isWord h ρ g _ hc.2⟩
  | ρ, .tensor f g, off, hc => ⟨wordNodesFit_mono_isWord h _ f off hc.1, wordNodesFit_mono_isWord h ρ g _ hc.2⟩
  | ρ, .table _ _ _, off, hc => h ρ _ off trivial hc
  | ρ, .identity _, off, hc => h ρ _ off trivial hc
  | ρ, .cup _, off, hc => h ρ _ off trivial hc
  | ρ, .cap _, off, hc => h ρ _ off trivial hc
  | _, .occ _, _, _ => trivial
  | _, .read _, _, _ => trivial
  | _, .select _, _, _ => trivial

/-- **The turn coordinates of a word node carry the readers of the letters of its split value** (Lemma 14.37,
decision of the split at the letter midpoint): a strip value split at its midpoint keeps its letters when it is a
term along one path, and a read cup or read cap value when, moreover, its midpoint lies on a reference boundary; the
other values are not split. -/
theorem nodeLetterFit_normTurns (hcupX : ∀ w, X.cup w = some (readCup X.letterOf letterCup w))
    (hcapX : ∀ w, X.cap w = some (wordCapAt X.letterOf letterCap rail w))
    (hcup_r : ∀ a, readSlots (letterCup a) = []) (hcapR : ∀ a, readSlots (letterCap a) = [])
    (hdual : ∀ a, X.letterOf (dualLetter a) = R₀.dual (X.letterOf a)) (kinds : List ℕ) (J : CExpr R₀.signature)
    (off : ℕ) (hJ : IsWordNode J) (hk : kinds.getD off 0 = (wordKinds stripL trLabel J).getD 0 0)
    (hlet : NodeLetterFit X ws (turnCoords X letterCup ws) turns P J off)
    (hpath : (wordKinds stripL trLabel J).getD 0 0 ≠ 0 → PathTerm ((turns.lookup off).getD (.lit [])))
    (halign : (wordKinds stripL trLabel J).getD 0 0 = 1 ∨ (wordKinds stripL trLabel J).getD 0 0 = 2 →
      MidAligned P ((turns.lookup off).getD (.lit []))) :
    NodeLetterFit X ws (turnCoords X letterCup ws) (normTurns P.len kinds turns) P J off := by
  intro E ps hE
  rw [getD_lookup_normTurns, hk]
  suffices hs : decoSelLetters X.letterOf P (normAt P.len ((wordKinds stripL trLabel J).getD 0 0)
      ((turns.lookup off).getD (.lit []))) = decoSelLetters X.letterOf P ((turns.lookup off).getD (.lit [])) by
    rw [hs]
    exact hlet E ps hE
  cases J with
  | table l s t =>
      change decoSelLetters X.letterOf P (normAt P.len (if (stripL l && l != trLabel) then 3 else 0) _) = _
      split_ifs with h3
      · exact decoSelLetters_stripNorm X.letterOf P (hpath (by simp [wordKinds, h3]))
      · rfl
  | identity q => rfl
  | cup q =>
      have hE' := hE
      simp only [CExpr.expandVars, hcupX, Option.map_some, Option.some.injEq] at hE'
      cases hE'
      have hwp : turnCoords X letterCup ws (.cup q) = readSlots (readCup X.letterOf letterCup (portWordAt ws q)) := by
        change _ = (readSlots (wordCup X.letterOf letterCup (portWordAt ws q))).map (· + 1) ++ _
        rw [readSlots_wordCup_of hcup_r, readSlots_readsOn]
        rfl
      have hl := letters_eq_readLetters hE hwp hlet
      rw [readLetters_readCup X.letterOf hcup_r] at hl
      exact decoSelLetters_cupNorm_eq hdual (hpath (by simp [wordKinds])) (halign (Or.inl rfl)) _ hl
  | cap q =>
      have hE' := hE
      simp only [CExpr.expandVars, hcapX, Option.map_some, Option.some.injEq] at hE'
      cases hE'
      have hl : decoSelLetters X.letterOf P ((turns.lookup off).getD (.lit [])) =
          Expr.readLetters (wordCapAt X.letterOf letterCap rail (portWordAt ws q)) :=
        letters_eq_readLetters hE (turnCoords_cap_of (hcapX _)) hlet
      unfold wordCapAt at hl
      by_cases hr : railWord rail (portWordAt ws q) = true
      · rw [ite_eq_left hr] at hl
        rw [readLetters_eq_nil_of_readSlots (readSlots_wordCap_of hcapR _)] at hl
        exact decoSelLetters_capNorm_nil hdual (hpath (by simp [wordKinds])) (halign (Or.inr rfl)) hl
      · rw [ite_eq_right hr] at hl
        rw [readLetters_readCap X.letterOf hcapR] at hl
        exact decoSelLetters_capNorm_eq hdual (hpath (by simp [wordKinds])) (halign (Or.inr rfl)) _ hl
  | comp _ _ => exact absurd hJ id
  | tensor _ _ => exact absurd hJ id
  | occ _ => exact absurd hJ id
  | read _ => exact absurd hJ id
  | select _ => exact absurd hJ id

/-- **The letter fit at the word nodes of an expression holds at the table split by the kinds of its word nodes**,
when at every word node of a split kind the value is a term along one path, its midpoint on a reference boundary at
the read cups and read caps. -/
theorem wordNodesFit_letterFit_normTurns (hcupX : ∀ w, X.cup w = some (readCup X.letterOf letterCup w))
    (hcapX : ∀ w, X.cap w = some (wordCapAt X.letterOf letterCap rail w))
    (hcup_r : ∀ a, readSlots (letterCup a) = []) (hcapR : ∀ a, readSlots (letterCap a) = [])
    (hdual : ∀ a, X.letterOf (dualLetter a) = R₀.dual (X.letterOf a)) (c : CExpr R₀.signature) (ρ : H)
    (hlet : WordNodesFit T X ws (fun _ J o => NodeLetterFit X ws (turnCoords X letterCup ws) turns P J o) ρ c 0)
    (hsplit : WordNodesFit T X ws (fun _ J o =>
      ((wordKinds stripL trLabel J).getD 0 0 ≠ 0 → PathTerm ((turns.lookup o).getD (.lit []))) ∧
      ((wordKinds stripL trLabel J).getD 0 0 = 1 ∨ (wordKinds stripL trLabel J).getD 0 0 = 2 →
        MidAligned P ((turns.lookup o).getD (.lit [])))) ρ c 0) :
    WordNodesFit T X ws (fun _ J o => NodeLetterFit X ws (turnCoords X letterCup ws)
      (normTurns P.len (wordKinds stripL trLabel c) turns) P J o) ρ c 0 :=
  wordNodesFit_mono_isWord (fun _ J o hJ h => nodeLetterFit_normTurns X ws turns P stripL trLabel letterCup letterCap
      rail hcupX hcapX hcup_r hcapR hdual _ J o hJ h.2 h.1.1 h.1.2.1 h.1.2.2) ρ c 0
    (WordNodesFit.and ρ c 0 (WordNodesFit.and ρ c 0 hlet hsplit) (wordNodesFit_kinds_self stripL trLabel T X ws ρ c))

end NormFit

/-! ## The base of the environment of an entry -/

section EntryBase

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {laws : RT.Laws} {M : MoritaLines RT laws}
  {hsize : ∀ b, 0 < M.size b} {Λ : Type} [CommGroup Λ] {val : Λ →* L.Kˣ} (Tb : EvenTables M hsize Λ val)
  (LB : LedgerOps Λ) (Gl : List ℕ) {d : ℕ} (code : RT.Perms ↪ Fin d)
  (trProgram : Program (Letter × ℕ) ℕ (prodBitEncoding letterBits NB) NB)
  (leafP : Program (RT.Perms × SelWord RT) (Fin M.blocks → Tb.Entry) (prodBitEncoding permsBits swBits)
    (colBits Tb LB)) (LK : ℕ)
  (cupFbP : Program (Word × RT.Perms × SelWord RT × Fin M.blocks) Tb.Entry
      (prodBitEncoding (listBitEncoding letterBits) (prodBitEncoding permsBits (prodBitEncoding swBits
        (finBitEncoding M.blocks)))) (eBits Tb LB))
  (capFbP : Program (Word × RT.Perms × SelWord RT × SelWord RT × Fin M.blocks) Tb.Entry
      (prodBitEncoding (listBitEncoding letterBits) (prodBitEncoding permsBits (prodBitEncoding swBits
        (prodBitEncoding swBits (finBitEncoding M.blocks))))) (eBits Tb LB))
  (clP : Program ℕ (Fin RT.letters) NB (finBitEncoding RT.letters))
  (trFbP : Program (Word × ℕ × RT.Perms × SelWord RT × Fin M.blocks) Tb.Entry
    (prodBitEncoding (listBitEncoding letterBits) (prodBitEncoding NB (prodBitEncoding permsBits (prodBitEncoding swBits
      (finBitEncoding M.blocks))))) (eBits Tb LB)) (FbW Ks K : ℕ)
  {H : Type} [Group H] [Fintype H] (T : LiftedLetters RT R₀.letters H)
  (hreaders : ∀ l a, RT.readerCount (T.lo l a) = R₀.readerCount a) (X : CompressedExpansion R₀.signature)
  (letterP : Program (ℕ × Bool) ℕ PB NB) (letter_run : ∀ x, letterP.run x = (X.letterOf x).val)
  (tl : Letter → H → Letter) (tlP : Program (Letter × H) Letter (prodBitEncoding PB (liftBits H)) PB)
  (htl : ∀ x l, tlP.run (x, l) = tl x l) (act : H → RT.Perms → RT.Perms)
  (slot0 : (a : Fin R₀.letters) → Fin (R₀.readerCount a))
  (loProgram : Program Letter (Fin R₀.letters) letterBits (finBitEncoding R₀.letters))
  (railP : Program (ℕ × Bool) Bool (prodBitEncoding NB BB) BB) (hrail : ∀ a, railP.run (dualLetter a) = railP.run a)
  (leafFlagP : Program ℕ Bool NB BB) {I : Type} (eI : BitEncoding I)

variable
  (exprP : Program (I × List (Fin d)) (CExpr R₀.signature) (entryInBits eI d) compressBits)
  (PcP : Program (I × List (Fin d)) DecoProgram (entryInBits eI d) decoProgramBits)
  (phiP : Program (I × List (Fin d)) (List (ℕ × ℕ)) (entryInBits eI d) tableB)
  (sharedP : Program (I × List (Fin d)) (SharedPositions R₀) (entryInBits eI d) (sharedPositionsBits R₀))
  (origTP origIP : Program (I × List (Fin d)) (List (ℕ × List (KeyPiece R₀))) (entryInBits eI d) (kPSB R₀))
  (marksProgram : Program (I × List (Fin d)) (List ((ℕ × ℕ) × ℕ)) (entryInBits eI d)
    (listBitEncoding (prodBitEncoding (prodBitEncoding NB NB) NB)))
  (trLabel : ℕ) (stripLP : Program ℕ Bool NB BB)

/-- **The turns of an entry** (Lemma 14.37): the merged table of the turn slots of the entry, with the rails
put back and the values at the strip keys normalized. -/
def entryTurns (y : I × List (Fin d)) : List (ℕ × DecoSel R₀ ℕ) :=
  normTurns (compactProg (sharedP.run y) (PcP.run y)).len
    (wordKinds stripLP.run trLabel (routeExpr (exprP.run y) (phiP.run y)))
    (routeMerged (sharedP.run y) (PcP.run y) (phiP.run y) railP.run (sharedP.run y).turns (origTP.run y)).1

/-- **The values of the members of the turns of an entry**: the values of the group words at the leaves of its
tuple. -/
def entryVals (y : I × List (Fin d)) : ℕ → RT.Perms := fun k =>
  (routeWordVals code T X act (eraseDecorated (compactProg (sharedP.run y) (PcP.run y)))
    (routeExpr (exprP.run y) (phiP.run y)) y.2
    (routeMerged (sharedP.run y) (PcP.run y) (phiP.run y) railP.run (sharedP.run y).turns (origTP.run y)).2).getD k 1

/-- **The facts of the base of the environment of an entry** (Lemma 14.37): the program of the environment returns
the compact program and the expression with its addresses moved, and its base holds the windows of the typed program
and, when the pieces at the keys are pure, the typed table of the turns of the entry at the values of the group
words at the leaves of the tuple. -/
theorem routeEnvIn_facts (c₀ : CExpr RT.signature) {y : I × List (Fin d)} {c : CExpr R₀.signature}
    {P : DecoProgram} {y' : List (Fin d)} {b : TDBase Tb Gl}
    (h : (routeEnvInP Tb LB Gl code trProgram leafP LK cupFbP capFbP clP trFbP FbW Ks K T hreaders X letterP letter_run tl
      tlP htl act slot0 loProgram railP hrail leafFlagP eI exprP PcP phiP sharedP origTP origIP marksProgram trLabel stripLP
        c₀).run y = (((c, P), y'), b)) :
    compactProg (sharedP.run y) (PcP.run y) = P ∧ routeExpr (exprP.run y) (phiP.run y) = c ∧
      b.2.1 = windowsOf K (eraseDecorated (typedDecoProgram T X.letterOf tl P)) ∧
      ∀ isLeaf : ℕ → Bool, (∀ l, leafFlagP.run l = isLeaf l) →
        (∀ o ∈ moveOrigins (phiP.run y) (origTP.run y), ∀ q ∈ o.2, PiecePure P railP.run q) →
        b.2.2.1 = tdOTabMix T X.letterOf hreaders P
          ((entryTurns railP eI exprP PcP phiP sharedP origTP trLabel stripLP y).map fun p =>
            (p.1, p.2.map (entryVals code T X act railP eI exprP PcP phiP sharedP origTP y)))
          (wordLeftOffsets T X (eraseDecorated P) c) (wordLeafFlags isLeaf c) := by
  have h1 := routeEnvInProgram_run Tb LB Gl code trProgram leafP LK cupFbP capFbP clP trFbP FbW Ks K T hreaders X letterP letter_run
    tl tlP htl act slot0 loProgram railP hrail leafFlagP eI exprP PcP phiP sharedP origTP origIP marksProgram trLabel stripLP c₀ y
  have ht := routeEnvIn_tables Tb LB Gl code trProgram leafP LK cupFbP capFbP clP trFbP FbW Ks K T hreaders X letterP
    letter_run tl tlP htl act slot0 loProgram railP hrail leafFlagP eI exprP PcP phiP sharedP origTP origIP marksProgram trLabel
    stripLP c₀ y
  rw [h] at h1 ht
  simp only [Prod.mk.injEq] at h1
  obtain ⟨⟨⟨hc, hP⟩, -⟩, hb⟩ := h1
  subst hc hP
  refine ⟨rfl, rfl, by rw [hb, envBaseProgram_wins], fun isLeaf hleaf hq => ?_⟩
  rw [congrArg Prod.fst ht, routeOTabProgram_run code T hreaders X letterP letter_run act railP hrail leafFlagP eI exprP PcP
    phiP sharedP origTP trLabel stripLP isLeaf hleaf y hq]
  rfl

omit [Fintype H] in
/-- **The values at the leaves of the turns of an entry have references of at most one letter** when the values at
the leaves of its merged table have: a leaf is no strip, so its value is not split. -/
theorem wordNodesFit_oneLetter_entryTurns (y : I × List (Fin d)) {c : CExpr R₀.signature}
    (hc : routeExpr (exprP.run y) (phiP.run y) = c) (stripL isLeaf : ℕ → Bool) (hstrip : ∀ l, stripLP.run l = stripL l)
    (hleafS : ∀ l, isLeaf l = true → stripL l = false) (ws : WordProgram) (P : DecoProgram) (ρ : H)
    (h : WordNodesFit T X ws (fun _ J o => leafFlagOf isLeaf J = true → RefsOneLetter P
      (((routeMerged (sharedP.run y) (PcP.run y) (phiP.run y) railP.run (sharedP.run y).turns
        (origTP.run y)).1.lookup o).getD (.lit []))) ρ c 0) :
    WordNodesFit T X ws (fun _ J o => leafFlagOf isLeaf J = true → RefsOneLetter P
      (((entryTurns railP eI exprP PcP phiP sharedP origTP trLabel stripLP y).lookup o).getD (.lit []))) ρ c 0 := by
  subst hc
  refine WordNodesFit.mono (fun _ J o hq hl => ?_) ρ _ 0
    (WordNodesFit.and ρ _ 0 h (wordNodesFit_kinds_self stripLP.run trLabel T X ws ρ _))
  cases J with
  | table l s t =>
      simp only [leafFlagOf] at hl
      have hk : (wordKinds stripLP.run trLabel (routeExpr (exprP.run y) (phiP.run y))).getD o 0 = 0 := by
        rw [hq.2]
        simp [wordKinds, hstrip, hleafS l hl]
      unfold entryTurns
      rw [getD_lookup_normTurns, hk, normAt_zero]
      exact hq.1 hl
  | _ => simp [leafFlagOf] at hl

omit [Fintype H] in
/-- **The letter fit at the turns of an entry** from the letter fit at its merged table: the split of the values at
the strips, the read cups and the read caps keeps their letters (`wordNodesFit_letterFit_normTurns`). -/
theorem wordNodesFit_letterFit_entryTurns (y : I × List (Fin d)) {c : CExpr R₀.signature}
    (hc : routeExpr (exprP.run y) (phiP.run y) = c) {P : DecoProgram}
    (hP : compactProg (sharedP.run y) (PcP.run y) = P) (stripL : ℕ → Bool) (hstrip : ∀ l, stripLP.run l = stripL l)
    (letterCup : ∀ a : Letter, OExpr R₀.signature [] [X.letterOf a, X.letterOf (dualLetter a)])
    (letterCap : ∀ a : Letter, OExpr R₀.signature [X.letterOf (dualLetter a), X.letterOf a] []) (railC : Letter → Bool)
    (hcupX : ∀ w, X.cup w = some (readCup X.letterOf letterCup w))
    (hcapX : ∀ w, X.cap w = some (wordCapAt X.letterOf letterCap railC w))
    (hcup_r : ∀ a, readSlots (letterCup a) = []) (hcapR : ∀ a, readSlots (letterCap a) = [])
    (hdual : ∀ a, X.letterOf (dualLetter a) = R₀.dual (X.letterOf a)) (ws : WordProgram) (ρ : H)
    (hlet : WordNodesFit T X ws (fun _ J o => NodeLetterFit X ws (turnCoords X letterCup ws)
      (routeMerged (sharedP.run y) (PcP.run y) (phiP.run y) railP.run (sharedP.run y).turns (origTP.run y)).1 P J o)
      ρ c 0)
    (hsplit : WordNodesFit T X ws (fun _ J o =>
      ((wordKinds stripL trLabel J).getD 0 0 ≠ 0 → PathTerm (((routeMerged (sharedP.run y) (PcP.run y) (phiP.run y)
        railP.run (sharedP.run y).turns (origTP.run y)).1.lookup o).getD (.lit []))) ∧
      ((wordKinds stripL trLabel J).getD 0 0 = 1 ∨ (wordKinds stripL trLabel J).getD 0 0 = 2 →
        MidAligned P (((routeMerged (sharedP.run y) (PcP.run y) (phiP.run y) railP.run (sharedP.run y).turns
          (origTP.run y)).1.lookup o).getD (.lit [])))) ρ c 0) :
    WordNodesFit T X ws (fun _ J o => NodeLetterFit X ws (turnCoords X letterCup ws)
      (entryTurns railP eI exprP PcP phiP sharedP origTP trLabel stripLP y) P J o) ρ c 0 := by
  subst hc hP
  have hs : stripLP.run = stripL := funext hstrip
  unfold entryTurns
  rw [hs]
  exact wordNodesFit_letterFit_normTurns T X ws _ _ stripL trLabel letterCup letterCap railC hcupX hcapX hcup_r hcapR
    hdual _ ρ hlet hsplit

end EntryBase

/-! ## The bound of the turn slots of the leaves of the route -/

section LeafBound

variable {K' : Type} [Field K'] {e : K' →+* ℂ} {names : List ℕ} {dimOf : ℕ → ℕ} {V : Type} [Fintype V]
  [DecidableEq V] {L : ExactFieldPresentation} [StarRing L.K]
  {C : EvenDatumCore K' e names dimOf} {TD : EvenDatumCore K' e (typedNames V names) (typedDimOf dimOf)}
  {f : ℂ → L.K} {conj : L.K →+* L.K} {s : Letter → Equiv.Perm V} {laws : (TD.datum f conj).Laws}
  {B : Equiv.Perm V → Matrix (TD.datum f conj).Reg (TD.datum f conj).Reg L.K}
  {M : MoritaLines (TD.datum f conj) laws} {rail : Letter → Bool}
  {table : ℕ → (u v : Word) → Option (OExpr (C.datum f conj).signature (u.map C.lo) (v.map C.lo))}
  {TR : ReplayTable L.K} {NT : NodeTables (C.datum f conj).signature} {states : Set MacroState}

namespace RouteIslandC

variable (D : RouteIslandC C TD f conj s laws B M rail table TR NT states) (railT : Letter → Bool)

/-- **The letter fit of a word node at the table of the route holds at the kept table** (Lemma 14.37): an entry of
the kept table is an entry of the table, with the same reader slots. -/
theorem nodeLetterFit_keptTable (ws : WordProgram) (turns : List (ℕ × DecoSel (C.datum f conj) ℕ))
    (P : DecoProgram) (J : CExpr (C.datum f conj).signature) (off : ℕ) (hJ : IsWordNode J)
    (h : NodeLetterFit (C.routeExpansion f conj railT table) ws (turnCoords (C.routeExpansion f conj railT table)
      (letterCupOf (R := C.datum f conj) C.lo (C.lo_dual_datum (f := f) (conj := conj))) ws) turns P J off) :
    NodeLetterFit (C.routeExpansion f conj railT D.keptTable) ws (turnCoords (C.routeExpansion f conj railT D.keptTable)
      (letterCupOf (R := C.datum f conj) C.lo (C.lo_dual_datum (f := f) (conj := conj))) ws) turns P J off := by
  cases J with
  | table l s' t =>
      intro E ps hE
      have hE' := hE
      simp only [CExpr.expandVars, Option.map_eq_some_iff] at hE'
      obtain ⟨e', he, hEe⟩ := hE'
      have he' : (C.routeExpansion f conj railT table).table l (portWordAt ws s') (portWordAt ws t) = some e' :=
        (D.keptTable_some he).1
      have hX : CExpr.expandVars (C.routeExpansion f conj railT table) ws (.table l s' t) = some (E, ps) := by
        have hm : CExpr.expandVars (C.routeExpansion f conj railT table) ws (.table l s' t) =
            ((C.routeExpansion f conj railT table).table l (portWordAt ws s') (portWordAt ws t)).map
              fun e => (⟨_, _, e⟩, []) := rfl
        rw [hm, he']
        exact congrArg some hEe
      have hw : turnCoords (C.routeExpansion f conj railT D.keptTable)
          (letterCupOf (R := C.datum f conj) C.lo (C.lo_dual_datum (f := f) (conj := conj))) ws (.table l s' t) =
          turnCoords (C.routeExpansion f conj railT table)
            (letterCupOf (R := C.datum f conj) C.lo (C.lo_dual_datum (f := f) (conj := conj))) ws (.table l s' t) := by
        simp only [turnCoords, he, he']
        rfl
      rw [hw]
      exact h E ps hX
  | identity q => exact h
  | cup q => exact h
  | cap q => exact h
  | comp _ _ => exact absurd hJ id
  | tensor _ _ => exact absurd hJ id
  | occ _ => exact absurd hJ id
  | read _ => exact absurd hJ id
  | select _ => exact absurd hJ id

/-- **The letter fit at the word nodes of an expression at the table of the route holds at the kept table.** -/
theorem wordNodesFit_letterFit_keptTable {RT : RecordDatum L} {H : Type} [Group H]
    (T : LiftedLetters RT (C.datum f conj).letters H) (ws : WordProgram)
    (turns : List (ℕ × DecoSel (C.datum f conj) ℕ)) (P : DecoProgram) (ρ : H) (c : CExpr (C.datum f conj).signature)
    (off : ℕ)
    (h : WordNodesFit T (C.routeExpansion f conj railT table) ws (fun _ J o => NodeLetterFit
      (C.routeExpansion f conj railT table) ws (turnCoords (C.routeExpansion f conj railT table)
        (letterCupOf (R := C.datum f conj) C.lo (C.lo_dual_datum (f := f) (conj := conj))) ws) turns P J o) ρ c off) :
    WordNodesFit T (C.routeExpansion f conj railT D.keptTable) ws (fun _ J o => NodeLetterFit
      (C.routeExpansion f conj railT D.keptTable) ws (turnCoords (C.routeExpansion f conj railT D.keptTable)
        (letterCupOf (R := C.datum f conj) C.lo (C.lo_dual_datum (f := f) (conj := conj))) ws) turns P J o) ρ c off :=
  wordNodesFit_changeX ws (fun J o hJ hq => D.nodeLetterFit_keptTable railT ws turns P J o hJ hq) ρ ρ c off h

end RouteIslandC

end LeafBound

section RouteEA

variable {K' : Type} [Field K'] {e' : K' →+* ℂ} {nms : List ℕ} {dimOf : ℕ → ℕ} {Vt : Type} [Fintype Vt]
  [DecidableEq Vt] {L : ExactFieldPresentation} [StarRing L.K]
  {Cd : EvenDatumCore K' e' nms dimOf} {TDd : EvenDatumCore K' e' (typedNames Vt nms) (typedDimOf dimOf)}
  {fd : ℂ → L.K} {cj : L.K →+* L.K} {sV : Letter → Equiv.Perm Vt} {laws : (TDd.datum fd cj).Laws}
  {B : Equiv.Perm Vt → Matrix (TDd.datum fd cj).Reg (TDd.datum fd cj).Reg L.K}
  {M : MoritaLines (TDd.datum fd cj) laws} {rail : Letter → Bool}
  {table : ℕ → (u v : Word) → Option (OExpr (Cd.datum fd cj).signature (u.map Cd.lo) (v.map Cd.lo))}
  {TR : ReplayTable L.K} {NT₀ : NodeTables (Cd.datum fd cj).signature} {states : Set MacroState}
  (RI : RouteIslandC Cd TDd fd cj sV laws B M rail table TR NT₀ states) (railT : Letter → Bool)
  {hsize : ∀ b, 0 < M.size b} {Λ : Type} [CommGroup Λ] {val : Λ →* L.Kˣ} (Tb : EvenTables M hsize Λ val)
  (LB : LedgerOps Λ) (Gl : List ℕ) (d : ℕ)

without_info_trees
open scoped Notation.RTr_2
without_info_trees
open scoped Notation.R0r_2
without_info_trees
open scoped Notation.HV_2
without_info_trees
open scoped Notation.TL_2
without_info_trees
open scoped Notation.XR_2
without_info_trees
open scoped Notation.KR_2
without_info_trees
set_option hygiene false in
/-- The program of the environment of an entry of the route. -/
local notation "ENVR" => routeEnvInP Tb LB Gl code trProgram leafP LK cupFbP capFbP clP trFbP FbW Ks KR (TL) hreaders (XR)
  (nameLetterProgram nms) (routeLetter_val Cd) (routeTypedLetter nms sV) tlP htl act slot0 loProgram railP hrail leafFlagP
  eI exprP PcP phiP sharedP origTP origIP marksProgram trLabel stripLP c₀
without_info_trees
open scoped Notation.FACTS_2
without_info_trees
set_option hygiene false in
/-- The turns of the entry at a tuple. -/
local notation "TZR" => fun z : Fin N → Fin d => entryTurns railP eI exprP PcP phiP sharedP origTP trLabel stripLP
  (x, List.ofFn z)
without_info_trees
set_option hygiene false in
/-- The values of the members of the turns of the entry at a tuple. -/
local notation "VZR" => fun z : Fin N → Fin d => entryVals code (TL) (XR) act railP eI exprP PcP phiP sharedP origTP
  (x, List.ofFn z)
without_info_trees
set_option hygiene false in
/-- The bound of the turn slots of the local and leaf entries of the route. -/
local notation "KTR" => RI.turnKR railT
without_info_trees
set_option hygiene false in
/-- The merged table of the turn slots of the entry at a tuple. -/
local notation "MZR" => fun z : Fin N → Fin d => routeMerged (sharedP.run (x, List.ofFn z)) (PcP.run (x, List.ofFn z))
  (phiP.run (x, List.ofFn z)) railP.run (sharedP.run (x, List.ofFn z)).turns (origTP.run (x, List.ofFn z))
without_info_trees
set_option hygiene false in
/-- The expansion of the route at its table. -/
local notation "XF" => Cd.routeExpansion fd cj railT table
without_info_trees
open scoped Notation.CAP_2
without_info_trees
set_option hygiene false in
local notation "OZR" => fun z => routeOracleExt Cd fd cj railT RI.keptTable (TL) hreaders (eraseDecorated P₀) P₀
  ((TZR) z) ((VZR) z) RI.leafL c
without_info_trees
open scoped Notation.CUP_2
without_info_trees
set_option hygiene false in
local notation "KmaxR" => RI.leafNVR railT + (KTR) * RI.leafNWR railT + (KTR) + 1
without_info_trees
open scoped Notation.UW_2

variable (hreaders : ∀ l a, (RTr).readerCount ((TL).lo l a) = (R0r).readerCount a)
  (un : Fin (RTr).letters → Fin (R0r).letters) (hun : ∀ x, (RTr).readerCount x = (R0r).readerCount (un x))
  (act : HV → (RTr).Perms → (RTr).Perms)
  (leafRP leafOP : Program (WEnvL Tb Gl (R0r) HV d × WFrame (LiftSt HV (RTr).Perms) (List (Tok (RTr) × (HV × HV))))
    (WRes (Fin M.blocks → Tb.Entry) (List (Tok (RTr) × (HV × HV))))
    (prodBitEncoding (wenvLBits Tb LB Gl (R0r) HV d) (wgFrBits (liftStBits (RTr) HV) (aToksBits (RTr) HV)))
    (wgRsBits (aToksBits (RTr) HV) Tb LB))
  (islandColP : Program (WEnvL Tb Gl (R0r) HV d × (WFrame (LiftSt HV (RTr).Perms) (List (Tok (RTr) × (HV × HV))) ×
      List (Tok (RTr) × (HV × HV)))) (Fin M.blocks → Tb.Entry)
    (prodBitEncoding (wenvLBits Tb LB Gl (R0r) HV d) (prodBitEncoding (wgFrBits (liftStBits (RTr) HV) (aToksBits (RTr)
      HV))
      (aToksBits (RTr) HV))) (colBits Tb LB))
  (islandTokProgram : Program (List CToken) Bool (listBitEncoding ctokenBits) BB)
  (carriesC : Fin (R0r).signature.coupons → Bool) {I : Type} (eI : BitEncoding I)
  (code : (RTr).Perms ↪ Fin d) {d₀ : ℕ} (code₀ : (R0r).Perms ↪ Fin d₀) (PT : DecoProgram) {N : ℕ}
  (DZ : (Fin N → Fin d) → DecoReading (RTr)) (hunlo : ∀ l a, un ((TL).lo l a) = a)
  (hS : (TL).ActsOnSorts (R0r).readerCount hreaders act)
  (hconsZ : ∀ z (a : ℕ) (m : (RTr).Perms) (b : Bool), SelWord.letters (DecoSel.den PT (DZ z) (.ref a m b)) =
    (TL).word ((SelWord.letters (DecoSel.den PT (DZ z) (.ref a m b))).map un) (refLift (TL) un PT (DZ z) a b))
  (mvProgram : ATokMoveEP (TL) (R0r).readerCount hreaders un hun act (wenvLBits Tb LB Gl (R0r) HV d))
  (A : (Fin N → Fin d) → LiftSelAlg (R0r).letters (R0r).readerCount (RTr).Perms HV
    ((TL).moveSel (R0r).readerCount hreaders))
  (tm : (z : Fin N → Fin d) → (A z).Sel → DecoSel (RTr) (RTr).Perms)
  (sliceLP : Program (WEnvL Tb Gl (R0r) HV d × ℕ) (List CToken) (prodBitEncoding (wenvLBits Tb LB Gl (R0r) HV d) NB)
    (listBitEncoding ctokenBits))

variable (trProgram : Program (Letter × ℕ) ℕ (prodBitEncoding letterBits NB) NB)
  (leafP : Program ((RTr).Perms × SelWord (RTr)) (Fin M.blocks → Tb.Entry) (prodBitEncoding permsBits swBits)
    (colBits Tb LB)) (LK : ℕ)
  (cupFbP : Program (Word × (RTr).Perms × SelWord (RTr) × Fin M.blocks) Tb.Entry
      (prodBitEncoding (listBitEncoding letterBits) (prodBitEncoding permsBits (prodBitEncoding swBits
        (finBitEncoding M.blocks)))) (eBits Tb LB))
  (capFbP : Program (Word × (RTr).Perms × SelWord (RTr) × SelWord (RTr) × Fin M.blocks) Tb.Entry
      (prodBitEncoding (listBitEncoding letterBits) (prodBitEncoding permsBits (prodBitEncoding swBits
        (prodBitEncoding swBits (finBitEncoding M.blocks))))) (eBits Tb LB))
  (clP : Program ℕ (Fin (RTr).letters) NB (finBitEncoding (RTr).letters))
  (trFbP : Program (Word × ℕ × (RTr).Perms × SelWord (RTr) × Fin M.blocks) Tb.Entry
    (prodBitEncoding (listBitEncoding letterBits) (prodBitEncoding NB (prodBitEncoding permsBits (prodBitEncoding swBits
      (finBitEncoding M.blocks))))) (eBits Tb LB)) (FbW Ks : ℕ)
  (tlP : Program (Letter × HV) Letter (prodBitEncoding PB (liftBits HV)) PB)
  (htl : ∀ x l, tlP.run (x, l) = routeTypedLetter nms sV x l)
  (slot0 : (a : Fin (R0r).letters) → Fin ((R0r).readerCount a))
  (loProgram : Program Letter (Fin (R0r).letters) letterBits (finBitEncoding (R0r).letters))
  (railP : Program (ℕ × Bool) Bool (prodBitEncoding NB BB) BB) (hrail : ∀ a, railP.run (dualLetter a) = railP.run a)
  (leafFlagP : Program ℕ Bool NB BB)
  (exprP : Program (I × List (Fin d)) (CExpr (R0r).signature) (entryInBits eI d) compressBits)
  (PcP : Program (I × List (Fin d)) DecoProgram (entryInBits eI d) decoProgramBits)
  (phiP : Program (I × List (Fin d)) (List (ℕ × ℕ)) (entryInBits eI d) tableB)
  (sharedP : Program (I × List (Fin d)) (SharedPositions (R0r)) (entryInBits eI d) (sharedPositionsBits (R0r)))
  (origTP origIP : Program (I × List (Fin d)) (List (ℕ × List (KeyPiece (R0r)))) (entryInBits eI d) (kPSB (R0r)))
  (marksProgram : Program (I × List (Fin d)) (List ((ℕ × ℕ) × ℕ)) (entryInBits eI d)
    (listBitEncoding (prodBitEncoding (prodBitEncoding NB NB) NB)))
  (trLabel : ℕ) (c₀ : CExpr (RTr).signature)

without_info_trees
open scoped Notation.EL_2
without_info_trees
open scoped Notation.ALZ
without_info_trees
open scoped Notation.ILF_2
without_info_trees
open scoped Notation.IXF_2

without_info_trees
set_option hygiene false in
/-- The environment of the walk at the lifts of the expression at a tuple. -/
local notation "EZ" z => (EvenProg.envLP Tb LB Gl (TL) (XR) (nameLetterProgram nms) (routeLetter_val Cd) code act
    code₀).run
  (((c, P₀), List.ofFn z), bZ z)

without_info_trees
set_option hygiene false in
/-- The shapes of the readings at the tokens, on the environment of the walk at the lifts. -/
local notation "SHP" => EvenProg.routeShapeProgram Tb LB Gl (R0r) HV d (KmaxR) (RI.leafKOR railT) code₀ locLP stripLP leafLP
  (routeTurnLU Tb LB Gl (R0r) HV d KR UW (RI.leafKeysR railT)
      (RI.locKeysR railT) coordsK) (routeWordLenProgram Tb LB Gl (R0r) d)

without_info_trees
open scoped Notation.WkR

without_info_trees
local notation "RExpr" => SymPlGH.Evaluation.Odd.Record.Expr

without_info_trees
set_option hygiene false in
/-- The keyed handle program of the local maps at the lifts. -/
local notation "LOCP" => EvenProg.locHPKL Tb LB Gl (R0r) HV d hr Pt code hrL (XR) wt Cons lift ty lmatL (RI.locKeysR
    railT) (KTR) KR UW

without_info_trees
set_option hygiene false in
/-- The keyed handle program of the leaves at the lifts. -/
local notation "LEAFP" => EvenProg.leafHPKU Tb LB Gl (R0r) HV d hr Pt code hrL un hun wt Cons
  prowL (RI.leafKeysR railT) (RI.leafNVR railT) (RI.leafNWR railT) (KTR) (RI.leafKOR railT) KR UW expK coordsK

without_info_trees
set_option hygiene false in
/-- The keyed handles of the local maps at the tuples. -/
local notation "LHK" => fun z => localHKL code hr hrL (eraseDecorated P₀) (RI.routeWP railT P₀) (decoAlg PT (DZ z)) Pt
    (XR) ((OZR) z) wt Cons
  lift ty lmatL

without_info_trees
set_option hygiene false in
/-- The keyed handles of the leaves at the tuples. -/
local notation "PHK" => fun z => leafHKL code hr hrL (eraseDecorated P₀) (RI.routeWP railT P₀) (decoAlg PT (DZ z)) Pt
    (XR) ((OZR) z) wt Cons
  (A z) prowL (KTR)

without_info_trees
set_option hygiene false in
/-- The untyping of the letters. -/
local notation "UNL" => fun x : (Σ a : Fin (RTr).letters, Fin ((RTr).readerCount a)) =>
  (⟨un x.1, finCongr (hun x.1) x.2⟩ : Σ a : Fin (R0r).letters, Fin ((R0r).readerCount a))

without_info_trees
set_option hygiene false in
local notation "EvR" => routeCoreEval (R0r) d (TL) (R0r).readerCount hreaders Pt WkR RI.closeL RI.localL RI.stripL LHK
    SHZ PHK

without_info_trees
open scoped Notation.E0_2

without_info_trees
set_option hygiene false in
local notation "WS" => withStrips (routeCoreLabelsM Tb LB Gl (R0r) HV d (TL) (R0r).readerCount hreaders un hun act
    leafRP leafOP
  islandColP islandTokProgram carriesC eI (ENVR) (XR) (nameLetterProgram nms) (routeLetter_val Cd) code code₀ mvProgram sliceLP Pt
      locLP stripLP leafLP K0 K1 Cw ew
  LOCP LEAFP stripVPL hr (KTR) UNL (termToksProgram (RTr) HV) inLP hr0 hdir (KmaxR) (RI.leafKOR railT)
  (routeTurnLU Tb LB Gl (R0r) HV d KR UW (RI.leafKeysR railT)
      (RI.locKeysR railT) coordsK) (routeWordLenProgram Tb LB Gl (R0r) d) 1 σ₀ ξIn dD) sP
  valsS stripLab stripQ stripRead

without_info_trees
open scoped Notation.P0

without_info_trees
set_option hygiene false in
/-- The blocks of the first arms of the composites of the walk of the core, at the root tokens of the composites. -/
local notation "TOB" => tokOfBlock carriesC (isLeafC RI.leafL) (fun p : CoreVisit.Of WkR × ℕ × ℕ => p.1.row.node)
  (fun p : CoreVisit.Of WkR × ℕ × ℕ => p.2.1) (fun p : CoreVisit.Of WkR × ℕ × ℕ => p.2.2) (CoreVisit.atCL WkR)
  (CoreVisit.atCR WkR EvR RI.leafL nC carriesC) (CoreVisit.atTL WkR) (CoreVisit.atTR WkR EvR RI.leafL nC carriesC)
  (coreWidth M.blocks (coreDirN Pt) nC) P0

without_info_trees
open scoped Notation.OUT_2

open Classical in
/-- **The core-read facts of a visited island core at an entry of the route** (Lemmas 14.36 and 14.37;
`routeCoreLeafReads_routeC` at the program of the environment of the entry): the base of the walk is the base
program at the typed compact program, the oracle of the route is read at the turns of the entry (`entryTurns`) at
the values of the group words at its tuple (`entryVals`), and the bound of the turn slots of the local and leaf
entries is `turnKR`, when the reading at every tuple has the typed datum letters, the leaf flags are the leaf
labels, the pieces at the keys are pure, the words at the port addresses of the expression carry names of the datum,
the entries of the table off the leaves read one run and the leaf entries the lifts of a leaf, the turn coordinates
of the word nodes carry the readers of the letters of their values in the merged table, the values of the split
kinds are terms along one path with their midpoints on reference boundaries at the read cups and caps, and the
values at the leaves have references of at most one letter. -/
theorem routeCoreLeafReads_routeE_alg
    (Pt : ProbeTables M hsize Λ val)
    (locLP stripLP leafLP : Program ℕ Bool NB BB)
    (K0 K1 Cw ew : ℕ)
    (stripVPL : Program ILF (Fin M.blocks → StripVal Pt) IXF (svColBits Pt LB))
    (hr : ∀ a, (RTr).readerCount a ≤ d)
    (hrL : ∀ a, (R0r).readerCount a ≤ d)
    (wt : Λ → ℕ)
    (Cons : HV → ∀ {u v : List (Fin (R0r).letters)} (e : RExpr (R0r).signature u v),
      SymPlGH.Evaluation.Odd.Record.Expr.Labels (RTr).Perms (R0r).readerCount e → Prop)
    (lift : Fin (R0r).letters → HV)
    (ty : List (Fin (R0r).letters) → HV → List (Fin (RTr).letters))
    (lmatL : HV → ∀ {u v : List (Fin (R0r).letters)} (e : RExpr (R0r).signature u v),
      SymPlGH.Evaluation.Odd.Record.Expr.Labels (RTr).Perms (R0r).readerCount e → (RTr).Perms → HV → M.LMat)
    (prowL : HV → ∀ {u v : List (Fin (R0r).letters)} (e : RExpr (R0r).signature u v),
      SymPlGH.Evaluation.Odd.Record.Expr.Labels (RTr).Perms (R0r).readerCount e →
      (RTr).Perms → HV → ∀ tv : List (Σ a : Fin (R0r).letters, Fin ((R0r).readerCount a)), tv.map Sigma.fst = v → Fin
        M.blocks →
        M.PRow)
    (inLP : Program (VisitIn (RTr) (EL × ℕ) (List (Tok (RTr) × (HV × HV))) HV) (List (Σ a : Fin (R0r).letters, Fin
      ((R0r).readerCount a)))
      (vilBits (R := RTr) (prodBitEncoding (wenvLBits Tb LB Gl (R0r) HV d) NB) (aToksBits (RTr) HV) HV) (lettersBits
        (R0r).readerCount))
    {r : ℕ}
    (hr0 : 0 < r)
    (hdir : coreDirN Pt + 1 ≤ r)
    (σ₀ : HV)
    (ξIn : CoreShape (KmaxR) (RI.leafKOR railT))
    (dD : ℕ × ℕ × Fin M.blocks)
    (sP : Program I (List (ℕ × ℕ × (CoreShape (KmaxR) (RI.leafKOR railT) × Option ℕ))) eI
      (listBitEncoding (stripDescBits (finTypeBits (CoreShape (KmaxR) (RI.leafKOR railT))))))
    (valsS : List (Fin r))
    (stripLab : (x : I) → ℕ → (Fin N → Fin d) → Fin r)
    (stripQ : Program ((I × ℕ) × List (Fin d)) (Fin r) (labelQueryBits eI d) (finBitEncoding r))
    (stripRead : ∀ x p (a : Fin N → Fin d), stripQ.run ((x, p), List.ofFn a) = stripLab x p a)
    (x : I)
    (c : CExpr (R0r).signature)
    (P₀ : DecoProgram)
    (b₀ : EvenProg.TDBase Tb Gl)
    (henv₀ : (ENVR).run (x, []) = (((c, P₀), []), b₀))
    {D : (Fin N → Fin d) → Prop}
    (bZ : (Fin N → Fin d) → EvenProg.TDBase Tb Gl)
    (HoutL : (z : Fin N → Fin d) → CExpr (R0r).signature → List (Fin d) → ℕ → HV → (A z).Sel → (A z).Sel)
    (isIslandC : CExpr (R0r).signature → Bool)
    (hisl : ∀ s : CExpr (R0r).signature, islandTokProgram.run s.tokens = isIslandC s)
    (frames : ∀ z, D z → TDLegFrames Tb LB Gl (R0r) HV d (TL) (R0r).readerCount hreaders un hun act leafRP leafOP
      islandColP islandTokProgram
      carriesC eI (ENVR) (XR) (nameLetterProgram nms) (routeLetter_val Cd) code code₀
        mvProgram PT DZ (A)
        tm Cw ew x (List.ofFn z) c P₀ (bZ z) z HoutL
      isIslandC)
    (v₀ : RowVisit (R0r).signature HV (Fin N → Fin d) (fun z => (A z).Sel) d)
    (hv₀ : v₀.node = c)
    (hoff₀ : v₀.off = 0)
    (hρ₀ : v₀.ρ = 1)
    (hy₀ : ∀ z, v₀.y z = List.ofFn z)
    (hσ₀ : ∀ z, v₀.σ z = (A z).lit [])
    {vR : RowVisit (R0r).signature HV (Fin N → Fin d) (fun z => (A z).Sel) d}
    {q : ℕ}
    (hv : RowVisitsAt code act (EvenProg.inPC (TL) (XR) (eraseDecorated P₀)) (EvenProg.outPC (TL) (XR) (eraseDecorated
      P₀))
      (eraseDecorated P₀) (A) HoutL carriesC isIslandC v₀ vR q)
    {cl U : CExpr (R0r).signature}
    (hn : vR.node = .comp cl U)
    (hI : isIslandC (.comp cl U) = true)
    (hslice : ∀ z, D z → sliceLP.run (EZ z, EvenProg.rootAt q vR.node) = vR.node.tokens)
    (SHZ : (z : Fin N → Fin d) → CExpr (R0r).signature → CExpr (R0r).signature → CExpr (R0r).signature →
      CExpr (R0r).signature → List (Fin d) → ℕ → HV → (RTr).Perms → HV → (A z).Sel → Fin M.blocks →
        (Fin M.blocks → Pt.Entry) → Pt.Entry)
    {β nC : ℕ}
    (hcoreK : SymPlGH.Record.Direct.IslandCoreCK RI.closeL RI.localL RI.stripL RI.leafL (.comp cl U))
    (hpw : ProbeWords (eraseDecorated P₀) (isLocalC RI.closeL RI.localL) (isStripC RI.stripL) (.comp cl U))
    (hties : ∀ (s' : CExpr (R0r).signature) (q' v' : ℕ), EvenProg.SubAt c 0 0 s' q' v' → isLeafC RI.leafL s' = true →
      LeafTie (eraseDecorated P₀) s')
    (hwalk : (isLeafC RI.leafL (.comp cl U) || occReadNode carriesC cl U) = false)
    (hPT : PT = typedDecoProgram (TL) (XR).letterOf (routeTypedLetter nms sV) P₀)
    (hlit : ∀ z, tm z ((A z).lit []) = DecoSel.lit (retypeSel (TL) (R0r).readerCount hreaders []))
    (hdenA : ∀ z σ, (A z).den σ = untypeSel (R0r).readerCount un hun (DecoSel.den PT (DZ z) (tm z σ)))
    (hndA : ∀ z σ, NoDupRef (tm z σ))
    (htmT : ∀ z k σ, tm z ((A z).take k σ) = ((ALZ z).take k ⟨tm z σ, hndA z σ⟩).1)
    (htmD : ∀ z k σ, tm z ((A z).drop k σ) = ((ALZ z).drop k ⟨tm z σ, hndA z σ⟩).1)
    (hact : ∀ g, act 1 g = g)
    (hc : ∃ (E : Σ u v, OExpr (R0r).signature u v) (ps : List ℕ),
      CExpr.expandVars (XR) (eraseDecorated P₀) c = some (E, ps))
    (hlocL : ∀ l, locLP.run l = (RI.closeL l || RI.localL l))
    (hstripL : ∀ l, stripLP.run l = RI.stripL l)
    (hleafL : ∀ l, leafLP.run l = RI.leafL l)
    (hsv : ∀ z, D z → ∀ f w₁ C w₂ q v,
      EvenProg.SubAt c 0 0 (.comp f (.tensor (.identity w₁) (.tensor C (.identity w₂)))) q v →
      isLocalC RI.closeL RI.localL f = false →
      isStripC RI.stripL (.comp f (.tensor (.identity w₁) (.tensor C (.identity w₂)))) = true →
      ∀ off (st : LiftSt HV (RTr).Perms) (σ : (A z).Sel), True → ∀ (x : Fin M.blocks → Pt.Entry) (col : Fin M.blocks),
        applyVal Pt ((stripVPL.run (EZ z, (0, EvenProg.rootAt q f, v, off, st, encTyped (TL) un (EZ z).2.1.2 (tm z σ))))
            col) x =
          SHZ z f (.identity w₁) C (.identity w₂)
            (EvenProg.yseg (List.ofFn z) v (.comp f (.tensor (.identity w₁) (.tensor C (.identity w₂))))) off st.1
            st.2.1 st.2.2 σ col x)
    (hKn : ∀ z, D z → 6 * PT.length + 3 ≤ 20 * ((wenvLBits Tb LB Gl (R0r) HV d).size (EZ z) + K1) + 6)
    (ok : HV → Fin M.blocks → Prop)
    (hcount : ∀ ξ' : CoreShape (KmaxR) (RI.leafKOR railT), shapeCount (R0r).readerCount d ξ' ≤ r)
    (hlen₀ : ∀ w, (portWordAt (eraseDecorated P₀) w).length = b₀.1.1.1.2.1.getD (typedAddr w.1 (1 : HV)) 0)
    (hlenY : ∀ z, D z → (vR.y z).length = nVars (.comp cl U))
    (hsvR : ∀ z, D z → ((A z).den (OUT z)).length = outLenC (eraseDecorated P₀) (.comp cl U))
    (mate : ∀ x : Letter, sV (x.1, !x.2) = (sV x)⁻¹)
    (hleafF : ∀ l, leafFlagP.run l = RI.leafL l)
    (hpure : ∀ z, D z → ∀ o ∈ moveOrigins (phiP.run (x, List.ofFn z)) (origTP.run (x, List.ofFn z)), ∀ q ∈ o.2,
      PiecePure P₀ railP.run q)
    (hcN : c.AddrsIn (NamedW nms (eraseDecorated P₀)))
    (htabT : ∀ l u v e, table l u v = some e →
      (RI.leafL l = false → ReadsInRunAt (TL) e) ∧ (RI.leafL l = true → ∃ Z, LeafReads (TL) (XF).letterOf e Z))
    (hletM : ∀ z, D z → WordNodesFit (TL) (XF) (eraseDecorated P₀) (fun _ J off => NodeLetterFit (XF) (eraseDecorated
      P₀)
      (turnCoords (XF) (CUP) (eraseDecorated P₀)) ((MZR) z).1 P₀ J off) 1 c 0)
    (hsplit : ∀ z, D z → WordNodesFit (TL) (XF) (eraseDecorated P₀) (fun _ J off =>
      ((wordKinds RI.stripL trLabel J).getD 0 0 ≠ 0 → PathTerm ((((MZR) z).1.lookup off).getD (.lit []))) ∧
      ((wordKinds RI.stripL trLabel J).getD 0 0 = 1 ∨ (wordKinds RI.stripL trLabel J).getD 0 0 = 2 →
        MidAligned P₀ ((((MZR) z).1.lookup off).getD (.lit [])))) 1 c 0)
    (honeM : ∀ z, D z → WordNodesFit (TL) (XF) (eraseDecorated P₀) (fun _ J off => leafFlagOf RI.leafL J = true →
      RefsOneLetter P₀ ((((MZR) z).1.lookup off).getD (.lit []))) 1 c 0)
    (expK : List CToken × List (Word × Word) → Option ((Σ u v, OExpr (R0r).signature u v) × List ℕ))
    (coordsK : List CToken × List (Word × Word) → List ℕ)
    (hexp : ∀ s : CExpr (R0r).signature,
      expK (shapeKey (eraseDecorated P₀) s) = CExpr.expandVars (XR) (eraseDecorated P₀) s)
    (hco : ∀ s : CExpr (R0r).signature,
      coordsK (shapeKey (eraseDecorated P₀) s) = wordCoords (eraseDecorated P₀) (XR) (RI.routeWP railT P₀) s) :
    CoreEvalTables WkR EvR D RI.closeL (fun l => RI.closeL l || RI.localL l) RI.stripL RI.leafL
      (fun s off _ z => oracleTurns hr (decoAlg PT (DZ z)) ((OZR) z) s off)
      (fun s off _ z => oracleTurnsK hr (decoAlg PT (DZ z)) ((OZR) z) (KTR) s off)
      (coreLTL code hrL (eraseDecorated P₀) (RI.routeWP railT P₀) Pt (XR) wt Cons lift ty lmatL (coreTwistOf code))
      (corePTL code hrL (eraseDecorated P₀) (RI.routeWP railT P₀) Pt (XR) wt Cons prowL (coreTwistOf code)) ∧
    CoreReadPlaces WkR EvR ok D (fun l => RI.closeL l || RI.localL l) RI.stripL RI.leafL nC carriesC
      (fun s off _ z => oracleTurns hr (decoAlg PT (DZ z)) ((OZR) z) s off)
      (fun s off _ z => oracleTurnsK hr (decoAlg PT (DZ z)) ((OZR) z) (KTR) s off)
      (fun t => (SHP).run (E0, (t, 1)))
      (fun t => descPos ((WS).readP.run x) (EvenProg.rootAt q (.comp cl U)) t)
      (fun blk col => dirDescPos ((WS).dirP.run x) (EvenProg.rootAt q (.comp cl U)) (TOB blk) col)
      TOB ((WS).readP.run x) (WS).valsProgram.run ((WS).labR x) ((WS).dirP.run x) ((WS).labD x) hdir P0 ∧
    CoreReadShapes WkR EvR D (fun l => RI.closeL l || RI.localL l) RI.stripL RI.leafL nC carriesC
      (fun s off _ z => oracleTurns hr (decoAlg PT (DZ z)) ((OZR) z) s off)
      (fun s off _ z => oracleTurnsK hr (decoAlg PT (DZ z)) ((OZR) z) (KTR) s off)
      (fun t => (SHP).run (E0, (t, 1))) TOB (EvenProg.rowCoreVisit WkR vR) cl U (q + cl.tokens.length) β ∧
    (∀ z, D z → oracleTurnsK hr (decoAlg PT (DZ z)) ((OZR) z) (KTR) cl vR.off =
      oracleTurns hr (decoAlg PT (DZ z)) ((OZR) z) cl vR.off) ∧
    (∀ w tv st, CoreReachedAt WkR EvR RI.leafL nC carriesC P0 (w, tv, st) →
      coreKind (fun l => RI.closeL l || RI.localL l) RI.stripL RI.leafL w.row.node = .leaf → ∀ z, D z →
        oracleTurnsK hr (decoAlg PT (DZ z)) ((OZR) z) (KTR) w.row.node w.row.off =
          oracleTurns hr (decoAlg PT (DZ z)) ((OZR) z) w.row.node w.row.off) ∧
    (∃ k : Fin ((KmaxR) + 1), (SHP).run (E0, (q + cl.tokens.length - 1, vR.ρ)) = .closure k ∧
      ∀ z, D z → ((vR.y z).take (nVars cl) ++
        oracleTurnsK hr (decoAlg PT (DZ z)) ((OZR) z) (KTR) cl vR.off).length = k) ∧
    (ξIn = CoreShape.inLetter →
      inLP = EvenProg.routeInFrLP Tb LB Gl (R0r) HV d (aToksBits (RTr) HV)
        (routeSitesLP Tb LB Gl (R0r) d (TL) un act code₀ locLP stripLP K1) mvProgram
        (R0r).readerCount UNL (RI.leafKOR railT) (termToksProgram (RTr) HV) →
      ∃ dsc, ((WS).readP.run x)[descPos ((WS).readP.run x) (EvenProg.rootAt q (.comp cl U))
        (EvenProg.rootAt q (.comp cl U))]? = some dsc ∧ ∀ z, D z → ∀ s, (A z).den (vR.σ z) = [s] →
          ((WS).labR x dsc z : ℕ) = valueCode (R0r).readerCount d ξIn (coreInValue (d := d) s)) ∧
    ∀ k : Fin ((KmaxR) + 1), (SHP).run (E0, (q + cl.tokens.length - 1, vR.ρ)) = .closure k →
      ∃ dsc, ((WS).readP.run x)[descPos ((WS).readP.run x) (EvenProg.rootAt q (.comp cl U))
        (q + cl.tokens.length - 1)]? = some dsc ∧ ∀ z, D z →
          ((vR.y z).take (nVars cl) ++ oracleTurns hr (decoAlg PT (DZ z)) ((OZR) z) cl vR.off).length = k →
          ((WS).labR x dsc z : ℕ) = valueCode (R0r).readerCount d (CoreShape.closure (Omax := RI.leafKOR railT) k)
            (coreClosureValue (EvenProg.rowCoreVisit WkR vR) cl
              (oracleTurns hr (decoAlg PT (DZ z)) ((OZR) z) cl vR.off) z) := by
  obtain ⟨E0c, ps0c, hE0c⟩ := id hc
  have h := routeCoreLeafReads_routeC_alg (RI := RI) (railT := railT) (Tb := Tb) (LB := LB) (Gl := Gl) (d := d)
    (hreaders := hreaders) (un := un) (hun := hun) (act := act) (leafRP := leafRP) (leafOP := leafOP)
    (islandColP := islandColP) (islandTokProgram := islandTokProgram) (carriesC := carriesC) (eI := eI) (envInP := (ENVR))
    (code := code) (code₀ := code₀) (mvProgram := mvProgram) (PT := PT) (DZ := DZ) (hunlo := hunlo) (hS := hS) (hconsZ := hconsZ)
      (A := A) (tm := tm)
    (sliceLP := sliceLP) (Pt := Pt) (locLP := locLP) (stripLP := stripLP) (leafLP := leafLP) (K0 := K0) (K1 := K1)
    (Cw := Cw) (ew := ew) (stripVPL := stripVPL) (hr := hr) (KT := (KTR)) (hrL := hrL) (wt := wt) (Cons := Cons)
    (lift := lift) (ty := ty) (lmatL := lmatL) (prowL := prowL) (inLP := inLP) (r := r) (hr0 := hr0) (hdir := hdir)
    (σ₀ := σ₀) (ξIn := ξIn) (dD := dD) (sP := sP) (valsS := valsS) (stripLab := stripLab) (stripQ := stripQ)
    (stripRead := stripRead) (x := x) (c := c) (turnsZ := (TZR)) (valZ := (VZR)) (isLeafO := RI.leafL) (P₀ := P₀)
    (b₀ := b₀) (henv₀ := henv₀) (D := D) (bZ := bZ) (HoutL := HoutL) (isIslandC := isIslandC) (hisl := hisl)
    (frames := frames) (v₀ := v₀) (hv₀ := hv₀) (hoff₀ := hoff₀) (hρ₀ := hρ₀) (hy₀ := hy₀) (hσ₀ := hσ₀) (vR := vR)
    (q := q) (hv := hv) (cl := cl) (U := U) (hn := hn) (hI := hI) (hslice := hslice) (SHZ := SHZ) (β := β) (nC := nC)
    (hcoreK := hcoreK) (hpw := hpw) (hties := hties) (hwalk := hwalk) (hPT := hPT) (hlit := hlit)
    (hdenA := hdenA) (hndA := hndA) (htmT := htmT) (htmD := htmD) (hact := hact)
    (hc := hc) (expK := expK) (coordsK := coordsK) (hexp := hexp) (hco := hco)
    (hlocL := hlocL) (hstripL := hstripL) (hleafL := hleafL) (hsv := hsv) (hKn := hKn) (ok := ok) (hcount := hcount)
    (hlen₀ := hlen₀) (hlenY := hlenY) (hsvR := hsvR) (mate := mate)
    (hKTloc := RI.locTR_le_turnKR railT) (loT := TDd.lo)
    (hkinds := (fun z hz => kindsFitC_of_follow (TL) (XR) (eraseDecorated P₀)
      (turnCoords (XR) (CUP) (eraseDecorated P₀)) ((TZR) z) P₀ (routeTypedLetter nms sV) TDd.lo hreaders
        (routeLifted_σ_lo_dual TDd fd cj sV Cd mate)
      (routeTypedLetter_dual TDd fd cj sV Cd mate) (lo_routeTypedLetter TDd fd cj sV Cd) 1 c 0
        (wordNodesFit_letterFit_entryTurns (T := (TL)) (X := (XR)) (railP := railP) (eI := eI) (exprP := exprP)
        (PcP := PcP) (phiP := phiP) (sharedP := sharedP) (origTP := origTP) (trLabel := trLabel) (stripLP := stripLP)
        (x, List.ofFn z) (FACTS (frames z hz).henv).2.1 (FACTS (frames z hz).henv).1 RI.stripL hstripL (CUP) (CAP)
        railT (fun _ => rfl) (fun _ => rfl) (fun a => readSlots_letterCupOf _ _ a) (fun a => readSlots_letterCapOf _ _
          a)
        (Cd.lo_dual_datum (f := fd) (conj := cj)) (eraseDecorated P₀) 1
        (RI.wordNodesFit_letterFit_keptTable railT (TL) (eraseDecorated P₀) ((MZR) z).1 P₀ 1 c 0 (hletM z hz))
        (wordNodesFit_changeX (eraseDecorated P₀) (fun _ _ _ h => h) 1 1 c 0 (hsplit z hz)))
      (routeLiftsFollow_tables (TL) (XR) (eraseDecorated P₀) ((TZR) z) P₀ RI.leafL (CUP) (CAP)
        railT (fun _ => rfl) (fun _ => rfl) (fun a => readSlots_letterCupOf _ _ a)
        (fun a => readSlots_letterCapOf _ _ a) (fun l s t e he hl => (htabT l _ _ e (RI.keptTable_some he).1).1 hl)
        c 1 0 hE0c (wordNodesFit_letterFit_entryTurns (T := (TL)) (X := (XR)) (railP := railP) (eI := eI) (exprP :=
          exprP)
        (PcP := PcP) (phiP := phiP) (sharedP := sharedP) (origTP := origTP) (trLabel := trLabel) (stripLP := stripLP)
        (x, List.ofFn z) (FACTS (frames z hz).henv).2.1 (FACTS (frames z hz).henv).1 RI.stripL hstripL (CUP) (CAP)
        railT (fun _ => rfl) (fun _ => rfl) (fun a => readSlots_letterCupOf _ _ a) (fun a => readSlots_letterCapOf _ _
          a)
        (Cd.lo_dual_datum (f := fd) (conj := cj)) (eraseDecorated P₀) 1
        (RI.wordNodesFit_letterFit_keptTable railT (TL) (eraseDecorated P₀) ((MZR) z).1 P₀ 1 c 0 (hletM z hz))
        (wordNodesFit_changeX (eraseDecorated P₀) (fun _ _ _ h => h) 1 1 c 0 (hsplit z hz)))
          (wordNodesFit_oneLetter_entryTurns (T := (TL)) (X := (XR)) (railP := railP) (eI := eI) (exprP := exprP)
        (PcP := PcP) (phiP := phiP) (sharedP := sharedP) (origTP := origTP) (trLabel := trLabel) (stripLP := stripLP)
        (x, List.ofFn z) (FACTS (frames z hz).henv).2.1 RI.stripL RI.leafL hstripL (fun l h => (RI.leaf_disj l h).2)
        (eraseDecorated P₀) P₀ 1 (wordNodesFit_changeX (eraseDecorated P₀) (fun _ _ _ h => h) 1 1 c 0 (honeM z hz))))))
    (hotab := (fun z hz => (FACTS (frames z hz).henv).2.2.2 RI.leafL hleafF (hpure z hz)))
    (htabR := (fun l u v e he => htabT l u v e (RI.keptTable_some he).1))
    (hlet := (fun z hz => (wordNodesFit_letterFit_entryTurns (T := (TL)) (X := (XR)) (railP := railP) (eI := eI)
      (exprP := exprP)
        (PcP := PcP) (phiP := phiP) (sharedP := sharedP) (origTP := origTP) (trLabel := trLabel) (stripLP := stripLP)
        (x, List.ofFn z) (FACTS (frames z hz).henv).2.1 (FACTS (frames z hz).henv).1 RI.stripL hstripL (CUP) (CAP)
        railT (fun _ => rfl) (fun _ => rfl) (fun a => readSlots_letterCupOf _ _ a) (fun a => readSlots_letterCapOf _ _
          a)
        (Cd.lo_dual_datum (f := fd) (conj := cj)) (eraseDecorated P₀) 1
        (RI.wordNodesFit_letterFit_keptTable railT (TL) (eraseDecorated P₀) ((MZR) z).1 P₀ 1 c 0 (hletM z hz))
        (wordNodesFit_changeX (eraseDecorated P₀) (fun _ _ _ h => h) 1 1 c 0 (hsplit z hz)))))
    (honeL := (fun z hz => (wordNodesFit_oneLetter_entryTurns (T := (TL)) (X := (XR)) (railP := railP) (eI := eI)
      (exprP := exprP)
        (PcP := PcP) (phiP := phiP) (sharedP := sharedP) (origTP := origTP) (trLabel := trLabel) (stripLP := stripLP)
        (x, List.ofFn z) (FACTS (frames z hz).henv).2.1 RI.stripL RI.leafL hstripL (fun l h => (RI.leaf_disj l h).2)
        (eraseDecorated P₀) P₀ 1 (wordNodesFit_changeX (eraseDecorated P₀) (fun _ _ _ h => h) 1 1 c 0 (honeM z hz)))))
    (hleafT := (fun s' _ _ E ps _ hl ht hx => WordCoordsLe.mono (RI.leafTRK_le_turnKR railT)
      (RI.leafTRK_spec railT (eraseDecorated P₀) s' hl ht E ps hx)))
    (hnPW := (fun s' _ _ hs _ => CExpr.portWords_named_of_addrsIn s' (CExpr.addrsIn_of_subAt hcN hs)))
    (hnTok := (fun s' _ _ hs _ => CExpr.tokNamed_of_addrsIn s' (CExpr.addrsIn_of_subAt hcN hs)))
    (hwins₀ := (FACTS henv₀).2.2.1)
    (hwinsZ := (fun z hz => (FACTS (frames z hz).henv).2.2.1))
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact h.1
  · exact h.2.1
  · exact h.2.2.1
  · exact h.2.2.2.1
  · exact h.2.2.2.2.1
  · exact h.2.2.2.2.2.1
  · exact h.2.2.2.2.2.2.1
  · exact h.2.2.2.2.2.2.2

end RouteEA

section RouteE

variable {K' : Type} [Field K'] {e' : K' →+* ℂ} {nms : List ℕ} {dimOf : ℕ → ℕ} {Vt : Type} [Fintype Vt]
  [DecidableEq Vt] {L : ExactFieldPresentation} [StarRing L.K]
  {Cd : EvenDatumCore K' e' nms dimOf} {TDd : EvenDatumCore K' e' (typedNames Vt nms) (typedDimOf dimOf)}
  {fd : ℂ → L.K} {cj : L.K →+* L.K} {sV : Letter → Equiv.Perm Vt} {laws : (TDd.datum fd cj).Laws}
  {B : Equiv.Perm Vt → Matrix (TDd.datum fd cj).Reg (TDd.datum fd cj).Reg L.K}
  {M : MoritaLines (TDd.datum fd cj) laws} {rail : Letter → Bool}
  {table : ℕ → (u v : Word) → Option (OExpr (Cd.datum fd cj).signature (u.map Cd.lo) (v.map Cd.lo))}
  {TR : ReplayTable L.K} {NT₀ : NodeTables (Cd.datum fd cj).signature} {states : Set MacroState}
  (RI : RouteIslandC Cd TDd fd cj sV laws B M rail table TR NT₀ states) (railT : Letter → Bool)
  {hsize : ∀ b, 0 < M.size b} {Λ : Type} [CommGroup Λ] {val : Λ →* L.Kˣ} (Tb : EvenTables M hsize Λ val)
  (LB : LedgerOps Λ) (Gl : List ℕ) (d : ℕ)

without_info_trees
open scoped Notation.RTr_2
without_info_trees
open scoped Notation.R0r_2
without_info_trees
open scoped Notation.HV_2
without_info_trees
open scoped Notation.TL_2
without_info_trees
open scoped Notation.XR_2
without_info_trees
open scoped Notation.KR_2
without_info_trees
set_option hygiene false in
/-- The program of the environment of an entry of the route. -/
local notation "ENVR" => routeEnvInP Tb LB Gl code trProgram leafP LK cupFbP capFbP clP trFbP FbW Ks KR (TL) hreaders (XR)
  (nameLetterProgram nms) (routeLetter_val Cd) (routeTypedLetter nms sV) tlP htl act slot0 loProgram railP hrail leafFlagP
  eI exprP PcP phiP sharedP origTP origIP marksProgram trLabel stripLP c₀
without_info_trees
open scoped Notation.FACTS_3
without_info_trees
set_option hygiene false in
/-- The turns of the entry at a tuple. -/
local notation "TZR" => fun z : Fin N → Fin d => entryTurns railP eI exprP PcP phiP sharedP origTP trLabel stripLP
  (x, List.ofFn z)
without_info_trees
set_option hygiene false in
/-- The values of the members of the turns of the entry at a tuple. -/
local notation "VZR" => fun z : Fin N → Fin d => entryVals code (TL) (XR) act railP eI exprP PcP phiP sharedP origTP
  (x, List.ofFn z)
without_info_trees
set_option hygiene false in
/-- The bound of the turn slots of the local and leaf entries of the route. -/
local notation "KTR" => RI.turnKR railT
without_info_trees
set_option hygiene false in
/-- The merged table of the turn slots of the entry at a tuple. -/
local notation "MZR" => fun z : Fin N → Fin d => routeMerged (sharedP.run (x, List.ofFn z)) (PcP.run (x, List.ofFn z))
  (phiP.run (x, List.ofFn z)) railP.run (sharedP.run (x, List.ofFn z)).turns (origTP.run (x, List.ofFn z))
without_info_trees
set_option hygiene false in
/-- The expansion of the route at its table. -/
local notation "XF" => Cd.routeExpansion fd cj railT table
without_info_trees
open scoped Notation.CAP_2
without_info_trees
set_option hygiene false in
local notation "OZR" => fun z => routeOracleExt Cd fd cj railT RI.keptTable (TL) hreaders (eraseDecorated P₀) P₀
  ((TZR) z) ((VZR) z) RI.leafL c
without_info_trees
open scoped Notation.CUP_2
without_info_trees
set_option hygiene false in
local notation "KmaxR" => RI.leafNVR railT + (KTR) * RI.leafNWR railT + (KTR) + 1
without_info_trees
open scoped Notation.UW_3

variable (hreaders : ∀ l a, (RTr).readerCount ((TL).lo l a) = (R0r).readerCount a)
  (un : Fin (RTr).letters → Fin (R0r).letters) (hun : ∀ x, (RTr).readerCount x = (R0r).readerCount (un x))
  (act : HV → (RTr).Perms → (RTr).Perms)
  (leafRP leafOP : Program (WEnvL Tb Gl (R0r) HV d × WFrame (LiftSt HV (RTr).Perms) (List (Tok (RTr) × (HV × HV))))
    (WRes (Fin M.blocks → Tb.Entry) (List (Tok (RTr) × (HV × HV))))
    (prodBitEncoding (wenvLBits Tb LB Gl (R0r) HV d) (wgFrBits (liftStBits (RTr) HV) (aToksBits (RTr) HV)))
    (wgRsBits (aToksBits (RTr) HV) Tb LB))
  (islandColP : Program (WEnvL Tb Gl (R0r) HV d × (WFrame (LiftSt HV (RTr).Perms) (List (Tok (RTr) × (HV × HV))) ×
      List (Tok (RTr) × (HV × HV)))) (Fin M.blocks → Tb.Entry)
    (prodBitEncoding (wenvLBits Tb LB Gl (R0r) HV d) (prodBitEncoding (wgFrBits (liftStBits (RTr) HV) (aToksBits (RTr)
      HV))
      (aToksBits (RTr) HV))) (colBits Tb LB))
  (islandTokProgram : Program (List CToken) Bool (listBitEncoding ctokenBits) BB)
  (carriesC : Fin (R0r).signature.coupons → Bool) {I : Type} (eI : BitEncoding I)
  (code : (RTr).Perms ↪ Fin d) {d₀ : ℕ} (code₀ : (R0r).Perms ↪ Fin d₀) (PT : DecoProgram) {N : ℕ}
  (DZ : (Fin N → Fin d) → DecoReading (RTr)) (hunlo : ∀ l a, un ((TL).lo l a) = a)
  (hS : (TL).ActsOnSorts (R0r).readerCount hreaders act)
  (hconsZ : ∀ z (a : ℕ) (m : (RTr).Perms) (b : Bool), SelWord.letters (DecoSel.den PT (DZ z) (.ref a m b)) =
    (TL).word ((SelWord.letters (DecoSel.den PT (DZ z) (.ref a m b))).map un) (refLift (TL) un PT (DZ z) a b))
  (sliceLP : Program (WEnvL Tb Gl (R0r) HV d × ℕ) (List CToken) (prodBitEncoding (wenvLBits Tb LB Gl (R0r) HV d) NB)
    (listBitEncoding ctokenBits))

variable (trProgram : Program (Letter × ℕ) ℕ (prodBitEncoding letterBits NB) NB)
  (leafP : Program ((RTr).Perms × SelWord (RTr)) (Fin M.blocks → Tb.Entry) (prodBitEncoding permsBits swBits)
    (colBits Tb LB)) (LK : ℕ)
  (cupFbP : Program (Word × (RTr).Perms × SelWord (RTr) × Fin M.blocks) Tb.Entry
      (prodBitEncoding (listBitEncoding letterBits) (prodBitEncoding permsBits (prodBitEncoding swBits
        (finBitEncoding M.blocks)))) (eBits Tb LB))
  (capFbP : Program (Word × (RTr).Perms × SelWord (RTr) × SelWord (RTr) × Fin M.blocks) Tb.Entry
      (prodBitEncoding (listBitEncoding letterBits) (prodBitEncoding permsBits (prodBitEncoding swBits
        (prodBitEncoding swBits (finBitEncoding M.blocks))))) (eBits Tb LB))
  (clP : Program ℕ (Fin (RTr).letters) NB (finBitEncoding (RTr).letters))
  (trFbP : Program (Word × ℕ × (RTr).Perms × SelWord (RTr) × Fin M.blocks) Tb.Entry
    (prodBitEncoding (listBitEncoding letterBits) (prodBitEncoding NB (prodBitEncoding permsBits (prodBitEncoding swBits
      (finBitEncoding M.blocks))))) (eBits Tb LB)) (FbW Ks : ℕ)
  (tlP : Program (Letter × HV) Letter (prodBitEncoding PB (liftBits HV)) PB)
  (htl : ∀ x l, tlP.run (x, l) = routeTypedLetter nms sV x l)
  (slot0 : (a : Fin (R0r).letters) → Fin ((R0r).readerCount a))
  (loProgram : Program Letter (Fin (R0r).letters) letterBits (finBitEncoding (R0r).letters))
  (railP : Program (ℕ × Bool) Bool (prodBitEncoding NB BB) BB) (hrail : ∀ a, railP.run (dualLetter a) = railP.run a)
  (leafFlagP : Program ℕ Bool NB BB)
  (exprP : Program (I × List (Fin d)) (CExpr (R0r).signature) (entryInBits eI d) compressBits)
  (PcP : Program (I × List (Fin d)) DecoProgram (entryInBits eI d) decoProgramBits)
  (phiP : Program (I × List (Fin d)) (List (ℕ × ℕ)) (entryInBits eI d) tableB)
  (sharedP : Program (I × List (Fin d)) (SharedPositions (R0r)) (entryInBits eI d) (sharedPositionsBits (R0r)))
  (origTP origIP : Program (I × List (Fin d)) (List (ℕ × List (KeyPiece (R0r)))) (entryInBits eI d) (kPSB (R0r)))
  (marksProgram : Program (I × List (Fin d)) (List ((ℕ × ℕ) × ℕ)) (entryInBits eI d)
    (listBitEncoding (prodBitEncoding (prodBitEncoding NB NB) NB)))
  (trLabel : ℕ) (c₀ : CExpr (RTr).signature)

without_info_trees
open scoped Notation.EL_3
without_info_trees
open scoped Notation.ALZ_2
without_info_trees
open scoped Notation.ILF_3
without_info_trees
open scoped Notation.IXF_3

without_info_trees
set_option hygiene false in
/-- The environment of the walk at the lifts of the expression at a tuple. -/
local notation "EZ" z => (EvenProg.envLP Tb LB Gl (TL) (XR) (nameLetterProgram nms) (routeLetter_val Cd) code act
    code₀).run
  (((c, P₀), List.ofFn z), bZ z)

without_info_trees
set_option hygiene false in
/-- The shapes of the readings at the tokens, on the environment of the walk at the lifts. -/
local notation "SHP" => EvenProg.routeShapeProgram Tb LB Gl (R0r) HV d (KmaxR) (RI.leafKOR railT) code₀ locLP stripLP leafLP
  (routeTurnLU Tb LB Gl (R0r) HV d KR UW (RI.leafKeysR railT)
      (RI.locKeysR railT) coordsK) (routeWordLenProgram Tb LB Gl (R0r) d)

without_info_trees
open scoped Notation.WkR_2

without_info_trees
local notation "RExpr" => SymPlGH.Evaluation.Odd.Record.Expr

without_info_trees
set_option hygiene false in
/-- The keyed handle program of the local maps at the lifts. -/
local notation "LOCP" => EvenProg.locHPKL Tb LB Gl (R0r) HV d hr Pt code hrL (XR) wt Cons lift ty lmatL (RI.locKeysR
    railT) (KTR) KR UW

without_info_trees
set_option hygiene false in
/-- The keyed handle program of the leaves at the lifts. -/
local notation "LEAFP" => EvenProg.leafHPKU Tb LB Gl (R0r) HV d hr Pt code hrL un hun wt Cons
  prowL (RI.leafKeysR railT) (RI.leafNVR railT) (RI.leafNWR railT) (KTR) (RI.leafKOR railT) KR UW expK coordsK

without_info_trees
set_option hygiene false in
/-- The keyed handles of the local maps at the tuples. -/
local notation "LHK" => fun z => localHKL code hr hrL (eraseDecorated P₀) (RI.routeWP railT P₀) (decoAlg PT (DZ z)) Pt
    (XR) ((OZR) z) wt Cons
  lift ty lmatL

without_info_trees
set_option hygiene false in
/-- The keyed handles of the leaves at the tuples. -/
local notation "PHK" => fun z => leafHKL code hr hrL (eraseDecorated P₀) (RI.routeWP railT P₀) (decoAlg PT (DZ z)) Pt
    (XR) ((OZR) z) wt Cons
  (ALZ z) prowL (KTR)

without_info_trees
set_option hygiene false in
/-- The untyping of the letters. -/
local notation "UNL" => fun x : (Σ a : Fin (RTr).letters, Fin ((RTr).readerCount a)) =>
  (⟨un x.1, finCongr (hun x.1) x.2⟩ : Σ a : Fin (R0r).letters, Fin ((R0r).readerCount a))

without_info_trees
set_option hygiene false in
local notation "EvR" => routeCoreEval (R0r) d (TL) (R0r).readerCount hreaders Pt WkR RI.closeL RI.localL RI.stripL LHK
    SHZ PHK

without_info_trees
open scoped Notation.E0_3

without_info_trees
set_option hygiene false in
local notation "WS" => withStrips (routeCoreLabels Tb LB Gl (R0r) HV d (TL) (R0r).readerCount hreaders un hun act
    leafRP leafOP
  islandColP islandTokProgram carriesC eI (ENVR) (XR) (nameLetterProgram nms) (routeLetter_val Cd) code code₀ sliceLP Pt
      locLP stripLP leafLP K0 K1 Cw ew
  LOCP LEAFP stripVPL hr (KTR) UNL (termToksProgram (RTr) HV) inLP hr0 hdir (KmaxR) (RI.leafKOR railT)
  (routeTurnLU Tb LB Gl (R0r) HV d KR UW (RI.leafKeysR railT)
      (RI.locKeysR railT) coordsK) (routeWordLenProgram Tb LB Gl (R0r) d) 1 σ₀ ξIn dD) sP
  valsS stripLab stripQ stripRead

without_info_trees
open scoped Notation.P0_2

without_info_trees
set_option hygiene false in
/-- The blocks of the first arms of the composites of the walk of the core, at the root tokens of the composites. -/
local notation "TOB" => tokOfBlock carriesC (isLeafC RI.leafL) (fun p : CoreVisit.Of WkR × ℕ × ℕ => p.1.row.node)
  (fun p : CoreVisit.Of WkR × ℕ × ℕ => p.2.1) (fun p : CoreVisit.Of WkR × ℕ × ℕ => p.2.2) (CoreVisit.atCL WkR)
  (CoreVisit.atCR WkR EvR RI.leafL nC carriesC) (CoreVisit.atTL WkR) (CoreVisit.atTR WkR EvR RI.leafL nC carriesC)
  (coreWidth M.blocks (coreDirN Pt) nC) P0

without_info_trees
open scoped Notation.OUT_3

end RouteE

/-! ## At the relifting algebra -/

section RouteER

variable {K' : Type} [Field K'] {e' : K' →+* ℂ} {nms : List ℕ} {dimOf : ℕ → ℕ} {Vt : Type} [Fintype Vt]
  [DecidableEq Vt] {L : ExactFieldPresentation} [StarRing L.K]
  {Cd : EvenDatumCore K' e' nms dimOf} {TDd : EvenDatumCore K' e' (typedNames Vt nms) (typedDimOf dimOf)}
  {fd : ℂ → L.K} {cj : L.K →+* L.K} {sV : Letter → Equiv.Perm Vt} {laws : (TDd.datum fd cj).Laws}
  {B : Equiv.Perm Vt → Matrix (TDd.datum fd cj).Reg (TDd.datum fd cj).Reg L.K}
  {M : MoritaLines (TDd.datum fd cj) laws} {rail : Letter → Bool}
  {table : ℕ → (u v : Word) → Option (OExpr (Cd.datum fd cj).signature (u.map Cd.lo) (v.map Cd.lo))}
  {TR : ReplayTable L.K} {NT₀ : NodeTables (Cd.datum fd cj).signature} {states : Set MacroState}
  (RI : RouteIslandC Cd TDd fd cj sV laws B M rail table TR NT₀ states) (railT : Letter → Bool)
  {hsize : ∀ b, 0 < M.size b} {Λ : Type} [CommGroup Λ] {val : Λ →* L.Kˣ} (Tb : EvenTables M hsize Λ val)
  (LB : LedgerOps Λ) (Gl : List ℕ) (d : ℕ)

without_info_trees
open scoped Notation.RTr_2
without_info_trees
open scoped Notation.R0r_2
without_info_trees
open scoped Notation.HV_2
without_info_trees
open scoped Notation.TL_2
without_info_trees
open scoped Notation.XR_2
without_info_trees
open scoped Notation.KR_2
without_info_trees
set_option hygiene false in
/-- The program of the environment of an entry of the route. -/
local notation "ENVR" => routeEnvInP Tb LB Gl code trProgram leafP LK cupFbP capFbP clP trFbP FbW Ks KR (TL) hreaders (XR)
  (nameLetterProgram nms) (routeLetter_val Cd) (routeTypedLetter nms sV) tlP htl act slot0 loProgram railP hrail leafFlagP
  eI exprP PcP phiP sharedP origTP origIP marksProgram trLabel stripLP c₀
without_info_trees
open scoped Notation.FACTS_4
without_info_trees
set_option hygiene false in
/-- The turns of the entry at a tuple. -/
local notation "TZR" => fun z : Fin N → Fin d => entryTurns railP eI exprP PcP phiP sharedP origTP trLabel stripLP
  (x, List.ofFn z)
without_info_trees
set_option hygiene false in
/-- The values of the members of the turns of the entry at a tuple. -/
local notation "VZR" => fun z : Fin N → Fin d => entryVals code (TL) (XR) act railP eI exprP PcP phiP sharedP origTP
  (x, List.ofFn z)
without_info_trees
set_option hygiene false in
/-- The bound of the turn slots of the local and leaf entries of the route. -/
local notation "KTR" => RI.turnKR railT
without_info_trees
set_option hygiene false in
/-- The merged table of the turn slots of the entry at a tuple. -/
local notation "MZR" => fun z : Fin N → Fin d => routeMerged (sharedP.run (x, List.ofFn z)) (PcP.run (x, List.ofFn z))
  (phiP.run (x, List.ofFn z)) railP.run (sharedP.run (x, List.ofFn z)).turns (origTP.run (x, List.ofFn z))
without_info_trees
set_option hygiene false in
/-- The expansion of the route at its table. -/
local notation "XF" => Cd.routeExpansion fd cj railT table
without_info_trees
open scoped Notation.CAP_2
without_info_trees
set_option hygiene false in
local notation "OZR" => fun z => routeOracleExt Cd fd cj railT RI.keptTable (TL) hreaders (eraseDecorated P₀) P₀
  ((TZR) z) ((VZR) z) RI.leafL c
without_info_trees
open scoped Notation.CUP_2
without_info_trees
set_option hygiene false in
local notation "KmaxR" => RI.leafNVR railT + (KTR) * RI.leafNWR railT + (KTR) + 1
without_info_trees
open scoped Notation.UW_4

variable (hreaders : ∀ l a, (RTr).readerCount ((TL).lo l a) = (R0r).readerCount a)
  (un : Fin (RTr).letters → Fin (R0r).letters) (hun : ∀ x, (RTr).readerCount x = (R0r).readerCount (un x))
  (act : HV → (RTr).Perms → (RTr).Perms)
  (leafRP leafOP : Program (WEnvL Tb Gl (R0r) HV d × WFrame (LiftSt HV (RTr).Perms) (List (Tok (RTr) × (HV × HV))))
    (WRes (Fin M.blocks → Tb.Entry) (List (Tok (RTr) × (HV × HV))))
    (prodBitEncoding (wenvLBits Tb LB Gl (R0r) HV d) (wgFrBits (liftStBits (RTr) HV) (aToksBits (RTr) HV)))
    (wgRsBits (aToksBits (RTr) HV) Tb LB))
  (islandColP : Program (WEnvL Tb Gl (R0r) HV d × (WFrame (LiftSt HV (RTr).Perms) (List (Tok (RTr) × (HV × HV))) ×
      List (Tok (RTr) × (HV × HV)))) (Fin M.blocks → Tb.Entry)
    (prodBitEncoding (wenvLBits Tb LB Gl (R0r) HV d) (prodBitEncoding (wgFrBits (liftStBits (RTr) HV) (aToksBits (RTr)
      HV))
      (aToksBits (RTr) HV))) (colBits Tb LB))
  (islandTokProgram : Program (List CToken) Bool (listBitEncoding ctokenBits) BB)
  (carriesC : Fin (R0r).signature.coupons → Bool) {I : Type} (eI : BitEncoding I)
  (code : (RTr).Perms ↪ Fin d) {d₀ : ℕ} (code₀ : (R0r).Perms ↪ Fin d₀) (loT : Letter → Fin (RTr).letters)
  {Aτ : HV → Matrix (RTr).Reg (RTr).Reg L.K}
  {τ : HV → Equiv.Perm (Σ t, Fin ((RTr).slots t))} (hτ : SlotTwist (TL) Aτ act (R0r).readerCount hreaders τ) {N : ℕ}
  (D₀Z : (Fin N → Fin d) → DecoReading (R0r)) (hcountR : ∀ a, (R0r).readerCount (un a) = (RTr).readerCount a)
  (vZ : (Fin N → Fin d) → ℕ → (RTr).Perms) (κ : ℕ → HV) (hunlo : ∀ l a, un ((TL).lo l a) = a)
  (hS : (TL).ActsOnSorts (R0r).readerCount hreaders act) (mate : ∀ x : Letter, sV (x.1, !x.2) = (sV x)⁻¹)
  (hlo : ∀ x l, loT (routeTypedLetter nms sV x l) = (TL).lo l ((XR).letterOf x))
  (sliceLP : Program (WEnvL Tb Gl (R0r) HV d × ℕ) (List CToken) (prodBitEncoding (wenvLBits Tb LB Gl (R0r) HV d) NB)
    (listBitEncoding ctokenBits))

variable (trProgram : Program (Letter × ℕ) ℕ (prodBitEncoding letterBits NB) NB)
  (leafP : Program ((RTr).Perms × SelWord (RTr)) (Fin M.blocks → Tb.Entry) (prodBitEncoding permsBits swBits)
    (colBits Tb LB)) (LK : ℕ)
  (cupFbP : Program (Word × (RTr).Perms × SelWord (RTr) × Fin M.blocks) Tb.Entry
      (prodBitEncoding (listBitEncoding letterBits) (prodBitEncoding permsBits (prodBitEncoding swBits
        (finBitEncoding M.blocks)))) (eBits Tb LB))
  (capFbP : Program (Word × (RTr).Perms × SelWord (RTr) × SelWord (RTr) × Fin M.blocks) Tb.Entry
      (prodBitEncoding (listBitEncoding letterBits) (prodBitEncoding permsBits (prodBitEncoding swBits
        (prodBitEncoding swBits (finBitEncoding M.blocks))))) (eBits Tb LB))
  (clP : Program ℕ (Fin (RTr).letters) NB (finBitEncoding (RTr).letters))
  (trFbP : Program (Word × ℕ × (RTr).Perms × SelWord (RTr) × Fin M.blocks) Tb.Entry
    (prodBitEncoding (listBitEncoding letterBits) (prodBitEncoding NB (prodBitEncoding permsBits (prodBitEncoding swBits
      (finBitEncoding M.blocks))))) (eBits Tb LB)) (FbW Ks : ℕ)
  (tlP : Program (Letter × HV) Letter (prodBitEncoding PB (liftBits HV)) PB)
  (htl : ∀ x l, tlP.run (x, l) = routeTypedLetter nms sV x l)
  (slot0 : (a : Fin (R0r).letters) → Fin ((R0r).readerCount a))
  (loProgram : Program Letter (Fin (R0r).letters) letterBits (finBitEncoding (R0r).letters))
  (railP : Program (ℕ × Bool) Bool (prodBitEncoding NB BB) BB) (hrail : ∀ a, railP.run (dualLetter a) = railP.run a)
  (leafFlagP : Program ℕ Bool NB BB)
  (exprP : Program (I × List (Fin d)) (CExpr (R0r).signature) (entryInBits eI d) compressBits)
  (PcP : Program (I × List (Fin d)) DecoProgram (entryInBits eI d) decoProgramBits)
  (phiP : Program (I × List (Fin d)) (List (ℕ × ℕ)) (entryInBits eI d) tableB)
  (sharedP : Program (I × List (Fin d)) (SharedPositions (R0r)) (entryInBits eI d) (sharedPositionsBits (R0r)))
  (origTP origIP : Program (I × List (Fin d)) (List (ℕ × List (KeyPiece (R0r)))) (entryInBits eI d) (kPSB (R0r)))
  (marksProgram : Program (I × List (Fin d)) (List ((ℕ × ℕ) × ℕ)) (entryInBits eI d)
    (listBitEncoding (prodBitEncoding (prodBitEncoding NB NB) NB)))
  (trLabel : ℕ) (c₀ : CExpr (RTr).signature)

without_info_trees
open scoped Notation.EL_4
without_info_trees
open scoped Notation.PT_2
without_info_trees
open scoped Notation.DZ
without_info_trees
open scoped Notation.HCZ_2
without_info_trees
open scoped Notation.ARZ_2
without_info_trees
open scoped Notation.ILF_4
without_info_trees
open scoped Notation.IXF_4

without_info_trees
set_option hygiene false in
/-- The environment of the walk at the lifts of the expression at a tuple. -/
local notation "EZ" z => (EvenProg.envLP Tb LB Gl (TL) (XR) (nameLetterProgram nms) (routeLetter_val Cd) code act
    code₀).run
  (((c, P₀), List.ofFn z), bZ z)

without_info_trees
set_option hygiene false in
/-- The shapes of the readings at the tokens, on the environment of the walk at the lifts. -/
local notation "SHP" => EvenProg.routeShapeProgram Tb LB Gl (R0r) HV d (KmaxR) (RI.leafKOR railT) code₀ locLP stripLP leafLP
  (routeTurnLU Tb LB Gl (R0r) HV d KR UW (RI.leafKeysR railT)
      (RI.locKeysR railT) coordsK) (routeWordLenProgram Tb LB Gl (R0r) d)

without_info_trees
open scoped Notation.WkR_3

without_info_trees
local notation "RExpr" => SymPlGH.Evaluation.Odd.Record.Expr

without_info_trees
set_option hygiene false in
/-- The keyed handle program of the local maps at the lifts. -/
local notation "LOCP" => EvenProg.locHPKL Tb LB Gl (R0r) HV d hr Pt code hrL (XR) wt Cons lift ty lmatL (RI.locKeysR
    railT) (KTR) KR UW

without_info_trees
set_option hygiene false in
/-- The keyed handle program of the leaves at the lifts. -/
local notation "LEAFP" => EvenProg.leafHPKU Tb LB Gl (R0r) HV d hr Pt code hrL un hun wt Cons
  prowL (RI.leafKeysR railT) (RI.leafNVR railT) (RI.leafNWR railT) (KTR) (RI.leafKOR railT) KR UW expK coordsK

without_info_trees
set_option hygiene false in
/-- The keyed handles of the local maps at the tuples. -/
local notation "LHK" => fun z => localHKL code hr hrL (eraseDecorated P₀) (RI.routeWP railT P₀) (decoAlg PT (DZ z)) Pt
    (XR) ((OZR) z) wt Cons
  lift ty lmatL

without_info_trees
set_option hygiene false in
/-- The keyed handles of the leaves at the tuples. -/
local notation "PHK" => fun z => leafHKL code hr hrL (eraseDecorated P₀) (RI.routeWP railT P₀) (decoAlg PT (DZ z)) Pt
    (XR) ((OZR) z) wt Cons
  (ARZ z) prowL (KTR)

without_info_trees
set_option hygiene false in
/-- The untyping of the letters. -/
local notation "UNL" => fun x : (Σ a : Fin (RTr).letters, Fin ((RTr).readerCount a)) =>
  (⟨un x.1, finCongr (hun x.1) x.2⟩ : Σ a : Fin (R0r).letters, Fin ((R0r).readerCount a))

without_info_trees
set_option hygiene false in
local notation "EvR" => routeCoreEval (R0r) d (TL) (R0r).readerCount hreaders Pt WkR RI.closeL RI.localL RI.stripL LHK
    SHZ PHK

without_info_trees
open scoped Notation.E0_4

without_info_trees
set_option hygiene false in
local notation "WS" => withStrips (routeCoreLabelsM Tb LB Gl (R0r) HV d (TL) (R0r).readerCount hreaders un hun act
    leafRP leafOP
  islandColP islandTokProgram carriesC eI (ENVR) (XR) (nameLetterProgram nms) (routeLetter_val Cd) code code₀ (moveRtProgram (TL)
    (R0r).readerCount hreaders un hun act) sliceLP Pt
      locLP stripLP leafLP K0 K1 Cw ew
  LOCP LEAFP stripVPL hr (KTR) UNL (termToksProgram (RTr) HV) inLP hr0 hdir (KmaxR) (RI.leafKOR railT)
  (routeTurnLU Tb LB Gl (R0r) HV d KR UW (RI.leafKeysR railT)
      (RI.locKeysR railT) coordsK) (routeWordLenProgram Tb LB Gl (R0r) d) 1 σ₀ ξIn dD) sP
  valsS stripLab stripQ stripRead

without_info_trees
open scoped Notation.P0_3

without_info_trees
set_option hygiene false in
/-- The blocks of the first arms of the composites of the walk of the core, at the root tokens of the composites. -/
local notation "TOB" => tokOfBlock carriesC (isLeafC RI.leafL) (fun p : CoreVisit.Of WkR × ℕ × ℕ => p.1.row.node)
  (fun p : CoreVisit.Of WkR × ℕ × ℕ => p.2.1) (fun p : CoreVisit.Of WkR × ℕ × ℕ => p.2.2) (CoreVisit.atCL WkR)
  (CoreVisit.atCR WkR EvR RI.leafL nC carriesC) (CoreVisit.atTL WkR) (CoreVisit.atTR WkR EvR RI.leafL nC carriesC)
  (coreWidth M.blocks (coreDirN Pt) nC) P0

without_info_trees
open scoped Notation.OUT_4

open Classical in
/-- **The core-read facts of a visited island core at an entry of the route, at the relifting algebra**
(`routeCoreLeafReads_routeE_alg` at `liftSelReliftTD` and its move `moveRtProgram`, over the typed readings `tdReading` at
  `TDd.lo`). -/
theorem routeCoreLeafReads_routeER
    (Pt : ProbeTables M hsize Λ val)
    (locLP stripLP leafLP : Program ℕ Bool NB BB)
    (K0 K1 Cw ew : ℕ)
    (stripVPL : Program ILF (Fin M.blocks → StripVal Pt) IXF (svColBits Pt LB))
    (hr : ∀ a, (RTr).readerCount a ≤ d)
    (hrL : ∀ a, (R0r).readerCount a ≤ d)
    (wt : Λ → ℕ)
    (Cons : HV → ∀ {u v : List (Fin (R0r).letters)} (e : RExpr (R0r).signature u v),
      SymPlGH.Evaluation.Odd.Record.Expr.Labels (RTr).Perms (R0r).readerCount e → Prop)
    (lift : Fin (R0r).letters → HV)
    (ty : List (Fin (R0r).letters) → HV → List (Fin (RTr).letters))
    (lmatL : HV → ∀ {u v : List (Fin (R0r).letters)} (e : RExpr (R0r).signature u v),
      SymPlGH.Evaluation.Odd.Record.Expr.Labels (RTr).Perms (R0r).readerCount e → (RTr).Perms → HV → M.LMat)
    (prowL : HV → ∀ {u v : List (Fin (R0r).letters)} (e : RExpr (R0r).signature u v),
      SymPlGH.Evaluation.Odd.Record.Expr.Labels (RTr).Perms (R0r).readerCount e →
      (RTr).Perms → HV → ∀ tv : List (Σ a : Fin (R0r).letters, Fin ((R0r).readerCount a)), tv.map Sigma.fst = v → Fin
        M.blocks →
        M.PRow)
    (inLP : Program (VisitIn (RTr) (EL × ℕ) (List (Tok (RTr) × (HV × HV))) HV) (List (Σ a : Fin (R0r).letters, Fin
      ((R0r).readerCount a)))
      (vilBits (R := RTr) (prodBitEncoding (wenvLBits Tb LB Gl (R0r) HV d) NB) (aToksBits (RTr) HV) HV) (lettersBits
        (R0r).readerCount))
    {r : ℕ}
    (hr0 : 0 < r)
    (hdir : coreDirN Pt + 1 ≤ r)
    (σ₀ : HV)
    (ξIn : CoreShape (KmaxR) (RI.leafKOR railT))
    (dD : ℕ × ℕ × Fin M.blocks)
    (sP : Program I (List (ℕ × ℕ × (CoreShape (KmaxR) (RI.leafKOR railT) × Option ℕ))) eI
      (listBitEncoding (stripDescBits (finTypeBits (CoreShape (KmaxR) (RI.leafKOR railT))))))
    (valsS : List (Fin r))
    (stripLab : (x : I) → ℕ → (Fin N → Fin d) → Fin r)
    (stripQ : Program ((I × ℕ) × List (Fin d)) (Fin r) (labelQueryBits eI d) (finBitEncoding r))
    (stripRead : ∀ x p (a : Fin N → Fin d), stripQ.run ((x, p), List.ofFn a) = stripLab x p a)
    (x : I)
    (c : CExpr (R0r).signature)
    (P₀ : DecoProgram)
    (b₀ : EvenProg.TDBase Tb Gl)
    (henv₀ : (ENVR).run (x, []) = (((c, P₀), []), b₀))
    {D : (Fin N → Fin d) → Prop}
    (bZ : (Fin N → Fin d) → EvenProg.TDBase Tb Gl)
    (HoutL : (z : Fin N → Fin d) → CExpr (R0r).signature → List (Fin d) → ℕ → HV → (ARZ z).Sel → (ARZ z).Sel)
    (isIslandC : CExpr (R0r).signature → Bool)
    (hisl : ∀ s : CExpr (R0r).signature, islandTokProgram.run s.tokens = isIslandC s)
    (frames : ∀ z, D z → TDLegFrames Tb LB Gl (R0r) HV d (TL) (R0r).readerCount hreaders un hun act leafRP leafOP
      islandColP islandTokProgram
      carriesC eI (ENVR) (XR) (nameLetterProgram nms) (routeLetter_val Cd) code code₀
        (moveRtProgram (TL) (R0r).readerCount hreaders un hun act) PT DZ (ARZ)
        (fun _ σ => σ.1) Cw ew x (List.ofFn z) c P₀ (bZ z) z HoutL
      isIslandC)
    (v₀ : RowVisit (R0r).signature HV (Fin N → Fin d) (fun z => (ARZ z).Sel) d)
    (hv₀ : v₀.node = c)
    (hoff₀ : v₀.off = 0)
    (hρ₀ : v₀.ρ = 1)
    (hy₀ : ∀ z, v₀.y z = List.ofFn z)
    (hσ₀ : ∀ z, v₀.σ z = (ARZ z).lit [])
    {vR : RowVisit (R0r).signature HV (Fin N → Fin d) (fun z => (ARZ z).Sel) d}
    {q : ℕ}
    (hv : RowVisitsAt code act (EvenProg.inPC (TL) (XR) (eraseDecorated P₀)) (EvenProg.outPC (TL) (XR) (eraseDecorated
      P₀))
      (eraseDecorated P₀) (ARZ) HoutL carriesC isIslandC v₀ vR q)
    {cl U : CExpr (R0r).signature}
    (hn : vR.node = .comp cl U)
    (hI : isIslandC (.comp cl U) = true)
    (hslice : ∀ z, D z → sliceLP.run (EZ z, EvenProg.rootAt q vR.node) = vR.node.tokens)
    (SHZ : (z : Fin N → Fin d) → CExpr (R0r).signature → CExpr (R0r).signature → CExpr (R0r).signature →
      CExpr (R0r).signature → List (Fin d) → ℕ → HV → (RTr).Perms → HV → (ARZ z).Sel → Fin M.blocks →
        (Fin M.blocks → Pt.Entry) → Pt.Entry)
    {β nC : ℕ}
    (hcoreK : SymPlGH.Record.Direct.IslandCoreCK RI.closeL RI.localL RI.stripL RI.leafL (.comp cl U))
    (hpw : ProbeWords (eraseDecorated P₀) (isLocalC RI.closeL RI.localL) (isStripC RI.stripL) (.comp cl U))
    (hties : ∀ (s' : CExpr (R0r).signature) (q' v' : ℕ), EvenProg.SubAt c 0 0 s' q' v' → isLeafC RI.leafL s' = true →
      LeafTie (eraseDecorated P₀) s')
    (hwalk : (isLeafC RI.leafL (.comp cl U) || occReadNode carriesC cl U) = false)
    (hact : ∀ g, act 1 g = g)
    (hc : ∃ (E : Σ u v, OExpr (R0r).signature u v) (ps : List ℕ),
      CExpr.expandVars (XR) (eraseDecorated P₀) c = some (E, ps))
    (hlocL : ∀ l, locLP.run l = (RI.closeL l || RI.localL l))
    (hstripL : ∀ l, stripLP.run l = RI.stripL l)
    (hleafL : ∀ l, leafLP.run l = RI.leafL l)
    (hsv : ∀ z, D z → ∀ f w₁ C w₂ q v,
      EvenProg.SubAt c 0 0 (.comp f (.tensor (.identity w₁) (.tensor C (.identity w₂)))) q v →
      isLocalC RI.closeL RI.localL f = false →
      isStripC RI.stripL (.comp f (.tensor (.identity w₁) (.tensor C (.identity w₂)))) = true →
      ∀ off (st : LiftSt HV (RTr).Perms) (σ : (ARZ z).Sel), True → ∀ (x : Fin M.blocks → Pt.Entry) (col : Fin M.blocks),
        applyVal Pt ((stripVPL.run (EZ z, (0, EvenProg.rootAt q f, v, off, st, encTyped (TL) un (EZ z).2.1.2 σ.1)))
            col) x =
          SHZ z f (.identity w₁) C (.identity w₂)
            (EvenProg.yseg (List.ofFn z) v (.comp f (.tensor (.identity w₁) (.tensor C (.identity w₂))))) off st.1
            st.2.1 st.2.2 σ col x)
    (hKn : ∀ z, D z → 6 * (PT).length + 3 ≤ 20 * ((wenvLBits Tb LB Gl (R0r) HV d).size (EZ z) + K1) + 6)
    (ok : HV → Fin M.blocks → Prop)
    (hcount : ∀ ξ' : CoreShape (KmaxR) (RI.leafKOR railT), shapeCount (R0r).readerCount d ξ' ≤ r)
    (hlen₀ : ∀ w, (portWordAt (eraseDecorated P₀) w).length = b₀.1.1.1.2.1.getD (typedAddr w.1 (1 : HV)) 0)
    (hlenY : ∀ z, D z → (vR.y z).length = nVars (.comp cl U))
    (hsvR : ∀ z, D z → ((ARZ z).den (OUT z)).length = outLenC (eraseDecorated P₀) (.comp cl U))
    (hleafF : ∀ l, leafFlagP.run l = RI.leafL l)
    (hpure : ∀ z, D z → ∀ o ∈ moveOrigins (phiP.run (x, List.ofFn z)) (origTP.run (x, List.ofFn z)), ∀ q ∈ o.2,
      PiecePure P₀ railP.run q)
    (hcN : c.AddrsIn (NamedW nms (eraseDecorated P₀)))
    (htabT : ∀ l u v e, table l u v = some e →
      (RI.leafL l = false → ReadsInRunAt (TL) e) ∧ (RI.leafL l = true → ∃ Z, LeafReads (TL) (XF).letterOf e Z))
    (hletM : ∀ z, D z → WordNodesFit (TL) (XF) (eraseDecorated P₀) (fun _ J off => NodeLetterFit (XF) (eraseDecorated
      P₀)
      (turnCoords (XF) (CUP) (eraseDecorated P₀)) ((MZR) z).1 P₀ J off) 1 c 0)
    (hsplit : ∀ z, D z → WordNodesFit (TL) (XF) (eraseDecorated P₀) (fun _ J off =>
      ((wordKinds RI.stripL trLabel J).getD 0 0 ≠ 0 → PathTerm ((((MZR) z).1.lookup off).getD (.lit []))) ∧
      ((wordKinds RI.stripL trLabel J).getD 0 0 = 1 ∨ (wordKinds RI.stripL trLabel J).getD 0 0 = 2 →
        MidAligned P₀ ((((MZR) z).1.lookup off).getD (.lit [])))) 1 c 0)
    (honeM : ∀ z, D z → WordNodesFit (TL) (XF) (eraseDecorated P₀) (fun _ J off => leafFlagOf RI.leafL J = true →
      RefsOneLetter P₀ ((((MZR) z).1.lookup off).getD (.lit []))) 1 c 0)
    (expK : List CToken × List (Word × Word) → Option ((Σ u v, OExpr (R0r).signature u v) × List ℕ))
    (coordsK : List CToken × List (Word × Word) → List ℕ)
    (hexp : ∀ s : CExpr (R0r).signature,
      expK (shapeKey (eraseDecorated P₀) s) = CExpr.expandVars (XR) (eraseDecorated P₀) s)
    (hco : ∀ s : CExpr (R0r).signature,
      coordsK (shapeKey (eraseDecorated P₀) s) = wordCoords (eraseDecorated P₀) (XR) (RI.routeWP railT P₀) s) :
    CoreEvalTables WkR EvR D RI.closeL (fun l => RI.closeL l || RI.localL l) RI.stripL RI.leafL
      (fun s off _ z => oracleTurns hr (decoAlg PT (DZ z)) ((OZR) z) s off)
      (fun s off _ z => oracleTurnsK hr (decoAlg PT (DZ z)) ((OZR) z) (KTR) s off)
      (coreLTL code hrL (eraseDecorated P₀) (RI.routeWP railT P₀) Pt (XR) wt Cons lift ty lmatL (coreTwistOf code))
      (corePTL code hrL (eraseDecorated P₀) (RI.routeWP railT P₀) Pt (XR) wt Cons prowL (coreTwistOf code)) ∧
    CoreReadPlaces WkR EvR ok D (fun l => RI.closeL l || RI.localL l) RI.stripL RI.leafL nC carriesC
      (fun s off _ z => oracleTurns hr (decoAlg PT (DZ z)) ((OZR) z) s off)
      (fun s off _ z => oracleTurnsK hr (decoAlg PT (DZ z)) ((OZR) z) (KTR) s off)
      (fun t => (SHP).run (E0, (t, 1)))
      (fun t => descPos ((WS).readP.run x) (EvenProg.rootAt q (.comp cl U)) t)
      (fun blk col => dirDescPos ((WS).dirP.run x) (EvenProg.rootAt q (.comp cl U)) (TOB blk) col)
      TOB ((WS).readP.run x) (WS).valsProgram.run ((WS).labR x) ((WS).dirP.run x) ((WS).labD x) hdir P0 ∧
    CoreReadShapes WkR EvR D (fun l => RI.closeL l || RI.localL l) RI.stripL RI.leafL nC carriesC
      (fun s off _ z => oracleTurns hr (decoAlg PT (DZ z)) ((OZR) z) s off)
      (fun s off _ z => oracleTurnsK hr (decoAlg PT (DZ z)) ((OZR) z) (KTR) s off)
      (fun t => (SHP).run (E0, (t, 1))) TOB (EvenProg.rowCoreVisit WkR vR) cl U (q + cl.tokens.length) β ∧
    (∀ z, D z → oracleTurnsK hr (decoAlg PT (DZ z)) ((OZR) z) (KTR) cl vR.off =
      oracleTurns hr (decoAlg PT (DZ z)) ((OZR) z) cl vR.off) ∧
    (∀ w tv st, CoreReachedAt WkR EvR RI.leafL nC carriesC P0 (w, tv, st) →
      coreKind (fun l => RI.closeL l || RI.localL l) RI.stripL RI.leafL w.row.node = .leaf → ∀ z, D z →
        oracleTurnsK hr (decoAlg PT (DZ z)) ((OZR) z) (KTR) w.row.node w.row.off =
          oracleTurns hr (decoAlg PT (DZ z)) ((OZR) z) w.row.node w.row.off) ∧
    (∃ k : Fin ((KmaxR) + 1), (SHP).run (E0, (q + cl.tokens.length - 1, vR.ρ)) = .closure k ∧
      ∀ z, D z → ((vR.y z).take (nVars cl) ++
        oracleTurnsK hr (decoAlg PT (DZ z)) ((OZR) z) (KTR) cl vR.off).length = k) ∧
    (ξIn = CoreShape.inLetter →
      inLP = EvenProg.routeInFrLP Tb LB Gl (R0r) HV d (aToksBits (RTr) HV)
        (routeSitesLP Tb LB Gl (R0r) d (TL) un act code₀ locLP stripLP K1)
        (moveRtProgram (TL) (R0r).readerCount hreaders un hun act) (R0r).readerCount UNL
        (RI.leafKOR railT) (termToksProgram (RTr) HV) →
      ∃ dsc, ((WS).readP.run x)[descPos ((WS).readP.run x) (EvenProg.rootAt q (.comp cl U))
        (EvenProg.rootAt q (.comp cl U))]? = some dsc ∧ ∀ z, D z → ∀ s, (ARZ z).den (vR.σ z) = [s] →
          ((WS).labR x dsc z : ℕ) = valueCode (R0r).readerCount d ξIn (coreInValue (d := d) s)) ∧
    ∀ k : Fin ((KmaxR) + 1), (SHP).run (E0, (q + cl.tokens.length - 1, vR.ρ)) = .closure k →
      ∃ dsc, ((WS).readP.run x)[descPos ((WS).readP.run x) (EvenProg.rootAt q (.comp cl U))
        (q + cl.tokens.length - 1)]? = some dsc ∧ ∀ z, D z →
          ((vR.y z).take (nVars cl) ++ oracleTurns hr (decoAlg PT (DZ z)) ((OZR) z) cl vR.off).length = k →
          ((WS).labR x dsc z : ℕ) = valueCode (R0r).readerCount d (CoreShape.closure (Omax := RI.leafKOR railT) k)
            (coreClosureValue (EvenProg.rowCoreVisit WkR vR) cl
              (oracleTurns hr (decoAlg PT (DZ z)) ((OZR) z) cl vR.off) z) := by
  have h := routeCoreLeafReads_routeE_alg (mvProgram := moveRtProgram (TL) (R0r).readerCount hreaders un hun act) («PT» := PT)
    (v₀ := v₀) (hv := hv)
    («DZ» := DZ) (hunlo := hunlo) (hS := hS) (hconsZ := fun z => HCZ z) (A := ARZ) (tm := fun _ σ => σ.1) (hPT := rfl)
    (hlit := fun _ => rfl) (hdenA := fun _ _ => rfl) (hndA := fun _ σ => σ.2) (htmT := fun _ _ _ => rfl)
    (htmD := fun _ _ _ => rfl) (mate := mate)
    (RI := RI) (railT := railT) (Tb := Tb) (LB := LB) (Gl := Gl) (d := d) (hreaders := hreaders) (un := un)
    (hun := hun) (act := act) (leafRP := leafRP) (leafOP := leafOP) (islandColP := islandColP)
    (islandTokProgram := islandTokProgram) (carriesC := carriesC) (eI := eI) (code := code) (code₀ := code₀) (sliceLP := sliceLP)
    (trProgram := trProgram) (leafP := leafP) (LK := LK) (cupFbP := cupFbP) (capFbP := capFbP) (clP := clP) (trFbP := trFbP)
    (FbW := FbW) (Ks := Ks) (tlP := tlP) (htl := htl) (slot0 := slot0) (loProgram := loProgram) (railP := railP) (hrail := hrail)
    (leafFlagP := leafFlagP) (exprP := exprP) (PcP := PcP) (phiP := phiP) (sharedP := sharedP) (origTP := origTP)
    (origIP := origIP) (marksProgram := marksProgram) (trLabel := trLabel) (c₀ := c₀) (Pt := Pt) (locLP := locLP)
    (stripLP := stripLP) (leafLP := leafLP) (K0 := K0) (K1 := K1) (Cw := Cw) (ew := ew) (stripVPL := stripVPL)
    (hr := hr) (hrL := hrL) (wt := wt) (Cons := Cons) (lift := lift) (ty := ty) (lmatL := lmatL) (prowL := prowL)
    (inLP := inLP) (r := r) (hr0 := hr0) (hdir := hdir) (σ₀ := σ₀) (ξIn := ξIn) (dD := dD) (sP := sP) (valsS := valsS)
    (stripLab := stripLab) (stripQ := stripQ) (stripRead := stripRead) (x := x) (c := c) (P₀ := P₀) (b₀ := b₀)
    (henv₀ := henv₀) (D := D) (bZ := bZ) (HoutL := HoutL) (isIslandC := isIslandC) (hisl := hisl) (frames := frames)
    (hv₀ := hv₀) (hoff₀ := hoff₀) (hρ₀ := hρ₀) (hy₀ := hy₀) (hσ₀ := hσ₀) (vR := vR) (q := q) (cl := cl) (U := U)
    (hn := hn) (hI := hI) (hslice := hslice) (SHZ := SHZ) (β := β) (nC := nC) (hcoreK := hcoreK) (hpw := hpw)
    (hties := hties) (hwalk := hwalk) (hact := hact) (hc := hc) (hlocL := hlocL) (hstripL := hstripL)
    (hleafL := hleafL) (hsv := hsv) (hKn := hKn) (ok := ok) (hcount := hcount) (hlen₀ := hlen₀) (hlenY := hlenY)
    (hsvR := hsvR) (hleafF := hleafF) (hpure := hpure) (hcN := hcN) (htabT := htabT) (hletM := hletM)
    (hsplit := hsplit) (honeM := honeM) (expK := expK) (coordsK := coordsK) (hexp := hexp) (hco := hco)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact h.1
  · exact h.2.1
  · exact h.2.2.1
  · exact h.2.2.2.1
  · exact h.2.2.2.2.1
  · exact h.2.2.2.2.2.1
  · exact h.2.2.2.2.2.2.1
  · exact h.2.2.2.2.2.2.2

end RouteER

end SymPlGH.Record.Direct
