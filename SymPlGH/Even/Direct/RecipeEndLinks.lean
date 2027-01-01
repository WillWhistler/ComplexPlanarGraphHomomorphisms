module

public import SymPlGH.Even.Direct.RecipeEndOrigins
public import SymPlGH.Even.Direct.OwnerCuts
public import SymPlGH.Even.Direct.TerminalPassages

/-!
# The strands of an owner recipe as paths of links of its compiled expression

See Section 14.

The strands of an owner recipe cut at some letters are walks between the ends of its letters: across a join, and from
one end of a letter that is not cut to its other end (`Expr.CutLinked`). Partners across the middle word of a composite
have one origin (`endOrig_middlePartner`). A table realizes its joins when the two ends of every join inside it have
origins joined through turn slots and text variables (`EndPath`, `TableJoinAt`, `TablesJoin`); such paths lift along a
context (`EndPath.lift`), and so do the partners across every join (`endOrig_joinStep`). The two ends of a letter of
an identity or of a coupon have one origin; those of a letter of a read cup are joined by the diagonal of the cup, and
those of a letter of a cap that is not cut by the links of the cap at its two places and by its diagonal
(`endOrig_letter`):
the read layers of the cuts pass every letter of the cap but their own (`cutCap_link_cap`), and its diagonals off the
pairs `free` are links (`cutCap_link_diag`) when the pairs at the caps are the slots of their cuts (`CapsFree`). The
links of a factor are links of the expression around it as long as their origins stay off the outputs of the
occurrences (`LinksLift`). So, when the tables realize their joins and the output letters of the coupons keep their
origins in every context (`CouponOutOK`), the two ends of a cut strand have origins joined by the links off the pairs
at every offset, counted backwards along the dualized joins (`endOrig_cutLinked`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

local notation "Recipe" => SymPlGH.Record.Direct.Expr

variable {L : ExactFieldPresentation} {R : RecordDatum L}

/-! ## Contexts -/

/-- **A context of a factor**: a map from its origins to those of an expression around it, keeping the outputs of the
occurrences, the turn slots and the text variables. -/
structure PosCtx (Φ : PosSrc → PosSrc) : Prop where
  occOut : Φ .occOut = .occOut
  turn : ∀ i, Φ (.turn i) = .turn i
  var : ∀ i, Φ (.var i) = .var i

/-- The identity is a position context. -/
theorem posCtx_id : PosCtx id := ⟨rfl, fun _ => rfl, fun _ => rfl⟩

/-- Composing a position context with passing through an inner expression gives a position context. -/
theorem PosCtx.through {Φ : PosSrc → PosSrc} (h : PosCtx Φ) (inner : List PosSrc) :
    PosCtx (Φ ∘ PosSrc.through inner) :=
  ⟨h.occOut, h.turn, h.var⟩

/-- Composing a position context with shifting inputs gives a position context. -/
theorem PosCtx.shiftInp {Φ : PosSrc → PosSrc} (h : PosCtx Φ) (n : ℕ) : PosCtx (Φ ∘ PosSrc.shiftInp n) :=
  ⟨h.occOut, h.turn, h.var⟩

section Links

variable (X : CompressedExpansion R.signature) (ws : WordProgram)
  (letterCup : ∀ a : Letter, OExpr R.signature [] [X.letterOf a, X.letterOf (dualLetter a)])
  (carries : Fin R.signature.coupons → Bool)
  (tabOrig : ℕ → ℕ × Bool → ℕ × Bool → List PosSrc)
  (tabSteps : ℕ → ℕ × Bool → ℕ × Bool → List (PosSrc × PosSrc)) (free : List ℕ)

/-- **The links off the pairs `free` of a factor lift along a context** into the links `L` of the expression around
it: every link whose two origins the context keeps off the outputs of the occurrences. -/
def LinksLift (Φ : PosSrc → PosSrc) (c : CExpr R.signature) (vb tb : ℕ) (L : List (PosSrc × PosSrc)) : Prop :=
  ∀ p ∈ strandStepsF X ws letterCup carries tabOrig tabSteps free c vb tb, Φ p.1 ≠ .occOut → Φ p.2 ≠ .occOut →
    (Φ p.1, Φ p.2) ∈ L

/-- The strand steps lift to themselves along the identity context. -/
theorem linksLift_self (c : CExpr R.signature) (vb tb : ℕ) :
    LinksLift X ws letterCup carries tabOrig tabSteps free id c vb tb
      (strandStepsF X ws letterCup carries tabOrig tabSteps free c vb tb) :=
  fun _ hp _ _ => hp

variable {X ws letterCup carries tabOrig tabSteps free}

/-- A strand step lifts to a link. -/
theorem LinksLift.rel {Φ : PosSrc → PosSrc} {c : CExpr R.signature} {vb tb : ℕ} {L : List (PosSrc × PosSrc)}
    (h : LinksLift X ws letterCup carries tabOrig tabSteps free Φ c vb tb L) {a b : PosSrc}
    (hab : (a, b) ∈ strandStepsF X ws letterCup carries tabOrig tabSteps free c vb tb) (ha : Φ a ≠ .occOut)
    (hb : Φ b ≠ .occOut) : Relation.EqvGen (fun p q => (p, q) ∈ L) (Φ a) (Φ b) :=
  .rel _ _ (h (a, b) hab ha hb)

/-- **A path of links of a factor lifts along a context** when the context keeps every origin on the path off the
outputs of the occurrences. -/
theorem LinksLift.eqvGen {Φ : PosSrc → PosSrc} {c : CExpr R.signature} {vb tb : ℕ} {L : List (PosSrc × PosSrc)}
    (h : LinksLift X ws letterCup carries tabOrig tabSteps free Φ c vb tb L) {R' : PosSrc → PosSrc → Prop}
    (H : ∀ p q, R' p q → (p, q) ∈ strandStepsF X ws letterCup carries tabOrig tabSteps free c vb tb ∧
      Φ p ≠ .occOut ∧ Φ q ≠ .occOut) {x y : PosSrc} (hxy : Relation.EqvGen R' x y) :
    Relation.EqvGen (fun p q => (p, q) ∈ L) (Φ x) (Φ y) := by
  induction hxy with
  | rel p q hpq =>
      obtain ⟨h1, h2, h3⟩ := H p q hpq
      exact .rel _ _ (h (p, q) h1 h2 h3)
  | refl => exact .refl _
  | symm _ _ _ ih => exact .symm _ _ ih
  | trans _ _ _ _ _ ih₁ ih₂ => exact .trans _ _ _ ih₁ ih₂

/-- Links lift from a composite to its left factor, when it is not an occurrence read node. -/
theorem LinksLift.comp_left {Φ : PosSrc → PosSrc} {f g : CExpr R.signature} {vb tb : ℕ}
    {L : List (PosSrc × PosSrc)} (hor : occReadNode carries f g = false)
    (h : LinksLift X ws letterCup carries tabOrig tabSteps free Φ (.comp f g) vb tb L) :
    LinksLift X ws letterCup carries tabOrig tabSteps free Φ f vb tb L := fun p hp =>
  h p (by
    rw [strandStepsF, hor]
    simp only [Bool.false_eq_true, ↓reduceIte, List.mem_append]
    exact Or.inl hp)

/-- Links lift from a composite to its right factor, when it is not an occurrence read node. -/
theorem LinksLift.comp_right {Φ : PosSrc → PosSrc} (hΦ : PosCtx Φ) {f g : CExpr R.signature} {vb tb : ℕ}
    {L : List (PosSrc × PosSrc)} (hor : occReadNode carries f g = false)
    (h : LinksLift X ws letterCup carries tabOrig tabSteps free Φ (.comp f g) vb tb L) :
    LinksLift X ws letterCup carries tabOrig tabSteps free
      (Φ ∘ PosSrc.through (outOrigins X ws letterCup tabOrig f vb tb)) g (vb + nVars f)
      (tb + nTurns X ws letterCup f) L := by
  intro p hp h1 h2
  have n1 : PosSrc.through (outOrigins X ws letterCup tabOrig f vb tb) p.1 ≠ .occOut := fun e =>
    h1 (by simp only [Function.comp_apply, e, hΦ.occOut])
  have n2 : PosSrc.through (outOrigins X ws letterCup tabOrig f vb tb) p.2 ≠ .occOut := fun e =>
    h2 (by simp only [Function.comp_apply, e, hΦ.occOut])
  refine h (PosSrc.through _ p.1, PosSrc.through _ p.2) ?_ h1 h2
  rw [strandStepsF, hor]
  simp only [Bool.false_eq_true, ↓reduceIte, List.mem_append, List.mem_filter, List.mem_map]
  exact Or.inr ⟨⟨p, hp, rfl⟩, by simp [n1, n2]⟩

/-- Links lift from a tensor to its left factor. -/
theorem LinksLift.tensor_left {Φ : PosSrc → PosSrc} {f g : CExpr R.signature} {vb tb : ℕ}
    {L : List (PosSrc × PosSrc)} (h : LinksLift X ws letterCup carries tabOrig tabSteps free Φ (.tensor f g) vb tb L) :
    LinksLift X ws letterCup carries tabOrig tabSteps free Φ f vb tb L := fun p hp =>
  h p (by
    rw [strandStepsF]
    exact List.mem_append_left _ hp)

/-- Links lift from a tensor to its right factor. -/
theorem LinksLift.tensor_right {Φ : PosSrc → PosSrc} {f g : CExpr R.signature} {vb tb : ℕ}
    {L : List (PosSrc × PosSrc)} (h : LinksLift X ws letterCup carries tabOrig tabSteps free Φ (.tensor f g) vb tb L) :
    LinksLift X ws letterCup carries tabOrig tabSteps free (Φ ∘ PosSrc.shiftInp (inLen ws f)) g (vb + nVars f)
      (tb + nTurns X ws letterCup f) L := fun p hp =>
  h (PosSrc.shiftInp _ p.1, PosSrc.shiftInp _ p.2) (by
    rw [strandStepsF]
    exact List.mem_append_right _ (List.mem_map.mpr ⟨p, hp, rfl⟩))

end Links

/-! ## The links of a compiled cap -/

section CutCaps

variable (X : CompressedExpansion R.signature) (ws : WordProgram)
  (letterCup : ∀ a : Letter, OExpr R.signature [] [X.letterOf a, X.letterOf (dualLetter a)])
  (carries : Fin R.signature.coupons → Bool)
  (tabOrig : ℕ → ℕ × Bool → ℕ × Bool → List PosSrc)
  (tabSteps : ℕ → ℕ × Bool → ℕ × Bool → List (PosSrc × PosSrc)) (free : List ℕ)

/-- Reading the input positions over a range at an index in range gives that input. -/
theorem getD_range_inp {n j : ℕ} (hj : j < n) : ((List.range n).map PosSrc.inp).getD j .occOut = .inp j := by
  simp [List.getD_eq_getElem?_getD, hj]

/-- **The read layer of a cut passes the input of its cap but the cut letter**, whose origin is its reader variable. -/
theorem outOrigins_cutLayer_getD (a : Fin R.letters) (A : ℕ) (t : ℕ × ℕ × ℕ) (x : Letter)
    (hx : ws.word t.2.1 = [x]) (hW : ws.word t.1 ++ ([x] ++ ws.word t.2.2) = ws.word A) (vb tb : ℕ) {i : ℕ}
    (hi : i < (ws.word A).length + (ws.word A).length) :
    (outOrigins X ws letterCup tabOrig (cutLayer a A t) vb tb).getD i .occOut =
      if i = (ws.word A).length + (ws.word t.1).length then .var vb else .inp i := by
  have hl := congrArg List.length hW
  simp only [List.length_append, List.length_singleton] at hl
  have hv0 : ∀ q : ℕ × Bool, nVars (CExpr.identity (S := R.signature) q) = 0 := fun _ => rfl
  simp only [cutLayer, readPiece, outOrigins, hv0, Nat.add_zero, inLen, portWordAt, Bool.false_eq_true,
    ↓reduceIte, length_dualWord, hx, List.length_singleton, List.map_cons, List.map_nil, PosSrc.through]
  rw [getD_append_occOut]
  simp only [List.length_map, List.length_range]
  split_ifs with h1 h2 h2
  · omega
  · exact getD_range_inp h1
  · rw [getD_map_occOut _ rfl, getD_append_occOut]
    simp only [List.length_map, List.length_range]
    split_ifs with h3
    · omega
    · rw [getD_map_occOut _ rfl, show i - (ws.word A).length - (ws.word t.1).length = 0 by omega]
      rfl
  · rw [getD_map_occOut _ rfl, getD_append_occOut]
    simp only [List.length_map, List.length_range]
    split_ifs with h3
    · rw [getD_range_inp h3]
      simp only [PosSrc.shiftInp, PosSrc.inp.injEq]
      omega
    · rw [getD_map_occOut _ rfl, List.singleton_append]
      obtain ⟨j, hj⟩ : ∃ j, i - (ws.word A).length - (ws.word t.1).length = j + 1 :=
        ⟨_, (Nat.succ_pred_eq_of_pos (by omega)).symm⟩
      rw [hj, List.getD_cons_succ, getD_map_occOut _ rfl, getD_range_inp (by omega)]
      simp only [PosSrc.shiftInp, PosSrc.inp.injEq]
      omega

/-- **The link of the read layer of a cut**: its reader variable and the cut letter. -/
theorem strandStepsF_cutLayer (a : Fin R.letters) (A : ℕ) (t : ℕ × ℕ × ℕ) (x : Letter)
    (hx : ws.word t.2.1 = [x]) (vb tb : ℕ) :
    strandStepsF X ws letterCup carries tabOrig tabSteps free (cutLayer a A t) vb tb =
      [(.var vb, .inp ((ws.word A).length + (ws.word t.1).length))] := by
  have hv0 : ∀ q : ℕ × Bool, nVars (CExpr.identity (S := R.signature) q) = 0 := fun _ => rfl
  rw [strandStepsF_of_nTurns X ws letterCup carries tabOrig tabSteps free _ vb tb
    (nTurns_freshLayer X ws letterCup (isFreshLayer_cutLayer a A t))]
  simp [cutLayer, readPiece, strandSteps, hv0, occReadNode, outOrigins, portWordAt, hx, inLen, length_dualWord,
    PosSrc.through, PosSrc.shiftInp, Nat.add_comm]

variable (letter : ℕ × Bool → Fin R.letters) (A : ℕ)

/-- A cut layer has one variable. -/
theorem nVars_cutLayer (t : ℕ × ℕ × ℕ) : nVars (cutLayer (S := R.signature) (letter (t.2.1, false)) A t) = 1 := by
  simp [nVars, cutLayer, readPiece, CExpr.varKinds]

/-- A cut layer and a cut cap are not an occurrence read node. -/
theorem occReadNode_cutCap (t : ℕ × ℕ × ℕ) (ts : List (ℕ × ℕ × ℕ)) :
    occReadNode carries (cutLayer (S := R.signature) (letter (t.2.1, false)) A t) (cutCap letter A ts) = false := by
  simp [cutLayer, occReadNode]

/-- **The cap of a compiled cap links its slots to its input letters but the cut letters**, the read layers passing
them. -/
theorem cutCap_link_cap (hA : ¬turnCoords X letterCup ws (.cap (A, false)) = []) :
    ∀ (ts : List (ℕ × ℕ × ℕ)) (vb tb : ℕ),
      (∀ t ∈ ts, ∃ x, ws.word t.2.1 = [x] ∧ ws.word t.1 ++ ([x] ++ ws.word t.2.2) = ws.word A) →
      ∀ i < (ws.word A).length + (ws.word A).length, (∀ t ∈ ts, i ≠ (ws.word A).length + (ws.word t.1).length) →
        (.turn (tb + i), .inp i) ∈ strandStepsF X ws letterCup carries tabOrig tabSteps free (cutCap letter A ts) vb tb
  | [], vb, tb, _, i, hi, _ => by
      simp only [cutCap, strandStepsF, hA, ↓reduceIte, portWordAt, Bool.false_eq_true, List.mem_append,
        List.mem_map, List.mem_range]
      exact Or.inl ⟨i, hi, rfl⟩
  | t :: ts, vb, tb, hts, i, hi, hne => by
      obtain ⟨x, hx, hW⟩ := hts t List.mem_cons_self
      have IH := cutCap_link_cap hA ts (vb + 1) tb (fun t' ht' => hts t' (List.mem_cons_of_mem _ ht')) i hi
        (fun t' ht' => hne t' (List.mem_cons_of_mem _ ht'))
      have hnt : nTurns X ws letterCup (cutLayer (S := R.signature) (letter (t.2.1, false)) A t) = 0 :=
        nTurns_freshLayer X ws letterCup (isFreshLayer_cutLayer _ A t)
      have hthr : PosSrc.through (outOrigins X ws letterCup tabOrig (cutLayer (letter (t.2.1, false)) A t) vb tb)
          (.inp i) = .inp i := by
        simp only [PosSrc.through]
        rw [outOrigins_cutLayer_getD X ws letterCup tabOrig _ A t x hx hW vb tb hi]
        simp only [hne t List.mem_cons_self, ↓reduceIte]
      rw [show cutCap letter A (t :: ts) = .comp (cutLayer (letter (t.2.1, false)) A t) (cutCap letter A ts) from rfl,
        strandStepsF, occReadNode_cutCap carries letter A t ts]
      simp only [Bool.false_eq_true, ↓reduceIte, List.mem_append, List.mem_filter, List.mem_map]
      refine Or.inr ⟨⟨(.turn (tb + i), .inp i), by rw [nVars_cutLayer letter A t, hnt, Nat.add_zero]; exact IH,
        Prod.ext rfl hthr⟩, by simp⟩

/-- **The diagonals of a compiled cap off the pairs `free` are links.** -/
theorem cutCap_link_diag (hA : ¬turnCoords X letterCup ws (.cap (A, false)) = []) :
    ∀ (ts : List (ℕ × ℕ × ℕ)) (vb tb : ℕ), ∀ i < (ws.word A).length, tb + i ∉ free →
      (.turn (tb + i), .turn (tb + ((ws.word A).length + (ws.word A).length - 1 - i))) ∈
        strandStepsF X ws letterCup carries tabOrig tabSteps free (cutCap letter A ts) vb tb
  | [], vb, tb, i, hi, hf => by
      simp only [cutCap, strandStepsF, hA, ↓reduceIte, portWordAt, Bool.false_eq_true, List.mem_append,
        turnDiagPairsF, List.mem_map, List.mem_filter, List.mem_range]
      exact Or.inr ⟨i, ⟨hi, by simpa using hf⟩, rfl⟩
  | t :: ts, vb, tb, i, hi, hf => by
      have IH := cutCap_link_diag hA ts (vb + 1) tb i hi hf
      have hnt : nTurns X ws letterCup (cutLayer (S := R.signature) (letter (t.2.1, false)) A t) = 0 :=
        nTurns_freshLayer X ws letterCup (isFreshLayer_cutLayer _ A t)
      rw [show cutCap letter A (t :: ts) = .comp (cutLayer (letter (t.2.1, false)) A t) (cutCap letter A ts) from rfl,
        strandStepsF, occReadNode_cutCap carries letter A t ts]
      simp only [Bool.false_eq_true, ↓reduceIte, List.mem_append, List.mem_filter, List.mem_map]
      exact Or.inr ⟨⟨_, by rw [nVars_cutLayer letter A t, hnt, Nat.add_zero]; exact IH, rfl⟩, by simp⟩

/-- **The reader variable of every cut of a compiled cap is linked to its letter**, the cuts at distinct letters. -/
theorem cutCap_link_read :
    ∀ (ts : List (ℕ × ℕ × ℕ)) (vb tb : ℕ),
      (∀ t ∈ ts, ∃ x, ws.word t.2.1 = [x] ∧ ws.word t.1 ++ ([x] ++ ws.word t.2.2) = ws.word A) →
      (ts.map fun t => (ws.word t.1).length).Nodup →
      ∀ (j : ℕ) (t : ℕ × ℕ × ℕ), ts[j]? = some t →
        (.var (vb + j), .inp ((ws.word A).length + (ws.word t.1).length)) ∈
          strandStepsF X ws letterCup carries tabOrig tabSteps free (cutCap letter A ts) vb tb
  | [], _, _, _, _, _, _, hj => by simp at hj
  | t₀ :: ts, vb, tb, hts, hnd, j, t, hj => by
      obtain ⟨x, hx, hW⟩ := hts t₀ List.mem_cons_self
      have hnt : nTurns X ws letterCup (cutLayer (S := R.signature) (letter (t₀.2.1, false)) A t₀) = 0 :=
        nTurns_freshLayer X ws letterCup (isFreshLayer_cutLayer _ A t₀)
      rw [show cutCap letter A (t₀ :: ts) =
          .comp (cutLayer (letter (t₀.2.1, false)) A t₀) (cutCap letter A ts) from rfl,
        strandStepsF, occReadNode_cutCap carries letter A t₀ ts]
      simp only [Bool.false_eq_true, ↓reduceIte, List.mem_append, List.mem_filter, List.mem_map]
      cases j with
      | zero =>
          simp only [List.getElem?_cons_zero, Option.some.injEq] at hj
          subst hj
          left
          rw [strandStepsF_cutLayer X ws letterCup carries tabOrig tabSteps free _ A t₀ x hx vb tb]
          simp
      | succ j =>
          simp only [List.getElem?_cons_succ] at hj
          have ht : t ∈ ts := List.mem_of_getElem? hj
          obtain ⟨x', hx', hW'⟩ := hts t (List.mem_cons_of_mem _ ht)
          have hne : (ws.word t.1).length ≠ (ws.word t₀.1).length := by
            intro h
            have := (List.nodup_cons.mp hnd).1
            exact this (List.mem_map.mpr ⟨t, ht, h⟩)
          have hl := congrArg List.length hW'
          simp only [List.length_append, List.length_singleton] at hl
          have IH := cutCap_link_read ts (vb + 1) tb (fun t' ht' => hts t' (List.mem_cons_of_mem _ ht'))
            (List.nodup_cons.mp hnd).2 j t hj
          have hthr : PosSrc.through (outOrigins X ws letterCup tabOrig (cutLayer (letter (t₀.2.1, false)) A t₀) vb tb)
              (.inp ((ws.word A).length + (ws.word t.1).length)) =
                .inp ((ws.word A).length + (ws.word t.1).length) := by
            simp only [PosSrc.through]
            rw [outOrigins_cutLayer_getD X ws letterCup tabOrig _ A t₀ x hx hW vb tb (by omega)]
            simp only [Nat.add_left_cancel_iff, hne, ↓reduceIte]
          right
          refine ⟨⟨_, by rw [nVars_cutLayer letter A t₀, hnt, Nat.add_zero]; exact IH, ?_⟩, ?_⟩
          · exact Prod.ext (by
              show PosSrc.var (vb + 1 + j) = PosSrc.var (vb + (j + 1))
              rw [Nat.add_assoc, Nat.add_comm 1 j]) hthr
          · simp

end CutCaps

/-! ## The two ends of a letter -/

section Letters

variable (NT : NodeTables R.signature) (ws : WordProgram) (ra : ℕ → ℕ) (cutsAt : ℕ → List (ℕ × ℕ × ℕ × ℕ))
  (segs : ℕ → List (ℕ × Bool × Bool × ℕ)) (X : CompressedExpansion R.signature)
  (letterCup : ∀ a : Letter, OExpr R.signature [] [X.letterOf a, X.letterOf (dualLetter a)])
  (carries : Fin R.signature.coupons → Bool)
  (tabOrig : ℕ → ℕ × Bool → ℕ × Bool → List PosSrc)
  (tabSteps : ℕ → ℕ × Bool → ℕ × Bool → List (PosSrc × PosSrc)) (free : List ℕ)
  (ws0 : WordProgram) (P : DecoProgram)

/-- **The pairs `free` at the caps of a recipe are the slots of their cuts** (Lemma 14.34): at a cap reading two turn
slots per letter, at the turn offset of the cap, a first slot of a diagonal in `free` is the slot of the dual of the
letter of a cut. -/
def CapsFree : Recipe → ℕ → Prop
  | .cap w, tb => nTurns X ws letterCup (.cap (ra w, false)) = (ws.word (ra w)).length + (ws.word (ra w)).length →
      ∀ i < (ws.word (ra w)).length, tb + i ∈ free →
        ∃ c ∈ cutsAt w, i = (ws.word (ra w)).length - 1 - (ws.word c.2.1).length
  | .comp f g, tb => CapsFree f tb ∧ CapsFree g (tb + nTurns X ws letterCup (recipeC NT ws ra cutsAt f))
  | .tensor f g, tb => CapsFree f tb ∧ CapsFree g (tb + nTurns X ws letterCup (recipeC NT ws ra cutsAt f))
  | _, _ => True

/-- Letter positions are monotone in the index. -/
theorem letPos_le_letPos (w : ℕ) {i j : ℕ} (hij : i ≤ j) :
    letPos ws ra segs (w, i) ≤ letPos ws ra segs (w, j) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hij
  simp only [letPos, List.take_add, List.map_append, List.sum_append]
  omega

variable (hws : ∀ a, (P.word a).map Prod.fst = ws.word a)

include hws in
/-- **The place of the letter of a cut** in the compiled word of its cap is the length of its prefix. -/
theorem letPos_cut {w : ℕ} (hW : WordsOK NT ws ra cutsAt segs P X carries (.cap w)) {c : ℕ × ℕ × ℕ × ℕ}
    (hc : c ∈ cutsAt w) : letPos ws ra segs (w, c.1) = (ws.word c.2.1).length ∧ letLen ws ra segs (w, c.1) = 1 ∧
      c.1 < (segs (ra w)).length := by
  obtain ⟨hk, h1, h2, -, h4⟩ := hW.2 c hc
  refine ⟨?_, ?_, hk⟩
  · simp only [letPos]
    rw [← length_segDecoWord_segWidth ws P hws, h1, ← hws, List.length_map]
  · have := length_segDecoWord_segWidth ws P hws [(segs (ra w)).getD c.1 (0, false, false, 0)]
    rw [h2, h4] at this
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero] at this
    exact this.symm

include hws in
/-- **A compiled letter of a letter of a cap off its cuts is no cut letter.** -/
theorem letPos_ne_cut {w : ℕ} (hW : WordsOK NT ws ra cutsAt segs P X carries (.cap w)) {i k : ℕ}
    (hi : i < (segs (ra w)).length) (hk : k < letLen ws ra segs (w, i)) (hni : i ∉ (cutsAt w).map Prod.fst) :
    ∀ c ∈ cutsAt w, letPos ws ra segs (w, i) + k ≠ (ws.word c.2.1).length := by
  intro c hc
  obtain ⟨hp, hl, hc1⟩ := letPos_cut NT ws ra cutsAt segs X carries P hws hW hc
  have hci : c.1 ≠ i := fun h => hni (List.mem_map.mpr ⟨c, hc, h⟩)
  rw [← hp]
  rcases Nat.lt_or_gt_of_ne hci with h | h
  · have h1 := letPos_le_letPos ws ra segs w (show c.1 + 1 ≤ i by omega)
    have h2 := letPos_succ ws ra segs (w, c.1) hc1
    simp only at h2
    omega
  · have h1 := letPos_le_letPos ws ra segs w (show i + 1 ≤ c.1 by omega)
    have h2 := letPos_succ ws ra segs (w, i) hi
    simp only at h2
    omega

include hws in
/-- **The two ends of a letter of a recipe have origins joined by links** (Lemma 14.34), lifted along a
context: equal at an identity and at a coupon, joined by the diagonal of a read cup, and by the links of a cap at the
two places of a letter off its cuts and its diagonal. -/
theorem endOrig_letter :
    ∀ (r : Recipe) (vb tb : ℕ) (Φ : PosSrc → PosSrc) (L : List (PosSrc × PosSrc)), r.addresses.Nodup →
      (∀ a ∈ r.addresses, (segs (ra a)).length = (ws0.word a).length) → WordsOK NT ws ra cutsAt segs P X carries r →
      PosCtx Φ → LinksLift X ws letterCup carries tabOrig tabSteps free Φ (recipeC NT ws ra cutsAt r) vb tb L →
      CapsFree NT ws ra cutsAt X letterCup free r tb →
      ∀ x ∈ Expr.positions ws0 r, (x.1 ∈ Expr.capAddrs r → x.2 ∉ (cutsAt x.1).map Prod.fst ∧
        nTurns X ws letterCup (.cap (ra x.1, false)) = (ws.word (ra x.1)).length + (ws.word (ra x.1)).length) →
      ∀ (b : Bool) (k : ℕ), k < letLen ws ra segs x →
        Φ (endOrig NT ws ra cutsAt segs X letterCup tabOrig r vb tb (x, b) k) ≠ .occOut →
        Φ (endOrig NT ws ra cutsAt segs X letterCup tabOrig r vb tb (x, !b) k) ≠ .occOut →
        Relation.EqvGen (fun p q => (p, q) ∈ L) (Φ (endOrig NT ws ra cutsAt segs X letterCup tabOrig r vb tb (x, b) k))
          (Φ (endOrig NT ws ra cutsAt segs X letterCup tabOrig r vb tb (x, !b) k))
  | .coupon _ _ _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _ => by
      simp only [endOrig]
      exact .refl _
  | .identity _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _ => by
      simp only [endOrig]
      exact .refl _
  | .cup w, vb, tb, Φ, L, _, hlen, hW, hΦ, hL, _, ⟨a, i⟩, hx, _, b, k, hk, _, _ => by
      simp only [Expr.positions, Expr.addresses, List.flatMap_cons, List.flatMap_nil, List.append_nil,
        Expr.mem_posWord] at hx
      obtain ⟨ha, hi⟩ := hx
      subst a
      have hN := sum_segWidth_of_word ws P hws (show segDecoWord P (segs (ra w)) = P.word (ra w) from hW)
      have hle := letPos_add_letLen_le ws ra segs (w, i) (by rw [hlen w (by simp [Expr.addresses])]; exact hi)
      simp only at hle hk
      have hlink : (PosSrc.turn (tb + (letPos ws ra segs (w, i) + k)),
          PosSrc.turn (tb + ((ws.word (ra w)).length + (ws.word (ra w)).length - 1 - (letPos ws ra segs (w, i) + k)))) ∈
          strandStepsF X ws letterCup carries tabOrig tabSteps free (recipeC NT ws ra cutsAt (.cup w)) vb tb := by
        simp only [recipeC, translateRecipeCut, strandStepsF, turnDiagPairs, portWordAt, Bool.false_eq_true,
          ↓reduceIte, List.mem_map, List.mem_range]
        exact ⟨_, by omega, rfl⟩
      have h := hL.rel hlink (by rw [hΦ.turn]; simp) (by rw [hΦ.turn]; simp)
      cases b
      · simp only [endOrig, Bool.false_eq_true, ↓reduceIte, Bool.not_false]
        exact .symm _ _ h
      · simp only [endOrig, ↓reduceIte, Bool.not_true, Bool.false_eq_true]
        exact h
  | .cap w, vb, tb, Φ, L, _, hlen, hW, hΦ, hL, hCF, ⟨a, i⟩, hx, hcap, b, k, hk, h1, h2 => by
      simp only [Expr.positions, Expr.addresses, List.flatMap_cons, List.flatMap_nil, List.append_nil,
        Expr.mem_posWord] at hx
      obtain ⟨ha, hi⟩ := hx
      subst a
      obtain ⟨hni, hnt⟩ := hcap (by simp [Expr.capAddrs])
      simp only at hni hnt hk
      have hsi : i < (segs (ra w)).length := by rw [hlen w (by simp [Expr.addresses])]; exact hi
      have hN := sum_segWidth_of_word ws P hws hW.1
      have hle := letPos_add_letLen_le ws ra segs (w, i) hsi
      simp only at hle
      have hA : ¬turnCoords X letterCup ws (.cap (ra w, false)) = [] := by
        rw [turnCoords_cap_eq_nil_iff (by simpa [portWordAt] using hnt)]
        simp only [portWordAt, Bool.false_eq_true, ↓reduceIte]
        intro h0
        rw [h0] at hN
        simp only [List.length_nil] at hN
        omega
      have hts : ∀ t ∈ (cutsAt w).map Prod.snd, ∃ x, ws.word t.2.1 = [x] ∧
          ws.word t.1 ++ ([x] ++ ws.word t.2.2) = ws.word (ra w) := by
        intro t ht
        obtain ⟨c, hc, rfl⟩ := List.mem_map.mp ht
        obtain ⟨hk1, h1', h2', h3', h4'⟩ := hW.2 c hc
        exact cut_words ws P hws hW.1 hk1 h1' h2' h3' h4'
      have hncut := letPos_ne_cut NT ws ra cutsAt segs X carries P hws hW hsi hk hni
      have hfree : tb + ((ws.word (ra w)).length - 1 - (letPos ws ra segs (w, i) + k)) ∉ free := by
        intro hf
        obtain ⟨c, hc, hce⟩ := hCF hnt _ (by omega) hf
        have hm : (ws.word c.2.1).length < (ws.word (ra w)).length := by
          obtain ⟨hk1, h1', h2', h3', h4'⟩ := hW.2 c hc
          obtain ⟨y, -, hy⟩ := cut_words ws P hws hW.1 hk1 h1' h2' h3' h4'
          have := congrArg List.length hy
          simp only [List.length_append, List.length_singleton] at this
          omega
        exact hncut c hc (by omega)
      have L1 := cutCap_link_cap X ws letterCup carries tabOrig tabSteps free (readLetterAt NT ws) (ra w) hA
        ((cutsAt w).map Prod.snd) vb tb hts ((ws.word (ra w)).length - 1 - (letPos ws ra segs (w, i) + k))
        (by omega) (fun t _ => by omega)
      have L2 := cutCap_link_diag X ws letterCup carries tabOrig tabSteps free (readLetterAt NT ws) (ra w) hA
        ((cutsAt w).map Prod.snd) vb tb ((ws.word (ra w)).length - 1 - (letPos ws ra segs (w, i) + k)) (by omega)
        hfree
      have L3 := cutCap_link_cap X ws letterCup carries tabOrig tabSteps free (readLetterAt NT ws) (ra w) hA
        ((cutsAt w).map Prod.snd) vb tb hts ((ws.word (ra w)).length + (letPos ws ra segs (w, i) + k)) (by omega)
        (fun t ht => by
          obtain ⟨c, hc, rfl⟩ := List.mem_map.mp ht
          have := hncut c hc
          omega)
      rw [show (ws.word (ra w)).length + (ws.word (ra w)).length - 1 -
          ((ws.word (ra w)).length - 1 - (letPos ws ra segs (w, i) + k)) =
          (ws.word (ra w)).length + (letPos ws ra segs (w, i) + k) by omega] at L2
      have e1 : Φ (.inp ((ws.word (ra w)).length - 1 - (letPos ws ra segs (w, i) + k))) ≠ .occOut := by
        cases b
        · simpa [endOrig] using h2
        · simpa [endOrig] using h1
      have e3 : Φ (.inp ((ws.word (ra w)).length + (letPos ws ra segs (w, i) + k))) ≠ .occOut := by
        cases b
        · simpa [endOrig] using h1
        · simpa [endOrig] using h2
      have hT : ∀ j, Φ (.turn j) ≠ .occOut := fun j => by rw [hΦ.turn]; simp
      have c1 := hL.rel L1 (hT _) e1
      have c2 := hL.rel L2 (hT _) (hT _)
      have c3 := hL.rel L3 (hT _) e3
      have hchain := Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ c1) (Relation.EqvGen.trans _ _ _ c2 c3)
      cases b
      · simp only [endOrig, Bool.false_eq_true, ↓reduceIte, Bool.not_false]
        exact .symm _ _ hchain
      · simp only [endOrig, ↓reduceIte, Bool.not_true, Bool.false_eq_true]
        exact hchain
  | .comp f g, vb, tb, Φ, L, hnd, hlen, hW, hΦ, hL, hCF, x, hx, hcap, b, k, hk, h1, h2 => by
      have hor := (Bool.or_eq_false_iff.mp (occRead_recipeC NT ws ra cutsAt carries f g)).1
      simp only [Expr.positions, Expr.addresses, List.flatMap_append, List.mem_append] at hx
      rcases hx with hx | hx
      · have hxf : x.1 ∈ f.addresses := Expr.addr_of_mem_positions ws0 hx
        simp only [endOrig, hxf, ↓reduceIte] at h1 h2 ⊢
        exact endOrig_letter f vb tb Φ L (List.nodup_append.mp hnd).1
          (fun c hc => hlen c (List.mem_append_left _ hc)) hW.1 hΦ (hL.comp_left hor) hCF.1 x hx
          (fun h => hcap (List.mem_append_left _ h)) b k hk h1 h2
      · have hxf : x.1 ∉ f.addresses := fun h =>
          List.disjoint_of_nodup_append hnd h (Expr.addr_of_mem_positions ws0 hx)
        simp only [endOrig, hxf, ↓reduceIte] at h1 h2 ⊢
        exact endOrig_letter g (vb + nVars (recipeC NT ws ra cutsAt f))
          (tb + nTurns X ws letterCup (recipeC NT ws ra cutsAt f))
          (Φ ∘ PosSrc.through (outOrigins X ws letterCup tabOrig (recipeC NT ws ra cutsAt f) vb tb)) L
          (List.nodup_append.mp hnd).2.1
          (fun c hc => hlen c (List.mem_append_right _ hc)) hW.2.1 (hΦ.through _) (hL.comp_right hΦ hor) hCF.2 x hx
          (fun h => hcap (List.mem_append_right _ h)) b k hk h1 h2
  | .tensor f g, vb, tb, Φ, L, hnd, hlen, hW, hΦ, hL, hCF, x, hx, hcap, b, k, hk, h1, h2 => by
      simp only [Expr.positions, Expr.addresses, List.flatMap_append, List.mem_append] at hx
      rcases hx with hx | hx
      · have hxf : x.1 ∈ f.addresses := Expr.addr_of_mem_positions ws0 hx
        simp only [endOrig, hxf, ↓reduceIte] at h1 h2 ⊢
        exact endOrig_letter f vb tb Φ L (List.nodup_append.mp hnd).1
          (fun c hc => hlen c (List.mem_append_left _ hc)) hW.1 hΦ hL.tensor_left hCF.1 x hx
          (fun h => hcap (List.mem_append_left _ h)) b k hk h1 h2
      · have hxf : x.1 ∉ f.addresses := fun h =>
          List.disjoint_of_nodup_append hnd h (Expr.addr_of_mem_positions ws0 hx)
        simp only [endOrig, hxf, ↓reduceIte] at h1 h2 ⊢
        exact endOrig_letter g (vb + nVars (recipeC NT ws ra cutsAt f))
          (tb + nTurns X ws letterCup (recipeC NT ws ra cutsAt f))
          (Φ ∘ PosSrc.shiftInp (inLen ws (recipeC NT ws ra cutsAt f))) L (List.nodup_append.mp hnd).2.1
          (fun c hc => hlen c (List.mem_append_right _ hc)) hW.2 (hΦ.shiftInp _) hL.tensor_right hCF.2 x hx
          (fun h => hcap (List.mem_append_right _ h)) b k hk h1 h2

end Letters

/-! ## The ends of a cut strand -/

section Strands

variable (NT : NodeTables R.signature) (ws : WordProgram) (ra : ℕ → ℕ) (cutsAt : ℕ → List (ℕ × ℕ × ℕ × ℕ))
  (segs : ℕ → List (ℕ × Bool × Bool × ℕ)) (X : CompressedExpansion R.signature)
  (letterCup : ∀ a : Letter, OExpr R.signature [] [X.letterOf a, X.letterOf (dualLetter a)])
  (carries : Fin R.signature.coupons → Bool)
  (tabOrig : ℕ → ℕ × Bool → ℕ × Bool → List PosSrc)
  (tabSteps : ℕ → ℕ × Bool → ℕ × Bool → List (PosSrc × PosSrc)) (free : List ℕ)
  (ws0 : WordProgram) (P : DecoProgram) (listOne : ℕ → Bool) (tsrc : ℕ → ℕ → ℕ → ℕ → Option ℕ)

variable (hws : ∀ a, (P.word a).map Prod.fst = ws.word a)

/-- **A path of links between two origins through turn slots and text variables** of `c` at the offsets `vb`, `tb`:
every link of the path joins turn slots, text variables or the two origins. -/
def EndPath (c : CExpr R.signature) (vb tb : ℕ) (a b : PosSrc) : Prop :=
  Relation.EqvGen (fun p q => (p, q) ∈ strandStepsF X ws letterCup carries tabOrig tabSteps free c vb tb ∧
    (p.IsTV ∨ p = a ∨ p = b) ∧ (q.IsTV ∨ q = a ∨ q = b)) a b

/-- **A path through turn slots and text variables lifts along a context** that keeps its two ends off the outputs
of the occurrences. -/
theorem EndPath.lift {Φ : PosSrc → PosSrc} (hΦ : PosCtx Φ) {c : CExpr R.signature} {vb tb : ℕ}
    {L : List (PosSrc × PosSrc)} (hL : LinksLift X ws letterCup carries tabOrig tabSteps free Φ c vb tb L)
    {a b : PosSrc} (ha : Φ a ≠ .occOut) (hb : Φ b ≠ .occOut)
    (h : EndPath ws X letterCup carries tabOrig tabSteps free c vb tb a b) :
    Relation.EqvGen (fun p q => (p, q) ∈ L) (Φ a) (Φ b) := by
  have key : ∀ p : PosSrc, (p.IsTV ∨ p = a ∨ p = b) → Φ p ≠ .occOut := by
    rintro p (hp | rfl | rfl)
    · cases p with
      | turn i => rw [hΦ.turn]; simp
      | var i => rw [hΦ.var]; simp
      | inp _ => exact hp.elim
      | occOut => exact hp.elim
    · exact ha
    · exact hb
  exact hL.eqvGen (fun p q hpq => ⟨hpq.1, key p hpq.2.1, key q hpq.2.2⟩) h

/-- **A coupon realizes its joins of the letters of `S`** (for Lemma 14.24): the two ends of every join of a
letter of `S` inside the coupon have origins joined in its compiled expression through turn slots and text variables,
at offsets counted backwards across a bend. -/
def TableJoinAt (S : ℕ × ℕ → Prop) (c : ℕ × ℕ × ℕ) : Prop :=
  ∀ (vb tb : ℕ) (e e' : (ℕ × ℕ) × Bool),
    Expr.joinPartner ws0 listOne tsrc (.coupon c.1 c.2.1 c.2.2) e = some e' → S e.1 →
    letLen ws ra segs e'.1 = letLen ws ra segs e.1 ∧ ∀ k < letLen ws ra segs e.1,
      EndPath ws X letterCup carries tabOrig tabSteps free (couponExpr NT ws c.1 (ra c.2.1) (ra c.2.2)) vb tb
        (endOrig NT ws ra cutsAt segs X letterCup tabOrig (.coupon c.1 c.2.1 c.2.2) vb tb e k)
        (endOrig NT ws ra cutsAt segs X letterCup tabOrig (.coupon c.1 c.2.1 c.2.2) vb tb e'
          (flipOff (e.2 == e'.2) (letLen ws ra segs e.1) k))

/-- **The tables of a recipe realize their joins of the letters of `S`**, at every coupon of the recipe. -/
def TablesJoin (S : ℕ × ℕ → Prop) (r : Recipe) : Prop :=
  ∀ c ∈ recipeTriples r, TableJoinAt NT ws ra cutsAt segs X letterCup carries tabOrig tabSteps free ws0 listOne tsrc S c

include hws in
/-- **Partners through a join have origins joined by links** (Section 14), lifted along a context: one origin across
the middle word of a composite, and the realization of the join inside a table, at offsets counted backwards across a
dualized join. -/
theorem endOrig_joinStep (S : ℕ × ℕ → Prop) :
    ∀ (r : Recipe) (vb tb : ℕ) (Φ : PosSrc → PosSrc) (L : List (PosSrc × PosSrc)), r.addresses.Nodup →
      (∀ a ∈ r.addresses, (segs (ra a)).length = (ws0.word a).length) → WordsOK NT ws ra cutsAt segs P X carries r →
      (∀ c ∈ recipeTriples r, ∀ vb tb, (outOrigins X ws letterCup tabOrig
        (couponExpr NT ws c.1 (ra c.2.1) (ra c.2.2)) vb tb).length = (ws.word (ra c.2.2)).length) →
      PosCtx Φ → LinksLift X ws letterCup carries tabOrig tabSteps free Φ (recipeC NT ws ra cutsAt r) vb tb L →
      TablesJoin NT ws ra cutsAt segs X letterCup carries tabOrig tabSteps free ws0 listOne tsrc S r →
      ∀ e e' : (ℕ × ℕ) × Bool, Expr.joinPartner ws0 listOne tsrc r e = some e' → S e.1 →
        letLen ws ra segs e'.1 = letLen ws ra segs e.1 ∧ ∀ k < letLen ws ra segs e.1,
          Φ (endOrig NT ws ra cutsAt segs X letterCup tabOrig r vb tb e k) ≠ .occOut →
          Φ (endOrig NT ws ra cutsAt segs X letterCup tabOrig r vb tb e'
            (flipOff (e.2 == e'.2) (letLen ws ra segs e.1) k)) ≠ .occOut →
          Relation.EqvGen (fun p q => (p, q) ∈ L) (Φ (endOrig NT ws ra cutsAt segs X letterCup tabOrig r vb tb e k))
            (Φ (endOrig NT ws ra cutsAt segs X letterCup tabOrig r vb tb e'
              (flipOff (e.2 == e'.2) (letLen ws ra segs e.1) k)))
  | .coupon l s t, vb, tb, Φ, L, _, _, _, _, hΦ, hL, hT, e, e', h, hS => by
      obtain ⟨hl, hk⟩ := hT (l, s, t) (by simp [recipeTriples]) vb tb e e' h hS
      exact ⟨hl, fun k hk' h1 h2 =>
        EndPath.lift ws X letterCup carries tabOrig tabSteps free hΦ hL h1 h2 (hk k hk')⟩
  | .identity _, _, _, _, _, _, _, _, _, _, _, _, _, _, h, _ => by simp [Expr.joinPartner] at h
  | .cup _, _, _, _, _, _, _, _, _, _, _, _, _, _, h, _ => by simp [Expr.joinPartner] at h
  | .cap _, _, _, _, _, _, _, _, _, _, _, _, _, _, h, _ => by simp [Expr.joinPartner] at h
  | .comp f g, vb, tb, Φ, L, hnd, hlen, hW, hcl, hΦ, hL, hT, e, e', h, hS => by
      have hor := (Bool.or_eq_false_iff.mp (occRead_recipeC NT ws ra cutsAt carries f g)).1
      have hTf : TablesJoin NT ws ra cutsAt segs X letterCup carries tabOrig tabSteps free ws0 listOne tsrc S f :=
        fun c hc => hT c (List.mem_append_left _ hc)
      have hTg : TablesJoin NT ws ra cutsAt segs X letterCup carries tabOrig tabSteps free ws0 listOne tsrc S g :=
        fun c hc => hT c (List.mem_append_right _ hc)
      have addr_g : ∀ {z : (ℕ × ℕ) × Bool}, z.1 ∈ Expr.positions ws0 g → z.1.1 ∉ f.addresses := fun hz hzf =>
        List.disjoint_of_nodup_append hnd hzf (Expr.addr_of_mem_positions ws0 hz)
      rw [Expr.joinPartner_comp] at h
      cases hf : Expr.joinPartner ws0 listOne tsrc f e with
      | some e₁ =>
          rw [hf, Option.orElse_some, Option.some.injEq] at h
          subst h
          obtain ⟨hm, hm'⟩ := Expr.joinPartner_mem ws0 listOne tsrc f hf
          obtain ⟨h1, h2⟩ := endOrig_joinStep S f vb tb Φ L (List.nodup_append.mp hnd).1
            (fun c hc => hlen c (List.mem_append_left _ hc)) hW.1 (fun c hc => hcl c (List.mem_append_left _ hc)) hΦ
            (hL.comp_left hor) hTf e e₁ hf hS
          refine ⟨h1, fun k hk => ?_⟩
          simp only [endOrig, Expr.addr_of_mem_positions ws0 hm, Expr.addr_of_mem_positions ws0 hm', ↓reduceIte]
          exact h2 k hk
      | none =>
          rw [hf, Option.orElse_none] at h
          cases hg : Expr.joinPartner ws0 listOne tsrc g e with
          | some e₂ =>
              rw [hg, Option.orElse_some, Option.some.injEq] at h
              subst h
              obtain ⟨hm, hm'⟩ := Expr.joinPartner_mem ws0 listOne tsrc g hg
              obtain ⟨h1, h2⟩ := endOrig_joinStep S g (vb + nVars (recipeC NT ws ra cutsAt f))
                (tb + nTurns X ws letterCup (recipeC NT ws ra cutsAt f))
                (Φ ∘ PosSrc.through (outOrigins X ws letterCup tabOrig (recipeC NT ws ra cutsAt f) vb tb)) L
                (List.nodup_append.mp hnd).2.1 (fun c hc => hlen c (List.mem_append_right _ hc)) hW.2.1
                (fun c hc => hcl c (List.mem_append_right _ hc)) (hΦ.through _) (hL.comp_right hΦ hor) hTg e e₂ hg hS
              refine ⟨h1, fun k hk => ?_⟩
              simp only [endOrig, addr_g hm, addr_g hm', ↓reduceIte]
              exact h2 k hk
          | none =>
              rw [hg, Option.orElse_none] at h
              obtain ⟨hl, hk⟩ := endOrig_middlePartner NT ws ra cutsAt segs X letterCup tabOrig ws0 P carries hws hnd
                hlen hW hcl h vb tb
              exact ⟨hl, fun k hk' _ _ => by rw [hk k hk']; exact .refl _⟩
  | .tensor f g, vb, tb, Φ, L, hnd, hlen, hW, hcl, hΦ, hL, hT, e, e', h, hS => by
      have hTf : TablesJoin NT ws ra cutsAt segs X letterCup carries tabOrig tabSteps free ws0 listOne tsrc S f :=
        fun c hc => hT c (List.mem_append_left _ hc)
      have hTg : TablesJoin NT ws ra cutsAt segs X letterCup carries tabOrig tabSteps free ws0 listOne tsrc S g :=
        fun c hc => hT c (List.mem_append_right _ hc)
      have addr_g : ∀ {z : (ℕ × ℕ) × Bool}, z.1 ∈ Expr.positions ws0 g → z.1.1 ∉ f.addresses := fun hz hzf =>
        List.disjoint_of_nodup_append hnd hzf (Expr.addr_of_mem_positions ws0 hz)
      rw [Expr.joinPartner_tensor] at h
      cases hf : Expr.joinPartner ws0 listOne tsrc f e with
      | some e₁ =>
          rw [hf, Option.orElse_some, Option.some.injEq] at h
          subst h
          obtain ⟨hm, hm'⟩ := Expr.joinPartner_mem ws0 listOne tsrc f hf
          obtain ⟨h1, h2⟩ := endOrig_joinStep S f vb tb Φ L (List.nodup_append.mp hnd).1
            (fun c hc => hlen c (List.mem_append_left _ hc)) hW.1 (fun c hc => hcl c (List.mem_append_left _ hc)) hΦ
            hL.tensor_left hTf e e₁ hf hS
          refine ⟨h1, fun k hk => ?_⟩
          simp only [endOrig, Expr.addr_of_mem_positions ws0 hm, Expr.addr_of_mem_positions ws0 hm', ↓reduceIte]
          exact h2 k hk
      | none =>
          rw [hf, Option.orElse_none] at h
          obtain ⟨hm, hm'⟩ := Expr.joinPartner_mem ws0 listOne tsrc g h
          obtain ⟨h1, h2⟩ := endOrig_joinStep S g (vb + nVars (recipeC NT ws ra cutsAt f))
            (tb + nTurns X ws letterCup (recipeC NT ws ra cutsAt f))
            (Φ ∘ PosSrc.shiftInp (inLen ws (recipeC NT ws ra cutsAt f))) L (List.nodup_append.mp hnd).2.1
            (fun c hc => hlen c (List.mem_append_right _ hc)) hW.2 (fun c hc => hcl c (List.mem_append_right _ hc))
            (hΦ.shiftInp _) hL.tensor_right hTg e e' h hS
          refine ⟨h1, fun k hk => ?_⟩
          simp only [endOrig, addr_g hm, addr_g hm', ↓reduceIte]
          exact h2 k hk

/-- **Two ends with origins joined at every offset** by the links `L` of the compiled expression of a recipe at the
offsets `0`, the offsets counted backwards when `φ`. -/
def EndsJoined (r : Recipe) (L : List (PosSrc × PosSrc)) (e e' : (ℕ × ℕ) × Bool) : Prop :=
  ∃ φ, letLen ws ra segs e'.1 = letLen ws ra segs e.1 ∧ ∀ k < letLen ws ra segs e.1,
    Relation.EqvGen (fun p q => (p, q) ∈ L) (endOrig NT ws ra cutsAt segs X letterCup tabOrig r 0 0 e k)
      (endOrig NT ws ra cutsAt segs X letterCup tabOrig r 0 0 e' (flipOff φ (letLen ws ra segs e.1) k))

variable {NT ws ra cutsAt segs X letterCup tabOrig}

/-- Every end is joined to itself. -/
theorem EndsJoined.refl {r : Recipe} {L : List (PosSrc × PosSrc)} (e : (ℕ × ℕ) × Bool) :
    EndsJoined NT ws ra cutsAt segs X letterCup tabOrig r L e e :=
  ⟨false, rfl, fun _ _ => .refl _⟩

/-- Joining of ends is symmetric. -/
theorem EndsJoined.symm {r : Recipe} {L : List (PosSrc × PosSrc)} {e e' : (ℕ × ℕ) × Bool}
    (h : EndsJoined NT ws ra cutsAt segs X letterCup tabOrig r L e e') :
    EndsJoined NT ws ra cutsAt segs X letterCup tabOrig r L e' e := by
  obtain ⟨φ, hl, hk⟩ := h
  refine ⟨φ, hl.symm, fun k hk' => ?_⟩
  rw [hl] at hk'
  have := hk _ (flipOff_lt (φ := φ) hk')
  rw [flipOff_flipOff hk', show (φ != φ) = false by cases φ <;> rfl, flipOff_false] at this
  rw [hl]
  exact .symm _ _ this

/-- Joining of ends is transitive. -/
theorem EndsJoined.trans {r : Recipe} {L : List (PosSrc × PosSrc)} {e e' e'' : (ℕ × ℕ) × Bool}
    (h : EndsJoined NT ws ra cutsAt segs X letterCup tabOrig r L e e')
    (h' : EndsJoined NT ws ra cutsAt segs X letterCup tabOrig r L e' e'') :
    EndsJoined NT ws ra cutsAt segs X letterCup tabOrig r L e e'' := by
  obtain ⟨φ, hl, hk⟩ := h
  obtain ⟨ψ, hl', hk'⟩ := h'
  refine ⟨ψ != φ, hl'.trans hl, fun k hkl => ?_⟩
  have h2 := hk' _ (by rw [hl]; exact flipOff_lt (φ := φ) hkl)
  rw [hl, flipOff_flipOff hkl] at h2
  exact .trans _ _ _ (hk k hkl) h2

variable (NT ws ra cutsAt segs X letterCup tabOrig)

include hws in
/-- **The ends of a cut strand of letters have origins joined by the links off the pairs** (for Lemma 14.24), at
every offset, counted backwards along the dualized joins: when the strand meets the letters of a set `S` closed under
the strands, whose joins inside the tables the tables realize, whose output letters at the coupons have turn slots, text
variables or the input letters they continue as origins, and whose cap letters off the cuts are off the cuts of their
caps, which read two slots per letter, the pairs `free` at the caps being the slots of their cuts. -/
theorem endOrig_cutLinked (Cut : ℕ × ℕ → Prop) (S : ℕ × ℕ → Prop) {r : Recipe} (hnd : r.addresses.Nodup)
    (hlen : ∀ a ∈ r.addresses, (segs (ra a)).length = (ws0.word a).length)
    (hW : WordsOK NT ws ra cutsAt segs P X carries r)
    (hcl : ∀ c ∈ recipeTriples r, ∀ vb tb, (outOrigins X ws letterCup tabOrig
      (couponExpr NT ws c.1 (ra c.2.1) (ra c.2.2)) vb tb).length = (ws.word (ra c.2.2)).length)
    (hS : ∀ x y, S x → Expr.Linked ws0 listOne tsrc r x y → S y)
    (hocc : ∀ c ∈ recipeTriples r, ∀ x : ℕ × ℕ, x.1 = c.2.2 → S x → ∀ k < letLen ws ra segs x, ∀ vb tb,
      CouponOutOK NT ws ra segs X letterCup tabOrig ws0 listOne tsrc c x k vb tb)
    (hT : TablesJoin NT ws ra cutsAt segs X letterCup carries tabOrig tabSteps free ws0 listOne tsrc S r)
    (hcap : ∀ x, S x → x.1 ∈ Expr.capAddrs r → ¬ Cut x → x.2 ∉ (cutsAt x.1).map Prod.fst ∧
      nTurns X ws letterCup (.cap (ra x.1, false)) = (ws.word (ra x.1)).length + (ws.word (ra x.1)).length)
    (hfree : CapsFree NT ws ra cutsAt X letterCup free r 0)
    {e₀ e : (ℕ × ℕ) × Bool} (h₀ : e₀.1 ∈ Expr.positions ws0 r) (hS₀ : S e₀.1)
    (h : Expr.CutLinked ws0 listOne tsrc Cut r e₀ e) :
    EndsJoined NT ws ra cutsAt segs X letterCup tabOrig r
      (strandStepsF X ws letterCup carries tabOrig tabSteps free (recipeC NT ws ra cutsAt r) 0 0) e₀ e := by
  have good : ∀ a, Expr.CutLinked ws0 listOne tsrc Cut r e₀ a → a.1 ∈ Expr.positions ws0 r ∧ S a.1 := fun a ha =>
    have hl := Expr.linked_of_cutLinked ha
    ⟨Expr.positions_of_linked ws0 listOne tsrc hl h₀, hS _ _ hS₀ hl⟩
  have hne : ∀ a, Expr.CutLinked ws0 listOne tsrc Cut r e₀ a → ∀ k < letLen ws ra segs a.1,
      endOrig NT ws ra cutsAt segs X letterCup tabOrig r 0 0 a k ≠ .occOut := fun a ha k hk =>
    endOrig_ne_occOut NT ws ra cutsAt segs X letterCup tabOrig ws0 P carries listOne tsrc hws S r hnd hlen hW hcl hS
      hocc 0 0 a k (good a ha).1 (good a ha).2 hk
  have step : ∀ a b, Expr.CutLinked ws0 listOne tsrc Cut r e₀ a →
      (∃ u, Expr.cutPartner ws0 listOne tsrc Cut r u a = some b) →
      EndsJoined NT ws ra cutsAt segs X letterCup tabOrig r
        (strandStepsF X ws letterCup carries tabOrig tabSteps free (recipeC NT ws ra cutsAt r) 0 0) a b := by
    rintro a b ha ⟨u, hu⟩
    have hb : Expr.CutLinked ws0 listOne tsrc Cut r e₀ b := .trans _ _ _ ha (.rel _ _ ⟨u, hu⟩)
    cases u
    · simp only [Expr.cutPartner, Bool.false_eq_true, ↓reduceIte] at hu
      obtain ⟨hl, hk⟩ := endOrig_joinStep NT ws ra cutsAt segs X letterCup carries tabOrig tabSteps free ws0 P listOne
        tsrc hws S r 0 0 id (strandStepsF X ws letterCup carries tabOrig tabSteps free (recipeC NT ws ra cutsAt r) 0 0)
        hnd hlen hW hcl posCtx_id (linksLift_self X ws letterCup carries tabOrig tabSteps free _ 0 0) hT a b hu
        (good a ha).2
      exact ⟨a.2 == b.2, hl, fun k hk' => hk k hk' (hne a ha k hk')
        (hne b hb _ (by rw [hl]; exact flipOff_lt hk'))⟩
    · simp only [Expr.cutPartner, ↓reduceIte] at hu
      split_ifs at hu with hc
      simp only [Option.some.injEq] at hu
      subst hu
      refine ⟨false, rfl, fun k hk => ?_⟩
      exact endOrig_letter NT ws ra cutsAt segs X letterCup carries tabOrig tabSteps free ws0 P hws r 0 0 id
        (strandStepsF X ws letterCup carries tabOrig tabSteps free (recipeC NT ws ra cutsAt r) 0 0) hnd hlen hW
        posCtx_id (linksLift_self X ws letterCup carries tabOrig tabSteps free _ 0 0) hfree a.1 (good a ha).1
        (fun hx => hcap a.1 (good a ha).2 hx hc) a.2 k hk (hne a ha k hk) (hne _ hb k hk)
  suffices H : ∀ a b, Relation.EqvGen (fun x y => ∃ u, Expr.cutPartner ws0 listOne tsrc Cut r u x = some y) a b →
      Expr.CutLinked ws0 listOne tsrc Cut r e₀ a →
      EndsJoined NT ws ra cutsAt segs X letterCup tabOrig r
        (strandStepsF X ws letterCup carries tabOrig tabSteps free (recipeC NT ws ra cutsAt r) 0 0) a b from
    H e₀ e h (.refl _)
  intro a b hab
  induction hab with
  | rel a b hab => exact fun ha => step a b ha hab
  | refl a => exact fun _ => EndsJoined.refl a
  | symm a b hba ih => exact fun ha => (ih (.trans _ _ _ ha (.symm _ _ hba))).symm
  | trans a b c hab _ ih₁ ih₂ => exact fun ha => (ih₁ ha).trans (ih₂ (.trans _ _ _ ha hab))

/-- **Paths of links at the offsets `0` are paths of the strand graph.** -/
theorem eqvGen_strandLinkF_inl (c : CExpr R.signature) {a b : PosSrc}
    (h : Relation.EqvGen (fun p q => (p, q) ∈ strandStepsF X ws letterCup carries tabOrig tabSteps free c 0 0) a b) :
    Relation.EqvGen (StrandLinkF X ws letterCup carries tabOrig tabSteps free c) (.inl a) (.inl b) := by
  induction h with
  | rel x y hxy => exact .rel _ _ hxy
  | refl => exact .refl _
  | symm _ _ _ ih => exact .symm _ _ ih
  | trans _ _ _ _ _ ih₁ ih₂ => exact .trans _ _ _ ih₁ ih₂

end Strands

end SymPlGH.Record.Direct
