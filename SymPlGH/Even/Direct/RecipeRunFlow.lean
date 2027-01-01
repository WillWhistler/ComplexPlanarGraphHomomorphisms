module

public import SymPlGH.Even.Direct.Replay.ReplayTransportStart
public import SymPlGH.Even.Direct.Compile.CompileCircleReads
public import SymPlGH.Even.Direct.StrandCompatCuts
public import SymPlGH.Even.Direct.MemberReadingSegs
public import SymPlGH.Even.Direct.NodeReadsFlow

/-!
# The runs through an owner recipe

Lemmas 14.34 and 14.37. An owner recipe typed by segments is read from its empty source to its
ports. Every word between two stages
is a list of segments, and the carried positions on it are the decorated words of its segments, each under one member:
a group term in the variables of the node and the frames of its entering runs. The members are threaded through the
recipe as `flowC` threads the positions (`memOut`): unchanged through identities, multiplied on the left by the list
of the second arm at the input of the first arm of a tensor product, given at the read cups, the tables and the
outputs of the occurrences (the creators `cw`, keyed by word node, and `cv`, keyed by variable), and consumed by the
read caps and the inputs of the occurrences. A circle inside the owner is cut at its first read and read there: the
cap of each word is compiled with the read layers of its cuts (`cutsAt`, `cutCap`), and the reader of a cut reads the
member arriving on its letter, the start of the circle returning to it under the member arriving on the dual letter.
The oracle values of the word nodes (`passTurns`) and the carried positions of the reader layers of the occurrences, of
the readers of the fresh outputs of the tables and of the readers of the cuts (`passCarried`, `freshCarried`) are read
off along the way.

* `memOut`, `passTurns`, `passCarried`: the members, the oracle values and the carried positions;
* `WordsOK`: the recipe is typed by segments over labelled words, every coupon a table whose fresh outputs are read at
  their segments (`FreshAligned`) or an occurrence that carries no positions, a decoder with the last segment of its
  target the one letter of its leg, every cut at a segment of one letter; `AtomsOK`: the creators have one member per
  segment, the read caps read equal members on their two legs off the rails and off the cuts, and every table entry
  carries a word agreeing off the summed letters with the decorated words of its target (`TableFlow`);
* `passFit`: the oracle fits at every value of the leaves and frames, the caps of the rail words reading no slot and
  having no oracle value (`RecipeCapsRead`);
* `passFlow`: at every reading at which the carried positions hold, a recipe blind to the summed letters is compatible
  at every input agreeing off the summed letters with the decorated words of the source segments, and carries it to a
  word agreeing off the summed letters with the decorated words of the target segments under the members
  (`SelAgreeS`).

The recipe runs through a reading of the members (`MemberReading`; Lemmas 14.24 and 14.37): the expression is
over the signature of a datum `RT`, the segments, members and decorated words over the program of a datum `R₀`. Every
port is read from its lift (`lw`), the dual port from the lift after the letters of its word (`WordLifts`); a side of
the recipe is read port by port (`srcPorts`, `tgtPorts`, `MemberReading.sideDen`), the oracle value of a word node by
the reader of its key (`wk`: at a read cup or cap from the lift of its word, `KeyLiftsR`; at a table every letter at
its own lift), and a carried position holds the slot of its letter at the lift of the letter (`passCarriedRL`,
`passCutsL`), or at the lift `cl` gives it.

* `WordsOKR`, `AtomsOKR`, `TableFlowR`: the conditions through a reading; `KeyLiftsR`: the word nodes of the read cups
  and caps read from the lifts of their words; `JunctionsR`: at every composite the target of the first arm read as
  the source of the second; `TensorMovesR`: at the input of the first arm of every tensor product, the members
  multiplied by the list of the second arm read the input moved by that list;
* `passFitR`, `tableExpr_flowR`, `passFlowFR`, `passFlowR`, `passFlowFR_cl`: the fit and the flow through a reading;
  at one datum, with one lift (`decoMemberReading`), they give `passFit`, `tableExpr_flow`, `passFlowF` and `passFlow`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

local notation "Recipe" => SymPlGH.Record.Direct.Expr

variable {L : ExactFieldPresentation} {R : RecordDatum L}

/-! ## The top label from the occurrence variables -/

section Top

variable {d : ℕ} (code : R.Perms ↪ Fin d) (leaf fr : ℕ → R.Perms)

end Top

/-! ## The compiled caps with the readers of their cuts -/

section CutCaps

/-- **The read layer of a cut is a layer of readers of fresh pieces**: identities and one identity followed by a reader,
side by side. -/
theorem isFreshLayer_cutLayer (a : Fin R.letters) (A : ℕ) (t : ℕ × ℕ × ℕ) :
    IsFreshLayer (cutLayer (S := R.signature) a A t) :=
  .tensor (.id _) (.tensor (.id _) (.tensor (.read _ _) (.id _)))

/-- A cut layer has four words. -/
theorem wordCount_cutLayer {m : ℕ} {S : CouponSignature m} (a : Fin m) (A : ℕ) (t : ℕ × ℕ × ℕ) :
    wordCount (cutLayer (S := S) a A t) = 4 := rfl

/-- **A compiled cap has four word nodes per cut and its cap.** -/
theorem wordCount_cutCap {m : ℕ} {S : CouponSignature m} (letter : ℕ × Bool → Fin m) (A : ℕ) :
    ∀ ts : List (ℕ × ℕ × ℕ), wordCount (cutCap (S := S) letter A ts) = 4 * ts.length + 1
  | [] => rfl
  | t :: ts => by
      show wordCount (cutLayer (S := S) (letter (t.2.1, false)) A t) +
        wordCount (cutCap (S := S) letter A ts) = _
      rw [wordCount_cutLayer, wordCount_cutCap letter A ts, List.length_cons]
      ring

/-- **The variables of a compiled cap are the readers of its cuts**, in order. -/
theorem varKinds_cutCap {m : ℕ} {S : CouponSignature m} (letter : ℕ × Bool → Fin m) (A : ℕ) :
    ∀ ts : List (ℕ × ℕ × ℕ), CExpr.varKinds (cutCap (S := S) letter A ts) =
      ts.map fun t => some (letter (t.2.1, false))
  | [] => rfl
  | t :: ts => by
      show CExpr.varKinds (cutLayer (S := S) (letter (t.2.1, false)) A t) ++
        CExpr.varKinds (cutCap (S := S) letter A ts) = _
      rw [varKinds_cutCap letter A ts]
      simp [cutLayer, readPiece, CExpr.varKinds]

/-- A cut cap has one variable per cut. -/
theorem nVars_cutCap {m : ℕ} {S : CouponSignature m} (letter : ℕ × Bool → Fin m) (A : ℕ) (ts : List (ℕ × ℕ × ℕ)) :
    nVars (cutCap (S := S) letter A ts) = ts.length := by
  simp [nVars, varKinds_cutCap]

/-- **A compiled cap reads the input of its cap**, when the pieces of every cut make up the word of the cap. -/
theorem inLen_cutCap (ws : WordProgram) {m : ℕ} {S : CouponSignature m} (letter : ℕ × Bool → Fin m) (A : ℕ) :
    ∀ ts : List (ℕ × ℕ × ℕ), (∀ t ∈ ts, (ws.word t.1).length + (ws.word t.2.1).length + (ws.word t.2.2).length =
      (ws.word A).length) →
      inLen ws (cutCap (S := S) letter A ts) = (ws.word A).length + (ws.word A).length
  | [], _ => by simp [cutCap, inLen, portWordAt]
  | t :: _, h => by
      have := h t List.mem_cons_self
      simp only [cutCap, cutLayer, readPiece, inLen, portWordAt, ↓reduceIte, Bool.false_eq_true, length_dualWord]
      omega

variable (X : CompressedExpansion R.signature) (ws : WordProgram)
  (letterCup : ∀ a : Letter, OExpr R.signature [] [X.letterOf a, X.letterOf (dualLetter a)])

/-- **The turn slots of a compiled cap are those of its cap.** -/
theorem nTurns_cutCap (letter : ℕ × Bool → Fin R.letters) (A : ℕ) :
    ∀ ts : List (ℕ × ℕ × ℕ), nTurns X ws letterCup (cutCap (S := R.signature) letter A ts) =
      nTurns X ws letterCup (.cap (A, false))
  | [] => rfl
  | t :: ts => by
      have h0 := nTurns_freshLayer X ws letterCup (isFreshLayer_cutLayer (letter (t.2.1, false)) A t)
      have h1 := nTurns_cutCap letter A ts
      simp only [nTurns] at h0 h1 ⊢
      simp only [cutCap, wordCoords, List.length_append, List.length_map, h0, h1, Nat.zero_add]

variable {d : ℕ} (hr : ∀ a, R.readerCount a ≤ d) (P : DecoProgram) (D : DecoReading R)

end CutCaps

/-! ## The members, oracle values and carried positions of a recipe -/

section Pass

variable {m : ℕ} {S : CouponSignature m} (NT : NodeTables S) (ws : WordProgram) (ra : ℕ → ℕ)
  (cutsAt : ℕ → List (ℕ × ℕ × ℕ × ℕ)) (segs : ℕ → List (ℕ × Bool × Bool × ℕ)) (cw cv : ℕ → List AccTerm)

/-- **The letter read at a port** (for Theorem 29.2): the reader letter of the first letter of its
word, as the readers of the
fresh outputs of the tables read it. -/
def readLetterAt (q : ℕ × Bool) : Fin m := NT.readLetter ((portWordAt ws q).headD (0, false))

/-- **The expression of a recipe** (for Theorem 29.2): its translation, the cap of the word at `w`
compiled with the read
layers of the cuts `cutsAt w` (the cut index of a letter and the addresses of its prefix, letter and suffix): a circle
inside an owner is cut at its first read and read there. -/
abbrev recipeC (r : Recipe) : CExpr S :=
  translateRecipeCut ra (couponExpr NT ws) (fun w => cutCap (readLetterAt NT ws) (ra w) ((cutsAt w).map Prod.snd)) r

/-- **The input members of the first arm of a tensor product**: the members of its source segments, multiplied on
the left by the list of the second arm. -/
def armIn (f g : Recipe) (offV : ℕ) (ms : List AccTerm) : List AccTerm :=
  (ms.take (f.segSrc segs ra).length).map
    (AccTerm.mul (rootTerm (recipeC NT ws ra cutsAt g) (offV + nVars (recipeC NT ws ra cutsAt f))))

/-- **The members of the target segments of a recipe** from the members of its source segments, the creators read at
the word-node offset `offW` and the variable offset `offV`; the table of a coupon of list `1` sits after the word nodes
of the readers of its read inputs. -/
def memOut : Recipe → ℕ → ℕ → List AccTerm → List AccTerm
  | .coupon l s t, offW, offV, ms =>
      if NT.listOne l then cw (offW + inWords NT ws l (ra s) (ra t))
      else match NT.occOf l (ws.word (ra s)) (ws.word (ra t)) with
        | some _ => cv offV
        | none => ms
  | .identity _, _, _, ms => ms
  | .cup _, offW, _, _ => cw offW ++ (cw offW).reverse
  | .cap _, _, _, _ => []
  | .comp f g, offW, offV, ms =>
      memOut g (offW + wordCount (recipeC NT ws ra cutsAt f)) (offV + nVars (recipeC NT ws ra cutsAt f))
        (memOut f offW offV ms)
  | .tensor f g, offW, offV, ms =>
      memOut f offW offV (armIn NT ws ra cutsAt segs f g offV ms) ++
        memOut g (offW + wordCount (recipeC NT ws ra cutsAt f)) (offV + nVars (recipeC NT ws ra cutsAt f))
          (ms.drop (f.segSrc segs ra).length)

variable (tabV : ℕ → ℕ → ℕ → List AccTerm → List AccTerm → Option (DecoSel R AccTerm)) (rail : Letter → Bool)

/-- **The oracle values of the word nodes of a recipe**: the read cup of a word under the members of its creator, its
dual half under the same members reversed; the read cap under the members arriving on its two halves, after the read
layers of its cuts, and none at the genuine cap of a word of rail letters, which reads no slot (Lemmas 14.36 and 14.37);
the table entries by `tabV`, after the word nodes of the readers of the read inputs. -/
def passTurns : Recipe → ℕ → ℕ → List AccTerm → List (ℕ × DecoSel R AccTerm)
  | .coupon l s t, offW, _, ms =>
      if NT.listOne l then
        ((tabV l (ra s) (ra t) ms (cw (offW + inWords NT ws l (ra s) (ra t)))).map fun V =>
          (offW + inWords NT ws l (ra s) (ra t), V)).toList
      else []
  | .identity _, _, _, _ => []
  | .cup w, offW, _, _ => [(offW, segSel (segs (ra w) ++ dualSegs (segs (ra w))) (cw offW ++ (cw offW).reverse))]
  | .cap w, offW, _, ms => if railWord rail (portWordAt ws (ra w, false)) then [] else
      [(offW + 4 * (cutsAt w).length, segSel (dualSegs (segs (ra w)) ++ segs (ra w)) ms)]
  | .comp f g, offW, offV, ms =>
      passTurns f offW offV ms ++
        passTurns g (offW + wordCount (recipeC NT ws ra cutsAt f))
          (offV + nVars (recipeC NT ws ra cutsAt f))
          (memOut NT ws ra cutsAt segs cw cv f offW offV ms)
  | .tensor f g, offW, offV, ms =>
      passTurns f offW offV (armIn NT ws ra cutsAt segs f g offV ms) ++
        passTurns g (offW + wordCount (recipeC NT ws ra cutsAt f))
          (offV + nVars (recipeC NT ws ra cutsAt f))
          (ms.drop (f.segSrc segs ra).length)

variable (P : DecoProgram)

/-- **The carried positions of the reader layers of the occurrences of a recipe**: at an occurrence, the input layer
reads the arriving members on the source segments and the output layer the members of its creator on the target
segments, on the target segments but the leg at a decoder read beside the identity of its leg (Lemma 14.37); at a table
of list `1`, the readers of its read inputs read the arriving members on the read segments of its source (Lemma 14.34),
then the readers of its fresh outputs read the members of its creator on the fresh segments of its target; at a cap,
the reader of every cut reads the member arriving on its letter in the word half, and the start of the circle returns
to it under the member arriving on the dual letter (Section 12). -/
def passCarried : Recipe → ℕ → ℕ → List AccTerm → List (AccTerm × (ℕ × ℕ × Bool) × ℕ)
  | .coupon l s t, offW, offV, ms =>
      if NT.listOne l then inCarried NT ws P segs l (ra s) (ra t) offV ms ++
        freshCarried P (offV + inVars NT ws l (ra s) (ra t)) (segs (ra t)) (cw (offW + inWords NT ws l (ra s) (ra t)))
          (segFresh NT segs l (ra s) (ra t))
      else match NT.occOf l (ws.word (ra s)) (ws.word (ra t)) with
        | some k => carriedAt P offV (segs (ra s)) ms ++
            match decoderLeg NT ws l (ra t) k with
            | some _ => carriedAt P (offV + (S.input k).length + 1) (segs (ra t)).dropLast (cv offV)
            | none => carriedAt P (offV + (S.input k).length + 1) (segs (ra t)) (cv offV)
        | none => []
  | .identity _, _, _, _ => []
  | .cup _, _, _, _ => []
  | .cap w, _, offV, ms => (cutsAt w).zipIdx.flatMap fun ci =>
      [((ms.drop (segs (ra w)).length).getD ci.1.1 .one,
          (((segs (ra w)).getD ci.1.1 (0, false, false, 0)).1, 0, ((segs (ra w)).getD ci.1.1 (0, false, false, 0)).2.1),
          offV + ci.2),
        ((ms.take (segs (ra w)).length).getD ((segs (ra w)).length - 1 - ci.1.1) .one,
          (((segs (ra w)).getD ci.1.1 (0, false, false, 0)).1, 0,
            !((segs (ra w)).getD ci.1.1 (0, false, false, 0)).2.1),
          offV + ci.2)]
  | .comp f g, offW, offV, ms =>
      passCarried f offW offV ms ++
        passCarried g (offW + wordCount (recipeC NT ws ra cutsAt f))
          (offV + nVars (recipeC NT ws ra cutsAt f))
          (memOut NT ws ra cutsAt segs cw cv f offW offV ms)
  | .tensor f g, offW, offV, ms =>
      passCarried f offW offV (armIn NT ws ra cutsAt segs f g offV ms) ++
        passCarried g (offW + wordCount (recipeC NT ws ra cutsAt f))
          (offV + nVars (recipeC NT ws ra cutsAt f))
          (ms.drop (f.segSrc segs ra).length)

/-- **The carried positions of a recipe but the returns of its circles**: as `passCarried`, at a cap only the reader of
every cut. -/
def passCarriedR : Recipe → ℕ → ℕ → List AccTerm → List (AccTerm × (ℕ × ℕ × Bool) × ℕ)
  | .coupon l s t, offW, offV, ms => passCarried NT ws ra cutsAt segs cw cv P (.coupon l s t) offW offV ms
  | .identity _, _, _, _ => []
  | .cup _, _, _, _ => []
  | .cap w, _, offV, ms => (cutsAt w).zipIdx.map fun ci =>
      ((ms.drop (segs (ra w)).length).getD ci.1.1 .one,
        (((segs (ra w)).getD ci.1.1 (0, false, false, 0)).1, 0, ((segs (ra w)).getD ci.1.1 (0, false, false, 0)).2.1),
        offV + ci.2)
  | .comp f g, offW, offV, ms =>
      passCarriedR f offW offV ms ++
        passCarriedR g (offW + wordCount (recipeC NT ws ra cutsAt f))
          (offV + nVars (recipeC NT ws ra cutsAt f))
          (memOut NT ws ra cutsAt segs cw cv f offW offV ms)
  | .tensor f g, offW, offV, ms =>
      passCarriedR f offW offV (armIn NT ws ra cutsAt segs f g offV ms) ++
        passCarriedR g (offW + wordCount (recipeC NT ws ra cutsAt f))
          (offV + nVars (recipeC NT ws ra cutsAt f))
          (ms.drop (f.segSrc segs ra).length)

/-- **The carried positions but the returns are carried positions.** -/
theorem passCarriedR_sub : ∀ (r : Recipe) (offW offV : ℕ) (ms : List AccTerm),
    ∀ e ∈ passCarriedR NT ws ra cutsAt segs cw cv P r offW offV ms,
      e ∈ passCarried NT ws ra cutsAt segs cw cv P r offW offV ms
  | .coupon _ _ _, _, _, _, _, he => he
  | .identity _, _, _, _, _, he => he
  | .cup _, _, _, _, _, he => he
  | .cap w, _, offV, ms, e, he => by
      simp only [passCarriedR, List.mem_map] at he
      obtain ⟨ci, hci, rfl⟩ := he
      simp only [passCarried, List.mem_flatMap]
      exact ⟨ci, hci, List.mem_cons_self⟩
  | .comp f g, offW, offV, ms, e, he => by
      simp only [passCarriedR, List.mem_append] at he
      simp only [passCarried, List.mem_append]
      rcases he with he | he
      · exact Or.inl (passCarriedR_sub f _ _ _ e he)
      · exact Or.inr (passCarriedR_sub g _ _ _ e he)
  | .tensor f g, offW, offV, ms, e, he => by
      simp only [passCarriedR, List.mem_append] at he
      simp only [passCarried, List.mem_append]
      rcases he with he | he
      · exact Or.inl (passCarriedR_sub f _ _ _ e he)
      · exact Or.inr (passCarriedR_sub g _ _ _ e he)

variable (X : CompressedExpansion S) (carries : Fin S.coupons → Bool)

/-- **A recipe typed by segments over labelled words** (for Lemma 14.24): every word of an atom is the concatenation of
the decorated words of its segments, every coupon is a table whose fresh outputs are read at their segments
(`FreshAligned`, Lemma 14.34) or an occurrence that carries no positions between the letters of its words, the last
target segment of a decoder read at its output its leg of one letter (Lemma 14.37), every cut of a cap at a segment of
one letter between the segments before it and after it, and at every composite the target segments of the first arm are
the source segments of the second. -/
def WordsOK : Recipe → Prop
  | .coupon l s t => segDecoWord P (segs (ra s)) = P.word (ra s) ∧ segDecoWord P (segs (ra t)) = P.word (ra t) ∧
      (NT.listOne l = false → ∃ k, NT.occOf l (ws.word (ra s)) (ws.word (ra t)) = some k ∧
        S.input k = (ws.word (ra s)).map X.letterOf ∧
        S.output k = (ws.word (ra t)).map X.letterOf ∧ carries k = false ∧
        ∀ r, decoderLeg NT ws l (ra t) k = some r →
          ∃ sz sl, segs (ra t) = sz ++ [sl] ∧ (segDecoWord P [sl]).length = 1) ∧
      (NT.listOne l = true → FreshAligned NT ws P segs l (ra s) (ra t))
  | .identity w => segDecoWord P (segs (ra w)) = P.word (ra w)
  | .cup w => segDecoWord P (segs (ra w)) = P.word (ra w)
  | .cap w => segDecoWord P (segs (ra w)) = P.word (ra w) ∧ ∀ c ∈ cutsAt w, c.1 < (segs (ra w)).length ∧
      segDecoWord P ((segs (ra w)).take c.1) = P.word c.2.1 ∧
      segDecoWord P [(segs (ra w)).getD c.1 (0, false, false, 0)] = P.word c.2.2.1 ∧
      segDecoWord P ((segs (ra w)).drop (c.1 + 1)) = P.word c.2.2.2 ∧ (P.word c.2.2.1).length = 1
  | .comp f g => WordsOK f ∧ WordsOK g ∧ (f.segTgt segs ra).map segKey = (g.segSrc segs ra).map segKey
  | .tensor f g => WordsOK f ∧ WordsOK g

variable (TableOK : ℕ → ℕ → ℕ → List AccTerm → List AccTerm → Option (DecoSel R AccTerm) → Prop)

/-- **The conditions at the atoms of a recipe**: one member per segment at every creator, equal members (the dual
half reversed) on the two legs of every read cap at every segment off the rails and off the cuts, and the table rule at
every table. -/
def AtomsOK : Recipe → ℕ → ℕ → List AccTerm → Prop
  | .coupon l s t, offW, offV, ms =>
      if NT.listOne l then (cw (offW + inWords NT ws l (ra s) (ra t))).length = (segs (ra t)).length ∧
        TableOK l (ra s) (ra t) ms (cw (offW + inWords NT ws l (ra s) (ra t)))
          (tabV l (ra s) (ra t) ms (cw (offW + inWords NT ws l (ra s) (ra t))))
      else (cv offV).length = (segs (ra t)).length
  | .identity _, _, _, _ => True
  | .cup w, offW, _, _ => (cw offW).length = (segs (ra w)).length
  | .cap w, _, _, ms => ∀ leaf fr : ℕ → R.Perms, ∀ i < (segs (ra w)).length, i ∉ (cutsAt w).map Prod.fst →
      (∀ x ∈ portWordAt ws (((segs (ra w)).getD i (0, false, false, 0)).1,
        !((segs (ra w)).getD i (0, false, false, 0)).2.1), rail x = false) →
      (ms.getD ((segs (ra w)).length - 1 - i) .one).eval leaf fr =
        (ms.getD ((segs (ra w)).length + i) .one).eval leaf fr
  | .comp f g, offW, offV, ms =>
      AtomsOK f offW offV ms ∧
        AtomsOK g (offW + wordCount (recipeC NT ws ra cutsAt f))
          (offV + nVars (recipeC NT ws ra cutsAt f))
          (memOut NT ws ra cutsAt segs cw cv f offW offV ms)
  | .tensor f g, offW, offV, ms =>
      AtomsOK f offW offV (armIn NT ws ra cutsAt segs f g offV ms) ∧
        AtomsOK g (offW + wordCount (recipeC NT ws ra cutsAt f))
          (offV + nVars (recipeC NT ws ra cutsAt f))
          (ms.drop (f.segSrc segs ra).length)

/-! ### Lengths and keys -/

/-- The member outputs of a recipe with admissible words and atoms have one member per output
letter. -/
theorem length_memOut : ∀ (r : Recipe) (offW offV : ℕ) (ms : List AccTerm),
    WordsOK NT ws ra cutsAt segs P X carries r →
      AtomsOK NT ws ra cutsAt segs cw cv tabV rail TableOK r offW offV ms →
    ms.length = (r.segSrc segs ra).length →
    (memOut NT ws ra cutsAt segs cw cv r offW offV ms).length = (r.segTgt segs ra).length
  | .coupon l s t, offW, offV, ms, hW, hA, _ => by
      cases hL : NT.listOne l
      · obtain ⟨-, -, h, -⟩ := hW
        obtain ⟨k, hk, -⟩ := h hL
        simp only [AtomsOK, hL, Bool.false_eq_true, ite_false] at hA
        simp only [memOut, hL, hk, Bool.false_eq_true, ite_false, Expr.segTgt]
        exact hA
      · simp only [AtomsOK, hL, ite_true] at hA
        simp only [memOut, hL, ite_true, Expr.segTgt]
        exact hA.1
  | .identity _, _, _, _, _, _, hl => hl
  | .cup w, offW, _, _, _, hA, _ => by
      simp only [AtomsOK] at hA
      simp [memOut, Expr.segTgt, dualSegs, hA]
  | .cap _, _, _, _, _, _, _ => by simp [memOut, Expr.segTgt]
  | .comp f g, offW, offV, ms, hW, hA, hl => by
      obtain ⟨hWf, hWg, ht⟩ := hW
      simp only [memOut, Expr.segTgt]
      exact length_memOut g _ _ _ hWg hA.2 (by rw [length_memOut f offW offV ms hWf hA.1 hl, length_eq_of_key ht])
  | .tensor f g, offW, offV, ms, hW, hA, hl => by
      simp only [Expr.segSrc, List.length_append] at hl
      simp only [memOut, Expr.segTgt, List.length_append]
      rw [length_memOut f _ _ _ hW.1 hA.1 (by simp [armIn]; omega),
        length_memOut g _ _ _ hW.2 hA.2 (by simp; omega)]

/-- Every turn of a pass is keyed within the word range of the recipe. -/
theorem passTurns_keys : ∀ (r : Recipe) (offW offV : ℕ) (ms : List AccTerm),
    ∀ e ∈ passTurns NT ws ra cutsAt segs cw cv tabV rail r offW offV ms,
      offW ≤ e.1 ∧ e.1 < offW + wordCount (recipeC NT ws ra cutsAt r)
  | .coupon l s t, offW, offV, ms, e, he => by
      cases hL : NT.listOne l
      · simp [passTurns, hL] at he
      · simp only [passTurns, hL, ite_true] at he
        cases hv : tabV l (ra s) (ra t) ms (cw (offW + inWords NT ws l (ra s) (ra t))) <;> simp [hv] at he
        subst he
        have := one_le_wordCount_tableExpr (NT := NT) (ws := ws) (l := l) (s := ra s) (t := ra t)
        have hw := wordCount_couponExpr_listOne (ws := ws) (s := ra s) (t := ra t) hL
        simp only [recipeC, translateRecipeCut]
        omega
  | .identity _, _, _, _, e, he => by simp [passTurns] at he
  | .cup _, offW, _, _, e, he => by
      simp only [passTurns, List.mem_singleton] at he
      subst he
      simp [recipeC, translateRecipeCut, wordCount]
  | .cap w, offW, _, _, e, he => by
      simp only [passTurns] at he
      split_ifs at he
      · simp at he
      · simp only [List.mem_singleton] at he
        subst he
        simp only [recipeC, translateRecipeCut, wordCount_cutCap, List.length_map]
        omega
  | .comp f g, offW, offV, ms, e, he => by
      simp only [passTurns, List.mem_append] at he
      have wc : wordCount (recipeC NT ws ra cutsAt (.comp f g)) =
          wordCount (recipeC NT ws ra cutsAt f) + wordCount (recipeC NT ws ra cutsAt g) := rfl
      rw [wc]
      rcases he with he | he
      · have := passTurns_keys f offW offV ms e he; omega
      · have := passTurns_keys g _ _ _ e he; omega
  | .tensor f g, offW, offV, ms, e, he => by
      simp only [passTurns, List.mem_append] at he
      have wc : wordCount (recipeC NT ws ra cutsAt (.tensor f g)) =
          wordCount (recipeC NT ws ra cutsAt f) + wordCount (recipeC NT ws ra cutsAt g) := rfl
      rw [wc]
      rcases he with he | he
      · have := passTurns_keys f offW offV _ e he; omega
      · have := passTurns_keys g _ _ _ e he; omega

/-- **The word nodes of the read layers of a compiled cap carry no oracle value.** -/
theorem lookup_passTurns_cap_lt (w offW offV : ℕ) (ms : List AccTerm) {k : ℕ}
    (hk : k < offW + 4 * (cutsAt w).length) :
    (passTurns NT ws ra cutsAt segs cw cv tabV rail (.cap w) offW offV ms).lookup k = none := by
  simp only [passTurns]
  split_ifs
  · rfl
  · simp [List.lookup, show (k == offW + 4 * (cutsAt w).length) = false by simp; omega]

/-- **The oracle value of the cap of a compiled cap**: the read cap of its word under the members arriving on its two
halves, none at a word of rail letters. -/
theorem lookup_passTurns_cap (w offW offV : ℕ) (ms : List AccTerm) :
    (passTurns NT ws ra cutsAt segs cw cv tabV rail (.cap w) offW offV ms).lookup
        (offW + 4 * (cutsAt w).length) =
      if railWord rail (portWordAt ws (ra w, false)) then none
      else some (segSel (dualSegs (segs (ra w)) ++ segs (ra w)) ms) := by
  simp only [passTurns]
  split_ifs <;> simp [List.lookup]

/-- **The oracle at the read layers of a compiled cap**: no value at their word nodes. -/
theorem oracle_cutLayers (leaf fr : ℕ → R.Perms) (O : ℕ → DecoSel R R.Perms) (w offW offV : ℕ) (ms : List AccTerm)
    (hO : ∀ k, offW ≤ k → k < offW + wordCount (recipeC NT ws ra cutsAt (.cap w)) →
      O k = (((passTurns NT ws ra cutsAt segs cw cv tabV rail (.cap w) offW offV ms).lookup k).getD
        (.lit [])).map (AccTerm.eval leaf fr)) :
    ∀ k, offW ≤ k → k < offW + 4 * ((cutsAt w).map Prod.snd).length → O k = .lit [] := fun k h1 h2 => by
  rw [List.length_map] at h2
  rw [hO k h1 (by simp only [recipeC, translateRecipeCut, wordCount_cutCap, List.length_map]; omega),
    lookup_passTurns_cap_lt NT ws ra cutsAt segs cw cv tabV rail w offW offV ms h2]
  rfl

/-- **The oracle at the cap of a compiled cap**: the read cap of its word under the members arriving on its two halves,
no value at a word of rail letters. -/
theorem oracle_cutCap_key (leaf fr : ℕ → R.Perms) (O : ℕ → DecoSel R R.Perms) (w offW offV : ℕ) (ms : List AccTerm)
    (hO : ∀ k, offW ≤ k → k < offW + wordCount (recipeC NT ws ra cutsAt (.cap w)) →
      O k = (((passTurns NT ws ra cutsAt segs cw cv tabV rail (.cap w) offW offV ms).lookup k).getD
        (.lit [])).map (AccTerm.eval leaf fr)) :
    O (offW + 4 * ((cutsAt w).map Prod.snd).length) = ((if railWord rail (portWordAt ws (ra w, false)) then none
      else some (segSel (dualSegs (segs (ra w)) ++ segs (ra w)) ms)).getD (.lit [])).map
          (AccTerm.eval leaf fr) := by
  rw [hO (offW + 4 * ((cutsAt w).map Prod.snd).length) (by omega)
    (by simp only [recipeC, translateRecipeCut, wordCount_cutCap, List.length_map]; omega),
    List.length_map, lookup_passTurns_cap]

end Pass

/-! ## Lookups in appended lists -/

/-- Looking up a key absent from a table gives nothing. -/
theorem lookup_eq_none_of_ne {β : Type} : ∀ (l : List (ℕ × β)) (k : ℕ), (∀ e ∈ l, e.1 ≠ k) → l.lookup k = none
  | [], _, _ => rfl
  | (a, b) :: l, k, h => by
      have hne : a ≠ k := h (a, b) List.mem_cons_self
      have hb : (k == a) = false := by simpa using Ne.symm hne
      simp only [List.lookup, hb]
      exact lookup_eq_none_of_ne l k fun e he => h e (List.mem_cons_of_mem _ he)

/-- Looking up a key absent from the second table looks in the first. -/
theorem lookup_append_left_of {β : Type} : ∀ (l₁ l₂ : List (ℕ × β)) (k : ℕ), (∀ e ∈ l₂, e.1 ≠ k) →
    (l₁ ++ l₂).lookup k = l₁.lookup k
  | [], l₂, k, h => by simpa using lookup_eq_none_of_ne l₂ k h
  | (a, b) :: l₁, l₂, k, h => by
      simp only [List.cons_append, List.lookup]
      cases k == a
      · exact lookup_append_left_of l₁ l₂ k h
      · rfl

/-- Looking up a key absent from the first table looks in the second. -/
theorem lookup_append_right_of {β : Type} : ∀ (l₁ l₂ : List (ℕ × β)) (k : ℕ), (∀ e ∈ l₁, e.1 ≠ k) →
    (l₁ ++ l₂).lookup k = l₂.lookup k
  | [], _, _, _ => rfl
  | (a, b) :: l₁, l₂, k, h => by
      have hne : a ≠ k := h (a, b) List.mem_cons_self
      have hb : (k == a) = false := by simpa using Ne.symm hne
      simp only [List.cons_append, List.lookup, hb]
      exact lookup_append_right_of l₁ l₂ k fun e he => h e (List.mem_cons_of_mem _ he)

/-- A list zipped with a list reads only as many entries of the second as the first has. -/
theorem zipWith_take_length {α β γ : Type} (f : α → β → γ) : ∀ (l : List α) (m : List β),
    List.zipWith f l m = List.zipWith f l (m.take l.length)
  | [], _ => by simp
  | _ :: _, [] => by simp
  | _ :: l, _ :: m => by simp [zipWith_take_length f l m]

/-! ## The letters read by the readers of the fresh outputs -/

section Fresh

variable (X : CompressedExpansion R.signature) (ws : WordProgram) (carries : Fin R.signature.coupons → Bool)
  (isStrip : ℕ → Bool) (sm : Fin R.letters → Bool) (rl : Letter → Fin R.letters) (hrl : ∀ a, rl a = X.letterOf a)

end Fresh

/-! ## The flow through a recipe -/

section Flow

variable (NT : NodeTables R.signature) (ws : WordProgram) (ra : ℕ → ℕ) (cutsAt : ℕ → List (ℕ × ℕ × ℕ × ℕ))
  (segs : ℕ → List (ℕ × Bool × Bool × ℕ)) (cw cv : ℕ → List AccTerm)
  (tabV : ℕ → ℕ → ℕ → List AccTerm → List AccTerm → Option (DecoSel R AccTerm)) (rail : Letter → Bool)
  (P : DecoProgram)
  (X : CompressedExpansion R.signature) (carries : Fin R.signature.coupons → Bool)
  {d : ℕ} (code : R.Perms ↪ Fin d) (hr : ∀ a, R.readerCount a ≤ d) (laws : R.Laws)
  (letterCup : ∀ a : Letter, OExpr R.signature [] [X.letterOf a, X.letterOf (dualLetter a)])
  (couponOut : Fin R.signature.coupons → R.Perms → SelWord R → SelWord R) (isStrip : ℕ → Bool) (D : DecoReading R)
  (sm : Fin R.letters → Bool)

/-- **Two selected words with the same letters agreeing off the summed letters `sm`.** -/
def SelAgreeS (σ τ : SelWord R) : Prop :=
  SelWord.letters σ = SelWord.letters τ ∧ AgreeS sm (SelWord.letters σ) (R.posOf σ) (R.posOf τ)

variable {sm} in
/-- Two selected words with the same letters, none of them summed, agreeing off the summed letters are equal. -/
theorem selWord_eq_of_agreeS : ∀ (s₁ s₂ : SelWord R), SelWord.letters s₁ = SelWord.letters s₂ →
    (∀ a ∈ SelWord.letters s₁, sm a = false) → AgreeS sm (SelWord.letters s₁) (R.posOf s₁) (R.posOf s₂) → s₁ = s₂
  | [], [], _, _, _ => rfl
  | [], _ :: _, hl, _, _ => absurd hl (by simp [SelWord.letters])
  | _ :: _, [], hl, _, _ => absurd hl (by simp [SelWord.letters])
  | x :: s₁, y :: s₂, hl, hn, ha => by
      have hp : ∀ k (hk : k < (SelWord.letters (x :: s₁)).length), R.posOf (x :: s₁) k = R.posOf (y :: s₂) k :=
        fun k hk => ha k hk (hn _ (List.getElem_mem hk))
      simp only [SelWord.letters, List.map_cons, List.cons.injEq] at hl
      obtain ⟨h1, h2⟩ := hl
      have h0 := hp 0 (Nat.succ_pos _)
      simp only [RecordDatum.posOf, List.getElem?_cons_zero, Option.map_some, Option.getD_some] at h0
      have hxy : x = y := by
        obtain ⟨a, i⟩ := x
        obtain ⟨b, j⟩ := y
        simp only at h1 h0
        subst h1
        exact congrArg _ (Fin.ext h0)
      have hrest := selWord_eq_of_agreeS s₁ s₂ h2 (fun a ha' => hn a (List.mem_cons_of_mem _ ha'))
        fun k hk hs => by
          have := ha (k + 1) (Nat.succ_lt_succ hk) (by simpa using hs)
          simpa [RecordDatum.posOf] using this
      rw [hxy, hrest]

variable {sm} in
/-- Two selected words agreeing off the summed letters are equal when no letter is summed. -/
theorem SelAgreeS.eq {σ τ : SelWord R} (h : SelAgreeS sm σ τ) (hn : ∀ a ∈ SelWord.letters σ, sm a = false) :
    σ = τ :=
  selWord_eq_of_agreeS σ τ h.1 hn h.2

variable {sm} in
/-- Agreement is preserved by moving. -/
theorem SelAgreeS.move {σ τ : SelWord R} (g : R.Perms) (h : SelAgreeS sm σ τ) :
    SelAgreeS sm (SelWord.move g σ) (SelWord.move g τ) := by
  refine ⟨by rw [SelWord.letters_move, SelWord.letters_move, h.1], ?_⟩
  rw [SelWord.letters_move, posOf_move, posOf_move, ← h.1]
  exact agreeS_movePos g h.2

variable {sm} in
/-- Agreement is preserved by concatenation. -/
theorem SelAgreeS.append {σ₁ σ₂ τ₁ τ₂ : SelWord R} (h₁ : SelAgreeS sm σ₁ τ₁) (h₂ : SelAgreeS sm σ₂ τ₂) :
    SelAgreeS sm (σ₁ ++ σ₂) (τ₁ ++ τ₂) := by
  refine ⟨by rw [SelWord.letters_append, SelWord.letters_append, h₁.1, h₂.1], ?_⟩
  rw [SelWord.letters_append, posOf_append, posOf_append, ← h₁.1]
  exact agreeS_appendPos h₁.2 h₂.2

variable {sm} in
/-- Agreement on a concatenation splits into agreement on the two parts. -/
theorem SelAgreeS.split {σ τ : SelWord R} {u u' : List (Fin R.letters)} (h : SelAgreeS sm σ τ)
    (hτ : SelWord.letters τ = u ++ u') :
    SelAgreeS sm (σ.take u.length) (τ.take u.length) ∧ SelAgreeS sm (σ.drop u.length) (τ.drop u.length) := by
  have hσ : SelWord.letters σ = u ++ u' := h.1.trans hτ
  have ha := h.2
  rw [hσ, posOf_split σ hσ, posOf_split τ hτ] at ha
  obtain ⟨a₁, a₂⟩ := AgreeS.of_appendPos ha
  refine ⟨⟨by rw [SelWord.letters_take, SelWord.letters_take, h.1], ?_⟩,
    ⟨by rw [SelWord.letters_drop, SelWord.letters_drop, h.1], ?_⟩⟩
  · rw [SelWord.letters_take, hσ, List.take_left' rfl]; exact a₁
  · rw [SelWord.letters_drop, hσ, List.drop_left' rfl]; exact a₂

variable (hws : ∀ a, (P.word a).map Prod.fst = ws.word a) (hlo : D.lo = X.letterOf)

include hws in
/-- The labelled segment word has the length of the word. -/
theorem length_labelled (a : ℕ) (l : List (ℕ × Bool × Bool × ℕ)) (hlab : segDecoWord P l = P.word a) :
    (segDecoWord P l).length = (ws.word a).length := by
  rw [hlab, ← hws, List.length_map]

include hws in
/-- **The letters of a segment in their orientation are letters of the word they read**: the decorated word of a
segment read in its orientation erases to the port word of its address in the other orientation. -/
theorem map_fst_decoWordAt (i : ℕ) (b : Bool) : (decoWordAt P i b).map Prod.fst = portWordAt ws (i, !b) := by
  cases b <;> simp [decoWordAt, portWordAt, ← hws, WordNode.dualWord, List.map_reverse, List.map_map,
    DecoLetter.dual, Function.comp_def]

include hws in
/-- **The pieces of a cut cut the word of its cap at its letter**: a cut at a segment of one letter, between the
segments before it and after it, splits the word into its prefix, the letter and its suffix. -/
theorem cut_words {A : ℕ} {l : List (ℕ × Bool × Bool × ℕ)} (hl : segDecoWord P l = P.word A)
    {c : ℕ × ℕ × ℕ × ℕ} (hk : c.1 < l.length) (h1 : segDecoWord P (l.take c.1) = P.word c.2.1)
    (h2 : segDecoWord P [l.getD c.1 (0, false, false, 0)] = P.word c.2.2.1)
    (h3 : segDecoWord P (l.drop (c.1 + 1)) = P.word c.2.2.2) (h4 : (P.word c.2.2.1).length = 1) :
    ∃ x, ws.word c.2.2.1 = [x] ∧ ws.word c.2.1 ++ ([x] ++ ws.word c.2.2.2) = ws.word A := by
  obtain ⟨u, hu⟩ := List.length_eq_one_iff.mp h4
  have e : ∀ a, ws.word a = (P.word a).map Prod.fst := fun a => (hws a).symm
  have hx : [u.1] = (segDecoWord P [l.getD c.1 (0, false, false, 0)]).map Prod.fst := by rw [h2, hu]; rfl
  refine ⟨u.1, by rw [e, hu]; rfl, ?_⟩
  rw [e c.2.1, e c.2.2.2, e A, ← h1, ← h3, ← hl, hx, ← List.map_append, ← List.map_append, ← segDecoWord_append,
    ← segDecoWord_append, List.getD_eq_getElem _ _ hk, List.singleton_append, ← List.drop_eq_getElem_cons hk,
    List.take_append_drop]

include hws in
/-- The input length of a compiled recipe is the length of the segment word of its source. -/
theorem inLen_recipeC : ∀ r : Recipe,
    WordsOK NT ws ra cutsAt segs P X carries r →
      inLen ws (recipeC NT ws ra cutsAt r) = (segDecoWord P (r.segSrc segs ra)).length
  | .coupon l s t, hW => by
      obtain ⟨hs, -, h, -⟩ := hW
      have hlen := length_labelled ws P hws (ra s) _ hs
      cases hL : NT.listOne l
      · obtain ⟨k, hk, hin, -⟩ := h hL
        have hi : inLen ws (couponExpr NT ws l (ra s) (ra t)) = (R.signature.input k).length := by
          cases hd : decoderLeg NT ws l (ra t) k with
          | none => simp [couponExpr, hL, hk, hd, occExpr, inLen]
          | some r => simp [couponExpr, hL, hk, hd, decoderExpr, inLen]
        simp only [recipeC, translateRecipeCut, Expr.segSrc]
        rw [hi, hin, List.length_map, hlen]
      · simp only [recipeC, translateRecipeCut, Expr.segSrc]
        rw [inLen_couponExpr_listOne hL, hlen]
  | .identity w, hW => by
      simp [recipeC, translateRecipeCut, inLen, portWordAt, Expr.segSrc, length_labelled ws P hws (ra w) _ hW]
  | .cup w, _ => by simp [recipeC, translateRecipeCut, inLen, Expr.segSrc, segDecoWord]
  | .cap w, hW => by
      obtain ⟨hWw, hWc⟩ := hW
      have hcut : ∀ t ∈ (cutsAt w).map Prod.snd, (ws.word t.1).length + (ws.word t.2.1).length +
          (ws.word t.2.2).length = (ws.word (ra w)).length := by
        intro t ht
        obtain ⟨c, hc, rfl⟩ := List.mem_map.mp ht
        obtain ⟨hk, h1, h2, h3, -⟩ := hWc c hc
        have e : ∀ a, (ws.word a).length = (P.word a).length := fun a => by rw [← hws a, List.length_map]
        rw [e, e, e, e, ← h1, ← h2, ← h3, ← hWw, ← List.length_append, ← List.length_append, ← segDecoWord_append,
          ← segDecoWord_append]
        congr 2
        rw [List.append_assoc]
        conv_rhs => rw [← List.take_append_drop c.1 (segs (ra w))]
        congr 1
        rw [List.drop_eq_getElem_cons hk, List.getD_eq_getElem _ _ hk]
        rfl
      simp only [recipeC, translateRecipeCut, Expr.segSrc]
      rw [inLen_cutCap ws (readLetterAt NT ws) (ra w) _ hcut, segDecoWord_append, segDecoWord_dualSegs,
        List.length_append, List.length_map, List.length_reverse, length_labelled ws P hws (ra w) _ hWw]
  | .comp f g, hW => by
      simp only [recipeC, translateRecipeCut, inLen, Expr.segSrc]
      exact inLen_recipeC f hW.1
  | .tensor f g, hW => by
      simp only [recipeC, translateRecipeCut, inLen, Expr.segSrc, segDecoWord_append, List.length_append]
      rw [inLen_recipeC f hW.1, inLen_recipeC g hW.2]

/-- **The caps of a recipe read their slots off the rail words** (Lemmas 14.34, 14.36 and 14.37): the cap of each of its
words has no turn slot at a word of rail letters, whose genuine cap is unread, and two turn slots for each letter
elsewhere. -/
def RecipeCapsRead : Recipe → Prop
  | .cap w => nTurns X ws letterCup (.cap (ra w, false)) =
      if railWord rail (portWordAt ws (ra w, false)) then 0
      else (portWordAt ws (ra w, false)).length + (portWordAt ws (ra w, false)).length
  | .comp f g => RecipeCapsRead f ∧ RecipeCapsRead g
  | .tensor f g => RecipeCapsRead f ∧ RecipeCapsRead g
  | _ => True

/-- **Every recipe reads its caps off the rail words when the caps of the expansion are the caps with unread rails**
(`wordCapAt`, Lemmas 14.34, 14.36 and 14.37), the caps of the letters forced. -/
theorem recipeCapsRead_of_wordCapAt
    {letterCap : ∀ a : Letter, OExpr R.signature [X.letterOf (dualLetter a), X.letterOf a] []}
    (hcapX : ∀ w, X.cap w = some (wordCapAt X.letterOf letterCap rail w)) (hFcap : ∀ a, Forced R laws (letterCap a)) :
    ∀ r : Recipe, RecipeCapsRead ws ra rail X letterCup r
  | .coupon _ _ _ => trivial
  | .identity _ => trivial
  | .cup _ => trivial
  | .cap w => nTurns_cap_wordCapAt X ws letterCup hcapX hFcap (ra w, false)
  | .comp f g => ⟨recipeCapsRead_of_wordCapAt hcapX hFcap f, recipeCapsRead_of_wordCapAt hcapX hFcap g⟩
  | .tensor f g => ⟨recipeCapsRead_of_wordCapAt hcapX hFcap f, recipeCapsRead_of_wordCapAt hcapX hFcap g⟩

/-! ### The compiled caps in the flow -/

/-- **A cap is diagonal off the pairs `free`** at the turn offset `tb` when its positions agree with diagonal positions
`p'` on the second half and on the first half off the pairs. -/
theorem turnDiagF_of {n tb : ℕ} {free : List ℕ} {p p' : ℕ → ℕ} (hd : TurnDiag n p')
    (h1 : ∀ k < n, tb + k ∉ free → p k = p' k) (h2 : ∀ k, n ≤ k → p k = p' k) : TurnDiagF n tb free p :=
  fun k hk hf => by rw [h1 k hk hf, hd k hk, h2 _ (by omega)]


/-- **The returns of the circles of a recipe with the first slots of their cut pairs** (for Lemma 14.24): at the
cap of every cut, the start of the circle returning under the member arriving on the dual letter (as in `passCarried`),
with the turn slot, counted from the turn offset `offT`, of the dual of the cut letter. -/
def passCuts : Recipe → ℕ → ℕ → ℕ → List AccTerm → List ((AccTerm × (ℕ × ℕ × Bool) × ℕ) × ℕ)
  | .cap w, _, offV, offT, ms => (cutsAt w).zipIdx.map fun ci =>
      (((ms.take (segs (ra w)).length).getD ((segs (ra w)).length - 1 - ci.1.1) .one,
          (((segs (ra w)).getD ci.1.1 (0, false, false, 0)).1, 0,
            !((segs (ra w)).getD ci.1.1 (0, false, false, 0)).2.1),
          offV + ci.2),
        offT + ((ws.word (ra w)).length - 1 - (ws.word ci.1.2.1).length))
  | .comp f g, offW, offV, offT, ms =>
      passCuts f offW offV offT ms ++
        passCuts g (offW + wordCount (recipeC NT ws ra cutsAt f)) (offV + nVars (recipeC NT ws ra cutsAt f))
          (offT + nTurns X ws letterCup (recipeC NT ws ra cutsAt f))
          (memOut NT ws ra cutsAt segs cw cv f offW offV ms)
  | .tensor f g, offW, offV, offT, ms =>
      passCuts f offW offV offT (armIn NT ws ra cutsAt segs f g offV ms) ++
        passCuts g (offW + wordCount (recipeC NT ws ra cutsAt f)) (offV + nVars (recipeC NT ws ra cutsAt f))
          (offT + nTurns X ws letterCup (recipeC NT ws ra cutsAt f))
          (ms.drop (f.segSrc segs ra).length)
  | _, _, _, _, _ => []

/-- **The returns of the circles are carried positions.** -/
theorem passCuts_sub : ∀ (r : Recipe) (offW offV offT : ℕ) (ms : List AccTerm),
    ∀ p ∈ passCuts NT ws ra cutsAt segs cw cv X letterCup r offW offV offT ms,
      p.1 ∈ passCarried NT ws ra cutsAt segs cw cv P r offW offV ms
  | .coupon _ _ _, _, _, _, _, _, hp => by simp [passCuts] at hp
  | .identity _, _, _, _, _, _, hp => by simp [passCuts] at hp
  | .cup _, _, _, _, _, _, hp => by simp [passCuts] at hp
  | .cap w, _, offV, offT, ms, p, hp => by
      simp only [passCuts, List.mem_map] at hp
      obtain ⟨ci, hci, rfl⟩ := hp
      simp only [passCarried, List.mem_flatMap]
      exact ⟨ci, hci, List.mem_cons_of_mem _ List.mem_cons_self⟩
  | .comp f g, offW, offV, offT, ms, p, hp => by
      simp only [passCuts, List.mem_append] at hp
      simp only [passCarried, List.mem_append]
      rcases hp with hp | hp
      · exact Or.inl (passCuts_sub f _ _ _ _ p hp)
      · exact Or.inr (passCuts_sub g _ _ _ _ p hp)
  | .tensor f g, offW, offV, offT, ms, p, hp => by
      simp only [passCuts, List.mem_append] at hp
      simp only [passCarried, List.mem_append]
      rcases hp with hp | hp
      · exact Or.inl (passCuts_sub f _ _ _ _ p hp)
      · exact Or.inr (passCuts_sub g _ _ _ _ p hp)

/-- **Every carried position is a carried position but a return, or the return of a circle.** -/
theorem passCarried_cover : ∀ (r : Recipe) (offW offV offT : ℕ) (ms : List AccTerm),
    ∀ e ∈ passCarried NT ws ra cutsAt segs cw cv P r offW offV ms,
      e ∈ passCarriedR NT ws ra cutsAt segs cw cv P r offW offV ms ∨
        ∃ p ∈ passCuts NT ws ra cutsAt segs cw cv X letterCup r offW offV offT ms, p.1 = e
  | .coupon _ _ _, _, _, _, _, _, he => Or.inl he
  | .identity _, _, _, _, _, _, he => Or.inl he
  | .cup _, _, _, _, _, _, he => Or.inl he
  | .cap w, _, offV, offT, ms, e, he => by
      simp only [passCarried, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at he
      simp only [passCarriedR, passCuts, List.mem_map]
      obtain ⟨ci, hci, rfl | rfl⟩ := he
      · exact Or.inl ⟨ci, hci, rfl⟩
      · exact Or.inr ⟨_, ⟨ci, hci, rfl⟩, rfl⟩
  | .comp f g, offW, offV, offT, ms, e, he => by
      simp only [passCarried, List.mem_append] at he
      simp only [passCarriedR, passCuts, List.mem_append]
      rcases he with he | he
      · rcases passCarried_cover f _ _ offT _ e he with h | ⟨p, hp, hpe⟩
        · exact Or.inl (Or.inl h)
        · exact Or.inr ⟨p, Or.inl hp, hpe⟩
      · rcases passCarried_cover g _ _ (offT + nTurns X ws letterCup (recipeC NT ws ra cutsAt f)) _ e he with
          h | ⟨p, hp, hpe⟩
        · exact Or.inl (Or.inr h)
        · exact Or.inr ⟨p, Or.inr hp, hpe⟩
  | .tensor f g, offW, offV, offT, ms, e, he => by
      simp only [passCarried, List.mem_append] at he
      simp only [passCarriedR, passCuts, List.mem_append]
      rcases he with he | he
      · rcases passCarried_cover f _ _ offT _ e he with h | ⟨p, hp, hpe⟩
        · exact Or.inl (Or.inl h)
        · exact Or.inr ⟨p, Or.inl hp, hpe⟩
      · rcases passCarried_cover g _ _ (offT + nTurns X ws letterCup (recipeC NT ws ra cutsAt f)) _ e he with
          h | ⟨p, hp, hpe⟩
        · exact Or.inl (Or.inr h)
        · exact Or.inr ⟨p, Or.inr hp, hpe⟩

end Flow

/-! ## The words of a recipe, port by port -/

section Ports

variable (ra : ℕ → ℕ)

/-- **The words of the source of a recipe in their orientations** (`true` for the dual word): the source of a coupon,
the word of an identity, the dual word and then the word at a cap, those of the first arm of a composite, and those of
the two arms of a tensor product. -/
def srcPorts : Recipe → List (ℕ × Bool)
  | .coupon _ s _ => [(ra s, false)]
  | .identity w => [(ra w, false)]
  | .cup _ => []
  | .cap w => [(ra w, true), (ra w, false)]
  | .comp f _ => srcPorts f
  | .tensor f g => srcPorts f ++ srcPorts g

/-- **The words of the target of a recipe in their orientations**: the target of a coupon, the word of an identity,
the word and then the dual word at a cup, those of the second arm of a composite, and those of the two arms of a tensor
product. -/
def tgtPorts : Recipe → List (ℕ × Bool)
  | .coupon _ _ t => [(ra t, false)]
  | .identity w => [(ra w, false)]
  | .cup w => [(ra w, false), (ra w, true)]
  | .cap _ => []
  | .comp _ g => tgtPorts g
  | .tensor f g => tgtPorts f ++ tgtPorts g

variable (segs : ℕ → List (ℕ × Bool × Bool × ℕ))

/-- The source segments of a recipe are those of the words of its source, word by word. -/
theorem segSrc_eq_flatMap : ∀ r : Recipe, r.segSrc segs ra = (srcPorts ra r).flatMap (portSegsAt segs id)
  | .coupon _ _ _ => by simp [Expr.segSrc, srcPorts, portSegsAt]
  | .identity _ => by simp [Expr.segSrc, srcPorts, portSegsAt]
  | .cup _ => rfl
  | .cap _ => by simp [Expr.segSrc, srcPorts, portSegsAt]
  | .comp f _ => segSrc_eq_flatMap f
  | .tensor f g => by
      simp only [Expr.segSrc, srcPorts, List.flatMap_append, segSrc_eq_flatMap f, segSrc_eq_flatMap g]

/-- The target segments of a recipe are those of the words of its target, word by word. -/
theorem segTgt_eq_flatMap : ∀ r : Recipe, r.segTgt segs ra = (tgtPorts ra r).flatMap (portSegsAt segs id)
  | .coupon _ _ _ => by simp [Expr.segTgt, tgtPorts, portSegsAt]
  | .identity _ => by simp [Expr.segTgt, tgtPorts, portSegsAt]
  | .cup _ => by simp [Expr.segTgt, tgtPorts, portSegsAt]
  | .cap _ => rfl
  | .comp _ g => segTgt_eq_flatMap g
  | .tensor f g => by
      simp only [Expr.segTgt, tgtPorts, List.flatMap_append, segTgt_eq_flatMap f, segTgt_eq_flatMap g]

end Ports

/-! ## Segment lists through a reading of the members -/

section SegReading

variable {R₀ RT : RecordDatum L} (rd : MemberReading R₀ RT) (P : DecoProgram)

/-- The decorated letters of a segment list with one member per segment are its decorated word. -/
theorem map_fst_segTags {G : Type} (l : List (ℕ × Bool × Bool × ℕ)) (ms : List G) (hl : l.length = ms.length) :
    (segTags P (segPairs l) ms).map Prod.fst = segDecoWord P l := by
  rw [segTags, List.map_flatten, List.map_zipWith, segDecoWord, segPairs, List.zipWith_map_left]
  have e : (fun (s : ℕ × Bool × Bool × ℕ) (m : G) => List.map Prod.fst ((decoWordAt P (s.1, s.2.1).1
      (s.1, s.2.1).2).map fun t => (t, m))) = fun s _ => decoWordAt P s.1 s.2.1 := by
    funext s m
    rw [List.map_map]
    exact List.map_id' _
  rw [e, zipWith_const_left _ l ms hl]

namespace MemberReading

/-- **The selected word of a segment list read from a lift**: the decorated letters of its segments with their
members, at the running lifts. -/
theorem den_segSel_tags (l0 : rd.Lift) (l : List (ℕ × Bool × Bool × ℕ)) (ms : List rd.M) :
    rd.den P l0 (segSel (R := R₀) l ms) = rd.readTagged l0 (segTags P (segPairs l) ms) := by
  have e : List.zipWith (fun s g => (DecoSel.ref s.1 g s.2.1 : DecoSel R₀ rd.M)) l ms =
      List.zipWith (fun s g => DecoSel.ref s.1 g s.2) (segPairs l) ms := by
    rw [segPairs, List.zipWith_map_left]
  rw [segSel, e]
  exact rd.den_catSels_refs P l0 _ ms

/-- **The selected word of a segment list read from a lift has the length of its decorated word.** -/
theorem length_den_segSel_tags (l0 : rd.Lift) (l : List (ℕ × Bool × Bool × ℕ)) (ms : List rd.M)
    (hl : l.length = ms.length) :
    (rd.den P l0 (segSel (R := R₀) l ms)).length = (segDecoWord P l).length := by
  rw [den_segSel_tags, length_readTagged, ← map_fst_segTags P l ms hl, List.length_map]

end MemberReading

end SegReading

/-! ## The words of a recipe read port by port -/

section SideReading

variable {R₀ RT : RecordDatum L} (rd : MemberReading R₀ RT) (P : DecoProgram)
  (segs : ℕ → List (ℕ × Bool × Bool × ℕ)) (lw : ℕ × Bool → rd.Lift)

namespace MemberReading

end MemberReading

variable {R : RecordDatum L} (D : DecoReading R) (segsR : ℕ → List (ℕ × Bool × Bool × ℕ))

end SideReading

/-! ## The conditions of a recipe through a reading -/

section Conditions

variable {R₀ RT : RecordDatum L} (NT : NodeTables RT.signature) (ws : WordProgram) (ra : ℕ → ℕ)
  (cutsAt : ℕ → List (ℕ × ℕ × ℕ × ℕ)) (segs : ℕ → List (ℕ × Bool × Bool × ℕ)) (cw cv : ℕ → List AccTerm)
  (tabV : ℕ → ℕ → ℕ → List AccTerm → List AccTerm → Option (DecoSel R₀ AccTerm)) (rail : Letter → Bool)
  (P : DecoProgram) (PW : ℕ → DecoWord) (X : CompressedExpansion RT.signature)
  (carries : Fin RT.signature.coupons → Bool)

variable (Lift M : Type) [Group M] (Ad : (ℕ → M) → (ℕ → M) → Prop)
  (TableOK : Lift → ℕ → ℕ → ℕ → List AccTerm → List AccTerm → Option (DecoSel R₀ AccTerm) → Prop)
  (wk : ℕ → Lift)

end Conditions

/-! ## The table rule through a reading -/

section TableReading

variable {R₀ RT : RecordDatum L} (ws : WordProgram) (segs : ℕ → List (ℕ × Bool × Bool × ℕ)) (P : DecoProgram)
  (X : CompressedExpansion RT.signature) (carries : Fin RT.signature.coupons → Bool)
  {d : ℕ} (code : RT.Perms ↪ Fin d) (hr : ∀ a, RT.readerCount a ≤ d) (laws : RT.Laws)
  (letterCup : ∀ a : Letter, OExpr RT.signature [] [X.letterOf a, X.letterOf (dualLetter a)])
  (couponOut : Fin RT.signature.coupons → RT.Perms → SelWord RT → SelWord RT) (isStrip : ℕ → Bool)
  (rd : MemberReading R₀ RT) (Ad : (ℕ → rd.M) → (ℕ → rd.M) → Prop) (lw : ℕ × Bool → rd.Lift)
  (sm : Fin RT.letters → Bool)

end TableReading

section TableDeco

variable {R : RecordDatum L} (ws : WordProgram) (segs : ℕ → List (ℕ × Bool × Bool × ℕ)) (P : DecoProgram)
  (X : CompressedExpansion R.signature) (carries : Fin R.signature.coupons → Bool)
  {d : ℕ} (code : R.Perms ↪ Fin d) (hr : ∀ a, R.readerCount a ≤ d) (laws : R.Laws)
  (letterCup : ∀ a : Letter, OExpr R.signature [] [X.letterOf a, X.letterOf (dualLetter a)])
  (couponOut : Fin R.signature.coupons → R.Perms → SelWord R → SelWord R) (isStrip : ℕ → Bool)
  (D : DecoReading R) (sm : Fin R.letters → Bool)

end TableDeco

/-! ## The oracle of the read layers through a reading -/

section OracleLayers

variable {RT : RecordDatum L} {d : ℕ} (hr : ∀ a, RT.readerCount a ≤ d) (X : CompressedExpansion RT.signature)
  (ws : WordProgram) (letterCup : ∀ a : Letter, OExpr RT.signature [] [X.letterOf a, X.letterOf (dualLetter a)])

end OracleLayers

/-! ## The letters and lifts of the words through a reading -/

section WordLiftsSec

variable {R₀ RT : RecordDatum L} (rd : MemberReading R₀ RT) (P : DecoProgram)

namespace MemberReading

/-- The letters of `R₀` of a segment list with one member per segment are those of its decorated word. -/
theorem termLetters_segSel {G : Type} : ∀ (l : List (ℕ × Bool × Bool × ℕ)) (ms : List G), l.length = ms.length →
    rd.termLetters P (segSel (R := R₀) l ms) = ((segDecoWord P l).map Prod.fst).map rd.lo
  | [], [], _ => rfl
  | s :: l, m :: ms, h => by
      rw [rd.termLetters_segSel_cons P s l m ms, termLetters_segSel l ms (by simpa using h)]
      simp [segDecoWord, List.map_append]
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h

/-- **A word followed by its dual returns to the lift before them** (the dual step law). -/
theorem after_dual_word (hS : rd.StepDual) : ∀ (u : List Letter) (l : rd.Lift),
    rd.after (rd.after l (u.map rd.lo)) ((u.reverse.map dualLetter).map rd.lo) = l
  | [], _ => rfl
  | a :: u, l => by
      have ih := after_dual_word hS u (rd.step l (rd.lo a))
      have hst : rd.step (rd.step l (rd.lo a)) (rd.lo (dualLetter a)) = l := hS l (a, (0, []))
      simp only [List.map_cons, after, List.reverse_cons, List.map_append, List.map_nil, List.map_cons] at ih ⊢
      rw [after_append, ih]
      exact hst

end MemberReading

variable (ws : WordProgram) (PW : ℕ → DecoWord) (X : CompressedExpansion RT.signature) (lw : ℕ × Bool → rd.Lift)

/-- **The lifts of the words of a recipe** (Lemma 14.24): the dual of a word is read from the lift after the
word; from the lift of a word, a list of segments decorating it reads the letters of the word, and from the lift of its
dual the letters of the dual word; the decorated words have the lengths of the words. -/
structure WordLifts : Prop where
  dual : ∀ a, lw (a, true) = rd.after (lw (a, false)) (((PW a).map Prod.fst).map rd.lo)
  letters : ∀ a (l : List (ℕ × Bool × Bool × ℕ)) (ms : List AccTerm) (ev : AccTerm → rd.M),
    segDecoWord P l = PW a → l.length = ms.length →
      SelWord.letters (rd.den P (lw (a, false)) ((segSel l ms).map ev)) = (ws.word a).map X.letterOf
  lettersDual : ∀ a (l : List (ℕ × Bool × Bool × ℕ)) (ms : List AccTerm) (ev : AccTerm → rd.M),
    segDecoWord P l = PW a → (dualSegs l).length = ms.length →
      SelWord.letters (rd.den P (lw (a, true)) ((segSel (dualSegs l) ms).map ev)) =
        (WordNode.dualWord (ws.word a)).map X.letterOf
  length : ∀ a, (PW a).length = (ws.word a).length

variable (segs : ℕ → List (ℕ × Bool × Bool × ℕ))

variable {ws PW X lw}

end WordLiftsSec

/-! ## The carried positions with the lifts of their letters -/

section CarriedLifts

variable {R₀ RT : RecordDatum L} (rd : MemberReading R₀ RT) (P : DecoProgram)

/-- The carried positions of a reader layer, segment by segment. -/
theorem carriedAt_cons (base : ℕ) (s : ℕ × Bool × Bool × ℕ) (l : List (ℕ × Bool × Bool × ℕ)) (m : AccTerm)
    (ms : List AccTerm) :
    carriedAt P base (s :: l) (m :: ms) =
      (List.range (P.len s.1)).map (fun j => (m, (s.1, j, s.2.1), base + j)) ++
        carriedAt P (base + P.len s.1) l ms := by
  rw [carriedAt, letterRefs_cons, List.mapIdx_append, carriedAt]
  congr 1
  · apply List.ext_getElem (by simp)
    intro j h1 h2
    simp
  · simp only [List.length_map, List.length_range]
    congr 1
    funext j e
    congr 2
    omega

/-- **The decorated letters of the dual of a segment list under the reversed members are the dual of its decorated
letters** (as `runTags_flip`). -/
theorem segTags_dualSegs {G : Type} (l : List (ℕ × Bool × Bool × ℕ)) (ms : List G) (hl : l.length = ms.length) :
    segTags P (segPairs (dualSegs l)) ms.reverse = dualTags (segTags P (segPairs l) ms) := by
  have e1 : segPairs (dualSegs l) = (l.map fun s => (s.1, !s.2.1)).reverse := by
    simp [segPairs, dualSegs, List.map_reverse, Function.comp_def]
  rw [e1, segTags, segTags, segPairs, zipWith_reverse _ _ _ (by simpa using hl), dualTags_flatten, List.map_zipWith,
    List.zipWith_map_left, List.zipWith_map_left]
  congr 3
  funext s m
  simp only [decoWordAt_not, dualTags, List.map_reverse, List.map_map, Function.comp_def]

namespace MemberReading

/-- **The carried positions of a reader layer with the lifts of their letters** (as `carriedAt`), the segment list
read from the lift `l0`: every letter of a segment under its member, at the lift after the letters before it. -/
def carriedAtL : rd.Lift → ℕ → List (ℕ × Bool × Bool × ℕ) → List AccTerm →
    List ((AccTerm × (ℕ × ℕ × Bool) × ℕ) × rd.Lift)
  | _, _, [], _ => []
  | _, _, _ :: _, [] => []
  | l0, base, s :: l, m :: ms =>
      ((List.range (P.len s.1)).map fun j => ((m, (s.1, j, s.2.1), base + j),
        rd.after l0 ((((decoWordAt P s.1 s.2.1).take j).map Prod.fst).map rd.lo))) ++
      carriedAtL (rd.after l0 (((decoWordAt P s.1 s.2.1).map Prod.fst).map rd.lo)) (base + P.len s.1) l ms

/-- **The carried positions of the readers of fresh segments with the lifts of their letters** (as `freshCarried`):
the lift of the first letter of every fresh segment, the segment list read from the lift `l0`. -/
def freshCarriedL (l0 : rd.Lift) (base : ℕ) (segsT : List (ℕ × Bool × Bool × ℕ)) (msT : List AccTerm)
    (fresh : ℕ → Bool) : List ((AccTerm × (ℕ × ℕ × Bool) × ℕ) × rd.Lift) :=
  (((segsT.zip msT).zipIdx).filter fun p => fresh p.2).mapIdx fun i p =>
    ((p.1.2, (p.1.1.1, 0, p.1.1.2.1), base + i),
      rd.after l0 (((segDecoWord P (segsT.take p.2)).map Prod.fst).map rd.lo))

/-- The fresh carried entries with lifts, in closed form. -/
theorem freshCarriedL_eq (l0 : rd.Lift) (base : ℕ) (segsT : List (ℕ × Bool × Bool × ℕ)) (msT : List AccTerm)
    (fresh : ℕ → Bool) :
    rd.freshCarriedL P l0 base segsT msT fresh =
      ((List.range (min segsT.length msT.length)).filter fresh).mapIdx fun i j =>
        ((msT.getD j .one, ((segsT.getD j (0, false, false, 0)).1, 0, (segsT.getD j (0, false, false, 0)).2.1),
          base + i), rd.after l0 (((segDecoWord P (segsT.take j)).map Prod.fst).map rd.lo)) := by
  rw [freshCarriedL, zipIdx_filter_eq fresh (0, false, false, 0) .one segsT msT 0, mapIdx_map_left]
  simp

/-- **The reader `i` of the fresh segments through a reading** (as `freshCarried_of_offset`): at the offset `k` of a
fresh segment `j`, the entry `i` is its first letter, with its lift after the segments before it. -/
theorem freshCarriedL_of_offset (l0 : rd.Lift) (base : ℕ) (segsT : List (ℕ × Bool × Bool × ℕ)) (msT : List AccTerm)
    (flS : List Bool) (hlen : segsT.length = msT.length) (i k : ℕ)
    (hik : (freshOffsets (segsT.map fun σ => P.len σ.1) flS 0)[i]? = some k) :
    ∃ j, j < segsT.length ∧ k = ((segsT.map fun σ => P.len σ.1).take j).sum ∧
      (rd.freshCarriedL P l0 base segsT msT fun j => flS.getD j false)[i]? =
        some ((msT.getD j .one, ((segsT.getD j (0, false, false, 0)).1, 0, (segsT.getD j (0, false, false, 0)).2.1),
          base + i), rd.after l0 (((segDecoWord P (segsT.take j)).map Prod.fst).map rd.lo)) := by
  rw [freshOffsets_eq_range, List.getElem?_map, List.length_map] at hik
  cases hj : ((List.range segsT.length).filter fun j => flS.getD j false)[i]? with
  | none => rw [hj] at hik; simp at hik
  | some j =>
      rw [hj] at hik
      simp only [Option.map_some, Option.some.injEq, zero_add] at hik
      have hmem := List.mem_of_getElem? hj
      rw [List.mem_filter, List.mem_range] at hmem
      refine ⟨j, hmem.1, hik.symm, ?_⟩
      rw [freshCarriedL_eq, List.getElem?_mapIdx, ← hlen, Nat.min_self, hj]
      rfl

/-- The fresh carried entries with lifts project to the fresh carried entries. -/
theorem map_fst_freshCarriedL (l0 : rd.Lift) (base : ℕ) (segsT : List (ℕ × Bool × Bool × ℕ)) (msT : List AccTerm)
    (fresh : ℕ → Bool) : (rd.freshCarriedL P l0 base segsT msT fresh).map Prod.fst =
      freshCarried P base segsT msT fresh := by
  apply List.ext_getElem (by simp [freshCarriedL, freshCarried])
  intro i h1 h2
  simp [freshCarriedL, freshCarried]

/-- The carried entries with lifts project to the carried entries. -/
theorem map_fst_carriedAtL : ∀ (l0 : rd.Lift) (base : ℕ) (l : List (ℕ × Bool × Bool × ℕ)) (ms : List AccTerm),
    (rd.carriedAtL P l0 base l ms).map Prod.fst = carriedAt P base l ms
  | _, _, [], _ => by simp [carriedAtL, carriedAt, letterRefs]
  | _, _, _ :: _, [] => by simp [carriedAtL, carriedAt, letterRefs]
  | l0, base, s :: l, m :: ms => by
      rw [carriedAtL, List.map_append, map_fst_carriedAtL _ _ l ms, carriedAt_cons, List.map_map]
      rfl

/-- The carried positions of a segment list depend on its members segment by segment. -/
theorem carriedAtL_take : ∀ (l0 : rd.Lift) (base : ℕ) (l : List (ℕ × Bool × Bool × ℕ)) (ms : List AccTerm),
    rd.carriedAtL P l0 base l (ms.take l.length) = rd.carriedAtL P l0 base l ms
  | _, _, [], _ => by simp [carriedAtL]
  | _, _, _ :: _, [] => by simp [carriedAtL]
  | l0, base, s :: l, m :: ms => by
      rw [List.length_cons, List.take_succ_cons, carriedAtL, carriedAtL, carriedAtL_take _ _ l ms]

/-- **The reader variables of a layer read the selected word of its segments through a reading** (as
`take_drop_selTurns`): when every entry holds the slot of its decorated letter at the lift of its letter, the block of
the tuple after `base` is the slot tuple of the word read from the lift `l0`. -/
theorem take_drop_selTurns_reading {d : ℕ} (hr : ∀ a, RT.readerCount a ≤ d) (ev : AccTerm → rd.M)
    (y : List (Fin d)) : ∀ (l0 : rd.Lift) (base : ℕ) (l : List (ℕ × Bool × Bool × ℕ)) (ms : List AccTerm),
    l.length = ms.length → base + (rd.den P l0 ((segSel (R := R₀) l ms).map ev)).length ≤ y.length →
    (∀ p ∈ rd.carriedAtL P l0 base l ms, ∃ t', (decoWordAt P p.1.2.1.1 p.1.2.1.2.2)[p.1.2.1.2.1]? = some t' ∧
      slotVal y p.1.2.2 = ((rd.sel p.2 (ev p.1.1) t').2 : ℕ)) →
    (y.drop base).take (rd.den P l0 ((segSel (R := R₀) l ms).map ev)).length =
      selTurns hr (rd.den P l0 ((segSel (R := R₀) l ms).map ev))
  | _, _, [], [], _, _, _ => rfl
  | l0, base, s :: l, m :: ms, hl, hlen, hy => by
      rw [rd.den_segSel_cons P l0 s l m ms ev] at hlen ⊢
      rw [List.length_append] at hlen ⊢
      rw [List.take_add, List.drop_drop, selTurns_append]
      have hw := length_readWord rd l0 (ev m) (decoWordAt P s.1 s.2.1)
      rw [length_decoWordAt] at hw
      congr 1
      · apply selTurns_of_slots hr _ _ (by simp; omega)
        intro j hj
        have hjn : j < P.len s.1 := by rw [← hw]; exact hj
        have hmem : (((m, (s.1, j, s.2.1), base + j),
            rd.after l0 ((((decoWordAt P s.1 s.2.1).take j).map Prod.fst).map rd.lo)) :
              (AccTerm × (ℕ × ℕ × Bool) × ℕ) × rd.Lift) ∈ rd.carriedAtL P l0 base (s :: l) (m :: ms) := by
          rw [carriedAtL]
          exact List.mem_append_left _ (List.mem_map.mpr ⟨j, List.mem_range.mpr hjn, rfl⟩)
        obtain ⟨t', ht', hslot⟩ := hy _ hmem
        have hjw : j < (decoWordAt P s.1 s.2.1).length := by rw [length_decoWordAt]; exact hjn
        have hwj : (decoWordAt P s.1 s.2.1)[j] = t' := by
          rw [List.getElem?_eq_getElem hjw] at ht'
          exact Option.some.inj ht'
        rw [getElem_readWord, hwj, slotVal_take _ hj, slotVal_drop]
        exact hslot
      · rw [show base + (rd.readWord l0 (ev m) (decoWordAt P s.1 s.2.1)).length = base + P.len s.1 by rw [hw]]
        exact take_drop_selTurns_reading hr ev y _ _ l ms (by simpa using hl) (by omega)
          fun p hp => hy p (by rw [carriedAtL]; exact List.mem_append_right _ hp)
  | _, _, [], _ :: _, hl, _, _ => by simp at hl
  | _, _, _ :: _, [], hl, _, _ => by simp at hl

/-- **The position at the start of a segment through a reading** (as `posOf_den_segSel`): in the selected word of a
segment list read from a lift, the letter at the offset of the segment `j` is its first decorated letter under its
member, read at the lift after the segments before it. -/
theorem posOf_den_segSel_reading (ev : AccTerm → rd.M) :
    ∀ (l0 : rd.Lift) (segsT : List (ℕ × Bool × Bool × ℕ)) (msT : List AccTerm), segsT.length = msT.length →
      ∀ j, j < segsT.length → ∀ t', (decoWordAt P (segsT.getD j (0, false, false, 0)).1
        (segsT.getD j (0, false, false, 0)).2.1)[0]? = some t' →
        RT.posOf (rd.den P l0 ((segSel (R := R₀) segsT msT).map ev)) ((segsT.map fun σ => P.len σ.1).take j).sum =
          ((rd.sel (rd.after l0 (((segDecoWord P (segsT.take j)).map Prod.fst).map rd.lo)) (ev (msT.getD j .one))
            t').2 : ℕ)
  | _, [], _, _, _, hj, _, _ => absurd hj (Nat.not_lt_zero _)
  | _, _ :: _, [], h, _, _, _, _ => by simp at h
  | l0, σ :: segsT, m :: msT, hlen, j, hj, t', ht => by
      rw [rd.den_segSel_cons P l0 σ segsT m msT ev]
      cases j with
      | zero =>
          simp only [List.getD_cons_zero] at ht
          obtain ⟨w, hw⟩ : ∃ w, decoWordAt P σ.1 σ.2.1 = t' :: w := by
            cases hd : decoWordAt P σ.1 σ.2.1 with
            | nil => rw [hd] at ht; simp at ht
            | cons a w => rw [hd] at ht; simp at ht; exact ⟨w, by rw [ht]⟩
          rw [hw]
          have e : rd.after l0 (((segDecoWord P ((σ :: segsT).take 0)).map Prod.fst).map rd.lo) = l0 := by
            simp [segDecoWord, after]
          rw [e, List.getD_cons_zero]
          simp [readWord, RecordDatum.posOf]
      | succ j =>
          simp only [List.getD_cons_succ] at ht
          have hl : (rd.readWord l0 (ev m) (decoWordAt P σ.1 σ.2.1)).length = P.len σ.1 := by
            rw [length_readWord, length_decoWordAt]
          rw [List.map_cons, List.take_succ_cons, List.sum_cons, ← hl, posOf_append_right,
            posOf_den_segSel_reading ev _ segsT msT (by simpa using hlen) j (by simpa using hj) t' ht]
          have e : segDecoWord P ((σ :: segsT).take (j + 1)) =
              decoWordAt P σ.1 σ.2.1 ++ segDecoWord P (segsT.take j) := by
            simp [segDecoWord]
          rw [e, List.map_append, List.map_append, after_append]
          rfl

/-- **Members reading every segment alike give one selected word**: two member lists whose words of the segments,
each read from its lift, agree give the same selected word of the segment list. -/
theorem den_segSel_congr_words (ev : AccTerm → rd.M) : ∀ (l0 : rd.Lift) (L : List (ℕ × Bool × Bool × ℕ))
    (ms ms' : List AccTerm), ms.length = L.length → ms'.length = L.length →
    (∀ j < L.length, rd.readWord (rd.after l0 (((segDecoWord P (L.take j)).map Prod.fst).map rd.lo))
        (ev (ms.getD j .one)) (decoWordAt P (L.getD j (0, false, false, 0)).1 (L.getD j (0, false, false, 0)).2.1) =
      rd.readWord (rd.after l0 (((segDecoWord P (L.take j)).map Prod.fst).map rd.lo))
        (ev (ms'.getD j .one)) (decoWordAt P (L.getD j (0, false, false, 0)).1 (L.getD j (0, false, false, 0)).2.1)) →
    rd.den P l0 ((segSel (R := R₀) L ms).map ev) = rd.den P l0 ((segSel (R := R₀) L ms').map ev)
  | _, [], [], [], _, _, _ => rfl
  | l0, s :: L, m :: ms, m' :: ms', h, h', hw => by
      rw [rd.den_segSel_cons P l0 s L m ms ev, rd.den_segSel_cons P l0 s L m' ms' ev]
      have h0 := hw 0 (by simp)
      simp only [List.take_zero, segDecoWord, List.map_nil, List.flatten_nil, after, List.getD_cons_zero] at h0
      rw [h0]
      congr 1
      refine den_segSel_congr_words ev _ L ms ms' (by simpa using h) (by simpa using h') fun j hj => ?_
      have := hw (j + 1) (by simpa using hj)
      simp only [List.take_succ_cons, List.getD_cons_succ] at this
      rw [show segDecoWord P (s :: L.take j) = decoWordAt P s.1 s.2.1 ++ segDecoWord P (L.take j) by
        simp [segDecoWord], List.map_append, List.map_append, after_append] at this
      exact this
  | _, [], _ :: _, _, h, _, _ => by simp at h
  | _, [], [], _ :: _, _, h', _ => by simp at h'
  | _, _ :: _, [], _, h, _, _ => by simp at h
  | _, _ :: _, _ :: _, [], _, h', _ => by simp at h'

/-- **A read cap of a segment list through a reading is diagonal** (the dual law and the dual step law): the dual
segments under the reversed members, then the segments, from one lift. -/
theorem turnDiag_cap_segs_reading (hD : rd.DualLaw) (hS : rd.StepDual) (l : List (ℕ × Bool × Bool × ℕ))
    (ms : List AccTerm) (ev : AccTerm → rd.M) (hl : l.length = ms.length) (l0 : rd.Lift) (L : ℕ)
    (hL : (rd.den P l0 ((segSel (R := R₀) (dualSegs l) ms.reverse).map ev)).length = L) :
    TurnDiag L (RT.posOf (rd.den P l0 ((segSel (R := R₀) (dualSegs l ++ l) (ms.reverse ++ ms)).map ev))) := by
  rw [rd.den_segSel_append_reading P l0 (dualSegs l) l ms.reverse ms ev (by simp [dualSegs, hl]),
    segSel_map, segSel_map, den_segSel_tags, den_segSel_tags, List.map_reverse,
    segTags_dualSegs P l (ms.map ev) (by simpa using hl),
    rd.termLetters_segSel P (dualSegs l) ms.reverse (by simp [dualSegs, hl])]
  rw [segSel_map, den_segSel_tags, List.map_reverse, segTags_dualSegs P l (ms.map ev) (by simpa using hl)] at hL
  set W := segTags P (segPairs l) (ms.map ev)
  have hlet : ((segDecoWord P (dualSegs l)).map Prod.fst).map rd.lo = rd.tagLetters (dualTags W) := by
    rw [tagLetters, ← map_fst_segTags P (dualSegs l) (ms.map ev).reverse (by simp [dualSegs, hl]),
      segTags_dualSegs P l (ms.map ev) (by simpa using hl), List.map_map, List.map_map]
    rfl
  rw [hlet]
  have hsl := rd.slots_readTagged_dualTags hD hS l0 W
  set U := rd.readTagged (rd.after l0 (rd.tagLetters (dualTags W))) W with hU
  have hUl : U.length = L := by
    rw [← hL, hU, length_readTagged, length_readTagged, length_dualTags]
  have e1 : (rd.readTagged l0 (dualTags W)).reverse.reverse = rd.readTagged l0 (dualTags W) := List.reverse_reverse _
  have hv : ((rd.readTagged l0 (dualTags W)).reverse).map (fun s => (s.2 : ℕ)) = U.map fun s => (s.2 : ℕ) := by
    rw [List.map_reverse, hsl, List.reverse_reverse]
  have := turnDiag_reverse_append U (rd.readTagged l0 (dualTags W)).reverse
    (by rw [List.length_reverse, hL, hUl]) (posOf_eq_of_slots hv)
  rw [e1, hUl] at this
  exact this

/-- **A read cup of a segment list through a reading is diagonal** (the dual law and the dual step law): the
segments, then the dual segments under the reversed members, from one lift. -/
theorem turnDiag_cup_segs_reading (hD : rd.DualLaw) (hS : rd.StepDual) (l : List (ℕ × Bool × Bool × ℕ))
    (ms : List AccTerm) (ev : AccTerm → rd.M) (hl : l.length = ms.length) (l0 : rd.Lift) (L : ℕ)
    (hL : (rd.den P l0 ((segSel (R := R₀) l ms).map ev)).length = L) :
    TurnDiag L (RT.posOf (rd.den P l0 ((segSel (R := R₀) (l ++ dualSegs l) (ms ++ ms.reverse)).map ev))) := by
  rw [rd.den_segSel_append_reading P l0 l (dualSegs l) ms ms.reverse ev hl, segSel_map, segSel_map,
    den_segSel_tags, den_segSel_tags, List.map_reverse, segTags_dualSegs P l (ms.map ev) (by simpa using hl),
    rd.termLetters_segSel P l ms hl]
  rw [segSel_map, den_segSel_tags] at hL
  set W := segTags P (segPairs l) (ms.map ev)
  have hlet : ((segDecoWord P l).map Prod.fst).map rd.lo = rd.tagLetters W := by
    simp only [tagLetters, W, ← map_fst_segTags P l (ms.map ev) (by simpa using hl), List.map_map]
    rfl
  rw [hlet]
  set l1 := rd.after l0 (rd.tagLetters W) with hl1
  have hback : rd.after l1 (rd.tagLetters (dualTags W)) = l0 := by
    have e : rd.tagLetters (dualTags W) = ((W.map fun a => a.1.1).reverse.map dualLetter).map rd.lo := by
      simp [tagLetters, dualTags, List.map_reverse, Function.comp_def, DecoLetter.dual]
    rw [hl1, e]
    have e2 : rd.tagLetters W = (W.map fun a => a.1.1).map rd.lo := by simp [tagLetters, Function.comp_def]
    rw [e2]
    exact rd.after_dual_word hS _ l0
  have hsl := rd.slots_readTagged_dualTags hD hS l1 W
  rw [hback] at hsl
  have hl2 : (rd.readTagged l1 (dualTags W)).length = L := by
    rw [length_readTagged, length_dualTags, ← hL, length_readTagged]
  have := turnDiag_append_reverse (rd.readTagged l0 W) (rd.readTagged l1 (dualTags W)).reverse
    (by rw [List.length_reverse, hl2, hL]) (posOf_eq_of_slots (by rw [List.map_reverse, hsl, List.reverse_reverse]))
  rw [List.reverse_reverse, hL] at this
  exact this

/-- **The position at a letter of a segment list through a reading depends only on the member of its segment** (as
`posOf_den_segSel_congr`). -/
theorem posOf_den_segSel_congr_reading (ev : AccTerm → rd.M) :
    ∀ (l0 : rd.Lift) (l : List (ℕ × Bool × Bool × ℕ)) (ms ms' : List AccTerm), ms.length = l.length →
      ms'.length = l.length →
      ∀ i, (∀ j < l.length, ((l.map fun s => P.len s.1).take j).sum ≤ i →
          i < ((l.map fun s => P.len s.1).take (j + 1)).sum → ev (ms.getD j .one) = ev (ms'.getD j .one)) →
        RT.posOf (rd.den P l0 ((segSel (R := R₀) l ms).map ev)) i =
          RT.posOf (rd.den P l0 ((segSel (R := R₀) l ms').map ev)) i
  | _, [], ms, ms', h, h', _, _ => by
      rw [List.length_eq_zero_iff.mp h, List.length_eq_zero_iff.mp h']
  | _, _ :: _, [], _, h, _, _, _ => by simp at h
  | _, _ :: _, _ :: _, [], _, h', _, _ => by simp at h'
  | l0, s :: l, m :: ms, m' :: ms', h, h', i, hi => by
      rw [rd.den_segSel_cons P l0 s l m ms ev, rd.den_segSel_cons P l0 s l m' ms' ev]
      have hlen : ∀ x : rd.M, (rd.readWord l0 x (decoWordAt P s.1 s.2.1)).length = P.len s.1 := fun x => by
        rw [length_readWord, length_decoWordAt]
      by_cases hs : i < P.len s.1
      · have h0 := hi 0 (by simp) (by simp) (by simpa using hs)
        simp only [List.getD_cons_zero] at h0
        rw [posOf_append_left _ _ (by rw [hlen]; exact hs), posOf_append_left _ _ (by rw [hlen]; exact hs), h0]
      · obtain ⟨i', rfl⟩ : ∃ i', i = P.len s.1 + i' := ⟨i - P.len s.1, by omega⟩
        conv_lhs => rw [← hlen (ev m), posOf_append_right]
        conv_rhs => rw [← hlen (ev m'), posOf_append_right]
        refine posOf_den_segSel_congr_reading ev _ l ms ms' (by simpa using h) (by simpa using h') i'
          fun j hj h1 h2 => ?_
        have := hi (j + 1) (by simpa using hj) (by simp [List.take_succ_cons]; omega)
          (by simp [List.take_succ_cons]; omega)
        simpa using this

end MemberReading

end CarriedLifts

/-! ## The oracle of a recipe through a reading -/

section FlowReading

variable {R₀ RT : RecordDatum L} (NT : NodeTables RT.signature) (ws : WordProgram) (ra : ℕ → ℕ)
  (cutsAt : ℕ → List (ℕ × ℕ × ℕ × ℕ)) (segs : ℕ → List (ℕ × Bool × Bool × ℕ)) (cw cv : ℕ → List AccTerm)
  (tabV : ℕ → ℕ → ℕ → List AccTerm → List AccTerm → Option (DecoSel R₀ AccTerm)) (rail : Letter → Bool)
  (P : DecoProgram) (PW : ℕ → DecoWord) (X : CompressedExpansion RT.signature)
  (carries : Fin RT.signature.coupons → Bool)
  {d : ℕ} (code : RT.Perms ↪ Fin d) (hr : ∀ a, RT.readerCount a ≤ d) (laws : RT.Laws)
  (letterCup : ∀ a : Letter, OExpr RT.signature [] [X.letterOf a, X.letterOf (dualLetter a)])
  (couponOut : Fin RT.signature.coupons → RT.Perms → SelWord RT → SelWord RT) (isStrip : ℕ → Bool)
  (rd : MemberReading R₀ RT) (Ad : (ℕ → rd.M) → (ℕ → rd.M) → Prop) (lw : ℕ × Bool → rd.Lift)
  (sm : Fin RT.letters → Bool)

end FlowReading

/-! ## The flow through a recipe at one datum -/

section FlowDeco

variable (NT : NodeTables R.signature) (ws : WordProgram) (ra : ℕ → ℕ) (cutsAt : ℕ → List (ℕ × ℕ × ℕ × ℕ))
  (segs : ℕ → List (ℕ × Bool × Bool × ℕ)) (cw cv : ℕ → List AccTerm)
  (tabV : ℕ → ℕ → ℕ → List AccTerm → List AccTerm → Option (DecoSel R AccTerm)) (rail : Letter → Bool)
  (P : DecoProgram) (X : CompressedExpansion R.signature) (carries : Fin R.signature.coupons → Bool)
  {d : ℕ} (code : R.Perms ↪ Fin d) (hr : ∀ a, R.readerCount a ≤ d) (laws : R.Laws)
  (letterCup : ∀ a : Letter, OExpr R.signature [] [X.letterOf a, X.letterOf (dualLetter a)])
  (couponOut : Fin R.signature.coupons → R.Perms → SelWord R → SelWord R) (isStrip : ℕ → Bool) (D : DecoReading R)
  (sm : Fin R.letters → Bool)
  (hws : ∀ a, (P.word a).map Prod.fst = ws.word a) (hlo : D.lo = X.letterOf)

variable (hD : ∀ g t, ((D.selOf g (DecoLetter.dual t)).2 : ℕ) = (D.selOf g t).2)
  (couponLetters : ∀ k g (su : SelWord R), su.letters = R.signature.input k →
    (couponOut k g su).letters = R.signature.output k)
  (hrl : ∀ a, NT.readLetter a = X.letterOf a) (hrs : ∀ a, rail a = true → sm (X.letterOf a) = true)

end FlowDeco


end SymPlGH.Record.Direct
