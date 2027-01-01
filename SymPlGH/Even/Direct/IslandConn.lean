module

public import SymPlGH.Even.Direct.StrandTV
public import SymPlGH.Even.Direct.OwnerStarts
public import SymPlGH.Even.Direct.IslandEnlarged

/-!
# The strands of an island owner

Lemmas 14.34 and 14.37. The strands of the compiled enlarged
recipe of an island owner, read from its parts:

* the decoder step of a graft: its decoder is read at its outputs beside the identity of its leg, which the unread cap
  of its strand closes; its output letters are the reader variables of the outputs of the decoder but the leg, and it
  has no turn slot (`decoderStep_links`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

variable {L : ExactFieldPresentation} {R : RecordDatum L}

section Decoder

variable (NT : NodeTables R.signature) (ws : WordProgram) (ra : ℕ → ℕ) (X : CompressedExpansion R.signature)
  (letterCup : ∀ a : Letter, OExpr R.signature [] [X.letterOf a, X.letterOf (dualLetter a)])
  (carries : Fin R.signature.coupons → Bool)
  (tabOrig : ℕ → ℕ × Bool → ℕ × Bool → List PosSrc)
  (tabSteps : ℕ → ℕ × Bool → ℕ × Bool → List (PosSrc × PosSrc))
  (ta : TreeAddrs)

/-- An occurrence expression has no turns. -/
theorem nTurns_occExpr (k : Fin R.signature.coupons) : nTurns X ws letterCup (occExpr (S := R.signature) k) = 0 := by
  simp [occExpr, nTurns, wordCoords]

/-- The output origins of an occurrence expression have one entry per output letter. -/
theorem length_outOrigins_occExpr (k : Fin R.signature.coupons) (vb tb : ℕ) :
    (outOrigins X ws letterCup tabOrig (occExpr (S := R.signature) k) vb tb).length =
      (outLettersC X ws (occExpr (S := R.signature) k)).length := by
  simp [occExpr, outOrigins, outLettersC]

/-- A decoder expression has no turns. -/
theorem nTurns_decoderExpr (k : Fin R.signature.coupons) (r : ℕ) :
    nTurns X ws letterCup (decoderExpr (S := R.signature) k r) = 0 := rfl

/-- The variables of a decoder expression, counted by its inputs and outputs. -/
theorem nVars_decoderExpr (k : Fin R.signature.coupons) (r : ℕ) :
    nVars (decoderExpr (S := R.signature) k r) =
      (R.signature.input k).length + (1 + (R.signature.output k).dropLast.length) := by
  show ((R.signature.input k).map some ++ ([none] ++ ((R.signature.output k).dropLast.map some ++ []))).length = _
  rw [List.append_nil, List.length_append, List.length_append, List.length_map, List.length_map,
    List.length_singleton]

/-- The output origins of a decoder expression have one entry per output letter. -/
theorem length_outOrigins_decoderExpr (k : Fin R.signature.coupons) (r vb tb : ℕ) :
    (outOrigins X ws letterCup tabOrig (decoderExpr (S := R.signature) k r) vb tb).length =
      (outLettersC X ws (decoderExpr (S := R.signature) k r)).length := by
  simp [decoderExpr, outOrigins, outLettersC]

/-- The outputs of a decoder but the leg have the reader variables of its output reader layer as origins. -/
theorem outOrigins_decoderExpr (k : Fin R.signature.coupons) (r vb tb j : ℕ)
    (hj : j < (R.signature.output k).dropLast.length) :
    (outOrigins X ws letterCup tabOrig (decoderExpr (S := R.signature) k r) vb tb).getD j .occOut =
      .var (vb + (R.signature.input k).length + 1 + j) := by
  have hj' : j < (R.signature.output k).length - 1 := by rwa [List.length_dropLast] at hj
  rw [decoderExpr, outOrigins_comp_getD, outOrigins_comp_getD, outOrigins_tensor_left X ws letterCup tabOrig _ _ _ _ j
    (by simp [outOrigins, outLettersC]) (by simpa [outLettersC] using hj)]
  simp [outOrigins, List.getD_eq_getElem?_getD, hj', PosSrc.through, nVars, CExpr.varKinds]

/-- **Two origins of a table joined by its links between turn slots.** -/
def TabConn (l : ℕ) (s t : ℕ × Bool) : PosSrc → PosSrc → Prop :=
  Relation.EqvGen fun a b => a.IsTV ∧ b.IsTV ∧ (a, b) ∈ tabSteps l s t

/-- Shifting the turn of a turn variable keeps it a turn variable. -/
theorem isTV_shiftTurn (tb : ℕ) {o : PosSrc} (h : o.IsTV) : (PosSrc.shiftTurn tb o).IsTV := by
  cases o <;> simp_all [PosSrc.IsTV, PosSrc.shiftTurn]

/-- The output origin of a table at an index is the shifted table origin. -/
theorem outOrigins_table_getD (l : ℕ) (s t : ℕ × Bool) (vb tb m : ℕ) :
    (outOrigins X ws letterCup tabOrig (CExpr.table (S := R.signature) l s t) vb tb).getD m .occOut =
      PosSrc.shiftTurn tb ((tabOrig l s t).getD m .occOut) := by
  simp only [outOrigins]
  exact getD_map_occOut _ rfl _ _

end Decoder

section Leaf

variable (NT : NodeTables R.signature) (ws : WordProgram) (ra : ℕ → ℕ) (X : CompressedExpansion R.signature)
  (letterCup : ∀ a : Letter, OExpr R.signature [] [X.letterOf a, X.letterOf (dualLetter a)])
  (carries : Fin R.signature.coupons → Bool)
  (tabOrig : ℕ → ℕ × Bool → ℕ × Bool → List PosSrc)
  (tabSteps : ℕ → ℕ × Bool → ℕ × Bool → List (PosSrc × PosSrc))
  (ta : TreeAddrs) (ea : EnlargedAddrs) (wsR : WordProgram) (lab : IslandShape → ℕ) (A : ℕ)

end Leaf

/-! ## Anchored outputs and slots -/

section Anchors

variable (X : CompressedExpansion R.signature) (ws : WordProgram)
  (letterCup : ∀ a : Letter, OExpr R.signature [] [X.letterOf a, X.letterOf (dualLetter a)])
  (carries : Fin R.signature.coupons → Bool)
  (tabOrig : ℕ → ℕ × Bool → ℕ × Bool → List PosSrc)
  (tabSteps : ℕ → ℕ × Bool → ℕ × Bool → List (PosSrc × PosSrc))

variable {X ws letterCup carries tabOrig tabSteps}

end Anchors

/-! ## The enlarged branches -/

section Branch

variable (NT : NodeTables R.signature) (ws : WordProgram) (ra : ℕ → ℕ) (X : CompressedExpansion R.signature)
  (letterCup : ∀ a : Letter, OExpr R.signature [] [X.letterOf a, X.letterOf (dualLetter a)])
  (carries : Fin R.signature.coupons → Bool)
  (tabOrig : ℕ → ℕ × Bool → ℕ × Bool → List PosSrc)
  (tabSteps : ℕ → ℕ × Bool → ℕ × Bool → List (PosSrc × PosSrc))
  (ta : TreeAddrs) (ea : EnlargedAddrs) (wsR : WordProgram) (lab : IslandShape → ℕ) (A : ℕ) (fl : ℕ → List Bool)

/-- **The strip `k` of the graft `j` as its links make it** (Lemma 14.37, the read form of the enlarged strip): a
table on the enlarged leg, whose far letters `Y` and their duals `Yᵛ` have turn slots as origins joined two by two by
the bend of the travelling word, every turn slot joined to one of them; the flags `fl` of `Yᵛ` the reversed negated
flags of `Y`. -/
structure StripOK (j k : ℕ) : Prop where
  core : couponExpr NT ws (lab (.sl A (wsR.word (ta.yFirst j k)))) (ra ea.leg) (ra (ea.stripOut j k)) =
    .table (lab (.sl A (wsR.word (ta.yFirst j k)))) (ra ea.leg, false) (ra (ea.stripOut j k), false)
  listOne : NT.listOne (lab (.sl A (wsR.word (ta.yFirst j k)))) = true
  len : (ws.word (ra (ta.yLast j k))).length = (ws.word (ra (ta.yFirst j k))).length
  flen : (fl (ta.yFirst j k)).length = (ws.word (ra (ta.yFirst j k))).length
  flags : fl (ta.yLast j k) = ((fl (ta.yFirst j k)).map not).reverse
  tlen : (tabOrig (lab (.sl A (wsR.word (ta.yFirst j k)))) (ra ea.leg, false) (ra (ea.stripOut j k), false)).length =
    (ws.word (ra (ta.yFirst j k))).length + 3 + (ws.word (ra (ta.yFirst j k))).length
  bend : ∀ m < (ws.word (ra (ta.yFirst j k))).length, ∃ a b,
    (tabOrig (lab (.sl A (wsR.word (ta.yFirst j k)))) (ra ea.leg, false) (ra (ea.stripOut j k), false)).getD m
      .occOut = .turn a ∧
    (tabOrig (lab (.sl A (wsR.word (ta.yFirst j k)))) (ra ea.leg, false) (ra (ea.stripOut j k), false)).getD
      ((ws.word (ra (ta.yFirst j k))).length + 3 + ((ws.word (ra (ta.yFirst j k))).length - 1 - m)) .occOut =
        .turn b ∧
    TabConn tabSteps (lab (.sl A (wsR.word (ta.yFirst j k)))) (ra ea.leg, false) (ra (ea.stripOut j k), false)
      (.turn a) (.turn b)
  slots : ∀ i < nTurns X ws letterCup (CExpr.table (S := R.signature) (lab (.sl A (wsR.word (ta.yFirst j k))))
      (ra ea.leg, false) (ra (ea.stripOut j k), false)),
    ∃ m, (m < (ws.word (ra (ta.yFirst j k))).length ∨
        ((ws.word (ra (ta.yFirst j k))).length + 3 ≤ m ∧
          m < (ws.word (ra (ta.yFirst j k))).length + 3 + (ws.word (ra (ta.yFirst j k))).length)) ∧
      ∃ a, (tabOrig (lab (.sl A (wsR.word (ta.yFirst j k)))) (ra ea.leg, false) (ra (ea.stripOut j k), false)).getD m
          .occOut = .turn a ∧
        TabConn tabSteps (lab (.sl A (wsR.word (ta.yFirst j k)))) (ra ea.leg, false) (ra (ea.stripOut j k), false)
          (.turn i) (.turn a)

/-- **The graft `g` at the index `j` as its links make it** (Lemma 14.37): its decoder an occurrence of empty input
on `Z [A]` read beside the identity of its leg `[A]`, its leaf coupon `dl` in the read form whose output letters are
joined to its input letters, the flags of `Z` of its length, and its strips as `StripOK`. -/
structure GraftOK (j : ℕ) (g : GraftedDecoder) : Prop where
  decL : NT.listOne g.decoder = false
  dec : ∃ kd r, NT.occOf g.decoder (ws.word (ra ta.empty)) (ws.word (ra (ta.decWord j))) = some kd ∧
    decoderLeg NT ws g.decoder (ra (ta.decWord j)) kd = some r ∧
    R.signature.input kd = [] ∧ (R.signature.output kd).length = (ws.word (ra (ta.input j))).length + 1
  core : couponExpr NT ws (lab (.dl A (wsR.word (ta.input j)))) (ra (ea.leafIn j)) (ra (ta.input j)) =
    .table (lab (.dl A (wsR.word (ta.input j)))) (ra (ea.leafIn j), false) (ra (ta.input j), false)
  tlen : (tabOrig (lab (.dl A (wsR.word (ta.input j)))) (ra (ea.leafIn j), false) (ra (ta.input j), false)).length =
    (ws.word (ra (ta.input j))).length
  links1 : ∀ m < (ws.word (ra (ta.input j))).length, ∃ a c,
    (tabOrig (lab (.dl A (wsR.word (ta.input j)))) (ra (ea.leafIn j), false) (ra (ta.input j), false)).getD m
      .occOut = .turn a ∧
    TabConn tabSteps (lab (.dl A (wsR.word (ta.input j)))) (ra (ea.leafIn j), false) (ra (ta.input j), false)
      (.turn a) (.turn c) ∧
    ((.turn c, .inp (m + 1)) ∈
        tabSteps (lab (.dl A (wsR.word (ta.input j)))) (ra (ea.leafIn j), false) (ra (ta.input j), false) ∨
      (.inp (m + 1), .turn c) ∈
        tabSteps (lab (.dl A (wsR.word (ta.input j)))) (ra (ea.leafIn j), false) (ra (ta.input j), false))
  links2 : ∀ i < nTurns X ws letterCup (CExpr.table (S := R.signature) (lab (.dl A (wsR.word (ta.input j))))
      (ra (ea.leafIn j), false) (ra (ta.input j), false)),
    ∃ m < (ws.word (ra (ta.input j))).length, ∃ a,
      (tabOrig (lab (.dl A (wsR.word (ta.input j)))) (ra (ea.leafIn j), false) (ra (ta.input j), false)).getD m
        .occOut = .turn a ∧
      TabConn tabSteps (lab (.dl A (wsR.word (ta.input j)))) (ra (ea.leafIn j), false) (ra (ta.input j), false)
        (.turn i) (.turn a)
  flen : (fl (ta.input j)).length = (ws.word (ra (ta.input j))).length
  strips : ∀ i < g.links.length, StripOK NT ws ra X letterCup tabOrig tabSteps ta ea wsR lab A fl j (0 + i)

end Branch

end SymPlGH.Record.Direct
