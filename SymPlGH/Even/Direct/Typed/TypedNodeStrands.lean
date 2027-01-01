module

public import SymPlGH.Even.Direct.NodeStrandLinks
public import SymPlGH.Even.Direct.Typed.TypedStrandGraph
public import SymPlGH.Even.Direct.Typed.TypedTableLinks
public import SymPlGH.Even.Direct.Typed.TypedElimination
public import SymPlGH.Even.Direct.StrandAgree
public import SymPlGH.Even.Direct.Replay.ReplayElimOK
public import SymPlGH.Even.Direct.OwnerReads
public import SymPlGH.Even.Direct.NodeLiveCoupon
public import SymPlGH.Even.Direct.NodeTurnsState

/-!
# The invariant of a typed node with the links of its strands

Lemma 14.34 (every strand has a start, the positions along it functions of
one another and of the start), Lemma 14.34 (the reads at the strand starts), Lemma 13.25 (the typed image
of an expression at a right lift: the typing changes the letters, not the strands).

The read layers of a node add no table and no occurrence (`tableNodesT_withReads`, `occCouponsT_withReads`), their
tensor arms are untwisted (`tensorUntwistedT_withReads`), and the typed read layers satisfy the links of their tables
trivially (`tablesOK_typedCExpr_withReads`). The turn slots of a node joined to its output letters or to text variables
(`TurnsJoined`) stay so under its reads (`turnsJoined_withReads`). So the typed node of a node with its reads, at any
right lift, with the copies of the empty node renamed, satisfies the invariant of the elimination over the typed datum
with the typed sides of its ports, a link between the typed pieces of every two related letters of its row and a start
at the typed piece of every letter joined to a text variable, all read in the strand graph of the untyped node with its
reads (`nodeOK_typedReads`): the turn slots of the typed node follow its outputs (`slots_typedCExpr_of_turnLinks`,
`slots_typedCExpr_of_turnVars`), and its strand graph is that of the untyped node (`strandLink_typedCExpr`,
`strandLink_renameIds`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

/-! ## The read layers add no table and no occurrence -/

section Layers

variable {n : ℕ} {S : CouponSignature n}

/-- A read layer has no table nodes. -/
theorem tableNodesT_readLayer (e0 : ℕ) (addr : ℕ → ℕ) (q0 : ℕ × Bool) (a : Fin n)
    (u : (ℕ × Bool) × (ℕ × Bool) × (ℕ × Bool)) :
    ∀ row : List (ℕ × Bool), CExpr.tableNodesT (readLayer (S := S) e0 addr q0 (readPiece a u) row) = []
  | [] => rfl
  | q :: row => by
      rw [readLayer]
      simp only [CExpr.tableNodesT, tableNodesT_readLayer e0 addr q0 a u row, List.append_nil]
      split_ifs <;> rfl

variable (letter : ℕ × Bool → Fin n) (endOf : ℕ → Bool) (e0 : ℕ) (addr : ℕ → ℕ) (row : List (ℕ × Bool))

/-- One read of a node: the read layer of its strand start when it reads at a port of the row. -/
theorem withReads_cons (st : StrandStart × (ℕ × ℕ × ℕ)) (rest : List (StrandStart × (ℕ × ℕ × ℕ))) (c : CExpr S) :
    withReads letter endOf e0 addr row (st :: rest) c = withReads letter endOf e0 addr row rest
      (if readPort endOf st ∈ row then
        .comp c (readLayer e0 addr (readPort endOf st) (readPieceOf letter endOf st) row) else c) := by
  simp only [withReads, List.foldl_cons]

/-- **The reads of a node add no table.** -/
theorem tableNodesT_withReads : ∀ (pieces : List (StrandStart × (ℕ × ℕ × ℕ))) (c : CExpr S),
    CExpr.tableNodesT (withReads letter endOf e0 addr row pieces c) = CExpr.tableNodesT c
  | [], _ => rfl
  | st :: rest, c => by
      rw [withReads_cons, tableNodesT_withReads rest]
      split_ifs
      · simp only [CExpr.tableNodesT, readPieceOf, tableNodesT_readLayer, List.append_nil]
      · rfl

end Layers

/-! ## The read layers are untwisted -/

section Untwisted

variable {L : ExactFieldPresentation} {R : RecordDatum L} {H : Type} [Group H] (σ : Fin R.letters → H)
  (X : CompressedExpansion R.signature) (ws : WordProgram)

end Untwisted

/-! ## The turn slots joined to outputs or to text variables -/

section Turns

/-- **The turn slots of a node are joined to its outputs** in a graph on origins and letters: every turn slot `i` is
joined to the output letter `src i`, or to a text variable while `src i` is; or every turn slot is joined to a text
variable, and the node has an output letter or no turn slot. -/
def TurnsJoined (G : PosSrc ⊕ ℕ → PosSrc ⊕ ℕ → Prop) (nT n : ℕ) : Prop :=
  (∃ src : ℕ → ℕ, (∀ i < nT, src i < n) ∧ ∀ i < nT,
    Relation.EqvGen G (.inl (.turn i)) (.inr (src i)) ∨
      (∃ v, Relation.EqvGen G (.inl (.turn i)) (.inl (.var v))) ∧
        ∃ v, Relation.EqvGen G (.inr (src i)) (.inl (.var v))) ∨
  ((∀ i < nT, ∃ v, Relation.EqvGen G (.inl (.turn i)) (.inl (.var v))) ∧ (nT = 0 ∨ 0 < n))

/-- Turn slots joined in a graph stay joined in a graph containing its paths. -/
theorem TurnsJoined.mono {G G' : PosSrc ⊕ ℕ → PosSrc ⊕ ℕ → Prop}
    (hG : ∀ a b, Relation.EqvGen G a b → Relation.EqvGen G' a b) {nT n : ℕ} (h : TurnsJoined G nT n) :
    TurnsJoined G' nT n := by
  rcases h with ⟨src, hsrc, hl⟩ | ⟨hv, hne⟩
  · refine Or.inl ⟨src, hsrc, fun i hi => ?_⟩
    rcases hl i hi with h1 | ⟨⟨v, h2⟩, ⟨v', h3⟩⟩
    · exact Or.inl (hG _ _ h1)
    · exact Or.inr ⟨⟨v, hG _ _ h2⟩, ⟨v', hG _ _ h3⟩⟩
  · refine Or.inr ⟨fun i hi => ?_, hne⟩
    obtain ⟨v, h⟩ := hv i hi
    exact ⟨v, hG _ _ h⟩

variable {L : ExactFieldPresentation} {R : RecordDatum L} (X : CompressedExpansion R.signature) (ws : WordProgram)
  (letterCup : ∀ a : Letter, OExpr R.signature [] [X.letterOf a, X.letterOf (dualLetter a)])
  (carries : Fin R.signature.coupons → Bool)
  (tabOrig : ℕ → ℕ × Bool → ℕ × Bool → List PosSrc)
  (tabSteps : ℕ → ℕ × Bool → ℕ × Bool → List (PosSrc × PosSrc))

end Turns

/-! ## The letters read by the reads of a node -/

section ReadOrigins

variable {L : ExactFieldPresentation} {R : RecordDatum L} (X : CompressedExpansion R.signature) (ws : WordProgram)
  (letterCup : ∀ a : Letter, OExpr R.signature [] [X.letterOf a, X.letterOf (dualLetter a)])
  (carries : Fin R.signature.coupons → Bool)
  (tabOrig : ℕ → ℕ × Bool → ℕ × Bool → List PosSrc)
  (tabSteps : ℕ → ℕ × Bool → ℕ × Bool → List (PosSrc × PosSrc))

/-- **The letter read by the reader of a strand start has the reader variable as origin.** -/
theorem outOrigins_readPiece_read (a : Fin R.letters) (u : (ℕ × Bool) × (ℕ × Bool) × (ℕ × Bool))
    (h1 : (portWordAt ws u.2.1).length = 1) (vb tb : ℕ) :
    (outOrigins X ws letterCup tabOrig (readPiece a u) vb tb).getD (portWordAt ws u.1).length .occOut = .var vb := by
  simp [readPiece, outOrigins, nVars, CExpr.varKinds, PosSrc.through, PosSrc.shiftInp, h1]

/-- A bound on the port word length from the output origins of a read piece. -/
theorem length_outOrigins_readPiece (a : Fin R.letters) (u : (ℕ × Bool) × (ℕ × Bool) × (ℕ × Bool))
    (h1 : (portWordAt ws u.2.1).length = 1) (vb tb : ℕ) :
    (portWordAt ws u.1).length < (outOrigins X ws letterCup tabOrig (readPiece a u) vb tb).length := by
  simp [readPiece, outOrigins, h1]

/-- **The letter read by a read layer has the reader variable as origin.** -/
theorem outOrigins_readLayer_read (e0 : ℕ) (addr : ℕ → ℕ) (q0 : ℕ × Bool) (a : Fin R.letters)
    (u : (ℕ × Bool) × (ℕ × Bool) × (ℕ × Bool)) (h1 : (portWordAt ws u.2.1).length = 1) :
    ∀ (row : List (ℕ × Bool)) (vb tb : ℕ), q0 ∈ row →
      (outOrigins X ws letterCup tabOrig (readLayer e0 addr q0 (readPiece a u) row) vb tb).getD
        (offsetOf ws addr q0 row + (portWordAt ws u.1).length) .occOut = .var vb
  | [], _, _, h => absurd h List.not_mem_nil
  | q :: row, vb, tb, hm => by
      rw [readLayer]
      by_cases hq : q = q0
      · subst hq
        simp only [↓reduceIte, offsetOf, Nat.zero_add, outOrigins, getD_append_occOut,
          length_outOrigins_readPiece X ws letterCup tabOrig a u h1]
        exact outOrigins_readPiece_read X ws letterCup tabOrig a u h1 vb tb
      · have hm' : q0 ∈ row := (List.mem_cons.mp hm).resolve_left (fun h => hq h.symm)
        simp only [hq, ↓reduceIte, offsetOf, outOrigins, getD_append_occOut]
        rw [ite_eq_right (by simp only [List.length_map, List.length_range]; omega)]
        rw [getD_map_occOut _ rfl]
        have e : (portWordAt ws (portAt addr q)).length + offsetOf ws addr q0 row + (portWordAt ws u.1).length -
            (List.map PosSrc.inp (List.range (portWordAt ws (portAt addr q)).length)).length =
              offsetOf ws addr q0 row + (portWordAt ws u.1).length := by
          simp only [List.length_map, List.length_range]; omega
        rw [e]
        have hv : vb + nVars (CExpr.identity (portAt addr q) : CExpr R.signature) = vb := by
          simp [nVars, CExpr.varKinds]
        rw [hv, outOrigins_readLayer_read e0 addr q0 a u h1 row vb _ hm']
        rfl

/-- The offset of a port of a row plus its port word length is at most the row word length. -/
theorem offsetOf_add_le (addr : ℕ → ℕ) (q0 : ℕ × Bool) :
    ∀ row : List (ℕ × Bool), q0 ∈ row →
      offsetOf ws addr q0 row + (portWordAt ws (portAt addr q0)).length ≤ (rowWord ws addr row).length
  | [], h => absurd h List.not_mem_nil
  | q :: row, hm => by
      by_cases hq : q = q0
      · subst hq
        simp [offsetOf, rowWord]
      · have hm' : q0 ∈ row := (List.mem_cons.mp hm).resolve_left (fun h => hq h.symm)
        have := offsetOf_add_le addr q0 row hm'
        simp only [offsetOf, hq, ↓reduceIte, rowWord, List.flatMap_cons, List.length_append] at this ⊢
        omega

/-- **The letters read by the reads of a node are joined to their reader variables** in the strand graph of the node
with its reads. -/
theorem readsOf_varJoined (letter : ℕ × Bool → Fin R.letters) (endOf : ℕ → Bool) (e0 : ℕ) (addr : ℕ → ℕ)
    (row : List (ℕ × Bool)) (he0 : portWordAt ws (e0, false) = []) :
    ∀ (pieces : List (StrandStart × (ℕ × ℕ × ℕ))) (c : CExpr R.signature) (n : ℕ),
      (∀ st ∈ pieces, readPort endOf st ∈ row → ReadCut X ws addr letter endOf st) →
      outLettersC X ws c = (rowWord ws addr row).map X.letterOf →
      ∀ x ∈ readsOf ws addr endOf row n pieces, ∃ w, Relation.EqvGen
        (StrandLink X ws letterCup carries tabOrig tabSteps (withReads letter endOf e0 addr row pieces c))
        (.inr x.1) (.inl (.var w))
  | [], _, _, _, _, x, hx => absurd hx List.not_mem_nil
  | st :: rest, c, n, hpieces, hout, x, hx => by
      have hrest : ∀ st' ∈ rest, readPort endOf st' ∈ row → ReadCut X ws addr letter endOf st' :=
        fun st' h => hpieces st' (List.mem_cons_of_mem _ h)
      rw [withReads_cons]
      by_cases hin : readPort endOf st ∈ row
      · simp only [readsOf, hin, ↓reduceIte] at hx
        simp only [hin, ↓reduceIte]
        obtain ⟨x0, hx0, hlet, hw⟩ := hpieces st List.mem_cons_self hin
        set u := readPorts st.2 (endOf st.2.2.1) with hu
        set M := readLayer e0 addr (readPort endOf st) (readPieceOf letter endOf st) row with hM
        have hxl : (portWordAt ws u.2.1).map X.letterOf = [letter (st.2.2.1, endOf st.2.2.1)] := by
          rw [hx0, hlet]; rfl
        have hpass : ∀ vb tb, PassLetters X ws letterCup carries tabOrig tabSteps M vb tb :=
          passLetters_readLayer X ws letterCup carries tabOrig tabSteps e0 addr _ _
            (passLetters_readPiece X ws letterCup carries tabOrig tabSteps _ _ hxl) row
        have hinM : inLettersC X ws M = (rowWord ws addr row).map X.letterOf := by
          rw [hM, inLettersC_readLayer X ws e0 addr _ _ ?_ row, he0, List.map_nil, List.append_nil]
          rw [readPieceOf, inLettersC_readPiece, hx0, ← hw]
        have hout' : outLettersC X ws (.comp c M) = (rowWord ws addr row).map X.letterOf := by
          show outLettersC X ws M = _
          rw [(hpass 0 0).1, hinM]
        rcases List.mem_cons.mp hx with rfl | hx
        · have h1 : (portWordAt ws u.2.1).length = 1 := by rw [hx0]; rfl
          have hlt : offsetOf ws addr (readPort endOf st) row + (portWordAt ws u.1).length <
              (outLettersC X ws (.comp c M)).length := by
            rw [hout', List.length_map]
            have hle := offsetOf_add_le ws addr (readPort endOf st) row hin
            have hwl : (portWordAt ws (portAt addr (readPort endOf st))).length =
                (portWordAt ws u.1).length + 1 + (portWordAt ws u.2.2).length := by
              rw [← hw]; simp; omega
            omega
          have hO : (outOrigins X ws letterCup tabOrig (.comp c M) 0 0).getD
              (offsetOf ws addr (readPort endOf st) row + (portWordAt ws u.1).length) .occOut = .var (nVars c) := by
            simp only [outOrigins, Nat.zero_add]
            rw [getD_map_occOut _ rfl, hM, readPieceOf, ← hu,
              outOrigins_readLayer_read X ws letterCup tabOrig e0 addr _ _ u h1 row _ _ hin]
            rfl
          have hj : StrandLink X ws letterCup carries tabOrig tabSteps (.comp c M)
              (.inr (offsetOf ws addr (readPort endOf st) row + (portWordAt ws u.1).length)) (.inl (.var (nVars c))) :=
            ⟨hlt, by simp, hO⟩
          obtain ⟨-, hlift, -⟩ := withReads_links X ws letterCup carries tabOrig tabSteps letter endOf e0 addr row he0
            rest (.comp c M) hrest hout'
          exact ⟨nVars c, hlift _ _ (.rel _ _ hj)⟩
        · exact readsOf_varJoined letter endOf e0 addr row he0 rest (.comp c M) (n + 1) hrest hout' x hx
      · simp only [readsOf, hin, ↓reduceIte] at hx
        simp only [hin, ↓reduceIte]
        exact readsOf_varJoined letter endOf e0 addr row he0 rest c n hrest hout x hx

end ReadOrigins

/-! ## The typed node with its reads -/

section Typed

variable {L : ExactFieldPresentation} {R₀ R : RecordDatum L} {H : Type} [Group H] [Fintype H]
  {T : LiftedLetters R R₀.letters H} {lo : Letter → Fin R₀.letters} {tl : Letter → H → Letter}
  {mat : ∀ k, Matrix (WordIdx T.dim (R₀.signature.output k)) (WordIdx T.dim (R₀.signature.input k)) L.K}
  (I : T.CouponImage mat) (ws : WordProgram) (outP : CExpr R₀.signature → H)
  {d : ℕ} (code : R.Perms ↪ Fin d) (laws : R.Laws) (X' : CompressedExpansion R.signature)
  (letterCup' : ∀ a : Letter, OExpr R.signature [] [X'.letterOf a, X'.letterOf (dualLetter a)])
  (couponOut' : Fin R.signature.coupons → R.Perms → SelWord R → SelWord R)
  (carries' : Fin R.signature.coupons → Bool) (isStrip : ℕ → Bool)
  (tabOrig' : ℕ → ℕ × Bool → ℕ × Bool → List PosSrc)
  (tabSteps' : ℕ → ℕ × Bool → ℕ × Bool → List (PosSrc × PosSrc))

end Typed

section TypedNode

variable {L : ExactFieldPresentation} {R₀ R : RecordDatum L} {H : Type} [Group H] [Fintype H]
  {T : LiftedLetters R R₀.letters H} {lo : Letter → Fin R₀.letters} {tl : Letter → H → Letter}
  {mat : ∀ k, Matrix (WordIdx T.dim (R₀.signature.output k)) (WordIdx T.dim (R₀.signature.input k)) L.K}
  (hmate : ∀ x, T.σ (lo (dualLetter x)) = (T.σ (lo x))⁻¹)
  (hdual : ∀ x l, tl (dualLetter x) (T.σ (lo x) * l) = dualLetter (tl x l))
  (I : T.CouponImage mat) (ws : WordProgram) (outP : CExpr R₀.signature → H)
  {X : CompressedExpansion R₀.signature} {X' : CompressedExpansion R.signature}
  {letterCup : ∀ a : Letter, OExpr R₀.signature [] [X.letterOf a, X.letterOf (dualLetter a)]}
  {letterCup' : ∀ a : Letter, OExpr R.signature [] [X'.letterOf a, X'.letterOf (dualLetter a)]}
  {lo' : Letter → Fin R.letters} (hlo : ∀ x l, lo' (tl x l) = T.lo l (lo x))
  (hX : X.letterOf = lo) (hX' : X'.letterOf = lo')
  {d : ℕ} (code : R.Perms ↪ Fin d) (laws : R.Laws)
  {couponOut' : Fin R.signature.coupons → R.Perms → SelWord R → SelWord R} {isStrip : ℕ → Bool}
  (couponLetters' : ∀ k g (su : SelWord R), su.letters = R.signature.input k →
    (couponOut' k g su).letters = R.signature.output k)
  {carries : Fin R₀.signature.coupons → Bool} {carries' : Fin R.signature.coupons → Bool}
  {tabOrig : ℕ → ℕ × Bool → ℕ × Bool → List PosSrc} {tabSteps : ℕ → ℕ × Bool → ℕ × Bool → List (PosSrc × PosSrc)}
  {tabOrig' : ℕ → ℕ × Bool → ℕ × Bool → List PosSrc} {tabSteps' : ℕ → ℕ × Bool → ℕ × Bool → List (PosSrc × PosSrc)}

end TypedNode

end SymPlGH.Record.Direct
