module

public import SymPlGH.Even.Direct.OwnerLive

/-!
# The strands through the reads of a node

Lemma 14.34 (one start variable per strand, read by the reader at its
start). A read layer passes every letter of the ports of its node: every output letter has as origin the input letter
at its place, or the read variable that reads that letter (`PassLetters`). So every path of links of a node is a path of
links of the node with its reads (`withReads_links`), every read variable is linked to an output letter, and the links
of the leaving letters and of the carried variables pass to the node with its reads (`connAnchored_lift`,
`varsConn_withReads`). A read layer has no turn slot, so all of this holds as well along the links off the cut pairs
of the circles (`withReads_linksF`, `connAnchoredF_lift`, `varsConnF_withReads`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

variable {L : ExactFieldPresentation} {R : RecordDatum L}

section Pass

variable (X : CompressedExpansion R.signature) (ws : WordProgram)
  (letterCup : ∀ a : Letter, OExpr R.signature [] [X.letterOf a, X.letterOf (dualLetter a)])
  (carries : Fin R.signature.coupons → Bool)
  (tabOrig : ℕ → ℕ × Bool → ℕ × Bool → List PosSrc)
  (tabSteps : ℕ → ℕ × Bool → ℕ × Bool → List (PosSrc × PosSrc))

/-- **A layer passing its letters** at the variable offset `vb` and the turn offset `tb`: its output letters are its
input letters, every output letter has as origin the input letter at its place or a variable linked to that input
letter, and every variable of the layer is the origin of an output letter. -/
def PassLetters (c : CExpr R.signature) (vb tb : ℕ) : Prop :=
  outLettersC X ws c = inLettersC X ws c ∧
    (outOrigins X ws letterCup tabOrig c vb tb).length = (outLettersC X ws c).length ∧
    (∀ k < (outLettersC X ws c).length, (outOrigins X ws letterCup tabOrig c vb tb).getD k .occOut = .inp k ∨
      ∃ v, (outOrigins X ws letterCup tabOrig c vb tb).getD k .occOut = .var v ∧
        (PosSrc.var v, PosSrc.inp k) ∈ strandSteps X ws letterCup carries tabOrig tabSteps c vb tb) ∧
    ∀ i < nVars c, ∃ k < (outLettersC X ws c).length,
      (outOrigins X ws letterCup tabOrig c vb tb).getD k .occOut = .var (vb + i)

/-- An identity passes its letters. -/
theorem passLetters_identity (q : ℕ × Bool) (vb tb : ℕ) :
    PassLetters X ws letterCup carries tabOrig tabSteps (.identity q) vb tb := by
  refine ⟨rfl, by simp [outOrigins, outLettersC], fun k hk => Or.inl ?_, fun i hi => ?_⟩
  · simp only [outLettersC, List.length_map] at hk
    simp [outOrigins, List.getD_eq_getElem?_getD, hk]
  · simp [nVars, CExpr.varKinds] at hi

/-- The reader of one letter passes it. -/
theorem passLetters_readComp (q : ℕ × Bool) (a : Fin R.letters) (hq : (portWordAt ws q).map X.letterOf = [a])
    (vb tb : ℕ) :
    PassLetters X ws letterCup carries tabOrig tabSteps (.comp (.identity q) (.read a)) vb tb := by
  have h1 : (portWordAt ws q).length = 1 := by
    have := congrArg List.length hq
    simpa using this
  have hor : occReadNode carries (CExpr.identity q : CExpr R.signature) (.read a) = false := rfl
  have hO : outOrigins X ws letterCup tabOrig (.comp (.identity q) (.read a)) vb tb = [.var vb] := by
    simp [outOrigins, nVars, CExpr.varKinds, PosSrc.through]
  have hS : (PosSrc.var vb, PosSrc.inp 0) ∈
      strandSteps X ws letterCup carries tabOrig tabSteps (.comp (.identity q) (.read a)) vb tb := by
    simp [strandSteps, hor, outOrigins, nVars, CExpr.varKinds, PosSrc.through, h1]
  have hout : (outLettersC X ws (.comp (.identity q) (.read a))).length = 1 := rfl
  refine ⟨by simp [outLettersC, inLettersC, hq], by rw [hO, hout]; rfl, fun k hk => Or.inr ⟨vb, ?_, ?_⟩,
    fun i hi => ⟨0, by rw [hout]; omega, ?_⟩⟩
  · rw [hout] at hk
    obtain rfl : k = 0 := by omega
    rw [hO]
    rfl
  · rw [hout] at hk
    obtain rfl : k = 0 := by omega
    exact hS
  · have hn : nVars (CExpr.comp (CExpr.identity q : CExpr R.signature) (.read a)) = 1 := rfl
    rw [hn] at hi
    obtain rfl : i = 0 := by omega
    rw [hO]
    rfl

/-- A tensor of expressions passing their letters passes its letters. -/
theorem passLetters_tensor (f g : CExpr R.signature) (vb tb : ℕ)
    (hf : PassLetters X ws letterCup carries tabOrig tabSteps f vb tb)
    (hg : PassLetters X ws letterCup carries tabOrig tabSteps g (vb + nVars f) (tb + nTurns X ws letterCup f)) :
    PassLetters X ws letterCup carries tabOrig tabSteps (.tensor f g) vb tb := by
  obtain ⟨fL, fO, fK, fV⟩ := hf
  obtain ⟨gL, gO, gK, gV⟩ := hg
  have hinf : inLen ws f = (outLettersC X ws f).length := by rw [← length_inLettersC X ws f, fL]
  have hO : outOrigins X ws letterCup tabOrig (.tensor f g) vb tb = outOrigins X ws letterCup tabOrig f vb tb ++
      (outOrigins X ws letterCup tabOrig g (vb + nVars f) (tb + nTurns X ws letterCup f)).map
        (PosSrc.shiftInp (inLen ws f)) := rfl
  have hS : strandSteps X ws letterCup carries tabOrig tabSteps (.tensor f g) vb tb =
      strandSteps X ws letterCup carries tabOrig tabSteps f vb tb ++
        (strandSteps X ws letterCup carries tabOrig tabSteps g (vb + nVars f) (tb + nTurns X ws letterCup f)).map
          fun p => (PosSrc.shiftInp (inLen ws f) p.1, PosSrc.shiftInp (inLen ws f) p.2) := rfl
  have hOut : outLettersC X ws (.tensor f g) = outLettersC X ws f ++ outLettersC X ws g := rfl
  refine ⟨by rw [hOut, fL, gL]; rfl, by rw [hO, hOut, List.length_append, List.length_append, List.length_map, fO, gO],
    fun k hk => ?_, fun i hi => ?_⟩
  · rw [hOut, List.length_append] at hk
    rw [hO, getD_append_occOut, fO]
    split_ifs with hkf
    · rcases fK k hkf with h | ⟨v, hv, hs⟩
      · exact Or.inl h
      · exact Or.inr ⟨v, hv, by rw [hS]; exact List.mem_append_left _ hs⟩
    · rw [getD_map_occOut _ rfl]
      rcases gK (k - (outLettersC X ws f).length) (by omega) with h | ⟨v, hv, hs⟩
      · left
        rw [h]
        simp only [PosSrc.shiftInp, hinf, PosSrc.inp.injEq]
        omega
      · right
        refine ⟨v, by rw [hv]; rfl, ?_⟩
        rw [hS]
        refine List.mem_append_right _ (List.mem_map.mpr ⟨_, hs, ?_⟩)
        simp only [PosSrc.shiftInp, hinf, Prod.mk.injEq, PosSrc.inp.injEq, true_and]
        omega
  · have hn : nVars (CExpr.tensor f g) = nVars f + nVars g := by simp [nVars, CExpr.varKinds]
    rw [hn] at hi
    by_cases hif : i < nVars f
    · obtain ⟨k, hk, hv⟩ := fV i hif
      refine ⟨k, by rw [hOut, List.length_append]; omega, ?_⟩
      rw [hO, getD_append_occOut, fO]
      simp only [hk, ↓reduceIte]
      exact hv
    · obtain ⟨k, hk, hv⟩ := gV (i - nVars f) (by omega)
      refine ⟨(outLettersC X ws f).length + k, by rw [hOut, List.length_append]; omega, ?_⟩
      rw [hO, getD_append_occOut, fO]
      simp only [show ¬ ((outLettersC X ws f).length + k < (outLettersC X ws f).length) by omega, ↓reduceIte,
        Nat.add_sub_cancel_left]
      rw [getD_map_occOut _ rfl, hv]
      simp only [PosSrc.shiftInp, PosSrc.var.injEq]
      omega

/-- The reader of a strand start passes the letters of its port word. -/
theorem passLetters_readPiece (a : Fin R.letters) (u : (ℕ × Bool) × (ℕ × Bool) × (ℕ × Bool))
    (hx : (portWordAt ws u.2.1).map X.letterOf = [a]) (vb tb : ℕ) :
    PassLetters X ws letterCup carries tabOrig tabSteps (readPiece a u) vb tb :=
  passLetters_tensor X ws letterCup carries tabOrig tabSteps _ _ vb tb
    (passLetters_identity X ws letterCup carries tabOrig tabSteps _ vb tb)
    (passLetters_tensor X ws letterCup carries tabOrig tabSteps _ _ _ _
      (passLetters_readComp X ws letterCup carries tabOrig tabSteps u.2.1 a hx _ _)
      (passLetters_identity X ws letterCup carries tabOrig tabSteps _ _ _))

/-- A read layer passes the letters of its row. -/
theorem passLetters_readLayer (e0 : ℕ) (addr : ℕ → ℕ) (q0 : ℕ × Bool) (piece : CExpr R.signature)
    (hpiece : ∀ vb tb, PassLetters X ws letterCup carries tabOrig tabSteps piece vb tb) :
    ∀ (row : List (ℕ × Bool)) (vb tb : ℕ),
      PassLetters X ws letterCup carries tabOrig tabSteps (readLayer e0 addr q0 piece row) vb tb
  | [], vb, tb => passLetters_identity X ws letterCup carries tabOrig tabSteps _ vb tb
  | q :: row, vb, tb => by
      rw [readLayer]
      refine passLetters_tensor X ws letterCup carries tabOrig tabSteps _ _ vb tb ?_
        (passLetters_readLayer e0 addr q0 piece hpiece row _ _)
      split_ifs
      · exact hpiece vb tb
      · exact passLetters_identity X ws letterCup carries tabOrig tabSteps _ vb tb

/-- The input letters of a read layer are the letters of its row, when its piece reads the word of its port. -/
theorem inLettersC_readLayer (e0 : ℕ) (addr : ℕ → ℕ) (q0 : ℕ × Bool) (piece : CExpr R.signature)
    (hpiece : inLettersC X ws piece = (portWordAt ws (portAt addr q0)).map X.letterOf) :
    ∀ row : List (ℕ × Bool), inLettersC X ws (readLayer e0 addr q0 piece row) =
      (rowWord ws addr row).map X.letterOf ++ (portWordAt ws (e0, false)).map X.letterOf
  | [] => by simp [readLayer, inLettersC, rowWord]
  | q :: row => by
      rw [readLayer, inLettersC, inLettersC_readLayer e0 addr q0 piece hpiece row]
      simp only [rowWord, List.flatMap_cons, List.map_append, List.append_assoc]
      congr 1
      by_cases h : q = q0
      · subst h
        simp only [↓reduceIte, hpiece]
      · simp only [h, ↓reduceIte]
        rfl

/-- The input letters of a read piece are the letters of its three ports. -/
theorem inLettersC_readPiece (a : Fin R.letters) (u : (ℕ × Bool) × (ℕ × Bool) × (ℕ × Bool)) :
    inLettersC X ws (readPiece a u) =
      (portWordAt ws u.1 ++ (portWordAt ws u.2.1 ++ portWordAt ws u.2.2)).map X.letterOf := by
  simp [readPiece, inLettersC]

/-- A read piece with a one-letter middle has its outputs equal to its inputs. -/
theorem outLettersC_readPiece (a : Fin R.letters) (u : (ℕ × Bool) × (ℕ × Bool) × (ℕ × Bool))
    (hx : (portWordAt ws u.2.1).map X.letterOf = [a]) :
    outLettersC X ws (readPiece a u) = inLettersC X ws (readPiece a u) := by
  simp [readPiece, outLettersC, inLettersC, hx]

/-- A read layer over a piece with outputs equal to inputs has outputs equal to inputs. -/
theorem outLettersC_readLayer (e0 : ℕ) (addr : ℕ → ℕ) (q0 : ℕ × Bool) (piece : CExpr R.signature)
    (hp : outLettersC X ws piece = inLettersC X ws piece) :
    ∀ row : List (ℕ × Bool),
      outLettersC X ws (readLayer e0 addr q0 piece row) = inLettersC X ws (readLayer e0 addr q0 piece row)
  | [] => rfl
  | q :: row => by
      rw [readLayer, outLettersC, inLettersC, outLettersC_readLayer e0 addr q0 piece hp row]
      congr 1
      split_ifs
      · exact hp
      · rfl

/-- A read piece with a one-letter middle is letter typed. -/
theorem letTyped_readPiece (a : Fin R.letters) (u : (ℕ × Bool) × (ℕ × Bool) × (ℕ × Bool))
    (hx : (portWordAt ws u.2.1).map X.letterOf = [a]) :
    LetTyped X ws (readPiece a u) :=
  ⟨trivial, ⟨trivial, trivial, hx⟩, trivial⟩

/-- A read layer over a letter-typed piece is letter typed. -/
theorem letTyped_readLayer (e0 : ℕ) (addr : ℕ → ℕ) (q0 : ℕ × Bool) (piece : CExpr R.signature)
    (hp : LetTyped X ws piece) :
    ∀ row : List (ℕ × Bool), LetTyped X ws (readLayer e0 addr q0 piece row)
  | [] => trivial
  | q :: row => by
      rw [readLayer]
      refine ⟨?_, letTyped_readLayer e0 addr q0 piece hp row⟩
      split_ifs
      · exact hp
      · trivial

/-- **Every path of links off the pairs `free` of an expression is a path of links off the pairs of the expression
followed by a layer passing its letters**, with no turn slot, the output letters read through the layer. -/
theorem eqvGen_comp_pass (free : List ℕ) (c M : CExpr R.signature) (hor : occReadNode carries c M = false)
    (htyp : outLettersC X ws c = inLettersC X ws M)
    (hM : PassLetters X ws letterCup carries tabOrig tabSteps M (nVars c) (nTurns X ws letterCup c))
    (hMt : nTurns X ws letterCup M = 0)
    {a b : PosSrc ⊕ ℕ} (h : Relation.EqvGen (StrandLinkF X ws letterCup carries tabOrig tabSteps free c) a b) :
    Relation.EqvGen (StrandLinkF X ws letterCup carries tabOrig tabSteps free (.comp c M)) a b := by
  have hO : outOrigins X ws letterCup tabOrig (.comp c M) 0 0 =
      (outOrigins X ws letterCup tabOrig M (nVars c) (nTurns X ws letterCup c)).map
        (PosSrc.through (outOrigins X ws letterCup tabOrig c 0 0)) := by
    simp only [outOrigins, Nat.zero_add]
  have hS : strandStepsF X ws letterCup carries tabOrig tabSteps free (.comp c M) 0 0 =
      strandStepsF X ws letterCup carries tabOrig tabSteps free c 0 0 ++
        ((strandSteps X ws letterCup carries tabOrig tabSteps M (nVars c) (nTurns X ws letterCup c)).map fun p =>
          (PosSrc.through (outOrigins X ws letterCup tabOrig c 0 0) p.1,
            PosSrc.through (outOrigins X ws letterCup tabOrig c 0 0) p.2)).filter
          fun p => p.1 ≠ .occOut ∧ p.2 ≠ .occOut := by
    simp only [strandStepsF, hor, Nat.zero_add, Bool.false_eq_true, ↓reduceIte]
    rw [strandStepsF_of_nTurns X ws letterCup carries tabOrig tabSteps free M _ _ hMt]
  obtain ⟨mL, -, mK, -⟩ := hM
  have hout : outLettersC X ws (.comp c M) = outLettersC X ws c := by
    show outLettersC X ws M = outLettersC X ws c
    rw [mL, ← htyp]
  induction h with
  | rel p q hpq =>
      rcases p with a | k <;> rcases q with o | m
      · have hm : (a, o) ∈ strandStepsF X ws letterCup carries tabOrig tabSteps free (.comp c M) 0 0 := by
          rw [hS]
          exact List.mem_append_left _ hpq
        exact .rel _ _ hm
      · exact hpq.elim
      · obtain ⟨hk, ho, e⟩ := hpq
        have hkM : k < (outLettersC X ws M).length := by rw [mL, ← htyp]; exact hk
        rcases mK k hkM with hm | ⟨v, hv, hs⟩
        · refine .rel _ _ ⟨by rw [hout]; exact hk, ho, ?_⟩
          rw [hO, getD_map_occOut _ rfl, hm]
          exact e
        · have h1 : StrandLinkF X ws letterCup carries tabOrig tabSteps free (.comp c M) (.inr k)
              (.inl (.var v)) :=
            ⟨by rw [hout]; exact hk, by simp, by rw [hO, getD_map_occOut _ rfl, hv]; rfl⟩
          have h2 : (PosSrc.var v, o) ∈ strandStepsF X ws letterCup carries tabOrig tabSteps free (.comp c M) 0 0 := by
            rw [hS]
            refine List.mem_append_right _ (List.mem_filter.mpr ⟨List.mem_map.mpr ⟨_, hs, ?_⟩, ?_⟩)
            · simp only [PosSrc.through, e]
            · simp [ho]
          exact .trans _ _ _ (.rel _ _ h1) (.rel _ _ h2)
      · exact hpq.elim
  | refl => exact .refl _
  | symm _ _ _ ih => exact .symm _ _ ih
  | trans _ _ _ _ _ ih₁ ih₂ => exact .trans _ _ _ ih₁ ih₂

/-- **The links off the pairs `free` of a node pass to the node with its reads** (Lemma 14.34): its output letters stay
those of the node, every path of links off the pairs of the node is one of the node with its reads, and every read
variable is linked to an output letter. -/
theorem withReads_linksF (free : List ℕ) (letter : ℕ × Bool → Fin R.letters) (endOf : ℕ → Bool) (e0 : ℕ)
    (addr : ℕ → ℕ) (row : List (ℕ × Bool)) (he0 : portWordAt ws (e0, false) = []) :
    ∀ (pieces : List (StrandStart × (ℕ × ℕ × ℕ))) (c : CExpr R.signature),
      (∀ st ∈ pieces, readPort endOf st ∈ row → ReadCut X ws addr letter endOf st) →
      outLettersC X ws c = (rowWord ws addr row).map X.letterOf →
      outLettersC X ws (withReads letter endOf e0 addr row pieces c) = outLettersC X ws c ∧
        (∀ a b, Relation.EqvGen (StrandLinkF X ws letterCup carries tabOrig tabSteps free c) a b →
          Relation.EqvGen (StrandLinkF X ws letterCup carries tabOrig tabSteps free
            (withReads letter endOf e0 addr row pieces c)) a b) ∧
        ∀ i, nVars c ≤ i → i < nVars (withReads letter endOf e0 addr row pieces c) →
          ∃ k < (outLettersC X ws (withReads letter endOf e0 addr row pieces c)).length,
            Relation.EqvGen (StrandLinkF X ws letterCup carries tabOrig tabSteps free
              (withReads letter endOf e0 addr row pieces c)) (.inl (.var i)) (.inr k)
  | [], c, _, _ => ⟨rfl, fun _ _ h => h, fun i h1 h2 => absurd h2 (by simp only [withReads, List.foldl_nil]; omega)⟩
  | st :: rest, c, hpieces, hout => by
      by_cases hin : readPort endOf st ∈ row
      · obtain ⟨x, hx, hlet, hw⟩ := hpieces st List.mem_cons_self hin
        set M := readLayer e0 addr (readPort endOf st) (readPieceOf letter endOf st) row with hMdef
        have hW : withReads letter endOf e0 addr row (st :: rest) c =
            withReads letter endOf e0 addr row rest (.comp c M) := by
          simp only [withReads, List.foldl_cons, hin, ite_true, hMdef]
        have hxl : (portWordAt ws (readPorts st.2 (endOf st.2.2.1)).2.1).map X.letterOf =
            [letter (st.2.2.1, endOf st.2.2.1)] := by rw [hx, hlet]; rfl
        have hM : ∀ vb tb, PassLetters X ws letterCup carries tabOrig tabSteps M vb tb :=
          passLetters_readLayer X ws letterCup carries tabOrig tabSteps e0 addr _ _
            (passLetters_readPiece X ws letterCup carries tabOrig tabSteps _ _ hxl) row
        have hinM : inLettersC X ws M = (rowWord ws addr row).map X.letterOf := by
          rw [hMdef, inLettersC_readLayer X ws e0 addr _ _ ?_ row, he0, List.map_nil, List.append_nil]
          rw [readPieceOf, inLettersC_readPiece, hx, ← hw]
        have htyp : outLettersC X ws c = inLettersC X ws M := by rw [hout, hinM]
        have hout' : outLettersC X ws (.comp c M) = outLettersC X ws c := by
          show outLettersC X ws M = outLettersC X ws c
          rw [(hM 0 0).1, ← htyp]
        have hor : occReadNode carries c M = false := occReadNode_readLayer carries e0 addr _ _ c row
        obtain ⟨ih1, ih2, ih3⟩ := withReads_linksF free letter endOf e0 addr row he0 rest (.comp c M)
          (fun st' hst' => hpieces st' (List.mem_cons_of_mem _ hst')) (by rw [hout', hout])
        rw [hW]
        have hMt : nTurns X ws letterCup M = 0 :=
          SymPlGH.Evaluation.Odd.Record.nTurns_readLayer X ws letterCup e0 addr _ _ _ row
        refine ⟨by rw [ih1, hout'], fun a b h => ih2 a b (eqvGen_comp_pass X ws letterCup carries tabOrig tabSteps
          free c M hor htyp (hM _ _) hMt h), fun i h1 h2 => ?_⟩
        have hnv : nVars (CExpr.comp c M) = nVars c + nVars M := by simp [nVars, CExpr.varKinds]
        by_cases hi : i < nVars (CExpr.comp c M)
        · obtain ⟨-, -, -, mV⟩ := hM (nVars c) (nTurns X ws letterCup c)
          obtain ⟨k, hk, hv⟩ := mV (i - nVars c) (by omega)
          have hlink : StrandLinkF X ws letterCup carries tabOrig tabSteps free (.comp c M) (.inr k)
              (.inl (.var i)) := by
            refine ⟨by rw [show outLettersC X ws (.comp c M) = outLettersC X ws M from rfl]; exact hk, by simp, ?_⟩
            simp only [outOrigins, Nat.zero_add]
            rw [getD_map_occOut _ rfl, hv]
            simp only [PosSrc.through, PosSrc.var.injEq]
            omega
          refine ⟨k, ?_, ih2 _ _ (.symm _ _ (.rel _ _ hlink))⟩
          rw [ih1]
          exact hk
        · exact ih3 i (by omega) h2
      · have hW : withReads letter endOf e0 addr row (st :: rest) c = withReads letter endOf e0 addr row rest c := by
          simp only [withReads, List.foldl_cons, hin, ite_false]
        rw [hW]
        exact withReads_linksF free letter endOf e0 addr row he0 rest c
          (fun st' hst' => hpieces st' (List.mem_cons_of_mem _ hst')) hout

/-- **The links of a node pass to the node with its reads** (Lemma 14.34): its output letters stay those of the node,
every path of links of the node is one of the node with its reads, and every read variable is linked to an output
letter. -/
theorem withReads_links (letter : ℕ × Bool → Fin R.letters) (endOf : ℕ → Bool) (e0 : ℕ) (addr : ℕ → ℕ)
    (row : List (ℕ × Bool)) (he0 : portWordAt ws (e0, false) = []) (pieces : List (StrandStart × (ℕ × ℕ × ℕ)))
    (c : CExpr R.signature) (hpieces : ∀ st ∈ pieces, readPort endOf st ∈ row → ReadCut X ws addr letter endOf st)
    (hout : outLettersC X ws c = (rowWord ws addr row).map X.letterOf) :
    outLettersC X ws (withReads letter endOf e0 addr row pieces c) = outLettersC X ws c ∧
      (∀ a b, Relation.EqvGen (StrandLink X ws letterCup carries tabOrig tabSteps c) a b →
        Relation.EqvGen (StrandLink X ws letterCup carries tabOrig tabSteps
          (withReads letter endOf e0 addr row pieces c)) a b) ∧
      ∀ i, nVars c ≤ i → i < nVars (withReads letter endOf e0 addr row pieces c) →
        ∃ k < (outLettersC X ws (withReads letter endOf e0 addr row pieces c)).length,
          Relation.EqvGen (StrandLink X ws letterCup carries tabOrig tabSteps
            (withReads letter endOf e0 addr row pieces c)) (.inl (.var i)) (.inr k) := by
  simpa only [strandLinkF_nil] using
    withReads_linksF X ws letterCup carries tabOrig tabSteps [] letter endOf e0 addr row he0 pieces c hpieces hout

/-- Adding reads keeps an expression letter typed. -/
theorem letTyped_withReads (letter : ℕ × Bool → Fin R.letters) (endOf : ℕ → Bool) (e0 : ℕ) (addr : ℕ → ℕ)
    (row : List (ℕ × Bool)) (he0 : portWordAt ws (e0, false) = []) :
    ∀ (pieces : List (StrandStart × (ℕ × ℕ × ℕ))) (c : CExpr R.signature),
      (∀ st ∈ pieces, readPort endOf st ∈ row → ReadCut X ws addr letter endOf st) →
      outLettersC X ws c = (rowWord ws addr row).map X.letterOf → LetTyped X ws c →
      LetTyped X ws (withReads letter endOf e0 addr row pieces c)
  | [], _, _, _, h => h
  | st :: rest, c, hpieces, hout, htc => by
      by_cases hin : readPort endOf st ∈ row
      · obtain ⟨x, hx, hlet, hw⟩ := hpieces st List.mem_cons_self hin
        have hW : withReads letter endOf e0 addr row (st :: rest) c = withReads letter endOf e0 addr row rest
            (.comp c (readLayer e0 addr (readPort endOf st) (readPieceOf letter endOf st) row)) := by
          simp only [withReads, List.foldl_cons, hin, ite_true]
        have hxl : (portWordAt ws (readPorts st.2 (endOf st.2.2.1)).2.1).map X.letterOf =
            [letter (st.2.2.1, endOf st.2.2.1)] := by rw [hx, hlet]; rfl
        have hinM : inLettersC X ws (readLayer e0 addr (readPort endOf st) (readPieceOf letter endOf st) row) =
            (rowWord ws addr row).map X.letterOf := by
          rw [inLettersC_readLayer X ws e0 addr _ _ ?_ row, he0, List.map_nil, List.append_nil]
          rw [readPieceOf, inLettersC_readPiece, hx, ← hw]
        rw [hW]
        refine letTyped_withReads letter endOf e0 addr row he0 rest _
          (fun st' hst' => hpieces st' (List.mem_cons_of_mem _ hst')) ?_
          ⟨htc, letTyped_readLayer X ws e0 addr _ _ (letTyped_readPiece X ws _ _ hxl) row, by rw [hout, hinM]⟩
        show outLettersC X ws (readLayer e0 addr (readPort endOf st) (readPieceOf letter endOf st) row) = _
        rw [outLettersC_readLayer X ws e0 addr (readPort endOf st) (readPieceOf letter endOf st)
          (outLettersC_readPiece X ws _ _ hxl) row, hinM]
      · have hW : withReads letter endOf e0 addr row (st :: rest) c = withReads letter endOf e0 addr row rest c := by
          simp only [withReads, List.foldl_cons, hin, ite_false]
        rw [hW]
        exact letTyped_withReads letter endOf e0 addr row he0 rest c
          (fun st' hst' => hpieces st' (List.mem_cons_of_mem _ hst')) hout htc

/-- **The links off the pairs `free` of the leaving letters pass along a map of paths** keeping the output letters. -/
theorem connAnchoredF_lift (free : List ℕ) (c W : CExpr R.signature) (tags : List (Bool × ℕ)) (starts : List ℕ)
    (hout : outLettersC X ws W = outLettersC X ws c)
    (hlift : ∀ a b, Relation.EqvGen (StrandLinkF X ws letterCup carries tabOrig tabSteps free c) a b →
      Relation.EqvGen (StrandLinkF X ws letterCup carries tabOrig tabSteps free W) a b)
    (h : ConnAnchoredF X ws letterCup carries tabOrig tabSteps free c tags starts) :
    ConnAnchoredF X ws letterCup carries tabOrig tabSteps free W tags starts := by
  intro k hk hkl
  rcases h k hk hkl with h1 | ⟨a, ha, hpath⟩
  · exact Or.inl (by rw [hout]; exact h1)
  · exact Or.inr ⟨a, ha, hlift _ _ hpath⟩

/-- **The carried variables of a node with its reads are linked off the pairs `free`** to output letters or starts:
those of the node by its own links off the pairs, the read variables by the letters they read. -/
theorem varsConnF_withReads (free : List ℕ) (letter : ℕ × Bool → Fin R.letters) (endOf : ℕ → Bool) (e0 : ℕ)
    (addr : ℕ → ℕ) (row : List (ℕ × Bool)) (he0 : portWordAt ws (e0, false) = [])
    (pieces : List (StrandStart × (ℕ × ℕ × ℕ))) (c : CExpr R.signature)
    (hpieces : ∀ st ∈ pieces, readPort endOf st ∈ row → ReadCut X ws addr letter endOf st)
    (hout : outLettersC X ws c = (rowWord ws addr row).map X.letterOf)
    (tags : List (Bool × ℕ)) (htags : tags.length = (outLettersC X ws c).length) (starts vars : List ℕ)
    (hlt : ∀ v ∈ vars, v < nVars (withReads letter endOf e0 addr row pieces c))
    (hinner : ∀ v ∈ vars, v < nVars c →
      ∃ a, ((∃ m, m < tags.length ∧ a = .inr m) ∨ ∃ w ∈ starts, a = .inl (.var w)) ∧
      Relation.EqvGen (StrandLinkF X ws letterCup carries tabOrig tabSteps free c) (.inl (.var v)) a) :
    VarsConnF X ws letterCup carries tabOrig tabSteps free (withReads letter endOf e0 addr row pieces c) tags starts
      vars := by
  obtain ⟨h1, h2, h3⟩ := withReads_linksF X ws letterCup carries tabOrig tabSteps free letter endOf e0 addr row he0
    pieces c hpieces hout
  intro v hv
  by_cases hvc : v < nVars c
  · obtain ⟨a, ha, hpath⟩ := hinner v hv hvc
    exact ⟨a, ha, h2 _ _ hpath⟩
  · obtain ⟨k, hk, hpath⟩ := h3 v (by omega) (hlt v hv)
    exact ⟨.inr k, Or.inl ⟨k, by rw [htags, ← h1]; exact hk, rfl⟩, hpath⟩

end Pass

section Tables

variable {d : ℕ} (code : R.Perms ↪ Fin d) (laws : R.Laws) (X : CompressedExpansion R.signature) (ws : WordProgram)
  (letterCup : ∀ a : Letter, OExpr R.signature [] [X.letterOf a, X.letterOf (dualLetter a)])
  (couponOut : Fin R.signature.coupons → R.Perms → SelWord R → SelWord R)
  (carries : Fin R.signature.coupons → Bool) (isStrip : ℕ → Bool)
  (tabOrig : ℕ → ℕ × Bool → ℕ × Bool → List PosSrc)
  (tabSteps : ℕ → ℕ × Bool → ℕ × Bool → List (PosSrc × PosSrc))

end Tables

/-! ## The read variables read the letters of their decorated letters -/

section Kinds

variable (P : DecoProgram) (D : DecoReading R) (segsQ : ℕ × Bool → List (ℕ × Bool × Bool × ℕ))

/-- **The decorated letter read by a read layer has the read letter**: every entry of the layer refers to a decorated
letter whose datum letter is the letter of the read. -/
theorem layerCarried_refs (q0 : ℕ × Bool) (n : ℕ) (ev : AccTerm → R.Perms) (b : Fin R.letters) (ws : WordProgram)
    (addr : ℕ → ℕ) :
    ∀ (base : ℕ) (row : List (ℕ × Bool)) (mss : List (List AccTerm)),
      List.Forall₂ (fun q (σq : SelWord R) => σq.length = (portWordAt ws (portAt addr q)).length ∧
        (q = q0 → ∃ i, σq[n]? = some ⟨b, i⟩)) row
        (List.zipWith (fun q ms => DecoSel.den P D ((segSel (segsQ q) ms).map ev)) row mss) →
      List.Forall₂ (fun q ms => q = q0 → n < (letterRefs P (segsQ q) ms).length) row mss →
      ∀ e ∈ layerCarried P segsQ q0 n base row mss, ∃ t',
        (decoWordAt P e.2.1.1 e.2.1.2.2)[e.2.1.2.1]? = some t' ∧ D.lo t'.1 = b
  | _, [], [], _, _, e, he => by simp [layerCarried] at he
  | _, [], _ :: _, _, h, _, _ => by cases h
  | _, _ :: _, [], _, h, _, _ => by cases h
  | base, q :: row, ms :: mss, h1, .cons hq hrest, e, he => by
      rw [List.zipWith_cons_cons] at h1
      obtain ⟨hσ, h1'⟩ := List.forall₂_cons.mp h1
      simp only [layerCarried, List.mem_append] at he
      rcases he with he | he
      · by_cases hqr : q = q0
        · subst hqr
          simp only [ite_true, List.mem_singleton] at he
          subst he
          obtain ⟨i, hi⟩ := hσ.2 rfl
          have hn := hq rfl
          have hsel := congrArg (fun L => L[n]?) (letterRefs_sel P D (segsQ q) ms ev)
          simp only [List.getElem?_map, List.getElem?_eq_getElem hn, Option.map_some, hi] at hsel
          have hrr : readRef P (segsQ q) ms n = (letterRefs P (segsQ q) ms)[n] := by
            simp [readRef, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hn]
          simp only [refSel] at hsel
          cases hdw : (decoWordAt P (letterRefs P (segsQ q) ms)[n].2.1
              (letterRefs P (segsQ q) ms)[n].2.2.2)[(letterRefs P (segsQ q) ms)[n].2.2.1]? with
          | none => rw [hdw] at hsel; simp at hsel
          | some t' =>
              rw [hdw] at hsel
              have hS := Option.some.inj (Option.some.inj hsel)
              refine ⟨t', by rw [hrr]; exact hdw, ?_⟩
              have := congrArg Sigma.fst hS
              exact this
        · simp [hqr] at he
      · exact layerCarried_refs q0 n ev b ws addr _ row mss h1' hrest e he

variable (ws : WordProgram) (X : CompressedExpansion R.signature)

/-- **Every read variable of a node reads the letter of its decorated letter** (Lemma 14.34). -/
theorem readsCarried_kinds (letter : ℕ × Bool → Fin R.letters) (endOf : ℕ → Bool) (e0 : ℕ) (addr : ℕ → ℕ)
    (row : List (ℕ × Bool)) (mss : List (List AccTerm)) (ev : AccTerm → R.Perms)
    (hrow : List.Forall₂ (fun q ms => (segsQ q).length = ms.length ∧
      SelWord.letters (DecoSel.den P D ((segSel (segsQ q) ms).map ev)) =
        (portWordAt ws (portAt addr q)).map X.letterOf) row mss) :
    ∀ (pieces : List (StrandStart × (ℕ × ℕ × ℕ))) (c : CExpr R.signature),
      (∀ st ∈ pieces, readPort endOf st ∈ row → ReadCut X ws addr letter endOf st) →
      ∀ e ∈ readsCarried P segsQ ws letter endOf e0 addr row mss pieces c, ∃ t',
        (decoWordAt P e.2.1.1 e.2.1.2.2)[e.2.1.2.1]? = some t' ∧
          (CExpr.varKinds (withReads letter endOf e0 addr row pieces c))[e.2.2]? = some (some (D.lo t'.1))
  | [], _, _, e, he => by simp [readsCarried] at he
  | st :: rest, c, hpieces, e, he => by
      by_cases hin : readPort endOf st ∈ row
      · obtain ⟨x, hx, hlet, hw⟩ := hpieces st List.mem_cons_self hin
        set q0 := readPort endOf st with hq0
        set u := readPorts st.2 (endOf st.2.2.1) with hu
        set b := letter (st.2.2.1, endOf st.2.2.1) with hb
        have hpc : readPieceOf (S := R.signature) letter endOf st = readPiece b u := rfl
        have hW : withReads letter endOf e0 addr row (st :: rest) c = withReads letter endOf e0 addr row rest
            (.comp c (readLayer e0 addr q0 (readPiece b u) row)) := by
          simp only [withReads, List.foldl_cons, ← hq0, hin, ite_true, hpc]
        simp only [readsCarried, ← hq0, ← hu, hin, ite_true, List.mem_append, hpc] at he
        rw [hW]
        rcases he with he | he
        · obtain ⟨h1, h2⟩ := readLayer_ports P segsQ ws D X b (portWordAt ws u.1).length q0
            (portWordAt ws u.1) (portWordAt ws u.2.2) x addr hw.symm rfl hlet.symm ev row mss hrow
          obtain ⟨t', ht', hlo'⟩ := layerCarried_refs P D segsQ q0 _ ev b ws addr _ row mss h1 h2 e he
          refine ⟨t', ht', ?_⟩
          obtain ⟨tail, htail⟩ := varKinds_withReads letter endOf e0 addr row rest
            (.comp c (readLayer e0 addr q0 (readPiece b u) row))
          have hb := layerCarried_vars P segsQ q0 (portWordAt ws u.1).length (nVars c) row mss e he
          have hM : CExpr.varKinds (CExpr.comp c (readLayer e0 addr q0 (readPiece b u) row)) =
              CExpr.varKinds c ++ List.replicate (row.count q0) (some b) := by
            rw [CExpr.varKinds, varKinds_readLayer]
          simp only [nVars] at hb
          rw [htail, hM, List.append_assoc, List.getElem?_append_right (by omega),
            List.getElem?_append_left (by rw [List.length_replicate]; omega), List.getElem?_replicate, hlo']
          simp only [show e.2.2 - (CExpr.varKinds c).length < row.count q0 by omega, ↓reduceIte]
        · exact readsCarried_kinds letter endOf e0 addr row mss ev hrow rest _
            (fun st' hst' => hpieces st' (List.mem_cons_of_mem _ hst')) e he
      · have hW : withReads letter endOf e0 addr row (st :: rest) c = withReads letter endOf e0 addr row rest c := by
          simp only [withReads, List.foldl_cons, hin, ite_false]
        simp only [readsCarried, hin, ite_false] at he
        rw [hW]
        exact readsCarried_kinds letter endOf e0 addr row mss ev hrow rest c
          (fun st' hst' => hpieces st' (List.mem_cons_of_mem _ hst')) e he

end Kinds

end SymPlGH.Record.Direct
