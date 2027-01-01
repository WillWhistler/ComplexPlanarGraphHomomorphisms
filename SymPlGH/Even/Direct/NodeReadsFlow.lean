module

public import SymPlGH.Even.Direct.NodeRunFlow
public import SymPlGH.Even.Direct.StrandCompatCuts
public import SymPlGH.Even.Direct.MemberReadingSegs

/-!
# The reads at the strand starts of a node

See Section 14. The reads of a node (`withReads`) follow
its state by one read layer for every strand start whose ribbon the node reads as stored. A read layer is the
identity on every port and reads one letter of the port `q0`: when its read variable holds the position of
that letter, the layer carries its input unchanged and is compatible (`flowC_readLayer`). The read variables are the
carried positions of the node at the decorated letters they read (`layerCarried`, `readsCarried`): the letter at the
position of the read in the decorated word of the segments of the port, under the member of its run.

The ports are read through a reading of the members (`MemberReading`; Lemmas 14.24 and 14.37), every port from
its lift: the letter at a position of the selected word of a segment list is the decorated letter listed there by
`letterRefs`, read at the lift after the letters before it (`MemberReading.getElem?_den_segSel_reading`), and a read
variable holds the slot of its letter at the lift of the read of its port (`MemberReading.readLiftAt`,
`MemberReading.readsCarriedL`).

* `flowC_readPiece`, `flowC_readLayer`: a read piece and a read layer keep their input;
* `layerCarried`, `readsCarried`: the carried positions of the read layers;
* `readsAt_of_layerCarried`, `readLayer_portsR`: the read variables and the read letters of a layer through a reading;
  `readLayer_ports` at one datum;
* `oracleFitsW_withReads`: the reads of a node keep its oracle fit, over any algebra of selected words;
* `flowC_withReads`: the reads of a node keep its compatibility off any cut pairs and its carried positions, through a
  reading.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

variable {L : ExactFieldPresentation} {R : RecordDatum L}

section Reads

variable {d : ℕ} (code : R.Perms ↪ Fin d) (laws : R.Laws) (X : CompressedExpansion R.signature) (ws : WordProgram)
  (letterCup : ∀ a : Letter, OExpr R.signature [] [X.letterOf a, X.letterOf (dualLetter a)])
  (couponOut : Fin R.signature.coupons → R.Perms → SelWord R → SelWord R)
  (carries : Fin R.signature.coupons → Bool) (isStrip : ℕ → Bool)

/-- A read layer has one variable per occurrence of the start port in the row. -/
theorem nVars_readLayer_count (e0 : ℕ) (addr : ℕ → ℕ) (q0 : ℕ × Bool) (b : Fin R.letters)
    (u : (ℕ × Bool) × (ℕ × Bool) × (ℕ × Bool)) :
    ∀ row : List (ℕ × Bool),
      nVars (readLayer (S := R.signature) e0 addr q0 (readPiece b u) row) = row.count q0
  | [] => rfl
  | q :: row => by
      have ih := nVars_readLayer_count e0 addr q0 b u row
      simp only [nVars] at ih
      simp only [readLayer, nVars, CExpr.varKinds, List.length_append, ih, List.count_cons]
      by_cases h : q = q0
      · subst h
        simp [readPiece, CExpr.varKinds]
        omega
      · simp [h, CExpr.varKinds]

variable {A : SelAlg R} (hr : ∀ a, R.readerCount a ≤ d)

end Reads

/-! ## The carried positions of the reads -/

section ReadsCarried

variable (P : DecoProgram) (segsQ : ℕ × Bool → List (ℕ × Bool × Bool × ℕ))

/-- The decorated letter read at the position `n` of a port: the letter of the decorated word of its segments under
the members of its runs. -/
def readRef (l : List (ℕ × Bool × Bool × ℕ)) (ms : List AccTerm) (n : ℕ) : AccTerm × (ℕ × ℕ × Bool) :=
  (letterRefs P l ms).getD n (.one, (0, 0, false))

/-- **The carried positions of a read layer**: at every port `q0` of the row, its read variable at the
decorated letter read at `n` of the port. -/
def layerCarried (q0 : ℕ × Bool) (n : ℕ) :
    ℕ → List (ℕ × Bool) → List (List AccTerm) → List (AccTerm × (ℕ × ℕ × Bool) × ℕ)
  | _, [], _ => []
  | _, _ :: _, [] => []
  | base, q :: row, ms :: mss =>
      (if q = q0 then [((readRef P (segsQ q) ms n).1, (readRef P (segsQ q) ms n).2, base)] else []) ++
        layerCarried q0 n (base + if q = q0 then 1 else 0) row mss

variable (ws : WordProgram)

/-- **The carried positions of the reads of a node**: those of its read layers, one after the other. -/
def readsCarried (letter : ℕ × Bool → Fin R.letters) (endOf : ℕ → Bool) (e0 : ℕ) (addr : ℕ → ℕ)
    (row : List (ℕ × Bool)) (mss : List (List AccTerm)) : List (StrandStart × (ℕ × ℕ × ℕ)) → CExpr R.signature →
      List (AccTerm × (ℕ × ℕ × Bool) × ℕ)
  | [], _ => []
  | st :: rest, c =>
      if readPort endOf st ∈ row then
        layerCarried P segsQ (readPort endOf st) (portWordAt ws (readPorts st.2 (endOf st.2.2.1)).1).length
            (nVars c) row mss ++
          readsCarried letter endOf e0 addr row mss rest
            (.comp c (readLayer e0 addr (readPort endOf st) (readPieceOf letter endOf st) row))
      else readsCarried letter endOf e0 addr row mss rest c

end ReadsCarried

/-! ## The reads through a reading of the members -/

section ReadsReading

variable (P : DecoProgram)

/-- The decorated letters of a segment list, segment by segment. -/
theorem letterRefs_cons (s : ℕ × Bool × Bool × ℕ) (l : List (ℕ × Bool × Bool × ℕ)) (m : AccTerm)
    (ms : List AccTerm) :
    letterRefs P (s :: l) (m :: ms) =
      (List.range (P.len s.1)).map (fun i => (m, (s.1, i, s.2.1))) ++ letterRefs P l ms := by
  simp [letterRefs]

variable {R₀ : RecordDatum L} (rd : MemberReading R₀ R)

namespace MemberReading

/-- **A word read from a lift, letter by letter**: every letter at the lift after the letters before it. -/
theorem getElem_readWord (l0 : rd.Lift) (x : rd.M) (w : DecoWord) (j : ℕ) (hj : j < (rd.readWord l0 x w).length) :
    (rd.readWord l0 x w)[j] = rd.sel (rd.after l0 (((w.take j).map Prod.fst).map rd.lo)) x
      (w[j]'(by rw [length_readWord] at hj; exact hj)) := by
  induction w generalizing l0 j with
  | nil => simp [readWord] at hj
  | cons t w ih =>
      cases j with
      | zero => rfl
      | succ j =>
          simp only [readWord, List.getElem_cons_succ, List.take_succ_cons, List.map_cons, after]
          exact ih _ j (by simpa [readWord] using hj)

/-- **The decorated letters of a segment list count the letters of its selected word read from a lift.** -/
theorem length_letterRefs_reading (ev : AccTerm → rd.M) :
    ∀ (l0 : rd.Lift) (l : List (ℕ × Bool × Bool × ℕ)) (ms : List AccTerm),
      (letterRefs P l ms).length = (rd.den P l0 ((segSel (R := R₀) l ms).map ev)).length
  | _, [], _ => rfl
  | _, _ :: _, [] => rfl
  | l0, s :: l, m :: ms => by
      rw [rd.den_segSel_cons P l0 s l m ms ev, List.length_append, length_readWord, length_decoWordAt,
        letterRefs_cons, List.length_append,
        length_letterRefs_reading ev (rd.after l0 (((decoWordAt P s.1 s.2.1).map Prod.fst).map rd.lo)) l ms]
      simp

/-- **The letter at a position of the selected word of a segment list read from a lift**: the decorated letter that
`letterRefs` lists at the position, under its member, read at the lift after the letters before it. -/
theorem getElem?_den_segSel_reading (ev : AccTerm → rd.M) :
    ∀ (l0 : rd.Lift) (l : List (ℕ × Bool × Bool × ℕ)) (ms : List AccTerm) (n : ℕ)
      (hn : n < (letterRefs P l ms).length),
      (rd.den P l0 ((segSel (R := R₀) l ms).map ev))[n]? =
        ((decoWordAt P (letterRefs P l ms)[n].2.1 (letterRefs P l ms)[n].2.2.2)[(letterRefs P l ms)[n].2.2.1]?).map
          (rd.sel (rd.after l0 ((((segDecoWord P l).take n).map Prod.fst).map rd.lo)) (ev (letterRefs P l ms)[n].1))
  | _, [], _, _, hn => by simp [letterRefs] at hn
  | _, _ :: _, [], _, hn => by simp [letterRefs] at hn
  | l0, s :: l, m :: ms, n, hn => by
      have hw : (rd.readWord l0 (ev m) (decoWordAt P s.1 s.2.1)).length = P.len s.1 := by
        rw [length_readWord, length_decoWordAt]
      have hseg : segDecoWord P (s :: l) = decoWordAt P s.1 s.2.1 ++ segDecoWord P l := by
        simp [segDecoWord]
      have hA := letterRefs_cons P s l m ms
      rw [rd.den_segSel_cons P l0 s l m ms ev]
      by_cases hlt : n < P.len s.1
      · have hR : (letterRefs P (s :: l) (m :: ms))[n] = (m, (s.1, n, s.2.1)) := by
          simp only [hA]
          rw [List.getElem_append_left (by simpa using hlt)]
          simp
        have hjw : n < (decoWordAt P s.1 s.2.1).length := by rw [length_decoWordAt]; exact hlt
        rw [hR, List.getElem?_append_left (by rw [hw]; exact hlt), List.getElem?_eq_getElem (by rw [hw]; exact hlt),
          getElem_readWord, List.getElem?_eq_getElem hjw, Option.map_some, hseg,
          List.take_append_of_le_length (by omega)]
      · have hge : P.len s.1 ≤ n := by omega
        have hn' : n - P.len s.1 < (letterRefs P l ms).length := by
          rw [hA] at hn
          simp only [List.length_append, List.length_map, List.length_range] at hn
          omega
        have hR : (letterRefs P (s :: l) (m :: ms))[n] = (letterRefs P l ms)[n - P.len s.1] := by
          simp only [hA]
          rw [List.getElem_append_right (by simpa using hge)]
          simp
        rw [hR, List.getElem?_append_right (by rw [hw]; exact hge), hw,
          getElem?_den_segSel_reading ev _ l ms (n - P.len s.1) hn', hseg, List.take_append, length_decoWordAt,
          List.take_of_length_le (l := decoWordAt P s.1 s.2.1) (by rw [length_decoWordAt]; exact hge),
          List.map_append, List.map_append, after_append]

variable (segsQ : ℕ × Bool → List (ℕ × Bool × Bool × ℕ)) (pl : ℕ × Bool → rd.Lift) (ws : WordProgram)

/-- **The lifts `cl` gives the carried positions read the slots of their lifts** (Lemmas 14.34 and 14.36, read at the
lifts of Lemmas 14.24 and 14.37): at every carried position of `L`, its decorated letter, under its member, has one slot
at the lift `cl` gives it and at the lift of the position. -/
def SlotLinks (cl : ℕ × ℕ × Bool → rd.M → rd.Lift) (ev : AccTerm → rd.M)
    (L : List ((AccTerm × (ℕ × ℕ × Bool) × ℕ) × rd.Lift)) : Prop :=
  ∀ p ∈ L, ∀ t', (decoWordAt P p.1.2.1.1 p.1.2.1.2.2)[p.1.2.1.2.1]? = some t' →
    ((rd.sel (cl p.1.2.1 (ev p.1.1)) (ev p.1.1) t').2 : ℕ) = (rd.sel p.2 (ev p.1.1) t').2

end MemberReading

variable (segsQ : ℕ × Bool → List (ℕ × Bool × Bool × ℕ)) (pl : ℕ × Bool → rd.Lift)

/-- **The ports of a row carry the letters read by a read layer** through a reading (as `readLayer_ports`): every
port read from its lift. -/
theorem readLayer_portsR (ws : WordProgram) (X : CompressedExpansion R.signature) (b : Fin R.letters) (n : ℕ)
    (q0 : ℕ × Bool) (W₁ W₃ : Word) (x : Letter) (addr : ℕ → ℕ)
    (hword : portWordAt ws (portAt addr q0) = W₁ ++ ([x] ++ W₃)) (hn : W₁.length = n) (hb : X.letterOf x = b)
    (ev : AccTerm → rd.M) :
    ∀ (row : List (ℕ × Bool)) (mss : List (List AccTerm)),
      List.Forall₂ (fun q ms => (segsQ q).length = ms.length ∧
        SelWord.letters (rd.den P (pl q) ((segSel (R := R₀) (segsQ q) ms).map ev)) =
          (portWordAt ws (portAt addr q)).map X.letterOf) row mss →
      List.Forall₂ (fun q σq => σq.length = (portWordAt ws (portAt addr q)).length ∧
          (q = q0 → ∃ i, σq[n]? = some ⟨b, i⟩)) row
        (List.zipWith (fun q ms => rd.den P (pl q) ((segSel (R := R₀) (segsQ q) ms).map ev)) row mss) ∧
      List.Forall₂ (fun q ms => q = q0 → n < (letterRefs P (segsQ q) ms).length) row mss
  | [], [], .nil => ⟨.nil, .nil⟩
  | q :: row, ms :: mss, .cons ⟨_, hlet⟩ hrest => by
      obtain ⟨ih1, ih2⟩ := readLayer_portsR ws X b n q0 W₁ W₃ x addr hword hn hb ev row mss hrest
      have hlen : (rd.den P (pl q) ((segSel (R := R₀) (segsQ q) ms).map ev)).length =
          (portWordAt ws (portAt addr q)).length := by
        have := congrArg List.length hlet
        simpa using this
      have hpw : q = q0 → portWordAt ws (portAt addr q) = W₁ ++ ([x] ++ W₃) := by
        intro hqr
        subst hqr
        exact hword
      refine ⟨.cons ⟨hlen, fun hqr => ?_⟩ ih1, .cons (fun hqr => ?_) ih2⟩
      · have hn' : n < (rd.den P (pl q) ((segSel (R := R₀) (segsQ q) ms).map ev)).length := by
          rw [hlen, hpw hqr]; simp; omega
        have hl := congrArg (fun L => L[n]?) hlet
        simp only [List.getElem?_map, hpw hqr] at hl
        rw [show (W₁ ++ ([x] ++ W₃))[n]? = some x by
          rw [List.getElem?_append_right (by omega), show n - W₁.length = 0 by omega]; rfl] at hl
        rw [List.getElem?_eq_getElem hn'] at hl ⊢
        generalize (rd.den P (pl q) ((segSel (R := R₀) (segsQ q) ms).map ev))[n] = s at hl ⊢
        obtain ⟨b', i⟩ := s
        simp only [Option.map_some, Option.some.injEq] at hl
        subst hl
        subst hb
        exact ⟨i, rfl⟩
      · rw [rd.length_letterRefs_reading P ev (pl q), hlen, hpw hqr]
        simp
        omega

end ReadsReading

/-! ## The letters read by a read layer at one datum -/

section ReadsDeco

variable (P : DecoProgram) (segsQ : ℕ × Bool → List (ℕ × Bool × Bool × ℕ)) (ws : WordProgram) (D : DecoReading R)
  (X : CompressedExpansion R.signature)

/-- **The ports of a row carry the letters read by a read layer**: when the selected word of every port has the letters
of its word, the port `q0` has the read letter at the position of the read. -/
theorem readLayer_ports (b : Fin R.letters) (n : ℕ) (q0 : ℕ × Bool) (W₁ W₃ : Word) (x : Letter) (addr : ℕ → ℕ)
    (hword : portWordAt ws (portAt addr q0) = W₁ ++ ([x] ++ W₃)) (hn : W₁.length = n) (hb : X.letterOf x = b)
    (ev : AccTerm → R.Perms) :
    ∀ (row : List (ℕ × Bool)) (mss : List (List AccTerm)),
      List.Forall₂ (fun q ms => (segsQ q).length = ms.length ∧
        SelWord.letters (DecoSel.den P D ((segSel (segsQ q) ms).map ev)) =
          (portWordAt ws (portAt addr q)).map X.letterOf) row mss →
      List.Forall₂ (fun q σq => σq.length = (portWordAt ws (portAt addr q)).length ∧
          (q = q0 → ∃ i, σq[n]? = some ⟨b, i⟩)) row
        (List.zipWith (fun q ms => DecoSel.den P D ((segSel (segsQ q) ms).map ev)) row mss) ∧
      List.Forall₂ (fun q ms => q = q0 → n < (letterRefs P (segsQ q) ms).length) row mss := by
  intro row mss hrow
  have h := readLayer_portsR P (decoMemberReading D) segsQ (fun _ => ()) ws X b n q0 W₁ W₃ x addr hword hn hb ev row
    mss (by simpa only [den_decoMemberReading] using hrow)
  simpa only [den_decoMemberReading] using h

end ReadsDeco

/-! ## The reads of a node -/

section WithReads

variable {d : ℕ} (code : R.Perms ↪ Fin d) (hr : ∀ a, R.readerCount a ≤ d) (laws : R.Laws)
  (X : CompressedExpansion R.signature) (ws : WordProgram)
  (letterCup : ∀ a : Letter, OExpr R.signature [] [X.letterOf a, X.letterOf (dualLetter a)])
  (couponOut : Fin R.signature.coupons → R.Perms → SelWord R → SelWord R)
  (carries : Fin R.signature.coupons → Bool) (isStrip : ℕ → Bool)

/-- Adding reads does not decrease the number of variables. -/
theorem nVars_le_withReads (letter : ℕ × Bool → Fin R.letters) (endOf : ℕ → Bool) (e0 : ℕ) (addr : ℕ → ℕ)
    (row : List (ℕ × Bool)) :
    ∀ (pieces : List (StrandStart × (ℕ × ℕ × ℕ))) (c : CExpr R.signature),
      nVars c ≤ nVars (withReads letter endOf e0 addr row pieces c)
  | [], _ => le_rfl
  | st :: rest, c => by
      have ih := nVars_le_withReads letter endOf e0 addr row rest
        (if readPort endOf st ∈ row then
          .comp c (readLayer e0 addr (readPort endOf st) (readPieceOf letter endOf st) row) else c)
      refine le_trans ?_ ih
      split_ifs
      · simp [nVars, CExpr.varKinds]
      · exact le_rfl

/-- A read layer is not an occurrence read node. -/
theorem occReadNode_readLayer (e0 : ℕ) (addr : ℕ → ℕ) (q0 : ℕ × Bool) (piece : CExpr R.signature)
    (c : CExpr R.signature) (row : List (ℕ × Bool)) :
    occReadNode carries c (readLayer e0 addr q0 piece row) = false := by
  rcases row with _ | ⟨q, row⟩ <;> cases c <;> rfl

/-- A read layer of read pieces is not the output of a decoder. -/
theorem occReadLeg_readLayer (e0 : ℕ) (addr : ℕ → ℕ) (q0 : ℕ × Bool) (a : Fin R.letters)
    (u : (ℕ × Bool) × (ℕ × Bool) × (ℕ × Bool)) (c : CExpr R.signature) (row : List (ℕ × Bool)) :
    occReadLeg carries c (readLayer e0 addr q0 (readPiece a u) row) = false := by
  rcases row with _ | ⟨q, row⟩
  · cases c <;> rfl
  · exact occReadLeg_tensor c _ _ fun ls => by split_ifs <;> simp [readPiece]

/-- A read layer is not an occurrence read leg. -/
theorem occReadLeg_readLayer_of (e0 : ℕ) (addr : ℕ → ℕ) (letter : ℕ × Bool → Fin R.letters)
    (endOf : ℕ → Bool) (st : StrandStart × (ℕ × ℕ × ℕ)) (c : CExpr R.signature) (row : List (ℕ × Bool)) :
    occReadLeg carries c (readLayer e0 addr (readPort endOf st) (readPieceOf letter endOf st) row) = false :=
  occReadLeg_readLayer carries e0 addr _ _ _ c row

variable {A : SelAlg R}

variable {R₀ : RecordDatum L} (P : DecoProgram) (rd : MemberReading R₀ R)
  (segsQ : ℕ × Bool → List (ℕ × Bool × Bool × ℕ)) (pl : ℕ × Bool → rd.Lift)

end WithReads

end SymPlGH.Record.Direct
