module

public import SymPlGH.Even.Direct.Replay.ReplayOracleCompat

/-!
# The invariant of the instrumented elimination

Lemmas 14.23, 14.34 and 14.37. An instrumented state is in order
(`ElimStateOK`) when the oracle of its word nodes fits at every value of its leaves and frames, and, at every reading of
its variables at which its carried positions hold, the turn tuple read from it is compatible and the carried positions
at its ports are those of the decorated words of its runs under their members. The fit asks nothing of the reading:
it is a clause of its own (`ElimFitOK`), kept by the tensor product from the fits of the factors alone
(`fitOK_tensorW`). The tensor product keeps the invariant (`stateOK_tensorW`).

The invariant is stated through a reading of the members (`MemberReading`; Lemmas 14.24 and 14.37: the lift is carried
at each occurrence). The oracle value at a key
is read by the reader of its word node (`wordLiftAt`, `MemberReading.nodeOR`; a word node read from its lift `l` has
the reader `rd.den P l`), a row port by port from the lifts of its ports (`MemberReading.rowDen`), and a carried
position at a carried lift (`CarriedSlotsR`, `CarriedPairsR`). The
invariant is `ElimStateOKR`, with the fit `ElimFitOKR`, at the leaves and frames of an admissibility predicate; the
tensor product keeps both (`stateOK_tensorWR`, `fitOK_tensorWR`). The one-datum invariant and fit are the instances at
`decoMemberReading` (`elimStateOK_iff`, `elimFitOK_iff`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

variable {L : ExactFieldPresentation} {R : RecordDatum L}

/-! ## Keys -/

section Keys

/-- Looking up a shifted key in shifted turns gives the shifted turn. -/
theorem lookup_shiftTurns_add (k v : ℕ) (j : ℕ) :
    ∀ ts : List (ℕ × DecoSel R AccTerm),
      (shiftTurns k v ts).lookup (j + k) = (ts.lookup j).map (DecoSel.map (AccTerm.shift v))
  | [] => rfl
  | t :: ts => by
      show List.lookup (j + k) ((t.1 + k, t.2.map (AccTerm.shift v)) :: shiftTurns k v ts) =
        (List.lookup j (t :: ts)).map _
      by_cases h : j = t.1
      · subst h; simp [List.lookup]
      · have h' : j + k ≠ t.1 + k := by omega
        have hb : (j + k == t.1 + k) = false := beq_false_of_ne h'
        have hb' : (j == t.1) = false := beq_false_of_ne h
        simp only [List.lookup, hb, hb']
        exact lookup_shiftTurns_add k v j ts

/-- Shifted turns have no key below the shift. -/
theorem lookup_shiftTurns_lt (k v : ℕ) {j : ℕ} (hj : j < k) :
    ∀ ts : List (ℕ × DecoSel R AccTerm), (shiftTurns k v ts).lookup j = none
  | [] => rfl
  | t :: ts => by
      show List.lookup j ((t.1 + k, t.2.map (AccTerm.shift v)) :: shiftTurns k v ts) = none
      have h' : j ≠ t.1 + k := by omega
      have hb : (j == t.1 + k) = false := beq_false_of_ne h'
      simp only [List.lookup, hb]
      exact lookup_shiftTurns_lt k v hj ts

/-- A table whose keys are below `n` has nothing at `j ≥ n`. -/
theorem lookup_eq_none_of_keys {ts : List (ℕ × DecoSel R AccTerm)} {n j : ℕ} (h : ∀ t ∈ ts, t.1 < n) (hj : n ≤ j) :
    ts.lookup j = none := by
  simp only [List.lookup_eq_none_iff, bne_iff_ne, ne_eq]
  intro t ht e
  have := h t ht
  omega

variable {d : ℕ} (hr : ∀ a, R.readerCount a ≤ d) {wp : CExpr R.signature → List ℕ} {A : SelAlg R}
  {Q : CExpr R.signature → A.Sel → Prop}

end Keys

/-! ## Positions of concatenations -/

/-- Mapping a selection twice is mapping by the composite. -/
theorem decoSel_map_map {G G' G'' : Type} (f : G → G') (g : G' → G'') :
    ∀ σ : DecoSel R G, (σ.map f).map g = σ.map (g ∘ f)
  | .lit _ => rfl
  | .ref _ _ _ => rfl
  | .cat x y => by simp only [DecoSel.map, decoSel_map_map f g x, decoSel_map_map f g y]
  | .dupRef _ _ _ _ => rfl

/-! ## Helpers for the rotation -/

/-- The position beyond the length is zero. -/
theorem posOf_of_le (s : SelWord R) {k : ℕ} (hk : s.length ≤ k) : R.posOf s k = 0 := by
  simp [RecordDatum.posOf, List.getElem?_eq_none hk]

/-- The slot value of the selected turns at an index in range is the position there. -/
theorem slotVal_selTurns {d : ℕ} (hr : ∀ a, R.readerCount a ≤ d) (S : SelWord R) (t : List (Fin d)) {k : ℕ}
    (hk : k < S.length) : slotVal (selTurns hr S ++ t) k = R.posOf S k := by
  have hk' : k < (selTurns hr S).length := by simpa using hk
  rw [slotVal, List.getElem?_append_left hk']
  simp [selTurns, RecordDatum.posOf, hk]

/-- The input length of an identity row is the total length of its port words. -/
theorem inLen_idRow_ports (ws : WordProgram) (e0 : ℕ) (addr : ℕ → ℕ) : ∀ row : List (ℕ × Bool),
    inLen ws (idRow (S := R.signature) e0 addr row) =
      (row.map fun q => (portWordAt ws (portAt addr q)).length).sum + (portWordAt ws (e0, false)).length
  | [] => by simp [idRow, inLen]
  | q :: row => by simp only [idRow, inLen, inLen_idRow_ports ws e0 addr row, List.map_cons, List.sum_cons]; omega

/-- Rotating a node keeps its number of variables. -/
theorem nVars_rotNode (e0 : ℕ) (addr : ℕ → ℕ) (p : ℕ × Bool) (row : List (ℕ × Bool)) (c : CExpr R.signature) :
    nVars (rotNode e0 addr p row c) = nVars c := by
  simp only [rotNode, rotateExpr, nVars_comp, nVars_tensor, nVars_cup, nVars_cap, nVars_identity, nVars_idRow]
  omega

/-- Pointwise relations are preserved by concatenation. -/
theorem forall₂_append' {α β : Type} {Rr : α → β → Prop} :
    ∀ {a : List α} {b : List β} {c : List α} {e : List β},
      List.Forall₂ Rr a b → List.Forall₂ Rr c e → List.Forall₂ Rr (a ++ c) (b ++ e)
  | _, _, _, _, .nil, h => h
  | _, _, _, _, .cons h t, h' => .cons h (forall₂_append' t h')

/-- Lengths of mapped runs match the segments. -/
theorem forall₂_map_runs {α : Type} (segs : ℕ → List (ℕ × Bool)) (f : α → α) :
    ∀ {row : List (ℕ × Bool)} {ms : List (List α)},
      List.Forall₂ (fun q m => m.length = (segs q.1).length) row ms →
      List.Forall₂ (fun q m => m.length = (segs q.1).length) row (ms.map (List.map f))
  | _, _, .nil => .nil
  | _, _, .cons h t => .cons (by simpa using h) (forall₂_map_runs segs f t)

/-! ## The invariant -/

section Invariant

variable {d : ℕ} (code : R.Perms ↪ Fin d) (hr : ∀ a, R.readerCount a ≤ d) (laws : R.Laws)
  (X : CompressedExpansion R.signature) (ws : WordProgram)
  (letterCup : ∀ a : Letter, OExpr R.signature [] [X.letterOf a, X.letterOf (dualLetter a)])
  (couponOut : Fin R.signature.coupons → R.Perms → SelWord R → SelWord R)
  (carries : Fin R.signature.coupons → Bool) (isStrip : ℕ → Bool) (P : DecoProgram) (D : DecoReading R)
  (segs : ℕ → List (ℕ × Bool))
  (Rd : (ℕ → R.Perms) → CExpr R.signature → List (Fin d) → Prop)
  (Cr : CExpr R.signature → List (Fin d) → (ℕ × ℕ × Bool) → ℕ → R.Perms → Prop)

variable {n : ℕ} {S : CouponSignature n}

/-- The oracle of an instrumented state at the lists of the variables and the values of the frames. -/
def nodeO {G : Type} [Group G] (leaf fr : ℕ → G) (x : NodeWG S R) (off : ℕ) : DecoSel R G :=
  ((x.2.2.1.lookup off).getD (.lit [])).map (AccTerm.eval leaf fr)

/-- The decorated word of a row under the members of the runs of its ports. -/
def rowSel (row : List (ℕ × Bool)) (ms : List (List AccTerm)) : DecoSel R AccTerm :=
  catSels (List.zipWith (runSel segs) row ms)

/-- The oracle of a tensor at a left word is that of the left node. -/
theorem nodeO_tensorW_lt {G : Type} [Group G] (leaf fr : ℕ → G) (x y : NodeWG S R) {k : ℕ}
    (hk : k < wordCount x.1) :
    nodeO leaf fr (tensorW x y) k = nodeO leaf fr x k := by
  simp only [nodeO, tensorW, List.lookup_append, lookup_shiftTurns_lt _ _ hk, Option.or_none]

/-- The oracle of a tensor at a right word is that of the right node with shifted leaves. -/
theorem nodeO_tensorW_add {G : Type} [Group G] (leaf fr : ℕ → G) (x y : NodeWG S R) (hx : KeysOK x) (j : ℕ) :
    nodeO leaf fr (tensorW x y) (j + wordCount x.1) =
      nodeO (fun i => leaf (i + (CExpr.varKinds x.1).length)) fr y j := by
  simp only [nodeO, tensorW, List.lookup_append, lookup_shiftTurns_add,
    lookup_eq_none_of_keys hx.2 (Nat.le_add_left _ _), Option.none_or]
  cases y.2.2.1.lookup j with
  | none => rfl
  | some σ =>
      simp only [Option.map_some, Option.getD_some, decoSel_map_map]
      congr 1
      funext a
      exact AccTerm.eval_shift leaf fr _ a

/-! ### The rotation -/

variable (e0 : ℕ) (addr : ℕ → ℕ)

/-- The word count of the rotation prefix adds three. -/
theorem wordCount_rotPre (w : ℕ × Bool) (c : CExpr S) :
    wordCount (CExpr.comp (.cup (w.1,!w.2)) (.tensor (.tensor (.identity (w.1,!w.2)) c) (.identity w))) =
      wordCount c + 3 := by
  simp only [wordCount]; omega

/-- The oracle of a rotated node at the first word is the rotation run. -/
theorem nodeO_rot_zero {G : Type} [Group G] (leaf fr : ℕ → G) (p : ℕ × Bool) (row : List (ℕ × Bool))
    (x : NodeWG S R) :
    nodeO leaf fr (rotNodeW segs e0 addr p row x) 0 =
      (DecoSel.cat (runSel segs (p.1,!p.2) ((x.2.1.headD []).map fun a =>
          AccTerm.mul (.inv (rootTerm x.1 0)) a).reverse)
        (runSel segs p ((x.2.1.headD []).map fun a => AccTerm.mul (.inv (rootTerm x.1 0)) a))).map
        (AccTerm.eval leaf fr) := by
  simp [nodeO, rotNodeW]

/-- The oracle of a rotated node at a shifted word is that of the node. -/
theorem nodeO_rot_add {G : Type} [Group G] (leaf fr : ℕ → G) (p : ℕ × Bool) (row : List (ℕ × Bool))
    (x : NodeWG S R) {j : ℕ} (hj : j ≠ wordCount x.1 + 1) :
    nodeO leaf fr (rotNodeW segs e0 addr p row x) (j + 2) = nodeO leaf fr x j := by
  have hl : ∀ σ : DecoSel R AccTerm, σ.map (AccTerm.shift 0) = σ := fun σ => by
    have : (AccTerm.shift 0) = id := funext AccTerm.shift_zero
    rw [this]
    induction σ with
    | lit _ => rfl
    | ref _ _ _ => rfl
    | cat x y ihx ihy => simp only [DecoSel.map, ihx, ihy]
    | dupRef _ _ _ _ => rfl
  have hl' : DecoSel.map (AccTerm.shift 0) = (id : DecoSel R AccTerm → DecoSel R AccTerm) := funext hl
  have hb0 : (j + 2 == 0) = false := beq_false_of_ne (by omega)
  have hbc : (j + 2 == wordCount x.1 + 3) = false := beq_false_of_ne (by omega)
  simp only [nodeO, rotNodeW, List.lookup_append, lookup_shiftTurns_add, wordCount_rotPre, List.lookup, hb0, hbc,
    Option.none_or, Option.or_none, hl']
  cases x.2.2.1.lookup j <;> rfl

/-- The oracle of a rotated node at the second word is empty. -/
theorem nodeO_rot_one {G : Type} [Group G] (leaf fr : ℕ → G) (p : ℕ × Bool) (row : List (ℕ × Bool))
    (x : NodeWG S R) :
    nodeO leaf fr (rotNodeW segs e0 addr p row x) 1 = .lit [] := by
  have hb0 : (1 == 0) = false := rfl
  have hbc : (1 == wordCount x.1 + 3) = false := beq_false_of_ne (by omega)
  simp only [nodeO, rotNodeW, List.lookup_append, lookup_shiftTurns_lt 2 0 (by omega : 1 < 2), wordCount_rotPre,
    List.lookup, hb0, hbc, Option.or_none]
  rfl

/-- The oracle of a rotated node at the cap word is the cap run. -/
theorem nodeO_rot_cap {G : Type} [Group G] (leaf fr : ℕ → G) (p : ℕ × Bool) (row : List (ℕ × Bool))
    (x : NodeWG S R) (hx : KeysOK x) :
    nodeO leaf fr (rotNodeW segs e0 addr p row x) (wordCount x.1 + 3) =
      (DecoSel.cat (runSel segs (p.1,!p.2) (x.2.1.headD []).reverse) (runSel segs p (x.2.1.headD []))).map
        (AccTerm.eval leaf fr) := by
  have hb0 : (wordCount x.1 + 3 == 0) = false := beq_false_of_ne (by omega)
  have hn : x.2.2.1.lookup (wordCount x.1 + 1) = none := lookup_eq_none_of_keys hx.2 (by omega)
  simp only [nodeO, rotNodeW, List.lookup_append, wordCount_rotPre, List.lookup, hb0, Option.none_or,
    show wordCount x.1 + 3 = (wordCount x.1 + 1) + 2 by omega, lookup_shiftTurns_add, hn, Option.map_none]
  simp

/-- The oracle of a rotated node is empty at every word index from `wordCount x.1 + 2` on other
    than `wordCount x.1 + 3`. -/
theorem nodeO_rot_high {G : Type} [Group G] (leaf fr : ℕ → G) (p : ℕ × Bool) (row : List (ℕ × Bool))
    (x : NodeWG S R)
    (hx : KeysOK x) {k : ℕ} (hk : wordCount x.1 + 2 ≤ k) (hk' : k ≠ wordCount x.1 + 3) :
    nodeO leaf fr (rotNodeW segs e0 addr p row x) k = .lit [] := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 2 := ⟨k - 2, by omega⟩
  rw [nodeO_rot_add segs e0 addr leaf fr p row x (by omega)]
  simp only [nodeO, lookup_eq_none_of_keys hx.2 (by omega : wordCount x.1 ≤ j)]
  rfl

end Invariant

/-! ## The lifts and readers of the word nodes -/

section LiftsAt

variable {n : ℕ} {S : CouponSignature n} {Λ : Type} (wl : CExpr S → Λ)

variable (e0 : ℕ) (addr : ℕ → ℕ)

end LiftsAt

/-! ## The invariant through a reading of the members -/

section InvariantReading

variable {R₀ RT : RecordDatum L}

namespace MemberReading

variable (rd : MemberReading R₀ RT) (P : DecoProgram)

end MemberReading

variable {d : ℕ} (code : RT.Perms ↪ Fin d) (hr : ∀ a, RT.readerCount a ≤ d) (laws : RT.Laws)
  (X : CompressedExpansion RT.signature) (ws : WordProgram)
  (letterCup : ∀ a : Letter, OExpr RT.signature [] [X.letterOf a, X.letterOf (dualLetter a)])
  (couponOut : Fin RT.signature.coupons → RT.Perms → SelWord RT → SelWord RT)
  (carries : Fin RT.signature.coupons → Bool) (isStrip : ℕ → Bool) (P : DecoProgram) (rd : MemberReading R₀ RT)
  (Adm : CExpr RT.signature → (ℕ → rd.M) → (ℕ → rd.M) → Prop) (wv : CExpr RT.signature → DecoSel R₀ rd.M → SelWord RT)
  (pl : ℕ × Bool → rd.Lift) (segs : ℕ → List (ℕ × Bool))
  (Rd : (ℕ → rd.M) → CExpr RT.signature → List (Fin d) → Prop)
  (Cr : CExpr RT.signature → List (Fin d) → (ℕ × ℕ × Bool) → ℕ → rd.M → Prop)

/-- **Two positions carried at one variable read one slot** at the lifts given by `cl` (the read entries of a cap,
Lemma 14.34). -/
def CarriedPairsR (cl : ℕ × ℕ × Bool → rd.M → rd.Lift) : Prop :=
  ∀ c y (tE tL : ℕ × ℕ × Bool) (i : ℕ) (gE gL : rd.M) (uE uL : DecoLetter), Cr c y tE i gE → Cr c y tL i gL →
    (decoWordAt P tE.1 tE.2.2)[tE.2.1]? = some uE → (decoWordAt P tL.1 tL.2.2)[tL.2.1]? = some uL →
      ((rd.sel (cl tE gE) gE uE).2 : ℕ) = (rd.sel (cl tL gL) gL uL).2

end InvariantReading

/-! ## The invariant at one datum -/

section InvariantInstance

variable {d : ℕ} (code : R.Perms ↪ Fin d) (hr : ∀ a, R.readerCount a ≤ d) (laws : R.Laws)
  (X : CompressedExpansion R.signature) (ws : WordProgram)
  (letterCup : ∀ a : Letter, OExpr R.signature [] [X.letterOf a, X.letterOf (dualLetter a)])
  (couponOut : Fin R.signature.coupons → R.Perms → SelWord R → SelWord R)
  (carries : Fin R.signature.coupons → Bool) (isStrip : ℕ → Bool) (P : DecoProgram) (D : DecoReading R)
  (segs : ℕ → List (ℕ × Bool))
  (Rd : (ℕ → R.Perms) → CExpr R.signature → List (Fin d) → Prop)
  (Cr : CExpr R.signature → List (Fin d) → (ℕ × ℕ × Bool) → ℕ → R.Perms → Prop)

end InvariantInstance

end SymPlGH.Record.Direct
